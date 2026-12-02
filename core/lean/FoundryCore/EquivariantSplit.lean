import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.RowspaceCertSound
import FoundryCore.RefuteTreeCore
import FoundryCore.RefuteTreeHelper
import FoundryCore.RefuteTreeMatch
import FoundryCore.RefuteTreeSound
import FoundryCore.EquivariantOrbit

namespace FoundryCore.EquivariantSplit

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.RowspaceCertSound
open FoundryCore.RefuteTreeCore FoundryCore.RefuteTreeHelper FoundryCore.RefuteTreeMatch
open FoundryCore.RefuteTreeSound FoundryCore.EquivariantOrbit

def description : String :=
  "Arbitrary-depth composable split-tree soundness connecting GMP-bitmask RefuteTree leaves to OrbitRefuted for pure-kernel equivariant distance proofs."

def verifyStateStream (n : Nat) (checks : List (List Nat)) (basis pivots : List Nat)
    (maxColDeg rem : Nat) (picked : List Nat) (unsat freeMask : Nat) (words : List Nat) : Bool :=
  let basisTree := buildPackedTree 7 (basis.map (expandBitsToBytes 8))
  (checkTreeT (chkMaskTable checks) (chkColsTable checks) (colMaskTable n checks)
    basisTree pivots maxColDeg rem picked unsat freeMask 0 0 words).isOk

def stateSplitStates (n : Nat) (checks : List (List Nat))
    (picked : List Nat) (unsat freeMask c : Nat) : List (List Nat × Nat × Nat) :=
  splitStatesAux (colMaskTable n checks) picked unsat freeMask 6 (getTable (chkColsTable checks) mask54 54 c)

def verifyNthState (n : Nat) (checks : List (List Nat)) (basis pivots : List Nat)
    (maxColDeg rem : Nat) (sts : List (List Nat × Nat × Nat)) (i : Nat) (words : List Nat) : Bool :=
  match sts[i]? with
  | none => false
  | some st => verifyStateStream n checks basis pivots maxColDeg rem st.1 st.2.1 st.2.2 words

def checkNthUnsatBit (sts : List (List Nat × Nat × Nat)) (i c : Nat) : Bool :=
  match sts[i]? with
  | none => false
  | some st => testBitFast st.2.1 c

def splitNthState (n : Nat) (checks : List (List Nat))
    (sts : List (List Nat × Nat × Nat)) (i c : Nat) : List (List Nat × Nat × Nat) :=
  match sts[i]? with
  | none => []
  | some st => stateSplitStates n checks st.1 st.2.1 st.2.2 c

def NthStateRefuted (n : Nat) (checks stabs : List (List Nat))
    (sts : List (List Nat × Nat × Nat)) (rem i : Nat) : Prop :=
  match sts[i]? with
  | none => False
  | some st => StateRefuted n checks stabs st.1 st.2.1 st.2.2 rem

def verifyOrbitStream (n : Nat) (checks : List (List Nat)) (basis pivots orbitId : List Nat)
    (maxColDeg maxWeight r root : Nat) (words : List Nat) : Bool :=
  verifyStateStream n checks basis pivots maxColDeg (maxWeight - 1)
    [root] (rootUnsat n checks root) (orbitFreeMask n orbitId r root) words

def orbitSplit1States (n : Nat) (checks : List (List Nat)) (orbitId : List Nat)
    (r root c0 : Nat) : List (List Nat × Nat × Nat) :=
  stateSplitStates n checks [root] (rootUnsat n checks root) (orbitFreeMask n orbitId r root) c0

theorem stateRefuted_of_stream {n maxColDeg rem : Nat} {checks stabs : List (List Nat)}
    {basis pivots basisFromRows rowsFromBasis picked words : List Nat} {unsat freeMask : Nat}
    (ht : verifyBitTables n maxColDeg checks = true)
    (hrank : verifyBitRowspaceBasis n stabs basis pivots basisFromRows rowsFromBasis = true)
    (hstream : verifyStateStream n checks basis pivots maxColDeg rem picked unsat freeMask words = true) :
    StateRefuted n checks stabs picked unsat freeMask rem := fun _ hv hcirc hm =>
  checkTreeT_sound (verifyBitTables_sound ht) (verifyBitRowspaceBasis_implies_basisTree_span hrank)
    hv hcirc rem picked unsat freeMask 0 0 words hm hstream

theorem splitStatesAux_stateRefuted {n maxColDeg : Nat} {checks stabs : List (List Nat)} {v : Vec}
    (ht : BitTablesValid n maxColDeg checks) (hlog : IsLogical n stabs checks v) (hcirc : IsCircuit n checks v)
    {picked : List Nat} {unsat rem : Nat} :
    ∀ (fuel packedCols freeMask : Nat),
      BitNodeMatch n checks v picked unsat freeMask (rem + 1) →
      (∀ x, x ∈ unpackRowCols fuel packedCols → x < n) →
      (∃ q, q ∈ unpackRowCols fuel packedCols ∧ freeMask.testBit q = true ∧ v q = true) →
      (∀ st, st ∈ splitStatesAux (colMaskTable n checks) picked unsat freeMask fuel packedCols →
        StateRefuted n checks stabs st.1 st.2.1 st.2.2 rem) → False
  | 0, _, _, _, _, hex, _ => by rcases hex with ⟨_, hm', _⟩; cases hm'
  | fuel + 1, packedCols, freeMask, hm, hall, hex, hkids => by
    unfold splitStatesAux at hkids; unfold unpackRowCols at hall hex
    by_cases hc0 : Nat.land packedCols 511 = 0
    · have hc0b : (Nat.land packedCols 511 == 0) = true := beq_iff_eq.mpr hc0
      simp only [hc0b, ↓reduceIte] at hex; rcases hex with ⟨_, hm', _⟩; cases hm'
    · have hc0f : (Nat.land packedCols 511 == 0) = false := beq_false_of_ne hc0
      simp only [hc0f, Bool.false_eq_true, ↓reduceIte] at hkids hall hex
      generalize Nat.land packedCols 511 - 1 = q at hkids hall hex
      have hq_lt : q < n := hall q List.mem_cons_self
      have hall_rest : ∀ x, x ∈ unpackRowCols fuel (Nat.shiftRight packedCols 9) → x < n :=
        fun x hx => hall x (List.mem_cons_of_mem q hx)
      by_cases hf0 : (Nat.land freeMask (Nat.shiftLeft 1 q) == 0) = true
      · simp only [hf0, ↓reduceIte] at hkids
        have hqf : freeMask.testBit q = false := (land_shiftLeft_one_eq_zero_iff freeMask q).mp hf0
        rcases hex with ⟨q', hq'm, hq'f, hq'v⟩
        have hne : q' ≠ q := fun h => by rw [h, hqf] at hq'f; cases hq'f
        have htail : q' ∈ unpackRowCols fuel (Nat.shiftRight packedCols 9) := by
          cases List.mem_cons.mp hq'm with | inl h => exact absurd h hne | inr h => exact h
        exact splitStatesAux_stateRefuted ht hlog hcirc fuel _ freeMask hm hall_rest ⟨q', htail, hq'f, hq'v⟩ hkids
      · have hf0f : (Nat.land freeMask (Nat.shiftLeft 1 q) == 0) = false := Bool.eq_false_iff.mpr hf0
        simp only [hf0f, Bool.false_eq_true, ↓reduceIte] at hkids
        have hq_free : freeMask.testBit q = true := by
          cases hb : freeMask.testBit q with
          | true => rfl
          | false => exact absurd ((land_shiftLeft_one_eq_zero_iff freeMask q).mpr hb) hf0
        by_cases hqv : v q = true
        · exact hkids _ List.mem_cons_self v hlog hcirc (bitNodeMatch_step ht hm hq_lt hqv hq_free)
        · have hqf : v q = false := Bool.eq_false_iff.mpr hqv
          rcases hex with ⟨q', hq'm, hq'f, hq'v⟩
          have hne : q' ≠ q := fun h => by rw [h, hqf] at hq'v; cases hq'v
          have htail : q' ∈ unpackRowCols fuel (Nat.shiftRight packedCols 9) := by
            cases List.mem_cons.mp hq'm with | inl h => exact absurd h hne | inr h => exact h
          have hq'f' : (Nat.xor freeMask (Nat.shiftLeft 1 q)).testBit q' = true := by
            rw [testBit_xor_shiftLeft_one]; simp [hne, hq'f]
          exact splitStatesAux_stateRefuted ht hlog hcirc fuel _ _ (bitNodeMatch_ban hm hq_lt hqf hq_free)
            hall_rest ⟨q', htail, hq'f', hq'v⟩ (fun st hst => hkids st (List.mem_cons_of_mem _ hst))

theorem stateRefuted_of_split {n maxColDeg rem c : Nat} {checks stabs : List (List Nat)}
    {picked : List Nat} {unsat freeMask : Nat}
    (ht : verifyBitTables n maxColDeg checks = true) (hc : testBitFast unsat c = true)
    (hkids : ∀ i, i < (stateSplitStates n checks picked unsat freeMask c).length →
      NthStateRefuted n checks stabs (stateSplitStates n checks picked unsat freeMask c) rem i) :
    StateRefuted n checks stabs picked unsat freeMask (rem + 1) := by
  have htv := verifyBitTables_sound ht; intro v hv hcirc hm
  have htb : unsat.testBit c = true := by rwa [testBitFast_eq] at hc
  have hc_lt : c < checks.length := testBit_lt_of_true hm.unsat_lt htb
  rcases bit_free_in_unsat htv hv.2.1 hm htb with ⟨q0, hq0_row, _, hq0_free, _, hq0_xor⟩
  have hq0_v : v q0 = true := by
    cases hv0 : v q0 with
    | true => rfl
    | false =>
      cases hp : rowVec picked q0 with
      | false => simp [vecXor, hp, hv0] at hq0_xor
      | true => have := hm.picked_sub q0 ((elemNat_eq_true_iff q0 picked).mp hp); rw [hv0] at this; cases this
  have hmem_c : checks.getD c [] ∈ checks := by
    have hget : checks.getD c [] = checks[c] := by simp [List.getD, hc_lt]
    rw [hget]; exact List.getElem_mem hc_lt
  have hall : ∀ x, x ∈ unpackRowCols 6 (getTable (chkColsTable checks) mask54 54 c) → x < n := by
    rw [htv.row_unpack c hc_lt]; exact (htv.rows_valid _ hmem_c).2
  have hq0_u : q0 ∈ unpackRowCols 6 (getTable (chkColsTable checks) mask54 54 c) := by
    rw [htv.row_unpack c hc_lt]; exact hq0_row
  have hst_all : ∀ st, st ∈ stateSplitStates n checks picked unsat freeMask c →
      StateRefuted n checks stabs st.1 st.2.1 st.2.2 rem := fun st hst => by
    rcases List.getElem_of_mem hst with ⟨i, hi, rfl⟩
    have hk := hkids i hi; unfold NthStateRefuted at hk; rw [List.getElem?_eq_getElem hi] at hk; exact hk
  exact splitStatesAux_stateRefuted htv hv hcirc 6 _ _ hm hall ⟨q0, hq0_u, hq0_free, hq0_v⟩ hst_all

theorem nthStateRefuted_of_stream {n maxColDeg rem i : Nat} {checks stabs : List (List Nat)}
    {basis pivots basisFromRows rowsFromBasis words : List Nat} {sts : List (List Nat × Nat × Nat)}
    (ht : verifyBitTables n maxColDeg checks = true)
    (hrank : verifyBitRowspaceBasis n stabs basis pivots basisFromRows rowsFromBasis = true)
    (hstream : verifyNthState n checks basis pivots maxColDeg rem sts i words = true) :
    NthStateRefuted n checks stabs sts rem i := by
  unfold NthStateRefuted; unfold verifyNthState at hstream
  cases hget : sts[i]? with
  | none => rw [hget] at hstream; dsimp only at hstream; cases hstream
  | some st => rw [hget] at hstream; dsimp only at hstream ⊢; exact stateRefuted_of_stream ht hrank hstream

theorem nthStateRefuted_of_split {n maxColDeg rem i c : Nat} {checks stabs : List (List Nat)}
    {sts : List (List Nat × Nat × Nat)}
    (ht : verifyBitTables n maxColDeg checks = true) (hc : checkNthUnsatBit sts i c = true)
    (hkids : ∀ j, j < (splitNthState n checks sts i c).length →
      NthStateRefuted n checks stabs (splitNthState n checks sts i c) rem j) :
    NthStateRefuted n checks stabs sts (rem + 1) i := by
  unfold NthStateRefuted; unfold checkNthUnsatBit at hc; unfold splitNthState at hkids
  cases hget : sts[i]? with
  | none => rw [hget] at hc; dsimp only at hc; cases hc
  | some st => rw [hget] at hc hkids; dsimp only at hc hkids ⊢; exact stateRefuted_of_split ht hc hkids

theorem orbitRefuted_of_stream {n maxColDeg maxWeight r : Nat}
    {checks stabs : List (List Nat)} {basis pivots basisFromRows rowsFromBasis orbitId reps words : List Nat}
    (ht : verifyBitTables n maxColDeg checks = true)
    (hrank : verifyBitRowspaceBasis n stabs basis pivots basisFromRows rowsFromBasis = true)
    (hstream : verifyOrbitStream n checks basis pivots orbitId maxColDeg maxWeight r (reps.getD r 0) words = true) :
    OrbitRefuted n maxWeight checks stabs orbitId reps r :=
  stateRefuted_of_stream ht hrank hstream

theorem orbitRefuted_of_split {n maxColDeg maxWeight r c0 : Nat}
    {checks stabs : List (List Nat)} {orbitId reps : List Nat}
    (hge2 : 2 ≤ maxWeight) (ht : verifyBitTables n maxColDeg checks = true)
    (hc0 : testBitFast (rootUnsat n checks (reps.getD r 0)) c0 = true)
    (hkids : ∀ i, i < (orbitSplit1States n checks orbitId r (reps.getD r 0) c0).length →
      NthStateRefuted n checks stabs (orbitSplit1States n checks orbitId r (reps.getD r 0) c0) (maxWeight - 2) i) :
    OrbitRefuted n maxWeight checks stabs orbitId reps r := by
  have heq : (maxWeight - 2) + 1 = maxWeight - 1 := by omega
  unfold OrbitRefuted; dsimp only; rw [← heq]; exact stateRefuted_of_split ht hc0 hkids

end FoundryCore.EquivariantSplit
