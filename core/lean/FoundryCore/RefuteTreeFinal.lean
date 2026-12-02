import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.PackedRowspaceSound
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbCore
import FoundryCore.ExactBbTheorem
import FoundryCore.ExactBbShiftInv
import FoundryCore.ExactBbFinal
import FoundryCore.RefuteTreeCore
import FoundryCore.RefuteTreeHelper
import FoundryCore.RefuteTreeMatch
import FoundryCore.RefuteTreeSound

namespace FoundryCore.RefuteTreeFinal

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.PackedRowspaceSound
open FoundryCore.RowspaceCertSound FoundryCore.ExactBbCore FoundryCore.ExactBbTheorem
open FoundryCore.ExactBbShiftInv FoundryCore.ExactBbFinal FoundryCore.RefuteTreeCore
open FoundryCore.RefuteTreeHelper FoundryCore.RefuteTreeMatch FoundryCore.RefuteTreeSound

def description : String :=
  "Top-level pure-kernel theorem refute_tree_blocks_exact_lower_bound connecting GMP-bitmask proof-tree replay and depth-1 split children to exact CSS minimum distance."

def BlockRefuted (n period maxWeight : Nat)
    (checks stabs : List (List Nat)) (b : Nat) : Prop :=
  ∀ v : Vec, IsLogical n stabs checks v → IsCircuit n checks v →
    BitNodeMatch n checks v [b * period] (rootUnsat n checks (b * period))
      (rootFreeMask n (b * period)) (maxWeight - 1) → False

theorem splitStatesAux_sound {n maxColDeg : Nat} {checks stabs : List (List Nat)}
    {basisTree : PackedTree} {pivots : List Nat} {v : Vec}
    (ht : BitTablesValid n maxColDeg checks) (hspan : TreeSpan (InRowspace stabs) 128 basisTree)
    (hlog : IsLogical n stabs checks v) (hcirc : IsCircuit n checks v)
    {picked : List Nat} {unsat rem : Nat} :
    ∀ (fuel packedCols freeMask : Nat),
      BitNodeMatch n checks v picked unsat freeMask (rem + 1) →
      (∀ x, x ∈ unpackRowCols fuel packedCols → x < n) →
      (∃ q, q ∈ unpackRowCols fuel packedCols ∧ freeMask.testBit q = true ∧ v q = true) →
      (∀ st, st ∈ splitStatesAux (colMaskTable n checks) picked unsat freeMask fuel packedCols →
        ∃ words, (checkTreeT (chkMaskTable checks) (chkColsTable checks) (colMaskTable n checks)
          basisTree pivots maxColDeg rem st.1 st.2.1 st.2.2 0 0 words).isOk = true) → False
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
        exact splitStatesAux_sound ht hspan hlog hcirc fuel _ freeMask hm hall_rest ⟨q', htail, hq'f, hq'v⟩ hkids
      · have hf0f : (Nat.land freeMask (Nat.shiftLeft 1 q) == 0) = false := Bool.eq_false_iff.mpr hf0
        simp only [hf0f, Bool.false_eq_true, ↓reduceIte] at hkids
        have hq_free : freeMask.testBit q = true := by
          cases hb : freeMask.testBit q with | true => rfl | false => exact absurd ((land_shiftLeft_one_eq_zero_iff freeMask q).mpr hb) hf0
        by_cases hqv : v q = true
        · rcases hkids _ List.mem_cons_self with ⟨words, hok⟩
          exact checkTreeT_sound ht hspan hlog hcirc rem _ _ _ 0 0 words (bitNodeMatch_step ht hm hq_lt hqv hq_free) hok
        · have hqf : v q = false := Bool.eq_false_iff.mpr hqv
          rcases hex with ⟨q', hq'm, hq'f, hq'v⟩
          have hne : q' ≠ q := fun h => by rw [h, hqf] at hq'v; cases hq'v
          have htail : q' ∈ unpackRowCols fuel (Nat.shiftRight packedCols 9) := by
            cases List.mem_cons.mp hq'm with | inl h => exact absurd h hne | inr h => exact h
          have hq'f' : (Nat.xor freeMask (Nat.shiftLeft 1 q)).testBit q' = true := by
            rw [testBit_xor_shiftLeft_one]; simp [hne, hq'f]
          exact splitStatesAux_sound ht hspan hlog hcirc fuel _ _ (bitNodeMatch_ban hm hq_lt hqf hq_free)
            hall_rest ⟨q', htail, hq'f', hq'v⟩ (fun st hst => hkids st (List.mem_cons_of_mem _ hst))

theorem blockRefuted_of_stream {n period maxColDeg maxWeight b : Nat}
    {checks stabs : List (List Nat)} {basis pivots basisFromRows rowsFromBasis words : List Nat}
    (ht : verifyBitTables n maxColDeg checks = true)
    (hrank : verifyBitRowspaceBasis n stabs basis pivots basisFromRows rowsFromBasis = true)
    (hstream : verifyBlockStream n checks basis pivots period maxColDeg maxWeight b words = true) :
    BlockRefuted n period maxWeight checks stabs b := fun _ hv hcirc hm =>
  checkTreeT_sound (verifyBitTables_sound ht) (verifyBitRowspaceBasis_implies_basisTree_span hrank) hv hcirc
    (maxWeight - 1) [b * period] (rootUnsat n checks (b * period)) (rootFreeMask n (b * period)) 0 0 words hm hstream

theorem blockRefuted_of_split {n period maxColDeg maxWeight b c0 : Nat}
    {checks stabs : List (List Nat)} {basis pivots basisFromRows rowsFromBasis : List Nat}
    (hge2 : 2 ≤ maxWeight) (ht : verifyBitTables n maxColDeg checks = true)
    (hrank : verifyBitRowspaceBasis n stabs basis pivots basisFromRows rowsFromBasis = true)
    (hc0 : testBitFast (rootUnsat n checks (b * period)) c0 = true)
    (hkids : ∀ i, i < (blockSplitStates n checks period b c0).length →
      ∃ words, verifySplitChild n checks basis pivots period maxColDeg maxWeight b c0 i words = true) :
    BlockRefuted n period maxWeight checks stabs b := by
  have htv := verifyBitTables_sound ht
  have hspan := verifyBitRowspaceBasis_implies_basisTree_span hrank
  intro v hv hcirc hm
  have htb : (rootUnsat n checks (b * period)).testBit c0 = true := by rwa [testBitFast_eq] at hc0
  have hc_lt : c0 < checks.length := testBit_lt_of_true hm.unsat_lt htb
  rcases bit_free_in_unsat htv hv.2.1 hm htb with ⟨q0, hq0_row, _, hq0_free, _, hq0_xor⟩
  have hq0_v : v q0 = true := by
    cases hv0 : v q0 with
    | true => rfl
    | false =>
      cases hp : rowVec [b * period] q0 with
      | false => simp [vecXor, hp, hv0] at hq0_xor
      | true => have := hm.picked_sub q0 ((elemNat_eq_true_iff q0 [b * period]).mp hp); rw [hv0] at this; cases this
  have hmem_c : checks.getD c0 [] ∈ checks := by
    have hget : checks.getD c0 [] = checks[c0] := by simp [List.getD, hc_lt]
    rw [hget]; exact List.getElem_mem hc_lt
  have hall : ∀ x, x ∈ unpackRowCols 6 (getTable (chkColsTable checks) mask54 54 c0) → x < n := by
    rw [htv.row_unpack c0 hc_lt]; exact (htv.rows_valid _ hmem_c).2
  have hq0_u : q0 ∈ unpackRowCols 6 (getTable (chkColsTable checks) mask54 54 c0) := by
    rw [htv.row_unpack c0 hc_lt]; exact hq0_row
  have hm' : BitNodeMatch n checks v [b * period] (rootUnsat n checks (b * period))
      (rootFreeMask n (b * period)) ((maxWeight - 2) + 1) := by
    rwa [show (maxWeight - 2) + 1 = maxWeight - 1 by omega]
  have hst_all : ∀ st, st ∈ splitStatesAux (colMaskTable n checks) [b * period]
      (rootUnsat n checks (b * period)) (rootFreeMask n (b * period)) 6
      (getTable (chkColsTable checks) mask54 54 c0) →
      ∃ words, (checkTreeT (chkMaskTable checks) (chkColsTable checks) (colMaskTable n checks)
        (buildPackedTree 7 (basis.map (expandBitsToBytes 8))) pivots maxColDeg
        (maxWeight - 2) st.1 st.2.1 st.2.2 0 0 words).isOk = true := fun st hst => by
    rcases List.getElem_of_mem hst with ⟨i, hi, rfl⟩
    rcases hkids i hi with ⟨words, hok⟩
    unfold verifySplitChild blockSplitStates at hok
    have hget : (splitStatesAux (colMaskTable n checks) [b * period]
        (getTable (colMaskTable n checks) mask128 128 (b * period))
        (rootFreeMask n (b * period)) 6 (getTable (chkColsTable checks) mask54 54 c0))[i]? =
        some (splitStatesAux (colMaskTable n checks) [b * period]
        (rootUnsat n checks (b * period)) (rootFreeMask n (b * period)) 6
        (getTable (chkColsTable checks) mask54 54 c0))[i] := by simp [rootUnsat]
    rw [hget] at hok; exact ⟨words, hok⟩
  exact splitStatesAux_sound htv hspan hv hcirc 6 _ _ hm' hall ⟨q0, hq0_u, hq0_free, hq0_v⟩ hst_all

theorem refute_tree_blocks_exact_lower_bound {n period numBlocks maxColDeg maxWeight : Nat}
    {checks stabs : List (List Nat)}
    (hn : n = numBlocks * period) (hposW : 0 < maxWeight)
    (ht : verifyBitTables n maxColDeg checks = true)
    (hshiftC : isShiftInvariantMatrix n period checks = true)
    (hshiftS : isShiftInvariantMatrix n period stabs = true)
    (hblocks : ∀ b, b < numBlocks → BlockRefuted n period maxWeight checks stabs b) :
    ∀ v : Vec, IsLogical n stabs checks v → maxWeight + 1 ≤ hammingWeight n v := by
  have hp : 0 < period := by
    unfold isShiftInvariantMatrix at hshiftC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hshiftC; exact hshiftC.1.1
  have htv := verifyBitTables_sound ht
  intro v0 hv0; apply Classical.byContradiction; intro hnot
  have hle0 : hammingWeight n v0 ≤ maxWeight := by omega
  rcases exists_min_weight_logical ⟨v0, hv0, hle0⟩ with ⟨v, hv, hwt, hmin⟩
  rcases exists_true_of_not_inRowspace hv with ⟨q0, _, hq0⟩
  rcases exists_min_true ⟨q0, hq0⟩ with ⟨qmin, hqmin, hqmin_le⟩
  let b := qmin / period; let s := qmin % period; let v' := shiftVec period (period - s) v
  have hb_lt : b < numBlocks := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn ▸ hv.1 qmin hqmin)
  have hv'_log : IsLogical n stabs checks v' := shiftVec_preserves_isLogical hn hshiftC hshiftS (period - s) hv
  have hv'_wt : hammingWeight n v' = hammingWeight n v := shiftVec_preserves_weight hp hn v
  have hv'_circ : IsCircuit n checks v' := min_weight_logical_is_circuit hv'_log (fun u hu => hv'_wt ▸ hmin u hu)
  have hs_lt : s < period := Nat.mod_lt qmin hp
  have hv'_root : v' (b * period) = true := by
    have hshift_eq : shiftQubit period (period - (period - s) % period) (b * period) = qmin := by
      unfold shiftQubit
      have hdm : b * period + s = qmin := by rw [Nat.mul_comm]; exact Nat.div_add_mod qmin period
      rw [Nat.mul_div_left b hp, Nat.mul_mod_left b period, Nat.zero_add]
      by_cases hs0 : s = 0
      · simp [hs0]; omega
      · have hm1 : (period - s) % period = period - s := Nat.mod_eq_of_lt (by omega)
        rw [hm1, show period - (period - s) = s by omega, Nat.mod_eq_of_lt hs_lt]; omega
    change v (shiftQubit period (period - (period - s) % period) (b * period)) = true
    rw [hshift_eq]; exact hqmin
  have hv'_min : ∀ q, v' q = true → b * period ≤ q := fun q hq => by
    have hdiv_le : b ≤ shiftQubit period (period - (period - s) % period) q / period := Nat.div_le_div_right (hqmin_le _ hq)
    rw [(shiftQubit_div_mod hp).1] at hdiv_le
    have h1 : b * period ≤ q / period * period := Nat.mul_le_mul_right period hdiv_le
    have h2 : q / period * period + q % period = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q period
    omega
  have hroot_lt : b * period < n := by
    rw [hn]; have := Nat.mul_le_mul_right period (Nat.succ_le_of_lt hb_lt); rw [Nat.succ_mul] at this; omega
  exact hblocks b hb_lt v' hv'_log hv'_circ
    (root_bitNodeMatch htv hroot_lt hv'_root hv'_min hv'_log.1 (hv'_wt ▸ hwt) hposW)

end FoundryCore.RefuteTreeFinal
