import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.PackedRowspaceSound
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbCore
import FoundryCore.ExactBbHelper
import FoundryCore.ExactBbDfsProof
import FoundryCore.RefuteTreeCore
import FoundryCore.RefuteTreeHelper
import FoundryCore.RefuteTreeMatch

namespace FoundryCore.RefuteTreeSound

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.PackedRowspaceSound
open FoundryCore.RowspaceCertSound FoundryCore.ExactBbCore FoundryCore.ExactBbHelper
open FoundryCore.ExactBbDfsProof FoundryCore.RefuteTreeCore FoundryCore.RefuteTreeHelper
open FoundryCore.RefuteTreeMatch

def description : String :=
  "Pure-kernel soundness proof for checkPackT, checkBranchT, and checkTreeT GMP-bitmask refutation-tree replay."

theorem checkPackT_sound {n maxColDeg : Nat} {checks : List (List Nat)} {v : Vec}
    {picked : List Nat} {unsat freeMask rem : Nat}
    (ht : BitTablesValid n maxColDeg checks) (hker : InKernel checks v)
    (hm : BitNodeMatch n checks v picked unsat freeMask rem) :
    ∀ (k used w l : Nat) (rs : List Nat) (ws : List Nat),
      ws.Nodup →
      (∀ q, q ∈ ws → used.testBit q = true ∧ vecXor (rowVec picked) v q = true ∧ q < n) →
      rem < ws.length + k →
      (checkPackT (chkMaskTable checks) unsat freeMask k used w l rs).isOk = true → False
  | 0, _, _, _, _, ws, hnd, hws, hgt, _ => by
    have hsub : ∀ q, q ∈ ws → q ∈ (List.range n).filter (vecXor (rowVec picked) v) := fun q hq =>
      List.mem_filter.mpr ⟨List.mem_range.mpr (hws q hq).2.2, (hws q hq).2.1⟩
    have hle := Nat.le_trans (nodup_length_le_of_subset hnd hsub) hm.rem_bound
    omega
  | k + 1, used, w, l, rs, ws, hnd, hws, hgt, hok => by
    have hstep : ∀ (c w' l' : Nat) (rs' : List Nat),
        (if testBitFast unsat c then
          let fc := Nat.land (getTable (chkMaskTable checks) mask256 256 c) freeMask
          if Nat.land used fc == 0 then
            checkPackT (chkMaskTable checks) unsat freeMask k (Nat.lor used fc) w' l' rs'
          else .fail
        else .fail).isOk = true → False := by
      intro c w' l' rs' hif
      split at hif
      · rename_i htb; rw [testBitFast_eq] at htb
        rcases bit_free_in_unsat ht hker hm htb with ⟨q0, _, hq0_lt, _, hq0_fc, hq0_xor⟩
        dsimp only at hif; split at hif
        · rename_i hdisj
          have hdisj0 : Nat.land used (Nat.land (getTable (chkMaskTable checks) mask256 256 c) freeMask) = 0 := beq_iff_eq.mp hdisj
          have hq0_nu : used.testBit q0 = false := by
            have h0 : (used &&& (Nat.land (getTable (chkMaskTable checks) mask256 256 c) freeMask)).testBit q0 = false := by
              change (Nat.land used _).testBit q0 = false; rw [hdisj0]; exact Nat.zero_testBit q0
            rw [Nat.testBit_and, hq0_fc] at h0; simpa using h0
          have hq0_nw : q0 ∉ ws := fun hm' => by rw [(hws q0 hm').1] at hq0_nu; cases hq0_nu
          have hws' : ∀ q, q ∈ q0 :: ws →
              (Nat.lor used (Nat.land (getTable (chkMaskTable checks) mask256 256 c) freeMask)).testBit q = true ∧
              vecXor (rowVec picked) v q = true ∧ q < n := fun q hq => by
            cases List.mem_cons.mp hq with
            | inl heq =>
              subst heq; refine ⟨?_, hq0_xor, hq0_lt⟩
              change (used ||| _).testBit q = true; rw [Nat.testBit_or, hq0_fc]; simp
            | inr hm' =>
              refine ⟨?_, (hws q hm').2.1, (hws q hm').2.2⟩
              change (used ||| _).testBit q = true; rw [Nat.testBit_or, (hws q hm').1]; simp
          exact checkPackT_sound ht hker hm k _ w' l' rs' (q0 :: ws) (List.nodup_cons.mpr ⟨hq0_nw, hnd⟩) hws' (by simp; omega) hif
        · cases hif
      · cases hif
    cases l with
    | succ l' => exact hstep _ _ _ _ hok
    | zero => cases rs with | nil => cases hok | cons nw nrs => exact hstep _ _ _ _ hok

theorem checkBranchT_sound {n maxColDeg : Nat} {checks : List (List Nat)} {v : Vec}
    {picked : List Nat} {unsat rem : Nat}
    (ht : BitTablesValid n maxColDeg checks)
    (go : List Nat → Nat → Nat → Nat → Nat → List Nat → StepRes)
    (hgo : ∀ p u f w l rs, BitNodeMatch n checks v p u f rem → (go p u f w l rs).isOk = true → False) :
    ∀ (fuel packedCols freeMask w l : Nat) (rs : List Nat),
      BitNodeMatch n checks v picked unsat freeMask (rem + 1) →
      (∀ x, x ∈ unpackRowCols fuel packedCols → x < n) →
      (∃ q, q ∈ unpackRowCols fuel packedCols ∧ freeMask.testBit q = true ∧ v q = true) →
      (checkBranchT go (colMaskTable n checks) picked unsat freeMask fuel packedCols w l rs).isOk = true → False
  | 0, _, _, _, _, _, _, _, hex, _ => by rcases hex with ⟨_, hm', _⟩; cases hm'
  | fuel + 1, packedCols, freeMask, w, l, rs, hm, hall, hex, hok => by
    unfold checkBranchT at hok; unfold unpackRowCols at hall hex
    by_cases hc0 : Nat.land packedCols 511 = 0
    · have hc0b : (Nat.land packedCols 511 == 0) = true := beq_iff_eq.mpr hc0
      simp only [hc0b, ↓reduceIte] at hex; rcases hex with ⟨_, hm', _⟩; cases hm'
    · have hc0f : (Nat.land packedCols 511 == 0) = false := beq_false_of_ne hc0
      simp only [hc0f, Bool.false_eq_true, ↓reduceIte] at hok hall hex
      generalize Nat.land packedCols 511 - 1 = q at hok hall hex
      have hq_lt : q < n := hall q List.mem_cons_self
      have hall_rest : ∀ x, x ∈ unpackRowCols fuel (Nat.shiftRight packedCols 9) → x < n :=
        fun x hx => hall x (List.mem_cons_of_mem q hx)
      by_cases hf0 : (Nat.land freeMask (Nat.shiftLeft 1 q) == 0) = true
      · simp only [hf0, ↓reduceIte] at hok
        have hqf : freeMask.testBit q = false := (land_shiftLeft_one_eq_zero_iff freeMask q).mp hf0
        rcases hex with ⟨q', hq'm, hq'f, hq'v⟩
        have hne : q' ≠ q := fun h => by rw [h, hqf] at hq'f; cases hq'f
        have htail : q' ∈ unpackRowCols fuel (Nat.shiftRight packedCols 9) := by
          cases List.mem_cons.mp hq'm with | inl h => exact absurd h hne | inr h => exact h
        exact checkBranchT_sound ht go hgo fuel _ freeMask w l rs hm hall_rest ⟨q', htail, hq'f, hq'v⟩ hok
      · have hf0f : (Nat.land freeMask (Nat.shiftLeft 1 q) == 0) = false := Bool.eq_false_iff.mpr hf0
        simp only [hf0f, Bool.false_eq_true, ↓reduceIte] at hok
        have hq_free : freeMask.testBit q = true := by
          cases hb : freeMask.testBit q with | true => rfl | false => exact absurd ((land_shiftLeft_one_eq_zero_iff freeMask q).mpr hb) hf0
        cases hres : go (q :: picked) (Nat.xor unsat (getTable (colMaskTable n checks) mask128 128 q))
            (Nat.xor freeMask (Nat.shiftLeft 1 q)) w l rs with
        | fail => rw [hres] at hok; cases hok
        | ok w' l' rs' =>
          rw [hres] at hok
          by_cases hqv : v q = true
          · exact hgo _ _ _ w l rs (bitNodeMatch_step ht hm hq_lt hqv hq_free) (by rw [hres]; rfl)
          · have hqf : v q = false := Bool.eq_false_iff.mpr hqv
            rcases hex with ⟨q', hq'm, hq'f, hq'v⟩
            have hne : q' ≠ q := fun h => by rw [h, hqf] at hq'v; cases hq'v
            have htail : q' ∈ unpackRowCols fuel (Nat.shiftRight packedCols 9) := by
              cases List.mem_cons.mp hq'm with | inl h => exact absurd h hne | inr h => exact h
            have hq'f' : (Nat.xor freeMask (Nat.shiftLeft 1 q)).testBit q' = true := by
              rw [testBit_xor_shiftLeft_one]; simp [hne, hq'f]
            exact checkBranchT_sound ht go hgo fuel _ _ w' l' rs' (bitNodeMatch_ban hm hq_lt hqf hq_free)
              hall_rest ⟨q', htail, hq'f', hq'v⟩ hok

theorem checkTreeT_sound {n maxColDeg : Nat} {checks stabs : List (List Nat)}
    {basisTree : PackedTree} {pivots : List Nat} {v : Vec}
    (ht : BitTablesValid n maxColDeg checks) (hspan : TreeSpan (InRowspace stabs) 128 basisTree)
    (hlog : IsLogical n stabs checks v) (hcirc : IsCircuit n checks v) :
    ∀ (rem : Nat) (picked : List Nat) (unsat freeMask w l : Nat) (rs : List Nat),
      BitNodeMatch n checks v picked unsat freeMask rem →
      (checkTreeT (chkMaskTable checks) (chkColsTable checks) (colMaskTable n checks)
        basisTree pivots maxColDeg rem picked unsat freeMask w l rs).isOk = true → False
  | 0, picked, unsat, freeMask, w, l, rs, hm, hok => by
    unfold checkTreeT at hok
    generalize nextByteT w l rs = p at hok
    rcases p with ⟨op, w1, l1, rs1⟩; dsimp only at hok
    split at hok
    · split at hok
      · rename_i hne; exact bit_degree_prune_false ht hlog.2.1 hm (by simpa [hasMoreThanBits] using hne)
      · cases hok
    · split at hok
      · split at hok
        · rename_i hand; simp only [Bool.and_eq_true, beq_iff_eq] at hand
          exact bit_empty_unsat_false ht hspan hlog hcirc (hand.1 ▸ hm) hand.2
        · cases hok
      · cases hok
  | rem + 1, picked, unsat, freeMask, w, l, rs, hm, hok => by
    unfold checkTreeT at hok
    generalize nextByteT w l rs = p at hok
    rcases p with ⟨op, w1, l1, rs1⟩; dsimp only at hok
    split at hok
    · split at hok
      · rename_i hmore; exact bit_degree_prune_false ht hlog.2.1 hm hmore
      · cases hok
    · split at hok
      · split at hok
        · rename_i hand; simp only [Bool.and_eq_true, beq_iff_eq] at hand
          exact bit_empty_unsat_false ht hspan hlog hcirc (hand.1 ▸ hm) hand.2
        · cases hok
      · split at hok
        · generalize nextByteT w1 l1 rs1 = p2 at hok
          rcases p2 with ⟨c, w2, l2, rs2⟩; dsimp only at hok
          split at hok
          · rename_i hand; simp only [Bool.and_eq_true, beq_iff_eq] at hand; rw [testBitFast_eq] at hand
            rcases bit_free_in_unsat ht hlog.2.1 hm hand.1 with ⟨q, _, _, _, hfc, _⟩
            rw [hand.2, Nat.zero_testBit] at hfc; cases hfc
          · cases hok
        · split at hok
          · split at hok
            · rename_i hgt
              exact checkPackT_sound ht hlog.2.1 hm _ 0 w1 l1 rs1 [] List.nodup_nil (fun _ h => by cases h) (by simpa using hgt) hok
            · cases hok
          · split at hok
            · rename_i htb; rw [testBitFast_eq] at htb
              have hc_lt : op - 128 < checks.length := testBit_lt_of_true hm.unsat_lt htb
              rcases bit_free_in_unsat ht hlog.2.1 hm htb with ⟨q0, hq0_row, _, hq0_free, _, hq0_xor⟩
              have hq0_v : v q0 = true := by
                cases hv : v q0 with
                | true => rfl
                | false =>
                  cases hp : rowVec picked q0 with
                  | false => simp [vecXor, hp, hv] at hq0_xor
                  | true => have := hm.picked_sub q0 ((elemNat_eq_true_iff q0 picked).mp hp); rw [hv] at this; cases this
              have hmem_c : checks.getD (op - 128) [] ∈ checks := by
                rw [List.getD, List.getElem?_eq_getElem hc_lt]; exact List.getElem_mem hc_lt
              have hall : ∀ x, x ∈ unpackRowCols 6 (getTable (chkColsTable checks) mask54 54 (op - 128)) → x < n := by
                rw [ht.row_unpack _ hc_lt]; exact (ht.rows_valid _ hmem_c).2
              have hq0_u : q0 ∈ unpackRowCols 6 (getTable (chkColsTable checks) mask54 54 (op - 128)) := by
                rw [ht.row_unpack _ hc_lt]; exact hq0_row
              exact checkBranchT_sound ht
                (checkTreeT (chkMaskTable checks) (chkColsTable checks) (colMaskTable n checks) basisTree pivots maxColDeg rem)
                (fun p u f w' l' rs' hm' hr => checkTreeT_sound ht hspan hlog hcirc rem p u f w' l' rs' hm' hr)
                6 (getTable (chkColsTable checks) mask54 54 (op - 128)) freeMask w1 l1 rs1 hm hall ⟨q0, hq0_u, hq0_free, hq0_v⟩ hok
            · cases hok

end FoundryCore.RefuteTreeSound
