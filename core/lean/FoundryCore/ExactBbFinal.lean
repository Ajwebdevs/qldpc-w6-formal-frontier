import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbCore
import FoundryCore.ExactBbDfsSound
import FoundryCore.ExactBbSound
import FoundryCore.ExactBbTheorem
import FoundryCore.ExactBbShiftInv

namespace FoundryCore.ExactBbFinal

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.RowspaceCertSound
open FoundryCore.ExactBbCore FoundryCore.ExactBbDfsSound FoundryCore.ExactBbSound
open FoundryCore.ExactBbTheorem FoundryCore.ExactBbShiftInv

def description : String :=
  "Top-level pure-kernel theorem refute_blocks_exact_lower_bound proving exact minimum CSS distance d >= maxWeight + 1 over all binary vectors."

theorem exists_min_true {v : Vec} (hex : ∃ q, v q = true) :
    ∃ qmin, v qmin = true ∧ ∀ q, v q = true → qmin ≤ q := by
  have haux : ∀ k : Nat, v k = true → ∃ qmin, v qmin = true ∧ ∀ q, v q = true → qmin ≤ q := by
    intro k; refine Nat.strongRecOn k ?_; intro m ih hm
    by_cases hlt : ∃ j, j < m ∧ v j = true
    · rcases hlt with ⟨j, hjm, hvj⟩; exact ih j hjm hvj
    · refine ⟨m, hm, fun q hq => Classical.byContradiction fun hng => hlt ⟨q, Nat.lt_of_not_ge hng, hq⟩⟩
  rcases hex with ⟨q0, hq0⟩; exact haux q0 hq0

theorem refute_blocks_exact_lower_bound {n period numBlocks maxColDeg maxWeight : Nat}
    {checks stabs : List (List Nat)} {basis pivots basisFromRows rowsFromBasis : List Nat}
    (hn : n = numBlocks * period) (hposW : 0 < maxWeight)
    (htrees : verifyTreesConsistent n checks maxColDeg = true)
    (hshiftC : isShiftInvariantMatrix n period checks = true)
    (hshiftS : isShiftInvariantMatrix n period stabs = true)
    (hrank : verifyBitRowspaceBasis n stabs basis pivots basisFromRows rowsFromBasis = true)
    (hblocks : ∀ b, b < numBlocks →
      refuteDfs (buildListTree 7 checks) (buildColChecksTree checks)
        (buildPackedTree 7 (basis.map (expandBitsToBytes 8))) pivots maxColDeg
        (b * period + 1) (maxWeight - 1) [b * period]
        (getListTree (buildColChecksTree checks) (b * period)) [] = true) :
    ∀ v : Vec, IsLogical n stabs checks v → maxWeight + 1 ≤ hammingWeight n v := by
  have hp : 0 < period := by unfold isShiftInvariantMatrix at hshiftC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hshiftC; exact hshiftC.1.1
  have ht := verifyTreesConsistent_sound htrees
  have hspan := verifyBitRowspaceBasis_implies_basisTree_span hrank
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
  have hv'_min : ∀ q, v' q = true → b * period ≤ q := by
    intro q hq
    have hdiv_le : b ≤ shiftQubit period (period - (period - s) % period) q / period := Nat.div_le_div_right (hqmin_le _ hq)
    rw [(shiftQubit_div_mod hp).1] at hdiv_le
    have h1 : b * period ≤ q / period * period := Nat.mul_le_mul_right period hdiv_le
    have h2 : q / period * period + q % period = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q period
    omega
  have hroot_lt : b * period < n := by
    rw [hn]; have := Nat.mul_le_mul_right period (Nat.succ_le_of_lt hb_lt); rw [Nat.succ_mul] at this; omega
  exact refuteDfs_sound ht hspan hv'_log hv'_circ (maxWeight - 1) [b * period] _ []
    (root_nodeMatch ht hroot_lt hv'_root hv'_min (hv'_wt ▸ hwt) hposW) (hblocks b hb_lt)

theorem refuteBlockRange_mem {checks : List (List Nat)} {basis pivots : List Nat}
    {period maxColDeg maxWeight startBlock countBlocks b : Nat}
    (h : refuteBlockRange checks basis pivots period maxColDeg maxWeight startBlock countBlocks = true)
    (hlo : startBlock ≤ b) (hhi : b < startBlock + countBlocks) :
    refuteDfs (buildListTree 7 checks) (buildColChecksTree checks)
      (buildPackedTree 7 (basis.map (expandBitsToBytes 8))) pivots maxColDeg
      (b * period + 1) (maxWeight - 1) [b * period]
      (getListTree (buildColChecksTree checks) (b * period)) [] = true := by
  have h1 := List.all_eq_true.mp h (b - startBlock) (List.mem_range.mpr (by omega))
  simpa [show startBlock + (b - startBlock) = b by omega] using h1

end FoundryCore.ExactBbFinal
