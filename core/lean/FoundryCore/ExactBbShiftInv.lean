import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbCore
import FoundryCore.ExactBbHelper
import FoundryCore.ExactBbDfsProof
import FoundryCore.ExactBbTheorem

namespace FoundryCore.ExactBbShiftInv

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.RowspaceCertSound
open FoundryCore.ExactBbCore FoundryCore.ExactBbHelper FoundryCore.ExactBbDfsProof
open FoundryCore.ExactBbTheorem

def description : String :=
  "Proves cyclic-shift invariance of InRowspace, InKernel, and IsLogical for period-lifted CSS parity-check matrices."

theorem shiftVec_period (p : Nat) (v : Vec) : shiftVec p p v = v := by
  funext q; simp [shiftVec, shiftQubit_period]

theorem shiftVec_add {p s1 s2 : Nat} (hp : 0 < p) (v : Vec) :
    shiftVec p (s1 + s2) v = shiftVec p s2 (shiftVec p s1 v) := by
  induction s2 with
  | zero => simp [shiftVec_zero]
  | succ k ih => rw [Nat.add_succ, shiftVec_step hp, ih, ← shiftVec_step hp]

theorem shiftVec_mod {p s : Nat} (v : Vec) : shiftVec p s v = shiftVec p (s % p) v := by
  funext q; simp [shiftVec]

theorem shiftVec1_rowVec {p : Nat} (hp : 0 < p) {r r' : List Nat}
    (hnd : r.Nodup) (hm : rowMatchesShift p r r' = true) :
    shiftVec p 1 (rowVec r) = rowVec r' := by
  funext q; have hiff := rowMatchesShift_mem_iff hp hnd hm q; simp only [shiftVec, rowVec]
  by_cases hq : q ∈ r'
  · rw [(elemNat_eq_true_iff q r').mpr hq, (elemNat_eq_true_iff _ r).mpr (hiff.mp hq)]
  · have hf1 : elemNat q r' = false := Bool.eq_false_iff.mpr fun h => hq ((elemNat_eq_true_iff q r').mp h)
    have hf2 : elemNat (shiftQubit p (p - 1 % p) q) r = false :=
      Bool.eq_false_iff.mpr fun h => hq (hiff.mpr ((elemNat_eq_true_iff _ r).mp h))
    rw [hf1, hf2]

theorem dotRow_shiftVec1 {p : Nat} (hp : 0 < p) {r r' : List Nat}
    (hnd : r.Nodup) (hnd' : r'.Nodup) (hm : rowMatchesShift p r r' = true) (v : Vec) :
    dotRow (shiftVec p 1 v) r' = dotRow v r := by
  rw [dotRow_eq_filter_parity, dotRow_eq_filter_parity]
  have hiff := rowMatchesShift_mem_iff hp hnd hm
  have h1lt : 1 % p ≤ p := Nat.le_of_lt (Nat.mod_lt 1 hp)
  have hle1 : (r.filter v).length ≤ (r'.filter (shiftVec p 1 v)).length := by
    have hndm := map_shiftQubit_nodup (s := 1 % p) hp (filter_nodup (p := v) r hnd)
    have hle := nodup_length_le_of_subset (ys := r'.filter (shiftVec p 1 v)) hndm (fun q hq => by
      rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩; rcases List.mem_filter.mp hx with ⟨hxr, hxv⟩
      refine List.mem_filter.mpr ⟨(hiff _).mpr ?_, ?_⟩
      · rw [(shiftQubit_cancel hp h1lt).1]; exact hxr
      · unfold shiftVec; rw [(shiftQubit_cancel hp h1lt).1]; exact hxv)
    simpa [List.length_map] using hle
  have hle2 : (r'.filter (shiftVec p 1 v)).length ≤ (r.filter v).length := by
    have hndm := map_shiftQubit_nodup (s := p - 1 % p) hp (filter_nodup (p := shiftVec p 1 v) r' hnd')
    have hle := nodup_length_le_of_subset (ys := r.filter v) hndm (fun q hq => by
      rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩; rcases List.mem_filter.mp hx with ⟨hxr', hxv⟩
      exact List.mem_filter.mpr ⟨(hiff x).mp hxr', hxv⟩)
    simpa [List.length_map] using hle
  have heq : (r'.filter (shiftVec p 1 v)).length = (r.filter v).length := by omega
  rw [heq]

theorem shiftVec1_preserves_inRowspace {n p : Nat} {rows : List (List Nat)}
    (hinv : isShiftInvariantMatrix n p rows = true) {v : Vec} (hv : InRowspace rows v) :
    InRowspace rows (shiftVec p 1 v) := by
  unfold isShiftInvariantMatrix at hinv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hinv
  have hp := hinv.1.1; have hall := List.all_eq_true.mp hinv.1.2; have hshift := List.all_eq_true.mp hinv.2
  induction hv with
  | zero => exact InRowspace.zero
  | xorRow r hr w _ ih =>
    rcases List.any_eq_true.mp (hshift r hr) with ⟨r', hr', hm⟩
    have hnd := (strictlySorted_implies_nodup_and_lt n r (hall r hr)).1
    have hvec : shiftVec p 1 (vecXor (rowVec r) w) = vecXor (rowVec r') (shiftVec p 1 w) := funext fun q => by
      have h1 := congrFun (shiftVec1_rowVec hp hnd hm) q
      simpa [shiftVec, vecXor] using congrArg (fun b => xor b (shiftVec p 1 w q)) h1
    rw [hvec]; exact InRowspace.xorRow r' hr' _ ih

theorem shiftVec_preserves_inRowspace {n p : Nat} {rows : List (List Nat)}
    (hinv : isShiftInvariantMatrix n p rows = true) (s : Nat) {v : Vec} (hv : InRowspace rows v) :
    InRowspace rows (shiftVec p s v) := by
  have hp : 0 < p := by unfold isShiftInvariantMatrix at hinv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hinv; exact hinv.1.1
  induction s with
  | zero => rw [shiftVec_zero]; exact hv
  | succ k ih => rw [shiftVec_step hp]; exact shiftVec1_preserves_inRowspace hinv ih

theorem shiftVec_prev_preserves_inKernel {n p : Nat} {checks : List (List Nat)}
    (hinv : isShiftInvariantMatrix n p checks = true) {v : Vec} (hv : InKernel checks v) :
    InKernel checks (shiftVec p (p - 1) v) := by
  unfold isShiftInvariantMatrix at hinv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hinv
  have hp := hinv.1.1; have hall := List.all_eq_true.mp hinv.1.2; have hshift := List.all_eq_true.mp hinv.2
  intro r hr; rcases List.any_eq_true.mp (hshift r hr) with ⟨r', hr', hm⟩
  have h1 := dotRow_shiftVec1 hp (strictlySorted_implies_nodup_and_lt n r (hall r hr)).1
    (strictlySorted_implies_nodup_and_lt n r' (hall r' hr')).1 hm (shiftVec p (p - 1) v)
  have hcomp : shiftVec p 1 (shiftVec p (p - 1) v) = v := by
    rw [← shiftVec_add hp, show p - 1 + 1 = p by omega, shiftVec_period]
  rw [hcomp] at h1; rw [← h1]; exact hv r' hr'

theorem shiftVec_preserves_inKernel {n p : Nat} {checks : List (List Nat)}
    (hinv : isShiftInvariantMatrix n p checks = true) (s : Nat) {v : Vec} (hv : InKernel checks v) :
    InKernel checks (shiftVec p s v) := by
  have hp : 0 < p := by unfold isShiftInvariantMatrix at hinv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hinv; exact hinv.1.1
  have hiter : ∀ k : Nat, InKernel checks (shiftVec p (k * (p - 1)) v) := by
    intro k; induction k with
    | zero => simpa [shiftVec_zero] using hv
    | succ j ih => rw [Nat.succ_mul, shiftVec_add hp]; exact shiftVec_prev_preserves_inKernel hinv ih
  have hcong : shiftVec p s v = shiftVec p ((p - s % p) * (p - 1)) v := by
    rw [shiftVec_mod (s := s), shiftVec_mod (s := (p - s % p) * (p - 1))]
    have hlt : s % p < p := Nat.mod_lt s hp
    have heq : (p - s % p) * (p - 1) % p = s % p := by
      have hmul : (p - s % p) * (p - 1) + (p - s % p) = (p - s % p) * p := by
        calc (p - s % p) * (p - 1) + (p - s % p)
          _ = (p - s % p) * (p - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (p - s % p) * p := by rw [show p - 1 + 1 = p by omega]
      have h1 : ((p - s % p) * (p - 1) + (p - s % p)) % p = 0 := by rw [hmul, Nat.mul_mod_left]
      have h2 : (p - s % p) * (p - 1) % p < p := Nat.mod_lt _ hp
      by_cases hz : s % p = 0
      · rw [hz, Nat.sub_zero, Nat.mul_mod_right]
      · have hmodk : (p - s % p) % p = p - s % p := Nat.mod_eq_of_lt (by omega)
        rw [Nat.add_mod, hmodk] at h1
        by_cases hsum : (p - s % p) * (p - 1) % p + (p - s % p) < p
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have hsub : ((p - s % p) * (p - 1) % p + (p - s % p)) % p =
              (p - s % p) * (p - 1) % p + (p - s % p) - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h1; omega
    rw [heq]
  rw [hcong]; exact hiter (p - s % p)

theorem shiftVec_preserves_isLogical {n numBlocks p : Nat} {stabs checks : List (List Nat)}
    (hn : n = numBlocks * p) (hshiftC : isShiftInvariantMatrix n p checks = true)
    (hshiftS : isShiftInvariantMatrix n p stabs = true) (s : Nat) {v : Vec}
    (hv : IsLogical n stabs checks v) : IsLogical n stabs checks (shiftVec p s v) := by
  have hp : 0 < p := by unfold isShiftInvariantMatrix at hshiftC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hshiftC; exact hshiftC.1.1
  have hlt : s % p ≤ p := Nat.le_of_lt (Nat.mod_lt s hp)
  refine ⟨fun q hq => ?_, shiftVec_preserves_inKernel hshiftC s hv.2.1, fun hin => ?_⟩
  · have hback := shiftQubit_lt (numBlocks := numBlocks) (s := s % p) hp (hn ▸ hv.1 _ hq)
    rw [(shiftQubit_cancel hp hlt).2] at hback; exact hn ▸ hback
  · have hin' := shiftVec_preserves_inRowspace hshiftS (p - s % p) hin
    rw [← shiftVec_add hp, shiftVec_mod (s := s + (p - s % p))] at hin'
    have hzero : (s + (p - s % p)) % p = 0 := by
      have h1 : s % p < p := Nat.mod_lt s hp; rw [Nat.add_mod]
      by_cases hz : s % p = 0
      · simp [hz]
      · rw [Nat.mod_eq_of_lt (by omega : p - s % p < p), show s % p + (p - s % p) = p by omega, Nat.mod_self]
    rw [hzero, shiftVec_zero] at hin'; exact hv.2.2 hin'

end FoundryCore.ExactBbShiftInv
