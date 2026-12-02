import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbHelper
import FoundryCore.ExactBbDfsProof

namespace FoundryCore.LogicalWitnessSound

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.RowspaceCertSound
open FoundryCore.ExactBbHelper FoundryCore.ExactBbDfsProof

def description : String :=
  "First-principles upper-bound soundness proving IsLogical n stabs checks (rowVec wit) and exact hammingWeight via a single orthogonal dual vector."

theorem inRowspace_implies_dotRow_false {stabs : List (List Nat)} {dual : List Nat} {v : Vec}
    (hortho : ∀ r, r ∈ stabs → dotRow (rowVec r) dual = false)
    (hv : InRowspace stabs v) : dotRow v dual = false := by
  induction hv with
  | zero => exact dotRowAcc_false_of_all_false vecZero false dual (fun _ _ => rfl)
  | xorRow r hr w _ ih => rw [dotRow_vecXor, hortho r hr, ih]; rfl

theorem not_inRowspace_of_dual {stabs : List (List Nat)} {dual : List Nat} {v : Vec}
    (hortho : ∀ r, r ∈ stabs → dotRow (rowVec r) dual = false)
    (hodd : dotRow v dual = true) : ¬ InRowspace stabs v := fun hv => by
  have hf := inRowspace_implies_dotRow_false hortho hv
  rw [hf] at hodd; cases hodd

def checkDualWitness (n : Nat) (stabs checks : List (List Nat)) (wit dual : List Nat) : Bool :=
  isStrictlySortedBelow n wit &&
    checks.all (fun r => !(dotRow (rowVec wit) r)) &&
    stabs.all (fun r => !(dotRow (rowVec r) dual)) &&
    dotRow (rowVec wit) dual

theorem checkDualWitness_sound {n : Nat} {stabs checks : List (List Nat)} {wit dual : List Nat}
    (h : checkDualWitness n stabs checks wit dual = true) :
    IsLogical n stabs checks (rowVec wit) ∧ hammingWeight n (rowVec wit) = wit.length := by
  unfold checkDualWitness at h
  simp only [Bool.and_eq_true] at h
  rcases strictlySorted_implies_nodup_and_lt n wit h.1.1.1 with ⟨hnd, hlt⟩
  have hsup : IsSupportedBelow n (rowVec wit) := fun q hq => hlt q ((elemNat_eq_true_iff q wit).mp hq)
  have hker : InKernel checks (rowVec wit) := fun r hr => by
    have h1 := List.all_eq_true.mp h.1.1.2 r hr; cases h2 : dotRow (rowVec wit) r <;> simp_all
  have hortho : ∀ r, r ∈ stabs → dotRow (rowVec r) dual = false := fun r hr => by
    have h1 := List.all_eq_true.mp h.1.2 r hr; cases h2 : dotRow (rowVec r) dual <;> simp_all
  have hnot : ¬ InRowspace stabs (rowVec wit) := not_inRowspace_of_dual hortho h.2
  have hle1 : wit.length ≤ hammingWeight n (rowVec wit) :=
    nodup_length_le_of_subset hnd (fun q hq =>
      List.mem_filter.mpr ⟨List.mem_range.mpr (hlt q hq), (elemNat_eq_true_iff q wit).mpr hq⟩)
  have hle2 : hammingWeight n (rowVec wit) ≤ wit.length :=
    nodup_length_le_of_subset (filter_nodup (List.range n) List.nodup_range) (fun q hq =>
      (elemNat_eq_true_iff q wit).mp (List.mem_filter.mp hq).2)
  exact ⟨⟨hsup, hker, hnot⟩, by omega⟩

end FoundryCore.LogicalWitnessSound
