import FoundryCore.LogicalWitnessSound
import FoundryCore.RankCertSound
import CampaignQldpcW6.Cert90ExactX
import CampaignQldpcW6.Cert90ExactZ

namespace CampaignQldpcW6.Cert90Exact

open FoundryCore.Gf2Linear FoundryCore.LogicalWitnessSound FoundryCore.RankCertHelper FoundryCore.RankCertSound
open CampaignQldpcW6.Cert90 CampaignQldpcW6.Cert90ExactX CampaignQldpcW6.Cert90ExactZ

def description : String :=
  "Complete two-sided zero-cheat pure-kernel Lean 4 exact rank, logical dimension k=10, and exact minimum-distance theorem (d_X = 8, d_Z = 8) for [[90, 10, 8]] (f8x18_a Z_5)."

set_option maxRecDepth 4096

theorem cert90_exact_rank_and_k :
    HasExactRank cert90Hx cert90RankX.basis.length ∧
    HasExactRank cert90Hz cert90RankZ.basis.length ∧
    cert90RankX.basis.length + cert90RankZ.basis.length + 10 = 90 :=
  css_dimension_exact_of_certs cert90_rank_x_valid cert90_rank_z_valid cert90_dimension_exact

def cert90DualForX : List Nat := [1, 2, 6, 8, 9, 11, 14, 19, 25, 31, 34, 37, 52]
def cert90DualForZ : List Nat := [1, 2, 4, 8, 9, 11, 16, 19, 20, 33, 36, 39, 55]

theorem cert90_dual_x_check : checkDualWitness 90 cert90Hx cert90Hz cert90LogicalX cert90DualForX = true := by decide
theorem cert90_dual_z_check : checkDualWitness 90 cert90Hz cert90Hx cert90LogicalZ cert90DualForZ = true := by decide

theorem cert90_exact_distance_x :
    (∀ v : Vec, IsLogical 90 cert90Hx cert90Hz v → 8 ≤ hammingWeight 90 v) ∧
    (IsLogical 90 cert90Hx cert90Hz (rowVec cert90LogicalX) ∧ hammingWeight 90 (rowVec cert90LogicalX) = 8) :=
  ⟨cert90_exact_distance_x_lower_bound, checkDualWitness_sound cert90_dual_x_check⟩

theorem cert90_exact_distance_z :
    (∀ v : Vec, IsLogical 90 cert90Hz cert90Hx v → 8 ≤ hammingWeight 90 v) ∧
    (IsLogical 90 cert90Hz cert90Hx (rowVec cert90LogicalZ) ∧ hammingWeight 90 (rowVec cert90LogicalZ) = 8) :=
  ⟨cert90_exact_distance_z_lower_bound, checkDualWitness_sound cert90_dual_z_check⟩

theorem cert90_exact_css_certificate :
    (HasExactRank cert90Hx cert90RankX.basis.length ∧
     HasExactRank cert90Hz cert90RankZ.basis.length ∧
     cert90RankX.basis.length + cert90RankZ.basis.length + 10 = 90) ∧
    ((∀ v : Vec, IsLogical 90 cert90Hx cert90Hz v → 8 ≤ hammingWeight 90 v) ∧
     (IsLogical 90 cert90Hx cert90Hz (rowVec cert90LogicalX) ∧ hammingWeight 90 (rowVec cert90LogicalX) = 8)) ∧
    ((∀ v : Vec, IsLogical 90 cert90Hz cert90Hx v → 8 ≤ hammingWeight 90 v) ∧
     (IsLogical 90 cert90Hz cert90Hx (rowVec cert90LogicalZ) ∧ hammingWeight 90 (rowVec cert90LogicalZ) = 8)) :=
  ⟨cert90_exact_rank_and_k, cert90_exact_distance_x, cert90_exact_distance_z⟩

end CampaignQldpcW6.Cert90Exact
