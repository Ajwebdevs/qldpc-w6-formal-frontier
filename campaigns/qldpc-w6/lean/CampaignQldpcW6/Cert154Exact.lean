import FoundryCore.LogicalWitnessSound
import FoundryCore.RankCertSound
import CampaignQldpcW6.Cert154ExactX
import CampaignQldpcW6.Cert154ExactZ

namespace CampaignQldpcW6.Cert154Exact

open FoundryCore.Gf2Linear FoundryCore.LogicalWitnessSound FoundryCore.RankCertHelper FoundryCore.RankCertSound
open CampaignQldpcW6.Cert154 CampaignQldpcW6.Cert154ExactX CampaignQldpcW6.Cert154ExactZ

def description : String :=
  "Complete two-sided zero-cheat pure-kernel Lean 4 exact rank, logical dimension k=22, and exact minimum-distance theorem (d_X = 9, d_Z = 9) for [[154, 22, 9]] (6x14 Z_11)."

set_option maxRecDepth 4096

theorem cert154_exact_rank_and_k :
    HasExactRank cert154Hx cert154RankX.basis.length ∧
    HasExactRank cert154Hz cert154RankZ.basis.length ∧
    cert154RankX.basis.length + cert154RankZ.basis.length + 22 = 154 :=
  css_dimension_exact_of_certs cert154_rank_x_valid cert154_rank_z_valid cert154_dimension_exact

def cert154DualForX : List Nat := [0, 2, 3, 7, 8, 9, 11, 12, 13, 14, 17, 23, 28, 29, 30, 64, 91, 143]
def cert154DualForZ : List Nat := [6, 10, 19, 20, 26, 32, 37, 39, 45, 50, 56, 66, 117]

theorem cert154_dual_x_check : checkDualWitness 154 cert154Hx cert154Hz cert154LogicalX cert154DualForX = true := by decide
theorem cert154_dual_z_check : checkDualWitness 154 cert154Hz cert154Hx cert154LogicalZ cert154DualForZ = true := by decide

theorem cert154_exact_distance_x :
    (∀ v : Vec, IsLogical 154 cert154Hx cert154Hz v → 9 ≤ hammingWeight 154 v) ∧
    (IsLogical 154 cert154Hx cert154Hz (rowVec cert154LogicalX) ∧ hammingWeight 154 (rowVec cert154LogicalX) = 9) :=
  ⟨cert154_exact_distance_x_lower_bound, checkDualWitness_sound cert154_dual_x_check⟩

theorem cert154_exact_distance_z :
    (∀ v : Vec, IsLogical 154 cert154Hz cert154Hx v → 9 ≤ hammingWeight 154 v) ∧
    (IsLogical 154 cert154Hz cert154Hx (rowVec cert154LogicalZ) ∧ hammingWeight 154 (rowVec cert154LogicalZ) = 9) :=
  ⟨cert154_exact_distance_z_lower_bound, checkDualWitness_sound cert154_dual_z_check⟩

theorem cert154_exact_css_certificate :
    (HasExactRank cert154Hx cert154RankX.basis.length ∧
     HasExactRank cert154Hz cert154RankZ.basis.length ∧
     cert154RankX.basis.length + cert154RankZ.basis.length + 22 = 154) ∧
    ((∀ v : Vec, IsLogical 154 cert154Hx cert154Hz v → 9 ≤ hammingWeight 154 v) ∧
     (IsLogical 154 cert154Hx cert154Hz (rowVec cert154LogicalX) ∧ hammingWeight 154 (rowVec cert154LogicalX) = 9)) ∧
    ((∀ v : Vec, IsLogical 154 cert154Hz cert154Hx v → 9 ≤ hammingWeight 154 v) ∧
     (IsLogical 154 cert154Hz cert154Hx (rowVec cert154LogicalZ) ∧ hammingWeight 154 (rowVec cert154LogicalZ) = 9)) :=
  ⟨cert154_exact_rank_and_k, cert154_exact_distance_x, cert154_exact_distance_z⟩

end CampaignQldpcW6.Cert154Exact
