import FoundryCore.LogicalWitnessSound
import FoundryCore.RankCertSound
import CampaignQldpcW6.Cert252Top1
import CampaignQldpcW6.Cert252Top1ExactX
import CampaignQldpcW6.Cert252Top1ExactZ

namespace CampaignQldpcW6.Cert252Top1Exact

open FoundryCore.Gf2Linear FoundryCore.LogicalWitnessSound FoundryCore.RankCertHelper FoundryCore.RankCertSound
open CampaignQldpcW6.Cert252Top1 CampaignQldpcW6.Cert252Top1ExactX CampaignQldpcW6.Cert252Top1ExactZ

def description : String :=
  "Complete two-sided zero-cheat pure-kernel Lean 4 exact rank (k=36) and exact minimum-distance theorem (d_X = 12, d_Z = 12) for [[252, 36, 12]] (keller_518 Z18)."

theorem cert252Top1_exact_distance_x :
    (∀ v : Vec, IsLogical 252 cert252Top1Hx cert252Top1Hz v → 12 ≤ hammingWeight 252 v) ∧
    (IsLogical 252 cert252Top1Hx cert252Top1Hz (rowVec cert252Top1LogicalX) ∧ hammingWeight 252 (rowVec cert252Top1LogicalX) = 12) :=
  ⟨Cert252Top1ExactX.exact_distance_x_lower_bound, cert252Top1_logical_x_is_logical⟩

theorem cert252Top1_exact_distance_z :
    (∀ v : Vec, IsLogical 252 cert252Top1Hz cert252Top1Hx v → 12 ≤ hammingWeight 252 v) ∧
    (IsLogical 252 cert252Top1Hz cert252Top1Hx (rowVec cert252Top1LogicalZ) ∧ hammingWeight 252 (rowVec cert252Top1LogicalZ) = 12) :=
  ⟨Cert252Top1ExactZ.exact_distance_z_lower_bound, cert252Top1_logical_z_is_logical⟩

theorem cert252Top1_exact_css_certificate :
    (HasExactRank cert252Top1Hx cert252Top1RankX.basis.length ∧
     HasExactRank cert252Top1Hz cert252Top1RankZ.basis.length ∧
     cert252Top1RankX.basis.length + cert252Top1RankZ.basis.length + 36 = 252) ∧
    ((∀ v : Vec, IsLogical 252 cert252Top1Hx cert252Top1Hz v → 12 ≤ hammingWeight 252 v) ∧
     (IsLogical 252 cert252Top1Hx cert252Top1Hz (rowVec cert252Top1LogicalX) ∧ hammingWeight 252 (rowVec cert252Top1LogicalX) = 12)) ∧
    ((∀ v : Vec, IsLogical 252 cert252Top1Hz cert252Top1Hx v → 12 ≤ hammingWeight 252 v) ∧
     (IsLogical 252 cert252Top1Hz cert252Top1Hx (rowVec cert252Top1LogicalZ) ∧ hammingWeight 252 (rowVec cert252Top1LogicalZ) = 12)) :=
  ⟨cert252Top1_exact_rank_and_k, cert252Top1_exact_distance_x, cert252Top1_exact_distance_z⟩

end CampaignQldpcW6.Cert252Top1Exact
