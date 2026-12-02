import FoundryCore.LogicalWitnessSound
import FoundryCore.RankCertSound
import FoundryCore.EquivariantPerm
import FoundryCore.EquivariantDual
import CampaignQldpcW6.Cert160
import CampaignQldpcW6.Cert160ExactX
namespace CampaignQldpcW6.Cert160Exact
open FoundryCore.Gf2Linear FoundryCore.LogicalWitnessSound FoundryCore.RankCertHelper FoundryCore.RankCertSound FoundryCore.EquivariantPerm FoundryCore.EquivariantDual CampaignQldpcW6.Cert160 CampaignQldpcW6.Cert160ExactX
def description : String := "Complete two-sided zero-cheat pure-kernel Lean 4 exact rank (k=8) and exact distance (d_X = d_Z = 14) certificate for [[160, 8, 14]] via C20 orbit quotienting and involutory ZX-duality."
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem cert160_zx_bij : isPermBijection 160 cert160ZxDual cert160ZxDual = true := by decide
theorem cert160_zx_xz : isMatrixPermMap 160 cert160ZxDual cert160Hx cert160Hz = true := by decide
theorem cert160_zx_zx : isMatrixPermMap 160 cert160ZxDual cert160Hz cert160Hx = true := by decide
theorem cert160_exact_distance_z_lower_bound : ∀ v : Vec, IsLogical 160 cert160Hz cert160Hx v → 14 ≤ hammingWeight 160 v := zx_duality_exact_distance cert160_zx_bij cert160_zx_xz cert160_zx_zx Cert160ExactX.exact_distance_x_lower_bound
theorem cert160_exact_distance_x : (∀ v : Vec, IsLogical 160 cert160Hx cert160Hz v → 14 ≤ hammingWeight 160 v) ∧ (IsLogical 160 cert160Hx cert160Hz (rowVec cert160LogicalX) ∧ hammingWeight 160 (rowVec cert160LogicalX) = 14) := ⟨Cert160ExactX.exact_distance_x_lower_bound, cert160_logical_x_is_logical⟩
theorem cert160_exact_distance_z : (∀ v : Vec, IsLogical 160 cert160Hz cert160Hx v → 14 ≤ hammingWeight 160 v) ∧ (IsLogical 160 cert160Hz cert160Hx (rowVec cert160LogicalZ) ∧ hammingWeight 160 (rowVec cert160LogicalZ) = 14) := ⟨cert160_exact_distance_z_lower_bound, cert160_logical_z_is_logical⟩
theorem cert160_exact_css_certificate : (HasExactRank cert160Hx cert160RankX.basis.length ∧ HasExactRank cert160Hz cert160RankZ.basis.length ∧ cert160RankX.basis.length + cert160RankZ.basis.length + 8 = 160) ∧ ((∀ v : Vec, IsLogical 160 cert160Hx cert160Hz v → 14 ≤ hammingWeight 160 v) ∧ (IsLogical 160 cert160Hx cert160Hz (rowVec cert160LogicalX) ∧ hammingWeight 160 (rowVec cert160LogicalX) = 14)) ∧ ((∀ v : Vec, IsLogical 160 cert160Hz cert160Hx v → 14 ≤ hammingWeight 160 v) ∧ (IsLogical 160 cert160Hz cert160Hx (rowVec cert160LogicalZ) ∧ hammingWeight 160 (rowVec cert160LogicalZ) = 14)) := ⟨cert160_exact_rank_and_k, cert160_exact_distance_x, cert160_exact_distance_z⟩
end CampaignQldpcW6.Cert160Exact
