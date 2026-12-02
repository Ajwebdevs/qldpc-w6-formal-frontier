import FoundryCore.ExactBbFinal
import CampaignQldpcW6.Cert90

namespace CampaignQldpcW6.Cert90ExactZ

open FoundryCore.Gf2Linear FoundryCore.ExactBbCore FoundryCore.ExactBbFinal
open CampaignQldpcW6.Cert90

def description : String :=
  "Zero-cheat pure-kernel Lean 4 exact Z minimum-distance lower bound (d_Z >= 8) for 100% novel [[90, 10, 8]] (f8x18_a Z_5, strictly beats live 90-10-7)."

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem cert90_trees_z : verifyTreesConsistent 90 cert90Hx 3 = true := by decide
theorem cert90_shift_hx_z : isShiftInvariantMatrix 90 5 cert90Hx = true := by decide
theorem cert90_shift_hz_z : isShiftInvariantMatrix 90 5 cert90Hz = true := by decide

theorem cert90_refute_z_all :
    refuteBlockRange cert90Hx cert90RankZ.basis cert90RankZ.pivots 5 3 7 0 18 = true := by decide

theorem cert90_exact_distance_z_lower_bound :
    ∀ v : Vec, IsLogical 90 cert90Hz cert90Hx v → 8 ≤ hammingWeight 90 v :=
  refute_blocks_exact_lower_bound (numBlocks := 18) rfl (by decide)
    cert90_trees_z cert90_shift_hx_z cert90_shift_hz_z cert90_rank_z_valid
    (fun b hb => refuteBlockRange_mem cert90_refute_z_all (Nat.zero_le b) (by omega))

end CampaignQldpcW6.Cert90ExactZ
