import FoundryCore.ExactBbFinal
import CampaignQldpcW6.Cert154

namespace CampaignQldpcW6.Cert154ExactZ

open FoundryCore.Gf2Linear FoundryCore.ExactBbCore FoundryCore.ExactBbFinal
open CampaignQldpcW6.Cert154

def description : String :=
  "Zero-cheat pure-kernel Lean 4 exact Z minimum-distance lower bound (d_Z >= 9) for [[154, 22, 9]] over all 2^154 binary vectors."

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem cert154_trees_z : verifyTreesConsistent 154 cert154Hx 3 = true := by decide
theorem cert154_shift_hx_z : isShiftInvariantMatrix 154 11 cert154Hx = true := by decide
theorem cert154_shift_hz_z : isShiftInvariantMatrix 154 11 cert154Hz = true := by decide

theorem cert154_refute_z_all :
    refuteBlockRange cert154Hx cert154RankZ.basis cert154RankZ.pivots 11 3 8 0 14 = true := by decide

theorem cert154_exact_distance_z_lower_bound :
    ∀ v : Vec, IsLogical 154 cert154Hz cert154Hx v → 9 ≤ hammingWeight 154 v :=
  refute_blocks_exact_lower_bound (numBlocks := 14) rfl (by decide)
    cert154_trees_z cert154_shift_hx_z cert154_shift_hz_z cert154_rank_z_valid
    (fun b hb => refuteBlockRange_mem cert154_refute_z_all (Nat.zero_le b) (by omega))

end CampaignQldpcW6.Cert154ExactZ
