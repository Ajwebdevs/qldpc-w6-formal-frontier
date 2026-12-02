import FoundryCore.ExactBbFinal
import CampaignQldpcW6.Cert154

namespace CampaignQldpcW6.Cert154ExactX

open FoundryCore.Gf2Linear FoundryCore.ExactBbCore FoundryCore.ExactBbFinal
open CampaignQldpcW6.Cert154

def description : String :=
  "Zero-cheat pure-kernel Lean 4 exact X minimum-distance lower bound (d_X >= 9) for [[154, 22, 9]] over all 2^154 binary vectors."

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem cert154_trees_x : verifyTreesConsistent 154 cert154Hz 3 = true := by decide
theorem cert154_shift_hz : isShiftInvariantMatrix 154 11 cert154Hz = true := by decide
theorem cert154_shift_hx : isShiftInvariantMatrix 154 11 cert154Hx = true := by decide

theorem cert154_refute_x_all :
    refuteBlockRange cert154Hz cert154RankX.basis cert154RankX.pivots 11 3 8 0 14 = true := by decide

theorem cert154_exact_distance_x_lower_bound :
    ∀ v : Vec, IsLogical 154 cert154Hx cert154Hz v → 9 ≤ hammingWeight 154 v :=
  refute_blocks_exact_lower_bound (numBlocks := 14) rfl (by decide)
    cert154_trees_x cert154_shift_hz cert154_shift_hx cert154_rank_x_valid
    (fun b hb => refuteBlockRange_mem cert154_refute_x_all (Nat.zero_le b) (by omega))

end CampaignQldpcW6.Cert154ExactX
