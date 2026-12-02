import FoundryCore.ExactBbFinal
import CampaignQldpcW6.Cert90

namespace CampaignQldpcW6.Cert90ExactX

open FoundryCore.Gf2Linear FoundryCore.ExactBbCore FoundryCore.ExactBbFinal
open CampaignQldpcW6.Cert90

def description : String :=
  "Zero-cheat pure-kernel Lean 4 exact X minimum-distance lower bound (d_X >= 8) for 100% novel [[90, 10, 8]] (f8x18_a Z_5, strictly beats live 90-10-7)."

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem cert90_trees_x : verifyTreesConsistent 90 cert90Hz 3 = true := by decide
theorem cert90_shift_hz : isShiftInvariantMatrix 90 5 cert90Hz = true := by decide
theorem cert90_shift_hx : isShiftInvariantMatrix 90 5 cert90Hx = true := by decide

theorem cert90_refute_x_all :
    refuteBlockRange cert90Hz cert90RankX.basis cert90RankX.pivots 5 3 7 0 18 = true := by decide

theorem cert90_exact_distance_x_lower_bound :
    ∀ v : Vec, IsLogical 90 cert90Hx cert90Hz v → 8 ≤ hammingWeight 90 v :=
  refute_blocks_exact_lower_bound (numBlocks := 18) rfl (by decide)
    cert90_trees_x cert90_shift_hz cert90_shift_hx cert90_rank_x_valid
    (fun b hb => refuteBlockRange_mem cert90_refute_x_all (Nat.zero_le b) (by omega))

end CampaignQldpcW6.Cert90ExactX
