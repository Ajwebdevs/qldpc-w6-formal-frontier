import FoundryCore.ExactBbCore
import FoundryCore.RefuteTreeCore
import FoundryCore.RefuteTreeFinal
import CampaignQldpcW6.Cert252Top1
import CampaignQldpcW6.Cert252Top1XB00C0
import CampaignQldpcW6.Cert252Top1XB00C1
import CampaignQldpcW6.Cert252Top1XB00C2
import CampaignQldpcW6.Cert252Top1XB00C3
import CampaignQldpcW6.Cert252Top1XB00C4
import CampaignQldpcW6.Cert252Top1XB01C0
import CampaignQldpcW6.Cert252Top1XB01C1
import CampaignQldpcW6.Cert252Top1XB01C2
import CampaignQldpcW6.Cert252Top1XB01C3
import CampaignQldpcW6.Cert252Top1XB02
import CampaignQldpcW6.Cert252Top1XB03
import CampaignQldpcW6.Cert252Top1XB04
import CampaignQldpcW6.Cert252Top1XTail
namespace CampaignQldpcW6.Cert252Top1ExactX
open FoundryCore.Gf2Linear FoundryCore.ExactBbCore FoundryCore.RefuteTreeCore FoundryCore.RefuteTreeFinal CampaignQldpcW6.Cert252Top1
def description : String := "Zero-cheat pure-kernel Lean 4 exact X minimum-distance lower bound (d_X >= 12) for Cert252Top1."
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem tablesValid : verifyBitTables 252 3 cert252Top1Hz = true := by decide
theorem shiftChecks : isShiftInvariantMatrix 252 18 cert252Top1Hz = true := by decide
theorem shiftStabs : isShiftInvariantMatrix 252 18 cert252Top1Hx = true := by decide
theorem splitChkB00 : testBitFast (rootUnsat 252 cert252Top1Hz (0 * 18)) 0 = true := by decide
theorem splitLenB00 : (blockSplitStates 252 cert252Top1Hz 18 0 0).length = 5 := by decide
theorem blockB00 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 0 := blockRefuted_of_split (by decide) tablesValid cert252Top1_rank_x_valid splitChkB00 (fun i hi => by rw [splitLenB00] at hi; match i with | 0 => exact ⟨_, Cert252Top1XB00C0.refuted⟩ | 1 => exact ⟨_, Cert252Top1XB00C1.refuted⟩ | 2 => exact ⟨_, Cert252Top1XB00C2.refuted⟩ | 3 => exact ⟨_, Cert252Top1XB00C3.refuted⟩ | 4 => exact ⟨_, Cert252Top1XB00C4.refuted⟩ | _ + 5 => omega)
theorem splitChkB01 : testBitFast (rootUnsat 252 cert252Top1Hz (1 * 18)) 3 = true := by decide
theorem splitLenB01 : (blockSplitStates 252 cert252Top1Hz 18 1 3).length = 4 := by decide
theorem blockB01 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 1 := blockRefuted_of_split (by decide) tablesValid cert252Top1_rank_x_valid splitChkB01 (fun i hi => by rw [splitLenB01] at hi; match i with | 0 => exact ⟨_, Cert252Top1XB01C0.refuted⟩ | 1 => exact ⟨_, Cert252Top1XB01C1.refuted⟩ | 2 => exact ⟨_, Cert252Top1XB01C2.refuted⟩ | 3 => exact ⟨_, Cert252Top1XB01C3.refuted⟩ | _ + 4 => omega)
theorem blockB02 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 2 := blockRefuted_of_stream tablesValid cert252Top1_rank_x_valid Cert252Top1XB02.refutedB02
theorem blockB03 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 3 := blockRefuted_of_stream tablesValid cert252Top1_rank_x_valid Cert252Top1XB03.refutedB03
theorem blockB04 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 4 := blockRefuted_of_stream tablesValid cert252Top1_rank_x_valid Cert252Top1XB04.refutedB04
theorem blockB05 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 5 := blockRefuted_of_stream tablesValid cert252Top1_rank_x_valid Cert252Top1XTail.refutedB05
theorem blockB06 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 6 := blockRefuted_of_stream tablesValid cert252Top1_rank_x_valid Cert252Top1XTail.refutedB06
theorem blockB07 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 7 := blockRefuted_of_stream tablesValid cert252Top1_rank_x_valid Cert252Top1XTail.refutedB07
theorem blockB08 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 8 := blockRefuted_of_stream tablesValid cert252Top1_rank_x_valid Cert252Top1XTail.refutedB08
theorem blockB09 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 9 := blockRefuted_of_stream tablesValid cert252Top1_rank_x_valid Cert252Top1XTail.refutedB09
theorem blockB10 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 10 := blockRefuted_of_stream tablesValid cert252Top1_rank_x_valid Cert252Top1XTail.refutedB10
theorem blockB11 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 11 := blockRefuted_of_stream tablesValid cert252Top1_rank_x_valid Cert252Top1XTail.refutedB11
theorem blockB12 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 12 := blockRefuted_of_stream tablesValid cert252Top1_rank_x_valid Cert252Top1XTail.refutedB12
theorem blockB13 : BlockRefuted 252 18 11 cert252Top1Hz cert252Top1Hx 13 := blockRefuted_of_stream tablesValid cert252Top1_rank_x_valid Cert252Top1XTail.refutedB13
theorem exact_distance_x_lower_bound : ∀ v : Vec, IsLogical 252 cert252Top1Hx cert252Top1Hz v → 12 ≤ hammingWeight 252 v :=
  refute_tree_blocks_exact_lower_bound (numBlocks := 14) rfl (by decide) tablesValid shiftChecks shiftStabs (fun b hb => match b with | 0 => blockB00 | 1 => blockB01 | 2 => blockB02 | 3 => blockB03 | 4 => blockB04 | 5 => blockB05 | 6 => blockB06 | 7 => blockB07 | 8 => blockB08 | 9 => blockB09 | 10 => blockB10 | 11 => blockB11 | 12 => blockB12 | 13 => blockB13 | _ + 14 => by omega)
end CampaignQldpcW6.Cert252Top1ExactX
