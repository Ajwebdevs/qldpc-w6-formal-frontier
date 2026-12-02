import FoundryCore.RefuteTreeCore
import FoundryCore.EquivariantOrbit
import FoundryCore.EquivariantSplit
import CampaignQldpcW6.Cert160
import CampaignQldpcW6.Cert160XO00C0G0
import CampaignQldpcW6.Cert160XO00C0G1
import CampaignQldpcW6.Cert160XO00C0G2
import CampaignQldpcW6.Cert160XO00C0G3
import CampaignQldpcW6.Cert160XO00C0G4
import CampaignQldpcW6.Cert160XO00C1G0
import CampaignQldpcW6.Cert160XO00C1G1
import CampaignQldpcW6.Cert160XO00C1G2
import CampaignQldpcW6.Cert160XO00C1G3
import CampaignQldpcW6.Cert160XO00C1G4
import CampaignQldpcW6.Cert160XO00C2G0
import CampaignQldpcW6.Cert160XO00C2G1
import CampaignQldpcW6.Cert160XO00C2G2
import CampaignQldpcW6.Cert160XO00C2G3
import CampaignQldpcW6.Cert160XO00C2G4
import CampaignQldpcW6.Cert160XO00C3G0
import CampaignQldpcW6.Cert160XO00C3G1
import CampaignQldpcW6.Cert160XO00C3G2
import CampaignQldpcW6.Cert160XO00C3G3
import CampaignQldpcW6.Cert160XO00C3G4
import CampaignQldpcW6.Cert160XO00C4G0
import CampaignQldpcW6.Cert160XO00C4G1
import CampaignQldpcW6.Cert160XO00C4G2
import CampaignQldpcW6.Cert160XO00C4G3
import CampaignQldpcW6.Cert160XO00C4G4
import CampaignQldpcW6.Cert160XO01C0
import CampaignQldpcW6.Cert160XO01C1
import CampaignQldpcW6.Cert160XO01C2
import CampaignQldpcW6.Cert160XO01C3
import CampaignQldpcW6.Cert160XO01C4
import CampaignQldpcW6.Cert160XO02
import CampaignQldpcW6.Cert160XTail
namespace CampaignQldpcW6.Cert160ExactX
open FoundryCore.Gf2Linear FoundryCore.RefuteTreeCore FoundryCore.EquivariantOrbit FoundryCore.EquivariantSplit CampaignQldpcW6.Cert160
def description : String := "Zero-cheat pure-kernel Lean 4 equivariant exact X minimum-distance lower bound (d_X >= 14) for [[160, 8, 14]] (8 C20 orbits)."
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem tablesValid : verifyBitTables 160 3 cert160Hz = true := by decide
theorem orbitSysValid : verifyOrbitSystem 160 8 cert160Hx cert160Hz cert160Gens cert160OrbitId cert160Reps cert160Words = true := by decide
theorem split2ChkO00C0 : checkNthUnsatBit (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 0 7 = true := by decide
theorem split2LenO00C0 : (splitNthState 160 cert160Hz (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 0 7).length = 5 := by decide
theorem childO00C0 : NthStateRefuted 160 cert160Hz cert160Hx (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 11 0 := nthStateRefuted_of_split tablesValid split2ChkO00C0 (fun j hj => by rw [split2LenO00C0] at hj; match j with | 0 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C0G0.refuted | 1 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C0G1.refuted | 2 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C0G2.refuted | 3 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C0G3.refuted | 4 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C0G4.refuted | _ + 5 => omega)
theorem split2ChkO00C1 : checkNthUnsatBit (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 1 7 = true := by decide
theorem split2LenO00C1 : (splitNthState 160 cert160Hz (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 1 7).length = 5 := by decide
theorem childO00C1 : NthStateRefuted 160 cert160Hz cert160Hx (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 11 1 := nthStateRefuted_of_split tablesValid split2ChkO00C1 (fun j hj => by rw [split2LenO00C1] at hj; match j with | 0 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C1G0.refuted | 1 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C1G1.refuted | 2 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C1G2.refuted | 3 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C1G3.refuted | 4 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C1G4.refuted | _ + 5 => omega)
theorem split2ChkO00C2 : checkNthUnsatBit (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 2 5 = true := by decide
theorem split2LenO00C2 : (splitNthState 160 cert160Hz (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 2 5).length = 5 := by decide
theorem childO00C2 : NthStateRefuted 160 cert160Hz cert160Hx (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 11 2 := nthStateRefuted_of_split tablesValid split2ChkO00C2 (fun j hj => by rw [split2LenO00C2] at hj; match j with | 0 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C2G0.refuted | 1 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C2G1.refuted | 2 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C2G2.refuted | 3 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C2G3.refuted | 4 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C2G4.refuted | _ + 5 => omega)
theorem split2ChkO00C3 : checkNthUnsatBit (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 3 7 = true := by decide
theorem split2LenO00C3 : (splitNthState 160 cert160Hz (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 3 7).length = 5 := by decide
theorem childO00C3 : NthStateRefuted 160 cert160Hz cert160Hx (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 11 3 := nthStateRefuted_of_split tablesValid split2ChkO00C3 (fun j hj => by rw [split2LenO00C3] at hj; match j with | 0 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C3G0.refuted | 1 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C3G1.refuted | 2 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C3G2.refuted | 3 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C3G3.refuted | 4 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C3G4.refuted | _ + 5 => omega)
theorem split2ChkO00C4 : checkNthUnsatBit (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 4 7 = true := by decide
theorem split2LenO00C4 : (splitNthState 160 cert160Hz (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 4 7).length = 5 := by decide
theorem childO00C4 : NthStateRefuted 160 cert160Hz cert160Hx (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0) 11 4 := nthStateRefuted_of_split tablesValid split2ChkO00C4 (fun j hj => by rw [split2LenO00C4] at hj; match j with | 0 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C4G0.refuted | 1 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C4G1.refuted | 2 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C4G2.refuted | 3 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C4G3.refuted | 4 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO00C4G4.refuted | _ + 5 => omega)
theorem split1ChkO00 : testBitFast (rootUnsat 160 cert160Hz (cert160Reps.getD 0 0)) 0 = true := by decide
theorem split1LenO00 : (orbitSplit1States 160 cert160Hz cert160OrbitId 0 (cert160Reps.getD 0 0) 0).length = 5 := by decide
theorem orbitO00 : OrbitRefuted 160 13 cert160Hz cert160Hx cert160OrbitId cert160Reps 0 := orbitRefuted_of_split (by decide) tablesValid split1ChkO00 (fun i hi => by rw [split1LenO00] at hi; match i with | 0 => exact childO00C0 | 1 => exact childO00C1 | 2 => exact childO00C2 | 3 => exact childO00C3 | 4 => exact childO00C4 | _ + 5 => omega)
theorem split1ChkO01 : testBitFast (rootUnsat 160 cert160Hz (cert160Reps.getD 1 0)) 20 = true := by decide
theorem split1LenO01 : (orbitSplit1States 160 cert160Hz cert160OrbitId 1 (cert160Reps.getD 1 0) 20).length = 5 := by decide
theorem orbitO01 : OrbitRefuted 160 13 cert160Hz cert160Hx cert160OrbitId cert160Reps 1 := orbitRefuted_of_split (by decide) tablesValid split1ChkO01 (fun i hi => by rw [split1LenO01] at hi; match i with | 0 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO01C0.refuted | 1 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO01C1.refuted | 2 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO01C2.refuted | 3 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO01C3.refuted | 4 => exact nthStateRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO01C4.refuted | _ + 5 => omega)
theorem orbitO02 : OrbitRefuted 160 13 cert160Hz cert160Hx cert160OrbitId cert160Reps 2 := orbitRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XO02.refutedO02
theorem orbitO03 : OrbitRefuted 160 13 cert160Hz cert160Hx cert160OrbitId cert160Reps 3 := orbitRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XTail.refutedO03
theorem orbitO04 : OrbitRefuted 160 13 cert160Hz cert160Hx cert160OrbitId cert160Reps 4 := orbitRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XTail.refutedO04
theorem orbitO05 : OrbitRefuted 160 13 cert160Hz cert160Hx cert160OrbitId cert160Reps 5 := orbitRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XTail.refutedO05
theorem orbitO06 : OrbitRefuted 160 13 cert160Hz cert160Hx cert160OrbitId cert160Reps 6 := orbitRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XTail.refutedO06
theorem orbitO07 : OrbitRefuted 160 13 cert160Hz cert160Hx cert160OrbitId cert160Reps 7 := orbitRefuted_of_stream tablesValid cert160_rank_x_valid Cert160XTail.refutedO07
theorem exact_distance_x_lower_bound : ∀ v : Vec, IsLogical 160 cert160Hx cert160Hz v → 14 ≤ hammingWeight 160 v :=
  equivariant_orbit_exact_lower_bound (by decide) tablesValid orbitSysValid (fun r hr => match r with | 0 => orbitO00 | 1 => orbitO01 | 2 => orbitO02 | 3 => orbitO03 | 4 => orbitO04 | 5 => orbitO05 | 6 => orbitO06 | 7 => orbitO07 | _ + 8 => by omega)
end CampaignQldpcW6.Cert160ExactX
