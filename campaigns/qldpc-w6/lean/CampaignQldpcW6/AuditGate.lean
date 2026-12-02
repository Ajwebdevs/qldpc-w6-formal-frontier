import FoundryCore.ProofAudit
import FoundryCore.ExactBbFinal
import FoundryCore.RefuteTreeFinal
import FoundryCore.LogicalWitnessSound
import FoundryCore.RankCertSound
import FoundryCore.EquivariantPerm
import FoundryCore.EquivariantDual
import FoundryCore.EquivariantOrbit
import FoundryCore.EquivariantSplit
import CampaignQldpcW6.BaselineSmoke
import CampaignQldpcW6.Cert90Exact
import CampaignQldpcW6.Cert154Exact
import CampaignQldpcW6.Cert160Exact
import CampaignQldpcW6.Cert252
import CampaignQldpcW6.Cert252Top1
import CampaignQldpcW6.Cert252Top1Exact
import CampaignQldpcW6.Cert252Top2
import CampaignQldpcW6.TemplateTopologyTheorems

namespace CampaignQldpcW6.AuditGate

open FoundryCore.ProofAudit

def description : String :=
  "Complete ProofAudit entry point auditing every FoundryCore and CampaignQldpcW6 theorem and definition (including exact rank, dual-witness IsLogical, and two-sided exact distance proofs) against the 3 standard Lean axioms."

run_cmd do
  auditRegisteredTheorems
    #["FoundryCore", "CampaignQldpcW6"]
    #[`FoundryCore.Gf2Core.xorSorted_nil_left,
      `FoundryCore.Gf2Core.dotParity_nil_left,
      `FoundryCore.Gf2Linear.min_weight_logical_is_circuit,
      `FoundryCore.RowspaceCertSound.verifyBitRowspaceBasis_implies_basisTree_span,
      `FoundryCore.RankCertSound.verifyBitRowspaceBasis_hasExactRank,
      `FoundryCore.RankCertSound.css_dimension_exact_of_certs,
      `FoundryCore.ExactBbFinal.refute_blocks_exact_lower_bound,
      `FoundryCore.RefuteTreeFinal.refute_tree_blocks_exact_lower_bound,
      `FoundryCore.EquivariantDual.zx_duality_exact_distance,
      `FoundryCore.EquivariantOrbit.equivariant_orbit_exact_lower_bound,
      `FoundryCore.EquivariantSplit.orbitRefuted_of_split,
      `FoundryCore.LogicalWitnessSound.checkDualWitness_sound,
      `CampaignQldpcW6.CssSpec.valid_css_implies_weight_bound,
      `CampaignQldpcW6.CssSpec.assemble_compact_css_valid,
      `CampaignQldpcW6.BaselineSmoke.steane_css_parameters_valid,
      `CampaignQldpcW6.Cert90.cert90_css_parameters_valid,
      `CampaignQldpcW6.Cert90.cert90_zero_four_cycles,
      `CampaignQldpcW6.Cert90Exact.cert90_exact_rank_and_k,
      `CampaignQldpcW6.Cert90Exact.cert90_exact_distance_x,
      `CampaignQldpcW6.Cert90Exact.cert90_exact_distance_z,
      `CampaignQldpcW6.Cert90Exact.cert90_exact_css_certificate,
      `CampaignQldpcW6.Cert154.cert154_css_parameters_valid,
      `CampaignQldpcW6.Cert154.cert154_zero_four_cycles,
      `CampaignQldpcW6.Cert154Exact.cert154_exact_rank_and_k,
      `CampaignQldpcW6.Cert154Exact.cert154_exact_distance_x,
      `CampaignQldpcW6.Cert154Exact.cert154_exact_distance_z,
      `CampaignQldpcW6.Cert154Exact.cert154_exact_css_certificate,
      `CampaignQldpcW6.Cert160.cert160_css_parameters_valid,
      `CampaignQldpcW6.Cert160.cert160_zero_four_cycles,
      `CampaignQldpcW6.Cert160.cert160_exact_rank_and_k,
      `CampaignQldpcW6.Cert160Exact.cert160_exact_distance_x,
      `CampaignQldpcW6.Cert160Exact.cert160_exact_distance_z,
      `CampaignQldpcW6.Cert160Exact.cert160_exact_css_certificate,
      `CampaignQldpcW6.Cert252.cert252_exact_rank_and_k,
      `CampaignQldpcW6.Cert252.cert252_logical_x_is_logical,
      `CampaignQldpcW6.Cert252.cert252_logical_z_is_logical,
      `CampaignQldpcW6.Cert252Top1.cert252Top1_exact_rank_and_k,
      `CampaignQldpcW6.Cert252Top1.cert252Top1_logical_x_is_logical,
      `CampaignQldpcW6.Cert252Top1.cert252Top1_logical_z_is_logical,
      `CampaignQldpcW6.Cert252Top1Exact.cert252Top1_exact_distance_x,
      `CampaignQldpcW6.Cert252Top1Exact.cert252Top1_exact_distance_z,
      `CampaignQldpcW6.Cert252Top1Exact.cert252Top1_exact_css_certificate,
      `CampaignQldpcW6.Cert252Top2.cert252Top2_exact_rank_and_k,
      `CampaignQldpcW6.Cert252Top2.cert252Top2_logical_x_is_logical,
      `CampaignQldpcW6.Cert252Top2.cert252Top2_logical_z_is_logical,
      `CampaignQldpcW6.TemplateTopologyTheorems.square_count_and_parity_law,
      `CampaignQldpcW6.TemplateTopologyTheorems.acyclic_zero_weak_requires_s2_and_7x16,
      `CampaignQldpcW6.TemplateTopologyTheorems.equipartition_zero_weak_minimal_is_8x18,
      `CampaignQldpcW6.TemplateTopologyTheorems.euler_betti_balance_law]

end CampaignQldpcW6.AuditGate
