import CampaignQldpcW6.CssSpec

namespace CampaignQldpcW6.BaselineSmoke

open CampaignQldpcW6.CssSpec

def description : String :=
  "Kernel-checked Steane [[7, 1, 3]] weight-4 CSS smoke certificate proving end-to-end Lean 4 verification before scaling to n=72..144."

def steaneChecks : List (List Nat) :=
  [[0, 2, 4, 6], [1, 2, 5, 6], [3, 4, 5, 6]]

def steaneRankCert : RankCertificate :=
  { basis := steaneChecks
    pivots := [0, 1, 3]
    basisFromRows := [[0], [1], [2]]
    rowsFromBasis := [[0], [1], [2]] }

def steaneWitness : CssCodeWitness :=
  { n := 7
    k := 1
    maxWeight := 6
    hx := steaneChecks
    hz := steaneChecks
    rankXCert := steaneRankCert
    rankZCert := steaneRankCert }

def steaneLogicalOp : List Nat :=
  [0, 1, 2]

theorem steane_css_parameters_valid : isValidCssParameters steaneWitness = true := by
  decide

theorem steane_logical_x_nontrivial :
    isNontrivialLogical 7 steaneLogicalOp steaneWitness.hz steaneWitness.rankXCert = true := by
  decide

theorem steane_weight_le_six :
    FoundryCore.Gf2Core.maxSupportWeight steaneWitness.hx ≤ 6 ∧
      FoundryCore.Gf2Core.maxSupportWeight steaneWitness.hz ≤ 6 :=
  valid_css_implies_weight_bound steaneWitness steane_css_parameters_valid

end CampaignQldpcW6.BaselineSmoke
