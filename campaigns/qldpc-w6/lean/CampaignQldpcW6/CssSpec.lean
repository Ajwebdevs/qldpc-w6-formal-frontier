import FoundryCore.Gf2Core

namespace CampaignQldpcW6.CssSpec

open FoundryCore.Gf2Core

def description : String :=
  "Formal CSS qLDPC certificate specification verifying check weight <= w, H_X * H_Z^T = 0, exact dimension k via RREF basis certificates, and nontrivial logical witnesses."

structure RankCertificate where
  basis : List (List Nat)
  pivots : List Nat
  basisFromRows : List (List Nat)
  rowsFromBasis : List (List Nat)

structure CssCodeWitness where
  n : Nat
  k : Nat
  maxWeight : Nat
  hx : List (List Nat)
  hz : List (List Nat)
  rankXCert : RankCertificate
  rankZCert : RankCertificate

structure BitRankCertificate where
  basis : List Nat
  pivots : List Nat
  basisFromRows : List Nat
  rowsFromBasis : List Nat

structure CompactCssWitness where
  n : Nat
  k : Nat
  maxWeight : Nat
  hx : List (List Nat)
  hz : List (List Nat)
  rankXCert : BitRankCertificate
  rankZCert : BitRankCertificate

def isValidCssParameters (w : CssCodeWitness) : Bool :=
  allRowsValid w.n w.hx &&
    allRowsValid w.n w.hz &&
    maxSupportWeight w.hx ≤ w.maxWeight &&
    maxSupportWeight w.hz ≤ w.maxWeight &&
    allPairsOrthogonal w.hx w.hz &&
    verifyRowspaceBasis w.hx w.rankXCert.basis w.rankXCert.pivots
      w.rankXCert.basisFromRows w.rankXCert.rowsFromBasis &&
    verifyRowspaceBasis w.hz w.rankZCert.basis w.rankZCert.pivots
      w.rankZCert.basisFromRows w.rankZCert.rowsFromBasis &&
    w.rankXCert.basis.length + w.rankZCert.basis.length + w.k == w.n

def isInCertifiedRowspace (vec : List Nat) (cert : RankCertificate) : Bool :=
  let reduced :=
    (List.range cert.basis.length).foldl
      (fun acc i =>
        if containsIndex (cert.pivots.getD i 0) acc then
          xorSorted acc (cert.basis.getD i [])
        else acc)
      vec
  reduced.isEmpty

def isNontrivialLogical (n : Nat) (vec : List Nat)
    (commutingChecks : List (List Nat)) (stabilizerCert : RankCertificate) : Bool :=
  !vec.isEmpty &&
    isStrictlySortedBelow n vec &&
    commutingChecks.all (fun row => !(dotParity vec row)) &&
    !(isInCertifiedRowspace vec stabilizerCert)

def isValidCompactRowsAndWeight (w : CompactCssWitness) : Bool :=
  allRowsValid w.n w.hx &&
    allRowsValid w.n w.hz &&
    maxSupportWeight w.hx ≤ w.maxWeight &&
    maxSupportWeight w.hz ≤ w.maxWeight

def isValidCompactCssParameters (w : CompactCssWitness) : Bool :=
  isValidCompactRowsAndWeight w &&
    allPairsOrthogonalPacked w.n w.hx w.hz &&
    verifyBitRowspaceBasis w.n w.hx w.rankXCert.basis w.rankXCert.pivots
      w.rankXCert.basisFromRows w.rankXCert.rowsFromBasis &&
    verifyBitRowspaceBasis w.n w.hz w.rankZCert.basis w.rankZCert.pivots
      w.rankZCert.basisFromRows w.rankZCert.rowsFromBasis &&
    w.rankXCert.basis.length + w.rankZCert.basis.length + w.k == w.n

def isNontrivialCompactLogical (n : Nat) (vec : List Nat)
    (commutingChecks : List (List Nat)) (stabilizerCert : BitRankCertificate) : Bool :=
  !vec.isEmpty &&
    isStrictlySortedBelow n vec &&
    commutingChecks.all (fun row => !(dotParity vec row)) &&
    !(isInBitRowspace n vec stabilizerCert.basis stabilizerCert.pivots)

theorem valid_css_implies_weight_bound (w : CssCodeWitness)
    (h : isValidCssParameters w = true) :
    maxSupportWeight w.hx ≤ w.maxWeight ∧ maxSupportWeight w.hz ≤ w.maxWeight := by
  unfold isValidCssParameters at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2⟩

theorem valid_css_implies_orthogonal (w : CssCodeWitness)
    (h : isValidCssParameters w = true) :
    allPairsOrthogonal w.hx w.hz = true := by
  unfold isValidCssParameters at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem assemble_compact_css_valid (w : CompactCssWitness)
    (hRows : isValidCompactRowsAndWeight w = true)
    (hOrtho : allPairsOrthogonalPacked w.n w.hx w.hz = true)
    (hRankX : verifyBitRowspaceBasis w.n w.hx w.rankXCert.basis w.rankXCert.pivots
      w.rankXCert.basisFromRows w.rankXCert.rowsFromBasis = true)
    (hRankZ : verifyBitRowspaceBasis w.n w.hz w.rankZCert.basis w.rankZCert.pivots
      w.rankZCert.basisFromRows w.rankZCert.rowsFromBasis = true)
    (hDim : (w.rankXCert.basis.length + w.rankZCert.basis.length + w.k == w.n) = true) :
    isValidCompactCssParameters w = true := by
  unfold isValidCompactCssParameters
  simp only [hRows, hOrtho, hRankX, hRankZ, hDim, Bool.and_self]

theorem valid_compact_css_implies_weight_bound (w : CompactCssWitness)
    (h : isValidCompactCssParameters w = true) :
    maxSupportWeight w.hx ≤ w.maxWeight ∧ maxSupportWeight w.hz ≤ w.maxWeight := by
  unfold isValidCompactCssParameters isValidCompactRowsAndWeight at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2⟩

theorem valid_compact_css_implies_orthogonal (w : CompactCssWitness)
    (h : isValidCompactCssParameters w = true) :
    allPairsOrthogonalPacked w.n w.hx w.hz = true := by
  unfold isValidCompactCssParameters at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem valid_compact_css_implies_dimension (w : CompactCssWitness)
    (h : isValidCompactCssParameters w = true) :
    w.rankXCert.basis.length + w.rankZCert.basis.length + w.k = w.n := by
  unfold isValidCompactCssParameters at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

end CampaignQldpcW6.CssSpec
