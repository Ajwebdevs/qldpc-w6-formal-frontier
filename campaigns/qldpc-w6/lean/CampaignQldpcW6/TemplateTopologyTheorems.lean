namespace CampaignQldpcW6.TemplateTopologyTheorems

def description : String :=
  "Pure-kernel Lean 4 proofs of the balanced weight-6 pair-partition template degree-count, parity obstruction (n22 = s mod 2), acyclicity, and exact Euler-Betti balance laws."

theorem degree_count_law {J L s c2 c3 : Nat}
    (hs : L = 2 * J + s)
    (hcol : c2 + c3 = L)
    (hinc : 2 * c2 + 3 * c3 = 6 * J) :
    c2 = 3 * s ∧ c3 + 2 * s = 2 * J := by
  omega

theorem joint_degree_law {J L s n22 n23 n32 n33 : Nat}
    (hs : L = 2 * J + s)
    (hcol : n22 + n23 + n32 + n33 = L)
    (hx : 2 * (n22 + n23) + 3 * (n32 + n33) = 6 * J)
    (hz : 2 * (n22 + n32) + 3 * (n23 + n33) = 6 * J) :
    n23 = n32 ∧ n22 + n23 = 3 * s ∧ n33 + 5 * s = 2 * J + n22 := by
  omega

theorem square_count_and_parity_law {J L s n22 n23 n32 n33 F : Nat}
    (hs : L = 2 * J + s)
    (hcol : n22 + n23 + n32 + n33 = L)
    (hx : 2 * (n22 + n23) + 3 * (n32 + n33) = 6 * J)
    (hz : 2 * (n22 + n32) + 3 * (n23 + n33) = 6 * J)
    (hF : 2 * F = 4 * n22 + 6 * n23 + 6 * n32 + 9 * n33) :
    2 * F + 9 * s = 18 * J + n22 ∧ n22 % 2 = s % 2 := by
  omega

theorem surplus_one_forces_weak_qubit {J L n22 n23 n32 n33 F : Nat}
    (hs : L = 2 * J + 1)
    (hcol : n22 + n23 + n32 + n33 = L)
    (hx : 2 * (n22 + n23) + 3 * (n32 + n33) = 6 * J)
    (hz : 2 * (n22 + n32) + 3 * (n23 + n33) = 6 * J)
    (hF : 2 * F = 4 * n22 + 6 * n23 + 6 * n32 + 9 * n33) :
    1 ≤ n22 := by
  omega

theorem acyclic_zero_weak_requires_s2_and_7x16 {J L s n22 n23 n32 n33 F : Nat}
    (hs_pos : 1 ≤ s)
    (hs : L = 2 * J + s)
    (hcol : n22 + n23 + n32 + n33 = L)
    (hx : 2 * (n22 + n23) + 3 * (n32 + n33) = 6 * J)
    (hz : 2 * (n22 + n32) + 3 * (n23 + n33) = 6 * J)
    (hF : 2 * F = 4 * n22 + 6 * n23 + 6 * n32 + 9 * n33)
    (hn22 : n22 = 0)
    (hacyc : 3 * s + 1 ≤ J) :
    2 ≤ s ∧ s % 2 = 0 ∧ 7 ≤ J ∧ 16 ≤ L := by
  omega

theorem equipartition_zero_weak_minimal_is_8x18 {J L s n22 n23 n32 n33 F : Nat}
    (hs_pos : 1 ≤ s)
    (hs : L = 2 * J + s)
    (hcol : n22 + n23 + n32 + n33 = L)
    (hx : 2 * (n22 + n23) + 3 * (n32 + n33) = 6 * J)
    (hz : 2 * (n22 + n32) + 3 * (n23 + n33) = 6 * J)
    (hF : 2 * F = 4 * n22 + 6 * n23 + 6 * n32 + 9 * n33)
    (hn22 : n22 = 0)
    (heq : n23 = n33) :
    8 ≤ J ∧ 18 ≤ L ∧ (s = 2 → J = 8 ∧ L = 18 ∧ n23 = 6 ∧ n32 = 6 ∧ n33 = 6) := by
  omega

theorem euler_betti_balance_law {J L s n22 n23 n32 n33 V E F b1 b2 : Nat}
    (hs : L = 2 * J + s)
    (hcol : n22 + n23 + n32 + n33 = L)
    (hx : 2 * (n22 + n23) + 3 * (n32 + n33) = 6 * J)
    (hz : 2 * (n22 + n32) + 3 * (n23 + n33) = 6 * J)
    (hV : V = 2 * J + L)
    (hE : E = 12 * J)
    (hF : 2 * F = 4 * n22 + 6 * n23 + 6 * n32 + 9 * n33)
    (heuler : 1 + E + b2 = V + F + b1) :
    2 * b1 + 2 * J + n22 = 2 * b2 + 2 + 7 * s := by
  omega

end CampaignQldpcW6.TemplateTopologyTheorems
