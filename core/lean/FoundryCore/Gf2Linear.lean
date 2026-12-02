namespace FoundryCore.Gf2Linear

def description : String :=
  "Pure first-principles GF(2) vector space, rowspace, kernel, Hamming weight, and minimal-weight circuit theorem for exact CSS distance soundness."

abbrev Vec := Nat → Bool

def vecZero : Vec := fun _ => false

def vecXor (u v : Vec) : Vec := fun q => xor (u q) (v q)

def elemNat (target : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if target == x then true else elemNat target xs

def rowVec (row : List Nat) : Vec := fun q => elemNat q row

def dotRowAcc (v : Vec) : Bool → List Nat → Bool
  | acc, [] => acc
  | acc, q :: qs => dotRowAcc v (xor acc (v q)) qs

def dotRow (v : Vec) (row : List Nat) : Bool := dotRowAcc v false row

def InKernel (checks : List (List Nat)) (v : Vec) : Prop :=
  ∀ r, r ∈ checks → dotRow v r = false

inductive InRowspace (rows : List (List Nat)) : Vec → Prop where
  | zero : InRowspace rows vecZero
  | xorRow (r : List Nat) (hr : r ∈ rows) (v : Vec) (hv : InRowspace rows v) :
      InRowspace rows (vecXor (rowVec r) v)

def countOn (xs : List Nat) (v : Vec) : Nat := (xs.filter v).length

def hammingWeight (n : Nat) (v : Vec) : Nat := countOn (List.range n) v

def IsSupportedBelow (n : Nat) (v : Vec) : Prop := ∀ q, v q = true → q < n

def IsLogical (n : Nat) (stabs checks : List (List Nat)) (v : Vec) : Prop :=
  IsSupportedBelow n v ∧ InKernel checks v ∧ ¬ InRowspace stabs v

def IsCircuit (n : Nat) (checks : List (List Nat)) (v : Vec) : Prop :=
  IsSupportedBelow n v ∧ InKernel checks v ∧ (∃ q, q < n ∧ v q = true) ∧
    ∀ u : Vec, (∀ q, u q = true → v q = true) → (∃ q, q < n ∧ u q = true) →
      InKernel checks u → ∀ q, u q = v q

theorem vecXor_comm (u v : Vec) : vecXor u v = vecXor v u := funext fun q => Bool.xor_comm (u q) (v q)
theorem vecXor_assoc (u v w : Vec) : vecXor (vecXor u v) w = vecXor u (vecXor v w) := funext fun q => Bool.xor_assoc (u q) (v q) (w q)
theorem vecXor_self (u : Vec) : vecXor u u = vecZero := funext fun q => Bool.xor_self (u q)
theorem vecXor_zero_left (u : Vec) : vecXor vecZero u = u := funext fun q => Bool.false_xor (u q)
theorem vecXor_zero_right (u : Vec) : vecXor u vecZero = u := funext fun q => Bool.xor_false (u q)
theorem inRowspace_xor {rows : List (List Nat)} {u v : Vec} (hu : InRowspace rows u) (hv : InRowspace rows v) :
    InRowspace rows (vecXor u v) := by
  induction hu with
  | zero => rw [vecXor_zero_left]; exact hv
  | xorRow r hr w _ ih => rw [vecXor_assoc]; exact InRowspace.xorRow r hr (vecXor w v) ih
theorem dotRowAcc_vecXor (u v : Vec) (a b : Bool) (rs : List Nat) :
    dotRowAcc (vecXor u v) (xor a b) rs = xor (dotRowAcc u a rs) (dotRowAcc v b rs) := by
  induction rs generalizing a b with
  | nil => rfl
  | cons q qs ih =>
    simp only [dotRowAcc, vecXor]
    have hstep : xor (xor a b) (xor (u q) (v q)) = xor (xor a (u q)) (xor b (v q)) := by
      cases a <;> cases b <;> cases u q <;> cases v q <;> rfl
    rw [hstep]; exact ih (xor a (u q)) (xor b (v q))
theorem dotRow_vecXor (u v : Vec) (rs : List Nat) :
    dotRow (vecXor u v) rs = xor (dotRow u rs) (dotRow v rs) := dotRowAcc_vecXor u v false false rs
theorem inKernel_xor {checks : List (List Nat)} {u v : Vec} (hu : InKernel checks u) (hv : InKernel checks v) :
    InKernel checks (vecXor u v) := fun r hr => by rw [dotRow_vecXor, hu r hr, hv r hr]; rfl

theorem countOn_subset_split (xs : List Nat) (u v : Vec)
    (hsub : ∀ q, q ∈ xs → u q = true → v q = true) :
    countOn xs (vecXor u v) + countOn xs u = countOn xs v := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hrest := ih (fun q hq => hsub q (List.mem_cons_of_mem x hq))
    have hx := hsub x List.mem_cons_self
    unfold countOn at hrest ⊢
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    by_cases hu : u x = true <;> by_cases hv : v x = true
    · have hxor : vecXor u v x = false := by simp [vecXor, hu, hv]
      simp [hu, hv, hxor]; omega
    · exact absurd (hx hu) hv
    · have hxor : vecXor u v x = true := by
        have huf : u x = false := Bool.eq_false_iff.mpr hu
        simp [vecXor, huf, hv]
      simp [hu, hv, hxor]; omega
    · have huf : u x = false := Bool.eq_false_iff.mpr hu
      have hvf : v x = false := Bool.eq_false_iff.mpr hv
      have hxor : vecXor u v x = false := by simp [vecXor, huf, hvf]
      simp [hu, hv, hxor]; omega

theorem countOn_pos_of_mem {xs : List Nat} {v : Vec} {q : Nat}
    (hq : q ∈ xs) (hv : v q = true) : 0 < countOn xs v := by
  unfold countOn
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hq, hv⟩)

theorem exists_true_of_not_inRowspace {n : Nat} {stabs checks : List (List Nat)} {v : Vec}
    (hv : IsLogical n stabs checks v) : ∃ q, q < n ∧ v q = true := by
  apply Classical.byContradiction
  intro hno
  have hzero : v = vecZero := by
    funext q
    cases hq : v q with
    | false => rfl
    | true =>
      have hlt : q < n := hv.1 q hq
      exact False.elim (hno ⟨q, hlt, hq⟩)
  exact hv.2.2 (hzero ▸ InRowspace.zero)

theorem exists_min_weight_logical {n : Nat} {stabs checks : List (List Nat)} {W : Nat}
    (hex : ∃ v, IsLogical n stabs checks v ∧ hammingWeight n v ≤ W) :
    ∃ v, IsLogical n stabs checks v ∧ hammingWeight n v ≤ W ∧
      ∀ u, IsLogical n stabs checks u → hammingWeight n v ≤ hammingWeight n u := by
  have haux : ∀ k : Nat, (∃ v, IsLogical n stabs checks v ∧ hammingWeight n v = k) →
      ∃ v, IsLogical n stabs checks v ∧ hammingWeight n v ≤ k ∧
        ∀ u, IsLogical n stabs checks u → hammingWeight n v ≤ hammingWeight n u := by
    intro k
    refine Nat.strongRecOn k ?_
    intro m ih hm
    by_cases hsmaller : ∃ u, IsLogical n stabs checks u ∧ hammingWeight n u < m
    · rcases hsmaller with ⟨u, hu, hlt⟩
      rcases ih (hammingWeight n u) hlt ⟨u, hu, rfl⟩ with ⟨v, hv, hle, hmin⟩
      exact ⟨v, hv, Nat.le_trans hle (Nat.le_of_lt hlt), hmin⟩
    · rcases hm with ⟨v, hv, hwt⟩
      refine ⟨v, hv, Nat.le_of_eq hwt, ?_⟩
      intro u hu
      rw [hwt]
      apply Classical.byContradiction
      intro hnot
      exact hsmaller ⟨u, hu, Nat.lt_of_not_ge hnot⟩
  rcases hex with ⟨v0, hv0, hle0⟩
  rcases haux (hammingWeight n v0) ⟨v0, hv0, rfl⟩ with ⟨v, hv, hle, hmin⟩
  exact ⟨v, hv, Nat.le_trans hle hle0, hmin⟩

theorem min_weight_logical_is_circuit {n : Nat} {stabs checks : List (List Nat)} {v : Vec}
    (hv : IsLogical n stabs checks v)
    (hmin : ∀ u, IsLogical n stabs checks u → hammingWeight n v ≤ hammingWeight n u) :
    IsCircuit n checks v := by
  refine ⟨hv.1, hv.2.1, exists_true_of_not_inRowspace hv, ?_⟩
  intro u hsub ⟨qu, hqu_lt, hqu_t⟩ hu_ker
  intro q
  apply Classical.byContradiction
  intro hne
  have hsub_n : IsSupportedBelow n u := fun x hx => hv.1 x (hsub x hx)
  let w : Vec := vecXor u v
  have hw_sub : IsSupportedBelow n w := by
    intro x hx
    cases hux : u x <;> cases hvx : v x
    · simp [w, vecXor, hux, hvx] at hx
    · exact hv.1 x hvx
    · exact hv.1 x (hsub x hux)
    · simp [w, vecXor, hux, hvx] at hx
  have hw_ker : InKernel checks w := inKernel_xor hu_ker hv.2.1
  have hsplit : hammingWeight n w + hammingWeight n u = hammingWeight n v :=
    countOn_subset_split (List.range n) u v (fun x _ hx => hsub x hx)
  have hu_pos : 0 < hammingWeight n u :=
    countOn_pos_of_mem (List.mem_range.mpr hqu_lt) hqu_t
  have hq_diff : w q = true ∧ q < n := by
    cases huq : u q <;> cases hvq : v q
    · exact absurd (huq.trans hvq.symm) hne
    · exact ⟨by simp [w, vecXor, huq, hvq], hv.1 q hvq⟩
    · exact absurd (hsub q huq) (by rw [hvq]; decide)
    · exact absurd (huq.trans hvq.symm) hne
  have hw_pos : 0 < hammingWeight n w :=
    countOn_pos_of_mem (List.mem_range.mpr hq_diff.2) hq_diff.1
  have hu_in : InRowspace stabs u := by
    apply Classical.byContradiction
    intro hnot
    have := hmin u ⟨hsub_n, hu_ker, hnot⟩
    omega
  have hw_in : InRowspace stabs w := by
    apply Classical.byContradiction
    intro hnot
    have := hmin w ⟨hw_sub, hw_ker, hnot⟩
    omega
  have hv_eq : vecXor u w = v := by
    simp only [w, ← vecXor_assoc, vecXor_self, vecXor_zero_left]
  exact hv.2.2 (hv_eq ▸ inRowspace_xor hu_in hw_in)

end FoundryCore.Gf2Linear
