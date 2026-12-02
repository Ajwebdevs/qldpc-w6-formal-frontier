import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbCore

namespace FoundryCore.ExactBbHelper

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.RowspaceCertSound FoundryCore.ExactBbCore

def description : String :=
  "Combinatorial soundness lemmas for connected-circuit B&B: toggleSorted/toggleAll invariants, pigeonhole degree & disjoint-pack bounds, and MRV scan soundness."

theorem nodup_length_le_of_subset {xs ys : List Nat} (hnd : xs.Nodup) (hsub : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    have hcons := List.nodup_cons.mp hnd
    have ha : a ∈ ys := hsub a List.mem_cons_self
    have hsub' : ∀ x, x ∈ as → x ∈ ys.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (heq : x = a) => hcons.1 (heq ▸ hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hcons.2 hsub'
    have her : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega
theorem flatMap_length_le_mul {f : Nat → List Nat} {k : Nat} {xs : List Nat}
    (h : ∀ x, x ∈ xs → (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy)); omega

theorem isStrictlySorted_cons_of_lt {m a : Nat} {xs : List Nat}
    (ha : a < m) (hxs : isStrictlySortedBelow m xs = true) (hlt : ∀ y, y ∈ xs → a < y) :
    isStrictlySortedBelow m (a :: xs) = true := by
  cases xs with
  | nil => simp [isStrictlySortedBelow, ha]
  | cons b bs =>
    have hab : a < b := hlt b List.mem_cons_self
    change (decide (a < m) && (decide (a < b) && isStrictlySortedBelow m (b :: bs))) = true
    simp [ha, hab, hxs]

theorem toggleSorted_spec (m target : Nat) (ht : target < m) (ys : List Nat)
    (hs : isStrictlySortedBelow m ys = true) :
    isStrictlySortedBelow m (toggleSorted target ys) = true ∧
      ∀ z, elemNat z (toggleSorted target ys) = xor (decide (z = target)) (elemNat z ys) := by
  induction ys with
  | nil =>
    refine ⟨by simp [toggleSorted, isStrictlySortedBelow, ht], fun z => ?_⟩
    by_cases h : z = target <;> simp [toggleSorted, elemNat, h]
  | cons x xs ih =>
    have hnd_lt := strictlySorted_implies_nodup_and_lt m (x :: xs) hs
    have hx_lt : x < m := hnd_lt.2 x List.mem_cons_self
    have htail_gt : ∀ w, w ∈ xs → x < w := strictlySorted_tail_gt m x xs hs
    have hxs_s : isStrictlySortedBelow m xs = true := by
      cases xs with
      | nil => rfl
      | cons b bs => exact (strictlySorted_cons_split m x b bs hs).2.2
    unfold toggleSorted
    by_cases hlt : target < x
    · simp only [hlt, ↓reduceIte]
      refine ⟨isStrictlySorted_cons_of_lt ht hs (fun y hy => by
        cases List.mem_cons.mp hy with
        | inl heq => subst heq; exact hlt
        | inr hmem => exact Nat.lt_trans hlt (htail_gt y hmem)), fun z => ?_⟩
      by_cases hzt : z = target
      · subst hzt
        have hne : z ≠ x := by omega
        have hnot : elemNat z xs = false := Bool.eq_false_iff.mpr fun hm => by
          have := htail_gt z ((elemNat_eq_true_iff z xs).mp hm); omega
        simp [elemNat, hne, hnot]
      · simp [elemNat, beq_false_of_ne hzt, hzt]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : target = x
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        refine ⟨hxs_s, fun z => ?_⟩
        by_cases hzx : z = target
        · subst hzx
          have hnot : elemNat z xs = false := Bool.eq_false_iff.mpr fun hm =>
            Nat.lt_irrefl z (htail_gt z ((elemNat_eq_true_iff z xs).mp hm))
          simp [elemNat, hnot]
        · simp [elemNat, beq_false_of_ne hzx, hzx]
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
        rcases ih hxs_s with ⟨hs', helem'⟩
        have hgt : x < target := by omega
        refine ⟨isStrictlySorted_cons_of_lt hx_lt hs' (fun y hy => by
          have hm := (elemNat_eq_true_iff y (toggleSorted target xs)).mpr hy
          rw [helem' y] at hm
          by_cases hyt : y = target
          · subst hyt; exact hgt
          · simp only [hyt, decide_false, Bool.false_xor] at hm
            exact htail_gt y ((elemNat_eq_true_iff y xs).mp hm)), fun z => ?_⟩
        by_cases hzx : z = x
        · subst hzx
          have hne_t : z ≠ target := fun h => heq h.symm
          simp [elemNat, hne_t]
        · simp only [elemNat, beq_false_of_ne hzx, Bool.false_eq_true, ↓reduceIte]
          exact helem' z

theorem toggleAll_spec (m : Nat) (xs ys : List Nat)
    (hxs_nd : xs.Nodup) (hxs_lt : ∀ x, x ∈ xs → x < m) (hys : isStrictlySortedBelow m ys = true) :
    isStrictlySortedBelow m (toggleAll xs ys) = true ∧
      ∀ z, elemNat z (toggleAll xs ys) = xor (elemNat z xs) (elemNat z ys) := by
  induction xs generalizing ys with
  | nil => exact ⟨hys, fun z => by simp [toggleAll, elemNat]⟩
  | cons a rest ih =>
    have hnd := List.nodup_cons.mp hxs_nd
    have ha_lt : a < m := hxs_lt a List.mem_cons_self
    rcases toggleSorted_spec m a ha_lt ys hys with ⟨hs1, he1⟩
    rcases ih (toggleSorted a ys) hnd.2 (fun x hx => hxs_lt x (List.mem_cons_of_mem a hx)) hs1 with ⟨hs2, he2⟩
    refine ⟨hs2, fun z => ?_⟩
    unfold toggleAll at he2 ⊢
    simp only [List.foldl_cons]
    rw [he2 z, he1 z]
    by_cases hza : z = a
    · subst hza
      have hnot : elemNat z rest = false := Bool.eq_false_iff.mpr fun hm =>
        hnd.1 ((elemNat_eq_true_iff z rest).mp hm)
      simp [elemNat, hnot]
    · simp [elemNat, hza]

theorem filterFree_mem_iff (banBefore : Nat) (banned row : List Nat) (q : Nat) :
    q ∈ filterFree banBefore banned row ↔ q ∈ row ∧ banBefore ≤ q ∧ q ∉ banned := by
  induction row with
  | nil => simp [filterFree]
  | cons x xs ih =>
    unfold filterFree
    by_cases hf : banBefore ≤ x ∧ x ∉ banned
    · have hb : (decide (banBefore ≤ x) && !elemNat x banned) = true := by
        simp [hf.1, Bool.eq_false_iff.mpr (fun ht => hf.2 ((elemNat_eq_true_iff x banned).mp ht))]
      simp only [hb, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h; rcases h with rfl | ⟨hm, h1, h2⟩
        · exact ⟨Or.inl rfl, hf.1, hf.2⟩
        · exact ⟨Or.inr hm, h1, h2⟩
      · intro ⟨hm, h1, h2⟩; rcases hm with rfl | htail
        · exact Or.inl rfl
        · exact Or.inr ⟨htail, h1, h2⟩
    · have hb : (decide (banBefore ≤ x) && !elemNat x banned) = false := by
        by_cases h1 : banBefore ≤ x
        · have h2 : x ∈ banned := Classical.byContradiction fun hn => hf ⟨h1, hn⟩
          simp [h1, (elemNat_eq_true_iff x banned).mpr h2]
        · simp [h1]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro ⟨hm, h1, h2⟩; exact ⟨Or.inr hm, h1, h2⟩
      · intro ⟨hm, h1, h2⟩; rcases hm with rfl | htail
        · exact absurd ⟨h1, h2⟩ hf
        · exact ⟨htail, h1, h2⟩

theorem allDisjoint_eq_true_iff (used fc : List Nat) :
    allDisjoint used fc = true ↔ ∀ q, q ∈ fc → q ∉ used := by
  induction fc with
  | nil => simp [allDisjoint]
  | cons q qs ih =>
    unfold allDisjoint
    by_cases hq : q ∈ used
    · simp [(elemNat_eq_true_iff q used).mpr hq, hq]
    · have hqf : elemNat q used = false := Bool.eq_false_iff.mpr fun ht => hq ((elemNat_eq_true_iff q used).mp ht)
      simp only [hqf, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      exact ⟨fun h x hx => by rcases hx with rfl | hm; exact hq; exact h x hm, fun h x hx => h x (Or.inr hx)⟩
theorem dotRowAcc_false_of_all_false (v : Vec) (acc : Bool) (rs : List Nat)
    (h : ∀ q, q ∈ rs → v q = false) : dotRowAcc v acc rs = acc := by
  induction rs generalizing acc with
  | nil => rfl
  | cons q qs ih =>
    simp only [dotRowAcc, h q List.mem_cons_self, Bool.xor_false]
    exact ih acc (fun x hx => h x (List.mem_cons_of_mem q hx))
theorem exists_true_of_dotRow_true {v : Vec} {rs : List Nat} (h : dotRow v rs = true) :
    ∃ q, q ∈ rs ∧ v q = true := by
  apply Classical.byContradiction; intro hno
  have hz := dotRowAcc_false_of_all_false v false rs (fun q hq => Bool.eq_false_iff.mpr fun ht => hno ⟨q, hq, ht⟩)
  unfold dotRow at h; rw [hz] at h; cases h

theorem dotRow_rowVec_singleton (q : Nat) (row : List Nat) (hnd : row.Nodup) :
    dotRow (rowVec [q]) row = elemNat q row := by
  have haux : ∀ (acc : Bool) (rs : List Nat), rs.Nodup →
      dotRowAcc (rowVec [q]) acc rs = xor acc (elemNat q rs) := by
    intro acc rs; induction rs generalizing acc with
    | nil => intro _; simp [dotRowAcc, elemNat]
    | cons x xs ih =>
      intro hnd'; have hc := List.nodup_cons.mp hnd'; simp only [dotRowAcc, rowVec, elemNat]
      by_cases hxq : x = q
      · subst hxq
        have hnot : elemNat x xs = false := Bool.eq_false_iff.mpr fun ht => hc.1 ((elemNat_eq_true_iff x xs).mp ht)
        simp only [beq_self_eq_true, ↓reduceIte]; rw [ih (xor acc true) hc.2, hnot]; simp
      · simp only [beq_false_of_ne (fun h => hxq h.symm), beq_false_of_ne hxq, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        exact ih acc hc.2
  simpa [dotRow] using haux false row hnd

end FoundryCore.ExactBbHelper
