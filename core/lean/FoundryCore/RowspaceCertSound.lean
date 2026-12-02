import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.PackedRowspaceSound

namespace FoundryCore.RowspaceCertSound

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.PackedRowspaceSound

def description : String :=
  "Soundness bridge proving that PackedTree RREF certificates in Gf2Core imply true mathematical InRowspace membership in Gf2Linear."

def Subspace (S : Vec → Prop) : Prop := S vecZero ∧ ∀ u v, S u → S v → S (vecXor u v)
theorem inRowspace_subspace (rows : List (List Nat)) : Subspace (InRowspace rows) :=
  ⟨InRowspace.zero, fun _ _ hu hv => inRowspace_xor hu hv⟩
def ZeroAbove (limit x : Nat) : Prop := ∀ c, limit ≤ c → digit256 x c = 0
theorem zeroAbove_zero (limit : Nat) : ZeroAbove limit 0 := fun c _ => digit256_zero c
theorem zeroAbove_add {ba bb limit a b : Nat} (hsum : ba + bb < 256) (ha : DigitsLe ba a) (hb : DigitsLe bb b)
    (hza : ZeroAbove limit a) (hzb : ZeroAbove limit b) : ZeroAbove limit (a + b) := fun c hc => by
  rw [digit256_add_no_carry hsum ha hb c, hza c hc, hzb c hc]
theorem supportToPacked_fold_add (acc : Nat) (cols : List Nat) :
    cols.foldl (fun a c => a + 256 ^ c) acc = acc + supportToPacked cols := by
  induction cols generalizing acc with
  | nil => simp [supportToPacked]
  | cons x xs ih =>
    unfold supportToPacked; simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + 256 ^ x), ih (256 ^ x), Nat.add_assoc]
theorem elemNat_eq_true_iff (x : Nat) (xs : List Nat) : elemNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [elemNat]
  | cons y ys ih =>
    simp only [elemNat, List.mem_cons]; by_cases h : x = y
    · subst h; simp
    · simp [beq_false_of_ne h, h, ih]
theorem supportToPacked_spec (cols : List Nat) (hnodup : cols.Nodup) :
    DigitsLe 1 (supportToPacked cols) ∧ ∀ c, digit256 (supportToPacked cols) c = if elemNat c cols then 1 else 0 := by
  induction cols with
  | nil => exact ⟨digitsLe_zero 1, fun c => by simp [supportToPacked, elemNat, digit256_zero]⟩
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp hnodup; rcases ih hnd.2 with ⟨hle_xs, hspec_xs⟩
    have hcons : supportToPacked (x :: xs) = 256 ^ x + supportToPacked xs := by
      unfold supportToPacked; simp only [List.foldl_cons, Nat.zero_add]; exact supportToPacked_fold_add (256 ^ x) xs
    have hpow_le : DigitsLe 1 (256 ^ x) := fun c => by rw [digit256_pow256]; split <;> omega
    have hspec : ∀ c, digit256 (supportToPacked (x :: xs)) c = if elemNat c (x :: xs) then 1 else 0 := by
      intro c; rw [hcons, digit256_add_no_carry (by decide) hpow_le hle_xs c, digit256_pow256, hspec_xs c]
      by_cases hcx : c = x
      · subst hcx
        have hnot : elemNat c xs = false := Bool.eq_false_iff.mpr fun ht => hnd.1 ((elemNat_eq_true_iff c xs).mp ht)
        simp [elemNat, hnot]
      · simp [elemNat, beq_false_of_ne hcx, hcx]
    exact ⟨fun c => by rw [hspec c]; split <;> omega, hspec⟩
theorem supportToPacked_zeroAbove (cols : List Nat) (hnodup : cols.Nodup)
    (hlt : ∀ q, q ∈ cols → q < 256) : ZeroAbove 256 (supportToPacked cols) := fun c hc => by
  rw [(supportToPacked_spec cols hnodup).2 c]
  have hnot : elemNat c cols = false := Bool.eq_false_iff.mpr fun ht => by
    have := hlt c ((elemNat_eq_true_iff c cols).mp ht); omega
  simp [hnot]
theorem supportToPacked_parity (cols : List Nat) (hnodup : cols.Nodup) :
    digitParity (supportToPacked cols) = rowVec cols := funext fun c => by
  simp only [digitParity, rowVec, (supportToPacked_spec cols hnodup).2 c]; cases elemNat c cols <;> decide

theorem strictlySorted_cons_split (n a b : Nat) (bs : List Nat)
    (h : isStrictlySortedBelow n (a :: b :: bs) = true) :
    a < n ∧ a < b ∧ isStrictlySortedBelow n (b :: bs) = true := by
  have hu : (decide (a < n) && (decide (a < b) && isStrictlySortedBelow n (b :: bs))) = true := h
  simpa [Bool.and_eq_true] using hu
theorem strictlySorted_tail_gt (n z : Nat) (zs : List Nat)
    (hz : isStrictlySortedBelow n (z :: zs) = true) : ∀ w, w ∈ zs → z < w := by
  induction zs generalizing z with
  | nil => intro _ hw; cases hw
  | cons c cs ih =>
    intro w hw; rcases strictlySorted_cons_split n z c cs hz with ⟨_, hzc, hcs⟩
    cases List.mem_cons.mp hw with | inl heq => subst heq; exact hzc | inr hmem => exact Nat.lt_trans hzc (ih c hcs w hmem)

theorem strictlySorted_implies_nodup_and_lt (n : Nat) (xs : List Nat)
    (h : isStrictlySortedBelow n xs = true) : xs.Nodup ∧ ∀ q, q ∈ xs → q < n := by
  induction xs with
  | nil => exact ⟨List.nodup_nil, fun _ hq => by cases hq⟩
  | cons a rest ih =>
    have ha_not : a ∉ rest := fun hm => Nat.lt_irrefl a (strictlySorted_tail_gt n a rest h a hm)
    cases rest with
    | nil =>
      simp only [isStrictlySortedBelow, Bool.and_true, decide_eq_true_eq] at h
      refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun q hq => ?_⟩
      cases List.mem_singleton.mp hq; exact h
    | cons b bs =>
      rcases strictlySorted_cons_split n a b bs h with ⟨han, _, hbs⟩
      rcases ih hbs with ⟨hnd, hlt⟩
      refine ⟨List.nodup_cons.mpr ⟨ha_not, hnd⟩, fun q hq => ?_⟩
      cases List.mem_cons.mp hq with
      | inl heq => subst heq; exact han
      | inr hmem => exact hlt q hmem

def TreeSpan (S : Vec → Prop) (bound : Nat) (t : PackedTree) : Prop :=
  ∀ m : Nat,
    DigitsLe bound (sumPackedTree t m) ∧ ZeroAbove 256 (sumPackedTree t m) ∧ S (digitParity (sumPackedTree t m))

theorem digitParity_zero : digitParity 0 = vecZero := by
  funext c; simp [digitParity, digit256_zero, vecZero]

theorem buildTreeAux_treeSpan {S : Vec → Prop} (hS : Subspace S) :
    ∀ (d : Nat) (xs : List Nat), d ≤ 7 →
      (∀ x, x ∈ xs → DigitsLe 1 x ∧ ZeroAbove 256 x ∧ S (digitParity x)) →
      TreeSpan S (2 ^ d) (buildTreeAux d xs).1 ∧
        ∀ x, x ∈ (buildTreeAux d xs).2 → DigitsLe 1 x ∧ ZeroAbove 256 x ∧ S (digitParity x) := by
  intro d
  induction d with
  | zero =>
    intro xs _ hxs
    cases xs with
    | nil =>
      refine ⟨fun _ => ?_, fun _ h => by cases h⟩
      simp only [buildTreeAux, sumPackedTree]
      exact ⟨digitsLe_zero 1, zeroAbove_zero 256, digitParity_zero ▸ hS.1⟩
    | cons a rest =>
      have ha := hxs a List.mem_cons_self
      refine ⟨fun m => ?_, fun x hx => hxs x (List.mem_cons_of_mem a hx)⟩
      simp only [buildTreeAux, sumPackedTree]; split
      · exact ha
      · exact ⟨digitsLe_zero 1, zeroAbove_zero 256, digitParity_zero ▸ hS.1⟩
  | succ k ih =>
    intro xs hle hxs
    have hk : k ≤ 7 := by omega
    have hpow_lt : 2 ^ k + 2 ^ k < 256 := by
      have : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega); omega
    rcases ih xs hk hxs with ⟨hl, hr1⟩
    rcases ih (buildTreeAux k xs).2 hk hr1 with ⟨hr, hr2⟩
    refine ⟨fun m => ?_, hr2⟩
    simp only [buildTreeAux, sumPackedTree]; split
    · exact ⟨digitsLe_zero (2 ^ (k + 1)), zeroAbove_zero 256, digitParity_zero ▸ hS.1⟩
    · rcases hl (m % 2 ^ 2 ^ k) with ⟨hdl, hzl, hsl⟩
      rcases hr (m / 2 ^ 2 ^ k) with ⟨hdr, hzr, hsr⟩
      have hpow_eq : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      refine ⟨hpow_eq ▸ digitsLe_add hpow_lt hdl hdr, zeroAbove_add hpow_lt hdl hdr hzl hzr, ?_⟩
      have hpar : digitParity (sumPackedTree (buildTreeAux k xs).1 (m % 2 ^ 2 ^ k) +
          sumPackedTree (buildTreeAux k (buildTreeAux k xs).2).1 (m / 2 ^ 2 ^ k)) =
          vecXor (digitParity (sumPackedTree (buildTreeAux k xs).1 (m % 2 ^ 2 ^ k)))
                 (digitParity (sumPackedTree (buildTreeAux k (buildTreeAux k xs).2).1 (m / 2 ^ 2 ^ k))) := by
        funext c; exact digitParity_add_no_carry hpow_lt hdl hdr c
      rw [hpar]; exact hS.2 _ _ hsl hsr

theorem allBytesEven_tree_implies_mem {S : Vec → Prop} {t : PackedTree} {comb target : Nat}
    (ht : TreeSpan S 128 t) (hd : DigitsLe 1 target) (hz : ZeroAbove 256 target)
    (heven : allBytesEven 8 (sumPackedTree t comb + target) = true) : S (digitParity target) := by
  rcases ht comb with ⟨hdt, hzt, hst⟩
  have heq : digitParity target = digitParity (sumPackedTree t comb) := by
    funext c
    by_cases hc : c < 256
    · have h0 := allBytesEven_implies_digit_even 8 (sumPackedTree t comb + target) c hc heven
      have hp : digitParity (sumPackedTree t comb + target) c = false := by simp [digitParity, h0]
      rw [digitParity_add_no_carry (by decide) hdt hd c] at hp
      cases a : digitParity (sumPackedTree t comb) c <;> cases b : digitParity target c <;> simp_all
    · simp [digitParity, hz c (Nat.le_of_not_lt hc), hzt c (Nat.le_of_not_lt hc)]
  rw [heq]; exact hst

theorem checkZipAll_implies_all_right {f : Nat → Nat → Bool} {xs ys : List Nat}
    (h : checkZipAll f xs ys = true) : ∀ y, y ∈ ys → ∃ x, f x y = true := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => intro _ hm; cases hm | cons _ _ => simp [checkZipAll] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [checkZipAll] at h
    | cons b bs =>
      unfold checkZipAll at h; split at h
      · rename_i hfab; intro y hy
        cases List.mem_cons.mp hy with | inl heq => subst heq; exact ⟨a, hfab⟩ | inr hmem => exact ih h y hmem
      · cases h

theorem verifyBitRowspaceBasis_implies_basisTree_span {n : Nat} {rows : List (List Nat)}
    {basis pivots basisFromRows rowsFromBasis : List Nat}
    (h : verifyBitRowspaceBasis n rows basis pivots basisFromRows rowsFromBasis = true) :
    TreeSpan (InRowspace rows) 128 (buildPackedTree 7 (basis.map (expandBitsToBytes 8))) := by
  unfold verifyBitRowspaceBasis at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn : n ≤ 256 := h.1.1.1.1.1.1.1.1.1
  have hvalid : allRowsValid n rows = true := h.1.1.1.1.1.1.2
  have hzip := h.2.1
  have hrow_props : ∀ x, x ∈ rows.map supportToPacked →
      DigitsLe 1 x ∧ ZeroAbove 256 x ∧ InRowspace rows (digitParity x) := by
    intro x hx; rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
    rcases strictlySorted_implies_nodup_and_lt n r (List.all_eq_true.mp hvalid r hr) with ⟨hnd, hlt⟩
    refine ⟨(supportToPacked_spec r hnd).1,
            supportToPacked_zeroAbove r hnd (fun q hq => Nat.lt_of_lt_of_le (hlt q hq) hn), ?_⟩
    rw [supportToPacked_parity r hnd, ← vecXor_zero_right (rowVec r)]
    exact InRowspace.xorRow r hr vecZero InRowspace.zero
  have hrowTree := (buildTreeAux_treeSpan (inRowspace_subspace rows) 7 (rows.map supportToPacked) (by decide) hrow_props).1
  have hbasis_props : ∀ pb, pb ∈ basis.map (expandBitsToBytes 8) →
      DigitsLe 1 pb ∧ ZeroAbove 256 pb ∧ InRowspace rows (digitParity pb) := by
    intro pb hpb; rcases List.mem_map.mp hpb with ⟨b, _, rfl⟩
    have hd : DigitsLe 1 (expandBitsToBytes 8 b) := fun c => by rw [expandBitsToBytes_spec]; split <;> omega
    have hz : ZeroAbove 256 (expandBitsToBytes 8 b) := fun c hc => by
      rw [expandBitsToBytes_spec]; simp [show ¬ c < 2 ^ 8 by omega]
    rcases checkZipAll_implies_all_right hzip (expandBitsToBytes 8 b) hpb with ⟨comb, hcomb⟩
    exact ⟨hd, hz, allBytesEven_tree_implies_mem hrowTree hd hz hcomb⟩
  exact (buildTreeAux_treeSpan (inRowspace_subspace rows) 7 (basis.map (expandBitsToBytes 8)) (by decide) hbasis_props).1

end FoundryCore.RowspaceCertSound
