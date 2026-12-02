import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.PackedRowspaceSound
import FoundryCore.RowspaceCertSound

namespace FoundryCore.RankCertHelper

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.PackedRowspaceSound FoundryCore.RowspaceCertSound

def description : String :=
  "Helper lemmas connecting GF(2) linear combinations xorCombo to PackedTree parity sums, pivot coordinates, and bit-uniqueness."

def xorCombo : List Vec → Nat → Vec
  | [], _ => vecZero
  | v :: vs, m => if m % 2 = 1 then vecXor v (xorCombo vs (m / 2)) else xorCombo vs (m / 2)

def HasExactRank (rows : List (List Nat)) (r : Nat) : Prop :=
  ∃ B : List Vec, B.length = r ∧
    (∀ v : Vec, InRowspace rows v ↔ ∃ m, m < 2 ^ r ∧ v = xorCombo B m) ∧
    (∀ m1 m2, m1 < 2 ^ r → m2 < 2 ^ r → xorCombo B m1 = xorCombo B m2 → m1 = m2)

theorem xorCombo_zero (B : List Vec) : xorCombo B 0 = vecZero := by
  induction B with
  | nil => rfl
  | cons _ vs ih => simpa [xorCombo] using ih

theorem xorCombo_vecXor (B : List Vec) (m1 m2 : Nat) :
    vecXor (xorCombo B m1) (xorCombo B m2) = xorCombo B (m1 ^^^ m2) := by
  induction B generalizing m1 m2 with
  | nil => funext c; rfl
  | cons v vs ih =>
    have hdiv : (m1 ^^^ m2) / 2 = (m1 / 2) ^^^ (m2 / 2) :=
      Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_div_two, Nat.testBit_xor]
    have ht := Nat.xor_mod_two_eq_one (a := m1) (b := m2)
    unfold xorCombo; rw [hdiv, ← ih (m1 / 2) (m2 / 2)]
    by_cases h1 : m1 % 2 = 1 <;> by_cases h2 : m2 % 2 = 1
    · have h12 : ¬ (m1 ^^^ m2) % 2 = 1 := by simp_all
      simp only [h1, h2, h12, ↓reduceIte]
      funext c; simp only [vecXor]; cases v c <;> cases xorCombo vs (m1 / 2) c <;> cases xorCombo vs (m2 / 2) c <;> rfl
    · have h12 : (m1 ^^^ m2) % 2 = 1 := by simp_all
      simp only [h1, h2, h12, ↓reduceIte]
      funext c; simp only [vecXor]; cases v c <;> cases xorCombo vs (m1 / 2) c <;> cases xorCombo vs (m2 / 2) c <;> rfl
    · have h12 : (m1 ^^^ m2) % 2 = 1 := by simp_all
      simp only [h1, h2, h12, ↓reduceIte]
      funext c; simp only [vecXor]; cases v c <;> cases xorCombo vs (m1 / 2) c <;> cases xorCombo vs (m2 / 2) c <;> rfl
    · have h12 : ¬ (m1 ^^^ m2) % 2 = 1 := by simp_all
      simp only [h1, h2, h12, ↓reduceIte]

theorem xorCombo_mod_two_pow (B : List Vec) (m k : Nat) (hk : B.length ≤ k) :
    xorCombo B (m % 2 ^ k) = xorCombo B m := by
  induction B generalizing m k with
  | nil => rfl
  | cons v vs ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      have hk' : vs.length ≤ k' := by simp at hk; omega
      have hm2 : (m % 2 ^ (k' + 1)) % 2 = m % 2 := by
        rw [Nat.pow_succ, Nat.mod_mul_left_mod]
      have hd2 : (m % 2 ^ (k' + 1)) / 2 = (m / 2) % 2 ^ k' := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, Nat.mod_mul_right_div_self]
      unfold xorCombo; rw [hm2, hd2, ih (m / 2) k' hk']

theorem xorCombo_append (A B : List Vec) (m : Nat) :
    xorCombo (A ++ B) m = vecXor (xorCombo A (m % 2 ^ A.length)) (xorCombo B (m / 2 ^ A.length)) := by
  induction A generalizing m with
  | nil => simp [xorCombo, vecXor_zero_left]
  | cons v vs ih =>
    have hm2 : (m % 2 ^ (vs.length + 1)) % 2 = m % 2 := by
      rw [Nat.pow_succ, Nat.mod_mul_left_mod]
    have hd2 : (m % 2 ^ (vs.length + 1)) / 2 = (m / 2) % 2 ^ vs.length := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ vs.length) 2, Nat.mod_mul_right_div_self]
    have hdB : m / 2 ^ (vs.length + 1) = (m / 2) / 2 ^ vs.length := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ vs.length) 2, Nat.div_div_eq_div_mul]
    simp only [List.cons_append, List.length_cons, xorCombo, hm2, hd2, hdB, ih (m / 2)]
    split
    · funext c; simp only [vecXor]; cases v c <;> cases xorCombo vs ((m / 2) % 2 ^ vs.length) c <;> cases xorCombo B ((m / 2) / 2 ^ vs.length) c <;> rfl
    · rfl

theorem xorCombo_split_pow (A B : List Vec) (k m : Nat) (hA : A.length ≤ k) (hB : A.length < k → B = []) :
    xorCombo (A ++ B) m = vecXor (xorCombo A (m % 2 ^ k)) (xorCombo B (m / 2 ^ k)) := by
  by_cases heq : A.length = k
  · subst heq; exact xorCombo_append A B m
  · have hlt : A.length < k := by omega
    rw [hB hlt, List.append_nil, xorCombo, vecXor_zero_right, xorCombo_mod_two_pow A m k hA]

theorem buildTreeAux_take_drop (d : Nat) (xs : List Nat) (hd : d ≤ 7)
    (hxs : ∀ x, x ∈ xs → DigitsLe 1 x ∧ ZeroAbove 256 x) :
    (buildTreeAux d xs).2 = xs.drop (2 ^ d) ∧
      ∀ m, DigitsLe (2 ^ d) (sumPackedTree (buildTreeAux d xs).1 m) ∧
        digitParity (sumPackedTree (buildTreeAux d xs).1 m) =
          xorCombo ((xs.take (2 ^ d)).map digitParity) m := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil =>
      refine ⟨rfl, fun _ => ⟨digitsLe_zero 1, ?_⟩⟩
      simp [buildTreeAux, sumPackedTree, digitParity_zero, xorCombo]
    | cons a rest =>
      refine ⟨rfl, fun m => ?_⟩
      simp only [buildTreeAux, sumPackedTree, Nat.pow_zero, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, xorCombo]
      by_cases hm : m % 2 = 1
      · simp [hm, (hxs a List.mem_cons_self).1, vecXor_zero_right]
      · simp [hm, digitsLe_zero 1, digitParity_zero]
  | succ k ih =>
    have hk : k ≤ 7 := by omega
    have hpow_lt : 2 ^ k + 2 ^ k < 256 := by
      have : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega); omega
    rcases ih xs hk hxs with ⟨hdrop1, hl⟩
    have hxs2 : ∀ x, x ∈ xs.drop (2 ^ k) → DigitsLe 1 x ∧ ZeroAbove 256 x := fun x hx => hxs x (List.mem_of_mem_drop hx)
    rcases ih (xs.drop (2 ^ k)) hk hxs2 with ⟨hdrop2, hr⟩
    have hdrop : (buildTreeAux (k + 1) xs).2 = xs.drop (2 ^ (k + 1)) := by
      simp only [buildTreeAux, hdrop1, hdrop2, List.drop_drop, Nat.pow_succ]; congr 1; omega
    refine ⟨hdrop, fun m => ?_⟩
    simp only [buildTreeAux, hdrop1, sumPackedTree]
    by_cases hm0 : m = 0
    · subst hm0; simp only [beq_self_eq_true, ↓reduceIte, digitParity_zero, xorCombo_zero, and_true]
      exact digitsLe_zero (2 ^ (k + 1))
    · simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte]
      rcases hl (m % 2 ^ 2 ^ k) with ⟨hdl, hpl⟩
      rcases hr (m / 2 ^ 2 ^ k) with ⟨hdr, hpr⟩
      have hpow_eq : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      refine ⟨hpow_eq ▸ digitsLe_add hpow_lt hdl hdr, ?_⟩
      have hpar : digitParity (sumPackedTree (buildTreeAux k xs).1 (m % 2 ^ 2 ^ k) +
          sumPackedTree (buildTreeAux k (xs.drop (2 ^ k))).1 (m / 2 ^ 2 ^ k)) =
          vecXor (xorCombo ((xs.take (2 ^ k)).map digitParity) (m % 2 ^ 2 ^ k))
                 (xorCombo (((xs.drop (2 ^ k)).take (2 ^ k)).map digitParity) (m / 2 ^ 2 ^ k)) := by
        funext c; rw [digitParity_add_no_carry hpow_lt hdl hdr c, hpl, hpr]; rfl
      have hlen_le : ((xs.take (2 ^ k)).map digitParity).length ≤ 2 ^ k := by
        simp [List.length_take]; omega
      have hnil : ((xs.take (2 ^ k)).map digitParity).length < 2 ^ k →
          ((xs.drop (2 ^ k)).take (2 ^ k)).map digitParity = [] := fun hlt => by
        have hxl : xs.length < 2 ^ k := by simp [List.length_take] at hlt; omega
        simp [List.drop_eq_nil_of_le (Nat.le_of_lt hxl)]
      rw [hpar, ← xorCombo_split_pow _ _ (2 ^ k) m hlen_le hnil]
      have htake : xs.take (2 ^ (k + 1)) = xs.take (2 ^ k) ++ (xs.drop (2 ^ k)).take (2 ^ k) := by
        rw [← hpow_eq, List.take_add]
      rw [htake, List.map_append]

theorem expandBitsToBytes_parity {b : Nat} (hb : b < 2 ^ 256) :
    digitParity (expandBitsToBytes 8 b) = bitOfNat b := funext fun c => by
  simp only [digitParity, bitOfNat, expandBitsToBytes_spec]
  by_cases hc : c < 256
  · have hlt : c < 2 ^ 8 := by omega
    simp only [hlt, ↓reduceIte]; have : (b / 2 ^ c) % 2 % 2 = (b / 2 ^ c) % 2 := by omega
    rw [this]
  · have hge : 2 ^ 256 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : ¬ c < 2 ^ 8 := by omega
    simp only [hlt, ↓reduceIte, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb hge)]

theorem xorCombo_at_pivot (B : List Vec) (p idx m : Nat) (hidx : idx < B.length)
    (hB : ∀ i (hi : i < B.length), B[i] p = decide (idx = i)) :
    xorCombo B m p = decide ((m / 2 ^ idx) % 2 = 1) := by
  induction B generalizing idx m with
  | nil => cases hidx
  | cons v vs ih =>
    have h0 : v p = decide (idx = 0) := hB 0 (by simp)
    unfold xorCombo
    cases idx with
    | zero =>
      have hvs : ∀ i (hi : i < vs.length), vs[i] p = false := fun i hi => by
        have := hB (i + 1) (by simp; omega); simpa using this
      have hz : xorCombo vs (m / 2) p = false := by
        clear h0 hB ih hidx
        induction vs generalizing m with
        | nil => rfl
        | cons u us ihu =>
          unfold xorCombo
          have hu : u p = false := hvs 0 (by simp)
          have hus : ∀ i (hi : i < us.length), us[i] p = false := fun i hi => hvs (i + 1) (by simp; omega)
          split <;> simp [vecXor, hu, ihu (m / 2) hus]
      simp only [Nat.pow_zero, Nat.div_one]
      split <;> simp_all [vecXor]
    | succ idx' =>
      have hv0 : v p = false := by simpa using h0
      have hidx' : idx' < vs.length := by simp at hidx; omega
      have hvs : ∀ i (hi : i < vs.length), vs[i] p = decide (idx' = i) := fun i hi => by
        have := hB (i + 1) (by simp; omega); simpa using this
      have hih := ih idx' (m / 2) hidx' hvs
      have hd : m / 2 ^ (idx' + 1) = (m / 2) / 2 ^ idx' := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ idx') 2, Nat.div_div_eq_div_mul]
      rw [hd]; split <;> simp [vecXor, hv0, hih]

theorem nat_eq_of_bits_eq (r m1 m2 : Nat) (h1 : m1 < 2 ^ r) (h2 : m2 < 2 ^ r)
    (hbits : ∀ j, j < r → (m1 / 2 ^ j) % 2 = (m2 / 2 ^ j) % 2) : m1 = m2 := by
  induction r generalizing m1 m2 with
  | zero => simp at h1 h2; omega
  | succ k ih =>
    have h0 := hbits 0 (Nat.zero_lt_succ k); simp only [Nat.pow_zero, Nat.div_one] at h0
    have hdiv : m1 / 2 = m2 / 2 := ih (m1 / 2) (m2 / 2) (by rw [Nat.pow_succ] at h1; omega)
      (by rw [Nat.pow_succ] at h2; omega) (fun j hj => by
        have := hbits (j + 1) (Nat.succ_lt_succ hj)
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
        exact this)
    omega

end FoundryCore.RankCertHelper
