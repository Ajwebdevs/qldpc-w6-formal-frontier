import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear

namespace FoundryCore.PackedRowspaceSound

open FoundryCore.Gf2Core FoundryCore.Gf2Linear

def description : String :=
  "First-principles soundness proof connecting GMP byte-packed PackedTree arithmetic in Gf2Core to mathematical GF(2) vectors in Gf2Linear."

def digit256 (x c : Nat) : Nat := (x / 256 ^ c) % 256

def digitParity (x c : Nat) : Bool := decide (digit256 x c % 2 = 1)

def bitOfNat (b c : Nat) : Bool := decide ((b / 2 ^ c) % 2 = 1)

def DigitsLe (bound x : Nat) : Prop := ∀ c, digit256 x c ≤ bound

theorem digit256_zero (c : Nat) : digit256 0 c = 0 := by simp [digit256]

theorem digitsLe_zero (bound : Nat) : DigitsLe bound 0 := fun c => by simp [digit256]

theorem digitsLe_mono {b1 b2 x : Nat} (h : b1 ≤ b2) (hx : DigitsLe b1 x) : DigitsLe b2 x :=
  fun c => Nat.le_trans (hx c) h

theorem digit256_succ (z k : Nat) : digit256 z (k + 1) = digit256 (z / 256) k := by
  simp only [digit256, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.div_div_eq_div_mul]

theorem digit256_add_no_carry {ba bb a b : Nat} (hsum : ba + bb < 256)
    (ha : DigitsLe ba a) (hb : DigitsLe bb b) :
    ∀ c, digit256 (a + b) c = digit256 a c + digit256 b c := by
  intro c
  induction c generalizing a b with
  | zero =>
    have h1 := ha 0; have h2 := hb 0
    simp only [digit256, Nat.pow_zero, Nat.div_one] at h1 h2 ⊢; omega
  | succ k ih =>
    have h1 := ha 0; have h2 := hb 0
    simp only [digit256, Nat.pow_zero, Nat.div_one] at h1 h2
    have hdiv : (a + b) / 256 = a / 256 + b / 256 := by omega
    rw [digit256_succ (a + b) k, digit256_succ a k, digit256_succ b k, hdiv]
    exact ih (fun j => by rw [← digit256_succ a j]; exact ha (j + 1))
             (fun j => by rw [← digit256_succ b j]; exact hb (j + 1))

theorem digitsLe_add {ba bb a b : Nat} (hsum : ba + bb < 256)
    (ha : DigitsLe ba a) (hb : DigitsLe bb b) : DigitsLe (ba + bb) (a + b) := fun c => by
  rw [digit256_add_no_carry hsum ha hb c]
  exact Nat.add_le_add (ha c) (hb c)

theorem digitParity_add_no_carry {ba bb a b : Nat} (hsum : ba + bb < 256)
    (ha : DigitsLe ba a) (hb : DigitsLe bb b) (c : Nat) :
    digitParity (a + b) c = xor (digitParity a c) (digitParity b c) := by
  simp only [digitParity, digit256_add_no_carry hsum ha hb c]
  have h1 : digit256 a c % 2 = 0 ∨ digit256 a c % 2 = 1 := by omega
  have h2 : digit256 b c % 2 = 0 ∨ digit256 b c % 2 = 1 := by omega
  rcases h1 with ha0 | ha1
  · rcases h2 with hb0 | hb1
    · simp [Nat.add_mod, ha0, hb0]
    · simp [Nat.add_mod, ha0, hb1]
  · rcases h2 with hb0 | hb1
    · simp [Nat.add_mod, ha1, hb0]
    · simp [Nat.add_mod, ha1, hb1]

theorem allBytesEven_implies_digit_even (depth x c : Nat)
    (hc : c < 2 ^ depth) (h : allBytesEven depth x = true) :
    digit256 x c % 2 = 0 := by
  induction depth generalizing x c with
  | zero =>
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0; unfold allBytesEven allBytesPred at h
    simp only [beq_iff_eq] at h; simp only [digit256, Nat.pow_zero, Nat.div_one]; omega
  | succ k ih =>
    unfold allBytesEven allBytesPred at h
    by_cases hx0 : x = 0
    · subst hx0; simp [digit256]
    · have hne : (x == 0) = false := beq_false_of_ne hx0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases hlt : c < 2 ^ k
      · have ihlo := ih (x % 256 ^ 2 ^ k) c hlt h.1
        have hsplit : x = 256 ^ 2 ^ k * (x / 256 ^ 2 ^ k) + x % 256 ^ 2 ^ k :=
          (Nat.div_add_mod x (256 ^ 2 ^ k)).symm
        have hpow : 256 ^ 2 ^ k = 256 ^ c * 256 ^ (2 ^ k - c) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hpos : 0 < 256 ^ c := Nat.pow_pos (by decide)
        have hdiv : x / 256 ^ c =
            256 ^ (2 ^ k - c) * (x / 256 ^ 2 ^ k) + (x % 256 ^ 2 ^ k) / 256 ^ c := by
          calc x / 256 ^ c
            _ = (256 ^ 2 ^ k * (x / 256 ^ 2 ^ k) + x % 256 ^ 2 ^ k) / 256 ^ c := by rw [← hsplit]
            _ = (256 ^ c * (256 ^ (2 ^ k - c) * (x / 256 ^ 2 ^ k)) + x % 256 ^ 2 ^ k) / 256 ^ c := by
                rw [hpow, Nat.mul_assoc]
            _ = 256 ^ (2 ^ k - c) * (x / 256 ^ 2 ^ k) + (x % 256 ^ 2 ^ k) / 256 ^ c :=
                Nat.mul_add_div hpos _ _
        have heven : 256 ^ (2 ^ k - c) % 2 = 0 := by
          rcases (⟨2 ^ k - c - 1, by omega⟩ : ∃ d, 2 ^ k - c = d + 1) with ⟨d, hd⟩
          rw [hd, Nat.pow_succ]; omega
        simp only [digit256] at ihlo ⊢; rw [hdiv]
        have hm256 : ∀ z, (z % 256) % 2 = z % 2 := fun z => by omega
        rw [hm256] at ihlo ⊢; rw [Nat.add_mod, Nat.mul_mod, heven]; omega
      · have hc' : c - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hc; omega
        have ihhi := ih (x / 256 ^ 2 ^ k) (c - 2 ^ k) hc' h.2
        have hpow : 256 ^ c = 256 ^ 2 ^ k * 256 ^ (c - 2 ^ k) := by
          rw [← Nat.pow_add]; congr 1; omega
        simp only [digit256] at ihhi ⊢; rw [hpow, ← Nat.div_div_eq_div_mul]; exact ihhi

theorem digit256_pow256 (k c : Nat) : digit256 (256 ^ k) c = if c = k then 1 else 0 := by
  by_cases h : c = k
  · subst h; simp only [digit256, Nat.div_self (Nat.pow_pos (by decide : 0 < 256)), ↓reduceIte]
  · simp only [digit256, h, ↓reduceIte]
    by_cases hlt : k < c
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)]
    · have hpow : 256 ^ k = 256 ^ c * 256 ^ (k - c) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, Nat.mul_div_right _ (Nat.pow_pos (by decide : 0 < 256))]
      rcases (⟨k - c - 1, by omega⟩ : ∃ d, k - c = d + 1) with ⟨d, hd⟩
      rw [hd, Nat.pow_succ]; omega

theorem expandBitsToBytes_lt (depth b : Nat) : expandBitsToBytes depth b < 256 ^ (2 ^ depth) := by
  induction depth generalizing b with
  | zero => simp [expandBitsToBytes]; omega
  | succ j ihj =>
    unfold expandBitsToBytes
    by_cases hz : b = 0
    · subst hz; simp; exact Nat.pow_pos (by decide)
    · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
      have h1 := ihj (b % 2 ^ 2 ^ j); have h2 := ihj (b / 2 ^ 2 ^ j)
      have hpow : 256 ^ 2 ^ (j + 1) = 256 ^ 2 ^ j * 256 ^ 2 ^ j := by
        rw [← Nat.pow_add]; congr 1; rw [Nat.pow_succ]; omega
      rw [hpow]
      calc expandBitsToBytes j (b % 2 ^ 2 ^ j) + 256 ^ 2 ^ j * expandBitsToBytes j (b / 2 ^ 2 ^ j)
        _ < 256 ^ 2 ^ j + 256 ^ 2 ^ j * expandBitsToBytes j (b / 2 ^ 2 ^ j) := Nat.add_lt_add_right h1 _
        _ = 256 ^ 2 ^ j * (expandBitsToBytes j (b / 2 ^ 2 ^ j) + 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ 256 ^ 2 ^ j * 256 ^ 2 ^ j := Nat.mul_le_mul_left _ h2

theorem expandBitsToBytes_spec (depth b c : Nat) :
    digit256 (expandBitsToBytes depth b) c =
      if c < 2 ^ depth then (b / 2 ^ c) % 2 else 0 := by
  induction depth generalizing b c with
  | zero =>
    simp only [expandBitsToBytes, Nat.pow_zero]
    by_cases hc : c = 0
    · subst hc; simp [digit256]; omega
    · have hlt : ¬ c < 1 := by omega
      simp only [hlt, ↓reduceIte, digit256]
      have hge : 256 ≤ 256 ^ c :=
        calc 256 = 256 ^ 1 := by decide
          _ ≤ 256 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (by omega : b % 2 < 256 ^ c)]
  | succ k ih =>
    unfold expandBitsToBytes
    by_cases hb0 : b = 0
    · subst hb0; simp only [beq_self_eq_true, ↓reduceIte, digit256_zero]; split <;> simp
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
      have hlo_lt := expandBitsToBytes_lt k (b % 2 ^ 2 ^ k)
      by_cases hlt : c < 2 ^ k
      · have hlt2 : c < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        simp only [hlt2, ↓reduceIte]
        have hpow : 256 ^ 2 ^ k = 256 ^ c * 256 ^ (2 ^ k - c) := by rw [← Nat.pow_add]; congr 1; omega
        have hpos : 0 < 256 ^ c := Nat.pow_pos (by decide)
        have hdiv : (expandBitsToBytes k (b % 2 ^ 2 ^ k) + 256 ^ 2 ^ k * expandBitsToBytes k (b / 2 ^ 2 ^ k)) / 256 ^ c =
            expandBitsToBytes k (b % 2 ^ 2 ^ k) / 256 ^ c + 256 ^ (2 ^ k - c) * expandBitsToBytes k (b / 2 ^ 2 ^ k) := by
          rw [hpow, Nat.mul_assoc, Nat.add_comm, Nat.mul_add_div hpos, Nat.add_comm]
        have hmul256 : 256 ^ (2 ^ k - c) % 256 = 0 := by
          rcases (⟨2 ^ k - c - 1, by omega⟩ : ∃ d, 2 ^ k - c = d + 1) with ⟨d, hd⟩
          rw [hd, Nat.pow_succ]; omega
        have hih := ih (b % 2 ^ 2 ^ k) c; simp only [hlt, ↓reduceIte, digit256] at hih
        simp only [digit256]; rw [hdiv, Nat.add_mod, Nat.mul_mod, hmul256]
        have hmod : (expandBitsToBytes k (b % 2 ^ 2 ^ k) / 256 ^ c % 256 + 0 * (expandBitsToBytes k (b / 2 ^ 2 ^ k) % 256) % 256) % 256 =
            expandBitsToBytes k (b % 2 ^ 2 ^ k) / 256 ^ c % 256 := by simp
        rw [hmod, hih]
        have hp2 : 2 ^ 2 ^ k = 2 ^ c * 2 ^ (2 ^ k - c) := by rw [← Nat.pow_add]; congr 1; omega
        have hsplit : b = 2 ^ 2 ^ k * (b / 2 ^ 2 ^ k) + b % 2 ^ 2 ^ k := (Nat.div_add_mod b (2 ^ 2 ^ k)).symm
        have hdiv2 : b / 2 ^ c = 2 ^ (2 ^ k - c) * (b / 2 ^ 2 ^ k) + (b % 2 ^ 2 ^ k) / 2 ^ c := by
          calc b / 2 ^ c
            _ = (2 ^ 2 ^ k * (b / 2 ^ 2 ^ k) + b % 2 ^ 2 ^ k) / 2 ^ c := by rw [← hsplit]
            _ = (2 ^ c * (2 ^ (2 ^ k - c) * (b / 2 ^ 2 ^ k)) + b % 2 ^ 2 ^ k) / 2 ^ c := by
                rw [hp2, Nat.mul_assoc]
            _ = 2 ^ (2 ^ k - c) * (b / 2 ^ 2 ^ k) + (b % 2 ^ 2 ^ k) / 2 ^ c :=
                Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)) _ _
        have heven2 : 2 ^ (2 ^ k - c) % 2 = 0 := by
          rcases (⟨2 ^ k - c - 1, by omega⟩ : ∃ d, 2 ^ k - c = d + 1) with ⟨d, hd⟩
          rw [hd, Nat.pow_succ]; omega
        rw [hdiv2, Nat.add_mod, Nat.mul_mod, heven2]; omega
      · have hpow : 256 ^ c = 256 ^ 2 ^ k * 256 ^ (c - 2 ^ k) := by rw [← Nat.pow_add]; congr 1; omega
        have hdiv : (expandBitsToBytes k (b % 2 ^ 2 ^ k) + 256 ^ 2 ^ k * expandBitsToBytes k (b / 2 ^ 2 ^ k)) / 256 ^ 2 ^ k =
            expandBitsToBytes k (b / 2 ^ 2 ^ k) := by
          rw [Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 256)),
              Nat.div_eq_of_lt hlo_lt, Nat.add_zero]
        have hd : digit256 (expandBitsToBytes k (b % 2 ^ 2 ^ k) + 256 ^ 2 ^ k * expandBitsToBytes k (b / 2 ^ 2 ^ k)) c =
            digit256 (expandBitsToBytes k (b / 2 ^ 2 ^ k)) (c - 2 ^ k) := by
          simp only [digit256]; rw [hpow, ← Nat.div_div_eq_div_mul, hdiv]
        rw [hd, ih (b / 2 ^ 2 ^ k) (c - 2 ^ k)]
        by_cases hc2 : c < 2 ^ (k + 1)
        · have hsub : c - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hc2; omega
          simp only [hc2, hsub, ↓reduceIte]
          have hp2 : 2 ^ c = 2 ^ 2 ^ k * 2 ^ (c - 2 ^ k) := by rw [← Nat.pow_add]; congr 1; omega
          rw [hp2, ← Nat.div_div_eq_div_mul]
        · have hsub : ¬ c - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hc2; omega
          simp only [hc2, hsub, ↓reduceIte]

end FoundryCore.PackedRowspaceSound
