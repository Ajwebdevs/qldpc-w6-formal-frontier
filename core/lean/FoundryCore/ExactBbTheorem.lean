import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbCore
import FoundryCore.ExactBbHelper
import FoundryCore.ExactBbDfsSound
import FoundryCore.ExactBbDfsProof
import FoundryCore.ExactBbSound

namespace FoundryCore.ExactBbTheorem

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.RowspaceCertSound
open FoundryCore.ExactBbCore FoundryCore.ExactBbHelper FoundryCore.ExactBbDfsSound
open FoundryCore.ExactBbDfsProof FoundryCore.ExactBbSound

def description : String :=
  "Cyclic-shift bijection, shiftVec invariance lemmas, and dotRow parity invariance for orbit-reduced exact CSS distance certification."

theorem shiftQubit_div_mod {p s q : Nat} (hp : 0 < p) :
    shiftQubit p s q / p = q / p ∧ shiftQubit p s q % p = (q % p + s) % p := by
  unfold shiftQubit
  have hlt : (q % p + s) % p < p := Nat.mod_lt _ hp
  have h1 : (q / p * p + (q % p + s) % p) / p = q / p := by
    rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, Nat.add_zero]
  have h2 : (q / p * p + (q % p + s) % p) % p = (q % p + s) % p := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  exact ⟨h1, h2⟩

theorem shiftQubit_lt {p numBlocks s q : Nat} (hp : 0 < p) (hq : q < numBlocks * p) :
    shiftQubit p s q < numBlocks * p := by
  have hdiv : q / p < numBlocks := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
  have hmod : (q % p + s) % p < p := Nat.mod_lt _ hp
  unfold shiftQubit
  have hle : (q / p + 1) * p ≤ numBlocks * p := Nat.mul_le_mul_right p hdiv
  rw [Nat.add_mul, Nat.one_mul] at hle; omega

theorem shiftQubit_add {p s1 s2 q : Nat} (hp : 0 < p) :
    shiftQubit p s2 (shiftQubit p s1 q) = shiftQubit p (s1 + s2) q := by
  have hdm := shiftQubit_div_mod (p := p) (s := s1) (q := q) hp
  change (shiftQubit p s1 q) / p * p + ((shiftQubit p s1 q) % p + s2) % p =
    q / p * p + (q % p + (s1 + s2)) % p
  rw [hdm.1, hdm.2, Nat.mod_add_mod, Nat.add_assoc]

theorem shiftQubit_zero (p q : Nat) : shiftQubit p 0 q = q := by
  unfold shiftQubit; simp only [Nat.add_zero, Nat.mod_mod]
  rw [Nat.mul_comm]; exact Nat.div_add_mod q p

theorem shiftQubit_period (p q : Nat) : shiftQubit p p q = q := by
  unfold shiftQubit; rw [Nat.add_mod_right, Nat.mod_mod, Nat.mul_comm]; exact Nat.div_add_mod q p

theorem shiftQubit_mod_shift (p s q : Nat) : shiftQubit p s q = shiftQubit p (s % p) q := by
  unfold shiftQubit; congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem shiftQubit_cancel {p s q : Nat} (hp : 0 < p) (hs : s ≤ p) :
    shiftQubit p (p - s) (shiftQubit p s q) = q ∧ shiftQubit p s (shiftQubit p (p - s) q) = q := by
  rw [shiftQubit_add hp, shiftQubit_add hp]
  have h1 : s + (p - s) = p := by omega
  have h2 : (p - s) + s = p := by omega
  rw [h1, h2, shiftQubit_period]; exact ⟨rfl, rfl⟩

def shiftVec (p s : Nat) (v : Vec) : Vec := fun q => v (shiftQubit p (p - s % p) q)

theorem shiftVec_zero (p : Nat) (v : Vec) : shiftVec p 0 v = v := by
  funext q; simp [shiftVec, shiftQubit_period]

theorem shiftVec_step {p s : Nat} (hp : 0 < p) (v : Vec) :
    shiftVec p (s + 1) v = shiftVec p 1 (shiftVec p s v) := by
  funext q; unfold shiftVec
  have hm : shiftQubit p (p - s % p) (shiftQubit p (p - 1 % p) q) = shiftQubit p (p - (s + 1) % p) q := by
    rw [shiftQubit_add hp]; unfold shiftQubit; congr 1
    have hmod : (p - 1 % p + (p - s % p)) % p = (p - (s + 1) % p) % p := by
      have h2 : s % p < p := Nat.mod_lt s hp
      by_cases h1p : p = 1
      · subst h1p; simp
      · have h1e : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1e]
        by_cases hwrap : s % p + 1 = p
        · have hs1 : (s + 1) % p = 0 := by rw [Nat.add_mod, h1e, hwrap, Nat.mod_self]
          rw [hs1, Nat.sub_zero, Nat.mod_self]
          have hsum : p - 1 + (p - s % p) = p := by omega
          rw [hsum, Nat.mod_self]
        · have hs1 : (s + 1) % p = s % p + 1 := by
            rw [Nat.add_mod, h1e, Nat.mod_eq_of_lt (by omega)]
          rw [hs1]
          have hsum : p - 1 + (p - s % p) = p + (p - (s % p + 1)) := by omega
          rw [hsum, Nat.add_mod_left]
    rw [Nat.add_mod, hmod, ← Nat.add_mod]
  rw [hm]

theorem map_shiftQubit_nodup {p s : Nat} (hp : 0 < p) {r : List Nat} (hnd : r.Nodup) :
    (r.map (shiftQubit p s)).Nodup := by
  have hlt : s % p ≤ p := Nat.le_of_lt (Nat.mod_lt s hp)
  have hinv_id : ∀ z, shiftQubit p (p - s % p) (shiftQubit p s z) = z := fun z => by
    rw [shiftQubit_mod_shift p s z]; exact (shiftQubit_cancel hp hlt).1
  induction r with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hc := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hc.2⟩
    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
    have hinv : shiftQubit p (p - s % p) (shiftQubit p s y) = shiftQubit p (p - s % p) (shiftQubit p s x) :=
      congrArg _ heq
    rw [hinv_id y, hinv_id x] at hinv; exact hc.1 (hinv ▸ hy)

theorem rowMatchesShift_mem_iff {p : Nat} (hp : 0 < p) {r r' : List Nat}
    (hnd : r.Nodup) (hm : rowMatchesShift p r r' = true) :
    ∀ q, q ∈ r' ↔ shiftQubit p (p - 1 % p) q ∈ r := by
  unfold rowMatchesShift at hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  have hsub : ∀ x, x ∈ r.map (shiftQubit p 1) → x ∈ r' := by
    intro x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact (elemNat_eq_true_iff _ r').mp (List.all_eq_true.mp hm.2 y hy)
  have hnd_m := map_shiftQubit_nodup (s := 1) hp hnd
  have hlen : (r.map (shiftQubit p 1)).length = r'.length := by rw [List.length_map, hm.1]
  have heq_mem : ∀ x, x ∈ r' ↔ x ∈ r.map (shiftQubit p 1) := by
    intro x; constructor
    · intro hxr'; apply Classical.byContradiction; intro hnot
      have hle := nodup_length_le_of_subset (List.nodup_cons.mpr ⟨hnot, hnd_m⟩)
        (fun y hy => by cases List.mem_cons.mp hy with | inl h => subst h; exact hxr' | inr h => exact hsub y h)
      simp only [List.length_cons] at hle; omega
    · exact hsub x
  intro q; rw [heq_mem q, List.mem_map]
  have h1lt : 1 % p ≤ p := Nat.le_of_lt (Nat.mod_lt 1 hp)
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [shiftQubit_mod_shift p 1 y, (shiftQubit_cancel hp h1lt).1]; exact hy
  · intro hq
    refine ⟨shiftQubit p (p - 1 % p) q, hq, ?_⟩
    rw [shiftQubit_mod_shift p 1, (shiftQubit_cancel hp h1lt).2]

theorem dotRow_eq_filter_parity (v : Vec) (r : List Nat) :
    dotRow v r = decide ((r.filter v).length % 2 = 1) := by
  have haux : ∀ (acc : Bool) (xs : List Nat),
      dotRowAcc v acc xs = xor acc (decide ((xs.filter v).length % 2 = 1)) := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp [dotRowAcc]
    | cons x rest ih =>
      simp only [dotRowAcc, List.filter_cons]
      rw [ih (xor acc (v x))]
      cases hv : v x <;> cases acc <;> simp <;>
        (have h2 : (rest.filter v).length % 2 = 0 ∨ (rest.filter v).length % 2 = 1 := by omega;
         rcases h2 with h | h <;> simp [h, Nat.add_mod])
  simpa [dotRow] using haux false r

theorem shiftVec_preserves_weight {n p numBlocks s : Nat} (hp : 0 < p) (hn : n = numBlocks * p) (v : Vec) :
    hammingWeight n (shiftVec p s v) = hammingWeight n v := by
  have hlt : s % p ≤ p := Nat.le_of_lt (Nat.mod_lt s hp)
  have h1 : ((List.range n).filter v).length ≤ ((List.range n).filter (shiftVec p s v)).length := by
    have hnd := map_shiftQubit_nodup (s := s % p) hp (filter_nodup (p := v) (List.range n) List.nodup_range)
    have hle := nodup_length_le_of_subset (ys := (List.range n).filter (shiftVec p s v)) hnd (fun q hq => by
      rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
      rcases List.mem_filter.mp hx with ⟨hx_r, hx_v⟩
      refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, ?_⟩
      · rw [hn]; exact shiftQubit_lt hp (hn ▸ List.mem_range.mp hx_r)
      · unfold shiftVec; rw [(shiftQubit_cancel hp hlt).1]; exact hx_v)
    simpa [List.length_map] using hle
  have h2 : ((List.range n).filter (shiftVec p s v)).length ≤ ((List.range n).filter v).length := by
    have hnd := map_shiftQubit_nodup (s := p - s % p) hp (filter_nodup (p := shiftVec p s v) (List.range n) List.nodup_range)
    have hle := nodup_length_le_of_subset (ys := (List.range n).filter v) hnd (fun q hq => by
      rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
      rcases List.mem_filter.mp hx with ⟨hx_r, hx_v⟩
      refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, hx_v⟩
      rw [hn]; exact shiftQubit_lt hp (hn ▸ List.mem_range.mp hx_r))
    simpa [List.length_map] using hle
  unfold hammingWeight countOn; omega

end FoundryCore.ExactBbTheorem
