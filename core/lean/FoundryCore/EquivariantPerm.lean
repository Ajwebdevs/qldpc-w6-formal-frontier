import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbHelper

namespace FoundryCore.EquivariantPerm

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.RowspaceCertSound FoundryCore.ExactBbHelper

def description : String :=
  "Generic finite-bijection permutation primitives, PermBij soundness, and row-image invariance lemmas for equivariant CSS proofs."

def permAt (p : List Nat) (q : Nat) : Nat := p.getD q 0

def permVec (n : Nat) (fInv : List Nat) (v : Vec) : Vec :=
  fun q => if q < n then v (permAt fInv q) else false

def isPermBijection (n : Nat) (f fInv : List Nat) : Bool :=
  f.length == n && fInv.length == n &&
    (List.range n).all fun q =>
      let y := permAt f q
      let x := permAt fInv q
      y < n && x < n && permAt fInv y == q && permAt f x == q

structure PermBij (n : Nat) (f fInv : List Nat) : Prop where
  f_lt : ∀ q, q < n → permAt f q < n
  inv_lt : ∀ q, q < n → permAt fInv q < n
  inv_f : ∀ q, q < n → permAt fInv (permAt f q) = q
  f_inv : ∀ q, q < n → permAt f (permAt fInv q) = q

theorem PermBij.symm {n : Nat} {f fInv : List Nat} (hb : PermBij n f fInv) : PermBij n fInv f :=
  ⟨hb.inv_lt, hb.f_lt, hb.f_inv, hb.inv_f⟩

theorem isPermBijection_sound {n : Nat} {f fInv : List Nat}
    (h : isPermBijection n f fInv = true) : PermBij n f fInv := by
  unfold isPermBijection at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hall := List.all_eq_true.mp h.2
  have hstep : ∀ q, q < n →
      permAt f q < n ∧ permAt fInv q < n ∧
      permAt fInv (permAt f q) = q ∧ permAt f (permAt fInv q) = q := fun q hq => by
    have hq' := hall q (List.mem_range.mpr hq)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq'
    exact ⟨hq'.1.1.1, hq'.1.1.2, hq'.1.2, hq'.2⟩
  exact ⟨fun q hq => (hstep q hq).1, fun q hq => (hstep q hq).2.1,
    fun q hq => (hstep q hq).2.2.1, fun q hq => (hstep q hq).2.2.2⟩

theorem permVec_supported (n : Nat) (fInv : List Nat) (v : Vec) :
    IsSupportedBelow n (permVec n fInv v) := by
  intro q hq; unfold permVec at hq
  by_cases hlt : q < n
  · exact hlt
  · simp [hlt] at hq

theorem permVec_zero (n : Nat) (fInv : List Nat) : permVec n fInv vecZero = vecZero := by
  funext q; unfold permVec vecZero; by_cases hq : q < n <;> simp [hq]

theorem permVec_vecXor (n : Nat) (fInv : List Nat) (u v : Vec) :
    permVec n fInv (vecXor u v) = vecXor (permVec n fInv u) (permVec n fInv v) := by
  funext q; unfold permVec vecXor; by_cases hq : q < n <;> simp [hq]

theorem permVec_inv_cancel {n : Nat} {f fInv : List Nat} (hb : PermBij n f fInv)
    {v : Vec} (hsup : IsSupportedBelow n v) : permVec n f (permVec n fInv v) = v := by
  funext q; unfold permVec
  by_cases hq : q < n
  · have hfq : permAt f q < n := hb.f_lt q hq
    simp [hq, hfq, hb.inv_f q hq]
  · simp only [hq, ↓reduceIte]
    cases hvq : v q with
    | false => rfl
    | true => exact absurd (hsup q hvq) hq

theorem map_permAt_nodup {n : Nat} {f fInv : List Nat} (hb : PermBij n f fInv)
    {r : List Nat} (hnd : r.Nodup) (hlt : ∀ q, q ∈ r → q < n) : (r.map (permAt f)).Nodup := by
  induction r with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hc := List.nodup_cons.mp hnd
    have hx_lt : x < n := hlt x List.mem_cons_self
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hc.2 (fun y hy => hlt y (List.mem_cons_of_mem x hy))⟩
    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
    have hy_lt : y < n := hlt y (List.mem_cons_of_mem x hy)
    have hinv : permAt fInv (permAt f y) = permAt fInv (permAt f x) := congrArg (permAt fInv) heq
    rw [hb.inv_f y hy_lt, hb.inv_f x hx_lt] at hinv
    exact hc.1 (hinv ▸ hy)

def rowMatchesPerm (f : List Nat) (r r' : List Nat) : Bool :=
  r.length == r'.length && r.all fun q => elemNat (permAt f q) r'

def isMatrixPermMap (n : Nat) (f : List Nat) (rows1 rows2 : List (List Nat)) : Bool :=
  allRowsValid n rows1 && allRowsValid n rows2 &&
    rows1.all fun r => rows2.any fun r' => rowMatchesPerm f r r'

theorem rowMatchesPerm_mem_iff {n : Nat} {f fInv : List Nat} (hb : PermBij n f fInv)
    {r r' : List Nat} (hnd : r.Nodup) (hlt : ∀ q, q ∈ r → q < n) (hlt' : ∀ q, q ∈ r' → q < n)
    (hm : rowMatchesPerm f r r' = true) : ∀ q, q ∈ r' ↔ q < n ∧ permAt fInv q ∈ r := by
  unfold rowMatchesPerm at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
  have hsub : ∀ x, x ∈ r.map (permAt f) → x ∈ r' := fun x hx => by
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact (elemNat_eq_true_iff _ r').mp (List.all_eq_true.mp hm.2 y hy)
  have hnd_m := map_permAt_nodup hb hnd hlt
  have hlen : (r.map (permAt f)).length = r'.length := by rw [List.length_map, hm.1]
  have heq_mem : ∀ x, x ∈ r' ↔ x ∈ r.map (permAt f) := fun x => ⟨fun hxr' =>
    Classical.byContradiction fun hnot => by
      have hle := nodup_length_le_of_subset (List.nodup_cons.mpr ⟨hnot, hnd_m⟩)
        (fun y hy => by cases List.mem_cons.mp hy with | inl h => subst h; exact hxr' | inr h => exact hsub y h)
      simp only [List.length_cons] at hle; omega, hsub x⟩
  intro q; constructor
  · intro hqr'
    have hq_lt : q < n := hlt' q hqr'
    rcases List.mem_map.mp ((heq_mem q).mp hqr') with ⟨y, hy, heq⟩
    refine ⟨hq_lt, ?_⟩; rw [← heq, hb.inv_f y (hlt y hy)]; exact hy
  · rintro ⟨hq_lt, hinv⟩
    exact (heq_mem q).mpr (List.mem_map.mpr ⟨permAt fInv q, hinv, hb.f_inv q hq_lt⟩)

theorem permVec_rowVec {n : Nat} {f fInv : List Nat} (hb : PermBij n f fInv)
    {r r' : List Nat} (hnd : r.Nodup) (hlt : ∀ q, q ∈ r → q < n) (hlt' : ∀ q, q ∈ r' → q < n)
    (hm : rowMatchesPerm f r r' = true) : permVec n fInv (rowVec r) = rowVec r' := by
  funext q; have hiff := rowMatchesPerm_mem_iff hb hnd hlt hlt' hm q
  unfold permVec rowVec
  by_cases hq : q < n
  · simp only [hq, ↓reduceIte]
    by_cases hmem : q ∈ r'
    · rw [(elemNat_eq_true_iff q r').mpr hmem, (elemNat_eq_true_iff _ r).mpr (hiff.mp hmem).2]
    · have hf1 : elemNat q r' = false := Bool.eq_false_iff.mpr fun h => hmem ((elemNat_eq_true_iff q r').mp h)
      have hf2 : elemNat (permAt fInv q) r = false :=
        Bool.eq_false_iff.mpr fun h => hmem (hiff.mpr ⟨hq, (elemNat_eq_true_iff _ r).mp h⟩)
      rw [hf1, hf2]
  · simp only [hq, ↓reduceIte]
    have hnm : q ∉ r' := fun h => hq (hlt' q h)
    exact (Bool.eq_false_iff.mpr fun h => hnm ((elemNat_eq_true_iff q r').mp h)).symm

end FoundryCore.EquivariantPerm
