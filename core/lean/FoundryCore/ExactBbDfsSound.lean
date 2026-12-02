import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbCore
import FoundryCore.ExactBbHelper

namespace FoundryCore.ExactBbDfsSound

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.RowspaceCertSound
open FoundryCore.ExactBbCore FoundryCore.ExactBbHelper

def description : String :=
  "Soundness proof for connected-circuit branch-and-bound DFS (refuteDfs_sound), tree consistency extraction, and MRV/disjoint-pack pruning."

structure TreeValid (n : Nat) (checks : List (List Nat)) (maxColDeg : Nat) : Prop where
  n_le : n ≤ 256
  rows_valid : ∀ r, r ∈ checks → r.Nodup ∧ ∀ q, q ∈ r → q < n
  check_eq : ∀ c, c < checks.length → getListTree (buildListTree 7 checks) c = checks.getD c []
  col_sorted : ∀ q, q < n → isStrictlySortedBelow checks.length (getListTree (buildColChecksTree checks) q) = true
  col_deg : ∀ q, q < n → (getListTree (buildColChecksTree checks) q).length ≤ maxColDeg
  incidence : ∀ q c, q < n → c < checks.length →
    elemNat c (getListTree (buildColChecksTree checks) q) = elemNat q (getListTree (buildListTree 7 checks) c)

theorem verifyTreesConsistent_sound {n maxColDeg : Nat} {checks : List (List Nat)}
    (h : verifyTreesConsistent n checks maxColDeg = true) : TreeValid n checks maxColDeg := by
  unfold verifyTreesConsistent at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn : n ≤ 256 := h.1.1.1.1
  have hall : allRowsValid n checks = true := h.1.1.2
  have hchk := List.all_eq_true.mp h.1.2
  have hcol := List.all_eq_true.mp h.2
  refine ⟨hn, fun r hr => strictlySorted_implies_nodup_and_lt n r (List.all_eq_true.mp hall r hr),
    fun c hc => beq_iff_eq.mp (hchk c (List.mem_range.mpr hc)), ?_, ?_, ?_⟩
  · intro q hq
    have h1 := hcol q (List.mem_range.mpr hq)
    simp only [Bool.and_eq_true] at h1; exact h1.1.1
  · intro q hq
    have h1 := hcol q (List.mem_range.mpr hq)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1.2
  · intro q c hq hc
    have h1 := hcol q (List.mem_range.mpr hq)
    simp only [Bool.and_eq_true] at h1
    exact beq_iff_eq.mp (List.all_eq_true.mp h1.2 c (List.mem_range.mpr hc))

structure NodeMatch (n : Nat) (checks : List (List Nat)) (v : Vec)
    (picked : List Nat) (banBefore : Nat) (banned unsat : List Nat) (rem : Nat) : Prop where
  picked_ne : picked ≠ []
  picked_nd : picked.Nodup
  picked_lt : ∀ q, q ∈ picked → q < n
  picked_sub : ∀ q, q ∈ picked → v q = true
  picked_closed : ∀ q, q ∈ picked → q < banBefore ∨ q ∈ banned
  v_free : ∀ q, v q = true → q ∈ picked ∨ (banBefore ≤ q ∧ q ∉ banned)
  unsat_sorted : isStrictlySortedBelow checks.length unsat = true
  unsat_exact : ∀ c, c < checks.length → elemNat c unsat = dotRow (rowVec picked) (checks.getD c [])
  rem_bound : hammingWeight n (vecXor (rowVec picked) v) ≤ rem

theorem free_bit_in_unsat_check {n maxColDeg : Nat} {checks : List (List Nat)} {v : Vec}
    {picked banned unsat : List Nat} {banBefore rem c : Nat}
    (ht : TreeValid n checks maxColDeg) (hker : InKernel checks v)
    (hm : NodeMatch n checks v picked banBefore banned unsat rem) (hc : c ∈ unsat) :
    ∃ q, q ∈ filterFree banBefore banned (getListTree (buildListTree 7 checks) c) ∧
      vecXor (rowVec picked) v q = true ∧ q < n := by
  have hc_lt : c < checks.length := (strictlySorted_implies_nodup_and_lt checks.length unsat hm.unsat_sorted).2 c hc
  have hdot_p : dotRow (rowVec picked) (checks.getD c []) = true := by
    rw [← hm.unsat_exact c hc_lt]; exact (elemNat_eq_true_iff c unsat).mpr hc
  have hmem_c : checks.getD c [] ∈ checks := by
    have hget : checks.getD c [] = checks[c] := by simp [List.getD, hc_lt]
    rw [hget]; exact List.getElem_mem hc_lt
  have hdot_v : dotRow v (checks.getD c []) = false := hker (checks.getD c []) hmem_c
  have hdot_xor : dotRow (vecXor (rowVec picked) v) (checks.getD c []) = true := by
    rw [dotRow_vecXor, hdot_p, hdot_v]; rfl
  rcases exists_true_of_dotRow_true hdot_xor with ⟨q, hq_row, hq_xor⟩
  have hq_not_p : q ∉ picked := by
    intro hp
    have hvp : v q = true := hm.picked_sub q hp
    have hrp : rowVec picked q = true := (elemNat_eq_true_iff q picked).mpr hp
    simp [vecXor, hrp, hvp] at hq_xor
  have hq_v : v q = true := by
    have hrp : rowVec picked q = false :=
      Bool.eq_false_iff.mpr fun ht' => hq_not_p ((elemNat_eq_true_iff q picked).mp ht')
    simpa [vecXor, hrp] using hq_xor
  have hq_free : banBefore ≤ q ∧ q ∉ banned := by
    rcases hm.v_free q hq_v with hp | hf
    · exact absurd hp hq_not_p
    · exact hf
  have hq_lt : q < n := (ht.rows_valid (checks.getD c []) hmem_c).2 q hq_row
  refine ⟨q, (filterFree_mem_iff banBefore banned _ q).mpr ⟨?_, hq_free.1, hq_free.2⟩, hq_xor, hq_lt⟩
  rw [ht.check_eq c hc_lt]; exact hq_row

theorem degree_prune_false {n maxColDeg : Nat} {checks : List (List Nat)} {v : Vec}
    {picked banned unsat : List Nat} {banBefore rem : Nat}
    (ht : TreeValid n checks maxColDeg) (hker : InKernel checks v)
    (hm : NodeMatch n checks v picked banBefore banned unsat rem)
    (hgt : rem * maxColDeg < unsat.length) : False := by
  let fv : Vec := vecXor (rowVec picked) v
  let qs : List Nat := (List.range n).filter fv
  have hnd_u : unsat.Nodup := (strictlySorted_implies_nodup_and_lt checks.length unsat hm.unsat_sorted).1
  have hsub : ∀ c, c ∈ unsat → c ∈ qs.flatMap (getListTree (buildColChecksTree checks)) := by
    intro c hc
    have hc_lt : c < checks.length := (strictlySorted_implies_nodup_and_lt checks.length unsat hm.unsat_sorted).2 c hc
    rcases free_bit_in_unsat_check ht hker hm hc with ⟨q, hq_fc, hq_fv, hq_lt⟩
    have hq_row : q ∈ getListTree (buildListTree 7 checks) c :=
      ((filterFree_mem_iff banBefore banned _ q).mp hq_fc).1
    have hq_in_qs : q ∈ qs := List.mem_filter.mpr ⟨List.mem_range.mpr hq_lt, hq_fv⟩
    have hc_in_col : c ∈ getListTree (buildColChecksTree checks) q := by
      have hinc := ht.incidence q c hq_lt hc_lt
      rw [(elemNat_eq_true_iff q _).mpr hq_row] at hinc
      exact (elemNat_eq_true_iff c _).mp hinc
    exact List.mem_flatMap.mpr ⟨q, hq_in_qs, hc_in_col⟩
  have h1 := nodup_length_le_of_subset hnd_u hsub
  have h2 := flatMap_length_le_mul (f := getListTree (buildColChecksTree checks)) (k := maxColDeg)
    (xs := qs) (fun q hq => ht.col_deg q (List.mem_range.mp (List.mem_filter.mp hq).1))
  have h3 : qs.length ≤ rem := hm.rem_bound
  have h4 : qs.length * maxColDeg ≤ rem * maxColDeg := Nat.mul_le_mul_right maxColDeg h3
  omega

theorem scanUnsatMrv_sound {n maxColDeg : Nat} {checks : List (List Nat)} {v : Vec}
    {picked banned unsat : List Nat} {banBefore rem : Nat}
    (ht : TreeValid n checks maxColDeg) (hker : InKernel checks v)
    (hm : NodeMatch n checks v picked banBefore banned unsat rem)
    (cs : List Nat) (hcs : ∀ c, c ∈ cs → c ∈ unsat) (bestLen : Nat) (bestFree : List Nat)
    (hbest : bestFree.Nodup ∧ (∀ x, x ∈ bestFree → x < n ∧ banBefore ≤ x ∧ x ∉ banned) ∧
      (bestLen = 999 ∨ ∃ q, q ∈ bestFree ∧ vecXor (rowVec picked) v q = true ∧
      q < n ∧ banBefore ≤ q ∧ q ∉ banned)) :
    let res := scanUnsatMrv (buildListTree 7 checks) banBefore banned bestLen bestFree cs
    res.1 = false ∧ res.2.Nodup ∧ (∀ x, x ∈ res.2 → x < n ∧ banBefore ≤ x ∧ x ∉ banned) ∧ (cs ≠ [] ∨ bestLen ≠ 999 →
      ∃ q, q ∈ res.2 ∧ vecXor (rowVec picked) v q = true ∧ q < n ∧ banBefore ≤ q ∧ q ∉ banned) := by
  induction cs generalizing bestLen bestFree with
  | nil =>
    simp only [scanUnsatMrv, true_and]
    refine ⟨hbest.1, hbest.2.1, fun hne => ?_⟩
    rcases hne with h | h
    · exact absurd rfl h
    · rcases hbest.2.2 with h999 | hex
      · exact absurd h999 h
      · exact hex
  | cons c rest ih =>
    have hc_u : c ∈ unsat := hcs c List.mem_cons_self
    have hc_lt := (strictlySorted_implies_nodup_and_lt checks.length unsat hm.unsat_sorted).2 c hc_u
    have hget : checks.getD c [] = checks[c] := by simp [List.getD, hc_lt]
    rcases free_bit_in_unsat_check ht hker hm hc_u with ⟨q0, hq0_fc, hq0_fv, hq0_lt⟩
    let fc := filterFree banBefore banned (getListTree (buildListTree 7 checks) c)
    have hfc_all : ∀ x, x ∈ fc → x < n ∧ banBefore ≤ x ∧ x ∉ banned := by
      intro x hx
      have hi := (filterFree_mem_iff banBefore banned _ x).mp hx
      have hxr : x ∈ checks.getD c [] := by rw [← ht.check_eq c hc_lt]; exact hi.1
      exact ⟨(ht.rows_valid _ (hget ▸ List.getElem_mem hc_lt)).2 x hxr, hi.2.1, hi.2.2⟩
    have hfc_pos : 0 < fc.length := List.length_pos_of_mem hq0_fc
    have hne0 : ((filterFree banBefore banned (getListTree (buildListTree 7 checks) c)).length == 0) = false :=
      beq_false_of_ne (Nat.ne_of_gt (List.length_pos_of_mem hq0_fc))
    have hq0_info := (filterFree_mem_iff banBefore banned _ q0).mp hq0_fc
    have hq0_ex : ∃ q, q ∈ filterFree banBefore banned (getListTree (buildListTree 7 checks) c) ∧
        vecXor (rowVec picked) v q = true ∧ q < n ∧ banBefore ≤ q ∧ q ∉ banned :=
      ⟨q0, hq0_fc, hq0_fv, hq0_lt, hq0_info.2.1, hq0_info.2.2⟩
    have hrest : ∀ x, x ∈ rest → x ∈ unsat := fun x hx => hcs x (List.mem_cons_of_mem c hx)
    have hfc_nd : (filterFree banBefore banned (getListTree (buildListTree 7 checks) c)).Nodup := by
      have hrow_nd := (ht.rows_valid _ (hget ▸ List.getElem_mem hc_lt)).1
      have hff_nd : ∀ ys : List Nat, ys.Nodup → (filterFree banBefore banned ys).Nodup := by
        intro ys; induction ys with
        | nil => intro _; exact List.nodup_nil
        | cons a as iha =>
          intro hnd; have hc' := List.nodup_cons.mp hnd; unfold filterFree; split
          · exact List.nodup_cons.mpr ⟨fun hm' => hc'.1 ((filterFree_mem_iff _ _ _ _).mp hm').1, iha hc'.2⟩
          · exact iha hc'.2
      exact hff_nd _ (ht.check_eq c hc_lt ▸ hrow_nd)
    have hfc_le : (filterFree banBefore banned (getListTree (buildListTree 7 checks) c)).length ≤ n := by
      simpa [List.length_range] using nodup_length_le_of_subset hfc_nd (fun x hx => List.mem_range.mpr (hfc_all x hx).1)
    have := ht.n_le
    simp only [scanUnsatMrv, hne0, Bool.false_eq_true, ↓reduceIte]
    split
    · have hres := ih hrest (filterFree banBefore banned (getListTree (buildListTree 7 checks) c)).length
        (filterFree banBefore banned (getListTree (buildListTree 7 checks) c)) ⟨hfc_nd, hfc_all, Or.inr hq0_ex⟩
      exact ⟨hres.1, hres.2.1, hres.2.2.1, fun _ => hres.2.2.2 (Or.inr (by omega))⟩
    · rename_i hnlt
      have hres := ih hrest bestLen bestFree hbest
      exact ⟨hres.1, hres.2.1, hres.2.2.1, fun _ => hres.2.2.2 (Or.inr (by omega))⟩

end FoundryCore.ExactBbDfsSound
