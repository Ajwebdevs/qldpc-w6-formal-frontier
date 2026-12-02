import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.PackedRowspaceSound
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbCore
import FoundryCore.ExactBbHelper
import FoundryCore.ExactBbDfsSound
import FoundryCore.ExactBbDfsProof

namespace FoundryCore.ExactBbSound

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.PackedRowspaceSound
open FoundryCore.RowspaceCertSound FoundryCore.ExactBbCore FoundryCore.ExactBbHelper
open FoundryCore.ExactBbDfsSound FoundryCore.ExactBbDfsProof

def description : String :=
  "Proves refuteDfs_sound and root-state NodeMatch initialization for exact connected-circuit branch-and-bound distance certification."

theorem inBasisTree_implies_inRowspace {n : Nat} {stabs : List (List Nat)}
    {basisTree : PackedTree} {pivots picked : List Nat}
    (hn : n ≤ 256) (hspan : TreeSpan (InRowspace stabs) 128 basisTree)
    (hnd : picked.Nodup) (hlt : ∀ q, q ∈ picked → q < n)
    (hin : inBasisTree basisTree pivots picked = true) :
    InRowspace stabs (rowVec picked) := by
  have hd := (supportToPacked_spec picked hnd).1
  have hz := supportToPacked_zeroAbove picked hnd (fun q hq => Nat.lt_of_lt_of_le (hlt q hq) hn)
  have hmem := allBytesEven_tree_implies_mem hspan hd hz hin
  rwa [supportToPacked_parity picked hnd] at hmem

theorem empty_unsat_contradiction {n maxColDeg : Nat} {checks stabs : List (List Nat)}
    {basisTree : PackedTree} {pivots picked banned : List Nat} {banBefore rem : Nat} {v : Vec}
    (ht : TreeValid n checks maxColDeg) (hspan : TreeSpan (InRowspace stabs) 128 basisTree)
    (hlog : IsLogical n stabs checks v) (hcirc : IsCircuit n checks v)
    (hm : NodeMatch n checks v picked banBefore banned [] rem)
    (hin : inBasisTree basisTree pivots picked = true) : False := by
  have hker_p : InKernel checks (rowVec picked) := by
    intro r hr
    rcases List.getElem_of_mem hr with ⟨c, hc, rfl⟩
    have hget : checks.getD c [] = checks[c] := by simp [List.getD, hc]
    have he := hm.unsat_exact c hc
    rw [hget] at he; simpa [elemNat] using he.symm
  have hsub_p : ∀ q, rowVec picked q = true → v q = true := fun q hq =>
    hm.picked_sub q ((elemNat_eq_true_iff q picked).mp hq)
  have hex_p : ∃ q, q < n ∧ rowVec picked q = true := by
    cases hp : picked with
    | nil => exact absurd hp hm.picked_ne
    | cons a _ =>
      have ha_m : a ∈ picked := by rw [hp]; exact List.mem_cons_self
      exact ⟨a, hm.picked_lt a ha_m, by rw [← hp]; exact (elemNat_eq_true_iff a picked).mpr ha_m⟩
  have heq : rowVec picked = v := funext (hcirc.2.2.2 (rowVec picked) hsub_p hex_p hker_p)
  have hst : InRowspace stabs (rowVec picked) :=
    inBasisTree_implies_inRowspace ht.n_le hspan hm.picked_nd hm.picked_lt hin
  exact hlog.2.2 (heq ▸ hst)

theorem refuteDfs_sound {n maxColDeg banBefore : Nat} {checks stabs : List (List Nat)}
    {basisTree : PackedTree} {pivots : List Nat} {v : Vec}
    (ht : TreeValid n checks maxColDeg) (hspan : TreeSpan (InRowspace stabs) 128 basisTree)
    (hlog : IsLogical n stabs checks v) (hcirc : IsCircuit n checks v) :
    ∀ (rem : Nat) (picked unsat banned : List Nat),
      NodeMatch n checks v picked banBefore banned unsat rem →
      refuteDfs (buildListTree 7 checks) (buildColChecksTree checks) basisTree pivots maxColDeg
        banBefore rem picked unsat banned = true → False
  | 0, picked, unsat, banned, hm, href => by
    cases hu : unsat with
    | nil =>
      subst hu
      simp only [refuteDfs, List.isEmpty_nil, ↓reduceIte] at href
      exact empty_unsat_contradiction ht hspan hlog hcirc hm href
    | cons c cs =>
      subst hu
      rcases free_bit_in_unsat_check ht hlog.2.1 hm List.mem_cons_self with ⟨q, _, hqx, hqlt⟩
      have hpos : 0 < hammingWeight n (vecXor (rowVec picked) v) :=
        countOn_pos_of_mem (List.mem_range.mpr hqlt) hqx
      have := hm.rem_bound; omega
  | rem + 1, picked, unsat, banned, hm, href => by
    cases hu : unsat with
    | nil =>
      subst hu
      simp only [refuteDfs, List.isEmpty_nil, ↓reduceIte] at href
      exact empty_unsat_contradiction ht hspan hlog hcirc hm href
    | cons c cs =>
      subst hu
      have hne_u : c :: cs ≠ [] := by simp
      simp only [refuteDfs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at href
      by_cases hdeg : (rem + 1) * maxColDeg < (c :: cs).length
      · exact degree_prune_false ht hlog.2.1 hm hdeg
      · simp only [hdeg, ↓reduceIte] at href
        by_cases hpack : rem + 1 < (c :: cs).length
        · simp only [hpack, ↓reduceIte] at href
          have hsp := scanUnsatPack_sound ht hlog.2.1 hm (c :: cs) (fun _ h => h) 999 [] [] 0
            ⟨[], List.nodup_nil, rfl, fun _ h => by cases h⟩
            ⟨List.nodup_nil, (fun _ h => by cases h), Or.inl rfl⟩
          rcases hsp with ⟨hnp, hnd, hall, hex_fn⟩
          simp only [hnp, Bool.false_eq_true, ↓reduceIte] at href
          exact refuteBranch_sound ht _ (fun p u b hm' hr => refuteDfs_sound ht hspan hlog hcirc rem p u b hm' hr)
            banned _ hm hnd hall (hex_fn (Or.inl hne_u)) href
        · simp only [hpack, ↓reduceIte] at href
          have hsm := scanUnsatMrv_sound ht hlog.2.1 hm (c :: cs) (fun _ h => h) 999 []
            ⟨List.nodup_nil, (fun _ h => by cases h), Or.inl rfl⟩
          rcases hsm with ⟨hnp, hnd, hall, hex_fn⟩
          simp only [hnp, Bool.false_eq_true, ↓reduceIte] at href
          exact refuteBranch_sound ht _ (fun p u b hm' hr => refuteDfs_sound ht hspan hlog hcirc rem p u b hm' hr)
            banned _ hm hnd hall (hex_fn (Or.inl hne_u)) href

theorem root_nodeMatch {n maxColDeg root maxWeight : Nat} {checks : List (List Nat)} {v : Vec}
    (ht : TreeValid n checks maxColDeg) (hroot_lt : root < n)
    (hv_root : v root = true) (hv_min : ∀ q, v q = true → root ≤ q)
    (hwt : hammingWeight n v ≤ maxWeight) (hpos : 0 < maxWeight) :
    NodeMatch n checks v [root] (root + 1) [] (getListTree (buildColChecksTree checks) root) (maxWeight - 1) := by
  have hsub : ∀ x, x ∈ List.range n → rowVec [root] x = true → v x = true := by
    intro x _ hx; simp only [rowVec, elemNat] at hx
    by_cases h : x = root; subst h; exact hv_root; simp [beq_false_of_ne h] at hx
  have hsp := countOn_subset_split (List.range n) (rowVec [root]) v hsub
  have hwt1 : hammingWeight n (rowVec [root]) = 1 := by
    have hpos1 : 0 < hammingWeight n (rowVec [root]) := countOn_pos_of_mem (List.mem_range.mpr hroot_lt) (by simp [rowVec, elemNat])
    have hle1 : ((List.range n).filter (rowVec [root])).length ≤ [root].length :=
      nodup_length_le_of_subset (filter_nodup (List.range n) List.nodup_range) (fun x hx => by
        have hxr := (List.mem_filter.mp hx).2; simp only [rowVec, elemNat] at hxr
        by_cases h : x = root; subst h; exact List.mem_cons_self; simp [beq_false_of_ne h] at hxr)
    simp only [List.length_cons, List.length_nil] at hle1; unfold hammingWeight countOn at hpos1 ⊢; omega
  refine ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
    fun q hq => by cases List.mem_singleton.mp hq; exact hroot_lt,
    fun q hq => by cases List.mem_singleton.mp hq; exact hv_root,
    fun q hq => by cases List.mem_singleton.mp hq; exact Or.inl (by omega),
    fun q hqv => by
      by_cases hqr : q = root
      · subst hqr; exact Or.inl List.mem_cons_self
      · have hge := hv_min q hqv; exact Or.inr ⟨by omega, by simp⟩,
    ht.col_sorted root hroot_lt, ?_, by unfold hammingWeight at hwt hwt1 ⊢; omega⟩
  intro c hc
  have hget : checks.getD c [] = checks[c] := by simp [List.getD, hc]
  rw [ht.incidence root c hroot_lt hc, ht.check_eq c hc,
      dotRow_rowVec_singleton root _ (ht.rows_valid _ (hget ▸ List.getElem_mem hc)).1]

end FoundryCore.ExactBbSound
