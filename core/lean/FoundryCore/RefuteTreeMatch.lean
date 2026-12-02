import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.PackedRowspaceSound
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbCore
import FoundryCore.ExactBbHelper
import FoundryCore.ExactBbDfsProof
import FoundryCore.ExactBbSound
import FoundryCore.RefuteTreeCore
import FoundryCore.RefuteTreeHelper

namespace FoundryCore.RefuteTreeMatch

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.PackedRowspaceSound
open FoundryCore.RowspaceCertSound FoundryCore.ExactBbCore FoundryCore.ExactBbHelper
open FoundryCore.ExactBbDfsProof FoundryCore.ExactBbSound
open FoundryCore.RefuteTreeCore FoundryCore.RefuteTreeHelper

def description : String :=
  "BitNodeMatch state invariant and atomic leaf/step/root soundness lemmas for GMP-bitmask refutation-tree replay."

structure BitNodeMatch (n : Nat) (checks : List (List Nat)) (v : Vec)
    (picked : List Nat) (unsat freeMask rem : Nat) : Prop where
  picked_ne : picked ≠ []
  picked_nd : picked.Nodup
  picked_lt : ∀ q, q ∈ picked → q < n
  picked_sub : ∀ q, q ∈ picked → v q = true
  picked_disj : ∀ q, q ∈ picked → freeMask.testBit q = false
  free_lt : freeMask < 2 ^ n
  v_free : ∀ q, v q = true → q ∈ picked ∨ freeMask.testBit q = true
  unsat_lt : unsat < 2 ^ checks.length
  unsat_exact : ∀ c, c < checks.length → unsat.testBit c = dotRow (rowVec picked) (checks.getD c [])
  rem_bound : hammingWeight n (vecXor (rowVec picked) v) ≤ rem

theorem bit_free_in_unsat {n maxColDeg : Nat} {checks : List (List Nat)} {v : Vec}
    {picked : List Nat} {unsat freeMask rem c : Nat}
    (ht : BitTablesValid n maxColDeg checks) (hker : InKernel checks v)
    (hm : BitNodeMatch n checks v picked unsat freeMask rem) (hc : unsat.testBit c = true) :
    ∃ q, q ∈ checks.getD c [] ∧ q < n ∧ freeMask.testBit q = true ∧
      (Nat.land (getTable (chkMaskTable checks) mask256 256 c) freeMask).testBit q = true ∧
      vecXor (rowVec picked) v q = true := by
  have hc_lt : c < checks.length := testBit_lt_of_true hm.unsat_lt hc
  have hdot_p : dotRow (rowVec picked) (checks.getD c []) = true := by rw [← hm.unsat_exact c hc_lt]; exact hc
  have hmem_c : checks.getD c [] ∈ checks := by
    have hget : checks.getD c [] = checks[c] := by simp [List.getD, hc_lt]
    rw [hget]; exact List.getElem_mem hc_lt
  have hdot_xor : dotRow (vecXor (rowVec picked) v) (checks.getD c []) = true := by
    rw [dotRow_vecXor, hdot_p, hker (checks.getD c []) hmem_c]; rfl
  rcases exists_true_of_dotRow_true hdot_xor with ⟨q, hq_row, hq_xor⟩
  have hq_not_p : q ∉ picked := fun hp => by
    have hvp := hm.picked_sub q hp
    have hrp : rowVec picked q = true := (elemNat_eq_true_iff q picked).mpr hp
    simp [vecXor, hrp, hvp] at hq_xor
  have hq_v : v q = true := by
    have hrp : rowVec picked q = false := Bool.eq_false_iff.mpr fun ht' => hq_not_p ((elemNat_eq_true_iff q picked).mp ht')
    simpa [vecXor, hrp] using hq_xor
  have hq_free : freeMask.testBit q = true := by
    rcases hm.v_free q hq_v with hp | hf; exact absurd hp hq_not_p; exact hf
  have hq_lt : q < n := (ht.rows_valid (checks.getD c []) hmem_c).2 q hq_row
  have hcm : (getTable (chkMaskTable checks) mask256 256 c).testBit q = true := by
    rw [ht.chk_mask c q hc_lt hq_lt]; exact (elemNat_eq_true_iff q _).mpr hq_row
  refine ⟨q, hq_row, hq_lt, hq_free, ?_, hq_xor⟩
  change ((getTable (chkMaskTable checks) mask256 256 c) &&& freeMask).testBit q = true
  rw [Nat.testBit_and, hcm, hq_free]; rfl
theorem bit_degree_prune_false {n maxColDeg : Nat} {checks : List (List Nat)} {v : Vec}
    {picked : List Nat} {unsat freeMask rem : Nat}
    (ht : BitTablesValid n maxColDeg checks) (hker : InKernel checks v)
    (hm : BitNodeMatch n checks v picked unsat freeMask rem)
    (hmore : hasMoreThanBits (rem * maxColDeg) unsat = true) : False := by
  let us : List Nat := (List.range checks.length).filter (fun c => unsat.testBit c)
  let qs : List Nat := (List.range n).filter (vecXor (rowVec picked) v)
  have hgt : rem * maxColDeg < us.length := hasMoreThanBits_sound (rem * maxColDeg) unsat hm.unsat_lt hmore
  have hnd_u : us.Nodup := filter_nodup (List.range checks.length) List.nodup_range
  have hsub : ∀ c, c ∈ us → c ∈ qs.flatMap (getListTree (buildColChecksTree checks)) := fun c hc => by
    rcases List.mem_filter.mp hc with ⟨hc_r, hc_b⟩
    have hc_lt : c < checks.length := List.mem_range.mp hc_r
    rcases bit_free_in_unsat ht hker hm hc_b with ⟨q, hq_row, hq_lt, _, _, hq_fv⟩
    have hinc := ht.col_inc q c hq_lt hc_lt
    rw [(elemNat_eq_true_iff q _).mpr hq_row] at hinc
    exact List.mem_flatMap.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_range.mpr hq_lt, hq_fv⟩, (elemNat_eq_true_iff c _).mp hinc⟩
  have h1 := nodup_length_le_of_subset hnd_u hsub
  have h2 := flatMap_length_le_mul (f := getListTree (buildColChecksTree checks)) (k := maxColDeg)
    (xs := qs) (fun q hq => ht.col_deg q (List.mem_range.mp (List.mem_filter.mp hq).1))
  have h3 : qs.length ≤ rem := hm.rem_bound
  have h4 : qs.length * maxColDeg ≤ rem * maxColDeg := Nat.mul_le_mul_right maxColDeg h3
  omega
theorem bit_empty_unsat_false {n maxColDeg : Nat} {checks stabs : List (List Nat)}
    {basisTree : PackedTree} {pivots picked : List Nat} {freeMask rem : Nat} {v : Vec}
    (ht : BitTablesValid n maxColDeg checks) (hspan : TreeSpan (InRowspace stabs) 128 basisTree)
    (hlog : IsLogical n stabs checks v) (hcirc : IsCircuit n checks v)
    (hm : BitNodeMatch n checks v picked 0 freeMask rem)
    (hin : inBasisTree basisTree pivots picked = true) : False := by
  have hker_p : InKernel checks (rowVec picked) := fun r hr => by
    rcases List.getElem_of_mem hr with ⟨c, hc, rfl⟩
    have hget : checks.getD c [] = checks[c] := by simp [List.getD, hc]
    have he := hm.unsat_exact c hc; rw [hget, Nat.zero_testBit] at he; exact he.symm
  have hsub_p : ∀ q, rowVec picked q = true → v q = true := fun q hq => hm.picked_sub q ((elemNat_eq_true_iff q picked).mp hq)
  have hex_p : ∃ q, q < n ∧ rowVec picked q = true := by
    cases hp : picked with
    | nil => exact absurd hp hm.picked_ne
    | cons a _ =>
      have ha_m : a ∈ picked := by rw [hp]; exact List.mem_cons_self
      exact ⟨a, hm.picked_lt a ha_m, by rw [← hp]; exact (elemNat_eq_true_iff a picked).mpr ha_m⟩
  have heq : rowVec picked = v := funext (hcirc.2.2.2 (rowVec picked) hsub_p hex_p hker_p)
  exact hlog.2.2 (heq ▸ inBasisTree_implies_inRowspace ht.n_le hspan hm.picked_nd hm.picked_lt hin)
theorem hammingWeight_singleton {n q : Nat} (hq : q < n) : hammingWeight n (rowVec [q]) = 1 := by
  have hpos : 0 < hammingWeight n (rowVec [q]) := countOn_pos_of_mem (List.mem_range.mpr hq) (by simp [rowVec, elemNat])
  have hle1 : ((List.range n).filter (rowVec [q])).length ≤ [q].length :=
    nodup_length_le_of_subset (filter_nodup (List.range n) List.nodup_range) (fun x hx => by
      have hxr := (List.mem_filter.mp hx).2; simp only [rowVec, elemNat] at hxr
      by_cases h : x = q; subst h; exact List.mem_cons_self; simp [beq_false_of_ne h] at hxr)
  simp only [List.length_cons, List.length_nil] at hle1; unfold hammingWeight countOn at hpos ⊢; omega
theorem bitNodeMatch_step {n maxColDeg : Nat} {checks : List (List Nat)} {v : Vec}
    {picked : List Nat} {unsat freeMask rem q : Nat}
    (ht : BitTablesValid n maxColDeg checks) (hm : BitNodeMatch n checks v picked unsat freeMask (rem + 1))
    (hq_lt : q < n) (hq_v : v q = true) (hq_free : freeMask.testBit q = true) :
    BitNodeMatch n checks v (q :: picked) (Nat.xor unsat (getTable (colMaskTable n checks) mask128 128 q))
      (Nat.xor freeMask (Nat.shiftLeft 1 q)) rem := by
  have hq_not_p : q ∉ picked := fun hp => by rw [hm.picked_disj q hp] at hq_free; cases hq_free
  have hrow_cons : rowVec (q :: picked) = vecXor (rowVec [q]) (rowVec picked) := funext fun x => by
    by_cases hxq : x = q
    · subst hxq; have hnp : elemNat x picked = false := Bool.eq_false_iff.mpr fun h => hq_not_p ((elemNat_eq_true_iff x picked).mp h); simp [rowVec, vecXor, elemNat, hnp]
    · simp [rowVec, vecXor, elemNat, beq_false_of_ne hxq]
  have hsub : ∀ x, x ∈ List.range n → rowVec [q] x = true → vecXor (rowVec picked) v x = true := fun x _ hx => by
    have hxq : x = q := by simp only [rowVec, elemNat] at hx; by_cases h : x = q; exact h; simp [beq_false_of_ne h] at hx
    subst hxq; have hnp : rowVec picked x = false := Bool.eq_false_iff.mpr fun h => hq_not_p ((elemNat_eq_true_iff x picked).mp h); simp [vecXor, hnp, hq_v]
  have hsp := countOn_subset_split (List.range n) (rowVec [q]) (vecXor (rowVec picked) v) hsub
  have hwt1 := hammingWeight_singleton hq_lt
  have hsplit_rem : hammingWeight n (vecXor (rowVec (q :: picked)) v) + 1 = hammingWeight n (vecXor (rowVec picked) v) := by
    unfold hammingWeight at hwt1 ⊢
    rw [← show vecXor (rowVec [q]) (vecXor (rowVec picked) v) = vecXor (rowVec (q :: picked)) v by rw [hrow_cons, vecXor_assoc]]; omega
  refine ⟨by simp, List.nodup_cons.mpr ⟨hq_not_p, hm.picked_nd⟩,
    fun x hx => by cases List.mem_cons.mp hx with | inl h => subst h; exact hq_lt | inr hm' => exact hm.picked_lt x hm',
    fun x hx => by cases List.mem_cons.mp hx with | inl h => subst h; exact hq_v | inr hm' => exact hm.picked_sub x hm',
    fun x hx => by
      rw [testBit_xor_shiftLeft_one]
      cases List.mem_cons.mp hx with
      | inl h => subst h; simp [hq_free]
      | inr hm' => by_cases hxq : x = q; subst hxq; exact absurd hm' hq_not_p; simp [hxq, hm.picked_disj x hm'],
    xor_shiftLeft_one_lt hm.free_lt hq_lt,
    fun x hxv => by
      by_cases hxq : x = q
      · subst hxq; exact Or.inl List.mem_cons_self
      · rcases hm.v_free x hxv with hp | hf
        · exact Or.inl (List.mem_cons_of_mem q hp)
        · exact Or.inr (by rw [testBit_xor_shiftLeft_one]; simp [hxq, hf]),
    Nat.xor_lt_two_pow hm.unsat_lt (ht.col_mask_lt q hq_lt),
    fun c hc => by
      change (unsat ^^^ getTable (colMaskTable n checks) mask128 128 q).testBit c = _
      rw [Nat.testBit_xor, hm.unsat_exact c hc, ht.col_mask q c hq_lt hc, hrow_cons, dotRow_vecXor]
      have hget : checks.getD c [] = checks[c] := by simp [List.getD, hc]
      rw [dotRow_rowVec_singleton q _ (ht.rows_valid _ (hget ▸ List.getElem_mem hc)).1, Bool.xor_comm],
    by have := hm.rem_bound; omega⟩
theorem bitNodeMatch_ban {n : Nat} {checks : List (List Nat)} {v : Vec}
    {picked : List Nat} {unsat freeMask rem q : Nat}
    (hm : BitNodeMatch n checks v picked unsat freeMask rem)
    (hq_lt : q < n) (hq_f : v q = false) (hq_free : freeMask.testBit q = true) :
    BitNodeMatch n checks v picked unsat (Nat.xor freeMask (Nat.shiftLeft 1 q)) rem :=
  ⟨hm.picked_ne, hm.picked_nd, hm.picked_lt, hm.picked_sub,
   fun x hx => by
     rw [testBit_xor_shiftLeft_one]
     by_cases hxq : x = q
     · subst hxq; rw [hm.picked_disj x hx] at hq_free; cases hq_free
     · simp [hxq, hm.picked_disj x hx],
   xor_shiftLeft_one_lt hm.free_lt hq_lt,
   fun x hxv => by
     have hxq : x ≠ q := fun h => by rw [h, hq_f] at hxv; cases hxv
     rcases hm.v_free x hxv with hp | hf
     · exact Or.inl hp
     · exact Or.inr (by rw [testBit_xor_shiftLeft_one]; simp [hxq, hf]),
   hm.unsat_lt, hm.unsat_exact, hm.rem_bound⟩
theorem root_bitNodeMatch {n maxColDeg root maxWeight : Nat} {checks : List (List Nat)} {v : Vec}
    (ht : BitTablesValid n maxColDeg checks) (hroot_lt : root < n)
    (hv_root : v root = true) (hv_min : ∀ q, v q = true → root ≤ q)
    (hv_supp : ∀ q, v q = true → q < n) (hwt : hammingWeight n v ≤ maxWeight) (hpos : 0 < maxWeight) :
    BitNodeMatch n checks v [root] (rootUnsat n checks root) (rootFreeMask n root) (maxWeight - 1) := by
  rcases rootFreeMask_spec hroot_lt with ⟨hflt, hfbit⟩
  have hsub : ∀ x, x ∈ List.range n → rowVec [root] x = true → v x = true := fun x _ hx => by
    simp only [rowVec, elemNat] at hx; by_cases h : x = root; subst h; exact hv_root; simp [beq_false_of_ne h] at hx
  have hsp := countOn_subset_split (List.range n) (rowVec [root]) v hsub
  have hwt1 := hammingWeight_singleton hroot_lt
  refine ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
    fun q hq => by cases List.mem_singleton.mp hq; exact hroot_lt,
    fun q hq => by cases List.mem_singleton.mp hq; exact hv_root,
    fun q hq => by cases List.mem_singleton.mp hq; rw [hfbit root hroot_lt]; simp,
    hflt,
    fun q hqv => by
      by_cases hqr : q = root
      · subst hqr; exact Or.inl List.mem_cons_self
      · have hge := hv_min q hqv; exact Or.inr (by rw [hfbit q (hv_supp q hqv)]; exact decide_eq_true (by omega)),
    ht.col_mask_lt root hroot_lt,
    fun c hc => by
      unfold rootUnsat; rw [ht.col_mask root c hroot_lt hc]
      have hget : checks.getD c [] = checks[c] := by simp [List.getD, hc]
      rw [dotRow_rowVec_singleton root _ (ht.rows_valid _ (hget ▸ List.getElem_mem hc)).1],
    by unfold hammingWeight at hwt hwt1 ⊢; omega⟩

end FoundryCore.RefuteTreeMatch
