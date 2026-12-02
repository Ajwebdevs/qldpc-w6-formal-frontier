import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbCore
import FoundryCore.ExactBbHelper
import FoundryCore.ExactBbDfsSound
namespace FoundryCore.ExactBbDfsProof
open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.RowspaceCertSound FoundryCore.ExactBbCore FoundryCore.ExactBbHelper FoundryCore.ExactBbDfsSound
def description : String :=
  "Completes the connected-circuit DFS soundness proof (scanUnsatPack_sound, nodeMatch_step, refuteBranch_sound) by structural induction on remaining weight."

theorem filterFree_nodup (banBefore : Nat) (banned : List Nat) :
    ∀ ys : List Nat, ys.Nodup → (filterFree banBefore banned ys).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    have hc := List.nodup_cons.mp hnd; unfold filterFree; split
    · exact List.nodup_cons.mpr ⟨fun hm => hc.1 ((filterFree_mem_iff _ _ _ _).mp hm).1, filterFree_nodup banBefore banned as hc.2⟩
    · exact filterFree_nodup banBefore banned as hc.2
theorem filterFree_props {n maxColDeg : Nat} {checks : List (List Nat)}
    (ht : TreeValid n checks maxColDeg) (banBefore : Nat) (banned : List Nat) (c : Nat) (hc : c < checks.length) :
    (filterFree banBefore banned (getListTree (buildListTree 7 checks) c)).Nodup ∧
    (filterFree banBefore banned (getListTree (buildListTree 7 checks) c)).length ≤ n ∧
    ∀ x, x ∈ filterFree banBefore banned (getListTree (buildListTree 7 checks) c) → x < n ∧ banBefore ≤ x ∧ x ∉ banned := by
  have hget : checks.getD c [] = checks[c] := by simp [List.getD, hc]
  have hrv := ht.rows_valid _ (hget ▸ List.getElem_mem hc)
  have hall : ∀ x, x ∈ filterFree banBefore banned (getListTree (buildListTree 7 checks) c) →
      x < n ∧ banBefore ≤ x ∧ x ∉ banned := fun x hx => by
    have hi := (filterFree_mem_iff banBefore banned _ x).mp hx
    exact ⟨hrv.2 x (by rw [← ht.check_eq c hc]; exact hi.1), hi.2.1, hi.2.2⟩
  have hnd := filterFree_nodup banBefore banned _ (ht.check_eq c hc ▸ hrv.1)
  exact ⟨hnd, by simpa [List.length_range] using nodup_length_le_of_subset hnd (fun x hx => List.mem_range.mpr (hall x hx).1), hall⟩
theorem scanUnsatPack_sound {n maxColDeg : Nat} {checks : List (List Nat)} {v : Vec}
    {picked banned unsat : List Nat} {banBefore rem : Nat}
    (ht : TreeValid n checks maxColDeg) (hker : InKernel checks v)
    (hm : NodeMatch n checks v picked banBefore banned unsat rem)
    (cs : List Nat) (hcs : ∀ c, c ∈ cs → c ∈ unsat) (bestLen : Nat) (bestFree used : List Nat) (packed : Nat)
    (hpack : ∃ ws : List Nat, ws.Nodup ∧ ws.length = packed ∧
      ∀ q, q ∈ ws → q ∈ used ∧ vecXor (rowVec picked) v q = true ∧ q < n)
    (hbest : bestFree.Nodup ∧ (∀ x, x ∈ bestFree → x < n ∧ banBefore ≤ x ∧ x ∉ banned) ∧
      (bestLen = 999 ∨ ∃ q, q ∈ bestFree ∧ vecXor (rowVec picked) v q = true ∧ q < n ∧ banBefore ≤ q ∧ q ∉ banned)) :
    let res := scanUnsatPack (buildListTree 7 checks) banBefore banned rem bestLen bestFree used packed cs
    res.1 = false ∧ res.2.Nodup ∧ (∀ x, x ∈ res.2 → x < n ∧ banBefore ≤ x ∧ x ∉ banned) ∧ (cs ≠ [] ∨ bestLen ≠ 999 →
      ∃ q, q ∈ res.2 ∧ vecXor (rowVec picked) v q = true ∧ q < n ∧ banBefore ≤ q ∧ q ∉ banned) := by
  induction cs generalizing bestLen bestFree used packed with
  | nil =>
    simp only [scanUnsatPack, true_and]; refine ⟨hbest.1, hbest.2.1, fun hne => ?_⟩
    rcases hne with h | h; exact absurd rfl h; rcases hbest.2.2 with h999 | hex; exact absurd h999 h; exact hex
  | cons c rest ih =>
    have hc_u : c ∈ unsat := hcs c List.mem_cons_self
    have hc_lt := (strictlySorted_implies_nodup_and_lt checks.length unsat hm.unsat_sorted).2 c hc_u
    rcases free_bit_in_unsat_check ht hker hm hc_u with ⟨q0, hq0_fc, hq0_fv, hq0_lt⟩
    rcases filterFree_props ht banBefore banned c hc_lt with ⟨hfc_nd, hfc_le, hfc_all⟩
    have hne0 : ((filterFree banBefore banned (getListTree (buildListTree 7 checks) c)).length == 0) = false :=
      beq_false_of_ne (Nat.ne_of_gt (List.length_pos_of_mem hq0_fc))
    have hq0_ex : ∃ q, q ∈ filterFree banBefore banned (getListTree (buildListTree 7 checks) c) ∧
        vecXor (rowVec picked) v q = true ∧ q < n ∧ banBefore ≤ q ∧ q ∉ banned :=
      ⟨q0, hq0_fc, hq0_fv, hq0_lt, (hfc_all q0 hq0_fc).2.1, (hfc_all q0 hq0_fc).2.2⟩
    have hrest : ∀ x, x ∈ rest → x ∈ unsat := fun x hx => hcs x (List.mem_cons_of_mem c hx)
    have hn_le := ht.n_le; rcases hpack with ⟨ws, hws_nd, hws_len, hws_p⟩
    by_cases hd : allDisjoint used (filterFree banBefore banned (getListTree (buildListTree 7 checks) c)) = true
    · have hq0_nw : q0 ∉ ws := fun hm' => (allDisjoint_eq_true_iff used _).mp hd q0 hq0_fc (hws_p q0 hm').1
      have hnd' : (q0 :: ws).Nodup := List.nodup_cons.mpr ⟨hq0_nw, hws_nd⟩
      have hsub : ∀ q, q ∈ q0 :: ws → q ∈ (List.range n).filter (vecXor (rowVec picked) v) := fun q hq => by
        cases List.mem_cons.mp hq with
        | inl h => subst h; exact List.mem_filter.mpr ⟨List.mem_range.mpr hq0_lt, hq0_fv⟩
        | inr ht' => exact List.mem_filter.mpr ⟨List.mem_range.mpr (hws_p q ht').2.2, (hws_p q ht').2.1⟩
      have hle := Nat.le_trans (nodup_length_le_of_subset hnd' hsub) hm.rem_bound
      have hng : ¬ rem < packed + 1 := by simp [hws_len] at hle; omega
      have hpack' : ∃ ws0 : List Nat, ws0.Nodup ∧ ws0.length = packed + 1 ∧
          ∀ q, q ∈ ws0 → q ∈ filterFree banBefore banned (getListTree (buildListTree 7 checks) c) ++ used ∧
            vecXor (rowVec picked) v q = true ∧ q < n :=
        ⟨q0 :: ws, hnd', by simp [hws_len], fun q hq => by
          cases List.mem_cons.mp hq with
          | inl h => subst h; exact ⟨List.mem_append.mpr (Or.inl hq0_fc), hq0_fv, hq0_lt⟩
          | inr ht' => exact ⟨List.mem_append.mpr (Or.inr (hws_p q ht').1), (hws_p q ht').2.1, (hws_p q ht').2.2⟩⟩
      simp only [scanUnsatPack, hne0, Bool.false_eq_true, hd, ↓reduceIte, hng]; split
      · have hres := ih hrest (filterFree banBefore banned (getListTree (buildListTree 7 checks) c)).length
          (filterFree banBefore banned (getListTree (buildListTree 7 checks) c)) _ _ hpack' ⟨hfc_nd, hfc_all, Or.inr hq0_ex⟩
        exact ⟨hres.1, hres.2.1, hres.2.2.1, fun _ => hres.2.2.2 (Or.inr (by omega))⟩
      · rename_i hnlt; have hres := ih hrest bestLen bestFree _ _ hpack' hbest
        exact ⟨hres.1, hres.2.1, hres.2.2.1, fun _ => hres.2.2.2 (Or.inr (by omega))⟩
    · have hdf : allDisjoint used (filterFree banBefore banned (getListTree (buildListTree 7 checks) c)) = false :=
        Bool.eq_false_iff.mpr hd
      have hle := Nat.le_trans (nodup_length_le_of_subset hws_nd (fun q hq =>
        List.mem_filter.mpr ⟨List.mem_range.mpr (hws_p q hq).2.2, (hws_p q hq).2.1⟩)) hm.rem_bound
      have hng : ¬ rem < packed := by omega
      have hpack' : ∃ ws0 : List Nat, ws0.Nodup ∧ ws0.length = packed ∧
          ∀ q, q ∈ ws0 → q ∈ used ∧ vecXor (rowVec picked) v q = true ∧ q < n := ⟨ws, hws_nd, hws_len, hws_p⟩
      simp only [scanUnsatPack, hne0, Bool.false_eq_true, hdf, ↓reduceIte, hng]; split
      · have hres := ih hrest (filterFree banBefore banned (getListTree (buildListTree 7 checks) c)).length
          (filterFree banBefore banned (getListTree (buildListTree 7 checks) c)) _ _ hpack' ⟨hfc_nd, hfc_all, Or.inr hq0_ex⟩
        exact ⟨hres.1, hres.2.1, hres.2.2.1, fun _ => hres.2.2.2 (Or.inr (by omega))⟩
      · rename_i hnlt; have hres := ih hrest bestLen bestFree _ _ hpack' hbest
        exact ⟨hres.1, hres.2.1, hres.2.2.1, fun _ => hres.2.2.2 (Or.inr (by omega))⟩
theorem filter_nodup {p : Nat → Bool} : ∀ xs : List Nat, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    have hc := List.nodup_cons.mp hnd; rw [List.filter_cons]; split
    · exact List.nodup_cons.mpr ⟨fun hm => hc.1 (List.mem_filter.mp hm).1, filter_nodup as hc.2⟩
    · exact filter_nodup as hc.2

theorem nodeMatch_step {n maxColDeg : Nat} {checks : List (List Nat)} {v : Vec}
    {picked banned unsat : List Nat} {banBefore rem q : Nat}
    (ht : TreeValid n checks maxColDeg)
    (hm : NodeMatch n checks v picked banBefore banned unsat (rem + 1))
    (hq_lt : q < n) (hq_v : v q = true) (hq_ge : banBefore ≤ q) (hq_nb : q ∉ banned) :
    NodeMatch n checks v (q :: picked) banBefore (q :: banned)
      (toggleAll (getListTree (buildColChecksTree checks) q) unsat) rem := by
  have hq_not_p : q ∉ picked := fun hp => by
    rcases hm.picked_closed q hp with h1 | h2; omega; exact hq_nb h2
  have hcol_nd := strictlySorted_implies_nodup_and_lt checks.length _ (ht.col_sorted q hq_lt)
  rcases toggleAll_spec checks.length _ unsat hcol_nd.1 hcol_nd.2 hm.unsat_sorted with ⟨hu_s, hu_e⟩
  have hrow_cons : rowVec (q :: picked) = vecXor (rowVec [q]) (rowVec picked) := by
    funext x; by_cases hxq : x = q
    · subst hxq
      have hnp : elemNat x picked = false := Bool.eq_false_iff.mpr fun h => hq_not_p ((elemNat_eq_true_iff x picked).mp h)
      simp [rowVec, vecXor, elemNat, hnp]
    · simp [rowVec, vecXor, elemNat, beq_false_of_ne hxq]
  have hsplit_rem : hammingWeight n (vecXor (rowVec (q :: picked)) v) + 1 =
      hammingWeight n (vecXor (rowVec picked) v) := by
    have hsub : ∀ x, x ∈ List.range n → rowVec [q] x = true → vecXor (rowVec picked) v x = true := by
      intro x _ hx
      have hxq : x = q := by
        simp only [rowVec, elemNat] at hx; by_cases h : x = q; exact h; simp [beq_false_of_ne h] at hx
      subst hxq
      have hnp : rowVec picked x = false := Bool.eq_false_iff.mpr fun h => hq_not_p ((elemNat_eq_true_iff x picked).mp h)
      simp [vecXor, hnp, hq_v]
    have hsp := countOn_subset_split (List.range n) (rowVec [q]) (vecXor (rowVec picked) v) hsub
    have hwt1 : hammingWeight n (rowVec [q]) = 1 := by
      have hpos : 0 < hammingWeight n (rowVec [q]) := countOn_pos_of_mem (List.mem_range.mpr hq_lt) (by simp [rowVec, elemNat])
      have hle1 : ((List.range n).filter (rowVec [q])).length ≤ [q].length :=
        nodup_length_le_of_subset (filter_nodup (List.range n) List.nodup_range) (fun x hx => by
          have hxr := (List.mem_filter.mp hx).2; simp only [rowVec, elemNat] at hxr
          by_cases h : x = q; subst h; exact List.mem_cons_self; simp [beq_false_of_ne h] at hxr)
      simp only [List.length_cons, List.length_nil] at hle1; unfold hammingWeight countOn at hpos ⊢; omega
    unfold hammingWeight at hwt1 ⊢; rw [← show vecXor (rowVec [q]) (vecXor (rowVec picked) v) = vecXor (rowVec (q :: picked)) v by rw [hrow_cons, vecXor_assoc]]; omega
  refine ⟨by simp, List.nodup_cons.mpr ⟨hq_not_p, hm.picked_nd⟩,
    fun x hx => by cases List.mem_cons.mp hx with | inl h => subst h; exact hq_lt | inr hm' => exact hm.picked_lt x hm',
    fun x hx => by cases List.mem_cons.mp hx with | inl h => subst h; exact hq_v | inr hm' => exact hm.picked_sub x hm',
    fun x hx => by cases List.mem_cons.mp hx with | inl h => subst h; exact Or.inr List.mem_cons_self | inr hm' =>
      rcases hm.picked_closed x hm' with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_cons_of_mem q h2),
    fun x hxv => by
      by_cases hxq : x = q
      · subst hxq; exact Or.inl List.mem_cons_self
      · rcases hm.v_free x hxv with hp | ⟨hge, hnb⟩
        · exact Or.inl (List.mem_cons_of_mem q hp)
        · exact Or.inr ⟨hge, fun hm' => by cases List.mem_cons.mp hm' with | inl h => exact hxq h | inr h => exact hnb h⟩,
    hu_s, fun c hc => by
      rw [hu_e c, hrow_cons, dotRow_vecXor, ← hm.unsat_exact c hc]
      have hget : checks.getD c [] = checks[c] := by simp [List.getD, hc]
      rw [dotRow_rowVec_singleton q _ (ht.rows_valid _ (hget ▸ List.getElem_mem hc)).1,
          ht.incidence q c hq_lt hc, ht.check_eq c hc],
    by have := hm.rem_bound; omega⟩

theorem refuteBranch_sound {n maxColDeg : Nat} {checks : List (List Nat)} {v : Vec}
    {picked unsat : List Nat} {banBefore rem : Nat}
    (ht : TreeValid n checks maxColDeg) (go : List Nat → List Nat → List Nat → Bool)
    (hgo : ∀ p u b, NodeMatch n checks v p banBefore b u rem → go p u b = true → False)
    (banned qs : List Nat) (hm : NodeMatch n checks v picked banBefore banned unsat (rem + 1))
    (hqs_nd : qs.Nodup) (hqs_all : ∀ x, x ∈ qs → x < n ∧ banBefore ≤ x ∧ x ∉ banned)
    (hex : ∃ q, q ∈ qs ∧ vecXor (rowVec picked) v q = true ∧ q < n ∧ banBefore ≤ q ∧ q ∉ banned)
    (hbr : refuteBranch go (buildColChecksTree checks) picked unsat banned qs = true) : False := by
  induction qs generalizing banned with
  | nil => rcases hex with ⟨_, hm', _⟩; cases hm'
  | cons q rest ih =>
    have hndc := List.nodup_cons.mp hqs_nd
    simp only [refuteBranch] at hbr; split at hbr
    · rename_i hgo_t
      rcases hqs_all q List.mem_cons_self with ⟨hq_lt, hq_ge, hq_nb⟩
      by_cases hqv : v q = true
      · exact hgo _ _ _ (nodeMatch_step ht hm hq_lt hqv hq_ge hq_nb) hgo_t
      · have hqf : v q = false := Bool.eq_false_iff.mpr hqv
        rcases hex with ⟨q', hq'm, hq'x, hq'lt, hq'ge, hq'nb⟩
        have hq'v : v q' = true := by
          cases hv' : v q' with
          | true => rfl
          | false =>
            cases hp' : rowVec picked q' with
            | false => simp [vecXor, hp', hv'] at hq'x
            | true => have := hm.picked_sub q' ((elemNat_eq_true_iff q' picked).mp hp'); rw [hv'] at this; cases this
        have hne : q' ≠ q := fun heq => by rw [heq, hqf] at hq'v; cases hq'v
        have htail : q' ∈ rest := by cases List.mem_cons.mp hq'm with | inl h => exact absurd h hne | inr h => exact h
        have hm' : NodeMatch n checks v picked banBefore (q :: banned) unsat (rem + 1) :=
          ⟨hm.picked_ne, hm.picked_nd, hm.picked_lt, hm.picked_sub,
           fun x hx => by rcases hm.picked_closed x hx with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_cons_of_mem q h2),
           fun x hxv => by
             have hxq : x ≠ q := fun h => by rw [h, hqf] at hxv; cases hxv
             rcases hm.v_free x hxv with hp | ⟨hge, hnb⟩
             · exact Or.inl hp
             · exact Or.inr ⟨hge, fun hm'' => by cases List.mem_cons.mp hm'' with | inl h => exact hxq h | inr h => exact hnb h⟩,
           hm.unsat_sorted, hm.unsat_exact, hm.rem_bound⟩
        exact ih (q :: banned) hm' hndc.2 (fun x hx => by
          rcases hqs_all x (List.mem_cons_of_mem q hx) with ⟨h1, h2, h3⟩
          exact ⟨h1, h2, fun hm'' => by cases List.mem_cons.mp hm'' with | inl heq => exact hndc.1 (heq ▸ hx) | inr h => exact h3 h⟩)
          ⟨q', htail, hq'x, hq'lt, hq'ge, fun hm'' => by cases List.mem_cons.mp hm'' with | inl h => exact hne h | inr h => exact hq'nb h⟩ hbr
    · cases hbr

end FoundryCore.ExactBbDfsProof
