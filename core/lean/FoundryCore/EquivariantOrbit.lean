import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbHelper
import FoundryCore.ExactBbDfsProof
import FoundryCore.RefuteTreeCore
import FoundryCore.RefuteTreeHelper
import FoundryCore.RefuteTreeMatch
import FoundryCore.EquivariantPerm
import FoundryCore.EquivariantDual

namespace FoundryCore.EquivariantOrbit

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.RowspaceCertSound
open FoundryCore.ExactBbHelper FoundryCore.ExactBbDfsProof FoundryCore.RefuteTreeCore
open FoundryCore.RefuteTreeHelper FoundryCore.RefuteTreeMatch
open FoundryCore.EquivariantPerm FoundryCore.EquivariantDual

def description : String :=
  "Generic finite-automorphism orbit-quotient reduction proving exact CSS minimum distance from one canonical root per automorphism orbit."

def nodupListToMask : List Nat → Nat
  | [] => 0
  | q :: qs => Nat.xor (nodupListToMask qs) (Nat.shiftLeft 1 q)

theorem nodupListToMask_spec {n : Nat} : ∀ (xs : List Nat),
    xs.Nodup → (∀ q, q ∈ xs → q < n) →
    nodupListToMask xs < 2 ^ n ∧ ∀ q, (nodupListToMask xs).testBit q = elemNat q xs
  | [], _, _ => ⟨Nat.two_pow_pos n, fun q => by simp [nodupListToMask, elemNat, Nat.zero_testBit]⟩
  | x :: xs, hnd, hlt => by
    have hc := List.nodup_cons.mp hnd; have hx : x < n := hlt x List.mem_cons_self
    have ih := nodupListToMask_spec xs hc.2 (fun q hq => hlt q (List.mem_cons_of_mem x hq))
    refine ⟨xor_shiftLeft_one_lt ih.1 hx, fun q => ?_⟩
    unfold nodupListToMask; rw [testBit_xor_shiftLeft_one, ih.2 q]
    by_cases hqx : q = x
    · subst hqx
      have hnf : elemNat q xs = false := Bool.eq_false_iff.mpr fun h => hc.1 ((elemNat_eq_true_iff q xs).mp h)
      simp [elemNat, hnf]
    · simp [elemNat, hqx, beq_false_of_ne hqx]

def orbitFreeMask (n : Nat) (orbitId : List Nat) (r root : Nat) : Nat :=
  nodupListToMask ((List.range n).filter fun q => decide (r ≤ orbitId.getD q 0) && (q != root))

theorem orbitFreeMask_spec {n r root : Nat} {orbitId : List Nat} :
    orbitFreeMask n orbitId r root < 2 ^ n ∧
    ∀ q, q < n → (orbitFreeMask n orbitId r root).testBit q =
      (decide (r ≤ orbitId.getD q 0) && (q != root)) := by
  let xs := (List.range n).filter fun q => decide (r ≤ orbitId.getD q 0) && (q != root)
  have hsp := nodupListToMask_spec xs (filter_nodup (List.range n) List.nodup_range)
    (fun q hq => List.mem_range.mp (List.mem_filter.mp hq).1)
  refine ⟨hsp.1, fun q hq => ?_⟩
  change (nodupListToMask xs).testBit q = _; rw [hsp.2 q]
  cases hb : (decide (r ≤ orbitId.getD q 0) && (q != root)) with
  | true => exact (elemNat_eq_true_iff q xs).mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hq, hb⟩)
  | false =>
    exact Bool.eq_false_iff.mpr fun h => by
      have hm := (List.mem_filter.mp ((elemNat_eq_true_iff q xs).mp h)).2; rw [hb] at hm; cases hm

theorem orbit_bitNodeMatch {n maxColDeg r root maxWeight : Nat}
    {checks : List (List Nat)} {orbitId : List Nat} {v : Vec}
    (ht : BitTablesValid n maxColDeg checks) (hroot_lt : root < n)
    (hv_root : v root = true) (hv_min : ∀ q, v q = true → r ≤ orbitId.getD q 0)
    (hv_supp : ∀ q, v q = true → q < n) (hwt : hammingWeight n v ≤ maxWeight) (hpos : 0 < maxWeight) :
    BitNodeMatch n checks v [root] (rootUnsat n checks root) (orbitFreeMask n orbitId r root) (maxWeight - 1) := by
  rcases orbitFreeMask_spec (n := n) (r := r) (root := root) (orbitId := orbitId) with ⟨hflt, hfbit⟩
  have hsub : ∀ x, x ∈ List.range n → rowVec [root] x = true → v x = true := fun x _ hx => by
    simp only [rowVec, elemNat] at hx; by_cases h : x = root; subst h; exact hv_root; simp [beq_false_of_ne h] at hx
  have hsp := countOn_subset_split (List.range n) (rowVec [root]) v hsub
  have hwt1 := hammingWeight_singleton hroot_lt
  refine ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
    fun q hq => by cases List.mem_singleton.mp hq; exact hroot_lt,
    fun q hq => by cases List.mem_singleton.mp hq; exact hv_root,
    fun q hq => by cases List.mem_singleton.mp hq; rw [hfbit root hroot_lt]; simp, hflt,
    fun q hqv => by
      by_cases hqr : q = root
      · subst hqr; exact Or.inl List.mem_cons_self
      · have hge := hv_min q hqv; have hne : (q != root) = true := by simp [bne, beq_false_of_ne hqr]
        exact Or.inr (by rw [hfbit q (hv_supp q hqv), decide_eq_true hge, hne]; rfl),
    ht.col_mask_lt root hroot_lt,
    fun c hc => by
      unfold rootUnsat; rw [ht.col_mask root c hroot_lt hc]
      have hget : checks.getD c [] = checks[c] := by simp [List.getD, hc]
      rw [dotRow_rowVec_singleton root _ (ht.rows_valid _ (hget ▸ List.getElem_mem hc)).1],
    by unfold hammingWeight at hwt hwt1 ⊢; omega⟩

theorem mem_of_getElem?_some {α : Type} : ∀ (xs : List α) (i : Nat) (a : α), xs[i]? = some a → a ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: xs, i + 1, a, h => List.mem_cons_of_mem _ (mem_of_getElem?_some xs i a h)

def isAutoGen (n : Nat) (stabs checks : List (List Nat)) (orbitId : List Nat) (gen : List Nat × List Nat) : Bool :=
  isPermBijection n gen.1 gen.2 && isMatrixPermMap n gen.2 stabs stabs && isMatrixPermMap n gen.2 checks checks &&
    (List.range n).all fun q => orbitId.getD (permAt gen.2 q) 0 == orbitId.getD q 0

def applyWordQubit (gens : List (List Nat × List Nat)) : List Nat → Nat → Nat
  | [], q => q
  | idx :: rest, q => match gens[idx]? with | none => q | some gen => applyWordQubit gens rest (permAt gen.1 q)

def applyWordVec (n : Nat) (gens : List (List Nat × List Nat)) : List Nat → Vec → Vec
  | [], v => v
  | idx :: rest, v => match gens[idx]? with | none => v | some gen => applyWordVec n gens rest (permVec n gen.2 v)

def verifyOrbitSystem (n numOrbits : Nat) (stabs checks : List (List Nat))
    (gens : List (List Nat × List Nat)) (orbitId reps : List Nat) (toRepWords : List (List Nat)) : Bool :=
  gens.all (isAutoGen n stabs checks orbitId) &&
    (List.range n).all fun q =>
      let r := orbitId.getD q 0; let rep := reps.getD r 0
      r < numOrbits && rep < n && applyWordQubit gens (toRepWords.getD q []) q == rep

theorem applyWord_sound {n r : Nat} {stabs checks : List (List Nat)} {orbitId : List Nat}
    {gens : List (List Nat × List Nat)} (hgens : gens.all (isAutoGen n stabs checks orbitId) = true) :
    ∀ (w : List Nat) (v : Vec) (q : Nat),
      IsLogical n stabs checks v → (∀ u, v u = true → r ≤ orbitId.getD u 0) → q < n → v q = true →
      IsLogical n stabs checks (applyWordVec n gens w v) ∧
      hammingWeight n (applyWordVec n gens w v) = hammingWeight n v ∧
      (∀ u, applyWordVec n gens w v u = true → r ≤ orbitId.getD u 0) ∧
      applyWordVec n gens w v (applyWordQubit gens w q) = true
  | [], v, q, hv, hmin, _, hqv => ⟨hv, rfl, hmin, hqv⟩
  | idx :: rest, v, q, hv, hmin, hq_lt, hqv => by
    unfold applyWordVec applyWordQubit
    cases hget : gens[idx]? with
    | none => exact ⟨hv, rfl, hmin, hqv⟩
    | some gen =>
      have hauto := List.all_eq_true.mp hgens gen (mem_of_getElem?_some gens idx gen hget)
      unfold isAutoGen at hauto; simp only [Bool.and_eq_true] at hauto
      have hb := isPermBijection_sound hauto.1.1.1
      have hv1 := permVec_preserves_isLogical hb hauto.1.1.2 hauto.1.2 hv
      have hwt1 := permVec_preserves_weight hb v
      have horb := List.all_eq_true.mp hauto.2
      have hmin1 : ∀ u, permVec n gen.2 v u = true → r ≤ orbitId.getD u 0 := fun u hu => by
        have hu_lt : u < n := hv1.1 u hu; unfold permVec at hu; simp only [hu_lt, ↓reduceIte] at hu
        have heq : orbitId.getD (permAt gen.2 u) 0 = orbitId.getD u 0 :=
          beq_iff_eq.mp (horb u (List.mem_range.mpr hu_lt))
        rw [← heq]; exact hmin _ hu
      have hq1_lt : permAt gen.1 q < n := hb.f_lt q hq_lt
      have hq1_v : permVec n gen.2 v (permAt gen.1 q) = true := by
        unfold permVec; simp only [hq1_lt, ↓reduceIte, hb.inv_f q hq_lt]; exact hqv
      have ih := applyWord_sound hgens rest (permVec n gen.2 v) (permAt gen.1 q) hv1 hmin1 hq1_lt hq1_v
      exact ⟨ih.1, ih.2.1.trans hwt1, ih.2.2.1, ih.2.2.2⟩

theorem exists_min_orbit {n : Nat} {orbitId : List Nat} {v : Vec}
    (hsup : IsSupportedBelow n v) (hex : ∃ q, q < n ∧ v q = true) :
    ∃ qmin, qmin < n ∧ v qmin = true ∧ ∀ u, v u = true → orbitId.getD qmin 0 ≤ orbitId.getD u 0 := by
  have haux : ∀ k : Nat, (∃ q, q < n ∧ v q = true ∧ orbitId.getD q 0 = k) →
      ∃ qmin, qmin < n ∧ v qmin = true ∧ ∀ u, v u = true → orbitId.getD qmin 0 ≤ orbitId.getD u 0 := by
    intro k; refine Nat.strongRecOn k ?_; intro m ih hm
    by_cases hlt : ∃ u, u < n ∧ v u = true ∧ orbitId.getD u 0 < m
    · rcases hlt with ⟨u, hu_lt, huv, hu_orb⟩; exact ih (orbitId.getD u 0) hu_orb ⟨u, hu_lt, huv, rfl⟩
    · rcases hm with ⟨q, hq_lt, hqv, hq_orb⟩
      exact ⟨q, hq_lt, hqv, fun u hu => Classical.byContradiction fun hng => hlt ⟨u, hsup u hu, hu, by omega⟩⟩
  rcases hex with ⟨q0, hq0_lt, hq0_v⟩; exact haux (orbitId.getD q0 0) ⟨q0, hq0_lt, hq0_v, rfl⟩

def StateRefuted (n : Nat) (checks stabs : List (List Nat))
    (picked : List Nat) (unsat freeMask rem : Nat) : Prop :=
  ∀ v : Vec, IsLogical n stabs checks v → IsCircuit n checks v →
    BitNodeMatch n checks v picked unsat freeMask rem → False

def OrbitRefuted (n maxWeight : Nat) (checks stabs : List (List Nat)) (orbitId reps : List Nat) (r : Nat) : Prop :=
  let root := reps.getD r 0
  StateRefuted n checks stabs [root] (rootUnsat n checks root) (orbitFreeMask n orbitId r root) (maxWeight - 1)

theorem equivariant_orbit_exact_lower_bound {n numOrbits maxColDeg maxWeight : Nat}
    {checks stabs : List (List Nat)} {gens : List (List Nat × List Nat)}
    {orbitId reps : List Nat} {toRepWords : List (List Nat)}
    (hposW : 0 < maxWeight) (ht : verifyBitTables n maxColDeg checks = true)
    (hsys : verifyOrbitSystem n numOrbits stabs checks gens orbitId reps toRepWords = true)
    (horbits : ∀ r, r < numOrbits → OrbitRefuted n maxWeight checks stabs orbitId reps r) :
    ∀ v : Vec, IsLogical n stabs checks v → maxWeight + 1 ≤ hammingWeight n v := by
  unfold verifyOrbitSystem at hsys; simp only [Bool.and_eq_true] at hsys
  have hgens := hsys.1; have hqs := List.all_eq_true.mp hsys.2; have htv := verifyBitTables_sound ht
  intro v0 hv0; apply Classical.byContradiction; intro hnot
  have hle0 : hammingWeight n v0 ≤ maxWeight := by omega
  rcases exists_min_weight_logical ⟨v0, hv0, hle0⟩ with ⟨v, hv, hwt, hmin⟩
  rcases exists_min_orbit hv.1 (exists_true_of_not_inRowspace hv) with ⟨qmin, hq_lt, hq_v, hq_min⟩
  have hq_spec := hqs qmin (List.mem_range.mpr hq_lt)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq_spec
  rcases applyWord_sound hgens (toRepWords.getD qmin []) v qmin hv hq_min hq_lt hq_v with
    ⟨hv'_log, hv'_wt, hv'_min, hv'_q⟩
  rw [hq_spec.2] at hv'_q
  have hv'_circ : IsCircuit n checks (applyWordVec n gens (toRepWords.getD qmin []) v) :=
    min_weight_logical_is_circuit hv'_log (fun u hu => hv'_wt ▸ hmin u hu)
  exact horbits (orbitId.getD qmin 0) hq_spec.1.1
    (applyWordVec n gens (toRepWords.getD qmin []) v) hv'_log hv'_circ
    (orbit_bitNodeMatch htv hq_spec.1.2 hv'_q hv'_min hv'_log.1 (hv'_wt ▸ hwt) hposW)

end FoundryCore.EquivariantOrbit
