import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbCore
import FoundryCore.ExactBbHelper
import FoundryCore.ExactBbDfsProof
import FoundryCore.RefuteTreeCore

namespace FoundryCore.RefuteTreeHelper

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.RowspaceCertSound
open FoundryCore.ExactBbCore FoundryCore.ExactBbHelper FoundryCore.ExactBbDfsProof
open FoundryCore.RefuteTreeCore

def description : String :=
  "Bitwise helper lemmas, table-validity extraction, and hasMoreThanBits soundness for pure-kernel refutation-tree replay."

theorem testBitFast_eq (x i : Nat) : testBitFast x i = x.testBit i := by
  unfold testBitFast Nat.testBit
  have hc : Nat.land (Nat.shiftRight x i) 1 = 1 &&& (x >>> i) := by
    change (x >>> i) &&& 1 = 1 &&& (x >>> i); exact Nat.and_comm _ _
  rw [hc]
  have hlt : (1 &&& (x >>> i)) ≤ 1 := Nat.and_le_left
  cases h : (1 &&& (x >>> i)) with
  | zero => rfl
  | succ k => cases k with | zero => rfl | succ _ => omega

theorem testBit_lt_of_true {x m i : Nat} (hx : x < 2 ^ m) (hb : x.testBit i = true) : i < m := by
  apply Classical.byContradiction; intro hnot
  have hle : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : x < 2 ^ i := Nat.lt_of_lt_of_le hx hle
  rw [Nat.testBit_lt_two_pow hlt] at hb; cases hb

theorem land_shiftLeft_one_eq_zero_iff (x q : Nat) :
    (Nat.land x (Nat.shiftLeft 1 q) == 0) = true ↔ x.testBit q = false := by
  change (x &&& (1 <<< q) == 0) = true ↔ x.testBit q = false
  rw [beq_iff_eq]; constructor
  · intro h
    have htb : (x &&& (1 <<< q)).testBit q = false := by rw [h]; exact Nat.zero_testBit q
    rw [Nat.testBit_and, Nat.testBit_shiftLeft] at htb; simpa using htb
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hi : i = q
    · subst hi; simp [h]
    · by_cases hge : q ≤ i
      · have hpos : 0 < i - q := by omega
        have h1 : (1 : Nat).testBit (i - q) = false := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) hpos
          exact Nat.testBit_lt_two_pow (by omega)
        simp [hge, h1]
      · simp [hge]

theorem testBit_xor_shiftLeft_one (x q i : Nat) :
    (Nat.xor x (Nat.shiftLeft 1 q)).testBit i = if i = q then !x.testBit i else x.testBit i := by
  change (x ^^^ (1 <<< q)).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hi : i = q
  · subst hi; simp
  · by_cases hge : q ≤ i
    · have hpos : 0 < i - q := by omega
      have h1 : (1 : Nat).testBit (i - q) = false := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hpos
        exact Nat.testBit_lt_two_pow (by omega)
      simp [hi, hge, h1]
    · simp [hi, hge]

theorem xor_shiftLeft_one_lt {x n q : Nat} (hx : x < 2 ^ n) (hq : q < n) :
    Nat.xor x (Nat.shiftLeft 1 q) < 2 ^ n := by
  change x ^^^ (1 <<< q) < 2 ^ n
  have h1 : (1 <<< q) = 2 ^ q := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hlt : 1 <<< q < 2 ^ n := by rw [h1]; exact Nat.pow_lt_pow_right (by decide) hq
  exact Nat.xor_lt_two_pow hx hlt

theorem rootFreeMask_spec {n root : Nat} (hroot : root < n) :
    rootFreeMask n root < 2 ^ n ∧
    ∀ q, q < n → (rootFreeMask n root).testBit q = decide (root + 1 ≤ q) := by
  unfold rootFreeMask
  have h1 : Nat.shiftLeft 1 n = 2 ^ n := by change 1 <<< n = 2 ^ n; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h2 : Nat.shiftLeft 1 (root + 1) = 2 ^ (root + 1) := by change 1 <<< (root + 1) = 2 ^ (root + 1); rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hp1 : 0 < 2 ^ n := Nat.two_pow_pos n
  have hp2 : 0 < 2 ^ (root + 1) := Nat.two_pow_pos (root + 1)
  have hle : 2 ^ (root + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_, fun q hq => ?_⟩
  · change (Nat.shiftLeft 1 n - 1) ^^^ (Nat.shiftLeft 1 (root + 1) - 1) < 2 ^ n
    rw [h1, h2]; exact Nat.xor_lt_two_pow (by omega) (by omega)
  · change ((Nat.shiftLeft 1 n - 1) ^^^ (Nat.shiftLeft 1 (root + 1) - 1)).testBit q = _
    rw [h1, h2, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    have h1' : decide (q < n) = true := decide_eq_true hq
    by_cases hqr : root + 1 ≤ q
    · have h2' : decide (q < root + 1) = false := decide_eq_false (by omega)
      simp [h1', h2', hqr]
    · have h2' : decide (q < root + 1) = true := decide_eq_true (by omega)
      simp [h1', h2', hqr]

theorem hasMoreThanBits_sound {m : Nat} :
    ∀ (k x : Nat), x < 2 ^ m → hasMoreThanBits k x = true →
      k < ((List.range m).filter (fun c => x.testBit c)).length
  | 0, x, hx, h => by
    have hne : x ≠ 0 := by simp [hasMoreThanBits] at h; exact h
    have hex : ∃ i, x.testBit i = true := by
      apply Classical.byContradiction; intro hno
      apply hne; apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr fun ht => hno ⟨i, ht⟩
    rcases hex with ⟨i, hi⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr (testBit_lt_of_true hx hi), hi⟩)
  | k + 1, x, hx, h => by
    unfold hasMoreThanBits at h
    by_cases hz : x = 0
    · simp [hz] at h
    · have hne : (x == 0) = false := beq_false_of_ne hz
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      have hle_sub : Nat.land x (x - 1) ≤ x - 1 := Nat.and_le_right
      have hx'_lt : Nat.land x (x - 1) < 2 ^ m := by omega
      have hih := hasMoreThanBits_sound k (Nat.land x (x - 1)) hx'_lt h
      have hne' : Nat.land x (x - 1) ≠ x := by omega
      have hex : ∃ i, x.testBit i = true ∧ (Nat.land x (x - 1)).testBit i = false := by
        apply Classical.byContradiction; intro hno
        apply hne'; apply Nat.eq_of_testBit_eq; intro i
        change (x &&& (x - 1)).testBit i = x.testBit i
        rw [Nat.testBit_and]
        cases hxi : x.testBit i with
        | false => rfl
        | true =>
          cases hs : (x - 1).testBit i with
          | true => rfl
          | false =>
            exfalso; apply hno; refine ⟨i, hxi, ?_⟩
            change (x &&& (x - 1)).testBit i = false
            rw [Nat.testBit_and, hxi, hs]; rfl
      rcases hex with ⟨i, hi_x, hi_nx⟩
      have him : i < m := testBit_lt_of_true hx hi_x
      have hnd1 : ((List.range m).filter (fun c => (Nat.land x (x - 1)).testBit c)).Nodup :=
        filter_nodup (List.range m) List.nodup_range
      have hi_not : i ∉ (List.range m).filter (fun c => (Nat.land x (x - 1)).testBit c) := fun hm => by
        have := (List.mem_filter.mp hm).2; rw [hi_nx] at this; cases this
      have hsub : ∀ c, c ∈ i :: (List.range m).filter (fun c => (Nat.land x (x - 1)).testBit c) →
          c ∈ (List.range m).filter (fun c => x.testBit c) := fun c hc => by
        cases List.mem_cons.mp hc with
        | inl heq => subst heq; exact List.mem_filter.mpr ⟨List.mem_range.mpr him, hi_x⟩
        | inr hm =>
          rcases List.mem_filter.mp hm with ⟨hr, hb⟩
          have hbx : x.testBit c = true := by
            change (x &&& (x - 1)).testBit c = true at hb
            rw [Nat.testBit_and] at hb; exact (Bool.and_eq_true _ _).mp hb |>.1
          exact List.mem_filter.mpr ⟨hr, hbx⟩
      have hle := nodup_length_le_of_subset (List.nodup_cons.mpr ⟨hi_not, hnd1⟩) hsub
      simp only [List.length_cons] at hle; omega

structure BitTablesValid (n maxColDeg : Nat) (checks : List (List Nat)) : Prop where
  n_le : n ≤ 256
  m_lt : checks.length < 128
  rows_valid : ∀ r, r ∈ checks → r.Nodup ∧ ∀ q, q ∈ r → q < n
  row_unpack : ∀ c, c < checks.length → unpackRowCols 6 (getTable (chkColsTable checks) mask54 54 c) = checks.getD c []
  chk_mask : ∀ c q, c < checks.length → q < n → (getTable (chkMaskTable checks) mask256 256 c).testBit q = elemNat q (checks.getD c [])
  col_deg : ∀ q, q < n → (getListTree (buildColChecksTree checks) q).length ≤ maxColDeg
  col_mask_lt : ∀ q, q < n → getTable (colMaskTable n checks) mask128 128 q < 2 ^ checks.length
  col_inc : ∀ q c, q < n → c < checks.length → elemNat c (getListTree (buildColChecksTree checks) q) = elemNat q (checks.getD c [])
  col_mask : ∀ q c, q < n → c < checks.length → (getTable (colMaskTable n checks) mask128 128 q).testBit c = elemNat q (checks.getD c [])

theorem verifyBitTables_sound {n maxColDeg : Nat} {checks : List (List Nat)}
    (h : verifyBitTables n maxColDeg checks = true) : BitTablesValid n maxColDeg checks := by
  unfold verifyBitTables at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn := h.1.1.1.1; have hm := h.1.1.1.2; have hall := h.1.1.2
  have hchk := List.all_eq_true.mp h.1.2; have hcol := List.all_eq_true.mp h.2
  refine ⟨hn, hm, fun r hr => strictlySorted_implies_nodup_and_lt n r (List.all_eq_true.mp hall r hr), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc; have h1 := hchk c (List.mem_range.mpr hc); simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1.2
  · intro c q hc hq; have h1 := hchk c (List.mem_range.mpr hc); simp only [Bool.and_eq_true] at h1
    have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1.2 q (List.mem_range.mpr hq)); rwa [testBitFast_eq] at h2
  · intro q hq; have h1 := hcol q (List.mem_range.mpr hq); simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1.1
  · intro q hq; have h1 := hcol q (List.mem_range.mpr hq); simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    simpa [colMaskTable, Nat.shiftLeft_eq] using h1.1.2
  · intro q c hq hc; have h1 := hcol q (List.mem_range.mpr hq); simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 c (List.mem_range.mpr hc); simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.1
  · intro q c hq hc; have h1 := hcol q (List.mem_range.mpr hq); simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 c (List.mem_range.mpr hc); simp only [Bool.and_eq_true, beq_iff_eq] at h2
    have h3 := h2.2; rw [testBitFast_eq] at h3; exact h3

end FoundryCore.RefuteTreeHelper
