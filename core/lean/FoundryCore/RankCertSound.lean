import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.PackedRowspaceSound
import FoundryCore.RowspaceCertSound
import FoundryCore.RankCertHelper

namespace FoundryCore.RankCertSound

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.PackedRowspaceSound
open FoundryCore.RowspaceCertSound FoundryCore.RankCertHelper

def description : String :=
  "First-principles soundness theorem proving verifyBitRowspaceBasis yields a linearly independent spanning basis of exact GF(2) rank and exact CSS logical dimension k."

theorem checkPivotRow_spec (b rowIdx j : Nat) (pivs : List Nat)
    (h : checkPivotRow b rowIdx j (pivs.map (fun p => 2 ^ p)) = true) :
    ∀ k, (hk : k < pivs.length) → bitOfNat b pivs[k] = decide (j + k = rowIdx) := by
  induction pivs generalizing j with
  | nil => intro k hk; cases hk
  | cons p ps ih =>
    simp only [List.map_cons, checkPivotRow] at h
    by_cases hbit : ((b / 2 ^ p) % 2 == (if j == rowIdx then 1 else 0)) = true
    · simp only [hbit, ↓reduceIte] at h
      intro k hk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero, bitOfNat]
        simp only [beq_iff_eq] at hbit; by_cases he : j = rowIdx <;> simp_all
      | succ k' =>
        have hk' : k' < ps.length := by simp at hk; omega
        have := ih (j + 1) h k' hk'
        simpa [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using this
    · simp only [hbit] at h; cases h

theorem hasUniquePivotBits_go_spec (n : Nat) (pows : List Nat) (pivs : List Nat)
    (hpows : pows = pivs.map (fun p => 2 ^ p)) (i0 : Nat) (bs : List Nat)
    (h : hasUniquePivotBits.go pows (2 ^ n) i0 bs = true) :
    ∀ i (hi : i < bs.length), bs[i] < 2 ^ n ∧ ∀ j (hj : j < pivs.length), bitOfNat bs[i] pivs[j] = decide (j = i0 + i) := by
  induction bs generalizing i0 with
  | nil => intro i hi; cases hi
  | cons b rest ih =>
    unfold hasUniquePivotBits.go at h; split at h
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      intro i hi
      cases i with
      | zero =>
        refine ⟨hcond.1, fun j hj => ?_⟩
        rw [hpows] at hcond
        simpa [Nat.zero_add, Nat.add_zero] using checkPivotRow_spec b i0 0 pivs hcond.2 j hj
      | succ i' =>
        have hi' : i' < rest.length := by simp at hi; omega
        rcases ih (i0 + 1) h i' hi' with ⟨hlt, hbit⟩
        exact ⟨hlt, fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hbit j hj⟩
    · cases h

theorem checkZipAll_getElem {f : Nat → Nat → Bool} {xs ys : List Nat}
    (h : checkZipAll f xs ys = true) :
    ∀ j (hjx : j < xs.length) (hjy : j < ys.length), f xs[j] ys[j] = true := by
  induction xs generalizing ys with
  | nil => intro j hjx _; cases hjx
  | cons a as ih =>
    cases ys with
    | nil => simp [checkZipAll] at h
    | cons b bs =>
      unfold checkZipAll at h; split at h
      · rename_i hfab; intro j hjx hjy
        cases j with
        | zero => exact hfab
        | succ j' => exact ih h j' (by simp at hjx; omega) (by simp at hjy; omega)
      · cases h

theorem verifyBitRowspaceBasis_hasExactRank {n : Nat} {rows : List (List Nat)}
    {basis pivots basisFromRows rowsFromBasis : List Nat}
    (h : verifyBitRowspaceBasis n rows basis pivots basisFromRows rowsFromBasis = true) :
    HasExactRank rows basis.length := by
  have hbt := verifyBitRowspaceBasis_implies_basisTree_span h
  unfold verifyBitRowspaceBasis at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn : n ≤ 256 := h.1.1.1.1.1.1.1.1.1
  have hblen : basis.length < 128 := h.1.1.1.1.1.1.1.2
  have hvalid : allRowsValid n rows = true := h.1.1.1.1.1.1.2
  have hpiv : hasUniquePivotBits n basis pivots = true := h.1.1.1.1.1.2
  have hrfb_len : rowsFromBasis.length = rows.length := by simpa [beq_iff_eq] using h.1.1.1.2
  have hrcomb_lt : rowsFromBasis.all (fun m => decide (m < 2 ^ basis.length)) = true := h.1.2
  have hzipRows := h.2.2
  unfold hasUniquePivotBits at hpiv; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpiv
  have hplen : basis.length = pivots.length := hpiv.1.1.1.2
  have hgo := hasUniquePivotBits_go_spec n (pivots.map (fun p => 2 ^ p)) pivots rfl 0 basis hpiv.2
  have hpb_props : ∀ x, x ∈ basis.map (expandBitsToBytes 8) → DigitsLe 1 x ∧ ZeroAbove 256 x := by
    intro x hx; rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    exact ⟨fun c => by rw [expandBitsToBytes_spec]; split <;> omega,
           fun c hc => by rw [expandBitsToBytes_spec]; simp [show ¬ c < 2 ^ 8 by omega]⟩
  have htree := (buildTreeAux_take_drop 7 (basis.map (expandBitsToBytes 8)) (by decide) hpb_props).2
  have hmap_eq : ((basis.map (expandBitsToBytes 8)).take (2 ^ 7)).map digitParity = basis.map bitOfNat := by
    rw [List.take_of_length_le (by simp; omega), List.map_map]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_map, Function.comp_apply]
    have hi' : i < basis.length := by simp at hi; exact hi
    have hlt : basis[i]'hi' < 2 ^ 256 := Nat.lt_of_lt_of_le (hgo i hi').1 (Nat.pow_le_pow_right (by decide) hn)
    exact expandBitsToBytes_parity hlt
  have hpar_eq : ∀ m, digitParity (sumPackedTree (buildPackedTree 7 (basis.map (expandBitsToBytes 8))) m) =
      xorCombo (basis.map bitOfNat) m := fun m => by rw [← hmap_eq]; exact (htree m).2
  refine ⟨basis.map bitOfNat, List.length_map _, fun v => ⟨?_, ?_⟩, ?_⟩
  · intro hv
    induction hv with
    | zero => exact ⟨0, Nat.pow_pos (by decide), (xorCombo_zero _).symm⟩
    | xorRow r hr w _ ih =>
      rcases ih with ⟨mw, hmw, rfl⟩
      rcases List.getElem_of_mem hr with ⟨j, hj, rfl⟩
      have hj' : j < rowsFromBasis.length := by omega
      have hj_map : j < (rows.map supportToPacked).length := by simp; exact hj
      have hev : allBytesEven 8 (sumPackedTree (buildPackedTree 7 (basis.map (expandBitsToBytes 8))) rowsFromBasis[j] +
          supportToPacked rows[j]) = true := by
        simpa [List.getElem_map] using checkZipAll_getElem hzipRows j hj' hj_map
      have hmr : rowsFromBasis[j] < 2 ^ basis.length := by
        simpa using List.all_eq_true.mp hrcomb_lt rowsFromBasis[j] (List.getElem_mem hj')
      rcases strictlySorted_implies_nodup_and_lt n rows[j] (List.all_eq_true.mp hvalid rows[j] hr) with ⟨hnd, hlt⟩
      have hd := (supportToPacked_spec rows[j] hnd).1
      have hz := supportToPacked_zeroAbove rows[j] hnd (fun q hq => Nat.lt_of_lt_of_le (hlt q hq) hn)
      have hrow_eq : rowVec rows[j] = xorCombo (basis.map bitOfNat) rowsFromBasis[j] := by
        rw [← supportToPacked_parity rows[j] hnd, ← hpar_eq rowsFromBasis[j]]
        funext c
        by_cases hc : c < 256
        · have h0 := allBytesEven_implies_digit_even 8 _ c hc hev
          have hp : digitParity (sumPackedTree (buildPackedTree 7 (basis.map (expandBitsToBytes 8))) rowsFromBasis[j] +
              supportToPacked rows[j]) c = false := by simp [digitParity, h0]
          rw [digitParity_add_no_carry (by decide) (hbt rowsFromBasis[j]).1 hd c] at hp
          cases a : digitParity (sumPackedTree (buildPackedTree 7 (basis.map (expandBitsToBytes 8))) rowsFromBasis[j]) c <;>
            cases b : digitParity (supportToPacked rows[j]) c <;> simp_all
        · simp [digitParity, hz c (Nat.le_of_not_lt hc), (hbt rowsFromBasis[j]).2.1 c (Nat.le_of_not_lt hc)]
      exact ⟨rowsFromBasis[j] ^^^ mw, Nat.xor_lt_two_pow hmr hmw, by rw [hrow_eq, xorCombo_vecXor]⟩
  · rintro ⟨m, _, rfl⟩; rw [← hpar_eq m]; exact (hbt m).2.2
  · intro m1 m2 h1 h2 heq
    refine nat_eq_of_bits_eq basis.length m1 m2 h1 h2 fun j hj => ?_
    have hj_p : j < pivots.length := by omega
    have hB : ∀ i (hi : i < (basis.map bitOfNat).length), (basis.map bitOfNat)[i] pivots[j] = decide (j = i) := fun i hi => by
      simp only [List.getElem_map]
      simpa [Nat.zero_add] using (hgo i (by simp at hi; exact hi)).2 j hj_p
    have h1j := xorCombo_at_pivot (basis.map bitOfNat) pivots[j] j m1 (by simp; exact hj) hB
    have h2j := xorCombo_at_pivot (basis.map bitOfNat) pivots[j] j m2 (by simp; exact hj) hB
    rw [heq] at h1j; rw [h1j] at h2j
    have hiff : ((m1 / 2 ^ j) % 2 = 1) ↔ ((m2 / 2 ^ j) % 2 = 1) := by simpa using h2j
    omega

theorem css_dimension_exact_of_certs {n k : Nat} {hx hz : List (List Nat)}
    {bx px bfrX rfbX bz pz bfrZ rfbZ : List Nat}
    (hrx : verifyBitRowspaceBasis n hx bx px bfrX rfbX = true)
    (hrz : verifyBitRowspaceBasis n hz bz pz bfrZ rfbZ = true)
    (hsum : bx.length + bz.length + k = n) :
    HasExactRank hx bx.length ∧ HasExactRank hz bz.length ∧ bx.length + bz.length + k = n :=
  ⟨verifyBitRowspaceBasis_hasExactRank hrx, verifyBitRowspaceBasis_hasExactRank hrz, hsum⟩

end FoundryCore.RankCertSound
