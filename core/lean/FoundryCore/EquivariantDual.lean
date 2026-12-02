import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.RowspaceCertSound
import FoundryCore.ExactBbHelper
import FoundryCore.ExactBbDfsProof
import FoundryCore.ExactBbTheorem
import FoundryCore.EquivariantPerm

namespace FoundryCore.EquivariantDual

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.RowspaceCertSound
open FoundryCore.ExactBbHelper FoundryCore.ExactBbDfsProof FoundryCore.ExactBbTheorem
open FoundryCore.EquivariantPerm

def description : String :=
  "Permutation invariance of InRowspace, InKernel, IsLogical, and Hamming weight, plus bijective ZX-duality exact CSS distance halving."

theorem dotRow_permVec {n : Nat} {f fInv : List Nat} (hb : PermBij n f fInv)
    {r r' : List Nat} (hnd : r.Nodup) (hnd' : r'.Nodup)
    (hlt : ∀ q, q ∈ r → q < n) (hlt' : ∀ q, q ∈ r' → q < n)
    (hm : rowMatchesPerm f r r' = true) (v : Vec) :
    dotRow (permVec n fInv v) r' = dotRow v r := by
  rw [dotRow_eq_filter_parity, dotRow_eq_filter_parity]
  have hiff := rowMatchesPerm_mem_iff hb hnd hlt hlt' hm
  have hle1 : (r.filter v).length ≤ (r'.filter (permVec n fInv v)).length := by
    have hndm := map_permAt_nodup hb (filter_nodup (p := v) r hnd) (fun x hx => hlt x (List.mem_filter.mp hx).1)
    have hle := nodup_length_le_of_subset (ys := r'.filter (permVec n fInv v)) hndm (fun q hq => by
      rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩; rcases List.mem_filter.mp hx with ⟨hxr, hxv⟩
      have hx_lt : x < n := hlt x hxr; have hfx_lt : permAt f x < n := hb.f_lt x hx_lt
      refine List.mem_filter.mpr ⟨(hiff (permAt f x)).mpr ⟨hfx_lt, ?_⟩, ?_⟩
      · rw [hb.inv_f x hx_lt]; exact hxr
      · unfold permVec; simp only [hfx_lt, ↓reduceIte, hb.inv_f x hx_lt]; exact hxv)
    simpa [List.length_map] using hle
  have hle2 : (r'.filter (permVec n fInv v)).length ≤ (r.filter v).length := by
    have hndm := map_permAt_nodup hb.symm (filter_nodup (p := permVec n fInv v) r' hnd')
      (fun x hx => hlt' x (List.mem_filter.mp hx).1)
    have hle := nodup_length_le_of_subset (ys := r.filter v) hndm (fun q hq => by
      rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩; rcases List.mem_filter.mp hx with ⟨hxr', hxv⟩
      have hx_lt : x < n := hlt' x hxr'; unfold permVec at hxv; simp only [hx_lt, ↓reduceIte] at hxv
      exact List.mem_filter.mpr ⟨((hiff x).mp hxr').2, hxv⟩)
    simpa [List.length_map] using hle
  have heq : (r'.filter (permVec n fInv v)).length = (r.filter v).length := by omega
  rw [heq]

theorem permVec_preserves_weight {n : Nat} {f fInv : List Nat} (hb : PermBij n f fInv) (v : Vec) :
    hammingWeight n (permVec n fInv v) = hammingWeight n v := by
  have h1 : ((List.range n).filter v).length ≤ ((List.range n).filter (permVec n fInv v)).length := by
    have hnd := map_permAt_nodup hb (filter_nodup (p := v) (List.range n) List.nodup_range)
      (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1)
    have hle := nodup_length_le_of_subset (ys := (List.range n).filter (permVec n fInv v)) hnd (fun q hq => by
      rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩; rcases List.mem_filter.mp hx with ⟨hx_r, hx_v⟩
      have hx_lt : x < n := List.mem_range.mp hx_r; have hfx_lt : permAt f x < n := hb.f_lt x hx_lt
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hfx_lt, ?_⟩
      unfold permVec; simp only [hfx_lt, ↓reduceIte, hb.inv_f x hx_lt]; exact hx_v)
    simpa [List.length_map] using hle
  have h2 : ((List.range n).filter (permVec n fInv v)).length ≤ ((List.range n).filter v).length := by
    have hnd := map_permAt_nodup hb.symm (filter_nodup (p := permVec n fInv v) (List.range n) List.nodup_range)
      (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1)
    have hle := nodup_length_le_of_subset (ys := (List.range n).filter v) hnd (fun q hq => by
      rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩; rcases List.mem_filter.mp hx with ⟨hx_r, hx_v⟩
      have hx_lt : x < n := List.mem_range.mp hx_r; unfold permVec at hx_v; simp only [hx_lt, ↓reduceIte] at hx_v
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hb.inv_lt x hx_lt), hx_v⟩)
    simpa [List.length_map] using hle
  unfold hammingWeight countOn; omega

theorem permVec_preserves_inRowspace {n : Nat} {f fInv : List Nat} (hb : PermBij n f fInv)
    {rows1 rows2 : List (List Nat)} (hmap : isMatrixPermMap n f rows1 rows2 = true)
    {v : Vec} (hv : InRowspace rows1 v) : InRowspace rows2 (permVec n fInv v) := by
  unfold isMatrixPermMap at hmap; simp only [Bool.and_eq_true] at hmap
  have hall1 := List.all_eq_true.mp hmap.1.1; have hall2 := List.all_eq_true.mp hmap.1.2
  have hrows := List.all_eq_true.mp hmap.2
  induction hv with
  | zero => rw [permVec_zero]; exact InRowspace.zero
  | xorRow r hr w _ ih =>
    rcases List.any_eq_true.mp (hrows r hr) with ⟨r', hr', hm⟩
    rcases strictlySorted_implies_nodup_and_lt n r (hall1 r hr) with ⟨hnd1, hlt1⟩
    rcases strictlySorted_implies_nodup_and_lt n r' (hall2 r' hr') with ⟨_, hlt2⟩
    rw [permVec_vecXor, permVec_rowVec hb hnd1 hlt1 hlt2 hm]
    exact InRowspace.xorRow r' hr' _ ih

theorem permVec_preserves_inKernel {n : Nat} {f fInv : List Nat} (hb : PermBij n f fInv)
    {checks1 checks2 : List (List Nat)} (hmapInv : isMatrixPermMap n fInv checks2 checks1 = true)
    {v : Vec} (hsup : IsSupportedBelow n v) (hker : InKernel checks1 v) :
    InKernel checks2 (permVec n fInv v) := by
  unfold isMatrixPermMap at hmapInv; simp only [Bool.and_eq_true] at hmapInv
  have hall2 := List.all_eq_true.mp hmapInv.1.1; have hall1 := List.all_eq_true.mp hmapInv.1.2
  have hrows := List.all_eq_true.mp hmapInv.2
  intro r2 hr2
  rcases List.any_eq_true.mp (hrows r2 hr2) with ⟨r1, hr1, hm⟩
  rcases strictlySorted_implies_nodup_and_lt n r2 (hall2 r2 hr2) with ⟨hnd2, hlt2⟩
  rcases strictlySorted_implies_nodup_and_lt n r1 (hall1 r1 hr1) with ⟨hnd1, hlt1⟩
  have hdot := dotRow_permVec hb.symm hnd2 hnd1 hlt2 hlt1 hm (permVec n fInv v)
  rw [permVec_inv_cancel hb hsup] at hdot
  rw [← hdot]; exact hker r1 hr1

theorem permVec_preserves_isLogical {n : Nat} {f fInv : List Nat} (hb : PermBij n f fInv)
    {stabs1 checks1 stabs2 checks2 : List (List Nat)}
    (hStabInv : isMatrixPermMap n fInv stabs2 stabs1 = true)
    (hChkInv : isMatrixPermMap n fInv checks2 checks1 = true)
    {v : Vec} (hv : IsLogical n stabs1 checks1 v) :
    IsLogical n stabs2 checks2 (permVec n fInv v) :=
  ⟨permVec_supported n fInv v, permVec_preserves_inKernel hb hChkInv hv.1 hv.2.1, fun hin => by
    have hin1 := permVec_preserves_inRowspace hb.symm hStabInv hin
    rw [permVec_inv_cancel hb hv.1] at hin1
    exact hv.2.2 hin1⟩

theorem zx_duality_exact_distance {n d : Nat} {hx hz : List (List Nat)} {tau tauInv : List Nat}
    (hbij : isPermBijection n tau tauInv = true)
    (hxz : isMatrixPermMap n tauInv hx hz = true)
    (hzx : isMatrixPermMap n tauInv hz hx = true)
    (hdistX : ∀ v : Vec, IsLogical n hx hz v → d ≤ hammingWeight n v) :
    ∀ v : Vec, IsLogical n hz hx v → d ≤ hammingWeight n v := by
  have hb := isPermBijection_sound hbij
  intro v hv
  have hv' := permVec_preserves_isLogical hb hxz hzx hv
  have hwt := permVec_preserves_weight hb v
  exact hwt ▸ hdistX (permVec n tauInv v) hv'

end FoundryCore.EquivariantDual
