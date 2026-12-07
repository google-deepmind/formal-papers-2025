module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.ProblemSetup

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Function.Floor

/-!
# Hierarchical Covariate Partition and `3^d`-Neighborhood Geometry

Formalizes the hierarchical split-factor partition of `[0, 1]^d` (`unitCube d`), measurable
bin locators, parent/ancestor tree maps, and the `3^d`-neighborhood bounded-density lemma
(`Section 4.1`, `Eq. (10)`, `main.tex:730` of `arXiv:2511.03708v2`).

## Main declarations

- `Papers.arxiv_2511_03708.gridSideCount`, `Papers.arxiv_2511_03708.binWidth`,
  `Papers.arxiv_2511_03708.BinCoord`, `Papers.arxiv_2511_03708.coordInterval`,
  `Papers.arxiv_2511_03708.binCell`, `Papers.arxiv_2511_03708.locateBin`
- `Papers.arxiv_2511_03708.parentCoord`, `Papers.arxiv_2511_03708.ancestorCoord`,
  `Papers.arxiv_2511_03708.AreNeighborBins`, `Papers.arxiv_2511_03708.neighborFinset`,
  `Papers.arxiv_2511_03708.exists_areNeighborBins_measureReal_ge`,
  `Papers.arxiv_2511_03708.sum_two_mul_binWidth_Icc_le`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Section 4.1: hierarchical covariate partition
  and tree-structured bin widths `w_i = (∏_{l < i} g_l)⁻¹`.

## Formalization Notes

- Bins grazing the boundary of `supp(P_X)` can have arbitrarily small positive mass. Theorem
  `exists_areNeighborBins_measureReal_ge` guarantees that every positive-mass bin admits a
  `3^d`-neighbor of `P_X`-mass at least `(cLow / 3^d) * w_i^d` under `HasBoundedDensity`.
-/

public section

open Function MeasureTheory Real Set

namespace Papers.arxiv_2511_03708

/-! ### Hierarchical covariate partition of `[0, 1]^d` -/

section CovariatePartition

/-- Number of subintervals per coordinate axis at tree depth `i`, equal to `∏_{l < i} g_l`. -/
def gridSideCount (g : ℕ → ℕ) (i : ℕ) : ℕ := ∏ l ∈ Finset.range i, g l

theorem gridSideCount_def (g : ℕ → ℕ) (i : ℕ) :
    gridSideCount g i = ∏ l ∈ Finset.range i, g l := by rfl

@[simp, grind =]
theorem gridSideCount_zero (g : ℕ → ℕ) : gridSideCount g 0 = 1 := by simp [gridSideCount_def]

@[simp, grind =]
theorem gridSideCount_succ (g : ℕ → ℕ) (i : ℕ) :
    gridSideCount g (i + 1) = gridSideCount g i * g i := by
  rw [gridSideCount_def, Finset.prod_range_succ, ← gridSideCount_def]

theorem one_le_gridSideCount {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) (i : ℕ) :
    1 ≤ gridSideCount g i :=
  gridSideCount_def g i ▸ Finset.one_le_prod fun l _ ↦ hg l

theorem gridSideCount_pos {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) (i : ℕ) : 0 < gridSideCount g i :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_gridSideCount hg i)

theorem gridSideCount_mono {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) {i j : ℕ} (hij : i ≤ j) :
    gridSideCount g i ≤ gridSideCount g j := by
  rw [gridSideCount_def, gridSideCount_def]
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hij) fun l _ _ ↦ hg l

/-- Side width `w_i = (∏_{l < i} g_l)⁻¹` of each depth-`i` bin. -/
noncomputable def binWidth (g : ℕ → ℕ) (i : ℕ) : ℝ := (gridSideCount g i : ℝ)⁻¹

theorem binWidth_def (g : ℕ → ℕ) (i : ℕ) : binWidth g i = (gridSideCount g i : ℝ)⁻¹ := by rfl

@[simp, grind =]
theorem binWidth_zero (g : ℕ → ℕ) : binWidth g 0 = 1 := by simp [binWidth_def]

theorem binWidth_succ (g : ℕ → ℕ) (i : ℕ) :
    binWidth g (i + 1) = binWidth g i * (g i : ℝ)⁻¹ := by
  rw [binWidth_def, gridSideCount_succ, Nat.cast_mul, mul_inv, ← binWidth_def]

theorem binWidth_pos {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) (i : ℕ) : 0 < binWidth g i := by
  rw [binWidth_def]; exact inv_pos.mpr (Nat.cast_pos.mpr (gridSideCount_pos hg i))

theorem binWidth_nonneg (g : ℕ → ℕ) (i : ℕ) : 0 ≤ binWidth g i := by
  rw [binWidth_def]; exact inv_nonneg.mpr (Nat.cast_nonneg _)

theorem binWidth_le_one {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) (i : ℕ) : binWidth g i ≤ 1 := by
  rw [binWidth_def]; exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_gridSideCount hg i)

theorem binWidth_mem_Ioc {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) (i : ℕ) :
    binWidth g i ∈ Set.Ioc (0 : ℝ) 1 := ⟨binWidth_pos hg i, binWidth_le_one hg i⟩

theorem binWidth_anti {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) {i j : ℕ} (hij : i ≤ j) :
    binWidth g j ≤ binWidth g i := by
  rw [binWidth_def, binWidth_def]
  exact inv_anti₀ (Nat.cast_pos.mpr (gridSideCount_pos hg i))
    (by exact_mod_cast gridSideCount_mono hg hij)

/-- Coordinate index tuple `Fin d → Fin (gridSideCount g i)` for level-`i` bins. -/
abbrev BinCoord (d : ℕ) (g : ℕ → ℕ) (i : ℕ) : Type := Fin d → Fin (gridSideCount g i)

/-- One-dimensional coordinate subinterval `[v / N, (v + 1) / N)` (`[v / N, 1]` at `v + 1 = N`). -/
noncomputable def coordInterval (N : ℕ) (v : Fin N) : Set ℝ :=
  if v.val + 1 = N then Set.Icc ((v.val : ℝ) / N) 1
  else Set.Ico ((v.val : ℝ) / N) (((v.val : ℝ) + 1) / N)

theorem coordInterval_def (N : ℕ) (v : Fin N) :
    coordInterval N v = if v.val + 1 = N then Set.Icc ((v.val : ℝ) / N) 1
      else Set.Ico ((v.val : ℝ) / N) (((v.val : ℝ) + 1) / N) := by rfl

private theorem mem_Icc_endpoints_of_mem_coordInterval {N : ℕ} {v : Fin N} {t : ℝ}
    (ht : t ∈ coordInterval N v) : (v.val : ℝ) / N ≤ t ∧ t ≤ ((v.val : ℝ) + 1) / N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt v.isLt)
  rw [coordInterval_def] at ht; split_ifs at ht with hlast
  · have hcast : (v.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hlast
    exact ⟨ht.1, ht.2.trans (by rw [hcast, div_self hN_pos.ne'])⟩
  · exact ⟨ht.1, ht.2.le⟩

theorem coordInterval_subset_Icc (N : ℕ) (v : Fin N) : coordInterval N v ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt v.isLt)
  have hend := mem_Icc_endpoints_of_mem_coordInterval ht
  exact ⟨le_trans (by positivity) hend.1,
    hend.2.trans ((div_le_one hN_pos).mpr (by exact_mod_cast (v.isLt : v.val + 1 ≤ N)))⟩

theorem left_mem_coordInterval (N : ℕ) (v : Fin N) : ((v.val : ℝ) / N) ∈ coordInterval N v := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt v.isLt)
  rw [coordInterval_def]; split_ifs
  · exact ⟨le_rfl, (div_le_one hN_pos).mpr (by exact_mod_cast v.isLt.le)⟩
  · exact ⟨le_rfl, div_lt_div_of_pos_right (by linarith) hN_pos⟩

theorem measurableSet_coordInterval (N : ℕ) (v : Fin N) : MeasurableSet (coordInterval N v) := by
  rw [coordInterval_def]; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]

theorem pairwise_disjoint_coordInterval (N : ℕ) : Pairwise (Disjoint on (coordInterval N)) := by
  have hlt_disj : ∀ {v u : Fin N}, v.val < u.val →
      Disjoint (coordInterval N v) (coordInterval N u) := by
    intro v u hlt; rw [Set.disjoint_left]; intro t htv htu
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt u.isLt)
    rw [coordInterval_def, ite_eq_right_iff.mpr fun h ↦ by omega] at htv
    have hle : ((v.val : ℝ) + 1) / N ≤ (u.val : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast (hlt : v.val + 1 ≤ u.val)) hN_pos.le
    linarith [htv.2, (mem_Icc_endpoints_of_mem_coordInterval htu).1]
  intro v u hne
  rcases lt_or_gt_of_ne (fun h : v.val = u.val ↦ hne (Fin.ext h)) with hlt | hgt
  · exact hlt_disj hlt
  · exact (hlt_disj hgt).symm

/-- Depth-`i` covariate bin `C_{i, v} = ∏_j coordInterval (gridSideCount g i) (v j)`. -/
noncomputable def binCell (d : ℕ) (g : ℕ → ℕ) (i : ℕ) (v : BinCoord d g i) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun j ↦ coordInterval (gridSideCount g i) (v j)

theorem binCell_def (d : ℕ) (g : ℕ → ℕ) (i : ℕ) (v : BinCoord d g i) :
    binCell d g i v = Set.pi Set.univ fun j ↦ coordInterval (gridSideCount g i) (v j) := by rfl

@[simp, grind =]
theorem mem_binCell_iff {d : ℕ} {g : ℕ → ℕ} {i : ℕ} {v : BinCoord d g i} {x : Fin d → ℝ} :
    x ∈ binCell d g i v ↔ ∀ j : Fin d, x j ∈ coordInterval (gridSideCount g i) (v j) := by
  rw [binCell_def]; exact ⟨fun h j ↦ h j (Set.mem_univ j), fun h j _ ↦ h j⟩

theorem measurableSet_binCell (d : ℕ) (g : ℕ → ℕ) (i : ℕ) (v : BinCoord d g i) :
    MeasurableSet (binCell d g i v) := by
  rw [binCell_def]; exact MeasurableSet.univ_pi fun j ↦ measurableSet_coordInterval _ (v j)

theorem binCell_subset_unitCube (d : ℕ) (g : ℕ → ℕ) (i : ℕ) (v : BinCoord d g i) :
    binCell d g i v ⊆ unitCube d :=
  fun _ hx ↦ mem_unitCube_iff.mpr fun j ↦ coordInterval_subset_Icc _ (v j) (mem_binCell_iff.mp hx j)

theorem nonempty_binCell (d : ℕ) (g : ℕ → ℕ) (i : ℕ) (v : BinCoord d g i) :
    (binCell d g i v).Nonempty :=
  ⟨fun j ↦ ((v j).val : ℝ) / (gridSideCount g i : ℝ),
    mem_binCell_iff.mpr fun j ↦ left_mem_coordInterval _ (v j)⟩

theorem pairwise_disjoint_binCell (d : ℕ) (g : ℕ → ℕ) (i : ℕ) :
    Pairwise (Disjoint on (binCell d g i)) := by
  intro v u hne
  have hex : ∃ j : Fin d, v j ≠ u j := by by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨j, hj⟩
  exact Set.disjoint_left.mpr fun x hxv hxu ↦ Set.disjoint_left.mp
    (pairwise_disjoint_coordInterval _ hj) (mem_binCell_iff.mp hxv j) (mem_binCell_iff.mp hxu j)

/-- Measurable bin locator mapping `x : Fin d → ℝ` to its unique depth-`i` coordinate index. -/
noncomputable def locateBin (d : ℕ) (g : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l) (i : ℕ)
    (x : Fin d → ℝ) : BinCoord d g i :=
  fun j ↦ ⟨min (gridSideCount g i - 1) ⌊x j * (gridSideCount g i : ℝ)⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (gridSideCount_pos hg i) Nat.zero_lt_one)⟩

theorem locateBin_def (d : ℕ) (g : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l) (i : ℕ) (x : Fin d → ℝ) :
    locateBin d g hg i x = fun j ↦ ⟨min (gridSideCount g i - 1) ⌊x j * (gridSideCount g i : ℝ)⌋₊,
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
        (Nat.sub_lt (gridSideCount_pos hg i) Nat.zero_lt_one)⟩ := by rfl

@[simp, grind =]
theorem val_locateBin_apply {d : ℕ} {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) {i : ℕ}
    (x : Fin d → ℝ) (j : Fin d) :
    (locateBin d g hg i x j).val =
      min (gridSideCount g i - 1) ⌊x j * (gridSideCount g i : ℝ)⌋₊ := by rfl

theorem measurable_locateBin (d : ℕ) (g : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l) (i : ℕ) :
    Measurable (locateBin d g hg i) := by
  refine Measurable.of_eval fun j ↦ ?_
  have hnf : Measurable fun x : Fin d → ℝ ↦ ⌊x j * (gridSideCount g i : ℝ)⌋₊ := by
    have h2 : (fun x : Fin d → ℝ ↦ ⌊x j * (gridSideCount g i : ℝ)⌋₊) =
        fun x ↦ Int.toNat ⌊x j * (gridSideCount g i : ℝ)⌋ := by
      ext x; by_cases hx0 : 0 ≤ x j * (gridSideCount g i : ℝ)
      · have hcast := Int.natCast_floor_eq_floor hx0; omega
      · push Not at hx0; rw [Nat.floor_of_nonpos hx0.le]
        have : ⌊x j * (gridSideCount g i : ℝ)⌋ ≤ 0 :=
          Int.floor_le_iff.mpr (by simpa using hx0.trans_le zero_le_one)
        omega
    rw [h2]; exact (measurable_of_countable Int.toNat).comp
      (((measurable_pi_apply j).mul measurable_const).floor)
  let clampFin : ℕ → Fin (gridSideCount g i) := fun n ↦
    if hn : n < gridSideCount g i then ⟨n, hn⟩ else ⟨0, gridSideCount_pos hg i⟩
  have heq : (fun x ↦ locateBin d g hg i x j) =
      fun x ↦ clampFin (min (gridSideCount g i - 1) ⌊x j * (gridSideCount g i : ℝ)⌋₊) := by
    ext x
    have hlt := Nat.lt_of_le_of_lt (Nat.min_le_left (gridSideCount g i - 1)
      ⌊x j * (gridSideCount g i : ℝ)⌋₊) (Nat.sub_lt (gridSideCount_pos hg i) Nat.zero_lt_one)
    rw [val_locateBin_apply]; simp [clampFin, hlt]
  rw [heq]; exact (measurable_of_countable clampFin).comp (measurable_const.min hnf)

theorem mem_binCell_locateBin {d : ℕ} {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) (i : ℕ)
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) : x ∈ binCell d g i (locateBin d g hg i x) := by
  rw [mem_binCell_iff]; intro j
  have hxj := mem_unitCube_iff.mp hx j
  have hN1 : 1 ≤ gridSideCount g i := one_le_gridSideCount hg i
  have hN_pos : (0 : ℝ) < gridSideCount g i := Nat.cast_pos.mpr (by omega)
  have hmul : 0 ≤ x j * (gridSideCount g i : ℝ) := mul_nonneg hxj.1 hN_pos.le
  rw [coordInterval_def, val_locateBin_apply]
  by_cases hge : gridSideCount g i - 1 ≤ ⌊x j * (gridSideCount g i : ℝ)⌋₊
  · rw [ite_eq_left_iff.mpr fun h ↦ by omega, Nat.min_eq_left hge]
    exact ⟨(div_le_iff₀ hN_pos).mpr (le_trans (by exact_mod_cast hge) (Nat.floor_le hmul)), hxj.2⟩
  · push Not at hge
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, Nat.min_eq_right hge.le]
    exact ⟨(div_le_iff₀ hN_pos).mpr (Nat.floor_le hmul),
      (lt_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one _)⟩

theorem locateBin_eq_of_mem_binCell {d : ℕ} {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) {i : ℕ}
    {x : Fin d → ℝ} {v : BinCoord d g i} (hx : x ∈ binCell d g i v) :
    locateBin d g hg i x = v := by
  have hx_loc := mem_binCell_locateBin hg i (binCell_subset_unitCube d g i v hx)
  by_contra hne; exact Set.disjoint_left.mp (pairwise_disjoint_binCell d g i hne) hx_loc hx

theorem mem_binCell_iff_locateBin_eq {d : ℕ} {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) {i : ℕ}
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) (v : BinCoord d g i) :
    x ∈ binCell d g i v ↔ locateBin d g hg i x = v :=
  ⟨locateBin_eq_of_mem_binCell hg, fun heq ↦ heq ▸ mem_binCell_locateBin hg i hx⟩

/-- The depth-`i` bins form an exact partition of `unitCube d`. -/
theorem iUnion_binCell_eq_unitCube {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) (d i : ℕ) :
    (⋃ v : BinCoord d g i, binCell d g i v) = unitCube d :=
  Set.Subset.antisymm (Set.iUnion_subset fun v ↦ binCell_subset_unitCube d g i v)
    fun x hx ↦ Set.mem_iUnion.mpr ⟨locateBin d g hg i x, mem_binCell_locateBin hg i hx⟩

theorem norm_sub_le_binWidth {d : ℕ} {g : ℕ → ℕ} {i : ℕ} {v : BinCoord d g i}
    {x y : Fin d → ℝ} (hx : x ∈ binCell d g i v) (hy : y ∈ binCell d g i v) :
    ‖x - y‖ ≤ binWidth g i := by
  rw [pi_norm_le_iff_of_nonneg (binWidth_nonneg g i)]; intro j
  have hxj := mem_Icc_endpoints_of_mem_coordInterval (mem_binCell_iff.mp hx j)
  have hyj := mem_Icc_endpoints_of_mem_coordInterval (mem_binCell_iff.mp hy j)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le, binWidth_def]
  have hlen : (((v j).val : ℝ) + 1) / (gridSideCount g i : ℝ) -
      ((v j).val : ℝ) / (gridSideCount g i : ℝ) = (gridSideCount g i : ℝ)⁻¹ := by ring
  exact ⟨by linarith, by linarith⟩

theorem euclideanNorm_sub_le_sqrt_mul_binWidth {d : ℕ} {g : ℕ → ℕ} {i : ℕ}
    {v : BinCoord d g i} {x y : Fin d → ℝ}
    (hx : x ∈ binCell d g i v) (hy : y ∈ binCell d g i v) :
    ‖toEuclidean x - toEuclidean y‖ ≤ √(d : ℝ) * binWidth g i := by
  rw [← toEuclidean_sub]
  exact (euclideanNorm_le_sqrt_mul_norm (x - y)).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le_binWidth hx hy) (Real.sqrt_nonneg _))

theorem abs_sub_le_of_isHolderSmooth_of_norm_le {d : ℕ} {f : Bool → (Fin d → ℝ) → ℝ}
    {β L K w : ℝ} (hf : IsHolderSmooth f β L) (hK : 1 ≤ K) (hw : 0 ≤ w) (k : Bool)
    {x y : Fin d → ℝ} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) (hxy : ‖x - y‖ ≤ K * w) :
    |f k x - f k y| ≤ K * L * (d : ℝ) ^ (β / 2) * w ^ β := by
  rw [isHolderSmooth_def] at hf; rcases hf with ⟨hβ0, hβ1, hL0, hhold⟩
  have hK0 : 0 ≤ K := by linarith
  have heuc : ‖toEuclidean x - toEuclidean y‖ ≤ K * √(d : ℝ) * w := by
    rw [← toEuclidean_sub]; calc ‖toEuclidean (x - y)‖ ≤ √(d : ℝ) * ‖x - y‖ :=
        euclideanNorm_le_sqrt_mul_norm (x - y)
      _ ≤ √(d : ℝ) * (K * w) := mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg _)
      _ = K * √(d : ℝ) * w := by ring
  have hsqd : (√(d : ℝ)) ^ β = (d : ℝ) ^ (β / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg d)]; ring_nf
  have hKpow : K ^ β ≤ K := (Real.rpow_le_rpow_of_exponent_le hK hβ1).trans_eq (Real.rpow_one K)
  have hnn : 0 ≤ (d : ℝ) ^ (β / 2) * w ^ β := by positivity
  calc |f k x - f k y| ≤ L * ‖toEuclidean x - toEuclidean y‖ ^ β := hhold k x hx y hy
    _ ≤ L * (K * √(d : ℝ) * w) ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) heuc hβ0.le) hL0.le
    _ = L * K ^ β * ((d : ℝ) ^ (β / 2) * w ^ β) := by
        rw [Real.mul_rpow (mul_nonneg hK0 (Real.sqrt_nonneg _)) hw,
          Real.mul_rpow hK0 (Real.sqrt_nonneg _), hsqd]; ring
    _ ≤ L * K * ((d : ℝ) ^ (β / 2) * w ^ β) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKpow hL0.le) hnn
    _ = K * L * (d : ℝ) ^ (β / 2) * w ^ β := by ring

theorem abs_sub_le_of_isHolderSmooth_of_mem_binCell {d : ℕ} {g : ℕ → ℕ} {i : ℕ}
    {v : BinCoord d g i} {f : Bool → (Fin d → ℝ) → ℝ} {β L : ℝ}
    (hf : IsHolderSmooth f β L) (k : Bool) {x y : Fin d → ℝ}
    (hx : x ∈ binCell d g i v) (hy : y ∈ binCell d g i v) :
    |f k x - f k y| ≤ L * (d : ℝ) ^ (β / 2) * (binWidth g i) ^ β := by
  simpa using abs_sub_le_of_isHolderSmooth_of_norm_le hf le_rfl (binWidth_nonneg g i) k
    (binCell_subset_unitCube d g i v hx) (binCell_subset_unitCube d g i v hy)
    (by simpa using norm_sub_le_binWidth hx hy)

/-- Parent coordinate map from depth `i + 1` to depth `i` via integer division by `g i`. -/
def parentCoord (d : ℕ) (g : ℕ → ℕ) (i : ℕ) (v : BinCoord d g (i + 1)) : BinCoord d g i :=
  fun j ↦ ⟨(v j).val / g i, by
    have hlt : (v j).val < gridSideCount g i * g i := by simpa [gridSideCount_succ] using (v j).isLt
    have hgi : 0 < g i := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hlt
    exact (Nat.div_lt_iff_lt_mul hgi).mpr hlt⟩

theorem parentCoord_def (d : ℕ) (g : ℕ → ℕ) (i : ℕ) (v : BinCoord d g (i + 1)) :
    ∀ j, (parentCoord d g i v j).val = (v j).val / g i := fun _ ↦ by rfl

@[simp, grind =]
theorem val_parentCoord_apply {d : ℕ} {g : ℕ → ℕ} {i : ℕ}
    (v : BinCoord d g (i + 1)) (j : Fin d) :
    (parentCoord d g i v j).val = (v j).val / g i := by rfl

/-- Every child cell at depth `i + 1` is contained in its parent cell at depth `i`. -/
theorem binCell_subset_parent (d : ℕ) (g : ℕ → ℕ) (i : ℕ) (v : BinCoord d g (i + 1)) :
    binCell d g (i + 1) v ⊆ binCell d g i (parentCoord d g i v) := by
  intro x hx; rw [mem_binCell_iff] at hx ⊢; intro j; have hxj := hx j
  set N := gridSideCount g i; set K := g i; set vn := (v j).val
  have hNK : gridSideCount g (i + 1) = N * K := gridSideCount_succ g i
  have hlt : vn < N * K := by simpa [vn, hNK] using (v j).isLt
  have hK_pos : 0 < K := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hlt
  have hN_pos : 0 < N := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hlt
  have hN_rp : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hK_rp : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  set q := vn / K
  have hend_l : (vn : ℝ) / ((N : ℝ) * K) ≤ x j := by
    simpa [vn, hNK, Nat.cast_mul] using (mem_Icc_endpoints_of_mem_coordInterval hxj).1
  have hleft : (q : ℝ) / N ≤ x j := by
    calc (q : ℝ) / N = ((K : ℝ) * q) / ((N : ℝ) * K) := by field_simp [hN_rp.ne', hK_rp.ne']
      _ ≤ (vn : ℝ) / ((N : ℝ) * K) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_div_le vn K) (by positivity)
      _ ≤ x j := hend_l
  rw [coordInterval_def]; simp only [val_parentCoord_apply]
  change x j ∈ if q + 1 = N then Set.Icc ((q : ℝ) / N) 1
    else Set.Ico ((q : ℝ) / N) (((q : ℝ) + 1) / N)
  split_ifs with hq_last
  · exact ⟨hleft, (coordInterval_subset_Icc _ (v j) hxj).2⟩
  · refine ⟨hleft, ?_⟩
    have hq_ltN : q < N := by
      simpa [q, vn, N, K] using (Nat.div_lt_iff_lt_mul hK_pos).mpr hlt
    have hq_lt : q + 1 < N := by omega
    have hmod_lt : vn < K * (q + 1) :=
      Nat.mul_comm (q + 1) K ▸ (Nat.div_lt_iff_lt_mul hK_pos).mp (Nat.lt_succ_self q)
    have hv_nl : (v j).val + 1 ≠ gridSideCount g (i + 1) := by
      have hlt2 : vn + 1 < N * K := by
        have h1 : vn + 1 ≤ K * (q + 1) := hmod_lt
        have h2 : K * (q + 1) < K * N := Nat.mul_lt_mul_of_pos_left hq_lt hK_pos
        exact Nat.mul_comm K N ▸ lt_of_le_of_lt h1 h2
      change vn + 1 ≠ gridSideCount g (i + 1); exact hNK ▸ hlt2.ne
    rw [coordInterval_def, ite_eq_right_iff.mpr fun h ↦ absurd h hv_nl] at hxj
    have hxj_r : x j < ((vn : ℝ) + 1) / ((N : ℝ) * K) := by
      simpa [vn, hNK, Nat.cast_mul] using hxj.2
    calc x j < ((vn : ℝ) + 1) / ((N : ℝ) * K) := hxj_r
      _ ≤ ((K : ℝ) * ((q : ℝ) + 1)) / ((N : ℝ) * K) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (hmod_lt : vn + 1 ≤ K * (q + 1)))
            (by positivity)
      _ = ((q : ℝ) + 1) / N := by field_simp [hN_rp.ne', hK_rp.ne']

/-- Every parent cell at depth `i` equals the disjoint union of its children at depth `i + 1`. -/
theorem biUnion_binCell_parentCoord_eq {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) (d i : ℕ)
    (u : BinCoord d g i) :
    (⋃ (v : BinCoord d g (i + 1)) (_ : parentCoord d g i v = u), binCell d g (i + 1) v) =
      binCell d g i u := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun v hv ↦ hv ▸ binCell_subset_parent d g i v)
    fun x hx ↦ ?_
  let v := locateBin d g hg (i + 1) x
  have hxv := mem_binCell_locateBin hg (i + 1) (binCell_subset_unitCube d g i u hx)
  have heq : parentCoord d g i v = u := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_binCell d g i hne)
      (binCell_subset_parent d g i v hxv) hx
  exact Set.mem_iUnion₂.mpr ⟨v, heq, hxv⟩

/-- Multi-step ancestor coordinate map from depth `i` to any ancestor depth `j ≤ i`. -/
def ancestorCoord (d : ℕ) (g : ℕ → ℕ) {j : ℕ} :
    ∀ {i : ℕ}, j ≤ i → BinCoord d g i → BinCoord d g j
  | i, hji, v =>
    if h : j = i then h ▸ v
    else match i with
      | 0 => absurd (Nat.le_zero.mp hji) h
      | m + 1 => ancestorCoord d g (by omega : j ≤ m) (parentCoord d g m v)

@[simp, grind =]
theorem ancestorCoord_rfl (d : ℕ) (g : ℕ → ℕ) (i : ℕ) (v : BinCoord d g i) :
    ancestorCoord d g (le_refl i) v = v := by unfold ancestorCoord; simp

@[simp, grind =]
theorem ancestorCoord_step (d : ℕ) (g : ℕ → ℕ) {j i : ℕ} (hji : j ≤ i)
    (v : BinCoord d g (i + 1)) :
    ancestorCoord d g (Nat.le_succ_of_le hji) v =
      ancestorCoord d g hji (parentCoord d g i v) := by
  conv_lhs => unfold ancestorCoord
  simp [show j ≠ i + 1 by omega]

/-- Every depth-`i` cell is contained in its ancestor cell at any depth `j ≤ i`. -/
theorem binCell_subset_ancestor (d : ℕ) (g : ℕ → ℕ) {j i : ℕ} (hji : j ≤ i)
    (v : BinCoord d g i) :
    binCell d g i v ⊆ binCell d g j (ancestorCoord d g hji v) := by
  induction i with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hji; simp
  | succ m ih =>
    by_cases hjm : j = m + 1
    · subst hjm; simp
    · have hle : j ≤ m := by omega
      rw [show ancestorCoord d g hji v = ancestorCoord d g hle (parentCoord d g m v) from
        ancestorCoord_step d g hle v]
      exact (binCell_subset_parent d g m v).trans (ih hle (parentCoord d g m v))

/-- `3^d`-neighborhood relation on depth-`i` bins (`|v_j - u_j| ≤ 1` in every coordinate). -/
def AreNeighborBins {d : ℕ} {g : ℕ → ℕ} {i : ℕ} (v u : BinCoord d g i) : Prop :=
  ∀ j : Fin d, (v j).val ≤ (u j).val + 1 ∧ (u j).val ≤ (v j).val + 1

theorem areNeighborBins_def {d : ℕ} {g : ℕ → ℕ} {i : ℕ} (v u : BinCoord d g i) :
    AreNeighborBins v u ↔
      ∀ j : Fin d, (v j).val ≤ (u j).val + 1 ∧ (u j).val ≤ (v j).val + 1 := Iff.rfl

instance instDecidableAreNeighborBins {d : ℕ} {g : ℕ → ℕ} {i : ℕ} (v u : BinCoord d g i) :
    Decidable (AreNeighborBins v u) :=
  decidable_of_iff' _ (areNeighborBins_def v u)

@[simp]
theorem areNeighborBins_refl {d : ℕ} {g : ℕ → ℕ} {i : ℕ} (v : BinCoord d g i) :
    AreNeighborBins v v := fun _ ↦ ⟨Nat.le_succ _, Nat.le_succ _⟩

theorem areNeighborBins_symm {d : ℕ} {g : ℕ → ℕ} {i : ℕ} {v u : BinCoord d g i}
    (h : AreNeighborBins v u) : AreNeighborBins u v := fun j ↦ ⟨(h j).2, (h j).1⟩

/-- Finite set of `3^d`-neighboring depth-`i` bins around `v`. -/
def neighborFinset {d : ℕ} {g : ℕ → ℕ} {i : ℕ} (v : BinCoord d g i) :
    Finset (BinCoord d g i) := Finset.univ.filter (AreNeighborBins v)

@[simp, grind =]
theorem mem_neighborFinset_iff {d : ℕ} {g : ℕ → ℕ} {i : ℕ} {v u : BinCoord d g i} :
    u ∈ neighborFinset v ↔ AreNeighborBins v u := by simp [neighborFinset]

theorem self_mem_neighborFinset {d : ℕ} {g : ℕ → ℕ} {i : ℕ} (v : BinCoord d g i) :
    v ∈ neighborFinset v := mem_neighborFinset_iff.mpr (areNeighborBins_refl v)

theorem nonempty_neighborFinset {d : ℕ} {g : ℕ → ℕ} {i : ℕ} (v : BinCoord d g i) :
    (neighborFinset v).Nonempty := ⟨v, self_mem_neighborFinset v⟩

theorem card_neighborFinset_le {d : ℕ} {g : ℕ → ℕ} {i : ℕ} (v : BinCoord d g i) :
    (neighborFinset v).card ≤ 3 ^ d := by
  let enc : {u : BinCoord d g i // u ∈ neighborFinset v} → (Fin d → Fin 3) :=
    fun u j ↦ ⟨(u.1 j).val + 1 - (v j).val, by have := (mem_neighborFinset_iff.mp u.2) j; omega⟩
  have henc_inj : Function.Injective enc := by
    intro u₁ u₂ heq; ext j
    have h₁ := (mem_neighborFinset_iff.mp u₁.2) j
    have h₂ := (mem_neighborFinset_iff.mp u₂.2) j
    have hj : (enc u₁ j).val = (enc u₂ j).val := congrArg Fin.val (congrFun heq j)
    dsimp [enc] at hj; omega
  have hcard := Fintype.card_le_of_injective enc henc_inj
  rw [Fintype.card_coe] at hcard; simpa using hcard

theorem AreNeighborBins.parentCoord {d : ℕ} {g : ℕ → ℕ} {i : ℕ}
    {v u : BinCoord d g (i + 1)} (h : AreNeighborBins v u) :
    AreNeighborBins (Papers.arxiv_2511_03708.parentCoord d g i v)
      (Papers.arxiv_2511_03708.parentCoord d g i u) := by
  intro j; have hj := h j
  have hlt : (v j).val < gridSideCount g i * g i := by simpa [gridSideCount_succ] using (v j).isLt
  have hgi : 1 ≤ g i := by by_contra h0; simp [show g i = 0 by omega] at hlt
  simp only [val_parentCoord_apply]
  exact ⟨(Nat.div_le_div_right (by omega : (v j).val ≤ (u j).val + g i)).trans_eq
      (Nat.add_div_right _ hgi),
    (Nat.div_le_div_right (by omega : (u j).val ≤ (v j).val + g i)).trans_eq
      (Nat.add_div_right _ hgi)⟩

theorem AreNeighborBins.ancestorCoord {d : ℕ} {g : ℕ → ℕ} {j i : ℕ} (hji : j ≤ i)
    {v u : BinCoord d g i} (h : AreNeighborBins v u) :
    AreNeighborBins (Papers.arxiv_2511_03708.ancestorCoord d g hji v)
      (Papers.arxiv_2511_03708.ancestorCoord d g hji u) := by
  induction i with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hji; simpa using h
  | succ m ih =>
    by_cases hjm : j = m + 1
    · subst hjm; simpa using h
    · have hle : j ≤ m := by omega
      rw [ancestorCoord_step d g hle v, ancestorCoord_step d g hle u]
      exact ih hle h.parentCoord

theorem norm_sub_le_two_mul_binWidth_of_areNeighborBins {d : ℕ} {g : ℕ → ℕ} {i : ℕ}
    {v u : BinCoord d g i} (h : AreNeighborBins v u) {x y : Fin d → ℝ}
    (hx : x ∈ binCell d g i v) (hy : y ∈ binCell d g i u) :
    ‖x - y‖ ≤ 2 * binWidth g i := by
  have hone : ∀ {a b : BinCoord d g i} {p q : Fin d → ℝ},
      AreNeighborBins a b → p ∈ binCell d g i a → q ∈ binCell d g i b →
      ∀ j : Fin d, p j - q j ≤ 2 * binWidth g i := by
    intro a b p q hab hp hq j
    have hpj := mem_Icc_endpoints_of_mem_coordInterval (mem_binCell_iff.mp hp j)
    have hqj := mem_Icc_endpoints_of_mem_coordInterval (mem_binCell_iff.mp hq j)
    have habj : ((a j).val : ℝ) + 1 ≤ ((b j).val : ℝ) + 2 := by
      exact_mod_cast Nat.add_le_add_right (hab j).1 1
    have hdiv := div_le_div_of_nonneg_right habj (Nat.cast_nonneg (gridSideCount g i))
    have hring : (((b j).val : ℝ) + 2) / (gridSideCount g i : ℝ) -
        ((b j).val : ℝ) / (gridSideCount g i : ℝ) = 2 * binWidth g i := by
      rw [binWidth_def]; ring
    linarith
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (binWidth_nonneg g i))]
  intro j; rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hone (areNeighborBins_symm h) hy hx j], hone h hx hy j⟩

theorem abs_sub_le_of_isHolderSmooth_of_areNeighborBins {d : ℕ} {g : ℕ → ℕ} {i : ℕ}
    {v u : BinCoord d g i} (h : AreNeighborBins v u) {f : Bool → (Fin d → ℝ) → ℝ} {β L : ℝ}
    (hf : IsHolderSmooth f β L) (k : Bool) {x y : Fin d → ℝ}
    (hx : x ∈ binCell d g i v) (hy : y ∈ binCell d g i u) :
    |f k x - f k y| ≤ 2 * L * (d : ℝ) ^ (β / 2) * (binWidth g i) ^ β :=
  abs_sub_le_of_isHolderSmooth_of_norm_le hf one_le_two (binWidth_nonneg g i) k
    (binCell_subset_unitCube d g i v hx) (binCell_subset_unitCube d g i u hy)
    (norm_sub_le_two_mul_binWidth_of_areNeighborBins h hx hy)

/-- **Bounded-density dense-neighbor theorem**: every depth-`i` bin with positive `P_X`-mass
admits a `3^d`-neighbor of mass at least `(cLow / 3 ^ d) * (binWidth g i) ^ d`. -/
theorem exists_areNeighborBins_measureReal_ge {d : ℕ} {P_X : Measure (Fin d → ℝ)}
    [IsFiniteMeasure P_X] {cLow cHigh : ℝ} (hbdd : HasBoundedDensity P_X cLow cHigh)
    (hsupp : P_X (unitCube d)ᶜ = 0) {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) {i : ℕ}
    {v : BinCoord d g i} (hpos : 0 < P_X.real (binCell d g i v)) :
    ∃ u : BinCoord d g i, AreNeighborBins v u ∧
      (cLow / (3 : ℝ) ^ d) * (binWidth g i) ^ d ≤ P_X.real (binCell d g i u) := by
  rw [hasBoundedDensity_def] at hbdd; rcases hbdd with ⟨hcLow, _, hball⟩
  have hne_zero : P_X (binCell d g i v) ≠ 0 := by
    intro h0; rw [measureReal_def, h0] at hpos; simp at hpos
  have hex_supp : ∃ x₀ ∈ binCell d g i v, x₀ ∈ P_X.support := by
    by_contra hnone; push Not at hnone
    exact hne_zero (measure_mono_null
      (show binCell d g i v ⊆ P_X.supportᶜ from fun x hx hxs ↦ hnone x hx hxs)
      Measure.measure_compl_support)
  rcases hex_supp with ⟨x₀, hx₀_cell, hx₀_supp⟩
  set r := binWidth g i
  have hr_mem : r ∈ Set.Ioc (0 : ℝ) 1 := binWidth_mem_Ioc hg i
  have hball_low : cLow * r ^ d ≤ P_X.real (Metric.closedBall x₀ r) :=
    (hball x₀ hx₀_supp r hr_mem).1
  have hball_inter : P_X.real (Metric.closedBall x₀ r) =
      P_X.real (Metric.closedBall x₀ r ∩ unitCube d) := by
    rw [measureReal_def, measureReal_def]; congr 1
    refine MeasureTheory.measure_congr ?_
    filter_upwards [ae_iff.mpr hsupp] with x hx; simp [Set.mem_inter_iff, hx]
  have hsep : ∀ {a b : Fin (gridSideCount g i)} {s t : ℝ},
      s ∈ coordInterval (gridSideCount g i) a → t ∈ coordInterval (gridSideCount g i) b →
      |t - s| ≤ r → a.val ≤ b.val + 1 := by
    intro a b s t hs ht hst; by_contra hgt
    have hN_pos : (0 : ℝ) < gridSideCount g i := Nat.cast_pos.mpr (gridSideCount_pos hg i)
    have h2 : b.val + 2 ≤ a.val := by omega
    have hb_lt : b.val + 1 ≠ gridSideCount g i := by have := a.isLt; omega
    rw [coordInterval_def, ite_eq_right_iff.mpr fun h ↦ absurd h hb_lt] at ht
    have hs_l := (mem_Icc_endpoints_of_mem_coordInterval hs).1
    have hgap : ((b.val : ℝ) + 2) / (gridSideCount g i : ℝ) ≤ s :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) hN_pos.le) hs_l
    have hr_eq : r = ((b.val : ℝ) + 2) / (gridSideCount g i : ℝ) -
        ((b.val : ℝ) + 1) / (gridSideCount g i : ℝ) := by
      rw [show r = (gridSideCount g i : ℝ)⁻¹ by rfl]; ring
    linarith [(abs_le.mp hst).1, ht.2]
  have hcover : Metric.closedBall x₀ r ∩ unitCube d ⊆
      ⋃ u ∈ neighborFinset v, binCell d g i u := by
    intro x ⟨hxB, hxC⟩
    have hxu := mem_binCell_locateBin hg i hxC
    refine Set.mem_biUnion (mem_neighborFinset_iff.mpr fun j ↦ ?_) hxu
    have hnorm : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxB
    have hdist : |x j - x₀ j| ≤ r := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x - x₀) j).trans hnorm
    exact ⟨hsep (mem_binCell_iff.mp hx₀_cell j) (mem_binCell_iff.mp hxu j) hdist,
      hsep (mem_binCell_iff.mp hxu j) (mem_binCell_iff.mp hx₀_cell j)
        (abs_sub_comm (x j) (x₀ j) ▸ hdist)⟩
  have hsum_ge : cLow * r ^ d ≤ ∑ u ∈ neighborFinset v, P_X.real (binCell d g i u) :=
    hball_low.trans ((hball_inter.trans_le (measureReal_mono hcover (measure_ne_top _ _))).trans
      (measureReal_biUnion_finset_le (neighborFinset v) (binCell d g i)))
  by_contra hno; push Not at hno
  have hlt_sum : ∑ u ∈ neighborFinset v, P_X.real (binCell d g i u) <
      ((neighborFinset v).card : ℝ) * ((cLow / (3 : ℝ) ^ d) * r ^ d) := by
    simpa using Finset.sum_lt_sum_of_nonempty (nonempty_neighborFinset v)
      fun u hu ↦ hno u (mem_neighborFinset_iff.mp hu)
  have hcard : ((neighborFinset v).card : ℝ) ≤ (3 : ℝ) ^ d := by
    exact_mod_cast card_neighborFinset_le v
  have hr_pos : 0 < (cLow / (3 : ℝ) ^ d) * r ^ d := by have := hr_mem.1; positivity
  have hle_rhs : ((neighborFinset v).card : ℝ) * ((cLow / (3 : ℝ) ^ d) * r ^ d) ≤ cLow * r ^ d := by
    calc ((neighborFinset v).card : ℝ) * ((cLow / (3 : ℝ) ^ d) * r ^ d)
        ≤ (3 : ℝ) ^ d * ((cLow / (3 : ℝ) ^ d) * r ^ d) :=
          mul_le_mul_of_nonneg_right hcard hr_pos.le
      _ = cLow * r ^ d := by field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]
  linarith

theorem sum_two_mul_binWidth_Icc_le {g : ℕ → ℕ} :
    ∀ {r i : ℕ}, r ≤ i → (∀ l, r ≤ l → l < i → 2 ≤ g l) →
      ∑ s ∈ Finset.Icc r i, 2 * binWidth g s ≤ 4 * binWidth g r := by
  intro r i hri hg2; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hri
  induction k generalizing r with
  | zero => have := binWidth_nonneg g r; simp; linarith
  | succ k ih =>
    have hsplit : Finset.Icc r (r + (k + 1)) = insert r (Finset.Icc (r + 1) (r + 1 + k)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hih := ih (Nat.le_add_right (r + 1) k) fun l hl1 hl2 ↦ hg2 l (by omega) (by omega)
    have hgr : (2 : ℝ) ≤ g r := by exact_mod_cast hg2 r le_rfl (by omega)
    have hw_succ : binWidth g (r + 1) ≤ binWidth g r / 2 := by
      rw [binWidth_succ, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ zero_lt_two hgr) (binWidth_nonneg g r)
    linarith

end CovariatePartition

end Papers.arxiv_2511_03708
