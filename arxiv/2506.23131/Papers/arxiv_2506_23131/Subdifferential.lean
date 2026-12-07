module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Shao, Chuan Yang, Xinyang Ye,
   "Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and
   Dinkelbach Iteration", arXiv:2506.23131v1, https://arxiv.org/abs/2506.23131v1, DOI:
   https://doi.org/10.1137/25m1772393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2506_23131.Objectives
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Convexity and Subdifferentials of Edge-Sum and Net-Imbalance Functionals

Euclidean subdifferentials, convexity and Euler subgradient formulas for the continuous conductance
functionals `edgeSumAbs`, `absNetImbalance`, `weightedMedianDev`, and `dinkelbachQ`, and exact
coordinate-interval characterizations of `∂I^+(x)` and `∂J(x)` for Sihong Shao, Chuan Yang, and
Xinyang Ye, *Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and
Dinkelbach Iteration* (`arXiv:2506.23131v1`, `article.tex`),
developed in `namespace Papers.arxiv_2506_23131` on top of
`TauCeti.Analysis.Convex.Subdifferential` and `Papers.arxiv_2506_23131.Objectives`.

## Main declarations

- **Scalar sign conventions and Euclidean subdifferentials**: `posSign`, `mul_le_abs_mul_abs`,
  `setSgn`, `mem_setSgn_iff`, `vecSubdiff`, `mem_vecSubdiff_iff`, `convex_vecSubdiff`,
  `isClosed_vecSubdiff`, `add_mem_vecSubdiff`, `smul_mem_vecSubdiff`, `div_const_mem_vecSubdiff`,
  `mem_vecSubdiff_of_homog_iff`.
- **Convexity and Euler subgradient formulas**: `convexOn_edgeSumAbs`, `convexOn_absNetImbalance`,
  `convexOn_weightedMedianDev`, `convexOn_dinkelbachQ`, `mem_vecSubdiff_edgeSumAbs_iff_homog`,
  `mem_vecSubdiff_absNetImbalance_iff_homog`, `mem_vecSubdiff_weightedMedianDev_iff_homog`,
  `mem_vecSubdiff_dinkelbachQ_iff_homog`, `dinkelbachQ_dotProduct_eq`,
  `dotProduct_le_dinkelbachQ`, `mem_vecSubdiff_dinkelbachQ_of_components`.
- **Subdifferential of `edgeSumAbs`**: `symWeight`, `edgeSumAbs_eq_half_sum_symWeight`,
  `negEqNeighbors`, `edgeSubgradQ`, `edgeSubgradP`, `edgeSubgradP_eq_sum_ne_zero`,
  `mem_vecSubdiff_edgeSumAbs_of_symm_signs`, `apply_mem_Icc_of_mem_vecSubdiff_edgeSumAbs`,
  `image_apply_vecSubdiff_edgeSumAbs`.
- **Subdifferential of `absNetImbalance`**: `imbalanceSubgradL`,
  `mem_vecSubdiff_absNetImbalance_iff`, `image_apply_vecSubdiff_absNetImbalance`.
- **Non-vacuity witnesses**: `image_apply_vecSubdiff_edgeSumAbs_directedPath3`,
  `image_apply_vecSubdiff_absNetImbalance_directedPath3`.

## Source correspondence

- `article.tex`:
  - Section 3: Sections 1–2 below.
  - Section 3.1, scalar signs (`\sgn` in `\label{lem:realation rsL and decrease}`, `\sign` at
    line 757): Section 1 below.
  - Section 3.1, characterization of `∂I^+(x)` (`\label{eq:p}`, lines 747–761,
    modeling undirected incident arc weights via `symWeight W i j = W i j + W j i`): Section 3.
  - Section 3.1, characterization of `∂J(x)` (lines 770–778): Section 4 below.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2506_23131

/-! ### 1. Scalar sign conventions and Euclidean subdifferentials -/

section SignsAndSubdiff

/-- Upper-continuous scalar sign taking value `1` on `[0, ∞)` and `-1` on `(-∞, 0)`. -/
noncomputable def posSign (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

theorem posSign_def (t : ℝ) : posSign t = if 0 ≤ t then 1 else -1 := by rfl
theorem posSign_of_nonneg {t : ℝ} (ht : 0 ≤ t) : posSign t = 1 := by simp [posSign_def, ht]
theorem posSign_of_pos {t : ℝ} (ht : 0 < t) : posSign t = 1 := posSign_of_nonneg ht.le
theorem posSign_of_neg {t : ℝ} (ht : t < 0) : posSign t = -1 := by
  simp [posSign_def, not_le.mpr ht]
@[simp, grind =] theorem posSign_zero : posSign 0 = 1 := posSign_of_nonneg le_rfl

/-- `posSign t` always equals either `1` or `-1`. -/
theorem posSign_eq_one_or_neg_one (t : ℝ) : posSign t = 1 ∨ posSign t = -1 := by
  by_cases ht : 0 ≤ t
  · exact Or.inl (posSign_of_nonneg ht)
  · exact Or.inr (posSign_of_neg (not_le.mp ht))

@[simp, grind =] theorem abs_posSign (t : ℝ) : |posSign t| = 1 := by
  rcases posSign_eq_one_or_neg_one t with h | h <;> simp [h]

@[simp, grind =] theorem posSign_mul_self (t : ℝ) : posSign t * t = |t| := by
  rcases le_or_gt 0 t with ht | ht
  · rw [posSign_of_nonneg ht, one_mul, abs_of_nonneg ht]
  · rw [posSign_of_neg ht, neg_one_mul, abs_of_neg ht]

@[simp, grind =] theorem mul_posSign_self (t : ℝ) : t * posSign t = |t| := by
  rw [mul_comm, posSign_mul_self]

/-- Scalar product bound `a * b ≤ |a| * |b|` for real numbers. -/
theorem mul_le_abs_mul_abs (a b : ℝ) : a * b ≤ |a| * |b| :=
  (le_abs_self (a * b)).trans_eq (abs_mul a b)

/-- Set-valued subdifferential sign of `t ↦ |t|`, equal to `{1}` for `0 < t`, `{-1}` for `t < 0`,
and `Set.Icc (-1) 1` at `t = 0`. -/
noncomputable def setSgn (t : ℝ) : Set ℝ :=
  if 0 < t then {1} else if t < 0 then {-1} else Set.Icc (-1) 1

theorem setSgn_def (t : ℝ) :
    setSgn t = if 0 < t then {1} else if t < 0 then {-1} else Set.Icc (-1) 1 := by rfl
theorem setSgn_of_pos {t : ℝ} (ht : 0 < t) : setSgn t = {1} := by simp [setSgn_def, ht]
theorem setSgn_of_neg {t : ℝ} (ht : t < 0) : setSgn t = {-1} := by
  simp [setSgn_def, not_lt.mpr ht.le, ht]
@[simp, grind =] theorem setSgn_zero : setSgn 0 = Set.Icc (-1) 1 := by simp [setSgn_def]

/-- `posSign t` is always a canonical selection of `setSgn t`. -/
theorem posSign_mem_setSgn (t : ℝ) : posSign t ∈ setSgn t := by
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · rw [setSgn_of_pos ht, posSign_of_pos ht]; exact rfl
  · rw [setSgn_zero, posSign_zero]; exact ⟨by norm_num, by norm_num⟩
  · rw [setSgn_of_neg ht, posSign_of_neg ht]; exact rfl

/-- Algebraic characterization of `setSgn t`: `u ∈ setSgn t` iff `u ∈ Set.Icc (-1) 1` and
`u * t = |t|`. -/
theorem mem_setSgn_iff {u t : ℝ} : u ∈ setSgn t ↔ u ∈ Set.Icc (-1) 1 ∧ u * t = |t| := by
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · rw [setSgn_of_pos ht, abs_of_pos ht, Set.mem_singleton_iff]
    refine ⟨fun hu ↦ ⟨by norm_num [hu], by simp [hu]⟩, fun ⟨_, hmul⟩ ↦ ?_⟩
    exact mul_right_cancel₀ ht.ne' (hmul.trans (one_mul t).symm)
  · simp
  · rw [setSgn_of_neg ht, abs_of_neg ht, Set.mem_singleton_iff]
    refine ⟨fun hu ↦ ⟨by norm_num [hu], by simp [hu]⟩, fun ⟨_, hmul⟩ ↦ ?_⟩
    exact mul_right_cancel₀ ht.ne (hmul.trans (neg_one_mul t).symm)

theorem abs_le_one_of_mem_setSgn {u t : ℝ} (hu : u ∈ setSgn t) : |u| ≤ 1 :=
  abs_le.mpr (mem_setSgn_iff.mp hu).1

theorem mul_eq_abs_of_mem_setSgn {u t : ℝ} (hu : u ∈ setSgn t) : u * t = |t| :=
  (mem_setSgn_iff.mp hu).2

private lemma exists_abs_le_one_mul_eq {r B : ℝ} (hB : 0 ≤ B) (hr : |r| ≤ B) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧ θ * B = r := by
  by_cases hB0 : B = 0
  · subst hB0
    have hr0 : r = 0 := abs_eq_zero.mp (le_antisymm hr (abs_nonneg r))
    exact ⟨0, by norm_num, by simp [hr0]⟩
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    refine ⟨r / B, ?_, div_mul_cancel₀ r hB0⟩
    rw [abs_div, abs_of_pos hB_pos, div_le_one hB_pos]
    exact hr

end SignsAndSubdiff

section VecSubdiff
variable {V : Type*} [Fintype V]

/-- Euclidean subdifferential `∂f(x)` of `f : (V → ℝ) → ℝ` at `x : V → ℝ` with respect to the
standard dot-product pairing `dotProductBilin ℝ ℝ`. -/
def vecSubdiff (f : (V → ℝ) → ℝ) (x : V → ℝ) : Set (V → ℝ) :=
  TauCeti.subdifferential (dotProductBilin ℝ ℝ) (fun z ↦ (f z : EReal)) x

theorem vecSubdiff_def (f : (V → ℝ) → ℝ) (x : V → ℝ) :
    vecSubdiff f x = TauCeti.subdifferential (dotProductBilin ℝ ℝ) (fun z ↦ (f z : EReal)) x := by
  rfl

/-- Subgradient inequality characterization `s ∈ vecSubdiff f x ↔ ∀ y, f x + (y - x) ⬝ᵥ s ≤ f y`. -/
theorem mem_vecSubdiff_iff {f : (V → ℝ) → ℝ} {x s : V → ℝ} :
    s ∈ vecSubdiff f x ↔ ∀ y, f x + (y - x) ⬝ᵥ s ≤ f y := by
  rw [vecSubdiff_def, TauCeti.mem_subdifferential_coe_iff]; rfl

/-- The Euclidean subdifferential `vecSubdiff f x` is always a convex set. -/
theorem convex_vecSubdiff (f : (V → ℝ) → ℝ) (x : V → ℝ) : Convex ℝ (vecSubdiff f x) := by
  rw [vecSubdiff_def]
  exact TauCeti.convex_subdifferential (dotProductBilin ℝ ℝ) _ x

/-- The Euclidean subdifferential `vecSubdiff f x` is closed in the product topology on `V → ℝ`. -/
theorem isClosed_vecSubdiff (f : (V → ℝ) → ℝ) (x : V → ℝ) : IsClosed (vecSubdiff f x) := by
  rw [vecSubdiff_def]
  exact TauCeti.isClosed_subdifferential (dotProductBilin ℝ ℝ)
    (fun z ↦ by change Continuous fun y : V → ℝ ↦ ∑ i, z i * y i; fun_prop) _ x

/-- Sum inclusion `sf + sg ∈ vecSubdiff (f + g) x` for subgradients `sf ∈ vecSubdiff f x` and
`sg ∈ vecSubdiff g x`. -/
theorem add_mem_vecSubdiff {f g : (V → ℝ) → ℝ} {x sf sg : V → ℝ}
    (hf : sf ∈ vecSubdiff f x) (hg : sg ∈ vecSubdiff g x) :
    sf + sg ∈ vecSubdiff (fun z ↦ f z + g z) x := by
  rw [mem_vecSubdiff_iff] at hf hg ⊢
  intro y
  have hd : (y - x) ⬝ᵥ (sf + sg) = (y - x) ⬝ᵥ sf + (y - x) ⬝ᵥ sg := dotProduct_add _ _ _
  linarith [hf y, hg y]

/-- Nonnegative scalar multiple inclusion `c • s ∈ vecSubdiff (c * f ·) x` for `0 ≤ c`. -/
theorem smul_mem_vecSubdiff {f : (V → ℝ) → ℝ} {c : ℝ} (hc : 0 ≤ c) {x s : V → ℝ}
    (hs : s ∈ vecSubdiff f x) : c • s ∈ vecSubdiff (fun z ↦ c * f z) x := by
  rw [mem_vecSubdiff_iff] at hs ⊢
  intro y
  have hd : (y - x) ⬝ᵥ (c • s) = c * ((y - x) ⬝ᵥ s) := by
    rw [dotProduct_smul, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left (hs y) hc
  linarith

/-- Nonnegative constant division inclusion `(s · / c) ∈ vecSubdiff (f · / c) x` for `0 ≤ c`. -/
theorem div_const_mem_vecSubdiff {f : (V → ℝ) → ℝ} {c : ℝ} (hc : 0 ≤ c) {x s : V → ℝ}
    (hs : s ∈ vecSubdiff f x) :
    (fun i ↦ s i / c) ∈ vecSubdiff (fun z ↦ f z / c) x := by
  have h := smul_mem_vecSubdiff (inv_nonneg.mpr hc) hs
  convert h using 2 <;> simp [div_eq_inv_mul]

/-- Euler's subgradient characterization for positively `1`-homogeneous functions: when `f 0 = 0`
and `f (t • y) = t * f y` for all `0 ≤ t`, `s ∈ vecSubdiff f x` iff `x ⬝ᵥ s = f x` and
`∀ y, y ⬝ᵥ s ≤ f y`. -/
theorem mem_vecSubdiff_of_homog_iff {f : (V → ℝ) → ℝ} (hf0 : f 0 = 0)
    (hhom : ∀ {t : ℝ}, 0 ≤ t → ∀ y, f (t • y) = t * f y) {x s : V → ℝ} :
    s ∈ vecSubdiff f x ↔ x ⬝ᵥ s = f x ∧ ∀ y, y ⬝ᵥ s ≤ f y := by
  rw [mem_vecSubdiff_iff]
  refine ⟨fun hs ↦ ?_, fun ⟨hx, hle⟩ y ↦ ?_⟩
  · have h0 := hs 0
    rw [hf0, zero_sub, neg_dotProduct] at h0
    have h2 := hs ((2 : ℝ) • x)
    have hsub : (2 : ℝ) • x - x = x := by rw [two_smul, add_sub_cancel_left]
    rw [hhom zero_le_two x, hsub] at h2
    have hxeq : x ⬝ᵥ s = f x := by linarith
    refine ⟨hxeq, fun y ↦ ?_⟩
    have hy := hs y
    rw [sub_dotProduct, hxeq] at hy
    linarith
  · rw [sub_dotProduct, hx]
    linarith [hle y]

end VecSubdiff

/-! ### 2. Convexity and subgradient properties of objective functionals -/

section ObjectiveConvexity
variable {V : Type*} [Fintype V]

/-- For a nonnegative weight matrix `W`, `edgeSumAbs W` is convex on `Set.univ`. -/
theorem convexOn_edgeSumAbs {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) :
    ConvexOn ℝ Set.univ (edgeSumAbs W) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, edgeSumAbs_def, edgeSumAbs_def, edgeSumAbs_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcomb : (a • x + b • y) i + (a • x + b • y) j = a * (x i + x j) + b * (y i + y j) := by
    simp [Pi.add_apply, Pi.smul_apply]; ring
  have habs : |(a • x + b • y) i + (a • x + b • y) j| ≤ a * |x i + x j| + b * |y i + y j| := by
    rw [hcomb]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (mul_le_mul_of_nonneg_left habs (hW.apply_nonneg i j)).trans_eq (by ring)

/-- `absNetImbalance W` is convex on `Set.univ` for every matrix `W`. -/
theorem convexOn_absNetImbalance (W : Matrix V V ℝ) :
    ConvexOn ℝ Set.univ (absNetImbalance W) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  have hlin : netImbalance W (a • x + b • y) = a * netImbalance W x + b * netImbalance W y := by
    rw [netImbalance_def, netImbalance_def, netImbalance_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Pi.add_apply, Pi.smul_apply]; ring
  rw [absNetImbalance_def, absNetImbalance_def, absNetImbalance_def, hlin]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul, smul_eq_mul]

/-- For a nonnegative weight matrix `W`, `weightedMedianDev W` is convex on `Set.univ`. -/
theorem convexOn_weightedMedianDev {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) :
    ConvexOn ℝ Set.univ (weightedMedianDev W) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  obtain ⟨cx, _, hcx⟩ := exists_eq_weightedMedianDev hW x
  obtain ⟨cy, _, hcy⟩ := exists_eq_weightedMedianDev hW y
  rw [smul_eq_mul, smul_eq_mul, ← hcx, ← hcy]
  refine (weightedMedianDev_le hW (a • x + b • y) (a * cx + b * cy)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcomb : (a • x + b • y) i - (a * cx + b * cy) = a * (x i - cx) + b * (y i - cy) := by
    simp [Pi.add_apply, Pi.smul_apply]; ring
  have habs : |(a • x + b • y) i - (a * cx + b * cy)| ≤ a * |x i - cx| + b * |y i - cy| := by
    rw [hcomb]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (mul_le_mul_of_nonneg_left habs (totalDegree_nonneg hW i)).trans_eq (by ring)

/-- For a nonnegative weight matrix `W` and `0 ≤ r`, `dinkelbachQ W r` is convex on `Set.univ`. -/
theorem convexOn_dinkelbachQ {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) {r : ℝ}
    (hr : 0 ≤ r) : ConvexOn ℝ Set.univ (dinkelbachQ W r) := by
  have hnum : ConvexOn ℝ Set.univ
      (fun x ↦ edgeSumAbs W x + absNetImbalance W x + 2 * r * weightedMedianDev W x) := by
    have h12 := (convexOn_edgeSumAbs hW).add (convexOn_absNetImbalance W)
    have h3 := (convexOn_weightedMedianDev hW).smul (mul_nonneg zero_le_two hr)
    convert h12.add h3 using 1
  have hdiv := hnum.smul (inv_nonneg.mpr (digraphVol_nonneg hW Finset.univ))
  convert hdiv using 1
  ext x; rw [dinkelbachQ_def, smul_eq_mul, div_eq_inv_mul]

/-- Positively `1`-homogeneous Euler characterization of `vecSubdiff (edgeSumAbs W) x`. -/
theorem mem_vecSubdiff_edgeSumAbs_iff_homog (W : Matrix V V ℝ) (x s : V → ℝ) :
    s ∈ vecSubdiff (edgeSumAbs W) x ↔
      x ⬝ᵥ s = edgeSumAbs W x ∧ ∀ y, y ⬝ᵥ s ≤ edgeSumAbs W y :=
  mem_vecSubdiff_of_homog_iff (edgeSumAbs_zero W) (fun ht ↦ edgeSumAbs_smul_of_nonneg W ht)

/-- Positively `1`-homogeneous Euler characterization of `vecSubdiff (absNetImbalance W) x`. -/
theorem mem_vecSubdiff_absNetImbalance_iff_homog (W : Matrix V V ℝ) (x s : V → ℝ) :
    s ∈ vecSubdiff (absNetImbalance W) x ↔
      x ⬝ᵥ s = absNetImbalance W x ∧ ∀ y, y ⬝ᵥ s ≤ absNetImbalance W y :=
  mem_vecSubdiff_of_homog_iff (absNetImbalance_zero W)
    (fun ht ↦ absNetImbalance_smul_of_nonneg W ht)

/-- Positively `1`-homogeneous Euler characterization of `vecSubdiff (weightedMedianDev W) x`. -/
theorem mem_vecSubdiff_weightedMedianDev_iff_homog (W : Matrix V V ℝ) (x s : V → ℝ) :
    s ∈ vecSubdiff (weightedMedianDev W) x ↔
      x ⬝ᵥ s = weightedMedianDev W x ∧ ∀ y, y ⬝ᵥ s ≤ weightedMedianDev W y :=
  mem_vecSubdiff_of_homog_iff (weightedMedianDev_zero W)
    (fun ht ↦ weightedMedianDev_smul_of_nonneg W ht)

/-- Positively `1`-homogeneous Euler characterization of `vecSubdiff (dinkelbachQ W r) x`. -/
theorem mem_vecSubdiff_dinkelbachQ_iff_homog (W : Matrix V V ℝ) (r : ℝ) (x s : V → ℝ) :
    s ∈ vecSubdiff (dinkelbachQ W r) x ↔
      x ⬝ᵥ s = dinkelbachQ W r x ∧ ∀ y, y ⬝ᵥ s ≤ dinkelbachQ W r y :=
  mem_vecSubdiff_of_homog_iff (dinkelbachQ_zero W r)
    (fun ht ↦ dinkelbachQ_smul_of_nonneg W r ht)

/-- Every subgradient `s ∈ vecSubdiff (dinkelbachQ W r) x` satisfies
`x ⬝ᵥ s = dinkelbachQ W r x`. -/
theorem dinkelbachQ_dotProduct_eq {W : Matrix V V ℝ} {r : ℝ} {x s : V → ℝ}
    (hs : s ∈ vecSubdiff (dinkelbachQ W r) x) : x ⬝ᵥ s = dinkelbachQ W r x :=
  ((mem_vecSubdiff_dinkelbachQ_iff_homog W r x s).mp hs).1

/-- Linear minorant inequality `y ⬝ᵥ s ≤ dinkelbachQ W r y` for any subgradient
`s ∈ vecSubdiff (dinkelbachQ W r) x`. -/
theorem dotProduct_le_dinkelbachQ {W : Matrix V V ℝ} {r : ℝ} {x s : V → ℝ}
    (hs : s ∈ vecSubdiff (dinkelbachQ W r) x) (y : V → ℝ) : y ⬝ᵥ s ≤ dinkelbachQ W r y :=
  ((mem_vecSubdiff_dinkelbachQ_iff_homog W r x s).mp hs).2 y

/-- Subgradient combination rule: combining `u ∈ vecSubdiff (edgeSumAbs W) x`,
`y ∈ vecSubdiff (absNetImbalance W) x`, and `v ∈ vecSubdiff (weightedMedianDev W) x` yields a
subgradient of `dinkelbachQ W r` at `x` when `0 ≤ r` and `0 ≤ digraphVol W Finset.univ`. -/
theorem mem_vecSubdiff_dinkelbachQ_of_components {W : Matrix V V ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hvol : 0 ≤ digraphVol W Finset.univ) {x u y v : V → ℝ}
    (hu : u ∈ vecSubdiff (edgeSumAbs W) x) (hy : y ∈ vecSubdiff (absNetImbalance W) x)
    (hv : v ∈ vecSubdiff (weightedMedianDev W) x) :
    (fun i ↦ (u i + y i + 2 * r * v i) / digraphVol W Finset.univ) ∈
      vecSubdiff (dinkelbachQ W r) x := by
  have hsum := add_mem_vecSubdiff (add_mem_vecSubdiff hu hy)
    (smul_mem_vecSubdiff (mul_nonneg zero_le_two hr) hv)
  have hdiv := div_const_mem_vecSubdiff hvol hsum
  convert hdiv using 2
  ext z; exact dinkelbachQ_def W r z

end ObjectiveConvexity

/-! ### 3. Exact subdifferential characterization of `edgeSumAbs` -/

section EdgeSumAbsSubdiff

section SymWeight
variable {V : Type*}

/-- Symmetrized pair weight `W i j + W j i` between vertices `i` and `j`. -/
def symWeight (W : Matrix V V ℝ) (i j : V) : ℝ := W i j + W j i
theorem symWeight_def (W : Matrix V V ℝ) : symWeight W = fun i j ↦ W i j + W j i := by rfl
@[simp, grind =] theorem symWeight_apply (W : Matrix V V ℝ) (i j : V) :
    symWeight W i j = W i j + W j i := by rfl
theorem symWeight_comm (W : Matrix V V ℝ) (i j : V) : symWeight W i j = symWeight W j i := by
  simp only [symWeight_apply]; exact add_comm _ _
theorem symWeight_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (i j : V) :
    0 ≤ symWeight W i j := by
  rw [symWeight_apply]
  exact add_nonneg (hW.apply_nonneg i j) (hW.apply_nonneg j i)
theorem symWeight_diag_of_diag_zero {W : Matrix V V ℝ} (hloop : ∀ i, W i i = 0) (i : V) :
    symWeight W i i = 0 := by simp [hloop i]

end SymWeight

variable {V : Type*} [Fintype V]

/-- Symmetrized double-sum representation
`edgeSumAbs W x = (∑ i, ∑ j, symWeight W i j * |x i + x j|) / 2`. -/
theorem edgeSumAbs_eq_half_sum_symWeight (W : Matrix V V ℝ) (x : V → ℝ) :
    edgeSumAbs W x = (∑ i, ∑ j, symWeight W i j * |x i + x j|) / 2 := by
  have hswap : (∑ i, ∑ j, W j i * |x i + x j|) = edgeSumAbs W x := by
    rw [Finset.sum_comm, edgeSumAbs_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [add_comm (x j)]
  simp only [symWeight_apply, add_mul, Finset.sum_add_distrib, hswap, ← edgeSumAbs_def]
  ring

/-- Set of negative-equal neighbors `{j : V | symWeight W i j ≠ 0 ∧ x i + x j = 0}` of `i` at
`x`. -/
noncomputable def negEqNeighbors (W : Matrix V V ℝ) (x : V → ℝ) (i : V) : Finset V :=
  Finset.univ.filter fun j ↦ symWeight W i j ≠ 0 ∧ x i + x j = 0
theorem negEqNeighbors_def (W : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    negEqNeighbors W x i = Finset.univ.filter fun j ↦ symWeight W i j ≠ 0 ∧ x i + x j = 0 := by
  rfl
@[simp, grind =] theorem mem_negEqNeighbors_iff {W : Matrix V V ℝ} {x : V → ℝ} {i j : V} :
    j ∈ negEqNeighbors W x i ↔ symWeight W i j ≠ 0 ∧ x i + x j = 0 := by
  simp only [negEqNeighbors_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Symmetry of the negative-equal-neighbor relation between `i` and `j`. -/
theorem mem_negEqNeighbors_comm (W : Matrix V V ℝ) (x : V → ℝ) (i j : V) :
    j ∈ negEqNeighbors W x i ↔ i ∈ negEqNeighbors W x j := by
  simp only [mem_negEqNeighbors_iff, symWeight_comm W i j, add_comm (x i) (x j)]

/-- On a loopless matrix (`∀ i, W i i = 0`), no vertex belongs to its own `negEqNeighbors`. -/
theorem notMem_negEqNeighbors_self {W : Matrix V V ℝ} (hloop : ∀ i, W i i = 0) (x : V → ℝ)
    (i : V) : i ∉ negEqNeighbors W x i := by
  rw [mem_negEqNeighbors_iff, symWeight_diag_of_diag_zero hloop i]
  exact fun h ↦ h.1 rfl

/-- Half-width `q_i = ∑_{j ∈ negEqNeighbors W x i} symWeight W i j` of `(∂I^+(x))_i`. -/
noncomputable def edgeSubgradQ (W : Matrix V V ℝ) (x : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ negEqNeighbors W x i, symWeight W i j
theorem edgeSubgradQ_def (W : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    edgeSubgradQ W x i = ∑ j ∈ negEqNeighbors W x i, symWeight W i j := by rfl
theorem edgeSubgradQ_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (x : V → ℝ)
    (i : V) : 0 ≤ edgeSubgradQ W x i := by
  rw [edgeSubgradQ_def]
  exact Finset.sum_nonneg fun j _ ↦ symWeight_nonneg hW i j

/-- Indicator-sum formula
`edgeSubgradQ W x i = ∑ j, if x i + x j = 0 then symWeight W i j else 0`. -/
theorem edgeSubgradQ_eq_sum_ite (W : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    edgeSubgradQ W x i = ∑ j, if x i + x j = 0 then symWeight W i j else 0 := by
  rw [edgeSubgradQ_def, negEqNeighbors_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h1 h2 h2'
  · rfl
  · exfalso; exact h2 h1.2
  · exact (not_not.mp fun hne ↦ h1 ⟨hne, h2'⟩).symm
  · rfl

/-- Midpoint `p_i = (∑_j symWeight W i j * posSign (x_i + x_j)) - q_i` of `(∂I^+(x))_i`. -/
noncomputable def edgeSubgradP (W : Matrix V V ℝ) (x : V → ℝ) (i : V) : ℝ :=
  (∑ j, symWeight W i j * posSign (x i + x j)) - edgeSubgradQ W x i
theorem edgeSubgradP_def (W : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    edgeSubgradP W x i = (∑ j, symWeight W i j * posSign (x i + x j)) - edgeSubgradQ W x i := by
  rfl

/-- Off-zero formula `p_i = ∑_{j : x_i + x_j ≠ 0} symWeight W i j * posSign (x_i + x_j)`. -/
theorem edgeSubgradP_eq_sum_ne_zero (W : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    edgeSubgradP W x i =
      ∑ j, if x i + x j = 0 then 0 else symWeight W i j * posSign (x i + x j) := by
  rw [edgeSubgradP_def, edgeSubgradQ_eq_sum_ite, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h0 : x i + x j = 0 <;> simp [h0]

/-- Symmetric edge-sign subgradient construction: for a nonnegative weight matrix `W` and any
symmetric `η : V → V → ℝ` satisfying `η i j ∈ setSgn (x i + x j)` whenever `symWeight W i j ≠ 0`,
`fun i ↦ ∑ j, symWeight W i j * η i j` belongs to `vecSubdiff (edgeSumAbs W) x`. -/
theorem mem_vecSubdiff_edgeSumAbs_of_symm_signs {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    {x : V → ℝ} {η : V → V → ℝ} (hsym : ∀ i j, η i j = η j i)
    (hη : ∀ i j, symWeight W i j ≠ 0 → η i j ∈ setSgn (x i + x j)) :
    (fun i ↦ ∑ j, symWeight W i j * η i j) ∈ vecSubdiff (edgeSumAbs W) x := by
  have hdot : ∀ z : V → ℝ,
      2 * (z ⬝ᵥ fun i ↦ ∑ j, symWeight W i j * η i j) =
        ∑ i, ∑ j, symWeight W i j * (η i j * (z i + z j)) := fun z ↦ by
    have h1 : (z ⬝ᵥ fun i ↦ ∑ j, symWeight W i j * η i j) =
        ∑ i, ∑ j, symWeight W i j * (η i j * z i) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ i, ∑ j, symWeight W i j * (η i j * z i)) =
        ∑ i, ∑ j, symWeight W i j * (η i j * z j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [symWeight_comm W j i, hsym j i]
    calc
      2 * (z ⬝ᵥ fun i ↦ ∑ j, symWeight W i j * η i j)
          = (∑ i, ∑ j, symWeight W i j * (η i j * z i)) +
              ∑ i, ∑ j, symWeight W i j * (η i j * z j) := by rw [h1, ← h2, two_mul]
      _ = ∑ i, ∑ j, symWeight W i j * (η i j * (z i + z j)) := by
          simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
  rw [mem_vecSubdiff_edgeSumAbs_iff_homog]
  refine ⟨?_, fun y ↦ ?_⟩
  · have hx := hdot x
    have hrhs : (∑ i, ∑ j, symWeight W i j * (η i j * (x i + x j))) =
        ∑ i, ∑ j, symWeight W i j * |x i + x j| :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        by_cases hw : symWeight W i j = 0
        · rw [hw, zero_mul, zero_mul]
        · rw [mul_eq_abs_of_mem_setSgn (hη i j hw)]
    rw [hrhs] at hx
    linarith [edgeSumAbs_eq_half_sum_symWeight W x]
  · have hy := hdot y
    have hle : (∑ i, ∑ j, symWeight W i j * (η i j * (y i + y j))) ≤
        ∑ i, ∑ j, symWeight W i j * |y i + y j| :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        by_cases hw : symWeight W i j = 0
        · rw [hw, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (symWeight_nonneg hW i j)
          refine (mul_le_abs_mul_abs _ _).trans ?_
          exact (mul_le_mul_of_nonneg_right (abs_le_one_of_mem_setSgn (hη i j hw))
            (abs_nonneg _)).trans_eq (one_mul _)
    linarith [edgeSumAbs_eq_half_sum_symWeight W y]

/-- Convenience specialization of `mem_vecSubdiff_edgeSumAbs_of_symm_signs` when
`η i j ∈ setSgn (x i + x j)` holds for all `(i, j)`. -/
theorem mem_vecSubdiff_edgeSumAbs_of_forall_mem_setSgn {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {x : V → ℝ} {η : V → V → ℝ} (hsym : ∀ i j, η i j = η j i)
    (hη : ∀ i j, η i j ∈ setSgn (x i + x j)) :
    (fun i ↦ ∑ j, symWeight W i j * η i j) ∈ vecSubdiff (edgeSumAbs W) x :=
  mem_vecSubdiff_edgeSumAbs_of_symm_signs hW hsym fun i j _ ↦ hη i j

omit [Fintype V] in
private lemma exists_pos_step_lt_abs (s : Finset V) (g : V → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ j ∈ s, g j ≠ 0 → 2 * t < |g j| := by
  let sne := s.filter fun j ↦ g j ≠ 0
  by_cases hne : sne.Nonempty
  · let m := sne.inf' hne fun j ↦ |g j|
    have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun j hj ↦
      abs_pos.mpr (Finset.mem_filter.mp hj).2
    refine ⟨m / 3, by positivity, fun j hjs hj0 ↦ ?_⟩
    have hle : m ≤ |g j| := Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hjs, hj0⟩)
    linarith
  · refine ⟨1, zero_lt_one,
      fun j hjs hj0 ↦ False.elim (hne ⟨j, Finset.mem_filter.mpr ⟨hjs, hj0⟩⟩)⟩

private lemma abs_add_sub_abs_of_small {a δ t : ℝ} (hδ : |δ| = t) (hsmall : a ≠ 0 → t < |a|) :
    |a + δ| - |a| = if a = 0 then t else posSign a * δ := by
  rcases lt_trichotomy 0 a with ha | rfl | ha
  · have ht : |δ| < a := by
      have h1 := hsmall ha.ne'
      rw [abs_of_pos ha] at h1
      linarith
    simp only [ha.ne', ↓reduceIte, posSign_of_pos ha, one_mul, abs_of_pos ha,
      abs_of_pos (by linarith [(abs_lt.mp ht).1] : 0 < a + δ)]
    ring
  · simp [hδ]
  · have ht : |δ| < -a := by
      have h1 := hsmall ha.ne
      rw [abs_of_neg ha] at h1
      linarith
    simp only [ha.ne, ↓reduceIte, posSign_of_neg ha, neg_one_mul, abs_of_neg ha,
      abs_of_neg (by linarith [(abs_lt.mp ht).2] : a + δ < 0)]
    ring

/-- Coordinate bound for `vecSubdiff (edgeSumAbs W) x`: every `u ∈ vecSubdiff (edgeSumAbs W) x`
satisfies `u i ∈ Set.Icc (edgeSubgradP W x i - edgeSubgradQ W x i)
(edgeSubgradP W x i + edgeSubgradQ W x i)`. -/
theorem apply_mem_Icc_of_mem_vecSubdiff_edgeSumAbs {W : Matrix V V ℝ} {x u : V → ℝ}
    (hu : u ∈ vecSubdiff (edgeSumAbs W) x) (i : V) :
    u i ∈ Set.Icc (edgeSubgradP W x i - edgeSubgradQ W x i)
      (edgeSubgradP W x i + edgeSubgradQ W x i) := by
  classical
  obtain ⟨t, ht_pos, ht_lt⟩ := exists_pos_step_lt_abs Finset.univ (fun j ↦ x i + x j)
  have hpert : ∀ δ : ℝ, |δ| = t →
      δ * u i ≤ edgeSubgradP W x i * δ + edgeSubgradQ W x i * t := fun δ hδ ↦ by
    let y : V → ℝ := fun k ↦ if k = i then x i + δ else x k
    have hsub : y - x = fun k ↦ if k = i then δ else 0 := by
      ext k; dsimp only [y, Pi.sub_apply]
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
    have hdot : (y - x) ⬝ᵥ u = δ * u i := by
      rw [hsub, dotProduct]
      simp [ite_mul]
    have hdiff : edgeSumAbs W y - edgeSumAbs W x =
        edgeSubgradP W x i * δ + edgeSubgradQ W x i * t := by
      let term : V → ℝ := fun j ↦
        if x i + x j = 0 then symWeight W i j * t else symWeight W i j * posSign (x i + x j) * δ
      have hterm_diag : symWeight W i i * (|x i + x i + 2 * δ| - |x i + x i|) = 2 * term i := by
        have h2a : x i + x i + 2 * δ = 2 * (x i + δ) := by ring
        have h2b : x i + x i = 2 * x i := by ring
        have hsmall_i : x i ≠ 0 → t < |x i| := fun hxi ↦ by
          have hlt := ht_lt i (Finset.mem_univ i) fun h0 ↦ hxi (by linarith)
          have h2abs : |x i + x i| = 2 * |x i| := by
            rw [← two_mul, abs_mul, abs_of_nonneg zero_le_two]
          linarith
        have hsign : posSign (x i) = posSign (x i + x i) := by
          rcases le_or_gt 0 (x i) with h | h
          · rw [posSign_of_nonneg h, posSign_of_nonneg (by linarith)]
          · rw [posSign_of_neg h, posSign_of_neg (by linarith)]
        rw [h2a, h2b, abs_mul, abs_mul, abs_of_nonneg zero_le_two, ← mul_sub,
          abs_add_sub_abs_of_small hδ hsmall_i, hsign]
        dsimp only [term]
        split_ifs with h0 h02 h02'
        · ring
        · exfalso; exact h02 (by linarith)
        · exfalso; exact h0 (by linarith)
        · ring
      have hterm_off : ∀ j, symWeight W i j * (|x i + x j + δ| - |x i + x j|) = term j :=
        fun j ↦ by
          have hstep := abs_add_sub_abs_of_small (a := x i + x j) hδ fun hj0 ↦ by
            linarith [ht_lt j (Finset.mem_univ j) hj0]
          rw [hstep]; dsimp only [term]; by_cases h0 : x i + x j = 0 <;> simp [h0, mul_assoc]
      have hcell : ∀ a b : V, symWeight W a b * (|y a + y b| - |x a + x b|) =
          (if a = i then term b else 0) + if b = i then term a else 0 := fun a b ↦ by
        dsimp only [y]
        by_cases hai : a = i <;> by_cases hbi : b = i
        · subst a; subst b
          simp only [↓reduceIte]
          have h1 : x i + δ + (x i + δ) = x i + x i + 2 * δ := by ring
          rw [h1, hterm_diag]; ring
        · subst a; simp only [hbi, ↓reduceIte, add_zero]
          have h1 : x i + δ + x b = x i + x b + δ := by ring
          rw [h1, hterm_off b]
        · subst hbi; simp only [hai, ↓reduceIte, zero_add]
          have h1 : x a + (x b + δ) = x b + x a + δ := by ring
          rw [h1, add_comm (x a) (x b), symWeight_comm W a b, hterm_off a]
        · simp [hai, hbi]
      rw [edgeSumAbs_eq_half_sum_symWeight W y, edgeSumAbs_eq_half_sum_symWeight W x, ← sub_div]
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub, hcell, Finset.sum_add_distrib]
      have hsum1 : (∑ a, ∑ b, if a = i then term b else 0) = ∑ j, term j := by simp
      have hsum2 : (∑ a, ∑ b, if b = i then term a else 0) = ∑ j, term j := by simp
      rw [hsum1, hsum2, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero,
        edgeSubgradP_eq_sum_ne_zero W x i, edgeSubgradQ_eq_sum_ite W x i,
        Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [term]; by_cases h0 : x i + x j = 0 <;> simp [h0]
    have hineq := mem_vecSubdiff_iff.mp hu y
    linarith
  have hplus := hpert t (abs_of_pos ht_pos)
  have hminus := hpert (-t) (by rw [abs_neg, abs_of_pos ht_pos])
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact coordinate projection of `vecSubdiff (edgeSumAbs W) x`: for any nonnegative weight matrix
`W`, `(fun u ↦ u i) '' vecSubdiff (edgeSumAbs W) x` equals the closed interval
`Set.Icc (edgeSubgradP W x i - edgeSubgradQ W x i) (edgeSubgradP W x i + edgeSubgradQ W x i)`. -/
theorem image_apply_vecSubdiff_edgeSumAbs {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (x : V → ℝ) (i : V) :
    (fun u ↦ u i) '' vecSubdiff (edgeSumAbs W) x =
      Set.Icc (edgeSubgradP W x i - edgeSubgradQ W x i)
        (edgeSubgradP W x i + edgeSubgradQ W x i) := by
  classical
  refine Set.Subset.antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact apply_mem_Icc_of_mem_vecSubdiff_edgeSumAbs hu i
  · obtain ⟨θ, hθ, hθq⟩ := exists_abs_le_one_mul_eq (edgeSubgradQ_nonneg hW x i)
      (r := z - edgeSubgradP W x i) (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    let η : V → V → ℝ := fun k l ↦
      if (k = i ∨ l = i) ∧ x k + x l = 0 then θ else posSign (x k + x l)
    have hsym : ∀ k l, η k l = η l k := fun k l ↦ by
      dsimp only [η]
      split_ifs with hc1 hc2 hc2'
      · rfl
      · exfalso; exact hc2 ⟨hc1.1.symm, by linarith [hc1.2]⟩
      · exfalso; exact hc1 ⟨hc2'.1.symm, by linarith [hc2'.2]⟩
      · rw [add_comm]
    have hη_mem : ∀ k l, η k l ∈ setSgn (x k + x l) := fun k l ↦ by
      dsimp only [η]
      split_ifs with hc
      · rw [hc.2, setSgn_zero]; exact abs_le.mp hθ
      · exact posSign_mem_setSgn _
    refine ⟨fun k ↦ ∑ j, symWeight W k j * η k j,
      mem_vecSubdiff_edgeSumAbs_of_forall_mem_setSgn hW hsym hη_mem, ?_⟩
    have hηi : ∀ j, symWeight W i j * η i j =
        (if x i + x j = 0 then symWeight W i j else 0) * θ +
          if x i + x j = 0 then 0 else symWeight W i j * posSign (x i + x j) := fun j ↦ by
      dsimp only [η]; by_cases h0 : x i + x j = 0 <;> simp [h0]
    simp_rw [hηi, Finset.sum_add_distrib, ← Finset.sum_mul, ← edgeSubgradQ_eq_sum_ite W x i,
      ← edgeSubgradP_eq_sum_ne_zero W x i]
    linarith [hθq]

end EdgeSumAbsSubdiff

/-! ### 4. Exact subdifferential characterization of `absNetImbalance` -/

section AbsNetImbalanceSubdiff
variable {V : Type*} [Fintype V]

/-- Canonical net-imbalance subgradient coordinate `l_i = d^δ_i * posSign (netImbalance W x)`. -/
noncomputable def imbalanceSubgradL (W : Matrix V V ℝ) (x : V → ℝ) (i : V) : ℝ :=
  deltaDegree W i * posSign (netImbalance W x)
theorem imbalanceSubgradL_def (W : Matrix V V ℝ) :
    imbalanceSubgradL W = fun x i ↦ deltaDegree W i * posSign (netImbalance W x) := by rfl
@[simp, grind =] theorem imbalanceSubgradL_apply (W : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    imbalanceSubgradL W x i = deltaDegree W i * posSign (netImbalance W x) := by rfl

private lemma netImbalance_eq_dotProduct_deltaDegree (W : Matrix V V ℝ) (z : V → ℝ) :
    netImbalance W z = z ⬝ᵥ deltaDegree W := by rw [netImbalance_def, dotProduct_comm]; rfl

private lemma eq_zero_of_dotProduct_self_nonpos {w : V → ℝ} (hw : w ⬝ᵥ w ≤ 0) : w = 0 := by
  ext i
  have h0 : ∑ k, w k * w k = 0 :=
    le_antisymm hw (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (w k))
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ mul_self_nonneg (w k))).mp h0 i (Finset.mem_univ i))

/-- Exact full-vector characterization of `vecSubdiff (absNetImbalance W) x`:
`y ∈ vecSubdiff (absNetImbalance W) x` iff `y = c • deltaDegree W` for some
`c ∈ setSgn (netImbalance W x)`. -/
theorem mem_vecSubdiff_absNetImbalance_iff (W : Matrix V V ℝ) (x y : V → ℝ) :
    y ∈ vecSubdiff (absNetImbalance W) x ↔
      ∃ c ∈ setSgn (netImbalance W x), y = c • deltaDegree W := by
  rw [mem_vecSubdiff_absNetImbalance_iff_homog]
  refine ⟨fun ⟨hx, hle⟩ ↦ ?_, ?_⟩
  · by_cases hd0 : deltaDegree W = 0
    · have hy0 : y = 0 := eq_zero_of_dotProduct_self_nonpos <| by
        have h := hle y
        rwa [absNetImbalance_def, netImbalance_eq_dotProduct_deltaDegree, hd0, dotProduct_zero,
          abs_zero] at h
      refine ⟨0, ?_, by simp [hy0]⟩
      rw [netImbalance_eq_dotProduct_deltaDegree, hd0, dotProduct_zero, setSgn_zero]
      exact ⟨by norm_num, by norm_num⟩
    · have hdd_pos : 0 < deltaDegree W ⬝ᵥ deltaDegree W :=
        lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _) fun h0 ↦
          hd0 (eq_zero_of_dotProduct_self_nonpos h0.symm.le)
      let c : ℝ := (deltaDegree W ⬝ᵥ y) / (deltaDegree W ⬝ᵥ deltaDegree W)
      let w : V → ℝ := y - c • deltaDegree W
      have hwd : w ⬝ᵥ deltaDegree W = 0 := by
        dsimp only [w, c]
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm y (deltaDegree W),
          div_mul_cancel₀ _ hdd_pos.ne', sub_self]
      have hy_eq : y = c • deltaDegree W :=
        sub_eq_zero.mp <| eq_zero_of_dotProduct_self_nonpos <| by
          have hw_le := hle w
          rw [absNetImbalance_def, netImbalance_eq_dotProduct_deltaDegree, hwd, abs_zero] at hw_le
          have hwy : w ⬝ᵥ w = w ⬝ᵥ y := by
            change w ⬝ᵥ (y - c • deltaDegree W) = w ⬝ᵥ y
            rw [dotProduct_sub, dotProduct_smul, hwd, smul_zero, sub_zero]
          rwa [hwy]
      refine ⟨c, mem_setSgn_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩, hy_eq⟩
      · have hnd := hle (-deltaDegree W)
        rw [hy_eq, neg_dotProduct, dotProduct_smul, smul_eq_mul, absNetImbalance_def,
          netImbalance_eq_dotProduct_deltaDegree, neg_dotProduct, abs_neg,
          abs_of_pos hdd_pos] at hnd
        nlinarith
      · have hpd := hle (deltaDegree W)
        rw [hy_eq, dotProduct_smul, smul_eq_mul, absNetImbalance_def,
          netImbalance_eq_dotProduct_deltaDegree, abs_of_pos hdd_pos] at hpd
        nlinarith
      · rw [hy_eq, dotProduct_smul, smul_eq_mul, ← netImbalance_eq_dotProduct_deltaDegree,
          absNetImbalance_def] at hx
        exact hx
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hc_Icc, hc_eq⟩ := mem_setSgn_iff.mp hc
    refine ⟨?_, fun z ↦ ?_⟩
    · rw [dotProduct_smul, smul_eq_mul, ← netImbalance_eq_dotProduct_deltaDegree, hc_eq,
        absNetImbalance_def]
    · rw [dotProduct_smul, smul_eq_mul, ← netImbalance_eq_dotProduct_deltaDegree,
        absNetImbalance_def]
      refine (mul_le_abs_mul_abs _ _).trans ?_
      exact (mul_le_mul_of_nonneg_right (abs_le.mpr hc_Icc) (abs_nonneg _)).trans_eq (one_mul _)

/-- Exact coordinate projection of `vecSubdiff (absNetImbalance W) x`: singleton
`{imbalanceSubgradL W x i}` when `absNetImbalance W x ≠ 0`, and
`Set.Icc (-|deltaDegree W i|) |deltaDegree W i|` when `absNetImbalance W x = 0`. -/
theorem image_apply_vecSubdiff_absNetImbalance (W : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    (fun y ↦ y i) '' vecSubdiff (absNetImbalance W) x =
      if absNetImbalance W x ≠ 0 then {imbalanceSubgradL W x i}
      else Set.Icc (-|deltaDegree W i|) |deltaDegree W i| := by
  split_ifs with hJ
  · ext z
    simp only [Set.mem_image, mem_vecSubdiff_absNetImbalance_iff, Set.mem_singleton_iff,
      imbalanceSubgradL_apply]
    have hnet : netImbalance W x ≠ 0 := by
      rwa [absNetImbalance_def, ne_eq, abs_eq_zero] at hJ
    rcases lt_or_gt_of_ne hnet with hlt | hgt
    · rw [setSgn_of_neg hlt, posSign_of_neg hlt]
      refine ⟨?_, fun hz ↦ ⟨(-1 : ℝ) • deltaDegree W, ⟨-1, rfl, rfl⟩, ?_⟩⟩
      · rintro ⟨_, ⟨c, rfl : c = -1, rfl⟩, rfl⟩; simp [Pi.smul_apply]
      · rw [hz, Pi.smul_apply, smul_eq_mul]; ring
    · rw [setSgn_of_pos hgt, posSign_of_pos hgt]
      refine ⟨?_, fun hz ↦ ⟨(1 : ℝ) • deltaDegree W, ⟨1, rfl, rfl⟩, ?_⟩⟩
      · rintro ⟨_, ⟨c, rfl : c = 1, rfl⟩, rfl⟩; simp [Pi.smul_apply]
      · rw [hz, Pi.smul_apply, smul_eq_mul]; ring
  · push Not at hJ
    have hnet : netImbalance W x = 0 := abs_eq_zero.mp (absNetImbalance_def W x ▸ hJ)
    ext z
    simp only [Set.mem_image, mem_vecSubdiff_absNetImbalance_iff, hnet, setSgn_zero]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      rw [Set.mem_Icc, ← abs_le, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_le.mpr hc) (abs_nonneg _)).trans_eq (one_mul _)
    · by_cases hd : deltaDegree W i = 0
      · rw [hd, abs_zero, neg_zero, Set.mem_Icc] at hz
        refine ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩, ?_⟩
        dsimp only [Pi.zero_apply]; linarith
      · let c := z / deltaDegree W i
        have hc : c ∈ Set.Icc (-1) 1 := by
          rw [Set.mem_Icc, ← abs_le]
          dsimp only [c]
          rw [abs_div, div_le_one (abs_pos.mpr hd)]
          exact abs_le.mpr hz
        refine ⟨c • deltaDegree W, ⟨c, hc, rfl⟩, ?_⟩
        dsimp only [c, Pi.smul_apply, smul_eq_mul]
        exact div_mul_cancel₀ z hd

end AbsNetImbalanceSubdiff

/-! ### 5. Concrete non-vacuity witnesses on `Fin 3` -/

section Witnesses

private lemma directedPath3_deltaDegree_vals :
    deltaDegree directedPath3 0 = 1 ∧ deltaDegree directedPath3 1 = 0 ∧
      deltaDegree directedPath3 2 = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [deltaDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]
      norm_num [directedPath3_apply]

/-- Nontrivial interval subdifferential witness for `edgeSumAbs` on `directedPath3`: at the
nonconstant vector `![0, 0, 1]`, `(∂I^+(x))_0 = Set.Icc (-1) 1`. -/
theorem image_apply_vecSubdiff_edgeSumAbs_directedPath3 :
    IsNonconstantVec (![(0 : ℝ), 0, 1] : Fin 3 → ℝ) ∧
      (fun u ↦ u 0) '' vecSubdiff (edgeSumAbs directedPath3) (![(0 : ℝ), 0, 1]) =
        Set.Icc (-1) 1 := by
  refine ⟨⟨0, 2, by norm_num⟩, ?_⟩
  rw [image_apply_vecSubdiff_edgeSumAbs directedPath3_properties.1]
  have hq : edgeSubgradQ directedPath3 (![(0 : ℝ), 0, 1]) 0 = 1 := by
    rw [edgeSubgradQ_eq_sum_ite, Fin.sum_univ_three]
    norm_num [symWeight_apply, directedPath3_apply]
  have hp : edgeSubgradP directedPath3 (![(0 : ℝ), 0, 1]) 0 = 0 := by
    rw [edgeSubgradP_eq_sum_ne_zero, Fin.sum_univ_three]
    norm_num [symWeight_apply, directedPath3_apply]
  rw [hp, hq]; norm_num

/-- Nontrivial interval subdifferential witness for `absNetImbalance` on `directedPath3`: at the
nonconstant vector `![1, 0, 1]`, `(∂J(x))_0 = Set.Icc (-1) 1`. -/
theorem image_apply_vecSubdiff_absNetImbalance_directedPath3 :
    IsNonconstantVec (![(1 : ℝ), 0, 1] : Fin 3 → ℝ) ∧
      (fun y ↦ y 0) '' vecSubdiff (absNetImbalance directedPath3) (![(1 : ℝ), 0, 1]) =
        Set.Icc (-1) 1 := by
  obtain ⟨hd0, hd1, hd2⟩ := directedPath3_deltaDegree_vals
  refine ⟨⟨0, 1, by norm_num⟩, ?_⟩
  have hJ : absNetImbalance directedPath3 (![(1 : ℝ), 0, 1]) = 0 := by
    rw [absNetImbalance_def, netImbalance_def, Fin.sum_univ_three, hd0, hd1, hd2]
    norm_num
  rw [image_apply_vecSubdiff_absNetImbalance, hJ, hd0]
  norm_num

end Witnesses

end Papers.arxiv_2506_23131

end
