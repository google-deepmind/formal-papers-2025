module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vrabel, "Piecewise Linear
   Approximation and PID Control Optimization for Nonlinear Systems", arXiv:2501.00820,
   https://arxiv.org/abs/2501.00820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00820.Preliminaries
public import PaperLib.Analysis.Distribution.OneDimDistribution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2501_00820.SimplexInterpolation

import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.NumericalAnalysis.FiniteElement.SimplexTriangulation.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Example 2: Nonlinear System and 6-Piece PWL Approximation

Formalizes Example 2 of Section 8 of `arXiv:2501.00820` (`ms.tex`, lines 1023–1155) under
standard Lean axioms: `f(y) = 0.5 y + ln(1 + y^2)` derivative and Lipschitz bounds, compiled-source
erratum witness (`f(y) → -∞` as `y → -∞`), 6-simplex PWL interpolation on `[-3, 3]`, rounded
6-piece approximation `ex2Lin6`, and total error bound (`≤ 64 / 250`).

## Source correspondence

- `ms.tex`, Section 8 (`ms.tex` lines 1023–1155):
  - `ex2Nonlin`, `abs_deriv_ex2Nonlin_le`, `abs_deriv_deriv_ex2Nonlin_le`,
    `tendsto_ex2Nonlin_atBot`, `not_tendsto_ex2Nonlin_cocompact_atTop`,
    `tendsto_abs_ex2Nonlin_cocompact`, `ex2Simplex`, `ex2SimplexInterp`,
    `ex2SimplexInterp_error_bounds`, `ex2Lin6`, `lipschitz_ex2Lin6`, `abs_ex2Nonlin_sub_ex2Lin6_le`.

## Formalization Notes

- `ms.tex` line 1040 (`arXiv:2501.00820v2`) states that `f(y) = 0.5 y + ln(1 + y^2)` satisfies
  `f(y) → ∞` as `|y| → ∞`. While `f(y) → +∞` as `y → +∞` and `|f(y)| → +∞` as `|y| → ∞`, along
  `y → -∞` the linear term `-0.5 |y|` dominates `ln(1 + y^2)` so `f(y) → -∞`
  (`tendsto_ex2Nonlin_atBot`, `not_tendsto_ex2Nonlin_cocompact_atTop`,
  `tendsto_abs_ex2Nonlin_cocompact`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2501_00820

/-! ### Part 4: Example 2 — Nonlinear System `f(y) = 0.5 y + ln(1 + y^2)` and 6-Piece PWL -/

section ExampleTwo

/-- Nonlinear scalar term `f(y) = (1 / 2) y + ln(1 + y²)` from Example 2. -/
def ex2Nonlin (y : ℝ) : ℝ := (1 / 2) * y + Real.log (1 + y ^ 2)

/-- Euclidean 1D lift of `ex2Nonlin` onto `EuclideanSpace ℝ (Fin 1)`. -/
def ex2Nonlin1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ := ex2Nonlin (x 0)

theorem contDiff_ex2Nonlin : ContDiff ℝ (⊤ : ℕ∞) ex2Nonlin :=
  (contDiff_const.mul contDiff_id).add
    ((contDiff_const.add (contDiff_id.pow 2)).log fun y ↦ (by positivity : 1 + y ^ 2 ≠ 0))

theorem hasDerivAt_ex2Nonlin (y : ℝ) :
    HasDerivAt ex2Nonlin (1 / 2 + 2 * y / (1 + y ^ 2)) y := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (1 / 2) y := by
    simpa using (hasDerivAt_id' y).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (1 : ℝ)
  exact h1.add (h2.log (by positivity))

theorem deriv_ex2Nonlin (y : ℝ) : deriv ex2Nonlin y = 1 / 2 + 2 * y / (1 + y ^ 2) :=
  (hasDerivAt_ex2Nonlin y).deriv

theorem hasDerivAt_deriv_ex2Nonlin (y : ℝ) :
    HasDerivAt (deriv ex2Nonlin) (2 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) y := by
  rw [show deriv ex2Nonlin = fun x ↦ 1 / 2 + 2 * x / (1 + x ^ 2) from funext deriv_ex2Nonlin]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 y := by
    simpa using (hasDerivAt_id' y).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (1 : ℝ)
  convert (hasDerivAt_const y (1 / 2 : ℝ)).add (h1.div h2 (by positivity)) using 1; ring

theorem deriv_deriv_ex2Nonlin (y : ℝ) :
    deriv (deriv ex2Nonlin) y = 2 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 :=
  (hasDerivAt_deriv_ex2Nonlin y).deriv

/-- Sharp global derivative bound `|f'(y)| ≤ 3 / 2` with attainment at `y = 1`. -/
theorem abs_deriv_ex2Nonlin_le (y : ℝ) : |deriv ex2Nonlin y| ≤ 3 / 2 := by
  rw [deriv_ex2Nonlin]
  have h1 : |2 * y / (1 + y ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + y ^ 2), div_le_one (by positivity), abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_abs y, sq_nonneg (1 - |y|)]
  linarith [abs_add_le (1 / 2 : ℝ) (2 * y / (1 + y ^ 2)), show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]

theorem deriv_ex2Nonlin_one : deriv ex2Nonlin 1 = 3 / 2 := by rw [deriv_ex2Nonlin]; norm_num

/-- Sharp global second-derivative bound `|f''(y)| ≤ 2` with attainment at `y = 0`. -/
theorem abs_deriv_deriv_ex2Nonlin_le (y : ℝ) : |deriv (deriv ex2Nonlin) y| ≤ 2 := by
  rw [deriv_deriv_ex2Nonlin, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_pos (by positivity : 0 < (1 + y ^ 2) ^ 2), div_le_iff₀ (by positivity)]
  have h1 : |1 - y ^ 2| ≤ 1 + y ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
  nlinarith [sq_nonneg y]

theorem deriv_deriv_ex2Nonlin_zero : deriv (deriv ex2Nonlin) 0 = 2 := by
  rw [deriv_deriv_ex2Nonlin]; norm_num

/-- Global `3 / 2`-Lipschitz continuity of `ex2Nonlin` on `ℝ`. -/
theorem lipschitz_ex2Nonlin : LipschitzWith (3 / 2) ex2Nonlin :=
  lipschitzWith_of_nnNorm_deriv_le (contDiff_ex2Nonlin.of_le (by simp)).differentiable_one fun y ↦
    NNReal.coe_le_coe.mp (by simpa [Real.norm_eq_abs] using abs_deriv_ex2Nonlin_le y)

theorem ex2Nonlin1D_companion_lipschitz :
    ∀ x y : EuclideanSpace ℝ (Fin 1),
      ‖companionField 1 ex2Nonlin1D x - companionField 1 ex2Nonlin1D y‖ ≤
        companionLipConst 1 (3 / 2) * ‖x - y‖ :=
  lipschitzWith_companionField Nat.one_pos (L := (3 / 2 : ℝ)) fun x y ↦ by
    have h := lipschitz_ex2Nonlin.dist_le_mul (x 0) (y 0)
    have hn : |x 0 - y 0| = ‖x - y‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
    simpa [ex2Nonlin1D, Real.dist_eq, hn] using h

/-- Compiled-source erratum witness (`ms.tex` line 1040): `ex2Nonlin y → -∞` as `y → -∞`, so
`ex2Nonlin` does NOT tend to `+∞` along `cocompact ℝ`; instead `|ex2Nonlin y| → +∞`. -/
theorem tendsto_ex2Nonlin_atBot : Tendsto ex2Nonlin atBot atBot := by
  have hbound : ∀ y : ℝ, y ≤ -1 → ex2Nonlin y ≤ y / 4 + (12 + Real.log 2) := fun y hy ↦ by
    set t : ℝ := -y
    have ht : 1 ≤ t := by linarith
    have hlog1 : Real.log (1 + t ^ 2) ≤ Real.log (2 * t ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hlog2 : Real.log (2 * t ^ 2) = Real.log 2 + 2 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    have hlog3 : Real.log t ≤ 2 * (Real.sqrt t - 1) := by
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by positivity)
      calc Real.log t = 2 * Real.log (Real.sqrt t) := by
            conv_lhs => rw [← Real.sq_sqrt (by positivity : 0 ≤ t), Real.log_pow]; norm_num
        _ ≤ 2 * (Real.sqrt t - 1) := by linarith [Real.log_le_sub_one_of_pos hs]
    have hsqrt : 4 * Real.sqrt t ≤ t / 4 + 16 := by
      nlinarith [sq_nonneg (Real.sqrt t - 8), Real.sq_sqrt (show 0 ≤ t by linarith)]
    have hy_eq : ex2Nonlin y = -t / 2 + Real.log (1 + t ^ 2) := by
      unfold ex2Nonlin; simp only [t, neg_sq]; ring
    linarith
  exact tendsto_atBot_mono' atBot (Eventually.mono (Iic_mem_atBot (-1)) hbound)
    ((tendsto_id.atBot_div_const (by norm_num)).atBot_add tendsto_const_nhds)

theorem not_tendsto_ex2Nonlin_cocompact_atTop :
    ¬ Tendsto ex2Nonlin (cocompact ℝ) atTop := by
  intro h
  obtain ⟨x, hx1, hx2⟩ := (((h.mono_left atBot_le_cocompact).eventually
    (eventually_gt_atTop 0)).and
    (tendsto_ex2Nonlin_atBot.eventually (eventually_lt_atBot 0))).exists
  linarith

theorem tendsto_ex2Nonlin_atTop : Tendsto ex2Nonlin atTop atTop :=
  tendsto_atTop_mono (fun y ↦ by
    unfold ex2Nonlin; dsimp
    linarith [Real.log_nonneg (by nlinarith [sq_nonneg y] : 1 ≤ 1 + y ^ 2)])
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))

theorem tendsto_abs_ex2Nonlin_cocompact :
    Tendsto (fun y : ℝ ↦ |ex2Nonlin y|) (cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  exact ⟨tendsto_abs_atBot_atTop.comp tendsto_ex2Nonlin_atBot,
    tendsto_abs_atTop_atTop.comp tendsto_ex2Nonlin_atTop⟩

/-- Vertex family `[(i - 3), (i - 2)]` (`i : Fin 6`) for Example 2's 6-simplex partition. -/
def ex2Vertices (i : Fin 6) : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun j ↦ EuclideanSpace.single 0 ((i : ℝ) - 3 + (j : ℝ))

theorem affineIndependent_ex2Vertices (i : Fin 6) :
    AffineIndependent ℝ (ex2Vertices i) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (ex2Vertices i) 0,
    Fintype.linearIndependent_iff]
  intro g hg k
  have hsum : ∑ x : {y : Fin 2 // y ≠ 0}, g x • (ex2Vertices i x -ᵥ ex2Vertices i 0) =
      g ⟨1, by decide⟩ • (ex2Vertices i 1 -ᵥ ex2Vertices i 0) :=
    Finset.sum_eq_single (⟨1, by decide⟩ : {y : Fin 2 // y ≠ 0})
      (fun x _ hx ↦ by
        exfalso; rcases x with ⟨⟨x, hlt⟩, hne⟩
        interval_cases x
        · exact hne rfl
        · exact hx rfl)
      (fun h ↦ by exfalso; exact h (Finset.mem_univ _))
  rw [hsum] at hg
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hg
  simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply, ex2Vertices,
    EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, Fin.val_one, Nat.cast_one, Fin.val_zero,
    Nat.cast_zero, add_zero, PiLp.zero_apply] at h0
  have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
  fin_cases k; exact hg1

/-- The `i`-th unit `1`-simplex `[(i - 3), (i - 2)]` (`i : Fin 6`) partitioning `[-3, 3]`. -/
def ex2Simplex (i : Fin 6) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨ex2Vertices i, affineIndependent_ex2Vertices i⟩

theorem ex2Simplex_closedSimplex (i : Fin 6) :
    (ex2Simplex i).closedSimplex =
      {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc ((i : ℝ) - 3) ((i : ℝ) - 2)} := by
  ext y; rw [Affine.Simplex.mem_closedSimplex_iff]; constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    have hwsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw1
    rw [Fin.sum_univ_two]
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ex2Simplex,
      ex2Vertices, EuclideanSpace.single, PiLp.single_apply, Fin.isValue, ↓reduceIte,
      Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one]
    constructor <;> nlinarith [hw0 0, hw0 1]
  · intro hy
    let t : ℝ := y 0 - ((i : ℝ) - 3); let w : Fin 2 → ℝ := ![1 - t, t]
    have hw1 : ∑ j : Fin 2, w j = 1 := by rw [Fin.sum_univ_two]; simp [w]
    refine ⟨w, fun j ↦ by fin_cases j <;> simp [w, t] <;> linarith [hy.1, hy.2], hw1, ?_⟩
    rw [Fin.sum_univ_two]
    ext k; fin_cases k
    simp [w, t, ex2Simplex, ex2Vertices, EuclideanSpace.single]; ring

theorem ex2Simplex_diam (i : Fin 6) : Metric.diam (ex2Simplex i).closedSimplex = 1 := by
  rw [ex2Simplex_closedSimplex]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_) ?_
  · rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · have hmem1 : EuclideanSpace.single (0 : Fin 1) ((i : ℝ) - 3) ∈
        {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc ((i : ℝ) - 3) ((i : ℝ) - 2)} := by
      simp [EuclideanSpace.single]; linarith
    have hmem2 : EuclideanSpace.single (0 : Fin 1) ((i : ℝ) - 2) ∈
        {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc ((i : ℝ) - 3) ((i : ℝ) - 2)} := by
      simp [EuclideanSpace.single]; linarith
    refine (Metric.dist_le_diam_of_mem
      (ex2Simplex_closedSimplex i ▸ (ex2Simplex i).isCompact_closedSimplex.isBounded)
      hmem1 hmem2).trans' ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs, EuclideanSpace.single]; norm_num

theorem ex2Simplex_cover :
    {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (-3 : ℝ) 3} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin 6)), (ex2Simplex i).closedSimplex := by
  intro y hy
  simp only [mem_iUnion₂, Finset.mem_univ, exists_true_left, ex2Simplex_closedSimplex,
    mem_ofPred_eq, mem_Icc]
  rcases le_or_gt (y 0) (-2) with h0 | h0
  · exact ⟨0, ⟨by simp; linarith [hy.1], by simp; linarith⟩⟩
  · rcases le_or_gt (y 0) (-1) with h1 | h1
    · exact ⟨1, ⟨by simp; linarith, by simp; linarith⟩⟩
    · rcases le_or_gt (y 0) 0 with h2 | h2
      · exact ⟨2, ⟨by simp; linarith, by simp; linarith⟩⟩
      · rcases le_or_gt (y 0) 1 with h3 | h3
        · exact ⟨3, ⟨by simp; linarith, by simp; linarith⟩⟩
        · rcases le_or_gt (y 0) 2 with h4 | h4
          · exact ⟨4, ⟨by simp; linarith, by simp; linarith⟩⟩
          · exact ⟨5, ⟨by simp; linarith, by simp; linarith [hy.2]⟩⟩

/-- Exact 6-simplex PWL interpolant of `ex2Nonlin1D` on `[-3, 3] ⊂ ℝ¹`. -/
def ex2SimplexInterp (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if y 0 ≤ -2 then simplexAffineInterp (ex2Simplex 0) ex2Nonlin1D y
  else if y 0 ≤ -1 then simplexAffineInterp (ex2Simplex 1) ex2Nonlin1D y
  else if y 0 ≤ 0 then simplexAffineInterp (ex2Simplex 2) ex2Nonlin1D y
  else if y 0 ≤ 1 then simplexAffineInterp (ex2Simplex 3) ex2Nonlin1D y
  else if y 0 ≤ 2 then simplexAffineInterp (ex2Simplex 4) ex2Nonlin1D y
  else simplexAffineInterp (ex2Simplex 5) ex2Nonlin1D y

private lemma ex2SimplexInterp_eq_barycentric (i : Fin 6) (y : EuclideanSpace ℝ (Fin 1)) :
    simplexAffineInterp (ex2Simplex i) ex2Nonlin1D y =
      (1 - (y 0 - ((i : ℝ) - 3))) * ex2Nonlin ((i : ℝ) - 3) +
        (y 0 - ((i : ℝ) - 3)) * ex2Nonlin ((i : ℝ) - 2) := by
  have hp0 := simplexAffineInterp_point (ex2Simplex i) ex2Nonlin1D 0
  have hp1 := simplexAffineInterp_point (ex2Simplex i) ex2Nonlin1D 1
  rw [simplexAffineInterp_eq_inner_add] at hp0 hp1 ⊢
  have hin : ∀ z : EuclideanSpace ℝ (Fin 1), ⟪simplexInterpGrad (ex2Simplex i) ex2Nonlin1D, z⟫ =
      simplexInterpGrad (ex2Simplex i) ex2Nonlin1D 0 * z 0 := fun z ↦ by
    simp [PiLp.inner_apply, mul_comm]
  rw [hin] at hp0 hp1 ⊢
  change simplexInterpGrad (ex2Simplex i) ex2Nonlin1D 0 * (ex2Vertices i 0 0) +
      simplexInterpOffset (ex2Simplex i) ex2Nonlin1D = ex2Nonlin1D (ex2Vertices i 0) at hp0
  change simplexInterpGrad (ex2Simplex i) ex2Nonlin1D 0 * (ex2Vertices i 1 0) +
      simplexInterpOffset (ex2Simplex i) ex2Nonlin1D = ex2Nonlin1D (ex2Vertices i 1) at hp1
  simp only [ex2Vertices, ex2Nonlin1D, EuclideanSpace.single, PiLp.single_apply,
    Fin.isValue, ↓reduceIte, Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one,
    Nat.cast_one] at hp0 hp1
  rw [show (i : ℝ) - 3 + 1 = (i : ℝ) - 2 by ring] at hp1
  linear_combination (1 - (y 0 - ((i : ℝ) - 3))) * hp0 + (y 0 - ((i : ℝ) - 3)) * hp1

theorem ex2SimplexInterp_eq_on_simplex (i : Fin 6) {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ (ex2Simplex i).closedSimplex) :
    ex2SimplexInterp y = simplexAffineInterp (ex2Simplex i) ex2Nonlin1D y := by
  have hy_icc : y 0 ∈ Icc ((i : ℝ) - 3) ((i : ℝ) - 2) := by
    simpa [ex2Simplex_closedSimplex] using hy
  have hm : ∀ j : Fin 6, y ∈ (ex2Simplex j).closedSimplex →
      simplexAffineInterp (ex2Simplex j) ex2Nonlin1D y =
        simplexAffineInterp (ex2Simplex i) ex2Nonlin1D y := fun j hj ↦ by
    rw [ex2SimplexInterp_eq_barycentric j, ex2SimplexInterp_eq_barycentric i]
    have hjj : y 0 ∈ Icc ((j : ℝ) - 3) ((j : ℝ) - 2) := by
      simpa [ex2Simplex_closedSimplex] using hj
    rcases le_total (j : ℕ) (i : ℕ) with hji | hij
    · rcases hji.eq_or_lt with heq | hlt
      · obtain rfl : j = i := Fin.ext heq; rfl
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
        have hy0 : y 0 = (j : ℝ) - 2 := by linarith [hjj.2, hy_icc.1]
        have hjk : (i : ℝ) - 3 = (j : ℝ) - 2 := by linarith [hjj.2, hy_icc.1]
        rw [hy0, hjk]; ring
    · rcases hij.eq_or_lt with heq | hlt
      · obtain rfl : i = j := Fin.ext heq; rfl
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        have hy0 : y 0 = (i : ℝ) - 2 := by linarith [hy_icc.2, hjj.1]
        have hjk : (j : ℝ) - 3 = (i : ℝ) - 2 := by linarith [hy_icc.2, hjj.1]
        rw [hy0, hjk]; ring
  have hi5 : (i : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  unfold ex2SimplexInterp
  by_cases c0 : y 0 ≤ -2
  · rw [ite_eq_left c0]
    exact hm 0 (by simp [ex2Simplex_closedSimplex]; constructor <;> linarith [hy_icc.1])
  · rw [ite_eq_right c0]; by_cases c1 : y 0 ≤ -1
    · rw [ite_eq_left c1]; exact hm 1 (by simp [ex2Simplex_closedSimplex]; constructor <;> linarith)
    · rw [ite_eq_right c1]; by_cases c2 : y 0 ≤ 0
      · rw [ite_eq_left c2]
        exact hm 2 (by simp [ex2Simplex_closedSimplex]; constructor <;> linarith)
      · rw [ite_eq_right c2]; by_cases c3 : y 0 ≤ 1
        · rw [ite_eq_left c3]
          exact hm 3 (by simp [ex2Simplex_closedSimplex]; constructor <;> linarith)
        · rw [ite_eq_right c3]; by_cases c4 : y 0 ≤ 2
          · rw [ite_eq_left c4]
            exact hm 4 (by simp [ex2Simplex_closedSimplex]; constructor <;> linarith)
          · rw [ite_eq_right c4]
            exact hm 5 (by simp [ex2Simplex_closedSimplex]; constructor <;> linarith [hy_icc.2])

private lemma contDiff_ex2Nonlin1D : ContDiff ℝ 2 ex2Nonlin1D :=
  (contDiff_ex2Nonlin.of_le (by simp)).comp
    (EuclideanSpace.finOneEquivReal.toContinuousLinearMap.contDiff)

private lemma norm_fderiv_two_ex2Nonlin1D_le (z : EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ (fderiv ℝ ex2Nonlin1D) z‖ ≤ 2 := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    EuclideanSpace.finOneEquivReal.toContinuousLinearMap
  have hf1 : ∀ x : EuclideanSpace ℝ (Fin 1), fderiv ℝ ex2Nonlin1D x = deriv ex2Nonlin (x 0) • L :=
    fun x ↦ by
      have h := (hasDerivAt_ex2Nonlin (x 0)).hasFDerivAt.comp x L.hasFDerivAt
      rw [show (ex2Nonlin ∘ ⇑L) = ex2Nonlin1D from rfl] at h
      ext v; rw [h.fderiv]; simp [L, deriv_ex2Nonlin, smul_eq_mul]; ring
  have hL1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ deriv ex2Nonlin (x 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv ex2Nonlin) (z 0))).comp L) z := by
    have hd : HasFDerivAt (deriv ex2Nonlin)
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv ex2Nonlin) (z 0))) (z 0) := by
      rw [deriv_deriv_ex2Nonlin]; exact (hasDerivAt_deriv_ex2Nonlin (z 0)).hasFDerivAt
    exact hd.comp z L.hasFDerivAt
  have hsm := hL1.smul_const L
  rw [show (fun x ↦ deriv ex2Nonlin (x 0) • L) = fderiv ℝ ex2Nonlin1D from (funext hf1).symm] at hsm
  rw [hsm.fderiv, ContinuousLinearMap.opNorm_le_iff (by norm_num)]
  intro u; rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]; intro v
  have hLu : |u 0| = ‖u‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
  have hLv : |v 0| = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
  change |u 0 * deriv (deriv ex2Nonlin) (z 0) * v 0| ≤ 2 * ‖u‖ * ‖v‖
  rw [abs_mul, abs_mul, hLu, hLv]
  calc ‖u‖ * |deriv (deriv ex2Nonlin) (z 0)| * ‖v‖
      ≤ ‖u‖ * 2 * ‖v‖ := by gcongr; exact abs_deriv_deriv_ex2Nonlin_le (z 0)
    _ = 2 * ‖u‖ * ‖v‖ := by ring

/-- Exact `1`-simplex interpolation error bound (`≤ 1`) from `exists_hessian_point_bound_on_cover`
and refined 1D quadratic bound (`≤ 1 / 4`) on `[-3, 3]`. -/
theorem ex2SimplexInterp_error_bounds {y : EuclideanSpace ℝ (Fin 1)} (hy : y 0 ∈ Icc (-3 : ℝ) 3) :
    |ex2Nonlin1D y - ex2SimplexInterp y| ≤ 1 ∧ |ex2Nonlin1D y - ex2SimplexInterp y| ≤ 1 / 4 := by
  have hle1 : |ex2Nonlin1D y - ex2SimplexInterp y| ≤ 1 := by
    obtain ⟨ξ, _, hξ⟩ := exists_hessian_point_bound_on_cover Finset.univ Finset.univ_nonempty
      ex2Simplex ex2SimplexInterp contDiff_ex2Nonlin1D
      (fun z hz ↦ ex2Simplex_cover hz) (fun i _ z hz ↦ ex2SimplexInterp_eq_on_simplex i hz)
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ Metric.diam (ex2Simplex i).closedSimplex) = 1 := by
      rw [show (fun i ↦ Metric.diam (ex2Simplex i).closedSimplex) = fun _ ↦ (1 : ℝ) from
        funext ex2Simplex_diam]; simp
    have h1 := hξ y hy; rw [hsup] at h1
    exact h1.trans (by nlinarith [norm_fderiv_two_ex2Nonlin1D_le ξ])
  have hle4 : |ex2Nonlin1D y - ex2SimplexInterp y| ≤ 1 / 4 := by
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.mp (ex2Simplex_cover hy)
    rw [ex2SimplexInterp_eq_on_simplex i hi, ex2SimplexInterp_eq_barycentric i y]
    have hyi : y 0 ∈ Icc ((i : ℝ) - 3) ((i : ℝ) - 2) := by simpa [ex2Simplex_closedSimplex] using hi
    set t : ℝ := y 0 - ((i : ℝ) - 3)
    have ht0 : 0 ≤ t := sub_nonneg.mpr hyi.1
    have ht1 : t ≤ 1 := by linarith [hyi.2]
    have htay : ∀ x : ℝ, |ex2Nonlin x - ex2Nonlin (y 0) - deriv ex2Nonlin (y 0) * (x - y 0)| ≤
        (x - y 0) ^ 2 := fun x ↦ by
      have hb := Convex.norm_taylorRemainder_le_of_convex isOpen_univ
        ((contDiff_ex2Nonlin.of_le (by simp) : ContDiff ℝ 2 ex2Nonlin).contDiffOn) convex_univ
        (subset_univ _) (M := 2) (fun z _ ↦ by
          have hfd1 : fderiv ℝ ex2Nonlin = fun w ↦ deriv ex2Nonlin w • (1 : ℝ →L[ℝ] ℝ) := by
            ext w; conv_lhs => rw [show (1 : ℝ) = (1 : ℝ) • 1 from by simp]
            simp [smul_eq_mul]
          have hd2 : HasDerivAt (fderiv ℝ ex2Nonlin)
              (deriv (deriv ex2Nonlin) z • (1 : ℝ →L[ℝ] ℝ)) z := by
            rw [hfd1, deriv_deriv_ex2Nonlin]
            exact (hasDerivAt_deriv_ex2Nonlin z).smul_const (1 : ℝ →L[ℝ] ℝ)
          rw [hd2.hasFDerivAt.fderiv, ContinuousLinearMap.opNorm_le_iff (by norm_num)]
          intro u; rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]; intro v
          simp only [Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply,
            one_apply_eq_self, smul_apply, smul_eq_mul, abs_mul]
          calc |u| * (|deriv (deriv ex2Nonlin) z| * |v|)
              ≤ |u| * (2 * |v|) := by gcongr; exact abs_deriv_deriv_ex2Nonlin_le z
            _ = 2 * |u| * |v| := by ring)
        (mem_univ x) (mem_univ (y 0))
      rw [Convex.taylorRemainder_def, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at hb
      have hfd : fderiv ℝ ex2Nonlin (y 0) (x - y 0) = deriv ex2Nonlin (y 0) * (x - y 0) := by
        conv_lhs => rw [show x - y 0 = (x - y 0) • (1 : ℝ) from by simp]
        rw [map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul, mul_comm]
      rw [hfd] at hb; linarith
    have h0 := htay ((i : ℝ) - 3); have h1 := htay ((i : ℝ) - 2)
    have hcomb : (1 - t) * ex2Nonlin ((i : ℝ) - 3) + t * ex2Nonlin ((i : ℝ) - 2) - ex2Nonlin1D y =
        (1 - t) * (ex2Nonlin ((i : ℝ) - 3) - ex2Nonlin (y 0) -
          deriv ex2Nonlin (y 0) * ((i : ℝ) - 3 - y 0)) +
        t * (ex2Nonlin ((i : ℝ) - 2) - ex2Nonlin (y 0) -
          deriv ex2Nonlin (y 0) * ((i : ℝ) - 2 - y 0)) := by simp only [ex2Nonlin1D, t]; ring
    rw [abs_sub_comm, hcomb]
    calc _ ≤ |(1 - t) * (ex2Nonlin ((i : ℝ) - 3) - ex2Nonlin (y 0) -
            deriv ex2Nonlin (y 0) * ((i : ℝ) - 3 - y 0))| +
          |t * (ex2Nonlin ((i : ℝ) - 2) - ex2Nonlin (y 0) -
            deriv ex2Nonlin (y 0) * ((i : ℝ) - 2 - y 0))| := abs_add_le _ _
      _ = (1 - t) * |ex2Nonlin ((i : ℝ) - 3) - ex2Nonlin (y 0) -
            deriv ex2Nonlin (y 0) * ((i : ℝ) - 3 - y 0)| +
          t * |ex2Nonlin ((i : ℝ) - 2) - ex2Nonlin (y 0) -
            deriv ex2Nonlin (y 0) * ((i : ℝ) - 2 - y 0)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      _ ≤ (1 - t) * (((i : ℝ) - 3 - y 0) ^ 2) + t * (((i : ℝ) - 2 - y 0) ^ 2) := by gcongr
      _ = t * (1 - t) := by simp only [t]; ring
      _ ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  exact ⟨hle1, hle4⟩

/-- Global `(3 / 2)`-Lipschitz continuity of `ex2SimplexInterp` on `[-3, 3] ⊂ ℝ¹`. -/
theorem ex2SimplexInterp_lipschitz :
    ∀ x ∈ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Icc (-3 : ℝ) 3},
    ∀ y ∈ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Icc (-3 : ℝ) 3},
      |ex2SimplexInterp x - ex2SimplexInterp y| ≤ (3 / 2 : ℝ) * ‖x - y‖ :=
  lipschitzOn_pwl_one_of_finite_cover Finset.univ ex2Simplex
    ((convex_Icc (-3 : ℝ) 3).linear_preimage EuclideanSpace.finOneEquivReal.toLinearMap)
    (fun z hz ↦ ex2Simplex_cover hz) (by norm_num)
    (fun x y ↦ by
      have h := lipschitz_ex2Nonlin.dist_le_mul (x 0) (y 0)
      have hn : |x 0 - y 0| = ‖x - y‖ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
      calc |ex2Nonlin1D x - ex2Nonlin1D y| ≤ (3 / 2 : ℝ) * |x 0 - y 0| := by
            simpa [ex2Nonlin1D, Real.dist_eq] using h
        _ = (3 / 2 : ℝ) * ‖x - y‖ := by rw [hn])
    (fun i _ _ hy ↦ ex2SimplexInterp_eq_on_simplex i hy)

/-- Rounded 6-piece PWL approximation `Lin_6(y)` of `ex2Nonlin` on `[-3, 3]` from Example 2. -/
def ex2Lin6 (y : ℝ) : ℝ :=
  if y ≤ -2 then -(19 / 100) * (y + 3) + 4 / 5
  else if y ≤ -1 then -(21 / 50) * (y + 2) + 61 / 100
  else if y ≤ 0 then -(19 / 100) * (y + 1) + 19 / 100
  else if y ≤ 1 then (119 / 100) * y
  else if y ≤ 2 then (71 / 50) * (y - 1) + 119 / 100
  else (119 / 100) * (y - 2) + 261 / 100

theorem ex2Lin6_piece_0 {y : ℝ} (hy : y ≤ -2) :
    ex2Lin6 y = -(19 / 100) * (y + 3) + 4 / 5 := by simp [ex2Lin6, hy]

theorem ex2Lin6_piece_1 {y : ℝ} (hy1 : -2 ≤ y) (hy2 : y ≤ -1) :
    ex2Lin6 y = -(21 / 50) * (y + 2) + 61 / 100 := by
  unfold ex2Lin6; split_ifs
  · have : y = -2 := by linarith
    rw [this]; norm_num
  · rfl

theorem ex2Lin6_piece_2 {y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 0) :
    ex2Lin6 y = -(19 / 100) * (y + 1) + 19 / 100 := by
  unfold ex2Lin6; split_ifs
  · linarith
  · have : y = -1 := by linarith
    rw [this]; norm_num
  · rfl

theorem ex2Lin6_piece_3 {y : ℝ} (hy1 : 0 ≤ y) (hy2 : y ≤ 1) :
    ex2Lin6 y = (119 / 100) * y := by
  unfold ex2Lin6; split_ifs <;> first | rfl | linarith

theorem ex2Lin6_piece_4 {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    ex2Lin6 y = (71 / 50) * (y - 1) + 119 / 100 := by
  unfold ex2Lin6; split_ifs <;> first | rfl | linarith

theorem ex2Lin6_piece_5 {y : ℝ} (hy : 2 ≤ y) :
    ex2Lin6 y = (119 / 100) * (y - 2) + 261 / 100 := by
  unfold ex2Lin6; split_ifs <;> first | rfl | linarith

/-- Global `(71 / 50)`-Lipschitz continuity (`1.42 ≤ 1.5`) and continuity of `ex2Lin6` on `ℝ`. -/
theorem lipschitz_ex2Lin6 : LipschitzWith (71 / 50) ex2Lin6 := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  let K : Fin 6 → Set ℝ := fun i ↦ match i with
    | 0 => Iic (-2) | 1 => Icc (-2) (-1) | 2 => Icc (-1) 0
    | 3 => Icc 0 1 | 4 => Icc 1 2 | 5 => Ici 2
  have hcov : (univ : Set ℝ) ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin 6)), K i := fun z _ ↦ by
    simp only [mem_iUnion₂, Finset.mem_univ, exists_true_left]
    rcases le_or_gt z (-2) with h0 | h0
    · exact ⟨0, h0⟩
    · rcases le_or_gt z (-1) with h1 | h1
      · exact ⟨1, h0.le, h1⟩
      · rcases le_or_gt z 0 with h2 | h2
        · exact ⟨2, h1.le, h2⟩
        · rcases le_or_gt z 1 with h3 | h3
          · exact ⟨3, h2.le, h3⟩
          · rcases le_or_gt z 2 with h4 | h4
            · exact ⟨4, h3.le, h4⟩
            · exact ⟨5, h4.le⟩
  have hclosed : ∀ i ∈ (Finset.univ : Finset (Fin 6)), IsClosed (K i) := fun i _ ↦ by
    fin_cases i <;> simp only [K]
    exacts [isClosed_Iic, isClosed_Icc, isClosed_Icc, isClosed_Icc, isClosed_Icc, isClosed_Ici]
  have hloc : ∀ i ∈ (Finset.univ : Finset (Fin 6)), ∀ a ∈ univ ∩ K i, ∀ b ∈ univ ∩ K i,
      ‖ex2Lin6 b - ex2Lin6 a‖ ≤ (71 / 50 : ℝ) * ‖b - a‖ := fun i _ a ha b hb ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    fin_cases i <;>
      simp only [K, mem_inter_iff, mem_univ, true_and, mem_Iic, mem_Icc, mem_Ici] at ha hb
    · rw [ex2Lin6_piece_0 ha, ex2Lin6_piece_0 hb, show -(19 / 100) * (b + 3) + 4 / 5 -
          (-(19 / 100) * (a + 3) + 4 / 5) = -(19 / 100) * (b - a) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    · rw [ex2Lin6_piece_1 ha.1 ha.2, ex2Lin6_piece_1 hb.1 hb.2, show -(21 / 50) * (b + 2) +
          61 / 100 - (-(21 / 50) * (a + 2) + 61 / 100) = -(21 / 50) * (b - a) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    · rw [ex2Lin6_piece_2 ha.1 ha.2, ex2Lin6_piece_2 hb.1 hb.2, show -(19 / 100) * (b + 1) +
          19 / 100 - (-(19 / 100) * (a + 1) + 19 / 100) = -(19 / 100) * (b - a) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    · rw [ex2Lin6_piece_3 ha.1 ha.2, ex2Lin6_piece_3 hb.1 hb.2,
        show (119 / 100) * b - (119 / 100) * a = (119 / 100) * (b - a) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    · rw [ex2Lin6_piece_4 ha.1 ha.2, ex2Lin6_piece_4 hb.1 hb.2, show (71 / 50) * (b - 1) +
          119 / 100 - ((71 / 50) * (a - 1) + 119 / 100) = (71 / 50) * (b - a) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    · rw [ex2Lin6_piece_5 ha, ex2Lin6_piece_5 hb, show (119 / 100) * (b - 2) + 261 / 100 -
          ((119 / 100) * (a - 2) + 261 / 100) = (119 / 100) * (b - a) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  have hres := FiniteElement.norm_sub_le_of_finite_closed_cover convex_univ Finset.univ K ex2Lin6
    (by norm_num) hclosed hcov hloc (mem_univ y) (mem_univ x)
  simpa [Real.dist_eq, Real.norm_eq_abs, NNReal.coe_ofNat] using hres

theorem continuous_ex2Lin6 : Continuous ex2Lin6 := lipschitz_ex2Lin6.continuous

/-- Knot rounding discrepancy `|f(k) - Lin_6(k)| ≤ 1 / 250` at all 7 knots `k ∈ {-3,…,3}`. -/
theorem ex2Lin6_knot_error_le {k : ℤ} (hk1 : -3 ≤ k) (hk2 : k ≤ 3) :
    |ex2Nonlin (k : ℝ) - ex2Lin6 (k : ℝ)| ≤ 1 / 250 := by
  have h2l := Real.log_two_gt_d9; have h2u := Real.log_two_lt_d9
  have h5l := Real.log_five_gt_d9; have h5u := Real.log_five_lt_d9
  have h10 := Real.log_ten_eq
  interval_cases k <;> unfold ex2Nonlin
  · rw [Int.cast_neg, Int.cast_ofNat, ex2Lin6_piece_0 (by norm_num),
      show 1 + (-3 : ℝ) ^ 2 = 10 by norm_num, h10, abs_le]; constructor <;> linarith
  · rw [Int.cast_neg, Int.cast_ofNat, ex2Lin6_piece_0 (by norm_num),
      show 1 + (-2 : ℝ) ^ 2 = 5 by norm_num, abs_le]; constructor <;> linarith
  · rw [Int.cast_neg, Int.cast_one, ex2Lin6_piece_1 (by norm_num) (by norm_num),
      show 1 + (-1 : ℝ) ^ 2 = 2 by norm_num, abs_le]; constructor <;> linarith
  · rw [Int.cast_zero, ex2Lin6_piece_2 (by norm_num) (by norm_num)]; norm_num
  · rw [Int.cast_one, ex2Lin6_piece_3 (by norm_num) (by norm_num),
      show 1 + (1 : ℝ) ^ 2 = 2 by norm_num, abs_le]; constructor <;> linarith
  · rw [Int.cast_ofNat, ex2Lin6_piece_4 (by norm_num) (by norm_num),
      show 1 + (2 : ℝ) ^ 2 = 5 by norm_num, abs_le]; constructor <;> linarith
  · rw [Int.cast_ofNat, ex2Lin6_piece_5 (by norm_num),
      show 1 + (3 : ℝ) ^ 2 = 10 by norm_num, h10, abs_le]; constructor <;> linarith

/-- Uniform comparison between exact `ex2SimplexInterp` and rounded `ex2Lin6` on `[-3, 3]`,
yielding the total approximation error `|f(y) - Lin_6(y)| ≤ 64 / 250` (`0.256`). -/
theorem abs_ex2Nonlin_sub_ex2Lin6_le {y : ℝ} (hy : y ∈ Icc (-3 : ℝ) 3) :
    |ex2SimplexInterp (EuclideanSpace.single 0 y) - ex2Lin6 y| ≤ 1 / 250 ∧
    |ex2Nonlin y - ex2Lin6 y| ≤ 64 / 250 := by
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 y
  have hx : x 0 ∈ Icc (-3 : ℝ) 3 := by simpa [x] using hy
  obtain ⟨i, -, hi⟩ := mem_iUnion₂.mp (ex2Simplex_cover hx)
  have hyi : y ∈ Icc ((i : ℝ) - 3) ((i : ℝ) - 2) := by
    simpa [x, ex2Simplex_closedSimplex] using hi
  have hx0 : x 0 = y := by simp [x]
  set t : ℝ := y - ((i : ℝ) - 3)
  have ht0 : 0 ≤ t := sub_nonneg.mpr hyi.1
  have ht1 : t ≤ 1 := by linarith [hyi.2]
  have hlin : ex2Lin6 y = (1 - t) * ex2Lin6 ((i : ℝ) - 3) + t * ex2Lin6 ((i : ℝ) - 2) := by
    fin_cases i <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hyi ⊢
    · rw [ex2Lin6_piece_0 (by linarith [hyi.2]), ex2Lin6_piece_0 (by norm_num),
        ex2Lin6_piece_0 (by norm_num)]; simp only [t]; norm_num; ring
    · rw [ex2Lin6_piece_1 (by linarith [hyi.1]) (by linarith [hyi.2]),
        ex2Lin6_piece_0 (by norm_num), ex2Lin6_piece_1 (by norm_num) (by norm_num)]
      simp only [t]; norm_num; ring
    · rw [ex2Lin6_piece_2 (by linarith [hyi.1]) (by linarith [hyi.2]),
        ex2Lin6_piece_1 (by norm_num) (by norm_num), ex2Lin6_piece_2 (by norm_num) (by norm_num)]
      simp only [t]; norm_num; ring
    · rw [ex2Lin6_piece_3 (by linarith [hyi.1]) (by linarith [hyi.2]),
        ex2Lin6_piece_2 (by norm_num) (by norm_num), ex2Lin6_piece_3 (by norm_num) (by norm_num)]
      simp only [t]; norm_num; ring
    · rw [ex2Lin6_piece_4 (by linarith [hyi.1]) (by linarith [hyi.2]),
        ex2Lin6_piece_3 (by norm_num) (by norm_num), ex2Lin6_piece_4 (by norm_num) (by norm_num)]
      simp only [t]; norm_num; ring
    · rw [ex2Lin6_piece_5 (by linarith [hyi.1]), ex2Lin6_piece_4 (by norm_num) (by norm_num),
        ex2Lin6_piece_5 (by norm_num)]; simp only [t]; norm_num; ring
  have hk0 : |ex2Nonlin ((i : ℝ) - 3) - ex2Lin6 ((i : ℝ) - 3)| ≤ 1 / 250 := by
    simpa using ex2Lin6_knot_error_le (k := (i : ℤ) - 3) (by omega) (by omega)
  have hk1 : |ex2Nonlin ((i : ℝ) - 2) - ex2Lin6 ((i : ℝ) - 2)| ≤ 1 / 250 := by
    simpa using ex2Lin6_knot_error_le (k := (i : ℤ) - 2) (by omega) (by omega)
  have hs_le : |ex2SimplexInterp x - ex2Lin6 y| ≤ 1 / 250 := by
    rw [ex2SimplexInterp_eq_on_simplex i hi, ex2SimplexInterp_eq_barycentric i x, hx0, hlin,
      show (1 - t) * ex2Nonlin ((i : ℝ) - 3) + t * ex2Nonlin ((i : ℝ) - 2) -
        ((1 - t) * ex2Lin6 ((i : ℝ) - 3) + t * ex2Lin6 ((i : ℝ) - 2)) =
        (1 - t) * (ex2Nonlin ((i : ℝ) - 3) - ex2Lin6 ((i : ℝ) - 3)) +
        t * (ex2Nonlin ((i : ℝ) - 2) - ex2Lin6 ((i : ℝ) - 2)) by ring]
    calc _ ≤ |(1 - t) * (ex2Nonlin ((i : ℝ) - 3) - ex2Lin6 ((i : ℝ) - 3))| +
          |t * (ex2Nonlin ((i : ℝ) - 2) - ex2Lin6 ((i : ℝ) - 2))| := abs_add_le _ _
      _ = (1 - t) * |ex2Nonlin ((i : ℝ) - 3) - ex2Lin6 ((i : ℝ) - 3)| +
          t * |ex2Nonlin ((i : ℝ) - 2) - ex2Lin6 ((i : ℝ) - 2)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      _ ≤ (1 - t) * (1 / 250) + t * (1 / 250) := by gcongr
      _ = 1 / 250 := by ring
  have hex2 := (ex2SimplexInterp_error_bounds hx).2
  have htot : |ex2Nonlin y - ex2Lin6 y| ≤ 64 / 250 := by
    have htri := abs_add_le (ex2Nonlin1D x - ex2SimplexInterp x) (ex2SimplexInterp x - ex2Lin6 y)
    have heq : ex2Nonlin y - ex2Lin6 y =
        (ex2Nonlin1D x - ex2SimplexInterp x) + (ex2SimplexInterp x - ex2Lin6 y) := by
      simp [ex2Nonlin1D, hx0]
    rw [heq]; linarith [htri, hex2, hs_le]
  exact ⟨hs_le, htot⟩

end ExampleTwo

end Papers.arxiv_2501_00820
