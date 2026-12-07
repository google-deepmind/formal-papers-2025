module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. E. Feldman, "Berms without Calibration",
   arXiv:2510.15984 (v2), https://arxiv.org/abs/2510.15984, DOI:
   https://doi.org/10.21314/JOR.2025.015. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Module.Determinant
public import Papers.arxiv_2510_15984.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Midcurve Swaptions, Linearisation, and Implied Variance

Formalizes the Section 1 Jacobian simplification, linearisation assumption and Theorem 2, Gaussian
Esscher convexity adjustment example, and midcurve implied variance and correlation formulas of
K. E. Feldman, *Berms without Calibration* (`arXiv:2510.15984v2`).

## Main declarations

- `Papers.arxiv_2510_15984.midcurveCoordMap`, `linearisationWeight`: Scaled excess
  coordinates `(x - K) f(x, y), (y - K) g(x, y)` and simplified Jacobian weight.
- `Papers.arxiv_2510_15984.det_annuityJacobianMatrix_of_annuityRatio`,
  `hasFDerivAt_midcurveCoordMap`, `det_midcurveCoordFDeriv_of_annuityRatio`: Jacobian determinant
  simplification from `a * f = b * g + 1`.
- `Papers.arxiv_2510_15984.IsLinearisationDeformation`, `midcurve_linearisation_measure_map`,
  `midcurve_linearisation_valuation`, `midcurve_linearisation_valuation_approx`: Exact measure
  pushforward, payoff valuation equivalence, and `L¹` error bound under linearisation.
- `Papers.arxiv_2510_15984.gaussianEsscherTilt_eq_gaussianPDFReal`,
  `integral_gaussianEsscherTilt_eq_one_iff`, `numeraireMeasure_gaussianReal_esscher`: Gaussian
  Esscher convexity shift and unique normalization constant `μ = u₀ + σ² * δ / 2`.
- `Papers.arxiv_2510_15984.variance_forwardSwapRate_eq`,
  `midcurve_implied_variance_clear_denom`, `midcurve_zero_residual_vol_corr_iff`:
  Midcurve implied variance decomposition and zero-residual-volatility correlation formula.

## Source correspondence

- `Konstantin_Feldman_Berms_without_Calibration_Very_Final.tex`, Section 1: Jacobian change of
  variables (lines 110–148; Eq. (4) at lines 117–128, Eq. (5) at lines 130–143, Eq. (6) at
  lines 145–147), Modelling Assumption 1 (Eq. (7), lines 149–155), Example (Eq. (8),
  lines 157–166), Theorem 2 (lines 186–195), and Eq. (11) (lines 201–203); Section 2, Eq. (21)
  (lines 274–276).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2510_15984

open MeasureTheory ProbabilityTheory

open scoped NNReal Topology

public section

/-! ### 1. Annuity-Ratio Jacobian Simplification -/

/-- Scaled excess coordinates `\tilde{x}(x, y) = (x - K) f(x, y)` and
`\tilde{y}(x, y) = (y - K) g(x, y)` (Section 1, lines 112, 114). -/
@[nolint defsWithUnderscore]
noncomputable def midcurveCoordMap (K : ℝ) (f g : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - K) * f p.1 p.2, (p.2 - K) * g p.1 p.2)

/-- Definitional unfolding of `midcurveCoordMap`. -/
theorem midcurveCoordMap_def (K : ℝ) (f g : ℝ → ℝ → ℝ) :
    midcurveCoordMap K f g = fun p ↦ ((p.1 - K) * f p.1 p.2, (p.2 - K) * g p.1 p.2) := by
  with_unfolding_all rfl

/-- Evaluation of `midcurveCoordMap`. -/
@[simp, grind =]
theorem midcurveCoordMap_apply (K : ℝ) (f g : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    midcurveCoordMap K f g p = ((p.1 - K) * f p.1 p.2, (p.2 - K) * g p.1 p.2) := by
  with_unfolding_all rfl

/-- Under deterministic unit annuity ratios `f ≡ 1` and `g ≡ 1`, `midcurveCoordMap` reduces to
translation by `(-K, -K)`. -/
theorem midcurveCoordMap_deterministic (K : ℝ) (p : ℝ × ℝ) :
    midcurveCoordMap K (fun _ _ ↦ 1) (fun _ _ ↦ 1) p = (p.1 - K, p.2 - K) := by
  simp

/-- The `2 × 2` Jacobian matrix of `(x, y) ↦ ((x - K) f(x, y), (y - K) g(x, y))`
(Section 1, line 136). -/
@[nolint defsWithUnderscore]
noncomputable def annuityJacobianMatrix (K : ℝ) (f g fx fy gx gy : ℝ → ℝ → ℝ) (x y : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => f x y + (x - K) * fx x y | 0, 1 => (y - K) * gx x y
    | 1, 0 => (x - K) * fy x y       | 1, 1 => g x y + (y - K) * gy x y

/-- Definitional unfolding of `annuityJacobianMatrix`. -/
theorem annuityJacobianMatrix_def (K : ℝ) (f g fx fy gx gy : ℝ → ℝ → ℝ) (x y : ℝ) :
    annuityJacobianMatrix K f g fx fy gx gy x y =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => f x y + (x - K) * fx x y | 0, 1 => (y - K) * gx x y
        | 1, 0 => (x - K) * fy x y       | 1, 1 => g x y + (y - K) * gy x y := by
  with_unfolding_all rfl

/-- Simplified Jacobian weight
`f(x, y) g(x, y) (1 + (x - K) f_x(x, y) / f(x, y) + (y - K) g_y(x, y) / g(x, y))`
(Section 1, Eq. (5), line 142). -/
@[nolint defsWithUnderscore]
noncomputable def linearisationWeight (K : ℝ) (f g fx gy : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  f x y * g x y * (1 + (x - K) * (fx x y / f x y) + (y - K) * (gy x y / g x y))

/-- Definitional unfolding of `linearisationWeight`. -/
theorem linearisationWeight_def (K : ℝ) (f g fx gy : ℝ → ℝ → ℝ) :
    linearisationWeight K f g fx gy = fun x y ↦
      f x y * g x y * (1 + (x - K) * (fx x y / f x y) + (y - K) * (gy x y / g x y)) := by
  with_unfolding_all rfl

/-- Evaluation of `linearisationWeight`. -/
@[simp, grind =]
theorem linearisationWeight_apply (K : ℝ) (f g fx gy : ℝ → ℝ → ℝ) (x y : ℝ) :
    linearisationWeight K f g fx gy x y =
      f x y * g x y * (1 + (x - K) * (fx x y / f x y) + (y - K) * (gy x y / g x y)) := by
  with_unfolding_all rfl

/-- Polynomial expansion of `linearisationWeight` when `f x y ≠ 0` and `g x y ≠ 0`. -/
theorem linearisationWeight_eq_poly (K : ℝ) (f g fx gy : ℝ → ℝ → ℝ) {x y : ℝ}
    (hf : f x y ≠ 0) (hg : g x y ≠ 0) :
    linearisationWeight K f g fx gy x y =
      f x y * g x y + (x - K) * fx x y * g x y + (y - K) * f x y * gy x y := by
  rw [linearisationWeight_apply]; field_simp

/-- Under deterministic annuity ratios `f ≡ 1`, `g ≡ 1` with zero partials, the weight is `1`. -/
theorem linearisationWeight_deterministic (K x y : ℝ) :
    linearisationWeight K (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) x y = 1 := by
  simp

/-- Differentiating `a * f u y = b * g u y + 1` in `u` at `x` yields `a * fx = b * gx`. -/
theorem mul_deriv_fst_eq_of_annuityRatio {a b x y fx gx : ℝ} {f g : ℝ → ℝ → ℝ}
    (hrel : ∀ᶠ u in 𝓝 x, a * f u y = b * g u y + 1)
    (hf : HasDerivAt (fun u ↦ f u y) fx x) (hg : HasDerivAt (fun u ↦ g u y) gx x) :
    a * fx = b * gx :=
  (hf.const_mul a).unique (((hg.const_mul b).add_const 1).congr_of_eventuallyEq hrel)

/-- Differentiating `a * f x v = b * g x v + 1` in `v` at `y` yields `a * fy = b * gy`. -/
theorem mul_deriv_snd_eq_of_annuityRatio {a b x y fy gy : ℝ} {f g : ℝ → ℝ → ℝ}
    (hrel : ∀ᶠ v in 𝓝 y, a * f x v = b * g x v + 1)
    (hf : HasDerivAt (fun v ↦ f x v) fy y) (hg : HasDerivAt (fun v ↦ g x v) gy y) :
    a * fy = b * gy :=
  (hf.const_mul a).unique (((hg.const_mul b).add_const 1).congr_of_eventuallyEq hrel)

/-- Under `a * f = b * g + 1` near `(x, y)` with `a ≠ 0`, `fx * gy - fy * gx = 0`. -/
theorem partial_cross_det_eq_zero_of_hasDerivAt {a b x y fx fy gx gy : ℝ} {f g : ℝ → ℝ → ℝ}
    (ha : a ≠ 0) (hrelx : ∀ᶠ u in 𝓝 x, a * f u y = b * g u y + 1)
    (hrely : ∀ᶠ v in 𝓝 y, a * f x v = b * g x v + 1)
    (hfx : HasDerivAt (fun u ↦ f u y) fx x) (hfy : HasDerivAt (fun v ↦ f x v) fy y)
    (hgx : HasDerivAt (fun u ↦ g u y) gx x) (hgy : HasDerivAt (fun v ↦ g x v) gy y) :
    fx * gy - fy * gx = 0 := by
  have hx := mul_deriv_fst_eq_of_annuityRatio hrelx hfx hgx
  have hy := mul_deriv_snd_eq_of_annuityRatio hrely hfy hgy
  have hmul : a * (fx * gy - fy * gx) = 0 := by
    calc a * (fx * gy - fy * gx) = (a * fx) * gy - (a * fy) * gx := by ring
      _ = (b * gx) * gy - (b * gy) * gx := by rw [hx, hy]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_left ha

/-- Explicit expansion of the `2 × 2` Jacobian determinant (Section 1, line 141). -/
theorem det_annuityJacobianMatrix_eq (K : ℝ) (f g fx fy gx gy : ℝ → ℝ → ℝ) (x y : ℝ) :
    (annuityJacobianMatrix K f g fx fy gx gy x y).det =
      f x y * g x y + (x - K) * fx x y * g x y + (y - K) * f x y * gy x y +
        (x - K) * (y - K) * (fx x y * gy x y - fy x y * gx x y) := by
  rw [annuityJacobianMatrix_def, Matrix.det_fin_two]; dsimp; ring

/-- Simplification of the `2 × 2` Jacobian determinant under `a * f = b * g + 1`
(Section 1, Eq. (5), line 142). -/
theorem det_annuityJacobianMatrix_of_annuityRatio (K : ℝ) (f g fx fy gx gy : ℝ → ℝ → ℝ)
    {a b x y : ℝ} (ha : a ≠ 0)
    (hrelx : ∀ᶠ u in 𝓝 x, a * f u y = b * g u y + 1)
    (hrely : ∀ᶠ v in 𝓝 y, a * f x v = b * g x v + 1)
    (hfx : HasDerivAt (fun u ↦ f u y) (fx x y) x) (hfy : HasDerivAt (fun v ↦ f x v) (fy x y) y)
    (hgx : HasDerivAt (fun u ↦ g u y) (gx x y) x) (hgy : HasDerivAt (fun v ↦ g x v) (gy x y) y)
    (hf_ne : f x y ≠ 0) (hg_ne : g x y ≠ 0) :
    (annuityJacobianMatrix K f g fx fy gx gy x y).det = linearisationWeight K f g fx gy x y := by
  have hcross := partial_cross_det_eq_zero_of_hasDerivAt ha hrelx hrely hfx hfy hgx hgy
  rw [det_annuityJacobianMatrix_eq, hcross, mul_zero, add_zero,
    linearisationWeight_eq_poly K f g fx gy hf_ne hg_ne]

/-- Under deterministic annuity ratios `f ≡ 1`, `g ≡ 1`, the Jacobian matrix determinant is `1`. -/
theorem det_annuityJacobianMatrix_deterministic (K x y : ℝ) :
    (annuityJacobianMatrix K (fun _ _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) x y).det = 1 := by
  rw [det_annuityJacobianMatrix_eq]; ring

/-- Fréchet derivative linear map of `midcurveCoordMap K f g` at `p = (x, y)` induced by
derivatives `Df` and `Dg` of `Function.uncurry f` and `Function.uncurry g`. -/
@[nolint defsWithUnderscore]
noncomputable def midcurveCoordFDeriv (K : ℝ) (f g : ℝ → ℝ → ℝ) (Df Dg : ℝ × ℝ →L[ℝ] ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((f p.1 p.2 + (p.1 - K) * Df (1, 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((p.1 - K) * Df (0, 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (((p.2 - K) * Dg (1, 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (g p.1 p.2 + (p.2 - K) * Dg (0, 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Definitional unfolding of `midcurveCoordFDeriv`. -/
theorem midcurveCoordFDeriv_def (K : ℝ) (f g : ℝ → ℝ → ℝ) (Df Dg : ℝ × ℝ →L[ℝ] ℝ) (p : ℝ × ℝ) :
    midcurveCoordFDeriv K f g Df Dg p =
      ((f p.1 p.2 + (p.1 - K) * Df (1, 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((p.1 - K) * Df (0, 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (((p.2 - K) * Dg (1, 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (g p.1 p.2 + (p.2 - K) * Dg (0, 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  with_unfolding_all rfl

private lemma clm_prod_basis_eq (L : ℝ × ℝ →L[ℝ] ℝ) (h : ℝ × ℝ) :
    L h = L (1, 0) * h.1 + L (0, 1) * h.2 := by
  have hdecomp : h = h.1 • ((1 : ℝ), (0 : ℝ)) + h.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- `midcurveCoordFDeriv` is the Fréchet derivative of `midcurveCoordMap` at `p`. -/
theorem hasFDerivAt_midcurveCoordMap {K : ℝ} {f g : ℝ → ℝ → ℝ} {Df Dg : ℝ × ℝ →L[ℝ] ℝ}
    {p : ℝ × ℝ} (hf : HasFDerivAt (Function.uncurry f) Df p)
    (hg : HasFDerivAt (Function.uncurry g) Dg p) :
    HasFDerivAt (midcurveCoordMap K f g) (midcurveCoordFDeriv K f g Df Dg p) p := by
  have h1 : (p.1 - K) • Df + f p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ =
      (f p.1 p.2 + (p.1 - K) * Df (1, 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((p.1 - K) * Df (0, 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [clm_prod_basis_eq Df h]; ring
  have h2 : (p.2 - K) • Dg + g p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ =
      ((p.2 - K) * Dg (1, 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (g p.1 p.2 + (p.2 - K) * Dg (0, 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [clm_prod_basis_eq Dg h]; ring
  rw [midcurveCoordMap_def, midcurveCoordFDeriv_def, ← h1, ← h2]
  exact ((hasFDerivAt_fst.sub_const K).mul hf).prodMk ((hasFDerivAt_snd.sub_const K).mul hg)

/-- Determinant of `midcurveCoordFDeriv` in terms of basis partial derivatives. -/
theorem det_midcurveCoordFDeriv_eq (K : ℝ) (f g : ℝ → ℝ → ℝ) (Df Dg : ℝ × ℝ →L[ℝ] ℝ)
    (p : ℝ × ℝ) :
    (midcurveCoordFDeriv K f g Df Dg p).det =
      f p.1 p.2 * g p.1 p.2 + (p.1 - K) * Df (1, 0) * g p.1 p.2 +
        (p.2 - K) * f p.1 p.2 * Dg (0, 1) +
        (p.1 - K) * (p.2 - K) * (Df (1, 0) * Dg (0, 1) - Df (0, 1) * Dg (1, 0)) := by
  rw [midcurveCoordFDeriv_def, ← Matrix.toLin_finTwoProd_toContinuousLinearMap,
    LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

/-- Extracting the `x`-partial derivative `HasDerivAt` from a Fréchet derivative on `ℝ × ℝ`. -/
theorem hasDerivAt_fst_of_hasFDerivAt {f : ℝ → ℝ → ℝ} {Df : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt (Function.uncurry f) Df p) :
    HasDerivAt (fun u ↦ f u p.2) (Df (1, 0)) p.1 := by
  simpa [Function.comp_def, Function.uncurry] using
    hf.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

/-- Extracting the `y`-partial derivative `HasDerivAt` from a Fréchet derivative on `ℝ × ℝ`. -/
theorem hasDerivAt_snd_of_hasFDerivAt {f : ℝ → ℝ → ℝ} {Df : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt (Function.uncurry f) Df p) :
    HasDerivAt (fun v ↦ f p.1 v) (Df (0, 1)) p.2 := by
  simpa [Function.comp_def, Function.uncurry] using
    hf.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

/-- Under `a * f = b * g + 1` near `p` with `a ≠ 0`, `(midcurveCoordFDeriv ...).det` equals
`linearisationWeight`. -/
theorem det_midcurveCoordFDeriv_of_annuityRatio {K a b : ℝ} {f g fx gy : ℝ → ℝ → ℝ}
    {Df Dg : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ} (ha : a ≠ 0)
    (hrel : ∀ᶠ q in 𝓝 p, a * f q.1 q.2 = b * g q.1 q.2 + 1)
    (hf : HasFDerivAt (Function.uncurry f) Df p) (hg : HasFDerivAt (Function.uncurry g) Dg p)
    (hfx : fx p.1 p.2 = Df (1, 0)) (hgy : gy p.1 p.2 = Dg (0, 1))
    (hf_ne : f p.1 p.2 ≠ 0) (hg_ne : g p.1 p.2 ≠ 0) :
    (midcurveCoordFDeriv K f g Df Dg p).det = linearisationWeight K f g fx gy p.1 p.2 := by
  have hrelx : ∀ᶠ u in 𝓝 p.1, a * f u p.2 = b * g u p.2 + 1 :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hrel
  have hrely : ∀ᶠ v in 𝓝 p.2, a * f p.1 v = b * g p.1 v + 1 :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hrel
  have hcross := partial_cross_det_eq_zero_of_hasDerivAt ha hrelx hrely
    (hasDerivAt_fst_of_hasFDerivAt hf) (hasDerivAt_snd_of_hasFDerivAt hf)
    (hasDerivAt_fst_of_hasFDerivAt hg) (hasDerivAt_snd_of_hasFDerivAt hg)
  rw [det_midcurveCoordFDeriv_eq, hcross, mul_zero, add_zero, ← hfx, ← hgy,
    linearisationWeight_eq_poly K f g fx gy hf_ne hg_ne]

/-! ### 2. Linearisation Assumption and Theorem 2 -/

/-- Bivariate copula-modulated product density
`\Psi(\mathrm{cdf}_1(x), \mathrm{cdf}_2(y)) \cdot \mathrm{pdf}_1(x) \cdot \mathrm{pdf}_2(y)`. -/
@[nolint defsWithUnderscore]
noncomputable def copulaJointPDF (Ψ : ℝ → ℝ → ℝ) (cdf₁ cdf₂ pdf₁ pdf₂ : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  Ψ (cdf₁ p.1) (cdf₂ p.2) * pdf₁ p.1 * pdf₂ p.2

/-- Definitional unfolding of `copulaJointPDF`. -/
theorem copulaJointPDF_def (Ψ : ℝ → ℝ → ℝ) (cdf₁ cdf₂ pdf₁ pdf₂ : ℝ → ℝ) :
    copulaJointPDF Ψ cdf₁ cdf₂ pdf₁ pdf₂ =
      fun p ↦ Ψ (cdf₁ p.1) (cdf₂ p.2) * pdf₁ p.1 * pdf₂ p.2 := by
  with_unfolding_all rfl

/-- Evaluation of `copulaJointPDF`. -/
@[simp, grind =]
theorem copulaJointPDF_apply (Ψ : ℝ → ℝ → ℝ) (cdf₁ cdf₂ pdf₁ pdf₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    copulaJointPDF Ψ cdf₁ cdf₂ pdf₁ pdf₂ p = Ψ (cdf₁ p.1) (cdf₂ p.2) * pdf₁ p.1 * pdf₂ p.2 := by
  with_unfolding_all rfl

/-- Exact linearisation relation (Section 1, Modelling Assumption 1, Eq. (7), line 151): on `s`,
the deformed copula joint density at `midcurveCoordMap K f g p` equals the underlying copula
joint density divided by `linearisationWeight`. -/
@[nolint defsWithUnderscore]
def IsLinearisationDeformation (s : Set (ℝ × ℝ)) (K : ℝ) (f g fx gy : ℝ → ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ)
    (cdf_e cdf_s pdf_e pdf_s tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s : ℝ → ℝ) : Prop :=
  ∀ p ∈ s,
    copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p / linearisationWeight K f g fx gy p.1 p.2 =
      copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s (midcurveCoordMap K f g p)

/-- Characterization of `IsLinearisationDeformation`. -/
@[simp, grind =]
theorem isLinearisationDeformation_iff (s : Set (ℝ × ℝ)) (K : ℝ) (f g fx gy : ℝ → ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ)
    (cdf_e cdf_s pdf_e pdf_s tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s : ℝ → ℝ) :
    IsLinearisationDeformation s K f g fx gy Ψ
        cdf_e cdf_s pdf_e pdf_s tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s ↔
      ∀ p ∈ s,
        copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p / linearisationWeight K f g fx gy p.1 p.2 =
          copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s
            (midcurveCoordMap K f g p) := by
  with_unfolding_all rfl

section Linearisation

local instance instIsAddHaarMeasureProdReal : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _

variable {s : Set (ℝ × ℝ)} {K a b : ℝ} {f g fx gy : ℝ → ℝ → ℝ}
  {Df Dg : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {Ψ : ℝ → ℝ → ℝ}
  {cdf_e cdf_s pdf_e pdf_s tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s : ℝ → ℝ}

private lemma midcurveCoordMap_hasFDerivWithinAt_and_det (ha : a ≠ 0)
    (hrel : ∀ p ∈ s, ∀ᶠ q in 𝓝 p, a * f q.1 q.2 = b * g q.1 q.2 + 1)
    (hf_deriv : ∀ p ∈ s, HasFDerivAt (Function.uncurry f) (Df p) p)
    (hg_deriv : ∀ p ∈ s, HasFDerivAt (Function.uncurry g) (Dg p) p)
    (hfx : ∀ p ∈ s, fx p.1 p.2 = Df p (1, 0)) (hgy : ∀ p ∈ s, gy p.1 p.2 = Dg p (0, 1))
    (hf_ne : ∀ p ∈ s, f p.1 p.2 ≠ 0) (hg_ne : ∀ p ∈ s, g p.1 p.2 ≠ 0)
    (hw_pos : ∀ p ∈ s, 0 < linearisationWeight K f g fx gy p.1 p.2) :
    (∀ p ∈ s, HasFDerivWithinAt (midcurveCoordMap K f g)
        (midcurveCoordFDeriv K f g (Df p) (Dg p) p) s p) ∧
      (∀ p ∈ s, |(midcurveCoordFDeriv K f g (Df p) (Dg p) p).det| =
        linearisationWeight K f g fx gy p.1 p.2) :=
  ⟨fun p hp ↦ (hasFDerivAt_midcurveCoordMap (hf_deriv p hp)
      (hg_deriv p hp)).hasFDerivWithinAt,
   fun p hp ↦ by
     rw [det_midcurveCoordFDeriv_of_annuityRatio ha (hrel p hp) (hf_deriv p hp) (hg_deriv p hp)
       (hfx p hp) (hgy p hp) (hf_ne p hp) (hg_ne p hp), abs_of_pos (hw_pos p hp)]⟩

private lemma linearisation_weight_mul_eq
    (hw_pos : ∀ p ∈ s, 0 < linearisationWeight K f g fx gy p.1 p.2)
    (hdef : IsLinearisationDeformation s K f g fx gy Ψ
      cdf_e cdf_s pdf_e pdf_s tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s) :
    ∀ p ∈ s, linearisationWeight K f g fx gy p.1 p.2 *
        copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s (midcurveCoordMap K f g p) =
      copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p := fun p hp ↦ by
  rw [← (isLinearisationDeformation_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hdef p hp]
  exact mul_div_cancel₀ _ (hw_pos p hp).ne'

/-- Measure-pushforward form of the linearisation valuation theorem: pushing forward the
underlying copula measure on `s` along `midcurveCoordMap K f g` yields the deformed copula
measure on `midcurveCoordMap K f g '' s`. -/
theorem midcurve_linearisation_measure_map (hs : MeasurableSet s) (ha : a ≠ 0)
    (hT_meas : Measurable (midcurveCoordMap K f g)) (hinj : Set.InjOn (midcurveCoordMap K f g) s)
    (hrel : ∀ p ∈ s, ∀ᶠ q in 𝓝 p, a * f q.1 q.2 = b * g q.1 q.2 + 1)
    (hf_deriv : ∀ p ∈ s, HasFDerivAt (Function.uncurry f) (Df p) p)
    (hg_deriv : ∀ p ∈ s, HasFDerivAt (Function.uncurry g) (Dg p) p)
    (hfx : ∀ p ∈ s, fx p.1 p.2 = Df p (1, 0)) (hgy : ∀ p ∈ s, gy p.1 p.2 = Dg p (0, 1))
    (hf_ne : ∀ p ∈ s, f p.1 p.2 ≠ 0) (hg_ne : ∀ p ∈ s, g p.1 p.2 ≠ 0)
    (hw_pos : ∀ p ∈ s, 0 < linearisationWeight K f g fx gy p.1 p.2)
    (h_nonneg : ∀ p ∈ s, 0 ≤ copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p)
    (hdef : IsLinearisationDeformation s K f g fx gy Ψ
      cdf_e cdf_s pdf_e pdf_s tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s) :
    (numeraireMeasure (volume.restrict s)
        (copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s)).map (midcurveCoordMap K f g) =
      numeraireMeasure (volume.restrict (midcurveCoordMap K f g '' s))
        (copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s) := by
  obtain ⟨hT_deriv, hdet⟩ := midcurveCoordMap_hasFDerivWithinAt_and_det
    ha hrel hf_deriv hg_deriv hfx hgy hf_ne hg_ne hw_pos
  have hmul := linearisation_weight_mul_eq hw_pos hdef
  ext B hB
  rw [Measure.map_apply hT_meas hB, numeraireMeasure_def, numeraireMeasure_def,
    withDensity_apply _ (hT_meas hB), withDensity_apply _ hB,
    Measure.restrict_restrict (hT_meas hB), Measure.restrict_restrict hB,
    Set.inter_comm B _, ← Set.image_inter_preimage, Set.inter_comm (midcurveCoordMap K f g ⁻¹' B),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hs.inter (hT_meas hB))
      (fun p hp ↦ (hT_deriv p hp.1).mono Set.inter_subset_left) (hinj.mono Set.inter_subset_left)]
  refine setLIntegral_congr_fun (hs.inter (hT_meas hB)) fun p hp ↦ ?_
  have hnonneg_d : 0 ≤ copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s
      (midcurveCoordMap K f g p) := by
    rw [← (isLinearisationDeformation_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hdef p hp.1]
    exact div_nonneg (h_nonneg p hp.1) (hw_pos p hp.1).le
  rw [hdet p hp.1, ← ENNReal.ofReal_mul (hw_pos p hp.1).le, hmul p hp.1]

/-- Under the exact linearisation assumption, any payoff `Φ (a * tildeX, b * tildeY)` integrated
against the underlying copula density on `s` equals the integral of `Φ (a * u, b * v)` against
the deformed copula density on `midcurveCoordMap K f g '' s`. -/
theorem midcurve_linearisation_valuation (hs : MeasurableSet s) (Φ : ℝ → ℝ → ℝ) (ha : a ≠ 0)
    (hinj : Set.InjOn (midcurveCoordMap K f g) s)
    (hrel : ∀ p ∈ s, ∀ᶠ q in 𝓝 p, a * f q.1 q.2 = b * g q.1 q.2 + 1)
    (hf_deriv : ∀ p ∈ s, HasFDerivAt (Function.uncurry f) (Df p) p)
    (hg_deriv : ∀ p ∈ s, HasFDerivAt (Function.uncurry g) (Dg p) p)
    (hfx : ∀ p ∈ s, fx p.1 p.2 = Df p (1, 0)) (hgy : ∀ p ∈ s, gy p.1 p.2 = Dg p (0, 1))
    (hf_ne : ∀ p ∈ s, f p.1 p.2 ≠ 0) (hg_ne : ∀ p ∈ s, g p.1 p.2 ≠ 0)
    (hw_pos : ∀ p ∈ s, 0 < linearisationWeight K f g fx gy p.1 p.2)
    (hdef : IsLinearisationDeformation s K f g fx gy Ψ
      cdf_e cdf_s pdf_e pdf_s tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s) :
    (∫ p in s, Φ (a * (midcurveCoordMap K f g p).1) (b * (midcurveCoordMap K f g p).2) *
        copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p) =
      ∫ q in midcurveCoordMap K f g '' s, Φ (a * q.1) (b * q.2) *
        copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s q := by
  obtain ⟨hT_deriv, hdet⟩ := midcurveCoordMap_hasFDerivWithinAt_and_det
    ha hrel hf_deriv hg_deriv hfx hgy hf_ne hg_ne hw_pos
  have hmul := linearisation_weight_mul_eq hw_pos hdef
  symm
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hT_deriv hinj
    (fun q ↦ Φ (a * q.1) (b * q.2) *
      copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s q)]
  refine setIntegral_congr_fun hs fun p hp ↦ ?_
  rw [smul_eq_mul, hdet p hp, mul_left_comm, hmul p hp, mul_comm]

/-- Measure-integral version of the linearisation valuation theorem using `numeraireMeasure`. -/
theorem midcurve_linearisation_integral_numeraireMeasure (hs : MeasurableSet s) (Φ : ℝ → ℝ → ℝ)
    (ha : a ≠ 0) (hT_meas : Measurable (midcurveCoordMap K f g))
    (hinj : Set.InjOn (midcurveCoordMap K f g) s)
    (hrel : ∀ p ∈ s, ∀ᶠ q in 𝓝 p, a * f q.1 q.2 = b * g q.1 q.2 + 1)
    (hf_deriv : ∀ p ∈ s, HasFDerivAt (Function.uncurry f) (Df p) p)
    (hg_deriv : ∀ p ∈ s, HasFDerivAt (Function.uncurry g) (Dg p) p)
    (hfx : ∀ p ∈ s, fx p.1 p.2 = Df p (1, 0)) (hgy : ∀ p ∈ s, gy p.1 p.2 = Dg p (0, 1))
    (hf_ne : ∀ p ∈ s, f p.1 p.2 ≠ 0) (hg_ne : ∀ p ∈ s, g p.1 p.2 ≠ 0)
    (hw_pos : ∀ p ∈ s, 0 < linearisationWeight K f g fx gy p.1 p.2)
    (h_nonneg : ∀ p ∈ s, 0 ≤ copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p)
    (hΦ_aesm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ Φ (a * q.1) (b * q.2))
      (numeraireMeasure (volume.restrict (midcurveCoordMap K f g '' s))
        (copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s)))
    (hdef : IsLinearisationDeformation s K f g fx gy Ψ
      cdf_e cdf_s pdf_e pdf_s tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s) :
    (∫ p, Φ (a * (midcurveCoordMap K f g p).1) (b * (midcurveCoordMap K f g p).2)
        ∂(numeraireMeasure (volume.restrict s)
          (copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s))) =
      ∫ q, Φ (a * q.1) (b * q.2)
        ∂(numeraireMeasure (volume.restrict (midcurveCoordMap K f g '' s))
          (copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s)) := by
  have hmap := midcurve_linearisation_measure_map hs ha hT_meas hinj hrel hf_deriv hg_deriv
    hfx hgy hf_ne hg_ne hw_pos h_nonneg hdef
  rw [← hmap, integral_map hT_meas.aemeasurable (hmap ▸ hΦ_aesm)]

/-- Quantitative `L¹` error bound for the approximate linearisation relation
(Section 1, Modelling Assumption 1, Eq. (7), line 151). -/
theorem midcurve_linearisation_valuation_approx (hs : MeasurableSet s) {M ε : ℝ} (Φ : ℝ → ℝ → ℝ)
    (ha : a ≠ 0) (hinj : Set.InjOn (midcurveCoordMap K f g) s)
    (hrel : ∀ p ∈ s, ∀ᶠ q in 𝓝 p, a * f q.1 q.2 = b * g q.1 q.2 + 1)
    (hf_deriv : ∀ p ∈ s, HasFDerivAt (Function.uncurry f) (Df p) p)
    (hg_deriv : ∀ p ∈ s, HasFDerivAt (Function.uncurry g) (Dg p) p)
    (hfx : ∀ p ∈ s, fx p.1 p.2 = Df p (1, 0)) (hgy : ∀ p ∈ s, gy p.1 p.2 = Dg p (0, 1))
    (hf_ne : ∀ p ∈ s, f p.1 p.2 ≠ 0) (hg_ne : ∀ p ∈ s, g p.1 p.2 ≠ 0)
    (hw_pos : ∀ p ∈ s, 0 < linearisationWeight K f g fx gy p.1 p.2)
    (hM_nonneg : 0 ≤ M) (hM : ∀ q ∈ midcurveCoordMap K f g '' s, |Φ (a * q.1) (b * q.2)| ≤ M)
    (hIntU : IntegrableOn (fun p ↦ Φ (a * (midcurveCoordMap K f g p).1)
      (b * (midcurveCoordMap K f g p).2) * copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p) s)
    (hIntD : IntegrableOn (fun q ↦ Φ (a * q.1) (b * q.2) *
      copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s q)
      (midcurveCoordMap K f g '' s))
    (hIntErr : IntegrableOn (fun p ↦ |copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p -
      linearisationWeight K f g fx gy p.1 p.2 * copulaJointPDF Ψ tildeCdf_e tildeCdf_s
        tildePdf_e tildePdf_s (midcurveCoordMap K f g p)|) s)
    (hErr : (∫ p in s, |copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p -
      linearisationWeight K f g fx gy p.1 p.2 * copulaJointPDF Ψ tildeCdf_e tildeCdf_s
        tildePdf_e tildePdf_s (midcurveCoordMap K f g p)|) ≤ ε) :
    |(∫ p in s, Φ (a * (midcurveCoordMap K f g p).1) (b * (midcurveCoordMap K f g p).2) *
          copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p) -
        (∫ q in midcurveCoordMap K f g '' s, Φ (a * q.1) (b * q.2) *
          copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s q)| ≤ M * ε := by
  obtain ⟨hT_deriv, hdet⟩ := midcurveCoordMap_hasFDerivWithinAt_and_det
    ha hrel hf_deriv hg_deriv hfx hgy hf_ne hg_ne hw_pos
  have hIntPull : IntegrableOn (fun p ↦ linearisationWeight K f g fx gy p.1 p.2 *
      (Φ (a * (midcurveCoordMap K f g p).1) (b * (midcurveCoordMap K f g p).2) *
        copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s
          (midcurveCoordMap K f g p))) s :=
    ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hT_deriv hinj
      (fun q ↦ Φ (a * q.1) (b * q.2) *
        copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s q)).mp hIntD).congr_fun
      (fun p hp ↦ by dsimp only; rw [smul_eq_mul, hdet p hp]) hs
  have hpull_eq :
      (∫ q in midcurveCoordMap K f g '' s, Φ (a * q.1) (b * q.2) *
          copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s q) =
        ∫ p in s, linearisationWeight K f g fx gy p.1 p.2 *
          (Φ (a * (midcurveCoordMap K f g p).1) (b * (midcurveCoordMap K f g p).2) *
            copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s
              (midcurveCoordMap K f g p)) := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hT_deriv hinj]
    exact setIntegral_congr_fun hs fun p hp ↦ by rw [smul_eq_mul, hdet p hp]
  rw [hpull_eq, ← integral_sub hIntU hIntPull]
  have hle :
      ‖∫ p in s, Φ (a * (midcurveCoordMap K f g p).1) (b * (midcurveCoordMap K f g p).2) *
            copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p -
          linearisationWeight K f g fx gy p.1 p.2 *
            (Φ (a * (midcurveCoordMap K f g p).1) (b * (midcurveCoordMap K f g p).2) *
              copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s
                (midcurveCoordMap K f g p))‖ ≤
        ∫ p in s, M * |copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p -
          linearisationWeight K f g fx gy p.1 p.2 *
            copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s
              (midcurveCoordMap K f g p)| := by
    refine norm_integral_le_of_norm_le (hIntErr.const_mul M)
      ((ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall fun p hp ↦ ?_))
    have hfact :
        Φ (a * (midcurveCoordMap K f g p).1) (b * (midcurveCoordMap K f g p).2) *
              copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p -
            linearisationWeight K f g fx gy p.1 p.2 *
              (Φ (a * (midcurveCoordMap K f g p).1) (b * (midcurveCoordMap K f g p).2) *
                copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s
                  (midcurveCoordMap K f g p)) =
          Φ (a * (midcurveCoordMap K f g p).1) (b * (midcurveCoordMap K f g p).2) *
            (copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p -
              linearisationWeight K f g fx gy p.1 p.2 *
                copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s
                  (midcurveCoordMap K f g p)) := by ring
    rw [Real.norm_eq_abs, hfact, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM _ ⟨p, hp, rfl⟩) (abs_nonneg _)
  rw [Real.norm_eq_abs, integral_const_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hErr hM_nonneg)

end Linearisation

/-- Joint non-vacuity witness showing that `IsLinearisationDeformation` and all hypotheses of
`midcurve_linearisation_measure_map` and `midcurve_linearisation_valuation` hold simultaneously
with nontrivial scaling `f ≡ 3 / 2`, `g ≡ 2`, weight `3 ≠ 1`, and strictly positive Gaussian
densities. -/
theorem midcurve_linearisation_nonvacuity :
    ∃ (s : Set (ℝ × ℝ)) (K a b : ℝ) (f g fx gy : ℝ → ℝ → ℝ)
      (Df Dg : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)) (Ψ : ℝ → ℝ → ℝ)
      (cdf_e cdf_s pdf_e pdf_s tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s : ℝ → ℝ),
      MeasurableSet s ∧ a ≠ 0 ∧ Measurable (midcurveCoordMap K f g) ∧
      Set.InjOn (midcurveCoordMap K f g) s ∧
      (∀ p ∈ s, ∀ᶠ q in 𝓝 p, a * f q.1 q.2 = b * g q.1 q.2 + 1) ∧
      (∀ p ∈ s, HasFDerivAt (Function.uncurry f) (Df p) p) ∧
      (∀ p ∈ s, HasFDerivAt (Function.uncurry g) (Dg p) p) ∧
      (∀ p ∈ s, fx p.1 p.2 = Df p (1, 0)) ∧
      (∀ p ∈ s, gy p.1 p.2 = Dg p (0, 1)) ∧
      (∀ p ∈ s, f p.1 p.2 ≠ 0) ∧ (∀ p ∈ s, g p.1 p.2 ≠ 0) ∧
      (∀ p ∈ s, 0 < linearisationWeight K f g fx gy p.1 p.2) ∧
      (∀ p ∈ s, 0 < copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p) ∧
      IsLinearisationDeformation s K f g fx gy Ψ
        cdf_e cdf_s pdf_e pdf_s tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s := by
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 3 / 2
  let g : ℝ → ℝ → ℝ := fun _ _ ↦ 2
  let fx : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let gy : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let pdf : ℝ → ℝ := stdNormalPDF
  let cdf_fn : ℝ → ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
  let tPdf_e : ℝ → ℝ := fun u ↦ (2 / 3) * pdf ((2 / 3) * u + 1)
  let tPdf_s : ℝ → ℝ := fun v ↦ (1 / 2) * pdf ((1 / 2) * v + 1)
  let tCdf_e : ℝ → ℝ := fun u ↦ cdf_fn ((2 / 3) * u + 1)
  let tCdf_s : ℝ → ℝ := fun v ↦ cdf_fn ((1 / 2) * v + 1)
  refine ⟨Set.univ, 1, 2, 1, f, g, fx, gy, (fun _ ↦ 0), (fun _ ↦ 0), (fun _ _ ↦ 1),
    cdf_fn, cdf_fn, pdf, pdf, tCdf_e, tCdf_s, tPdf_e, tPdf_s,
    MeasurableSet.univ, two_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [midcurveCoordMap_def]; fun_prop
  · intro p _ q _ h
    simp only [midcurveCoordMap_apply, f, g, Prod.mk.injEq] at h
    ext <;> linarith
  · intro _ _; exact Filter.Eventually.of_forall fun _ ↦ by norm_num [f, g]
  · intro p _; exact hasFDerivAt_const (3 / 2 : ℝ) p
  · intro p _; exact hasFDerivAt_const (2 : ℝ) p
  · intro _ _; simp [fx]
  · intro _ _; simp [gy]
  · intro _ _; norm_num [f]
  · intro _ _; norm_num [g]
  · intro p _; norm_num [linearisationWeight_apply, f, g, fx, gy]
  · intro p _
    simpa [copulaJointPDF_apply] using mul_pos (stdNormalPDF_pos p.1) (stdNormalPDF_pos p.2)
  · intro p _
    simp only [copulaJointPDF_apply, linearisationWeight_apply, midcurveCoordMap_apply,
      f, g, fx, gy, tPdf_e, tPdf_s]
    have hx : (2 / 3 : ℝ) * ((p.1 - 1) * (3 / 2)) + 1 = p.1 := by ring
    have hy : (1 / 2 : ℝ) * ((p.2 - 1) * 2) + 1 = p.2 := by ring
    rw [hx, hy]
    ring

/-! ### 3. Gaussian Esscher Convexity Adjustment Example -/

/-- Algebraic Esscher tilt identity for `ProbabilityTheory.gaussianPDFReal`. -/
theorem exp_mul_gaussianPDFReal_eq (u₀ μ δ : ℝ) (v : ℝ≥0) (u : ℝ) :
    Real.exp (δ * (u - μ)) * ProbabilityTheory.gaussianPDFReal u₀ v u =
      Real.exp (δ * (u₀ + (v : ℝ) * δ / 2 - μ)) *
        ProbabilityTheory.gaussianPDFReal (u₀ + (v : ℝ) * δ) v u := by
  by_cases hv : v = 0
  · subst hv; simp
  have hv_ne : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)).ne'
  simp only [ProbabilityTheory.gaussianPDFReal_def]
  have hring : δ * (u - μ) + -(u - u₀) ^ 2 / (2 * (v : ℝ)) =
      δ * (u₀ + (v : ℝ) * δ / 2 - μ) + -(u - (u₀ + (v : ℝ) * δ)) ^ 2 / (2 * (v : ℝ)) := by
    field_simp; ring
  calc Real.exp (δ * (u - μ)) *
        ((√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(u - u₀) ^ 2 / (2 * (v : ℝ))))
      = (√(2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (δ * (u - μ) + -(u - u₀) ^ 2 / (2 * (v : ℝ))) := by rw [Real.exp_add]; ring
    _ = (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (δ * (u₀ + (v : ℝ) * δ / 2 - μ) +
          -(u - (u₀ + (v : ℝ) * δ)) ^ 2 / (2 * (v : ℝ))) := by rw [hring]
    _ = Real.exp (δ * (u₀ + (v : ℝ) * δ / 2 - μ)) * ((√(2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(u - (u₀ + (v : ℝ) * δ)) ^ 2 / (2 * (v : ℝ)))) := by rw [Real.exp_add]; ring

private lemma exp_mul_gaussianPDFReal_normalized (u₀ δ : ℝ) (v : ℝ≥0) (u : ℝ) :
    Real.exp (δ * (u - (u₀ + (v : ℝ) * δ / 2))) * ProbabilityTheory.gaussianPDFReal u₀ v u =
      ProbabilityTheory.gaussianPDFReal (u₀ + (v : ℝ) * δ) v u := by
  simpa using exp_mul_gaussianPDFReal_eq u₀ (u₀ + (v : ℝ) * δ / 2) δ v u

/-- Explicit Gaussian density expression for variance `σ ^ 2` with `0 < σ`. -/
theorem gaussianPDFReal_sq_eq (u₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    ProbabilityTheory.gaussianPDFReal u₀ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) u =
      (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(u - u₀) ^ 2 / (2 * σ ^ 2)) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  have hsqrt : √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  simp only [NNReal.coe_mk, hsqrt]

/-- Gaussian Esscher convexity adjustment (Section 1, Eq. (8), lines 160–165): tilting by
`exp (δ * (u - μ))` with `μ = u₀ + σ ^ 2 * δ / 2` shifts the mean to `u₀ + σ ^ 2 * δ`. -/
theorem gaussianEsscherTilt_eq_gaussianPDFReal (u₀ δ σ u : ℝ) :
    Real.exp (δ * (u - (u₀ + σ ^ 2 * δ / 2))) *
        ProbabilityTheory.gaussianPDFReal u₀ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) u =
      ProbabilityTheory.gaussianPDFReal (u₀ + σ ^ 2 * δ) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) u :=
  exp_mul_gaussianPDFReal_normalized u₀ δ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) u

/-- Integral of the Esscher-tilted Gaussian density against Lebesgue measure. -/
theorem integral_gaussianEsscherTilt_eq (u₀ μ δ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ u : ℝ, Real.exp (δ * (u - μ)) *
        ProbabilityTheory.gaussianPDFReal u₀ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) u) =
      Real.exp (δ * (u₀ + σ ^ 2 * δ / 2 - μ)) := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 :=
    fun h ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)
  simp_rw [exp_mul_gaussianPDFReal_eq u₀ μ δ (NNReal.mk (σ ^ 2) (sq_nonneg σ)),
    integral_const_mul]
  rw [ProbabilityTheory.integral_gaussianPDFReal_eq_one _ hv, mul_one]
  simp

/-- Exact unit-integral normalization criterion: the Gaussian Esscher tilt integrates to `1` if
and only if `δ = 0` or `μ = u₀ + σ ^ 2 * δ / 2`. -/
theorem integral_gaussianEsscherTilt_eq_one_iff (u₀ μ δ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ u : ℝ, Real.exp (δ * (u - μ)) *
        ProbabilityTheory.gaussianPDFReal u₀ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) u) = 1 ↔
      δ = 0 ∨ μ = u₀ + σ ^ 2 * δ / 2 := by
  rw [integral_gaussianEsscherTilt_eq u₀ μ δ hσ, Real.exp_eq_one_iff, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.imp id Eq.symm, fun h ↦ h.imp id Eq.symm⟩

/-- For any `δ`, `σ > 0`, and `u₀`, the normalized Esscher-tilted Gaussian density integrates
to `1`. -/
theorem integral_gaussianEsscherTilt_normalized_eq_one (u₀ δ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ u : ℝ, Real.exp (δ * (u - (u₀ + σ ^ 2 * δ / 2))) *
        ProbabilityTheory.gaussianPDFReal u₀ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) u) = 1 :=
  (integral_gaussianEsscherTilt_eq_one_iff u₀ (u₀ + σ ^ 2 * δ / 2) δ hσ).mpr (Or.inr rfl)

/-- Measure-level Esscher tilt: `numeraireMeasure` applied to `gaussianReal u₀ v` with
normalized exponential density shifts the mean to `u₀ + v * δ`. -/
theorem numeraireMeasure_gaussianReal_esscher (u₀ δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    numeraireMeasure (ProbabilityTheory.gaussianReal u₀ v)
        (fun u ↦ Real.exp (δ * (u - (u₀ + (v : ℝ) * δ / 2)))) =
      ProbabilityTheory.gaussianReal (u₀ + (v : ℝ) * δ) v := by
  rw [numeraireMeasure_def, ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv,
    ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv]
  have hmeas₁ : Measurable (ProbabilityTheory.gaussianPDF u₀ v) := by fun_prop
  have hmeas₂ : Measurable
      (fun u ↦ ENNReal.ofReal (Real.exp (δ * (u - (u₀ + (v : ℝ) * δ / 2))))) := by fun_prop
  rw [← MeasureTheory.withDensity_mul _ hmeas₁ hmeas₂]
  congr 1
  ext u
  rw [Pi.mul_apply, ProbabilityTheory.gaussianPDF_def, ← ENNReal.ofReal_mul
    (ProbabilityTheory.gaussianPDFReal_nonneg u₀ v u), mul_comm,
    exp_mul_gaussianPDFReal_normalized, ProbabilityTheory.gaussianPDF_def]

/-! ### 4. Midcurve Implied Variance and Zero-Residual-Vol Correlation -/

/-- General two-asset basket variance identity in terms of `ProbabilityTheory.variance` and
`ProbabilityTheory.pearsonCorr`. -/
theorem variance_sub_linear_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {R_e R_s : Ω → ℝ} (hRe : MemLp R_e 2 P) (hRs : MemLp R_s 2 P)
    (a b : ℝ) :
    Var[fun ω ↦ a * R_e ω - b * R_s ω; P] = a ^ 2 * Var[R_e; P] -
      2 * a * b * pearsonCorr R_e R_s P * √Var[R_e; P] * √Var[R_s; P] + b ^ 2 * Var[R_s; P] := by
  have hcov : cov[R_e, R_s; P] = pearsonCorr R_e R_s P * (√Var[R_e; P] * √Var[R_s; P]) := by
    by_cases hzero : √Var[R_e; P] * √Var[R_s; P] = 0
    · have hle := abs_covariance_le_sqrt_variance_mul hRe hRs
      rw [hzero] at hle
      rw [abs_nonpos_iff.mp hle, hzero, mul_zero]
    · rw [pearsonCorr_def, div_mul_cancel₀ _ hzero]
  rw [variance_fun_sub (hRe.const_mul a) (hRs.const_mul b), variance_const_mul,
    variance_const_mul, covariance_const_mul_left, covariance_const_mul_right, hcov]
  ring

/-- Probabilistic midcurve implied variance decomposition (Section 1, Eq. (11), line 202). -/
theorem variance_forwardSwapRate_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {R_ex_e R_ex_s R_se : Ω → ℝ} {A_ex_e A_ex_s A_s_e : ℝ}
    (hne : A_s_e ≠ 0)
    (hswap : ∀ᵐ ω ∂P, A_s_e * R_se ω = A_ex_e * R_ex_e ω - A_ex_s * R_ex_s ω)
    (hRe : MemLp R_ex_e 2 P) (hRs : MemLp R_ex_s 2 P) :
    Var[R_se; P] = (A_ex_e / A_s_e) ^ 2 * Var[R_ex_e; P] -
      2 * (A_ex_e / A_s_e) * (A_ex_s / A_s_e) *
        pearsonCorr R_ex_e R_ex_s P * √Var[R_ex_e; P] * √Var[R_ex_s; P] +
      (A_ex_s / A_s_e) ^ 2 * Var[R_ex_s; P] := by
  have hcongr : R_se =ᵐ[P] fun ω ↦ (A_ex_e / A_s_e) * R_ex_e ω - (A_ex_s / A_s_e) * R_ex_s ω := by
    filter_upwards [hswap] with ω hω
    exact forwardSwapRate_eq hω hne
  rw [variance_congr hcongr]
  exact variance_sub_linear_eq P hRe hRs (A_ex_e / A_s_e) (A_ex_s / A_s_e)

/-- Clearing the denominator `A_{s,e}^2` in the midcurve implied variance identity
(Section 1, Eq. (11), line 202). -/
theorem midcurve_implied_variance_clear_denom {A_ex_e A_ex_s A_s_e σ_se σ_e σ_s ρ_se : ℝ}
    (hA_se : A_s_e ≠ 0)
    (hvar : σ_se ^ 2 = (A_ex_e / A_s_e) ^ 2 * σ_e ^ 2 -
      2 * (A_ex_e / A_s_e) * (A_ex_s / A_s_e) * ρ_se * σ_e * σ_s +
      (A_ex_s / A_s_e) ^ 2 * σ_s ^ 2) :
    A_s_e ^ 2 * σ_se ^ 2 =
      A_ex_e ^ 2 * σ_e ^ 2 - 2 * A_ex_e * A_ex_s * ρ_se * σ_e * σ_s + A_ex_s ^ 2 * σ_s ^ 2 := by
  rw [hvar]; field_simp

/-- Zero-residual-volatility correlation equivalence (Section 2, Eq. (21), line 276):
`σ_{s,e}^2 = σ_x^2` holds if and only if
`ρ_{s,e} = (A_{ex,e}^2 σ_e^2 + A_{ex,s}^2 σ_s^2 - A_{s,e}^2 σ_x^2) /`
`(2 A_{ex,e} A_{ex,s} σ_e σ_s)`. -/
theorem midcurve_zero_residual_vol_corr_iff
    {A_ex_e A_ex_s A_s_e σ_se σ_e σ_s σ_x ρ_se : ℝ}
    (hA_se : A_s_e ≠ 0) (hA_ee : A_ex_e ≠ 0) (hA_es : A_ex_s ≠ 0)
    (hσ_e : σ_e ≠ 0) (hσ_s : σ_s ≠ 0)
    (hvar : σ_se ^ 2 = (A_ex_e / A_s_e) ^ 2 * σ_e ^ 2 -
      2 * (A_ex_e / A_s_e) * (A_ex_s / A_s_e) * ρ_se * σ_e * σ_s +
      (A_ex_s / A_s_e) ^ 2 * σ_s ^ 2) :
    σ_se ^ 2 = σ_x ^ 2 ↔
      ρ_se = (A_ex_e ^ 2 * σ_e ^ 2 + A_ex_s ^ 2 * σ_s ^ 2 - A_s_e ^ 2 * σ_x ^ 2) /
        (2 * A_ex_e * A_ex_s * σ_e * σ_s) := by
  have hclear := midcurve_implied_variance_clear_denom hA_se hvar
  have hden : 2 * A_ex_e * A_ex_s * σ_e * σ_s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA_ee) hA_es) hσ_e) hσ_s
  have hA2 : A_s_e ^ 2 ≠ 0 := pow_ne_zero 2 hA_se
  constructor
  · intro hsq; rw [hsq] at hclear; field_simp; linarith
  · intro hrho
    have hmul : 2 * A_ex_e * A_ex_s * ρ_se * σ_e * σ_s =
        A_ex_e ^ 2 * σ_e ^ 2 + A_ex_s ^ 2 * σ_s ^ 2 - A_s_e ^ 2 * σ_x ^ 2 := by
      rw [hrho]; field_simp
    exact mul_left_cancel₀ hA2 (by linarith)

/-- Nonnegative volatility version of `midcurve_zero_residual_vol_corr_iff`. -/
theorem midcurve_zero_residual_vol_corr_iff_of_nonneg
    {A_ex_e A_ex_s A_s_e σ_se σ_e σ_s σ_x ρ_se : ℝ}
    (hA_se : A_s_e ≠ 0) (hA_ee : A_ex_e ≠ 0) (hA_es : A_ex_s ≠ 0)
    (hσ_e : σ_e ≠ 0) (hσ_s : σ_s ≠ 0) (hσ_se : 0 ≤ σ_se) (hσ_x : 0 ≤ σ_x)
    (hvar : σ_se ^ 2 = (A_ex_e / A_s_e) ^ 2 * σ_e ^ 2 -
      2 * (A_ex_e / A_s_e) * (A_ex_s / A_s_e) * ρ_se * σ_e * σ_s +
      (A_ex_s / A_s_e) ^ 2 * σ_s ^ 2) :
    σ_se = σ_x ↔
      ρ_se = (A_ex_e ^ 2 * σ_e ^ 2 + A_ex_s ^ 2 * σ_s ^ 2 - A_s_e ^ 2 * σ_x ^ 2) /
        (2 * A_ex_e * A_ex_s * σ_e * σ_s) := by
  have hiff : σ_se = σ_x ↔ σ_se ^ 2 = σ_x ^ 2 := ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith⟩
  exact hiff.trans (midcurve_zero_residual_vol_corr_iff hA_se hA_ee hA_es hσ_e hσ_s hvar)

/-- Probabilistic zero-residual-volatility correlation characterization
(Section 2, Eq. (21), line 276). -/
theorem pearsonCorr_forwardSwapRate_zero_residual_vol_iff
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {R_ex_e R_ex_s R_se : Ω → ℝ} {A_ex_e A_ex_s A_s_e σ_x : ℝ}
    (hA_se : A_s_e ≠ 0) (hA_ee : A_ex_e ≠ 0) (hA_es : A_ex_s ≠ 0)
    (hVe : 0 < Var[R_ex_e; P]) (hVs : 0 < Var[R_ex_s; P])
    (hswap : ∀ᵐ ω ∂P, A_s_e * R_se ω = A_ex_e * R_ex_e ω - A_ex_s * R_ex_s ω)
    (hRe : MemLp R_ex_e 2 P) (hRs : MemLp R_ex_s 2 P) :
    Var[R_se; P] = σ_x ^ 2 ↔
      pearsonCorr R_ex_e R_ex_s P =
        (A_ex_e ^ 2 * Var[R_ex_e; P] + A_ex_s ^ 2 * Var[R_ex_s; P] - A_s_e ^ 2 * σ_x ^ 2) /
          (2 * A_ex_e * A_ex_s * √Var[R_ex_e; P] * √Var[R_ex_s; P]) := by
  have hvar := variance_forwardSwapRate_eq P hA_se hswap hRe hRs
  have hσ_se_sq : (√Var[R_se; P]) ^ 2 = Var[R_se; P] := Real.sq_sqrt (variance_nonneg R_se P)
  have hσ_e_sq : (√Var[R_ex_e; P]) ^ 2 = Var[R_ex_e; P] := Real.sq_sqrt hVe.le
  have hσ_s_sq : (√Var[R_ex_s; P]) ^ 2 = Var[R_ex_s; P] := Real.sq_sqrt hVs.le
  have hvar' : (√Var[R_se; P]) ^ 2 =
      (A_ex_e / A_s_e) ^ 2 * (√Var[R_ex_e; P]) ^ 2 -
        2 * (A_ex_e / A_s_e) * (A_ex_s / A_s_e) *
          pearsonCorr R_ex_e R_ex_s P * √Var[R_ex_e; P] * √Var[R_ex_s; P] +
        (A_ex_s / A_s_e) ^ 2 * (√Var[R_ex_s; P]) ^ 2 := by
    rw [hσ_se_sq, hσ_e_sq, hσ_s_sq]; exact hvar
  have hiff := midcurve_zero_residual_vol_corr_iff (σ_x := σ_x) hA_se hA_ee hA_es
    (Real.sqrt_pos.mpr hVe).ne' (Real.sqrt_pos.mpr hVs).ne' hvar'
  simpa [hσ_se_sq, hσ_e_sq, hσ_s_sq] using hiff

end

end Papers.arxiv_2510_15984
