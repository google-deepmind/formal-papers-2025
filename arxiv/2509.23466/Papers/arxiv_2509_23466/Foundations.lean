module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, "Dispersive equations with
   invariant measures", arXiv:2509.23466 (v1), https://arxiv.org/abs/2509.23466. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.WeightL2Isometry
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Section 1 Foundations: Kolmogorov–Hörmander Operators, Covariance Matrices, and Bargmann Class

This module formalizes the Kolmogorov–Hörmander operator theory, covariance matrices, Gaussian
measure, Bargmann transform, and functional class $\mathscr{K}(\mathbb{R}^m)$ from Section 1 of
Nicola Garofalo, *Dispersive equations with invariant measures* (`arXiv:2509.23466v1`), under
standard Lean axioms:

1. **General Kolmogorov–Hörmander operators and covariance matrices**:
   second-order drift-diffusion operators $\mathscr{L} f = \mathrm{tr}(Q \nabla^2 f) +
   \langle B x, \nabla f \rangle$, left-translation commutation for $\partial_t - \mathscr{L}$,
   finite-time covariance matrices $Q(t) = \int_0^t e^{sB} Q e^{sB^\top} \, ds$, the semigroup
   monotonicity law $Q(t + s) = Q(t) + e^{tB} Q(s) e^{tB^\top}$, equivalence between positive
   definiteness at one $t > 0$ and at all $t > 0$, quadratic-form monotonicity, the
   Ornstein–Uhlenbeck covariance limit, and the Smoluchowski–Kramers and Kolmogorov block
   examples.
2. **Standard Gaussian measure, Bargmann transform, and the functional class
   $\mathscr{K}(\mathbb{R}^m)$**:
   the normalized Gaussian measure $d\gamma(x) = (2\pi)^{-m/2} e^{-|x|^2/2} \, dx$, the Bargmann
   multiplier $\psi(x) = e^{-|x|^2/4} \varphi(x)$ and its inverse, the exact $L^2$ norm scaling
   $\|\psi\|_{L^2(\mathbb{R}^m)} = (2\pi)^{m/4} \|\varphi\|_{L^2(\mathbb{R}^m, d\gamma)}$ together
   with a bundled isometric equivalence `bargmannL2Equiv`, the functional class
   $\mathscr{K}(\mathbb{R}^m) = \{\varphi \in C^\infty(\mathbb{R}^m) \mid \psi \in
   \mathscr{S}(\mathbb{R}^m)\}$, its benchmark witnesses, its density in
   $L^2(\mathbb{R}^m, d\gamma)$, and the fundamental dispersion intervals $J_+$, $J_-$, and $J$.

## Main declarations

- `Papers.«arxiv-2509.23466».kolmogorovOp`,
  `Papers.«arxiv-2509.23466».kolmogorovTranslation`,
  `Papers.«arxiv-2509.23466».kolmogorovEvolutionOp`,
  `Papers.«arxiv-2509.23466».covarianceMatrix`,
  `Papers.«arxiv-2509.23466».smoluchowskiQ`,
  `Papers.«arxiv-2509.23466».smoluchowskiB`,
  `Papers.«arxiv-2509.23466».kolmogorovBlockQ`,
  `Papers.«arxiv-2509.23466».kolmogorovBlockB`
- `Papers.«arxiv-2509.23466».ouGaussianMeasure`,
  `Papers.«arxiv-2509.23466».ouGaussianDensity`,
  `Papers.«arxiv-2509.23466».bargmannPsi`,
  `Papers.«arxiv-2509.23466».bargmannPhi`,
  `Papers.«arxiv-2509.23466».bargmannL2Equiv`,
  `Papers.«arxiv-2509.23466».IsInClassK`,
  `Papers.«arxiv-2509.23466».timeIntervalJPos`,
  `Papers.«arxiv-2509.23466».timeIntervalJNeg`,
  `Papers.«arxiv-2509.23466».timeIntervalJ`

## Source correspondence

- `Schrodinger_OU.tex`, Section 1, lines 339–510 (Eqs. (1.4)–(1.6), (1.10), (1.12)–(1.13),
  (1.15)–(1.17), (1.20)–(1.22)).
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Operator MatrixOrder
open scoped RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2509_23466

/-! ### 1. General Kolmogorov–Hörmander Operators and Covariance Matrices -/

/-- General constant-coefficient Kolmogorov–Hörmander operator
$\mathscr{L} f(x) = \mathrm{tr}(Q \nabla^2 f(x)) + \langle B x, \nabla f(x) \rangle$ acting on
complex-valued functions on $\mathbb{R}^m$. -/
@[expose] noncomputable def kolmogorovOp {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) : ℂ :=
  ∑ i : Fin m, ∑ j : Fin m, (Q i j : ℂ) *
    fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
    fderiv ℝ f x ((Matrix.toEuclideanLin B) x)

/-- Function-level definitional equation for `kolmogorovOp`. -/
lemma kolmogorovOp_def {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) :
    kolmogorovOp Q B f = fun x ↦
      ∑ i : Fin m, ∑ j : Fin m, (Q i j : ℂ) *
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
        fderiv ℝ f x ((Matrix.toEuclideanLin B) x) :=
  rfl

/-- Pointwise evaluation of `kolmogorovOp`. -/
@[simp, grind =]
lemma kolmogorovOp_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    kolmogorovOp Q B f x =
      ∑ i : Fin m, ∑ j : Fin m, (Q i j : ℂ) *
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
        fderiv ℝ f x ((Matrix.toEuclideanLin B) x) :=
  rfl

/-- Space-time left-translation $\sigma_{(x_0, s_0)}(y, t) = (y + e^{-tB} x_0, t + s_0)$
associated with the drift matrix $B$. -/
@[expose] noncomputable def kolmogorovTranslation {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m)) (s₀ : ℝ)
    (yt : EuclideanSpace ℝ (Fin m) × ℝ) : EuclideanSpace ℝ (Fin m) × ℝ :=
  (yt.1 + Matrix.toEuclideanLin (NormedSpace.exp (-yt.2 • B)) x₀, yt.2 + s₀)

/-- Definitional equation for `kolmogorovTranslation`. -/
lemma kolmogorovTranslation_def {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m)) (s₀ : ℝ) :
    kolmogorovTranslation B x₀ s₀ = fun yt ↦
      (yt.1 + Matrix.toEuclideanLin (NormedSpace.exp (-yt.2 • B)) x₀, yt.2 + s₀) :=
  rfl

/-- Pointwise evaluation of `kolmogorovTranslation`. -/
@[simp, grind =]
lemma kolmogorovTranslation_apply {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m)) (s₀ : ℝ) (yt : EuclideanSpace ℝ (Fin m) × ℝ) :
    kolmogorovTranslation B x₀ s₀ yt =
      (yt.1 + Matrix.toEuclideanLin (NormedSpace.exp (-yt.2 • B)) x₀, yt.2 + s₀) :=
  rfl

/-- Parabolic Kolmogorov–Hörmander evolution operator
$(\partial_t - \mathscr{L}) f(y, t) = \partial_t f(y, t) - \mathscr{L}(f(\cdot, t))(y)$ on
$\mathbb{R}^m \times \mathbb{R}$. -/
@[expose] noncomputable def kolmogorovEvolutionOp {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) × ℝ → ℂ) (yt : EuclideanSpace ℝ (Fin m) × ℝ) : ℂ :=
  deriv (fun t ↦ f (yt.1, t)) yt.2 - kolmogorovOp Q B (fun y ↦ f (y, yt.2)) yt.1

/-- Definitional equation for `kolmogorovEvolutionOp`. -/
lemma kolmogorovEvolutionOp_def {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) × ℝ → ℂ) :
    kolmogorovEvolutionOp Q B f = fun yt ↦
      deriv (fun t ↦ f (yt.1, t)) yt.2 - kolmogorovOp Q B (fun y ↦ f (y, yt.2)) yt.1 :=
  rfl

/-- Pointwise evaluation of `kolmogorovEvolutionOp`. -/
@[simp, grind =]
lemma kolmogorovEvolutionOp_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) × ℝ → ℂ) (yt : EuclideanSpace ℝ (Fin m) × ℝ) :
    kolmogorovEvolutionOp Q B f yt =
      deriv (fun t ↦ f (yt.1, t)) yt.2 - kolmogorovOp Q B (fun y ↦ f (y, yt.2)) yt.1 :=
  rfl

private lemma hasDerivAt_toEuclideanLin_exp_neg_smul {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Matrix.toEuclideanLin (NormedSpace.exp (-s • B)) x₀)
      (-(Matrix.toEuclideanLin B (Matrix.toEuclideanLin (NormedSpace.exp (-t • B)) x₀))) t := by
  let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((LinearMap.applyₗ x₀).comp Matrix.toEuclideanLin.toLinearMap).toContinuousLinearMap
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-B)))
      ((-B) * NormedSpace.exp (t • (-B))) t :=
    hasDerivAt_exp_smul_const' (-B) t
  have hexp' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • B))
      (-(B * NormedSpace.exp (-t • B))) t := by
    simpa only [smul_neg, neg_smul, Matrix.neg_mul] using hexp
  have hcomp := L.hasFDerivAt.comp_hasDerivAt t hexp'
  refine hcomp.congr_deriv ?_
  change Matrix.toEuclideanLin (-(B * NormedSpace.exp (-t • B))) x₀ =
    -(Matrix.toEuclideanLin B (Matrix.toEuclideanLin (NormedSpace.exp (-t • B)) x₀))
  rw [map_neg, LinearMap.neg_apply, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    map_mul]
  rfl

/-- Left-translation commutation law for the parabolic Kolmogorov–Hörmander operator:
$(\partial_t - \mathscr{L})(f \circ \sigma_{(x_0, s_0)}) =
((\partial_t - \mathscr{L}) f) \circ \sigma_{(x_0, s_0)}$ for every differentiable space-time
function $f$. -/
theorem kolmogorovEvolutionOp_comp_kolmogorovTranslation {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin m)) (s₀ : ℝ)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → ℂ} (hf : Differentiable ℝ f) :
    kolmogorovEvolutionOp Q B (f ∘ kolmogorovTranslation B x₀ s₀) =
      (kolmogorovEvolutionOp Q B f) ∘ kolmogorovTranslation B x₀ s₀ := by
  ext ⟨y, t⟩
  set c := Matrix.toEuclideanLin (NormedSpace.exp (-t • B)) x₀
  set z := y + c
  set τ := t + s₀
  have hσ : kolmogorovTranslation B x₀ s₀ (y, t) = (z, τ) := rfl
  have hy1 : fderiv ℝ (fun y' ↦ f (y' + c, τ)) y = fderiv ℝ (fun y' ↦ f (y', τ)) z :=
    fderiv_comp_add_right (f := fun y' ↦ f (y', τ)) (x := y) c
  have hy1_all : fderiv ℝ (fun y' ↦ f (y' + c, τ)) =
      fun y' ↦ fderiv ℝ (fun w ↦ f (w, τ)) (y' + c) := by
    ext y' v
    exact DFunLike.congr_fun (fderiv_comp_add_right (f := fun w ↦ f (w, τ)) (x := y') c) v
  have hy2 : fderiv ℝ (fderiv ℝ (fun y' ↦ f (y' + c, τ))) y =
      fderiv ℝ (fderiv ℝ (fun y' ↦ f (y', τ))) z := by
    rw [hy1_all]
    exact fderiv_comp_add_right (f := fderiv ℝ (fun w ↦ f (w, τ))) (x := y) c
  have hcurve : HasDerivAt
      (fun s : ℝ ↦ (y + Matrix.toEuclideanLin (NormedSpace.exp (-s • B)) x₀, s + s₀))
      (-(Matrix.toEuclideanLin B c), 1) t :=
    ((hasDerivAt_toEuclideanLin_exp_neg_smul B x₀ t).const_add y).prodMk
      ((hasDerivAt_id t).add_const s₀)
  have ht_comp : deriv (fun s : ℝ ↦ f (kolmogorovTranslation B x₀ s₀ (y, s))) t =
      fderiv ℝ f (z, τ) (-(Matrix.toEuclideanLin B c), 1) :=
    ((hf (z, τ)).hasFDerivAt.comp_hasDerivAt t hcurve).deriv
  have ht_orig : deriv (fun s : ℝ ↦ f (z, s)) τ = fderiv ℝ f (z, τ) (0, 1) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (z, s)) (0, 1) τ :=
      (hasDerivAt_const τ z).prodMk (hasDerivAt_id τ)
    exact ((hf (z, τ)).hasFDerivAt.comp_hasDerivAt τ h1).deriv
  have hx_orig : fderiv ℝ (fun w ↦ f (w, τ)) z (Matrix.toEuclideanLin B c) =
      fderiv ℝ f (z, τ) (Matrix.toEuclideanLin B c, 0) := by
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ (w, τ))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const τ z)
    exact DFunLike.congr_fun (((hf (z, τ)).hasFDerivAt.comp z h2).fderiv) _
  have hsplit : (-(Matrix.toEuclideanLin B c), (1 : ℝ)) =
      (-(Matrix.toEuclideanLin B c), (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)) := by
    ext <;> simp
  have hneg_pair : (-(Matrix.toEuclideanLin B c), (0 : ℝ)) =
      -((Matrix.toEuclideanLin B c, (0 : ℝ))) := by
    ext <;> simp
  simp only [Function.comp_apply, kolmogorovEvolutionOp_apply, hσ, kolmogorovOp_apply]
  rw [show (fun y' ↦ f (kolmogorovTranslation B x₀ s₀ (y', t))) = fun y' ↦ f (y' + c, τ) from rfl,
    hy1, hy2, ht_comp, ht_orig, hsplit, map_add, hneg_pair, map_neg, ← hx_orig]
  have hlin : Matrix.toEuclideanLin B z =
      Matrix.toEuclideanLin B y + Matrix.toEuclideanLin B c := map_add _ y c
  rw [hlin, map_add]
  ring

/-- Smooth specialization of `kolmogorovEvolutionOp_comp_kolmogorovTranslation`. -/
theorem kolmogorovEvolutionOp_comp_kolmogorovTranslation_of_contDiff {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin m)) (s₀ : ℝ)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    kolmogorovEvolutionOp Q B (f ∘ kolmogorovTranslation B x₀ s₀) =
      (kolmogorovEvolutionOp Q B f) ∘ kolmogorovTranslation B x₀ s₀ :=
  kolmogorovEvolutionOp_comp_kolmogorovTranslation Q B x₀ s₀ (hf.differentiable (by simp))

/-- Finite-time covariance matrix
$Q(t) = \int_0^t e^{sB} Q e^{sB^\top} \, ds$ generated by $Q$ and $B$. -/
@[expose] noncomputable def covarianceMatrix {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • B) * Q * (NormedSpace.exp (s • B)).transpose

/-- Definitional equation for `covarianceMatrix`. -/
lemma covarianceMatrix_def {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    covarianceMatrix Q B t =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • B) * Q * (NormedSpace.exp (s • B)).transpose :=
  rfl

/-- At $t = 0$, the covariance matrix vanishes. -/
@[simp, grind =]
lemma covarianceMatrix_zero {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) :
    covarianceMatrix Q B 0 = 0 := by
  simp [covarianceMatrix]

private lemma continuous_covarianceIntegrand {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun s : ℝ ↦
      NormedSpace.exp (s • B) * Q * (NormedSpace.exp (s • B)).transpose) := by
  have hexp : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • B)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact (hexp.mul continuous_const).mul hexp.matrix_transpose

/-- Entrywise representation of `covarianceMatrix` as a real interval integral. -/
theorem covarianceMatrix_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (i j : Fin m) :
    covarianceMatrix Q B t i j =
      ∫ s in (0 : ℝ)..t,
        (NormedSpace.exp (s • B) * Q * (NormedSpace.exp (s • B)).transpose) i j := by
  let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have h := L.intervalIntegral_comp_comm
    ((continuous_covarianceIntegrand Q B).intervalIntegrable (μ := volume) 0 t)
  exact h.symm

/-- Semigroup identity $Q(t + s) = Q(t) + e^{tB} Q(s) e^{tB^\top}$ for the covariance matrix. -/
theorem covarianceMatrix_add {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t s : ℝ) :
    covarianceMatrix Q B (t + s) =
      covarianceMatrix Q B t +
        NormedSpace.exp (t • B) * covarianceMatrix Q B s * (NormedSpace.exp (t • B)).transpose := by
  set F : ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun u ↦ NormedSpace.exp (u • B) * Q * (NormedSpace.exp (u • B)).transpose
  have hF : Continuous F := continuous_covarianceIntegrand Q B
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) 0 t) (hF.intervalIntegrable (μ := volume) t (t + s))
  rw [covarianceMatrix_def, ← hadj, covarianceMatrix_def]
  congr 1
  have hshift : ∫ u in (0 : ℝ)..s, F (u + t) = ∫ u in t..(t + s), F u := by
    have h := intervalIntegral.integral_comp_add_right F t (a := 0) (b := s)
    rw [zero_add, add_comm s t] at h
    exact h
  rw [← hshift]
  let C : Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ NormedSpace.exp (t • B) * M * (NormedSpace.exp (t • B)).transpose
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r M ↦ by simp }
  have hF_add : ∀ u : ℝ, F (u + t) = C (F u) := fun u ↦ by
    have hcomm : Commute (t • B) (u • B) := ((Commute.refl B).smul_left t).smul_right u
    have hexp : NormedSpace.exp ((u + t) • B) =
        NormedSpace.exp (t • B) * NormedSpace.exp (u • B) := by
      rw [add_comm u t, add_smul]
      exact Matrix.exp_add_of_commute _ _ hcomm
    change NormedSpace.exp ((u + t) • B) * Q * (NormedSpace.exp ((u + t) • B)).transpose =
      NormedSpace.exp (t • B) * (F u) * (NormedSpace.exp (t • B)).transpose
    rw [hexp, Matrix.transpose_mul]
    simp only [F, Matrix.mul_assoc]
  simp_rw [hF_add]
  exact C.intervalIntegral_comp_comm (hF.intervalIntegrable (μ := volume) 0 s)

/-- Quadratic form of `covarianceMatrix Q B t` along any vector $x \in \mathbb{R}^m$. -/
theorem dotProduct_covarianceMatrix_mulVec {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (x : Fin m → ℝ) :
    x ⬝ᵥ covarianceMatrix Q B t *ᵥ x =
      ∫ s in (0 : ℝ)..t,
        ((NormedSpace.exp (s • B)).transpose *ᵥ x) ⬝ᵥ
          Q *ᵥ ((NormedSpace.exp (s • B)).transpose *ᵥ x) := by
  let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ x ⬝ᵥ M *ᵥ x
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have h := L.intervalIntegral_comp_comm
    ((continuous_covarianceIntegrand Q B).intervalIntegrable (μ := volume) 0 t)
  refine h.symm.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
  change x ⬝ᵥ (NormedSpace.exp (s • B) * Q * (NormedSpace.exp (s • B)).transpose) *ᵥ x = _
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Symmetry of `covarianceMatrix Q B t` when $Q$ is symmetric. -/
theorem isHermitian_covarianceMatrix {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsHermitian) (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (covarianceMatrix Q B t).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, covarianceMatrix_apply, covarianceMatrix_apply]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hQ_tr : Q.transpose = Q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hQ.eq]
  have hsub : (NormedSpace.exp (s • B) * Q * (NormedSpace.exp (s • B)).transpose).transpose =
      NormedSpace.exp (s • B) * Q * (NormedSpace.exp (s • B)).transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQ_tr,
      Matrix.mul_assoc]
  simpa only [Matrix.transpose_apply] using congrArg (fun M ↦ M i j) hsub

/-- Positive semidefiniteness of `covarianceMatrix Q B t` for $t \ge 0$ when $Q \ge 0$. -/
theorem posSemidef_covarianceMatrix {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (B : Matrix (Fin m) (Fin m) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (covarianceMatrix Q B t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_covarianceMatrix hQ.isHermitian B t, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_covarianceMatrix_mulVec]
  exact intervalIntegral.integral_nonneg ht fun s _ ↦ hQ.dotProduct_mulVec_nonneg _

/-- Quadratic-form monotonicity of $t \mapsto Q(t)$: for $t_1 \le t_2$ and $Q \ge 0$,
$Q(t_2) - Q(t_1)$ is positive semidefinite. -/
theorem covarianceMatrix_quadratic_mono {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (B : Matrix (Fin m) (Fin m) ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (covarianceMatrix Q B t₂ - covarianceMatrix Q B t₁).PosSemidef := by
  have hsplit : covarianceMatrix Q B t₂ - covarianceMatrix Q B t₁ =
      NormedSpace.exp (t₁ • B) * covarianceMatrix Q B (t₂ - t₁) *
        (NormedSpace.exp (t₁ • B)).transpose := by
    have h := covarianceMatrix_add Q B t₁ (t₂ - t₁)
    rw [add_sub_cancel] at h
    rw [h, add_sub_cancel_left]
  rw [hsplit]
  have hsub := posSemidef_covarianceMatrix hQ B (sub_nonneg.mpr ht)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hsub.mul_mul_conjTranspose_same (NormedSpace.exp (t₁ • B))

private lemma hasDerivAt_mulVec_exp_smul {m : ℕ} (A M : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ M *ᵥ (NormedSpace.exp (u • A) *ᵥ v))
      (M *ᵥ (NormedSpace.exp (s • A) *ᵥ (A *ᵥ v))) s := by
  let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ M *ᵥ (X *ᵥ v)
        map_add' := fun X₁ X₂ ↦ by simp [Matrix.add_mulVec, Matrix.mulVec_add]
        map_smul' := fun r X ↦ by simp [Matrix.smul_mulVec, Matrix.mulVec_smul] }
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
      (NormedSpace.exp (s • A) * A) s := hasDerivAt_exp_smul_const A s
  have hcomp := L.hasFDerivAt.comp_hasDerivAt s hexp
  refine hcomp.congr_deriv ?_
  change M *ᵥ ((NormedSpace.exp (s • A) * A) *ᵥ v) = M *ᵥ (NormedSpace.exp (s • A) *ᵥ (A *ᵥ v))
  rw [← Matrix.mulVec_mulVec]

private lemma mulVec_exp_pow_eq_zero_of_nhds {m : ℕ} (A M : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) {r : ℝ}
    (hzero : ∀ s ∈ Set.Ioo (-r) r, M *ᵥ (NormedSpace.exp (s • A) *ᵥ y) = 0) :
    ∀ (k : ℕ), ∀ s ∈ Set.Ioo (-r) r, M *ᵥ (NormedSpace.exp (s • A) *ᵥ ((A ^ k) *ᵥ y)) = 0 := by
  intro k
  induction k with
  | zero =>
    intro s hs
    simpa using hzero s hs
  | succ k ih =>
    intro s hs
    have hderiv := hasDerivAt_mulVec_exp_smul A M ((A ^ k) *ᵥ y) s
    have hev : (fun u : ℝ ↦ M *ᵥ (NormedSpace.exp (u • A) *ᵥ ((A ^ k) *ᵥ y))) =ᶠ[𝓝 s]
        fun _ ↦ (0 : Fin m → ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ ih u hu
    have hd0 : HasDerivAt (fun u : ℝ ↦ M *ᵥ (NormedSpace.exp (u • A) *ᵥ ((A ^ k) *ᵥ y))) 0 s :=
      (hasDerivAt_const s (0 : Fin m → ℝ)).congr_of_eventuallyEq hev
    have heq := hderiv.unique hd0
    simpa only [pow_succ', Matrix.mulVec_mulVec] using heq

/-- Equivalence of Hörmander's covariance positivity at one positive time and at all positive
times: when $Q \ge 0$, $Q(t_0) > 0$ for some $t_0 > 0$ if and only if $Q(t) > 0$ for every
$t > 0$. -/
theorem exists_posDef_covarianceMatrix_iff {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (B : Matrix (Fin m) (Fin m) ℝ) :
    (∃ t > 0, (covarianceMatrix Q B t).PosDef) ↔
      ∀ t > 0, (covarianceMatrix Q B t).PosDef := by
  refine ⟨?_, fun h ↦ ⟨1, one_pos, h 1 one_pos⟩⟩
  rintro ⟨t₀, ht₀_pos, ht₀_def⟩ t ht_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_covarianceMatrix hQ.isHermitian B t, fun x hx ↦ ?_⟩
  rw [star_trivial]
  have hnonneg : 0 ≤ x ⬝ᵥ covarianceMatrix Q B t *ᵥ x :=
    (posSemidef_covarianceMatrix hQ B ht_pos.le).dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_
  set g : ℝ → ℝ := fun u ↦
    ((NormedSpace.exp (u • B)).transpose *ᵥ x) ⬝ᵥ
      Q *ᵥ ((NormedSpace.exp (u • B)).transpose *ᵥ x)
  have hg_cont : Continuous g := by
    have hexp : Continuous (fun u : ℝ ↦ (NormedSpace.exp (u • B)).transpose *ᵥ x) := by
      fun_prop
    exact hexp.dotProduct (continuous_const.matrix_mulVec hexp)
  have hg_nonneg : ∀ u, 0 ≤ g u := fun u ↦ hQ.dotProduct_mulVec_nonneg _
  have hint_zero : ∫ u in Set.Ioc 0 t, g u = 0 := by
    rw [← intervalIntegral.integral_of_le ht_pos.le, ← dotProduct_covarianceMatrix_mulVec]
    exact hzero.symm
  have hae_zero : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 t)), g u = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nonneg)
      hg_cont.integrableOn_Ioc).mp hint_zero
  have hIoo_zero : ∀ u ∈ Set.Ioo 0 t, g u = 0 := by
    have hae_open : ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 t)), g u = 0 :=
      ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl) hae_zero
    intro u hu
    by_contra hu_ne
    have hopen : IsOpen ({v : ℝ | g v ≠ 0} ∩ Set.Ioo 0 t) :=
      (isOpen_ne_fun hg_cont continuous_const).inter isOpen_Ioo
    have hpos : 0 < volume ({v : ℝ | g v ≠ 0} ∩ Set.Ioo 0 t) :=
      hopen.measure_pos volume ⟨u, hu_ne, hu⟩
    have hnull : (volume.restrict (Set.Ioo 0 t)) {v : ℝ | g v ≠ 0} = 0 := ae_iff.mp hae_open
    rw [Measure.restrict_apply (isOpen_ne_fun hg_cont continuous_const).measurableSet] at hnull
    exact hpos.ne' hnull
  set A := B.transpose
  have hexp_tr : ∀ u : ℝ, (NormedSpace.exp (u • B)).transpose = NormedSpace.exp (u • A) :=
    fun u ↦ by rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  set u₀ := t / 2
  set r := t / 2
  have hr : 0 < r := half_pos ht_pos
  set y := NormedSpace.exp (u₀ • A) *ᵥ x
  have hy_nhds : ∀ s ∈ Set.Ioo (-r) r, Q *ᵥ (NormedSpace.exp (s • A) *ᵥ y) = 0 := by
    intro s hs
    have hu_mem : s + u₀ ∈ Set.Ioo 0 t := by
      constructor <;> dsimp [r, u₀] at hs ⊢ <;> linarith [hs.1, hs.2]
    have hg0 : g (s + u₀) = 0 := hIoo_zero (s + u₀) hu_mem
    have hmul : NormedSpace.exp (s • A) *ᵥ y = (NormedSpace.exp ((s + u₀) • B)).transpose *ᵥ x := by
      rw [hexp_tr, add_smul,
        Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right u₀),
        Matrix.mulVec_mulVec]
    rw [hmul]
    exact hQ.dotProduct_mulVec_zero_iff.mp (by simpa [g] using hg0)
  have hpow0 : ∀ k : ℕ, (Q * (A ^ k)) *ᵥ y = 0 := fun k ↦ by
    have hk := mulVec_exp_pow_eq_zero_of_nhds A Q y hy_nhds k 0
      ⟨neg_lt_zero.mpr hr, hr⟩
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, Matrix.one_mul,
      Matrix.mulVec_mulVec] using hk
  have hall : ∀ u : ℝ, Q *ᵥ ((NormedSpace.exp (u • B)).transpose *ᵥ x) = 0 := fun u ↦ by
    rw [hexp_tr]
    set w := u - u₀
    have hw_eq : NormedSpace.exp (u • A) *ᵥ x = NormedSpace.exp (w • A) *ᵥ y := by
      have huw : u = w + u₀ := by ring
      rw [huw, add_smul,
        Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left w).smul_right u₀),
        Matrix.mulVec_mulVec]
    rw [hw_eq, Matrix.mulVec_mulVec]
    let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ (Q * X) *ᵥ y
          map_add' := fun X₁ X₂ ↦ by simp [Matrix.mul_add, Matrix.add_mulVec]
          map_smul' := fun r X ↦ by simp [Matrix.smul_mulVec] }
    have hL := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (w • A)).map L.toAddMonoidHom
      L.continuous
    have hterm : (L.toAddMonoidHom ∘ fun n : ℕ ↦ (n.factorial⁻¹ : ℚ) • (w • A) ^ n) =
        fun _ : ℕ ↦ (0 : Fin m → ℝ) := by
      ext k i
      have hq : ((k.factorial⁻¹ : ℚ) • (w • A) ^ k) =
          (((k.factorial⁻¹ : ℚ) : ℝ) * w ^ k) • (A ^ k) := by
        ext a b
        simp [Rat.smul_def, smul_pow, mul_assoc]
      have hk0 : (Q * ((k.factorial⁻¹ : ℚ) • (w • A) ^ k)) *ᵥ y = 0 := by
        rw [hq, Matrix.mul_smul, Matrix.smul_mulVec, hpow0 k, smul_zero]
      exact congrFun hk0 i
    rw [hterm] at hL
    exact hL.unique hasSum_zero
  have ht₀_zero : x ⬝ᵥ covarianceMatrix Q B t₀ *ᵥ x = 0 := by
    rw [dotProduct_covarianceMatrix_mulVec]
    simp [hall]
  by_contra hx_ne
  exact (ht₀_def.dotProduct_mulVec_pos hx_ne).ne' ht₀_zero

/-- Strict quadratic-form monotonicity of $t \mapsto Q(t)$: when $Q \ge 0$ and $Q(t_0) > 0$ for
some $t_0 > 0$, $Q(t_2) - Q(t_1)$ is positive definite for every $t_1 < t_2$. -/
theorem covarianceMatrix_sub_posDef {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) {B : Matrix (Fin m) (Fin m) ℝ}
    (hpos : ∃ t > 0, (covarianceMatrix Q B t).PosDef) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    (covarianceMatrix Q B t₂ - covarianceMatrix Q B t₁).PosDef := by
  have hall := (exists_posDef_covarianceMatrix_iff hQ B).mp hpos (t₂ - t₁) (sub_pos.mpr ht)
  have hsplit : covarianceMatrix Q B t₂ - covarianceMatrix Q B t₁ =
      NormedSpace.exp (t₁ • B) * covarianceMatrix Q B (t₂ - t₁) *
        (NormedSpace.exp (t₁ • B)).transpose := by
    have h := covarianceMatrix_add Q B t₁ (t₂ - t₁)
    rw [add_sub_cancel] at h
    rw [h, add_sub_cancel_left]
  rw [hsplit]
  have hinj : Function.Injective (fun v : Fin m → ℝ ↦ v ᵥ* NormedSpace.exp (t₁ • B)) := by
    intro u v huv
    have huv' : u ᵥ* NormedSpace.exp (t₁ • B) = v ᵥ* NormedSpace.exp (t₁ • B) := huv
    have hinv : NormedSpace.exp (t₁ • B) * NormedSpace.exp (-t₁ • B) = 1 := by
      rw [neg_smul, Matrix.exp_mul_exp_neg]
    calc u = u ᵥ* (NormedSpace.exp (t₁ • B) * NormedSpace.exp (-t₁ • B)) := by
          rw [hinv, Matrix.vecMul_one]
      _ = (u ᵥ* NormedSpace.exp (t₁ • B)) ᵥ* NormedSpace.exp (-t₁ • B) :=
          (Matrix.vecMul_vecMul u _ _).symm
      _ = (v ᵥ* NormedSpace.exp (t₁ • B)) ᵥ* NormedSpace.exp (-t₁ • B) := by rw [huv']
      _ = v := by rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hall.mul_mul_conjTranspose_same hinj

/-- Explicit covariance matrix $Q(t) = \frac{1 - e^{-2t}}{2} I_m$ for the Ornstein–Uhlenbeck
model $Q = I_m$, $B = -I_m$. -/
theorem covarianceMatrix_one_neg_one (m : ℕ) (t : ℝ) :
    covarianceMatrix (1 : Matrix (Fin m) (Fin m) ℝ) (-1) t =
      ((1 - Real.exp (-2 * t)) / 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hexp : ∀ s : ℝ,
      NormedSpace.exp (s • (-1 : Matrix (Fin m) (Fin m) ℝ)) =
        Real.exp (-s) • (1 : Matrix (Fin m) (Fin m) ℝ) := fun s ↦ by
    have hdiag : s • (-1 : Matrix (Fin m) (Fin m) ℝ) = Matrix.diagonal (fun _ ↦ -s) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.exp_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, Real.exp_eq_exp_ℝ]
  have hint : ∀ s : ℝ,
      NormedSpace.exp (s • (-1 : Matrix (Fin m) (Fin m) ℝ)) * 1 *
        (NormedSpace.exp (s • (-1 : Matrix (Fin m) (Fin m) ℝ))).transpose =
        Real.exp (-2 * s) • (1 : Matrix (Fin m) (Fin m) ℝ) := fun s ↦ by
    rw [hexp s, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← Real.exp_add]
    have hneg2 : -s + -s = -2 * s := by ring
    rw [hneg2]
  rw [covarianceMatrix_def]
  simp_rw [hint]
  have hint_cont : Continuous (fun s : ℝ ↦ Real.exp (-2 * s)) := by fun_prop
  have hscalar : ∫ s in (0 : ℝ)..t, Real.exp (-2 * s) = (1 - Real.exp (-2 * t)) / 2 := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / 2) (Real.exp (-2 * s)) s := fun s _ ↦ by
      have hlin_neg : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) s := by
        simpa using (hasDerivAt_id s).const_mul (-2)
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (-2 * Real.exp (-2 * s)) s := by
        simpa only [Function.comp_def, mul_comm (Real.exp (-2 * s)) (-2)] using
          (Real.hasDerivAt_exp (-2 * s)).comp s hlin_neg
      exact (((hasDerivAt_const s (1 : ℝ)).sub h1).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_cont.intervalIntegrable 0 t)]
    norm_num
  rw [intervalIntegral.integral_smul_const, hscalar]

/-- Large-time convergence $Q(t) \to Q_\infty = \frac{1}{2} I_m$ as $t \to +\infty$ for the
Ornstein–Uhlenbeck covariance matrix. -/
theorem tendsto_covarianceMatrix_one_neg_one (m : ℕ) :
    Tendsto (covarianceMatrix (1 : Matrix (Fin m) (Fin m) ℝ) (-1))
      atTop (𝓝 ((1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))) := by
  have heq : covarianceMatrix (1 : Matrix (Fin m) (Fin m) ℝ) (-1) =
      fun t ↦ ((1 - Real.exp (-2 * t)) / 2) • (1 : Matrix (Fin m) (Fin m) ℝ) :=
    funext (covarianceMatrix_one_neg_one m)
  rw [heq]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have hcoef : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div_const 2
  exact hcoef.smul_const _

/-! #### Smoluchowski–Kramers $2 \times 2$ Example -/

/-- Degenerate diffusion matrix $Q = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ of the
planar Smoluchowski–Kramers model. -/
def smoluchowskiQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Drift matrix $B = \begin{pmatrix} -2 & -2 \\ 1 & 0 \end{pmatrix}$ of the planar
Smoluchowski–Kramers model. -/
def smoluchowskiB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then -2 else if j = 0 then 1 else 0

/-- Positive semidefiniteness of `smoluchowskiQ`. -/
theorem posSemidef_smoluchowskiQ : smoluchowskiQ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [smoluchowskiQ]
  · rw [star_trivial]
    have h : x ⬝ᵥ smoluchowskiQ *ᵥ x = (x 0) ^ 2 := by
      simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec, smoluchowskiQ]
      ring
    rw [h]
    positivity

/-- Characteristic polynomial $(X + 1)^2 + 1 = X^2 + 2X + 2$ of `smoluchowskiB`. -/
theorem charpoly_smoluchowskiB :
    smoluchowskiB.charpoly = (Polynomial.X + 1) ^ 2 + 1 := by
  rw [Matrix.charpoly_fin_two]
  have htr : smoluchowskiB.trace = -2 := by
    simp [Matrix.trace, Fin.sum_univ_two, smoluchowskiB]
  have hdet : smoluchowskiB.det = 2 := by
    simp [Matrix.det_fin_two, smoluchowskiB]
  rw [htr, hdet]
  simp only [Polynomial.C_neg, Polynomial.C_ofNat]
  ring

/-- The complex eigenvalues of `smoluchowskiB` are $-1 \pm i$, both with strictly negative real
part $-1 < 0$. -/
theorem aeval_charpoly_smoluchowskiB_eq_zero_iff (z : ℂ) :
    Polynomial.aeval z smoluchowskiB.charpoly = 0 ↔
      z = -1 + Complex.I ∨ z = -1 - Complex.I := by
  rw [charpoly_smoluchowskiB]
  simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
  have hfac : (z + 1) ^ 2 + 1 = (z - (-1 + Complex.I)) * (z - (-1 - Complex.I)) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Every complex root of `smoluchowskiB.charpoly` has strictly negative real part $-1$. -/
theorem re_neg_of_aeval_charpoly_smoluchowskiB_eq_zero {z : ℂ}
    (hz : Polynomial.aeval z smoluchowskiB.charpoly = 0) :
    z.re = -1 ∧ z.re < 0 := by
  rcases (aeval_charpoly_smoluchowskiB_eq_zero_iff z).mp hz with rfl | rfl <;> norm_num

private lemma exp_smul_smoluchowskiB (s : ℝ) :
    NormedSpace.exp (s • smoluchowskiB) =
      Real.exp (-s) • (Real.cos s • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        Real.sin s • (smoluchowskiB + 1)) := by
  set J := smoluchowskiB + 1
  have hJ2 : J * J = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, smoluchowskiB, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  set E : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun u ↦ Real.exp (-u) • (Real.cos u • 1 + Real.sin u • J)
  have hBJ : ∀ u : ℝ, smoluchowskiB * (Real.cos u • 1 + Real.sin u • J) =
      (-Real.cos u - Real.sin u) • 1 + (Real.cos u - Real.sin u) • J := fun u ↦ by
    have hB : smoluchowskiB = -1 + J := by simp [J]
    rw [hB, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul,
      Matrix.one_mul, Matrix.mul_one, hJ2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have hE_deriv : ∀ u : ℝ, HasDerivAt E (smoluchowskiB * E u) u := fun u ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    have h2 : HasDerivAt (fun v : ℝ ↦ Real.cos v • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        Real.sin v • J) ((-Real.sin u) • 1 + Real.cos u • J) u :=
      ((Real.hasDerivAt_cos u).smul_const 1).add ((Real.hasDerivAt_sin u).smul_const J)
    have hprod := h1.smul h2
    refine hprod.congr_deriv ?_
    simp only [E]
    rw [Matrix.mul_smul, hBJ u]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  set G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ NormedSpace.exp (-u • smoluchowskiB) * E u
  have hG_deriv : ∀ u : ℝ, HasDerivAt G 0 u := fun u ↦ by
    have hexp : HasDerivAt (fun v : ℝ ↦ NormedSpace.exp (v • (-smoluchowskiB)))
        (NormedSpace.exp (u • (-smoluchowskiB)) * (-smoluchowskiB)) u :=
      hasDerivAt_exp_smul_const (-smoluchowskiB) u
    have hexp' : HasDerivAt (fun v : ℝ ↦ NormedSpace.exp (-v • smoluchowskiB))
        (-(NormedSpace.exp (-u • smoluchowskiB) * smoluchowskiB)) u := by
      simpa only [smul_neg, neg_smul, Matrix.mul_neg] using hexp
    have hmul := hexp'.mul (hE_deriv u)
    refine hmul.congr_deriv ?_
    rw [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hG_deriv u).differentiableAt)
    (fun u ↦ (hG_deriv u).deriv) s 0
  have hG0 : G 0 = 1 := by simp [G, E]
  rw [hG0] at hconst
  calc NormedSpace.exp (s • smoluchowskiB)
      = NormedSpace.exp (s • smoluchowskiB) * G s := by rw [hconst, Matrix.mul_one]
    _ = E s := by simp [G, neg_smul]

/-- Explicit determinant formula
$\det Q(t) = \frac{e^{-2t}}{16}(\cosh(2t) + \cos(2t) - 2)$ for the Smoluchowski–Kramers
covariance matrix. -/
theorem det_covarianceMatrix_smoluchowski (t : ℝ) :
    (covarianceMatrix smoluchowskiQ smoluchowskiB t).det =
      Real.exp (-2 * t) / 16 * (Real.cosh (2 * t) + Real.cos (2 * t) - 2) := by
  have hentry : ∀ (s : ℝ),
      (NormedSpace.exp (s • smoluchowskiB) * smoluchowskiQ *
        (NormedSpace.exp (s • smoluchowskiB)).transpose) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then Real.exp (-2 * s) * (Real.cos s - Real.sin s) ^ 2
        else if i = 1 ∧ j = 1 then Real.exp (-2 * s) * Real.sin s ^ 2
        else Real.exp (-2 * s) * ((Real.cos s - Real.sin s) * Real.sin s) := fun s ↦ by
    have hexp_sq : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
      rw [sq, ← Real.exp_add]
      have hneg2 : -s + -s = -2 * s := by ring
      rw [hneg2]
    rw [exp_smul_smoluchowskiB s]
    ext i j
    rw [Matrix.of_apply]
    fin_cases i <;> fin_cases j
    · simp only [smoluchowskiQ, smoluchowskiB, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
        Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta,
        and_self, ite_true, one_ne_zero, and_false, ite_false, zero_ne_one, false_and]
      linear_combination (Real.cos s - Real.sin s) ^ 2 * hexp_sq
    · simp only [smoluchowskiQ, smoluchowskiB, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
        Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        and_self, ite_true, one_ne_zero, and_false, ite_false, zero_ne_one, false_and]
      linear_combination ((Real.cos s - Real.sin s) * Real.sin s) * hexp_sq
    · simp only [smoluchowskiQ, smoluchowskiB, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
        Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        and_self, ite_true, one_ne_zero, and_false, ite_false, zero_ne_one, false_and]
      linear_combination ((Real.cos s - Real.sin s) * Real.sin s) * hexp_sq
    · simp only [smoluchowskiQ, smoluchowskiB, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
        Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.mk_one,
        and_self, ite_true, one_ne_zero, and_false, ite_false, false_and]
      linear_combination Real.sin s ^ 2 * hexp_sq
  have hlin_all : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul 2
  have hlin_neg_all : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul (-2)
  have he_all : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (-2 * Real.exp (-2 * s)) s :=
    fun s ↦ by
      simpa only [Function.comp_def, mul_comm (Real.exp (-2 * s)) (-2)] using
        (Real.hasDerivAt_exp (-2 * s)).comp s (hlin_neg_all s)
  have hs2_all : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Real.sin (2 * u)) (2 * Real.cos (2 * s)) s :=
    fun s ↦ by
      simpa only [Function.comp_def, mul_comm (Real.cos (2 * s)) 2] using
        (Real.hasDerivAt_sin (2 * s)).comp s (hlin_all s)
  have hc2_all : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Real.cos (2 * u)) (-2 * Real.sin (2 * s)) s :=
    fun s ↦ by
      exact ((Real.hasDerivAt_cos (2 * s)).comp s (hlin_all s)).congr_deriv (by ring)
  have h00 : covarianceMatrix smoluchowskiQ smoluchowskiB t 0 0 =
      (1 - Real.exp (-2 * t) * (2 - Real.sin (2 * t) - Real.cos (2 * t))) / 4 := by
    rw [covarianceMatrix_apply]
    simp_rw [hentry, Matrix.of_apply, and_self, ite_true]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦
          -(Real.exp (-2 * u) * (2 - Real.sin (2 * u) - Real.cos (2 * u))) / 4)
          (Real.exp (-2 * s) * (Real.cos s - Real.sin s) ^ 2) s := fun s _ ↦ by
      have hsub1 : HasDerivAt (fun u : ℝ ↦ 2 - Real.sin (2 * u) - Real.cos (2 * u))
          (-2 * Real.cos (2 * s) + 2 * Real.sin (2 * s)) s := by
        exact (((hasDerivAt_const s (2 : ℝ)).sub (hs2_all s)).sub (hc2_all s)).congr_deriv (by ring)
      have hcomb := (((he_all s).mul hsub1).neg).div_const 4
      refine hcomb.congr_deriv ?_
      have hsin : Real.sin (2 * s) = 2 * Real.sin s * Real.cos s := Real.sin_two_mul s
      have hsq : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
      linear_combination
        -(Real.exp (-2 * s)) * hsin - Real.exp (-2 * s) * hsq
    have hint_cont : Continuous (fun u : ℝ ↦ Real.exp (-2 * u) * (Real.cos u - Real.sin u) ^ 2) :=
      by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_cont.intervalIntegrable 0 t)]
    simp
    ring
  have h11 : covarianceMatrix smoluchowskiQ smoluchowskiB t 1 1 =
      (1 - Real.exp (-2 * t) * (2 - Real.cos (2 * t) + Real.sin (2 * t))) / 8 := by
    rw [covarianceMatrix_apply]
    have hsimp : ∀ s : ℝ, (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then Real.exp (-2 * s) * (Real.cos s - Real.sin s) ^ 2
        else if i = 1 ∧ j = 1 then Real.exp (-2 * s) * Real.sin s ^ 2
        else Real.exp (-2 * s) * ((Real.cos s - Real.sin s) * Real.sin s)) 1 1 =
        Real.exp (-2 * s) * Real.sin s ^ 2 := fun s ↦ by simp
    simp_rw [hentry, hsimp]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦
          -(Real.exp (-2 * u) * (2 - Real.cos (2 * u) + Real.sin (2 * u))) / 8)
          (Real.exp (-2 * s) * Real.sin s ^ 2) s := fun s _ ↦ by
      have hsub1 : HasDerivAt (fun u : ℝ ↦ 2 - Real.cos (2 * u) + Real.sin (2 * u))
          (2 * Real.sin (2 * s) + 2 * Real.cos (2 * s)) s := by
        exact (((hasDerivAt_const s (2 : ℝ)).sub (hc2_all s)).add (hs2_all s)).congr_deriv (by ring)
      have hcomb := (((he_all s).mul hsub1).neg).div_const 8
      refine hcomb.congr_deriv ?_
      have hcos : Real.cos (2 * s) = 1 - 2 * Real.sin s ^ 2 := @Real.cos_two_mul_eq_one_sub s
      linear_combination -(Real.exp (-2 * s) / 2) * hcos
    have hint_cont : Continuous (fun u : ℝ ↦ Real.exp (-2 * u) * Real.sin u ^ 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_cont.intervalIntegrable 0 t)]
    simp
    ring
  have h01 : covarianceMatrix smoluchowskiQ smoluchowskiB t 0 1 =
      Real.exp (-2 * t) * (1 - Real.cos (2 * t)) / 4 := by
    rw [covarianceMatrix_apply]
    have hsimp : ∀ s : ℝ, (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then Real.exp (-2 * s) * (Real.cos s - Real.sin s) ^ 2
        else if i = 1 ∧ j = 1 then Real.exp (-2 * s) * Real.sin s ^ 2
        else Real.exp (-2 * s) * ((Real.cos s - Real.sin s) * Real.sin s)) 0 1 =
        Real.exp (-2 * s) * ((Real.cos s - Real.sin s) * Real.sin s) := fun s ↦ by simp
    simp_rw [hentry, hsimp]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u) * (1 - Real.cos (2 * u)) / 4)
          (Real.exp (-2 * s) * ((Real.cos s - Real.sin s) * Real.sin s)) s := fun s _ ↦ by
      have hsub1 : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos (2 * u)) (2 * Real.sin (2 * s)) s := by
        exact ((hasDerivAt_const s (1 : ℝ)).sub (hc2_all s)).congr_deriv (by ring)
      have hcomb := ((he_all s).mul hsub1).div_const 4
      refine hcomb.congr_deriv ?_
      have hsin : Real.sin (2 * s) = 2 * Real.sin s * Real.cos s := Real.sin_two_mul s
      have hcos : Real.cos (2 * s) = 1 - 2 * Real.sin s ^ 2 := @Real.cos_two_mul_eq_one_sub s
      linear_combination
        (Real.exp (-2 * s) / 2) * hsin + (Real.exp (-2 * s) / 2) * hcos
    have hint_cont : Continuous (fun u : ℝ ↦
        Real.exp (-2 * u) * ((Real.cos u - Real.sin u) * Real.sin u)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_cont.intervalIntegrable 0 t)]
    simp
  have h10 : covarianceMatrix smoluchowskiQ smoluchowskiB t 1 0 =
      covarianceMatrix smoluchowskiQ smoluchowskiB t 0 1 := by
    have hsymm := isHermitian_covarianceMatrix posSemidef_smoluchowskiQ.isHermitian smoluchowskiB t
    exact (congrArg (fun A ↦ A 1 0) hsymm.eq).symm
  have hneg : -(2 * t) = -2 * t := by ring
  rw [Matrix.det_fin_two, h00, h11, h10, h01, Real.cosh_eq, hneg]
  have hpyth : Real.cos (2 * t) ^ 2 + Real.sin (2 * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * t)
  have hexp_inv : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add]
    simp
  linear_combination
    -(Real.exp (-2 * t) ^ 2 / 32) * hpyth - (1 / 32) * hexp_inv

/-- Strict positivity $\det Q(t) > 0$ of the Smoluchowski–Kramers covariance determinant for every
$t > 0$. -/
theorem det_covarianceMatrix_smoluchowski_pos {t : ℝ} (ht : 0 < t) :
    0 < (covarianceMatrix smoluchowskiQ smoluchowskiB t).det := by
  rw [det_covarianceMatrix_smoluchowski]
  refine mul_pos (by positivity) ?_
  set u := 2 * t
  have hu : 0 < u := by positivity
  set φ : ℝ → ℝ := fun v ↦ Real.cosh v + Real.cos v - 2
  set φ' : ℝ → ℝ := fun v ↦ Real.sinh v - Real.sin v
  have hφ_deriv : ∀ v : ℝ, HasDerivAt φ (φ' v) v := fun v ↦ by
    exact (((Real.hasDerivAt_cosh v).add (Real.hasDerivAt_cos v)).sub_const 2).congr_deriv
      (by simp [φ']; ring)
  have hφ'_deriv : ∀ v : ℝ, HasDerivAt φ' (Real.cosh v - Real.cos v) v := fun v ↦
    (Real.hasDerivAt_sinh v).sub (Real.hasDerivAt_sin v)
  have hφ''_pos : ∀ v > 0, 0 < Real.cosh v - Real.cos v := fun v hv ↦ by
    have hcosh_gt : 1 < Real.cosh v := by
      rw [Real.cosh_eq]
      have hsq : 0 < (Real.exp v - 1) ^ 2 :=
        sq_pos_of_ne_zero (by linarith [Real.one_lt_exp_iff.mpr hv])
      have hexp : Real.exp v * Real.exp (-v) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-v)]
    linarith [Real.cos_le_one v]
  have hφ'_mono : StrictMonoOn φ' (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun v _ ↦ (hφ'_deriv v).continuousAt.continuousWithinAt) fun v hv ↦ by
        rw [interior_Ici] at hv
        rw [(hφ'_deriv v).deriv]
        exact hφ''_pos v hv
  have hφ_mono : StrictMonoOn φ (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun v _ ↦ (hφ_deriv v).continuousAt.continuousWithinAt) fun v hv ↦ by
        rw [interior_Ici] at hv
        rw [(hφ_deriv v).deriv]
        have h0 : φ' 0 = 0 := by simp [φ']
        rw [← h0]
        exact hφ'_mono Set.self_mem_Ici (le_of_lt hv) hv
  have hφ0 : φ 0 = 0 := by
    simp [φ]
    norm_num
  change 0 < φ u
  rw [← hφ0]
  exact hφ_mono Set.self_mem_Ici hu.le hu

/-- Positive definiteness of the Smoluchowski–Kramers covariance matrix for every $t > 0$. -/
theorem posDef_covarianceMatrix_smoluchowski {t : ℝ} (ht : 0 < t) :
    (covarianceMatrix smoluchowskiQ smoluchowskiB t).PosDef :=
  (posSemidef_covarianceMatrix posSemidef_smoluchowskiQ smoluchowskiB
    ht.le).posDef_iff_det_ne_zero.mpr (det_covarianceMatrix_smoluchowski_pos ht).ne'

/-! #### Kolmogorov $2n \times 2n$ Kinetic Block Example -/

/-- Degenerate diffusion block matrix $Q = \begin{pmatrix} I_n & O_n \\ O_n & O_n \end{pmatrix}$
of Kolmogorov's kinetic equation on $\mathbb{R}^{2n}$. -/
def kolmogorovBlockQ (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j ↦ if i.1 < n ∧ i = j then 1 else 0

/-- Nilpotent drift block matrix $B = \begin{pmatrix} O_n & O_n \\ I_n & O_n \end{pmatrix}$
of Kolmogorov's kinetic equation on $\mathbb{R}^{2n}$. -/
def kolmogorovBlockB (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j ↦ if j.1 + n = i.1 then 1 else 0

/-- Positive semidefiniteness of `kolmogorovBlockQ n`. -/
theorem posSemidef_kolmogorovBlockQ (n : ℕ) : (kolmogorovBlockQ n).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [kolmogorovBlockQ]
    · simp [kolmogorovBlockQ, hij, Ne.symm hij]
  · rw [star_trivial]
    have h : x ⬝ᵥ kolmogorovBlockQ n *ᵥ x =
        ∑ i : Fin (2 * n), if i.1 < n then (x i) ^ 2 else 0 := by
      simp only [dotProduct, Matrix.mulVec, kolmogorovBlockQ, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 < n
      · simp [hi, sq]
      · simp [hi]
    rw [h]
    exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity

/-- Nilpotency $B^k = 0$ for all $k \ge 2$ of `kolmogorovBlockB n`. -/
theorem kolmogorovBlockB_pow_eq_zero (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (kolmogorovBlockB n) ^ k = 0 := by
  have hsq : kolmogorovBlockB n * kolmogorovBlockB n = 0 := by
    ext i j
    simp only [Matrix.mul_apply, kolmogorovBlockB, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with h1 h2
    · omega
    · ring
    · ring
    · ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, sq, hsq, Matrix.zero_mul]

private lemma exp_smul_kolmogorovBlockB (n : ℕ) (s : ℝ) :
    NormedSpace.exp (s • kolmogorovBlockB n) = 1 + s • kolmogorovBlockB n := by
  ext i j
  have h := Matrix.exp_series_hasSum_exp_apply (s • kolmogorovBlockB n) i j
  have hvanish : ∀ k ∉ ({0, 1} : Finset ℕ),
      ((k.factorial⁻¹ : ℚ) • ((s • kolmogorovBlockB n) ^ k) i j) = 0 := fun k hk ↦ by
    have hk2 : 2 ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; omega
    rw [smul_pow, kolmogorovBlockB_pow_eq_zero n hk2]
    simp
  have hfin : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((s • kolmogorovBlockB n) ^ k) i j)
      (∑ k ∈ ({0, 1} : Finset ℕ),
        (k.factorial⁻¹ : ℚ) • ((s • kolmogorovBlockB n) ^ k) i j) :=
    hasSum_sum_of_ne_finset_zero hvanish
  rw [h.unique hfin]
  simp

/-- Explicit block formula for the Kolmogorov covariance matrix $Q(t)$ on $\mathbb{R}^{2n}$, pulled
back along the block index equivalence $\mathrm{Fin}\,n \oplus \mathrm{Fin}\,n \simeq
\mathrm{Fin}\,(2n)$. -/
theorem covarianceMatrix_kolmogorovBlock_submatrix (n : ℕ) (t : ℝ) :
    (covarianceMatrix (kolmogorovBlockQ n) (kolmogorovBlockB n) t).submatrix
        (finSumFinEquiv.trans (finCongr (two_mul n).symm))
        (finSumFinEquiv.trans (finCongr (two_mul n).symm)) =
      Matrix.fromBlocks (t • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((t ^ 2 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((t ^ 2 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((t ^ 3 / 3) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  set e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  have he_inl : ∀ a : Fin n, (e (Sum.inl a)).1 = a.1 := fun a ↦ by simp [e]
  have he_inr : ∀ a : Fin n, (e (Sum.inr a)).1 = n + a.1 := fun a ↦ by
    simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
      Fin.val_natAdd]
  have hsub_Q : (kolmogorovBlockQ n).submatrix e e = Matrix.fromBlocks 1 0 0 0 := by
    ext x y
    rcases x with a | a <;> rcases y with b | b
    · simp [kolmogorovBlockQ, he_inl, Fin.ext_iff, Matrix.one_apply]
    · have hne : e (Sum.inl a) ≠ e (Sum.inr b) := e.injective.ne (by simp)
      simp [kolmogorovBlockQ, hne]
    · have hlt : ¬ (e (Sum.inr a)).1 < n := by rw [he_inr]; omega
      simp [kolmogorovBlockQ, hlt]
    · have hlt : ¬ (e (Sum.inr a)).1 < n := by rw [he_inr]; omega
      simp [kolmogorovBlockQ, hlt]
  have hsub_B : (kolmogorovBlockB n).submatrix e e = Matrix.fromBlocks 0 0 1 0 := by
    ext x y
    rcases x with a | a <;> rcases y with b | b
    · have h : (e (Sum.inl b)).1 + n ≠ (e (Sum.inl a)).1 := by rw [he_inl, he_inl]; omega
      simp [kolmogorovBlockB, h]
    · have h : (e (Sum.inr b)).1 + n ≠ (e (Sum.inl a)).1 := by rw [he_inr, he_inl]; omega
      simp [kolmogorovBlockB, h]
    · simp only [Matrix.submatrix_apply, kolmogorovBlockB, Matrix.of_apply, he_inl, he_inr,
        Matrix.fromBlocks_apply₂₁, Matrix.one_apply, Fin.ext_iff]
      by_cases hab : a.1 = b.1
      · have heq : b.1 + n = n + a.1 := by omega
        rw [ite_eq_left heq, ite_eq_left hab]
      · have hne : b.1 + n ≠ n + a.1 := by omega
        rw [ite_eq_right hne, ite_eq_right hab]
    · have h : (e (Sum.inr b)).1 + n ≠ (e (Sum.inr a)).1 := by rw [he_inr, he_inr]; omega
      simp [kolmogorovBlockB, h]
  have hint : ∀ s : ℝ,
      ((NormedSpace.exp (s • kolmogorovBlockB n) * kolmogorovBlockQ n *
        (NormedSpace.exp (s • kolmogorovBlockB n)).transpose)).submatrix e e =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (s • 1) (s • 1) (s ^ 2 • 1) := fun s ↦ by
    rw [exp_smul_kolmogorovBlockB, ← Matrix.submatrix_mul_equiv _ _ _ e,
      ← Matrix.submatrix_mul_equiv _ _ _ e, hsub_Q]
    have h1 : (1 + s • kolmogorovBlockB n).submatrix e e = Matrix.fromBlocks 1 0 (s • 1) 1 := by
      have hadd : (1 + s • kolmogorovBlockB n).submatrix e e =
          (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ).submatrix e e +
            s • (kolmogorovBlockB n).submatrix e e := by
        ext x y
        simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply]
      rw [hadd, Matrix.submatrix_one_equiv, hsub_B, ← Matrix.fromBlocks_one]
      ext x y
      rcases x with a | a <;> rcases y with b | b <;> simp [Matrix.one_apply]
    have h2 : (1 + s • kolmogorovBlockB n).transpose.submatrix e e =
        Matrix.fromBlocks 1 (s • 1) 0 1 := by
      rw [← Matrix.transpose_submatrix, h1, Matrix.fromBlocks_transpose, Matrix.transpose_one,
        Matrix.transpose_zero, Matrix.transpose_smul, Matrix.transpose_one]
    rw [h1, h2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [sq, smul_smul]
  ext x y
  rw [Matrix.submatrix_apply, covarianceMatrix_apply]
  have hpt : ∀ s : ℝ,
      (NormedSpace.exp (s • kolmogorovBlockB n) * kolmogorovBlockQ n *
        (NormedSpace.exp (s • kolmogorovBlockB n)).transpose) (e x) (e y) =
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (s • 1) (s • 1) (s ^ 2 • 1)) x y :=
    fun s ↦ congrArg (fun M ↦ M x y) (hint s)
  simp_rw [hpt]
  rcases x with a | a <;> rcases y with b | b
  · by_cases hab : a = b <;> simp [hab]
  · by_cases hab : a = b <;> simp [hab]
  · by_cases hab : a = b <;> simp [hab]
  · by_cases hab : a = b
    · simp [hab]; norm_num
    · simp [hab]

/-- Explicit determinant formula $\det Q(t) = (1/12)^n t^{4n}$ for Kolmogorov's $2n \times 2n$
covariance matrix. -/
theorem det_covarianceMatrix_kolmogorovBlock (n : ℕ) (t : ℝ) :
    (covarianceMatrix (kolmogorovBlockQ n) (kolmogorovBlockB n) t).det =
      (1 / 12 : ℝ) ^ n * t ^ (4 * n) := by
  set e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  rw [← Matrix.det_submatrix_equiv_self e, covarianceMatrix_kolmogorovBlock_submatrix]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · have hzero : Matrix.fromBlocks ((0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((0 ^ 2 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((0 ^ 2 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((0 ^ 3 / 3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
      ext x y; rcases x with a | a <;> rcases y with b | b <;> simp
    have : Nonempty (Fin n ⊕ Fin n) := Nonempty.intro (Sum.inl ⟨0, Nat.pos_of_ne_zero hn⟩)
    rw [hzero, Matrix.det_zero, zero_pow (by positivity), mul_zero]
  · let _ : Invertible (t • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
      { invOf := t⁻¹ • 1
        invOf_mul_self := by rw [smul_mul_smul_comm, inv_mul_cancel₀ ht, one_smul, mul_one]
        mul_invOf_self := by rw [smul_mul_smul_comm, mul_inv_cancel₀ ht, one_smul, mul_one] }
    rw [Matrix.det_fromBlocks₁₁]
    have hinv : ⅟(t • (1 : Matrix (Fin n) (Fin n) ℝ)) = t⁻¹ • 1 := rfl
    have hschur : (t ^ 3 / 3) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        ((t ^ 2 / 2) • 1) * (t⁻¹ • 1) * ((t ^ 2 / 2) • 1) =
        (t ^ 3 / 12) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sub_smul]
      congr 1
      field_simp [ht]
      ring
    rw [hinv, hschur, Matrix.det_smul, Matrix.det_smul, Matrix.det_one, mul_one, mul_one,
      Fintype.card_fin]
    have hpow : t ^ n * (t ^ 3 / 12) ^ n = (1 / 12 : ℝ) ^ n * t ^ (4 * n) := by
      rw [div_eq_mul_inv, mul_pow, ← mul_assoc, ← pow_mul, ← pow_add]
      have h4 : n + 3 * n = 4 * n := by omega
      rw [h4, one_div, inv_pow, mul_comm]
    exact hpow

/-- Strict positivity $\det Q(t) > 0$ of Kolmogorov's covariance determinant for $t > 0$. -/
theorem det_covarianceMatrix_kolmogorovBlock_pos (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < (covarianceMatrix (kolmogorovBlockQ n) (kolmogorovBlockB n) t).det := by
  rw [det_covarianceMatrix_kolmogorovBlock]
  positivity

/-- Positive definiteness of Kolmogorov's $2n \times 2n$ covariance matrix for every $t > 0$. -/
theorem posDef_covarianceMatrix_kolmogorovBlock (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (covarianceMatrix (kolmogorovBlockQ n) (kolmogorovBlockB n) t).PosDef :=
  (posSemidef_covarianceMatrix (posSemidef_kolmogorovBlockQ n) (kolmogorovBlockB n)
    ht.le).posDef_iff_det_ne_zero.mpr (det_covarianceMatrix_kolmogorovBlock_pos n ht).ne'

/-! ### 2. Standard Gaussian Measure, Bargmann Transform, and Class $\mathscr{K}(\mathbb{R}^m)$ -/

/-- The normalized standard Gaussian probability measure
$d\gamma(x) = (2\pi)^{-m/2} e^{-|x|^2/2} \, dx$ on $\mathbb{R}^m$. -/
noncomputable abbrev ouGaussianMeasure (m : ℕ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  stdGaussian (EuclideanSpace ℝ (Fin m))

/-- Explicit real density $\gamma(x) = (2\pi)^{-m/2} e^{-|x|^2/2}$ of `ouGaussianMeasure m` with
respect to Lebesgue measure on $\mathbb{R}^m$. -/
@[expose] noncomputable def ouGaussianDensity (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

/-- Unfolding formula for `ouGaussianDensity`. -/
@[simp, grind =]
theorem ouGaussianDensity_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ouGaussianDensity m x = (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) :=
  rfl

/-- Strict positivity of `ouGaussianDensity m x`. -/
theorem ouGaussianDensity_pos (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    0 < ouGaussianDensity m x := by
  rw [ouGaussianDensity_apply]
  positivity

/-- Measurability of `ouGaussianDensity m`. -/
@[fun_prop]
theorem measurable_ouGaussianDensity (m : ℕ) : Measurable (ouGaussianDensity m) := by
  unfold ouGaussianDensity
  fun_prop

/-- Representation of `ouGaussianMeasure m` as Lebesgue measure weighted by
`ouGaussianDensity m`. -/
theorem ouGaussianMeasure_eq_withDensity (m : ℕ) :
    ouGaussianMeasure m =
      volume.withDensity fun x ↦ ENNReal.ofReal (ouGaussianDensity m x) := by
  simpa [ouGaussianMeasure, ouGaussianDensity, Fintype.card_fin] using
    TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin m)

/-- Total mass $\int_{\mathbb{R}^m} d\gamma = 1$ of `ouGaussianMeasure m`. -/
theorem ouGaussianMeasure_univ (m : ℕ) : ouGaussianMeasure m Set.univ = 1 :=
  measure_univ

/-- The Bargmann transform $\psi(x) = e^{-|x|^2/4} \varphi(x)$ mapping functions in Gaussian space
to functions in Lebesgue space. -/
@[expose] noncomputable def bargmannPsi {m : ℕ} {E : Type*} [SMul ℝ E]
    (φ : EuclideanSpace ℝ (Fin m) → E) (x : EuclideanSpace ℝ (Fin m)) : E :=
  Real.exp (-‖x‖ ^ 2 / 4) • φ x

/-- The inverse Bargmann transform $\varphi(x) = e^{|x|^2/4} \psi(x)$ mapping functions in Lebesgue
space back to functions in Gaussian space. -/
@[expose] noncomputable def bargmannPhi {m : ℕ} {E : Type*} [SMul ℝ E]
    (ψ : EuclideanSpace ℝ (Fin m) → E) (x : EuclideanSpace ℝ (Fin m)) : E :=
  Real.exp (‖x‖ ^ 2 / 4) • ψ x

/-- Unfolding formula for `bargmannPsi`. -/
@[simp, grind =]
theorem bargmannPsi_apply {m : ℕ} {E : Type*} [SMul ℝ E]
    (φ : EuclideanSpace ℝ (Fin m) → E) (x : EuclideanSpace ℝ (Fin m)) :
    bargmannPsi φ x = Real.exp (-‖x‖ ^ 2 / 4) • φ x :=
  rfl

/-- Unfolding formula for `bargmannPhi`. -/
@[simp, grind =]
theorem bargmannPhi_apply {m : ℕ} {E : Type*} [SMul ℝ E]
    (ψ : EuclideanSpace ℝ (Fin m) → E) (x : EuclideanSpace ℝ (Fin m)) :
    bargmannPhi ψ x = Real.exp (‖x‖ ^ 2 / 4) • ψ x :=
  rfl

/-- `bargmannPhi` is a left inverse to `bargmannPsi`. -/
@[simp]
theorem bargmannPhi_bargmannPsi {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (φ : EuclideanSpace ℝ (Fin m) → E) :
    bargmannPhi (bargmannPsi φ) = φ := by
  ext x
  rw [bargmannPhi_apply, bargmannPsi_apply, smul_smul, ← Real.exp_add]
  have h0 : ‖x‖ ^ 2 / 4 + -‖x‖ ^ 2 / 4 = 0 := by ring
  rw [h0, Real.exp_zero, one_smul]

/-- `bargmannPsi` is a right inverse to `bargmannPhi`. -/
@[simp]
theorem bargmannPsi_bargmannPhi {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ψ : EuclideanSpace ℝ (Fin m) → E) :
    bargmannPsi (bargmannPhi ψ) = ψ := by
  ext x
  rw [bargmannPsi_apply, bargmannPhi_apply, smul_smul, ← Real.exp_add]
  have h0 : -‖x‖ ^ 2 / 4 + ‖x‖ ^ 2 / 4 = 0 := by ring
  rw [h0, Real.exp_zero, one_smul]

private lemma sqrt_ouGaussianDensity (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    Real.sqrt (ouGaussianDensity m x) =
      (2 * Real.pi) ^ (-(m : ℝ) / 4) * Real.exp (-‖x‖ ^ 2 / 4) := by
  rw [ouGaussianDensity_apply, Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1 <;> ring_nf

private lemma inv_rpow_neg_div_four (m : ℕ) :
    ((2 * Real.pi) ^ (-(m : ℝ) / 4))⁻¹ = (2 * Real.pi) ^ ((m : ℝ) / 4) := by
  rw [← Real.rpow_neg (by positivity)]
  congr 1
  ring

/-- Exact $L^2$ seminorm identity between $\psi = e^{-|\cdot|^2/4} \varphi$ on Lebesgue space and
$\varphi$ on Gaussian space:
$\|\psi\|_{L^2(\mathbb{R}^m)} = (2\pi)^{m/4} \|\varphi\|_{L^2(\mathbb{R}^m, d\gamma)}$. -/
theorem eLpNorm_bargmannPsi_two_eq {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : EuclideanSpace ℝ (Fin m) → E} (hφ : AEStronglyMeasurable φ volume) :
    eLpNorm (bargmannPsi φ) 2 volume =
      ENNReal.ofReal ((2 * Real.pi) ^ ((m : ℝ) / 4)) * eLpNorm φ 2 (ouGaussianMeasure m) := by
  have hrew : bargmannPsi φ =
      (2 * Real.pi) ^ ((m : ℝ) / 4) • fun x ↦ Real.sqrt (ouGaussianDensity m x) • φ x := by
    ext x
    rw [Pi.smul_apply, smul_smul, sqrt_ouGaussianDensity, ← mul_assoc,
      ← Real.rpow_add (by positivity)]
    have h0 : (m : ℝ) / 4 + -(m : ℝ) / 4 = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul, bargmannPsi_apply]
  rw [hrew, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity),
    ouGaussianMeasure_eq_withDensity,
    TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity volume (ouGaussianDensity m)
      (measurable_ouGaussianDensity m).aemeasurable hφ]

/-- Real-valued $L^2$ norm identity
$\|\psi\|_{L^2(\mathbb{R}^m)} = (2\pi)^{m/4} \|\varphi\|_{L^2(\mathbb{R}^m, d\gamma)}$. -/
theorem lpNorm_bargmannPsi_two_eq {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : EuclideanSpace ℝ (Fin m) → E} (hφ : AEStronglyMeasurable φ volume) :
    lpNorm (bargmannPsi φ) 2 volume =
      (2 * Real.pi) ^ ((m : ℝ) / 4) * lpNorm φ 2 (ouGaussianMeasure m) := by
  simp only [lpNorm, eLpNorm_bargmannPsi_two_eq hφ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * Real.pi) ^ ((m : ℝ) / 4))]

/-- Equivalence between $L^2(\mathbb{R}^m)$ membership of the Bargmann transform
$\psi = e^{-|\cdot|^2/4} \varphi$ and $L^2(\mathbb{R}^m, d\gamma)$ membership of $\varphi$. -/
theorem memLp_bargmannPsi_two_iff {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : EuclideanSpace ℝ (Fin m) → E} (hφ : AEStronglyMeasurable φ volume) :
    MemLp (bargmannPsi φ) 2 volume ↔ MemLp φ 2 (ouGaussianMeasure m) := by
  have hc_pos : ENNReal.ofReal ((2 * Real.pi) ^ ((m : ℝ) / 4)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [memLp_iff, memLp_iff, eLpNorm_bargmannPsi_two_eq hφ]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt⟩
  by_contra htop
  rw [not_lt_top_iff] at htop
  rw [htop, ENNReal.mul_top hc_pos] at hlt
  exact lt_irrefl ⊤ hlt

/-- Witness for the missing $(2\pi)^{m/4}$ normalization factor in Eq. (1.21) of
`arXiv:2509.23466v1`: for $m = 1$ and the constant function $\varphi \equiv 1$,
$\|e^{-|\cdot|^2/4}\|_{L^2(\mathbb{R}^1)} = (2\pi)^{1/4} \ne 1 =
\|1\|_{L^2(\mathbb{R}^1, d\gamma)}$. -/
theorem eLpNorm_bargmannPsi_const_one_ne :
    eLpNorm (bargmannPsi (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℂ))) 2 volume ≠
      eLpNorm (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℂ)) 2 (ouGaussianMeasure 1) := by
  have h1 : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℂ)) 2 (ouGaussianMeasure 1) = 1 := by
    rw [eLpNorm_const' (1 : ℂ) two_ne_zero ENNReal.ofNat_ne_top]
    simp
  rw [eLpNorm_bargmannPsi_two_eq aestronglyMeasurable_const, h1, mul_one]
  intro heq
  have hgt1 : (1 : ℝ) < (2 * Real.pi) ^ ((1 : ℕ) / 4 : ℝ) := by
    refine Real.one_lt_rpow ?_ (by norm_num)
    linarith [Real.pi_gt_three]
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at hreal
  exact hgt1.ne' hreal

/-- Bundled normalized Bargmann linear isometric equivalence
$L^2(\mathbb{R}^m, d\gamma) \simeq_{\mathrm{li}} L^2(\mathbb{R}^m)$ given on representatives by
$\varphi \mapsto (2\pi)^{-m/4} e^{-|\cdot|^2/4} \varphi$. -/
noncomputable def bargmannL2Equiv (𝕜 : Type*) {E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (m : ℕ) :
    Lp E 2 (ouGaussianMeasure m) ≃ₗᵢ[𝕜] Lp E 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (by exact ouGaussianMeasure_eq_withDensity m)).trans
    (TauCeti.weightL2Isometry 𝕜 volume (ouGaussianDensity m)
      (by exact Filter.Eventually.of_forall (ouGaussianDensity_pos m))
      (by exact (measurable_ouGaussianDensity m).aemeasurable))

/-- Pointwise representative formula for `bargmannL2Equiv`: almost everywhere with respect to
Lebesgue measure, `(bargmannL2Equiv 𝕜 m f) x = (2π)^{-m/4} e^{-‖x‖²/4} • f x`. -/
theorem coeFn_bargmannL2Equiv (𝕜 : Type*) {E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (m : ℕ) (f : Lp E 2 (ouGaussianMeasure m)) :
    ⇑(bargmannL2Equiv 𝕜 m f) =ᵐ[volume]
      fun x ↦
        (2 * Real.pi) ^ (-(m : ℝ) / 4) • bargmannPsi (f : EuclideanSpace ℝ (Fin m) → E) x := by
  have hw := TauCeti.coeFn_weightL2Isometry 𝕜 volume (ouGaussianDensity m)
    (Filter.Eventually.of_forall (ouGaussianDensity_pos m))
    (measurable_ouGaussianDensity m).aemeasurable
    (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (ouGaussianMeasure_eq_withDensity m) f)
  refine hw.trans ?_
  filter_upwards with x
  rw [TauCeti.coeFn_castLpₗᵢ, sqrt_ouGaussianDensity, mul_smul, bargmannPsi_apply]

/-- Pointwise representative formula for `(bargmannL2Equiv 𝕜 m).symm`: almost everywhere with
respect to Gaussian measure, `(bargmannL2Equiv 𝕜 m).symm g x = (2π)^{m/4} e^{‖x‖²/4} • g x`. -/
theorem coeFn_bargmannL2Equiv_symm (𝕜 : Type*) {E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (m : ℕ)
    (g : Lp E 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ⇑((bargmannL2Equiv 𝕜 m).symm g) =ᵐ[ouGaussianMeasure m]
      fun x ↦ (2 * Real.pi) ^ ((m : ℝ) / 4) • bargmannPhi (g : EuclideanSpace ℝ (Fin m) → E) x := by
  have hw := TauCeti.coeFn_weightL2Isometry_symm 𝕜 volume (ouGaussianDensity m)
    (Filter.Eventually.of_forall (ouGaussianDensity_pos m))
    (measurable_ouGaussianDensity m).aemeasurable g
  have hvol : ⇑((TauCeti.weightL2Isometry 𝕜 volume (ouGaussianDensity m)
      (Filter.Eventually.of_forall (ouGaussianDensity_pos m))
      (measurable_ouGaussianDensity m).aemeasurable).symm g) =ᵐ[ouGaussianMeasure m]
      fun x ↦ (Real.sqrt (ouGaussianDensity m x))⁻¹ • g x := by
    rw [ouGaussianMeasure_eq_withDensity]
    exact hw.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [hvol] with x hx
  have hsymm : (bargmannL2Equiv 𝕜 m).symm g =
      (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (ouGaussianMeasure_eq_withDensity m)).symm
        ((TauCeti.weightL2Isometry 𝕜 volume (ouGaussianDensity m)
          (Filter.Eventually.of_forall (ouGaussianDensity_pos m))
          (measurable_ouGaussianDensity m).aemeasurable).symm g) := rfl
  rw [hsymm, TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ, hx, sqrt_ouGaussianDensity,
    _root_.mul_inv_rev, inv_rpow_neg_div_four, ← Real.exp_neg, neg_div, neg_neg, mul_comm,
    mul_smul, bargmannPhi_apply]

/-- Garofalo's functional class
$\mathscr{K}(\mathbb{R}^m) = \{\varphi \in C^\infty(\mathbb{R}^m) \mid
e^{-|\cdot|^2/4} \varphi \in \mathscr{S}(\mathbb{R}^m)\}$. -/
@[expose] def IsInClassK {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : EuclideanSpace ℝ (Fin m) → F) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∃ ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) F, ∀ x, ψ x = bargmannPsi φ x

/-- Characterization of `IsInClassK`. -/
theorem isInClassK_iff {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : EuclideanSpace ℝ (Fin m) → F) :
    IsInClassK φ ↔
      ContDiff ℝ ∞ φ ∧
        ∃ ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) F, ∀ x, ψ x = bargmannPsi φ x :=
  Iff.rfl

/-- Every Schwartz function $\psi \in \mathscr{S}(\mathbb{R}^m)$ produces a member
$\varphi = e^{|\cdot|^2/4} \psi \in \mathscr{K}(\mathbb{R}^m)$ via the inverse Bargmann
transform. -/
theorem isInClassK_bargmannPhi {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) F) :
    IsInClassK (bargmannPhi (ψ : EuclideanSpace ℝ (Fin m) → F)) := by
  refine ⟨?_, ψ, fun x ↦ ?_⟩
  · have hexp : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin m) ↦ Real.exp (‖x‖ ^ 2 / 4)) :=
      Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).div_const 4)
    exact hexp.smul (ψ.smooth ⊤)
  · exact (congrFun (bargmannPsi_bargmannPhi (ψ : EuclideanSpace ℝ (Fin m) → F)) x).symm

/-- Every smooth function $\varphi : \mathbb{R}^m \to \mathbb{C}$ of temperate growth belongs to
$\mathscr{K}(\mathbb{R}^m)$. -/
theorem isInClassK_of_hasTemperateGrowth {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hφ : φ.HasTemperateGrowth) : IsInClassK φ := by
  have hb : (0 : ℝ) < ((1 / 4 : ℂ)).re := by norm_num
  let g : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ := SchwartzMap.gaussian hb
  refine ⟨hφ.1, SchwartzMap.smulLeftCLM ℂ φ g, fun x ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hφ, SchwartzMap.gaussian_apply, smul_eq_mul,
    bargmannPsi_apply, Complex.real_smul, mul_comm]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Constant functions belong to $\mathscr{K}(\mathbb{R}^m)$. -/
theorem isInClassK_const (m : ℕ) (c : ℂ) :
    IsInClassK (fun _ : EuclideanSpace ℝ (Fin m) ↦ c) :=
  isInClassK_of_hasTemperateGrowth (Function.HasTemperateGrowth.const c)

/-- Every function $\varphi \in \mathscr{K}(\mathbb{R}^m)$ belongs to
$L^2(\mathbb{R}^m, d\gamma)$. -/
theorem IsInClassK.memLp_two_ouGaussianMeasure {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : EuclideanSpace ℝ (Fin m) → F} (hφ : IsInClassK φ) :
    MemLp φ 2 (ouGaussianMeasure m) := by
  obtain ⟨hφ_smooth, ψ, hψ⟩ := hφ
  have hψ_eq : (ψ : EuclideanSpace ℝ (Fin m) → F) = bargmannPsi φ := funext hψ
  have hψ_lp : MemLp (bargmannPsi φ) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
    rw [← hψ_eq]
    exact ψ.memLp 2 volume
  have heq := eLpNorm_bargmannPsi_two_eq (hφ := hφ_smooth.continuous.aestronglyMeasurable)
  have hpos : ENNReal.ofReal ((2 * Real.pi) ^ ((m : ℝ) / 4)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hlt : eLpNorm φ 2 (ouGaussianMeasure m) < ⊤ := by
    by_contra htop
    rw [not_lt_top_iff] at htop
    have hmul_top : ENNReal.ofReal ((2 * Real.pi) ^ ((m : ℝ) / 4)) *
        eLpNorm φ 2 (ouGaussianMeasure m) = ⊤ := by
      rw [htop, ENNReal.mul_top hpos]
    exact hψ_lp.eLpNorm_lt_top.ne (heq.trans hmul_top)
  have hae : AEStronglyMeasurable φ (ouGaussianMeasure m) :=
    hφ_smooth.continuous.aestronglyMeasurable
  rw [memLp_iff]
  exact hlt

/-- Density of $\mathscr{K}(\mathbb{R}^m)$ in $L^2(\mathbb{R}^m, d\gamma)$: the $L^2$ equivalence
classes of functions in $\mathscr{K}(\mathbb{R}^m)$ are dense in
$L^2(\mathbb{R}^m, d\gamma)$. -/
theorem dense_classK_toLp (m : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Dense {f : Lp F 2 (ouGaussianMeasure m) |
      ∃ (φ : EuclideanSpace ℝ (Fin m) → F) (hφ : IsInClassK φ),
        (hφ.memLp_two_ouGaussianMeasure).toLp φ = f} := by
  let U := bargmannL2Equiv ℝ (E := F) m
  have hschwartz : DenseRange
      (U.symm ∘ SchwartzMap.toLpCLM ℝ (E := EuclideanSpace ℝ (Fin m)) F 2 volume) :=
    U.symm.surjective.denseRange.comp
      (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin m)) (F := F) (μ := volume)
        ENNReal.ofNat_ne_top)
      U.symm.continuous
  refine hschwartz.mono ?_
  rintro _ ⟨ψ, rfl⟩
  let φ : EuclideanSpace ℝ (Fin m) → F :=
    fun x ↦ (2 * Real.pi) ^ ((m : ℝ) / 4) • bargmannPhi (ψ : EuclideanSpace ℝ (Fin m) → F) x
  have hφK : IsInClassK φ := by
    have hc : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin m) ↦ Real.exp (‖x‖ ^ 2 / 4)) :=
      Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).div_const 4)
    refine ⟨(hc.smul (ψ.smooth ⊤)).const_smul _, (2 * Real.pi) ^ ((m : ℝ) / 4) • ψ, fun x ↦ ?_⟩
    simp only [smul_apply, φ, bargmannPsi_apply]
    rw [smul_comm, ← bargmannPsi_apply, bargmannPsi_bargmannPhi]
  refine ⟨φ, hφK, ?_⟩
  apply Lp.ext
  have h1 := (hφK.memLp_two_ouGaussianMeasure).coeFn_toLp
  have h2 := coeFn_bargmannL2Equiv_symm ℝ (E := F) m (ψ.toLp 2 volume)
  have h3 : (ψ.toLp 2 volume : EuclideanSpace ℝ (Fin m) → F) =ᵐ[ouGaussianMeasure m] ψ := by
    rw [ouGaussianMeasure_eq_withDensity]
    exact (ψ.coeFn_toLp 2 volume).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change (hφK.memLp_two_ouGaussianMeasure).toLp φ x = U.symm (ψ.toLp 2 volume) x
  rw [hx1, hx2]
  simp only [φ, bargmannPhi_apply, hx3]

/-- The fundamental positive dispersion interval $J^+ = (0, \pi)$. -/
@[expose] noncomputable def timeIntervalJPos : Set ℝ := Set.Ioo 0 Real.pi

/-- The fundamental second-half dispersion interval $J^- = (\pi, 2\pi)$. -/
@[expose] noncomputable def timeIntervalJNeg : Set ℝ := Set.Ioo Real.pi (2 * Real.pi)

/-- The fundamental punctured period interval
$J = J^+ \cup J^- = (0, 2\pi) \setminus \{\pi\}$. -/
@[expose] noncomputable def timeIntervalJ : Set ℝ := timeIntervalJPos ∪ timeIntervalJNeg

/-- Membership in `timeIntervalJPos`. -/
@[simp, grind =]
theorem mem_timeIntervalJPos {t : ℝ} : t ∈ timeIntervalJPos ↔ 0 < t ∧ t < Real.pi :=
  Iff.rfl

/-- Membership in `timeIntervalJNeg`. -/
@[simp, grind =]
theorem mem_timeIntervalJNeg {t : ℝ} : t ∈ timeIntervalJNeg ↔ Real.pi < t ∧ t < 2 * Real.pi :=
  Iff.rfl

/-- Characterization of $J = J^+ \cup J^-$ as
$\{t \in (0, 2\pi) \mid \sin t \ne 0\}$. -/
theorem mem_timeIntervalJ_iff_sin_ne_zero {t : ℝ} :
    t ∈ timeIntervalJ ↔ t ∈ Set.Ioo 0 (2 * Real.pi) ∧ Real.sin t ≠ 0 := by
  simp only [timeIntervalJ, Set.mem_union, mem_timeIntervalJPos, mem_timeIntervalJNeg,
    Set.mem_Ioo]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h1, by linarith [Real.pi_pos]⟩, (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'⟩
    · refine ⟨⟨Real.pi_pos.trans h1, h2⟩, ?_⟩
      have hpos : 0 < t - Real.pi := sub_pos.mpr h1
      have hlt : t - Real.pi < Real.pi := by linarith
      have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      have hshift : Real.sin t = -Real.sin (t - Real.pi) := by
        have ht : t = (t - Real.pi) + Real.pi := by ring
        nth_rw 1 [ht]
        exact Real.sin_add_pi (t - Real.pi)
      rw [hshift]
      linarith
  · rintro ⟨⟨h1, h2⟩, hsin⟩
    rcases lt_trichotomy t Real.pi with hlt | rfl | hgt
    · exact Or.inl ⟨h1, hlt⟩
    · simp at hsin
    · exact Or.inr ⟨hgt, h2⟩

end Papers.arxiv_2509_23466
