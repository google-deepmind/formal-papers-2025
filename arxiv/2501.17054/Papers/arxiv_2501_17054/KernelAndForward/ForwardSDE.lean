module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Kimball Johnston, Thomas Laurent,
   Justin Le, Sébastien Motsch, "Generative diffusion models from a PDE perspective",
   arXiv:2501.17054, https://arxiv.org/abs/2501.17054. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovExpectation
public import Papers.arxiv_2501_17054.KernelAndForward.ForwardFokkerPlanck

import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovViscosity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Forward Ornstein--Uhlenbeck SDE, Kolmogorov Backward PDE, Feynman--Kac, and Stationary Law

Formalization in Lean 4 under standard Lean axioms of the forward Ornstein--Uhlenbeck SDE
$\mathrm{d}X_t = -X_t\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}B_t$, its integrating-factor Itô solution
on `MultiWienerSpace (Fin d)` and equivalence with the pathwise additive-noise flow, its Gaussian
transition law $\mathcal{N}(\mathrm{e}^{-t} x_0, \sigma_t^2 \mathrm{Id})$, the Kolmogorov backward
and Feynman--Kac equations, and the invariance of `stdGaussian` (together with non-equilibrium of
the reverse Fokker--Planck operator on Dirac-initialized forward flows) from
`reverse_diff.tex` (`arXiv:2501.17054`).

## Main declarations

* `Papers.arxiv_2501_17054.multiWienerVec`,
  `Papers.arxiv_2501_17054.isStandardBrownianVec_multiWienerVec`,
  `Papers.arxiv_2501_17054.ouPathwiseProcess`,
  `Papers.arxiv_2501_17054.isAdditiveNoiseProcess_ouPathwiseProcess`,
  `Papers.arxiv_2501_17054.ouPathwiseProcess_eq_integral`,
  `Papers.arxiv_2501_17054.hasLaw_ouPathwiseProcess`.
* `Papers.arxiv_2501_17054.ouItoCoord`,
  `Papers.arxiv_2501_17054.ouItoProcess`,
  `Papers.arxiv_2501_17054.isMultiLocalItoProcess_ouItoCoord`,
  `Papers.arxiv_2501_17054.ouItoProcess_indist_ouPathwiseProcess`,
  `Papers.arxiv_2501_17054.hasLaw_ouItoProcess`.
* `Papers.arxiv_2501_17054.ouBackwardSol`,
  `Papers.arxiv_2501_17054.ouBackwardSol_eq_integral_ouTransitionKernel`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouBackwardSol`,
  `Papers.arxiv_2501_17054.ouFeynmanKacSol`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouFeynmanKacSol`.
* `Papers.arxiv_2501_17054.ouForwardMeasure_stdGaussian`,
  `Papers.arxiv_2501_17054.ouForwardDensity_stdGaussian`,
  `reverseFokkerPlanckOp_ouForwardDensity_dirac_multivariateGaussianPDFReal_zero_one_ne`.

## Source correspondence

`reverse_diff.tex`:
* Section 2.2.1 (Forward SDE):
  * Eq. (2.11)--Eq. (2.12): `ouPathwiseProcess`, `ouItoCoord`, `ouItoProcess`,
    `isMultiLocalItoProcess_ouItoCoord`, `hasLaw_ouPathwiseProcess`, `hasLaw_ouItoProcess`.
  * Eq. (2.14)--Eq. (2.15): `ouBackwardSol`, `hasDerivAt_ouBackwardSol`.
  * Eq. (2.17)--Eq. (2.18): `ouFeynmanKacSol`, `hasDerivAt_ouFeynmanKacSol`.
* Section 2.1 (Figure 3 standard Gaussian stationary equilibrium and
  non-equilibrium witness):
  `ouForwardMeasure_stdGaussian`, `ouForwardDensity_stdGaussian`,
  `reverseFokkerPlanckOp_ouForwardDensity_dirac_multivariateGaussianPDFReal_zero_one_ne`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open Topology WithLp
open scoped ENNReal Gradient NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2501_17054

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 4. Forward Ornstein--Uhlenbeck SDE, Integrating-Factor Solution, and Transition Law -/

section ForwardSDE

/-- Standard `d`-dimensional Brownian motion on `MultiWienerSpace (Fin d)` assembled from the
coordinate Brownian motions `multiWienerCoord k`. -/
def multiWienerVec (d : ℕ) (t : ℝ) (ω : MultiWienerSpace (Fin d)) : Euc(d) :=
  WithLp.toLp 2 fun k : Fin d ↦ multiWienerCoord k t.toNNReal ω

/-- Definitional unfolding of `multiWienerVec`. -/
theorem multiWienerVec_def (d : ℕ) (t : ℝ) (ω : MultiWienerSpace (Fin d)) :
    multiWienerVec d t ω = WithLp.toLp 2 fun k : Fin d ↦ multiWienerCoord k t.toNNReal ω := by
  unfold multiWienerVec; rfl

/-- Coordinate evaluation of `multiWienerVec`. -/
@[simp, grind =]
theorem multiWienerVec_apply (d : ℕ) (t : ℝ) (ω : MultiWienerSpace (Fin d)) (k : Fin d) :
    multiWienerVec d t ω k = multiWienerCoord k t.toNNReal ω := by
  unfold multiWienerVec; rfl

/-- Every path of `multiWienerVec d` starts at `0` at `t = 0`. -/
@[simp]
theorem multiWienerVec_zero (d : ℕ) (ω : MultiWienerSpace (Fin d)) :
    multiWienerVec d 0 ω = 0 := by
  ext k; simp

/-- Every sample path `t ↦ multiWienerVec d t ω` is continuous on `ℝ`. -/
theorem continuous_multiWienerVec (d : ℕ) (ω : MultiWienerSpace (Fin d)) :
    Continuous (fun t ↦ multiWienerVec d t ω) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp <|
    continuous_pi fun k ↦ (continuous_multiWienerCoord k ω).comp continuous_real_toNNReal

/-- For every `t : ℝ`, `ω ↦ multiWienerVec d t ω` is measurable. -/
@[fun_prop]
theorem measurable_multiWienerVec (d : ℕ) (t : ℝ) : Measurable (multiWienerVec d t) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp <|
    .of_eval fun k ↦ (measurable_gluedWienerProcess t.toNNReal).comp (measurable_pi_apply k)

/-- `multiWienerVec d` is a standard `d`-dimensional Brownian motion on `MultiWienerSpace (Fin d)`
under `multiWienerMeasure (Fin d)`. -/
theorem isStandardBrownianVec_multiWienerVec (d : ℕ) :
    IsStandardBrownianVec (multiWienerVec d) (multiWienerMeasure (Fin d)) := by
  refine ⟨multiWienerVec_zero d, continuous_multiWienerVec d, measurable_multiWienerVec d,
    fun i ↦ ?_, ?_⟩
  · have hmp : MeasurePreserving (fun ω : MultiWienerSpace (Fin d) ↦ ω i)
        (multiWienerMeasure (Fin d)) stdWienerInfinitePi :=
      measurePreserving_eval (fun _ : Fin d ↦ stdWienerInfinitePi) i
    refine ⟨fun I ↦ ?_⟩
    convert (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hmp.hasLaw using 1
    ext ω t; simp [multiWienerVec_apply, multiWienerCoord_apply]
  · have hindep : iIndepFun (fun (i : Fin d) (ω : MultiWienerSpace (Fin d)) ↦ ω i)
        (multiWienerMeasure (Fin d)) :=
      iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    have hmeas : ∀ _ : Fin d,
        Measurable (fun (η : ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) ↦ gluedWienerProcess t η) :=
      fun _ ↦ .of_eval fun t ↦ measurable_gluedWienerProcess t
    convert hindep.comp (fun _ η (t : ℝ≥0) ↦ gluedWienerProcess t η) hmeas using 1
    ext i ω t; simp [multiWienerVec_apply, multiWienerCoord_apply]

private lemma toEuclideanLin_diffSqrt_one {d : ℕ} (v : Euc(d)) :
    Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ)) v = √2 • v := by
  rw [diffSqrt_one]
  simp [Matrix.toEuclideanLin, map_smul, Matrix.toLpLin_one]

private lemma lipschitzWith_neg_id {d : ℕ} :
    LipschitzWith 1 (fun y : Euc(d) ↦ -y) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp [dist_eq_norm, show (-x - -y : Euc(d)) = y - x by abel, norm_sub_rev]

/-- Pathwise solution of the forward Ornstein--Uhlenbeck SDE
$\mathrm{d}X_t = -X_t\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}B_t$ driven by `W` starting from `x₀`. -/
def ouPathwiseProcess {Ω : Type*} {d : ℕ} (x₀ : Euc(d)) (W : ℝ → Ω → Euc(d))
    (t : ℝ) (ω : Ω) : Euc(d) :=
  pathwiseFlow (fun y : Euc(d) ↦ -y)
    (fun s ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ)) (W s ω)) x₀ t

/-- Definitional unfolding of `ouPathwiseProcess`. -/
theorem ouPathwiseProcess_def {Ω : Type*} {d : ℕ} (x₀ : Euc(d)) (W : ℝ → Ω → Euc(d))
    (t : ℝ) (ω : Ω) :
    ouPathwiseProcess x₀ W t ω = pathwiseFlow (fun y : Euc(d) ↦ -y)
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ)) (W s ω))
      x₀ t := by
  unfold ouPathwiseProcess; rfl

/-- Explicit `√2 • W` form of `ouPathwiseProcess`. -/
theorem ouPathwiseProcess_apply {Ω : Type*} {d : ℕ} (x₀ : Euc(d)) (W : ℝ → Ω → Euc(d))
    (t : ℝ) (ω : Ω) :
    ouPathwiseProcess x₀ W t ω =
      pathwiseFlow (fun y : Euc(d) ↦ -y) (fun s ↦ √2 • W s ω) x₀ t := by
  rw [ouPathwiseProcess_def]
  simp_rw [toEuclideanLin_diffSqrt_one]

/-- At `t = 0`, `ouPathwiseProcess x₀ W 0 ω = x₀`. -/
@[simp]
theorem ouPathwiseProcess_zero {Ω : Type*} {d : ℕ} (x₀ : Euc(d)) (W : ℝ → Ω → Euc(d))
    (ω : Ω) :
    ouPathwiseProcess x₀ W 0 ω = x₀ :=
  pathwiseFlow_zero _ _ x₀

/-- Sample paths of `ouPathwiseProcess x₀ W` are continuous whenever `W` has continuous paths. -/
theorem continuous_ouPathwiseProcess {Ω : Type*} {d : ℕ} (x₀ : Euc(d)) {W : ℝ → Ω → Euc(d)}
    (hW : ∀ ω, Continuous (fun s ↦ W s ω)) (ω : Ω) :
    Continuous (fun t ↦ ouPathwiseProcess x₀ W t ω) := by
  dsimp only [ouPathwiseProcess]
  exact continuous_pathwiseFlow _
    ((Matrix.toEuclideanLin (diffSqrt 1)).continuous_of_finiteDimensional.comp (hW ω)) x₀

/-- `ouPathwiseProcess x₀ W` satisfies `IsAdditiveNoiseProcess` for the OU SDE
$\mathrm{d}X_t = -X_t\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}W_t$ on `[0, T]`. -/
theorem isAdditiveNoiseProcess_ouPathwiseProcess {Ω : Type*} {d : ℕ} (T : ℝ) (x₀ : Euc(d))
    {W : ℝ → Ω → Euc(d)} (hW0 : ∀ ω, W 0 ω = 0)
    (hWc : ∀ ω, Continuous (fun s ↦ W s ω)) :
    IsAdditiveNoiseProcess T (fun _ ↦ x₀) (fun y : Euc(d) ↦ -y) id
      (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ)) W (ouPathwiseProcess x₀ W) := by
  rw [isAdditiveNoiseProcess_iff]
  refine ⟨fun ω ↦ (continuous_ouPathwiseProcess x₀ hWc ω).continuousOn, fun t _ ω ↦ ?_⟩
  have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin (diffSqrt 1) (W s ω)) :=
    (Matrix.toEuclideanLin (diffSqrt 1)).continuous_of_finiteDimensional.comp (hWc ω)
  have hsol := pathwiseFlow_eq_integral (lipschitzWith_neg_id (d := d)) hBw x₀ t
  simpa [ouPathwiseProcess_def, hW0 ω] using hsol

/-- Integral equation satisfied by `ouPathwiseProcess x₀ W` for continuous `W` with `W 0 ω = 0`:
$X_t = x_0 - \int_0^t X_s\,\mathrm{d}s + \sqrt{2}\,W_t$. -/
theorem ouPathwiseProcess_eq_integral {Ω : Type*} {d : ℕ} (x₀ : Euc(d)) {W : ℝ → Ω → Euc(d)}
    (hW0 : ∀ ω, W 0 ω = 0) (hWc : ∀ ω, Continuous (fun s ↦ W s ω)) (t : ℝ) (ω : Ω) :
    ouPathwiseProcess x₀ W t ω =
      x₀ - (∫ s in (0 : ℝ)..t, ouPathwiseProcess x₀ W s ω) + √2 • W t ω := by
  have hBw : Continuous (fun s ↦ √2 • W s ω) :=
    (continuous_const : Continuous fun _ : ℝ ↦ √2).smul (hWc ω)
  have hsol := pathwiseFlow_eq_integral (lipschitzWith_neg_id (d := d)) hBw x₀ t
  rw [ouPathwiseProcess_apply, hsol, hW0 ω, smul_zero, sub_zero, intervalIntegral.integral_neg]
  simp only [← ouPathwiseProcess_apply]
  abel

private lemma isParabolicC12On_of_contDiff_two {d : ℕ} (I : Set ℝ) (Omega : Set (Euc(d)))
    {φ : ℝ → Euc(d) → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    IsParabolicC12On I Omega φ := by
  rw [isParabolicC12On_iff]
  have hφ1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le one_le_two
  let incR : Euc(d) →L[ℝ] ℝ × Euc(d) := ContinuousLinearMap.inr ℝ ℝ (Euc(d))
  refine ⟨hφ.continuous.continuousOn, fun t _ x _ ↦ ?_, ?_, fun t _ x _ ↦ ?_, ?_, ?_⟩
  · have hlin : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ (Euc(d))) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
    exact ((hφ1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp t hlin).differentiableAt
  · have heq : (fun p : ℝ × Euc(d) ↦ deriv (fun s ↦ φ s p.2) p.1) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p ((1 : ℝ), (0 : Euc(d))) := funext fun p ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : Euc(d))) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((hφ1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 hlin).deriv
    rw [heq]
    exact ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  · have hcomp : ContDiff ℝ 2 (fun y : Euc(d) ↦ Function.uncurry φ (t, y)) :=
      hφ.comp (contDiff_const.prodMk contDiff_id)
    exact hcomp.contDiffAt
  · have heq : (fun p : ℝ × Euc(d) ↦ fderiv ℝ (φ p.1) p.2) =
        fun p ↦ (fderiv ℝ (Function.uncurry φ) p).comp incR := funext fun p ↦ by
      have hlin : HasFDerivAt (fun y : Euc(d) ↦ (p.1, y)) incR p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      exact ((hφ1.differentiable one_ne_zero p).hasFDerivAt.comp p.2 hlin).fderiv
    rw [heq]
    have hcompL : Continuous (fun L : (ℝ × Euc(d)) →L[ℝ] ℝ ↦ L.comp incR) :=
      ((ContinuousLinearMap.compL ℝ (Euc(d)) (ℝ × Euc(d)) ℝ).flip incR).continuous
    exact (hcompL.comp (hφ1.continuous_fderiv one_ne_zero)).continuousOn
  · let G : ℝ × Euc(d) → (Euc(d) →L[ℝ] ℝ) :=
      fun q ↦ (fderiv ℝ (Function.uncurry φ) q).comp incR
    have hG_c1 : ContDiff ℝ 1 G :=
      ((ContinuousLinearMap.compL ℝ (Euc(d)) (ℝ × Euc(d)) ℝ).flip incR).contDiff.comp
        (hφ.fderiv_right (m := 1) (by norm_num))
    have heq : (fun p : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (φ p.1)) p.2) =
        fun p ↦ (fderiv ℝ G p).comp incR := funext fun p ↦ by
      have hslice : fderiv ℝ (φ p.1) = fun y ↦ G (p.1, y) := funext fun y ↦ by
        have hlin : HasFDerivAt (fun z : Euc(d) ↦ (p.1, z)) incR y :=
          (hasFDerivAt_const p.1 y).prodMk (hasFDerivAt_id y)
        exact ((hφ1.differentiable one_ne_zero (p.1, y)).hasFDerivAt.comp y hlin).fderiv
      have hlin : HasFDerivAt (fun z : Euc(d) ↦ (p.1, z)) incR p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      rw [hslice]
      exact ((hG_c1.differentiable one_ne_zero p).hasFDerivAt.comp p.2 hlin).fderiv
    rw [heq]
    have hcompL : Continuous (fun L : (ℝ × Euc(d)) →L[ℝ] (Euc(d) →L[ℝ] ℝ) ↦ L.comp incR) :=
      ((ContinuousLinearMap.compL ℝ (Euc(d)) (ℝ × Euc(d)) (Euc(d) →L[ℝ] ℝ)).flip incR).continuous
    exact (hcompL.comp (hG_c1.continuous_fderiv one_ne_zero)).continuousOn

private def ouCharCos {d : ℕ} (ξ : Euc(d)) (s : ℝ) (x : Euc(d)) : ℝ :=
  Real.exp (-ouVariance s * ‖ξ‖ ^ 2 / 2) * Real.cos (Real.exp (-s) * ⟪ξ, x⟫)

private def ouCharSin {d : ℕ} (ξ : Euc(d)) (s : ℝ) (x : Euc(d)) : ℝ :=
  Real.exp (-ouVariance s * ‖ξ‖ ^ 2 / 2) * Real.sin (Real.exp (-s) * ⟪ξ, x⟫)

private lemma contDiff_ouCharCos {d : ℕ} (ξ : Euc(d)) :
    ContDiff ℝ 2 (Function.uncurry (ouCharCos ξ)) := by
  have hvar : ContDiff ℝ 2 (fun p : ℝ × Euc(d) ↦ -ouVariance p.1 * ‖ξ‖ ^ 2 / 2) := by
    have heq : (fun p : ℝ × Euc(d) ↦ -ouVariance p.1 * ‖ξ‖ ^ 2 / 2) =
        fun p ↦ -(1 - Real.exp (-2 * p.1)) * ‖ξ‖ ^ 2 / 2 := by
      ext p; simp [ouVariance_apply]
    rw [heq]; fun_prop
  have harg : ContDiff ℝ 2 (fun p : ℝ × Euc(d) ↦ Real.exp (-p.1) * ⟪ξ, p.2⟫) := by
    have hin : ContDiff ℝ 2 (fun p : ℝ × Euc(d) ↦ ⟪ξ, p.2⟫) :=
      (innerSL ℝ ξ).contDiff.comp contDiff_snd
    exact (contDiff_fst.neg.exp).mul hin
  exact hvar.exp.mul harg.cos

private lemma contDiff_ouCharSin {d : ℕ} (ξ : Euc(d)) :
    ContDiff ℝ 2 (Function.uncurry (ouCharSin ξ)) := by
  have hvar : ContDiff ℝ 2 (fun p : ℝ × Euc(d) ↦ -ouVariance p.1 * ‖ξ‖ ^ 2 / 2) := by
    have heq : (fun p : ℝ × Euc(d) ↦ -ouVariance p.1 * ‖ξ‖ ^ 2 / 2) =
        fun p ↦ -(1 - Real.exp (-2 * p.1)) * ‖ξ‖ ^ 2 / 2 := by
      ext p; simp [ouVariance_apply]
    rw [heq]; fun_prop
  have harg : ContDiff ℝ 2 (fun p : ℝ × Euc(d) ↦ Real.exp (-p.1) * ⟪ξ, p.2⟫) := by
    have hin : ContDiff ℝ 2 (fun p : ℝ × Euc(d) ↦ ⟪ξ, p.2⟫) :=
      (innerSL ℝ ξ).contDiff.comp contDiff_snd
    exact (contDiff_fst.neg.exp).mul hin
  exact hvar.exp.mul harg.sin

private lemma ouCharCos_eq_kolmogorov {d : ℕ} {T : ℝ} (hT : 0 < T) (ξ : Euc(d)) :
    ∀ t ∈ Icc 0 T, ∀ x : Euc(d),
      ouCharCos ξ t x =
        kolmogorovExpectationSolution (1 : Matrix (Fin d) (Fin d) ℝ)
          (fun y ↦ Real.cos ⟪ξ, y⟫) (fun y ↦ -y) t x := by
  have hA : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hφ₀ : Continuous (fun y : Euc(d) ↦ Real.cos ⟪ξ, y⟫) := by fun_prop
  have hφ₀_poly : ∀ y : Euc(d), |Real.cos ⟪ξ, y⟫| ≤ 1 * (1 + ‖y‖ ^ (0 : ℝ)) := fun y ↦
    (Real.abs_cos_le_one ⟪ξ, y⟫).trans (by norm_num)
  have hvisc : IsKolmogorovViscositySolution T (1 : Matrix (Fin d) (Fin d) ℝ)
      (fun y ↦ Real.cos ⟪ξ, y⟫) (fun y ↦ -y) (ouCharCos ξ) := by
    refine isKolmogorovViscositySolution_of_classical hA
      (contDiff_ouCharCos ξ).continuous.continuousOn
      (fun x ↦ by simp [ouCharCos])
      (isParabolicC12On_of_contDiff_two _ _ (contDiff_ouCharCos ξ))
      fun t _ x ↦ ?_
    have hd_var : HasDerivAt (fun s ↦ -ouVariance s * ‖ξ‖ ^ 2 / 2)
        (-Real.exp (-2 * t) * ‖ξ‖ ^ 2) t := by
      have hv : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
        have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub h1.exp
        exact hsub.congr_deriv (by ring)
      have hvw : HasDerivAt (fun s ↦ -(1 - Real.exp (-2 * s)) * ‖ξ‖ ^ 2 / 2)
          (-(2 * Real.exp (-2 * t)) * ‖ξ‖ ^ 2 / 2) t := ((hv.neg).mul_const (‖ξ‖ ^ 2)).div_const 2
      rw [show (fun s ↦ -ouVariance s * ‖ξ‖ ^ 2 / 2) =
          fun s ↦ -(1 - Real.exp (-2 * s)) * ‖ξ‖ ^ 2 / 2 from
        funext fun s ↦ by simp [ouVariance_apply]]
      exact hvw.congr_deriv (by ring)
    have hd_arg : HasDerivAt (fun s ↦ Real.exp (-s) * ⟪ξ, x⟫)
        (-Real.exp (-t) * ⟪ξ, x⟫) t := by
      simpa using (((hasDerivAt_id t).neg.exp).mul_const ⟪ξ, x⟫)
    have hd_t : HasDerivAt (fun s ↦ ouCharCos ξ s x)
        ((-Real.exp (-2 * t) * ‖ξ‖ ^ 2) * ouCharCos ξ t x +
          (Real.exp (-t) * ⟪ξ, x⟫) * ouCharSin ξ t x) t := by
      have hp := hd_var.exp.mul hd_arg.cos
      rw [show (fun s ↦ ouCharCos ξ s x) =
          (fun s ↦ Real.exp (-ouVariance s * ‖ξ‖ ^ 2 / 2)) *
            (fun s ↦ Real.cos (Real.exp (-s) * ⟪ξ, x⟫)) from rfl]
      exact hp.congr_deriv (by dsimp only [ouCharCos, ouCharSin]; ring)
    have hfd_x : ∀ y : Euc(d), HasFDerivAt (ouCharCos ξ t)
        (-(Real.exp (-t) * ouCharSin ξ t y) • innerSL ℝ ξ) y := fun y ↦ by
      have ha : HasFDerivAt (fun z ↦ Real.exp (-t) * ⟪ξ, z⟫)
          (Real.exp (-t) • innerSL ℝ ξ) y :=
        (innerSL ℝ ξ).hasFDerivAt.const_smul (Real.exp (-t))
      have hc := (Real.hasDerivAt_cos (Real.exp (-t) * ⟪ξ, y⟫)).comp_hasFDerivAt y ha
      have hm := hc.const_mul (Real.exp (-ouVariance t * ‖ξ‖ ^ 2 / 2))
      refine hm.congr_fderiv ?_
      ext v; simp [ouCharSin]; ring
    have hgrad_x : ∇ (ouCharCos ξ t) x = -(Real.exp (-t) * ouCharSin ξ t x) • ξ := by
      apply ext_inner_right ℝ; intro w
      rw [gradient, (hfd_x x).fderiv, InnerProductSpace.toDual_symm_apply]
      simp [inner_smul_left]
    have hfd_sin : HasFDerivAt (fun y : Euc(d) ↦ ouCharSin ξ t y)
        ((Real.exp (-t) * ouCharCos ξ t x) • innerSL ℝ ξ) x := by
      have ha : HasFDerivAt (fun z ↦ Real.exp (-t) * ⟪ξ, z⟫)
          (Real.exp (-t) • innerSL ℝ ξ) x :=
        (innerSL ℝ ξ).hasFDerivAt.const_smul (Real.exp (-t))
      have hs := (Real.hasDerivAt_sin (Real.exp (-t) * ⟪ξ, x⟫)).comp_hasFDerivAt x ha
      have hm := hs.const_mul (Real.exp (-ouVariance t * ‖ξ‖ ^ 2 / 2))
      refine hm.congr_fderiv ?_
      ext v; simp [ouCharCos]; ring
    have hfderiv_fun : fderiv ℝ (ouCharCos ξ t) =
        fun y ↦ (-Real.exp (-t) * ouCharSin ξ t y) • innerSL ℝ ξ :=
      funext fun y ↦ by
        rw [(hfd_x y).fderiv]; ext v; simp
    have hfd2_x : HasFDerivAt (fderiv ℝ (ouCharCos ξ t))
        ((-(Real.exp (-t) ^ 2 * ouCharCos ξ t x) • innerSL ℝ ξ).smulRight (innerSL ℝ ξ)) x := by
      rw [hfderiv_fun]
      have hsc := (hfd_sin.const_mul (-Real.exp (-t))).smul_const (innerSL ℝ ξ)
      refine hsc.congr_fderiv ?_
      ext u v
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
        smul_eq_mul]
      ring
    have hhess_x : ∀ i j : Fin d,
        TauCeti.PDE.spatialHessianMatrix (ouCharCos ξ) t x i j =
          -(Real.exp (-2 * t) * ouCharCos ξ t x) * (ξ i * ξ j) := fun i j ↦ by
      rw [TauCeti.PDE.spatialHessianMatrix_apply, hfd2_x.fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
        smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      simp only [PiLp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have h2t : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h2t]; ring
    rw [hd_t.deriv, kolmogorovOperator_apply, hgrad_x, inner_smul_left, RCLike.conj_to_real]
    simp_rw [hhess_x]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    simp_rw [← Finset.mul_sum, ← sq, ← EuclideanSpace.real_norm_sq_eq]
    rw [inner_neg_right]; ring
  have hpoly : HasSpaceTimePolynomialGrowth T (ouCharCos ξ) := by
    rw [hasSpaceTimePolynomialGrowth_iff]
    refine ⟨1, 0, zero_le_one, le_rfl, fun t ht x ↦ ?_⟩
    have hv : 0 ≤ ouVariance t := ouVariance_nonneg ht.1
    have hexp : Real.exp (-ouVariance t * ‖ξ‖ ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖])
    have hcos : |Real.cos (Real.exp (-t) * ⟪ξ, x⟫)| ≤ 1 := Real.abs_cos_le_one _
    rw [ouCharCos, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-ouVariance t * ‖ξ‖ ^ 2 / 2) * |Real.cos (Real.exp (-t) * ⟪ξ, x⟫)|
        ≤ 1 * 1 := mul_le_mul hexp hcos (abs_nonneg _) zero_le_one
      _ ≤ 1 * (1 + ‖x‖ ^ (0 : ℝ)) := by norm_num
  exact eq_kolmogorovExpectationSolution_of_isKolmogorovViscositySolution hT hA hφ₀ zero_le_one
    le_rfl hφ₀_poly lipschitzWith_neg_id hvisc hpoly

private lemma ouCharSin_eq_kolmogorov {d : ℕ} {T : ℝ} (hT : 0 < T) (ξ : Euc(d)) :
    ∀ t ∈ Icc 0 T, ∀ x : Euc(d),
      ouCharSin ξ t x =
        kolmogorovExpectationSolution (1 : Matrix (Fin d) (Fin d) ℝ)
          (fun y ↦ Real.sin ⟪ξ, y⟫) (fun y ↦ -y) t x := by
  have hA : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hφ₀ : Continuous (fun y : Euc(d) ↦ Real.sin ⟪ξ, y⟫) := by fun_prop
  have hφ₀_poly : ∀ y : Euc(d), |Real.sin ⟪ξ, y⟫| ≤ 1 * (1 + ‖y‖ ^ (0 : ℝ)) := fun y ↦
    (Real.abs_sin_le_one ⟪ξ, y⟫).trans (by norm_num)
  have hvisc : IsKolmogorovViscositySolution T (1 : Matrix (Fin d) (Fin d) ℝ)
      (fun y ↦ Real.sin ⟪ξ, y⟫) (fun y ↦ -y) (ouCharSin ξ) := by
    refine isKolmogorovViscositySolution_of_classical hA
      (contDiff_ouCharSin ξ).continuous.continuousOn
      (fun x ↦ by simp [ouCharSin])
      (isParabolicC12On_of_contDiff_two _ _ (contDiff_ouCharSin ξ))
      fun t _ x ↦ ?_
    have hd_var : HasDerivAt (fun s ↦ -ouVariance s * ‖ξ‖ ^ 2 / 2)
        (-Real.exp (-2 * t) * ‖ξ‖ ^ 2) t := by
      have hv : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
        have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub h1.exp
        exact hsub.congr_deriv (by ring)
      have hvw : HasDerivAt (fun s ↦ -(1 - Real.exp (-2 * s)) * ‖ξ‖ ^ 2 / 2)
          (-(2 * Real.exp (-2 * t)) * ‖ξ‖ ^ 2 / 2) t := ((hv.neg).mul_const (‖ξ‖ ^ 2)).div_const 2
      rw [show (fun s ↦ -ouVariance s * ‖ξ‖ ^ 2 / 2) =
          fun s ↦ -(1 - Real.exp (-2 * s)) * ‖ξ‖ ^ 2 / 2 from
        funext fun s ↦ by simp [ouVariance_apply]]
      exact hvw.congr_deriv (by ring)
    have hd_arg : HasDerivAt (fun s ↦ Real.exp (-s) * ⟪ξ, x⟫)
        (-Real.exp (-t) * ⟪ξ, x⟫) t := by
      simpa using (((hasDerivAt_id t).neg.exp).mul_const ⟪ξ, x⟫)
    have hd_t : HasDerivAt (fun s ↦ ouCharSin ξ s x)
        ((-Real.exp (-2 * t) * ‖ξ‖ ^ 2) * ouCharSin ξ t x -
          (Real.exp (-t) * ⟪ξ, x⟫) * ouCharCos ξ t x) t := by
      have hp := hd_var.exp.mul hd_arg.sin
      rw [show (fun s ↦ ouCharSin ξ s x) =
          (fun s ↦ Real.exp (-ouVariance s * ‖ξ‖ ^ 2 / 2)) *
            (fun s ↦ Real.sin (Real.exp (-s) * ⟪ξ, x⟫)) from rfl]
      exact hp.congr_deriv (by dsimp only [ouCharSin, ouCharCos]; ring)
    have hfd_x : ∀ y : Euc(d), HasFDerivAt (ouCharSin ξ t)
        ((Real.exp (-t) * ouCharCos ξ t y) • innerSL ℝ ξ) y := fun y ↦ by
      have ha : HasFDerivAt (fun z ↦ Real.exp (-t) * ⟪ξ, z⟫)
          (Real.exp (-t) • innerSL ℝ ξ) y :=
        (innerSL ℝ ξ).hasFDerivAt.const_smul (Real.exp (-t))
      have hs := (Real.hasDerivAt_sin (Real.exp (-t) * ⟪ξ, y⟫)).comp_hasFDerivAt y ha
      have hm := hs.const_mul (Real.exp (-ouVariance t * ‖ξ‖ ^ 2 / 2))
      refine hm.congr_fderiv ?_
      ext v; simp [ouCharCos]; ring
    have hgrad_x : ∇ (ouCharSin ξ t) x = (Real.exp (-t) * ouCharCos ξ t x) • ξ := by
      apply ext_inner_right ℝ; intro w
      rw [gradient, (hfd_x x).fderiv, InnerProductSpace.toDual_symm_apply]
      simp [inner_smul_left]
    have hfd_cos : HasFDerivAt (fun y : Euc(d) ↦ ouCharCos ξ t y)
        (-(Real.exp (-t) * ouCharSin ξ t x) • innerSL ℝ ξ) x := by
      have ha : HasFDerivAt (fun z ↦ Real.exp (-t) * ⟪ξ, z⟫)
          (Real.exp (-t) • innerSL ℝ ξ) x :=
        (innerSL ℝ ξ).hasFDerivAt.const_smul (Real.exp (-t))
      have hc := (Real.hasDerivAt_cos (Real.exp (-t) * ⟪ξ, x⟫)).comp_hasFDerivAt x ha
      have hm := hc.const_mul (Real.exp (-ouVariance t * ‖ξ‖ ^ 2 / 2))
      refine hm.congr_fderiv ?_
      ext v; simp [ouCharSin]; ring
    have hfderiv_fun : fderiv ℝ (ouCharSin ξ t) =
        fun y ↦ (Real.exp (-t) * ouCharCos ξ t y) • innerSL ℝ ξ :=
      funext fun y ↦ (hfd_x y).fderiv
    have hfd2_x : HasFDerivAt (fderiv ℝ (ouCharSin ξ t))
        ((-(Real.exp (-t) ^ 2 * ouCharSin ξ t x) • innerSL ℝ ξ).smulRight (innerSL ℝ ξ)) x := by
      rw [hfderiv_fun]
      have hsc := (hfd_cos.const_mul (Real.exp (-t))).smul_const (innerSL ℝ ξ)
      refine hsc.congr_fderiv ?_
      ext u v
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
        smul_eq_mul]
      ring
    have hhess_x : ∀ i j : Fin d,
        TauCeti.PDE.spatialHessianMatrix (ouCharSin ξ) t x i j =
          -(Real.exp (-2 * t) * ouCharSin ξ t x) * (ξ i * ξ j) := fun i j ↦ by
      rw [TauCeti.PDE.spatialHessianMatrix_apply, hfd2_x.fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
        smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      simp only [PiLp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have h2t : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h2t]; ring
    rw [hd_t.deriv, kolmogorovOperator_apply, hgrad_x, inner_smul_left, RCLike.conj_to_real]
    simp_rw [hhess_x]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    simp_rw [← Finset.mul_sum, ← sq, ← EuclideanSpace.real_norm_sq_eq]
    rw [inner_neg_right]; ring
  have hpoly : HasSpaceTimePolynomialGrowth T (ouCharSin ξ) := by
    rw [hasSpaceTimePolynomialGrowth_iff]
    refine ⟨1, 0, zero_le_one, le_rfl, fun t ht x ↦ ?_⟩
    have hv : 0 ≤ ouVariance t := ouVariance_nonneg ht.1
    have hexp : Real.exp (-ouVariance t * ‖ξ‖ ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖])
    have hsin : |Real.sin (Real.exp (-t) * ⟪ξ, x⟫)| ≤ 1 := Real.abs_sin_le_one _
    rw [ouCharSin, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-ouVariance t * ‖ξ‖ ^ 2 / 2) * |Real.sin (Real.exp (-t) * ⟪ξ, x⟫)|
        ≤ 1 * 1 := mul_le_mul hexp hsin (abs_nonneg _) zero_le_one
      _ ≤ 1 * (1 + ‖x‖ ^ (0 : ℝ)) := by norm_num
  exact eq_kolmogorovExpectationSolution_of_isKolmogorovViscositySolution hT hA hφ₀ zero_le_one
    le_rfl hφ₀_poly lipschitzWith_neg_id hvisc hpoly

/-- **Transition law of the forward OU SDE**: for any standard `d`-dimensional Brownian motion `W`
on `(Ω, P)`, initial point `x₀ : Euc(d)`, and `t ≥ 0`, `ouPathwiseProcess x₀ W t` has law
`ouTransitionKernel t x₀ = N(e^{-t} x₀, (1 - e^{-2t}) I_d)`. -/
theorem hasLaw_ouPathwiseProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P) (x₀ : Euc(d))
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω ↦ ouPathwiseProcess x₀ W t ω) (ouTransitionKernel t x₀) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hm : AEMeasurable (fun ω ↦ ouPathwiseProcess x₀ W t ω) P :=
    (IsStandardBrownianVec.measurable_pathwiseFlow hW lipschitzWith_neg_id
      (diffSqrt 1) x₀ ht).aemeasurable
  refine ⟨hm, ?_⟩
  apply Measure.ext_of_charFun (E := Euc(d))
  ext ξ
  rw [charFun_apply, integral_map hm (by fun_prop), charFun_ouTransitionKernel ht]
  have hcos_eq := ouCharCos_eq_kolmogorov (T := t + 1) (by linarith) ξ t ⟨ht, by linarith⟩ x₀
  have hsin_eq := ouCharSin_eq_kolmogorov (T := t + 1) (by linarith) ξ t ⟨ht, by linarith⟩ x₀
  have hke_cos := kolmogorovExpectationSolution_eq_integral_of_isStandardBrownianVec hW
    (1 : Matrix (Fin d) (Fin d) ℝ) (by fun_prop : Measurable (fun y : Euc(d) ↦ Real.cos ⟪ξ, y⟫))
    (lipschitzWith_neg_id (d := d)) ht x₀
  have hke_sin := kolmogorovExpectationSolution_eq_integral_of_isStandardBrownianVec hW
    (1 : Matrix (Fin d) (Fin d) ℝ) (by fun_prop : Measurable (fun y : Euc(d) ↦ Real.sin ⟪ξ, y⟫))
    (lipschitzWith_neg_id (d := d)) ht x₀
  rw [hke_cos] at hcos_eq
  rw [hke_sin] at hsin_eq
  change ouCharCos ξ t x₀ = ∫ ω, Real.cos ⟪ξ, ouPathwiseProcess x₀ W t ω⟫ ∂P at hcos_eq
  change ouCharSin ξ t x₀ = ∫ ω, Real.sin ⟪ξ, ouPathwiseProcess x₀ W t ω⟫ ∂P at hsin_eq
  have hint_c : Integrable (fun ω ↦ (Real.cos ⟪ξ, ouPathwiseProcess x₀ W t ω⟫ : ℂ)) P :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun ω ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one ⟪ξ, ouPathwiseProcess x₀ W t ω⟫)
  have hint_s : Integrable
      (fun ω ↦ (Real.sin ⟪ξ, ouPathwiseProcess x₀ W t ω⟫ : ℂ) * Complex.I) P :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun ω ↦ by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one ⟪ξ, ouPathwiseProcess x₀ W t ω⟫)
  have hexp_eq : (fun ω : Ω ↦ Complex.exp ((⟪ouPathwiseProcess x₀ W t ω, ξ⟫ : ℂ) * Complex.I)) =
      fun ω ↦ (Real.cos ⟪ξ, ouPathwiseProcess x₀ W t ω⟫ : ℂ) +
        (Real.sin ⟪ξ, ouPathwiseProcess x₀ W t ω⟫ : ℂ) * Complex.I := by
    ext ω
    rw [real_inner_comm (ouPathwiseProcess x₀ W t ω) ξ, Complex.exp_mul_I]
    simp
  rw [hexp_eq, integral_add hint_c hint_s, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal]
  change (↑(∫ ω, Real.cos ⟪ξ, ouPathwiseProcess x₀ W t ω⟫ ∂P) : ℂ) +
      (↑(∫ ω, Real.sin ⟪ξ, ouPathwiseProcess x₀ W t ω⟫ ∂P) : ℂ) * Complex.I = _
  rw [← hcos_eq, ← hsin_eq]
  simp only [ouCharCos, ouCharSin]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cos,
    Complex.ofReal_sin]
  have hsum : (Complex.exp ((-ouVariance t * ‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) *
        Complex.cos ((Real.exp (-t) * ⟪ξ, x₀⟫ : ℝ) : ℂ)) +
      (Complex.exp ((-ouVariance t * ‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) *
        Complex.sin ((Real.exp (-t) * ⟪ξ, x₀⟫ : ℝ) : ℂ)) * Complex.I =
      Complex.exp ((-ouVariance t * ‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) *
        Complex.exp (((Real.exp (-t) * ⟪ξ, x₀⟫ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]; ring
  rw [hsum, ← Complex.exp_add]
  congr 1
  rw [inner_smul_right, real_inner_comm x₀ ξ]
  push_cast; ring

/-- Coordinatewise integrating-factor Itô solution of the forward Ornstein--Uhlenbeck SDE on
`MultiWienerSpace (Fin d)`:
$$X^{(k)}_t(\omega) = \mathrm{e}^{-t}\!\left(x_{0,k} + \sqrt{2} \int_0^t \mathrm{e}^s\,
\mathrm{d}W^{(k)}_s(\omega)\right).$$ -/
def ouItoCoord {d : ℕ} (x₀ : Euc(d)) (k : Fin d) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin d)) : ℝ :=
  Real.exp (-(t : ℝ)) * (x₀ k + √2 *
    (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral
      (fun (s : ℝ≥0) _ ↦ Real.exp (s : ℝ)) t ω)

/-- Definitional unfolding of `ouItoCoord`. -/
theorem ouItoCoord_def {d : ℕ} (x₀ : Euc(d)) (k : Fin d) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin d)) :
    ouItoCoord x₀ k t ω = Real.exp (-(t : ℝ)) * (x₀ k + √2 *
      (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral
        (fun (s : ℝ≥0) _ ↦ Real.exp (s : ℝ)) t ω) := by
  unfold ouItoCoord; rfl

/-- Vector-valued integrating-factor Itô solution of the forward Ornstein--Uhlenbeck SDE on
`MultiWienerSpace (Fin d)`. -/
def ouItoProcess {d : ℕ} (x₀ : Euc(d)) (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) : Euc(d) :=
  WithLp.toLp 2 fun k : Fin d ↦ ouItoCoord x₀ k t ω

/-- Definitional unfolding of `ouItoProcess`. -/
theorem ouItoProcess_def {d : ℕ} (x₀ : Euc(d)) (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) :
    ouItoProcess x₀ t ω = WithLp.toLp 2 fun k : Fin d ↦ ouItoCoord x₀ k t ω := by
  unfold ouItoProcess; rfl

/-- Coordinate evaluation of `ouItoProcess`. -/
@[simp, grind =]
theorem ouItoProcess_apply {d : ℕ} (x₀ : Euc(d)) (t : ℝ≥0) (ω : MultiWienerSpace (Fin d))
    (k : Fin d) :
    ouItoProcess x₀ t ω k = ouItoCoord x₀ k t ω := by
  unfold ouItoProcess; rfl

/-- **Itô SDE verification for `ouItoCoord`**: each coordinate `ouItoCoord x₀ k` is an
`IsMultiLocalItoProcess` on `MultiWienerSpace (Fin d)` solving
$\mathrm{d}X^{(k)}_t = -X^{(k)}_t\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}W^{(k)}_t$ with
$X^{(k)}_0 = x_{0,k}$. -/
theorem isMultiLocalItoProcess_ouItoCoord {d : ℕ} (x₀ : Euc(d)) (k : Fin d) :
    IsMultiLocalItoProcess (ouItoCoord x₀ k) (fun _ ↦ x₀ k)
      (fun t ω ↦ -ouItoCoord x₀ k t ω)
      (fun j _ _ ↦ by classical exact if j = k then √2 else 0) := by
  classical
  let P := multiWienerMeasure (Fin d)
  let ℱ := multiWienerFiltration (Fin d)
  let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin d)
  have hc (j : Fin d) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord j t ω) :=
    .of_forall (continuous_multiWienerCoord j)
  let H : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ := fun s _ ↦ Real.exp (s : ℝ)
  have hH_cont : Continuous (fun s : ℝ≥0 ↦ Real.exp (s : ℝ)) :=
    Real.continuous_exp.comp NNReal.continuous_coe
  have hH_pred : IsStronglyPredictable ℱ H :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hH_cont)
  have hH_loc : LocallyBrownianIntegrable ℱ P H :=
    (brownianIntegrable_of_local_bound hH_pred fun T ↦
      ⟨Real.exp (T : ℝ), fun s hs _ ↦ by
        dsimp only [H]
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr hs⟩).locallyBrownianIntegrable
  let Z : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ :=
    fun t ω ↦ x₀ k + √2 * (hW k).localItoIntegral H t ω
  let bZ : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ :=
    fun j s _ ↦ if j = k then √2 * Real.exp (s : ℝ) else 0
  have hbZ_loc (j : Fin d) : LocallyBrownianIntegrable ℱ P (bZ j) := by
    by_cases hjk : j = k
    · simpa [bZ, hjk] using hH_loc.const_mul √2
    · simpa [bZ, hjk] using
        (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have hZ : IsMultiLocalItoProcess Z (fun _ ↦ x₀ k) (fun _ _ ↦ 0) bZ := by
    have hZ_pred : IsStronglyPredictable ℱ Z :=
      stronglyMeasurable_const.add
        (((hW k).isStronglyPredictable_localItoIntegral H).const_mul √2)
    refine ⟨hZ_pred,
      ((hW k).ae_continuous_localItoIntegral (hc k) hH_loc).mono fun _ hcI ↦
        continuous_const.add (continuous_const.mul hcI),
      stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_zero, hbZ_loc, ?_⟩
    filter_upwards [(hW k).localItoIntegral_const_mul_indist (hc k) √2 hH_loc,
      ae_all_iff.mpr fun j : Fin d ↦ (hW j).localItoIntegral_zero_indist (hc j)] with ω hk hj t
    simp only [Z, integral_zero, add_zero, multiWienerLocalItoIntegral_apply]
    rw [Finset.sum_eq_single k (fun j _ hne ↦ by
      rw [show bZ j = 0 from funext₂ fun _ _ ↦ ite_eq_right hne]
      exact hj j t) (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem)]
    rw [show bZ k = fun (s : ℝ≥0) _ ↦ √2 * Real.exp (s : ℝ) from
      funext₂ fun _ _ ↦ ite_eq_left rfl]
    rw [hk t]
  have hexp := hZ.exp_mul (-1)
  have hou_eq : ouItoCoord x₀ k =
      fun (t : ℝ≥0) ω ↦ Real.exp ((-1 : ℝ) * (t : ℝ)) * Z t ω := by
    ext t ω; simp [ouItoCoord, Z, H]
  rw [hou_eq]
  have ha_eq : (fun (t : ℝ≥0) ω ↦ -(Real.exp ((-1 : ℝ) * (t : ℝ)) * Z t ω)) =
      fun (t : ℝ≥0) ω ↦ Real.exp ((-1 : ℝ) * (t : ℝ)) * ((-1 : ℝ) * Z t ω + 0) := by
    ext t ω; ring
  have hb_eq : (fun j (t : ℝ≥0) (_ : MultiWienerSpace (Fin d)) ↦ if j = k then √2 else 0) =
      fun j (t : ℝ≥0) ω ↦ Real.exp ((-1 : ℝ) * (t : ℝ)) * bZ j t ω := by
    ext j t ω
    by_cases hjk : j = k
    · simp only [bZ, hjk, ↓reduceIte]
      calc √2 = 1 * √2 := (one_mul _).symm
        _ = (Real.exp ((-1 : ℝ) * (t : ℝ)) * Real.exp (t : ℝ)) * √2 := by
            rw [← Real.exp_add]; simp
        _ = Real.exp ((-1 : ℝ) * (t : ℝ)) * (√2 * Real.exp (t : ℝ)) := by ring
    · simp [bZ, hjk]
  rw [ha_eq, hb_eq]
  exact hexp

private lemma integral_Ioc_nnvolume_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b) (F : ℝ → ℝ) :
    ∫ r in Ioc a b, F (r : ℝ) ∂nnvolume = ∫ u in (a : ℝ)..(b : ℝ), F u := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by ext r; simp
  have hsub : Ioc (a : ℝ) (b : ℝ) ⊆ Ici (0 : ℝ) := fun x hx ↦ le_trans a.coe_nonneg hx.1.le
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab), ← hpre, ← he.setIntegral_map,
    TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hsub]

/-- **Pathwise equivalence between the integrating-factor Itô solution and `ouPathwiseProcess`**:
for every initial point `x₀ : Euc(d)`, `ouItoProcess x₀` is `multiWienerMeasure (Fin d)`-
indistinguishable from `t ↦ ouPathwiseProcess x₀ (multiWienerVec d) t`. -/
theorem ouItoProcess_indist_ouPathwiseProcess {d : ℕ} (x₀ : Euc(d)) :
    ouItoProcess x₀ ≡ᵐ[multiWienerMeasure (Fin d)]
      fun t ω ↦ ouPathwiseProcess x₀ (multiWienerVec d) (t : ℝ) ω := by
  classical
  let P := multiWienerMeasure (Fin d)
  have hito (k : Fin d) := isMultiLocalItoProcess_ouItoCoord x₀ k
  have hcoord_ito (k : Fin d) :
      multiWienerLocalItoIntegral (fun j _ _ ↦ if j = k then √2 else 0) ≡ᵐ[P]
        fun t ω ↦ √2 * multiWienerCoord k t ω := by
    have hsm := (IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin d) k).smul √2
    filter_upwards [hsm.eq_indist] with ω hω t
    have ht := hω t
    simpa [integral_zero, zero_add, add_zero] using ht.symm
  filter_upwards [ae_all_iff.mpr fun k ↦ (hito k).ae_continuous_X,
    ae_all_iff.mpr fun k ↦ (hito k).eq_indist,
    ae_all_iff.mpr hcoord_ito] with ω hcont hEq hIto t
  let γ : ℝ → Euc(d) := fun s ↦ ouItoProcess x₀ s.toNNReal ω
  let w : ℝ → Euc(d) := fun s ↦ √2 • multiWienerVec d s ω
  have hγ_cont : Continuous γ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp <|
      continuous_pi fun k ↦ (hcont k).comp continuous_real_toNNReal
  have hw_cont : Continuous w :=
    (continuous_const : Continuous fun _ : ℝ ↦ √2).smul (continuous_multiWienerVec d ω)
  have hsol : SolvesAdditiveIntegralEqOn (t : ℝ) (fun y : Euc(d) ↦ -y) w x₀ γ := by
    rw [solvesAdditiveIntegralEqOn_iff]
    refine ⟨hγ_cont.continuousOn, fun s hs ↦ ?_⟩
    ext k
    have hk := hEq k s.toNNReal
    have hitok := hIto k s.toNNReal
    rw [hitok] at hk
    have hnn : ∫ r in Ioc 0 s.toNNReal, (-ouItoCoord x₀ k r ω) ∂nnvolume =
        ∫ u in (0 : ℝ)..s, (-γ u k) := by
      have h1 := integral_Ioc_nnvolume_eq_intervalIntegral (bot_le : (0 : ℝ≥0) ≤ s.toNNReal)
        (fun u ↦ -ouItoCoord x₀ k u.toNNReal ω)
      have hsub : ∀ r : ℝ≥0, -ouItoCoord x₀ k (r : ℝ).toNNReal ω = -ouItoCoord x₀ k r ω :=
        fun r ↦ by simp
      simpa [γ, Real.toNNReal_of_nonneg hs.1, hsub] using h1
    have hcomp := ((EuclideanSpace.proj k : Euc(d) →L[ℝ] ℝ).intervalIntegral_comp_comm
      (μ := volume) ((hγ_cont.neg).intervalIntegrable (μ := volume) 0 s)).symm
    have hproj : (∫ u in (0 : ℝ)..s, (-γ u)) k = ∫ u in (0 : ℝ)..s, (-γ u k) := by
      simpa using hcomp
    simp only [γ, w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      multiWienerVec_apply, multiWienerVec_zero, PiLp.zero_apply, mul_zero, sub_zero,
      ouItoProcess_apply]
    rw [hk, hnn, ← hproj]
  have heq_t := eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn (lipschitzWith_neg_id (d := d))
    hw_cont hsol ⟨t.coe_nonneg, le_rfl⟩
  change γ (t : ℝ) = _ at heq_t
  simpa [γ, w, ouPathwiseProcess_apply] using heq_t

/-- **Transition law of the integrating-factor Itô solution `ouItoProcess`**: for every
`x₀ : Euc(d)` and `t : ℝ≥0`, `ouItoProcess x₀ t` has law
`ouTransitionKernel t x₀ = N(e^{-t} x₀, σ_t² I_d)`. -/
theorem hasLaw_ouItoProcess {d : ℕ} (x₀ : Euc(d)) (t : ℝ≥0) :
    HasLaw (fun ω ↦ ouItoProcess x₀ t ω) (ouTransitionKernel (t : ℝ) x₀)
      (multiWienerMeasure (Fin d)) := by
  have hp := hasLaw_ouPathwiseProcess (isStandardBrownianVec_multiWienerVec d) x₀ t.coe_nonneg
  have hae : (fun ω ↦ ouItoProcess x₀ t ω) =ᵐ[multiWienerMeasure (Fin d)]
      fun ω ↦ ouPathwiseProcess x₀ (multiWienerVec d) (t : ℝ) ω :=
    (ouItoProcess_indist_ouPathwiseProcess x₀).ae_eq_eval t
  exact hp.congr hae

end ForwardSDE

/-! ### 5. Kolmogorov Backward Equation and Feynman--Kac Formula -/

section BackwardAndFeynmanKac

/-- Kolmogorov backward expectation solution $u(x, t) = \mathbb{E}[\varphi(X_t) \mid X_0 = x]$
defined canonically via `kolmogorovExpectationSolution`. -/
def ouBackwardSol {d : ℕ} (φ : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) : ℝ :=
  kolmogorovExpectationSolution (1 : Matrix (Fin d) (Fin d) ℝ) φ (fun y ↦ -y) t x

/-- Definitional unfolding of `ouBackwardSol`. -/
theorem ouBackwardSol_def {d : ℕ} (φ : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) :
    ouBackwardSol φ t x =
      kolmogorovExpectationSolution (1 : Matrix (Fin d) (Fin d) ℝ) φ (fun y ↦ -y) t x := by
  unfold ouBackwardSol; rfl

/-- Initial condition $u(x, 0) = \varphi(x)$ for `ouBackwardSol`. -/
@[simp, grind =]
theorem ouBackwardSol_zero {d : ℕ} (φ : Euc(d) → ℝ) (x : Euc(d)) :
    ouBackwardSol φ 0 x = φ x :=
  kolmogorovExpectationSolution_zero _ _ _ x

/-- Law-invariance representation of `ouBackwardSol` as $\mathbb{E}[\varphi(X_t^x)]$ for any
standard `d`-dimensional Brownian motion `W` when `φ` is measurable and `t ≥ 0`. -/
theorem ouBackwardSol_eq_integral_pathwiseFlow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P) {φ : Euc(d) → ℝ}
    (hφ : Measurable φ) {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    ouBackwardSol φ t x = ∫ a, φ (ouPathwiseProcess x W t a) ∂P :=
  kolmogorovExpectationSolution_eq_integral_of_isStandardBrownianVec hW
    (1 : Matrix (Fin d) (Fin d) ℝ) hφ (lipschitzWith_neg_id (d := d)) ht x

/-- Kernel expectation identity $u(x, t) = \int \varphi(y)\,\kappa_t(x, \mathrm{d}y)$ for
measurable `φ` and `t ≥ 0`. -/
theorem ouBackwardSol_eq_integral_ouTransitionKernel {d : ℕ} {φ : Euc(d) → ℝ} (hφ : Measurable φ)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    ouBackwardSol φ t x = ∫ y : Euc(d), φ y ∂(ouTransitionKernel t x) := by
  have hm : AEMeasurable (fun ω ↦ ouPathwiseProcess x (multiWienerVec d) t ω)
      (multiWienerMeasure (Fin d)) :=
    (IsStandardBrownianVec.measurable_pathwiseFlow (isStandardBrownianVec_multiWienerVec d)
      lipschitzWith_neg_id (diffSqrt 1) x ht).aemeasurable
  rw [ouBackwardSol_eq_integral_pathwiseFlow (isStandardBrownianVec_multiWienerVec d) hφ ht x,
    ← (hasLaw_ouPathwiseProcess (isStandardBrownianVec_multiWienerVec d) x ht).map_eq,
    integral_map hm hφ.aestronglyMeasurable]

/-- Transition-density integral formula
$u(x, t) = \int p_t(x, y)\,\varphi(y)\,\mathrm{d}y$ for `t > 0` and measurable `φ`. -/
theorem ouBackwardSol_eq_integral_density {d : ℕ} {φ : Euc(d) → ℝ} (hφ : Measurable φ)
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    ouBackwardSol φ t x = ∫ y : Euc(d), ouTransitionDensity t x y * φ y ∂volume := by
  have hm_dens : Measurable (fun y : Euc(d) ↦ ouTransitionDensity t x y) :=
    measurable_ouTransitionDensity.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [ouBackwardSol_eq_integral_ouTransitionKernel hφ ht.le x,
    ouTransitionKernel_of_nonneg ht.le,
    ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity ht x,
    integral_withDensity_eq_integral_toReal_smul hm_dens.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (ouTransitionDensity_nonneg t x y), smul_eq_mul]

private lemma ouGenerator_eq_kolmogorovOperator {d : ℕ} {f : Euc(d) → ℝ} (hf : ContDiff ℝ 2 f)
    (t : ℝ) (x : Euc(d)) :
    kolmogorovOperator (1 : Matrix (Fin d) (Fin d) ℝ) (fun y ↦ -y) t x (f x) (∇ f x)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) t x) =
      ouGenerator f x := by
  have hgrad : ∇ f x = eucGrad f x := by
    apply ext_inner_right ℝ; intro w
    rw [inner_eucGrad, gradient, InnerProductSpace.toDual_symm_apply]
  have hfd_fderiv : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).contDiffAt (x := x)).differentiableAt one_ne_zero
  have hhess (i : Fin d) :
      TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) t x i i = eucHessian i i f x := by
    have hcomp : fderiv ℝ (fun y : Euc(d) ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ f) x) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
        hfd_fderiv.hasFDerivAt).fderiv
    have heuc : eucPartial i f = fun y : Euc(d) ↦ fderiv ℝ f y (EuclideanSpace.single i 1) :=
      funext fun y ↦ eucPartial_apply i f y
    rw [TauCeti.PDE.spatialHessianMatrix_apply, eucHessian_apply, eucPartial_apply, heuc, hcomp]
    rfl
  rw [kolmogorovOperator_apply, hgrad, inner_neg_right, ouGenerator_apply,
    real_inner_comm (eucGrad f x) x]
  congr 1
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, eucLaplacian_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hhess i

/-- **Kolmogorov backward equation**: for bounded $C^2$ test data `φ` with uniformly bounded first
and second Fréchet derivatives, $u(x, t) = \mathbb{E}[\varphi(X_t) \mid X_0 = x]$ satisfies
$\partial_t u = L[u]$ at every $t > 0$ and $x \in \mathbb{R}^d$. -/
theorem hasDerivAt_ouBackwardSol {d : ℕ} {φ : Euc(d) → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    {M₀ M₁ M₂ : ℝ} (hφ_bd : ∀ y, |φ y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ_d1 : ∀ y, ‖fderiv ℝ φ y‖ ≤ M₁) (hφ_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M₂)
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    HasDerivAt (fun s ↦ ouBackwardSol φ s x) (ouGenerator (ouBackwardSol φ t) x) t := by
  have hW := isStandardBrownianVec_canonical d
  have hφ1_lip : LipschitzWith 1 (fun y : Euc(d) ↦ -y) := lipschitzWith_neg_id
  have hφ1_c2 : ContDiff ℝ 2 (fun y : Euc(d) ↦ -y) := contDiff_id.neg
  have hφ1_d2 : ∀ y : Euc(d), ‖iteratedFDeriv ℝ 2 (fun z : Euc(d) ↦ -z) y‖ ≤ 0 := fun y ↦ by
    have h1 : fderiv ℝ (fun z : Euc(d) ↦ -z) =
        fun _ ↦ (-ContinuousLinearMap.id ℝ (Euc(d)) : Euc(d) →L[ℝ] Euc(d)) :=
      funext fun z ↦ (ContinuousLinearMap.hasFDerivAt
        (-ContinuousLinearMap.id ℝ (Euc(d)))).fderiv
    have h2 : fderiv ℝ (fderiv ℝ (fun z : Euc(d) ↦ -z)) y = 0 := by
      rw [h1]
      exact (hasFDerivAt_const (-ContinuousLinearMap.id ℝ (Euc(d))) y).fderiv
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, h2, norm_zero]
  have hdrv := hW.hasDerivAt_integral_pathwiseFlow Matrix.PosSemidef.one hφ_c2 hφ_bd hM₁ hM₂
    hφ_d1 hφ_d2 hφ1_lip hφ1_c2 le_rfl hφ1_d2 ht x
  have hreg := hW.hasFDerivAt_fderiv_and_contDiff_two_integral_pathwiseFlow hφ_c2 hφ_bd hM₁ hM₂
    hφ_d1 hφ_d2 hφ1_lip hφ1_c2 le_rfl hφ1_d2 (diffSqrt 1) ht.le
  have hfun_st : (fun s y ↦ ∫ a, φ (pathwiseFlow (fun z ↦ -z)
      (fun r ↦ Matrix.toEuclideanLin (diffSqrt 1) (canonicalBrownianProcess d r a)) y s)
      ∂(canonicalBrownianMeasure d)) = ouBackwardSol φ :=
    funext₂ fun s y ↦ (kolmogorovExpectationSolution_def _ _ _ s y).symm
  have hfun_v : (fun y ↦ ∫ a, φ (pathwiseFlow (fun z ↦ -z)
      (fun r ↦ Matrix.toEuclideanLin (diffSqrt 1) (canonicalBrownianProcess d r a)) y t)
      ∂(canonicalBrownianMeasure d)) = ouBackwardSol φ t :=
    funext fun y ↦ (kolmogorovExpectationSolution_def _ _ _ t y).symm
  have hfun_x : (fun s ↦ ∫ a, φ (pathwiseFlow (fun z ↦ -z)
      (fun r ↦ Matrix.toEuclideanLin (diffSqrt 1) (canonicalBrownianProcess d r a)) x s)
      ∂(canonicalBrownianMeasure d)) = fun s ↦ ouBackwardSol φ s x :=
    funext fun s ↦ (kolmogorovExpectationSolution_def _ _ _ s x).symm
  have hval : (∫ a, φ (pathwiseFlow (fun z ↦ -z)
      (fun r ↦ Matrix.toEuclideanLin (diffSqrt 1) (canonicalBrownianProcess d r a)) x t)
      ∂(canonicalBrownianMeasure d)) = ouBackwardSol φ t x :=
    (kolmogorovExpectationSolution_def _ _ _ t x).symm
  dsimp only at hdrv
  rw [hfun_st, hfun_x, hfun_v, hval] at hdrv
  have hheq : TauCeti.PDE.spatialHessianMatrix (ouBackwardSol φ) t x =
      TauCeti.PDE.spatialHessianMatrix (fun _ ↦ ouBackwardSol φ t) t x := by
    ext i j; simp [TauCeti.PDE.spatialHessianMatrix_apply]
  have hc2 : ContDiff ℝ 2 (ouBackwardSol φ t) := hfun_v ▸ hreg.2.1
  rwa [hheq, ouGenerator_eq_kolmogorovOperator hc2 t x] at hdrv

/-- Terminal-value Feynman--Kac expectation $v(x, t) = \mathbb{E}[\varphi(X_{T_*}) \mid X_t = x]
= u(x, T_* - t)$ for $0 \le t \le T_*$. -/
def ouFeynmanKacSol {d : ℕ} (T : ℝ) (φ : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) : ℝ :=
  ouBackwardSol φ (T - t) x

/-- Definitional unfolding of `ouFeynmanKacSol`. -/
theorem ouFeynmanKacSol_def {d : ℕ} (T : ℝ) (φ : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) :
    ouFeynmanKacSol T φ t x = ouBackwardSol φ (T - t) x := by
  unfold ouFeynmanKacSol; rfl

/-- Terminal condition $v(x, T_*) = \varphi(x)$ for `ouFeynmanKacSol`. -/
@[simp, grind =]
theorem ouFeynmanKacSol_terminal {d : ℕ} (T : ℝ) (φ : Euc(d) → ℝ) (x : Euc(d)) :
    ouFeynmanKacSol T φ T x = φ x := by
  simp [ouFeynmanKacSol_def]

/-- **Feynman--Kac backward PDE**: for bounded $C^2$ terminal data `φ` with uniformly bounded
first and second Fréchet derivatives, $v(x, t) = \mathbb{E}[\varphi(X_{T_*}) \mid X_t = x]$
satisfies $\partial_t v = -L[v]$ at every $t < T_*$ and $x \in \mathbb{R}^d$. -/
theorem hasDerivAt_ouFeynmanKacSol {d : ℕ} (T : ℝ) {φ : Euc(d) → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    {M₀ M₁ M₂ : ℝ} (hφ_bd : ∀ y, |φ y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ_d1 : ∀ y, ‖fderiv ℝ φ y‖ ≤ M₁) (hφ_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M₂)
    {t : ℝ} (ht : t < T) (x : Euc(d)) :
    HasDerivAt (fun s ↦ ouFeynmanKacSol T φ s x) (-ouGenerator (ouFeynmanKacSol T φ t) x) t := by
  have hb := hasDerivAt_ouBackwardSol hφ_c2 hφ_bd hM₁ hM₂ hφ_d1 hφ_d2 (sub_pos.mpr ht) x
  have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
    simpa using (hasDerivAt_const t T).fun_sub (hasDerivAt_id t)
  have hc := hb.comp t hsub
  refine hc.congr_deriv ?_
  have heq_f : ouFeynmanKacSol T φ t = ouBackwardSol φ (T - t) := by
    unfold ouFeynmanKacSol; rfl
  rw [heq_f]
  ring

end BackwardAndFeynmanKac

/-! ### 6. Standard Gaussian Stationary Equilibrium -/

section StationaryEquilibrium

/-- **Stationarity of $\mathcal{N}(0, \mathrm{Id})$ under the forward OU evolution**:
$\mu_0 = \mathcal{N}(0, \mathrm{Id}) \implies \mu_t = \mathcal{N}(0, \mathrm{Id})$ for every
$t \ge 0$. -/
theorem ouForwardMeasure_stdGaussian {d : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ouForwardMeasure (stdGaussian (Euc(d))) t = stdGaussian (Euc(d)) := by
  apply Measure.ext_of_charFun (E := Euc(d))
  ext ξ
  rw [ouForwardMeasure_def, charFun_apply, charFun_stdGaussian]
  have hsnd : ∫ x : Euc(d), Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I)
      ∂((stdGaussian (Euc(d))).bind (ouTransitionKernel t)) =
      ∫ q : Euc(d) × Euc(d), Complex.exp ((⟪q.2, ξ⟫ : ℂ) * Complex.I)
        ∂((stdGaussian (Euc(d))) ⊗ₘ ouTransitionKernel t) := by
    rw [← Measure.snd_compProd (stdGaussian (Euc(d))) (ouTransitionKernel t), Measure.snd,
      integral_map measurable_snd.aemeasurable (by fun_prop)]
  have hint_joint : Integrable (fun q : Euc(d) × Euc(d) ↦
      Complex.exp ((⟪q.2, ξ⟫ : ℂ) * Complex.I))
      ((stdGaussian (Euc(d))) ⊗ₘ ouTransitionKernel t) :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun q ↦ by
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.I_re, Complex.I_im])
  rw [hsnd, Measure.integral_compProd hint_joint]
  have heq_y : ∀ y : Euc(d),
      (∫ x : Euc(d), Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I) ∂(ouTransitionKernel t y)) =
      Complex.exp (-(ouVariance t * (‖ξ‖ : ℂ) ^ 2 / 2)) *
        Complex.exp ((⟪y, Real.exp (-t) • ξ⟫ : ℂ) * Complex.I) := fun y ↦ by
    have hch : (∫ x : Euc(d), Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I) ∂(ouTransitionKernel t y)) =
        charFun (ouTransitionKernel t y) ξ := rfl
    rw [hch, charFun_ouTransitionKernel ht, ← Complex.exp_add]
    congr 1
    rw [inner_smul_right (r := Real.exp (-t)) (x := ξ) (y := y),
      inner_smul_right (r := Real.exp (-t)) (x := y) (y := ξ), real_inner_comm ξ y]
    push_cast; ring
  simp_rw [heq_y, integral_const_mul]
  have hch_std : (∫ y : Euc(d), Complex.exp ((⟪y, Real.exp (-t) • ξ⟫ : ℂ) * Complex.I)
      ∂(stdGaussian (Euc(d)))) =
      charFun (stdGaussian (Euc(d))) (Real.exp (-t) • ξ) := rfl
  rw [hch_std, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have hnorm : ‖Real.exp (-t) • ξ‖ ^ 2 = Real.exp (-2 * t) * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
    norm_num
  have hnorm_c : (‖Real.exp (-t) • ξ‖ : ℂ) ^ 2 = (Real.exp (-2 * t) : ℂ) * (‖ξ‖ : ℂ) ^ 2 := by
    exact_mod_cast hnorm
  rw [hnorm_c, ouVariance_apply]
  push_cast; ring

/-- **Pointwise equilibrium density**: starting from $\mathcal{N}(0, \mathrm{Id})$, the forward
OU density at any $t > 0$ equals the standard Gaussian Lebesgue density everywhere on `ℝ^d`. -/
theorem ouForwardDensity_stdGaussian {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    ouForwardDensity (stdGaussian (Euc(d))) t x =
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 x := by
  have hpdf_eq := funext (multivariateGaussianPDFReal_zero_one_eq d)
  have hmeas_eq :
      (volume.withDensity fun y : Euc(d) ↦
          ENNReal.ofReal (ouForwardDensity (stdGaussian (Euc(d))) t y)) =
      volume.withDensity fun y : Euc(d) ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 1 y) := by
    rw [← ouForwardMeasure_eq_withDensity _ ht, ouForwardMeasure_stdGaussian ht.le,
      TauCeti.Probability.stdGaussian_eq_withDensity, hpdf_eq]
    simp [Fintype.card_fin]
  have ha := Measure.rnDeriv_withDensity (volume : Measure (Euc(d)))
    (continuous_ouForwardDensity (stdGaussian (Euc(d))) ht).measurable.ennreal_ofReal
  have hb := Measure.rnDeriv_withDensity (volume : Measure (Euc(d)))
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal (0 : Euc(d))
      (1 : Matrix (Fin d) (Fin d) ℝ)).ennreal_ofReal
  rw [hmeas_eq] at ha
  have hae :
      (fun y : Euc(d) ↦ ENNReal.ofReal (ouForwardDensity (stdGaussian (Euc(d))) t y)) =ᵐ[volume]
      fun y : Euc(d) ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 1 y) :=
    ha.symm.trans hb
  have hae_real : ouForwardDensity (stdGaussian (Euc(d))) t =ᵐ[volume]
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 := by
    filter_upwards [hae] with y hy
    have hcon := congrArg ENNReal.toReal hy
    rwa [ENNReal.toReal_ofReal (ouForwardDensity_nonneg _ t y),
      ENNReal.toReal_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)] at hcon
  have hcont_std : Continuous (TauCeti.Probability.multivariateGaussianPDFReal (0 : Euc(d))
      (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    (contDiff_multivariateGaussianPDFReal_zero_one d).continuous
  exact congrFun ((Continuous.ae_eq_iff_eq volume
    (continuous_ouForwardDensity (stdGaussian (Euc(d))) ht) hcont_std).mp hae_real) x

/-- **Non-equilibrium witness for a Dirac-initialized forward flow**:
in any positive dimension $d \ge 1$ and for any $s < T_*$, the standard normal density
$\mathcal{N}(0, \mathrm{Id})$ is **not** an equilibrium of the reverse Fokker--Planck operator
driven by $\mu_0 = \delta_{x_0}$:
$R^*[\mathcal{N}(0, \mathrm{Id}), s](0) \ne 0$. -/
theorem reverseFokkerPlanckOp_ouForwardDensity_dirac_multivariateGaussianPDFReal_zero_one_ne
    {d : ℕ} [NeZero d] {T_star s : ℝ} (hs : s < T_star) (x₀ : Euc(d)) :
    reverseFokkerPlanckOp (fun y τ ↦ ouForwardDensity (Measure.dirac x₀) τ y) T_star
      (TauCeti.Probability.multivariateGaussianPDFReal (0 : Euc(d)) 1) s 0 ≠ 0 := by
  let t : ℝ := T_star - s
  have ht : 0 < t := sub_pos.mpr hs
  have hv : 0 < ouVariance t := ouVariance_pos ht
  let m : Euc(d) := Real.exp (-t) • x₀
  let c₀ : ℝ := Real.log ((2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2))
  let a₀ : ℝ := -1 / (2 * ouVariance t)
  have hlog_eq :
      (fun y : Euc(d) ↦ Real.log (ouForwardDensity (Measure.dirac x₀) t y)) =
        fun y ↦ c₀ + a₀ * ‖y - m‖ ^ 2 := by
    ext y
    rw [ouForwardDensity_apply, integral_dirac, ouTransitionDensity_of_pos ht,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [m, c₀, a₀]; ring
  have h_part (i : Fin d) :
      eucPartial i (fun y : Euc(d) ↦ c₀ + a₀ * ‖y - m‖ ^ 2) =
        fun y ↦ (2 * a₀) * (y i - m i) := by
    ext y
    have hnsq : HasFDerivAt (fun z : Euc(d) ↦ ‖z - m‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ (y - m)) y := by
      simpa using ((hasFDerivAt_id y).sub_const m).norm_sq
    have hd : HasFDerivAt (fun z : Euc(d) ↦ c₀ + a₀ * ‖z - m‖ ^ 2)
        (a₀ • ((2 : ℕ) • innerSL ℝ (y - m))) y :=
      (hnsq.const_mul a₀).const_add c₀
    rw [eucPartial_apply, hd.fderiv]
    simp only [smul_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, PiLp.sub_apply, one_mul, RCLike.conj_to_real,
      nsmul_eq_mul, smul_eq_mul]
    ring
  have h_lap :
      eucLaplacian (fun y : Euc(d) ↦ Real.log (ouForwardDensity (Measure.dirac x₀) t y)) 0 =
        -(d : ℝ) / ouVariance t := by
    rw [hlog_eq, eucLaplacian_apply]
    have h_hess (i : Fin d) :
        eucHessian i i (fun y : Euc(d) ↦ c₀ + a₀ * ‖y - m‖ ^ 2) 0 = 2 * a₀ := by
      rw [eucHessian_apply, h_part i]
      have hproj : HasFDerivAt (fun z : Euc(d) ↦ z i)
          (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ) 0 :=
        (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ).hasFDerivAt
      have hd2 : HasFDerivAt (fun z : Euc(d) ↦ (2 * a₀) * (z i - m i))
          ((2 * a₀) • (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ)) 0 :=
        (hproj.sub_const (m i)).const_mul (2 * a₀)
      rw [eucPartial_apply, hd2.fderiv]
      simp [EuclideanSpace.proj]
    simp_rw [h_hess, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp only [a₀]
    field_simp [hv.ne']
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h1_sub : ouVariance t ≠ 1 := by
    simp only [ouVariance_apply, ne_eq, sub_eq_self]
    exact (Real.exp_pos _).ne'
  refine reverseFokkerPlanckOp_multivariateGaussianPDFReal_zero_one_ne_of_eucLaplacian_log_ne
    (contDiff_two_ouForwardDensity (Measure.dirac x₀) ht)
    (ouForwardDensity_pos (Measure.dirac x₀) ht) ?_
  rw [h_lap]
  intro h0
  have hmul : (d : ℝ) * (ouVariance t - 1) = 0 := by
    field_simp [hv.ne'] at h0
    linarith
  rcases mul_eq_zero.mp hmul with hd0 | hv1
  · exact hd_ne hd0
  · exact h1_sub (sub_eq_zero.mp hv1)

private lemma charFun_ouForwardMeasure_eq {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 ≤ t) (ξ : Euc(d)) :
    charFun (ouForwardMeasure μ₀ t) ξ =
      Complex.exp (-(ouVariance t * (‖ξ‖ : ℂ) ^ 2 / 2)) *
        ∫ y : Euc(d), Complex.exp ((⟪y, Real.exp (-t) • ξ⟫ : ℂ) * Complex.I) ∂μ₀ := by
  rw [ouForwardMeasure_def, charFun_apply]
  have hsnd : ∫ x : Euc(d), Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I)
      ∂(μ₀.bind (ouTransitionKernel t)) =
      ∫ q : Euc(d) × Euc(d), Complex.exp ((⟪q.2, ξ⟫ : ℂ) * Complex.I)
        ∂(μ₀ ⊗ₘ ouTransitionKernel t) := by
    rw [← Measure.snd_compProd μ₀ (ouTransitionKernel t), Measure.snd,
      integral_map measurable_snd.aemeasurable (by fun_prop)]
  have hint_joint : Integrable (fun q : Euc(d) × Euc(d) ↦
      Complex.exp ((⟪q.2, ξ⟫ : ℂ) * Complex.I)) (μ₀ ⊗ₘ ouTransitionKernel t) :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun q ↦ by
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.I_re, Complex.I_im])
  rw [hsnd, Measure.integral_compProd hint_joint]
  have heq_y : ∀ y : Euc(d),
      (∫ x : Euc(d), Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I) ∂(ouTransitionKernel t y)) =
      Complex.exp (-(ouVariance t * (‖ξ‖ : ℂ) ^ 2 / 2)) *
        Complex.exp ((⟪y, Real.exp (-t) • ξ⟫ : ℂ) * Complex.I) := fun y ↦ by
    have hch : (∫ x : Euc(d), Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I) ∂(ouTransitionKernel t y)) =
        charFun (ouTransitionKernel t y) ξ := rfl
    rw [hch, charFun_ouTransitionKernel ht, ← Complex.exp_add]
    congr 1
    rw [inner_smul_right (r := Real.exp (-t)) (x := ξ) (y := y),
      inner_smul_right (r := Real.exp (-t)) (x := y) (y := ξ), real_inner_comm ξ y]
    push_cast; ring
  simp_rw [heq_y, integral_const_mul]

/-- **Characteristic-function convergence to $\mathcal{N}(0, \mathrm{Id})$**: for every probability
measure $\mu_0$ on $\mathbb{R}^d$, the characteristic function of `ouForwardMeasure μ₀ t`
converges pointwise to that of `stdGaussian (Euc(d))` as $t \to +\infty$. -/
theorem tendsto_charFun_ouForwardMeasure_atTop {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (ξ : Euc(d)) :
    Filter.Tendsto (fun t ↦ charFun (ouForwardMeasure μ₀ t) ξ)
      Filter.atTop (𝓝 (charFun (stdGaussian (Euc(d))) ξ)) := by
  have heq : ∀ᶠ t : ℝ in Filter.atTop, charFun (ouForwardMeasure μ₀ t) ξ =
      Complex.exp (-(ouVariance t * (‖ξ‖ : ℂ) ^ 2 / 2)) *
        ∫ y : Euc(d), Complex.exp ((⟪y, Real.exp (-t) • ξ⟫ : ℂ) * Complex.I) ∂μ₀ :=
    (Filter.eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ charFun_ouForwardMeasure_eq μ₀ ht ξ
  rw [Filter.tendsto_congr' heq, charFun_stdGaussian]
  have h_e2t : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (by norm_num : (-2 : ℝ) < 0) tendsto_id)
  have h_var : Tendsto ouVariance atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h_e2t
    rwa [show (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) = ouVariance from
      (funext ouVariance_apply).symm, sub_zero] at h1
  have h_pref : Tendsto (fun t : ℝ ↦ Complex.exp (-(ouVariance t * (‖ξ‖ : ℂ) ^ 2 / 2)))
      atTop (𝓝 (Complex.exp (-(‖ξ‖ : ℂ) ^ 2 / 2))) := by
    have h_inner : Tendsto (fun t : ℝ ↦ -(ouVariance t * (‖ξ‖ : ℂ) ^ 2 / 2))
        atTop (𝓝 (-(‖ξ‖ : ℂ) ^ 2 / 2)) := by
      have hc : Tendsto (fun t : ℝ ↦ (ouVariance t : ℂ)) atTop (𝓝 (1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).comp h_var
      convert ((hc.mul tendsto_const_nhds).div_const 2).neg using 2; ring
    exact (Complex.continuous_exp.tendsto _).comp h_inner
  have h_int : Tendsto
      (fun t : ℝ ↦ ∫ y : Euc(d), Complex.exp ((⟪y, Real.exp (-t) • ξ⟫ : ℂ) * Complex.I) ∂μ₀)
      atTop (𝓝 1) := by
    have h1 : (1 : ℂ) = ∫ _ : Euc(d), (1 : ℂ) ∂μ₀ := by simp
    rw [h1]
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun t ↦ (by fun_prop : Continuous fun y : Euc(d) ↦
        Complex.exp ((⟪y, Real.exp (-t) • ξ⟫ : ℂ) * Complex.I)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ .of_forall fun _ ↦ by
        rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.I_re, Complex.I_im])
      (integrable_const (1 : ℝ)) (.of_forall fun y ↦ ?_)
    have h_et : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h_ip : Tendsto (fun t : ℝ ↦ (⟪y, Real.exp (-t) • ξ⟫ : ℂ) * Complex.I)
        atTop (𝓝 0) := by
      have h_pair : Tendsto (fun t : ℝ ↦ (y, Real.exp (-t) • ξ)) atTop
          (𝓝 (y, (0 : Euc(d)))) := by
        rw [nhds_prod_eq]
        exact tendsto_const_nhds.prodMk (by simpa using h_et.smul_const ξ)
      have h_real : Tendsto (fun t : ℝ ↦ ⟪y, Real.exp (-t) • ξ⟫) atTop (𝓝 0) := by
        simpa only [Function.comp_def, inner_zero_right] using
          ((continuous_inner (𝕜 := ℝ) (E := Euc(d))).tendsto (y, (0 : Euc(d)))).comp h_pair
      have h_mul := ((Complex.continuous_ofReal.tendsto 0).comp h_real).mul
        (tendsto_const_nhds (x := Complex.I))
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using h_mul
    simpa only [Function.comp_def, Complex.exp_zero] using
      (Complex.continuous_exp.tendsto 0).comp h_ip
  simpa only [mul_one] using h_pref.mul h_int

/-- **Pointwise density convergence to $\mathcal{N}(0, \mathrm{Id})$**: for every probability
measure $\mu_0$ on $\mathbb{R}^d$ and every $x \in \mathbb{R}^d$, $\rho(x, t) \to
\mathrm{multivariateGaussianPDFReal}\;0\;1\;x$ as $t \to +\infty$. -/
theorem tendsto_ouForwardDensity_atTop {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (x : Euc(d)) :
    Tendsto (fun t ↦ ouForwardDensity μ₀ t x) atTop
      (𝓝 (TauCeti.Probability.multivariateGaussianPDFReal 0 1 x)) := by
  simp_rw [ouForwardDensity_apply]
  have hpdf : TauCeti.Probability.multivariateGaussianPDFReal (0 : Euc(d))
      (1 : Matrix (Fin d) (Fin d) ℝ) x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp [Matrix.det_one, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, Fintype.card_fin]
  have h1 : TauCeti.Probability.multivariateGaussianPDFReal (0 : Euc(d)) 1 x =
      ∫ _ : Euc(d), TauCeti.Probability.multivariateGaussianPDFReal 0 1 x ∂μ₀ := by
    simp
  rw [h1]
  let C : ℝ := (2 * Real.pi * ouVariance 1) ^ (-(d : ℝ) / 2)
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ C) ?_
    ?_ (integrable_const C) (.of_forall fun y ↦ ?_)
  · exact (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
      (continuous_ouTransitionDensity_left (lt_of_lt_of_le zero_lt_one ht) x).aestronglyMeasurable
  · exact (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ .of_forall fun y ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      rw [Real.norm_of_nonneg (ouTransitionDensity_nonneg t y x)]
      have hvar_le : ouVariance 1 ≤ ouVariance t := by
        simp only [ouVariance_apply, sub_le_sub_iff_left]
        exact Real.exp_le_exp.mpr (by linarith)
      have hpow : (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) ≤ C :=
        Real.rpow_le_rpow_of_nonpos
          (mul_pos (mul_pos two_pos Real.pi_pos) (ouVariance_pos one_pos))
          (mul_le_mul_of_nonneg_left hvar_le (by positivity))
          (by linarith [Nat.cast_nonneg (α := ℝ) d])
      exact (ouTransitionDensity_le ht_pos y x).trans hpow
  · have h_et : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h_e2t : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (by norm_num : (-2 : ℝ) < 0) tendsto_id)
    have h_var : Tendsto ouVariance atTop (𝓝 1) := by
      have h1' : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h_e2t
      rwa [show (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) = ouVariance from
        (funext ouVariance_apply).symm, sub_zero] at h1'
    have h_pref : Tendsto (fun t : ℝ ↦ (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2))
        atTop (𝓝 ((2 * Real.pi) ^ (-(d : ℝ) / 2))) := by
      have hc : ContinuousAt (fun v : ℝ ↦ (2 * Real.pi * v) ^ (-(d : ℝ) / 2)) 1 :=
        (continuousAt_id.const_mul (2 * Real.pi)).rpow continuousAt_const
          (.inl (mul_pos (mul_pos two_pos Real.pi_pos) one_pos).ne')
      simpa only [Function.comp_def, mul_one] using hc.tendsto.comp h_var
    have h_vec : Tendsto (fun t : ℝ ↦ x - Real.exp (-t) • y) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.sub (h_et.smul_const y)
    have h_exp : Tendsto (fun t : ℝ ↦
        Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t))) atTop
        (𝓝 (Real.exp (-‖x‖ ^ 2 / 2))) := by
      refine (Real.continuous_exp.tendsto _).comp ?_
      have h_num : Tendsto (fun t : ℝ ↦ -‖x - Real.exp (-t) • y‖ ^ 2) atTop (𝓝 (-‖x‖ ^ 2)) :=
        (h_vec.norm.pow 2).neg
      have h_den : Tendsto (fun t : ℝ ↦ 2 * ouVariance t) atTop (𝓝 (2 * 1)) :=
        (tendsto_const_nhds (x := (2 : ℝ))).mul h_var
      simpa only [Pi.div_def, mul_one] using h_num.div h_den (by norm_num)
    have heq : ∀ᶠ t : ℝ in atTop, ouTransitionDensity t y x =
        (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) :=
      (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ouTransitionDensity_of_pos ht y x
    rw [tendsto_congr' heq, hpdf]
    exact h_pref.mul h_exp

end StationaryEquilibrium

end Papers.arxiv_2501_17054

end
