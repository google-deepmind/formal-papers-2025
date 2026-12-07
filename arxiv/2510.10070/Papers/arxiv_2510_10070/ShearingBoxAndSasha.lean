module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Rendon Restrepo, O. Gressel, "An
   efficient spectral Poisson solver for the nirvana-III code: the shearing-box case with
   vertical vacuum boundary conditions", arXiv:2510.10070 (v2),
   https://arxiv.org/abs/2510.10070v2, DOI: https://doi.org/10.1051/0004-6361/202557659. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10070.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral Poisson Solver, Shearing-Box Mapping, and SASHA (`arXiv:2510.10070v2`, Eqs. (1)–(6))

Formalization of Sections 1, 2.1, and 2.2 of S. Rendon Restrepo and O. Gressel, *"An efficient
spectral Poisson solver for the nirvana-III code: the shearing-box case with vertical vacuum
boundary conditions"* (`arXiv:2510.10070v2`, `A&A` 706, A65, 2026):

* **Section 1 (Spectral Poisson equation in Fourier space, Eqs. (1)–(2))**: periodic 3D
  integration by parts for `boxFourierCoeff` of `laplacian3D` and the Fourier-space algebraic
  Poisson relation `Φ̂(k) = -4 π G ρ̂(k) / ‖k‖²` for `k ≠ 0`.
* **Section 2.1 (Mapping to fully periodic points, Eq. (3))**: bounds and temporal periodicity
  of the azimuthal shear offset `Δy₀(t)`, mutual invertibility of the coordinate transformations
  `fromPeriodicCoords` / `toPeriodicCoords` and wave-vector transformations
  `shearedWaveVector` / `unshearedWaveVector`, phase invariance `k(t) · r = K · r'`, wave-vector
  cuboid bounds on `k_x(t)`, equivalence between shear-periodicity and strict horizontal
  `(L_x, L_y)`-periodicity, the general `C²` chain rule relating `laplacian3D` to
  `shearedLaplacian3D`, plane-wave eigenvalue identities, and a nontrivial shear-periodic witness.
* **Section 2.2 (Superposition Analytical-Spectral Hybrid Approach, Eqs. (4)–(6))**: first and
  second derivatives, 3D Laplacian, vertex, and vertical reflection symmetry of the parabolic
  background potential `Φ₀(z)`, vanishing volume average of the density fluctuation `ρ - ⟨ρ⟩`,
  the 3D divergence-theorem boundary-flux formula and periodic vanishing of
  `∭ ΔΦ_P = ∬ ∂Φ_P/∂n = 0`, the resulting mean-density consistency theorem `ρMean = ⟨ρ⟩`, and
  linearity of Poisson's equation under `Φ = Φ₀ + Φ_P`.

## Main declarations

* `boxFourierCoeff_laplacian3D`, `poisson_spectral_eq`: Fourier-space Laplacian symbol and
  spectral Poisson equation (`Eq. (2)`).
* `shearOffset_nonneg`, `shearOffset_lt`, `shearOffset_periodic`: range `[0, L_y)` and temporal
  period `2 L_y / (3 Ω L_x)` of `Δy₀(t)`.
* `unshearedWaveVector_shearedWaveVector`, `shearedWaveVector_unshearedWaveVector`,
  `toPeriodicCoords_fromPeriodicCoords`, `fromPeriodicCoords_toPeriodicCoords`: mutual inverses.
* `waveVector_phase_invariant`, `waveVector_phase_invariant_fromPeriodic`,
  `shearedWaveVector_kx_bounds`: phase invariance and `k_x(t)` cuboid bounds.
* `isPeriodicXY_comp_fromPeriodicCoords`, `isShearPeriodicX_comp_toPeriodicCoords`: equivalence
  between shear-periodic and doubly periodic fields.
* `laplacian3D_comp_toPeriodicCoords`, `shearedLaplacian3D_planeWave_cos`,
  `shearedLaplacian3D_planeWave_sin`, `laplacian3D_shearedPlaneWave_cos`,
  `isPeriodicXY_planeWave_cos`, `exists_shearPeriodic_nondegenerate`: `C²` sheared-Laplacian chain
  rule, plane-wave eigenvalues, and nontriviality witness.
* `deriv_sashaBackgroundPotential`, `deriv2_sashaBackgroundPotential`,
  `laplacian3D_sashaBackgroundPotential`, `sashaBackgroundPotential_vertex`,
  `sashaBackgroundPotential_symm`: analytic properties of `Φ₀(z)`.
* `boxMean_sub_boxMean_eq_zero`, `integral_laplacian3D_eq_boundary_flux`,
  `integral_laplacian3D_eq_zero_of_isPeriodicXYZ`, `sasha_consistency_eq`,
  `laplacian3D_sashaPotential`, `exists_isPeriodicXYZ_sasha_nondegenerate`: divergence-flux
  consistency (`Eq. (6)`), SASHA superposition (`Eqs. (4)–(5)`), and periodicity witness.

## Source correspondence

Compiled source `aa57659-25.tex` (`arXiv:2510.10070v2`),
Sections 1, 2.1, and 2.2 (lines 90–198, Equations (1)–(6)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10070

open MeasureTheory Set Real

/-! ### Private Calculus and Integration Helpers -/

private theorem partialX_eq_fderiv {f : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (p : ℝ × ℝ × ℝ) :
    deriv (fun x' ↦ f (x', p.2.1, p.2.2)) p.1 = fderiv ℝ f p (1, 0, 0) := by
  have hγ : HasDerivAt (fun x' : ℝ ↦ (x', p.2.1, p.2.2)) (1, 0, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))
  exact ((hf p).hasFDerivAt.comp_hasDerivAt p.1 hγ).deriv

private theorem partialY_eq_fderiv {f : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (p : ℝ × ℝ × ℝ) :
    deriv (fun y' ↦ f (p.1, y', p.2.2)) p.2.1 = fderiv ℝ f p (0, 1, 0) := by
  have hγ : HasDerivAt (fun y' : ℝ ↦ (p.1, y', p.2.2)) (0, 1, 0) p.2.1 :=
    (hasDerivAt_const p.2.1 p.1).prodMk ((hasDerivAt_id p.2.1).prodMk
      (hasDerivAt_const p.2.1 p.2.2))
  exact ((hf p).hasFDerivAt.comp_hasDerivAt p.2.1 hγ).deriv

private theorem partialZ_eq_fderiv {f : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (p : ℝ × ℝ × ℝ) :
    deriv (fun z' ↦ f (p.1, p.2.1, z')) p.2.2 = fderiv ℝ f p (0, 0, 1) := by
  have hγ : HasDerivAt (fun z' : ℝ ↦ (p.1, p.2.1, z')) (0, 0, 1) p.2.2 :=
    (hasDerivAt_const p.2.2 p.1).prodMk ((hasDerivAt_const p.2.2 p.2.1).prodMk
      (hasDerivAt_id p.2.2))
  exact ((hf p).hasFDerivAt.comp_hasDerivAt p.2.2 hγ).deriv

private theorem contDiff_fderiv_apply {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (v : ℝ × ℝ × ℝ) :
    ContDiff ℝ 1 (fun p ↦ fderiv ℝ f p v) :=
  (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

private theorem continuous_partialX {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ deriv (fun x' ↦ f (x', p.2.1, p.2.2)) p.1) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by decide)
  have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun x' ↦ f (x', p.2.1, p.2.2)) p.1) =
      fun p ↦ fderiv ℝ f p (1, 0, 0) := by
    funext p
    exact partialX_eq_fderiv hdiff p
  rw [heq]
  exact (contDiff_fderiv_apply hf (1, 0, 0)).continuous

private theorem continuous_partialY {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ deriv (fun y' ↦ f (p.1, y', p.2.2)) p.2.1) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by decide)
  have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun y' ↦ f (p.1, y', p.2.2)) p.2.1) =
      fun p ↦ fderiv ℝ f p (0, 1, 0) := by
    funext p
    exact partialY_eq_fderiv hdiff p
  rw [heq]
  exact (contDiff_fderiv_apply hf (0, 1, 0)).continuous

private theorem continuous_partialZ {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ deriv (fun z' ↦ f (p.1, p.2.1, z')) p.2.2) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by decide)
  have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun z' ↦ f (p.1, p.2.1, z')) p.2.2) =
      fun p ↦ fderiv ℝ f p (0, 0, 1) := by
    funext p
    exact partialZ_eq_fderiv hdiff p
  rw [heq]
  exact (contDiff_fderiv_apply hf (0, 0, 1)).continuous

private theorem continuous_partialXX {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous
      (fun p : ℝ × ℝ × ℝ ↦ deriv (fun x ↦ deriv (fun x' ↦ f (x', p.2.1, p.2.2)) x) p.1) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by decide)
  have h1 : ContDiff ℝ 1 (fun p ↦ fderiv ℝ f p (1, 0, 0)) := contDiff_fderiv_apply hf (1, 0, 0)
  have heq :
      (fun p : ℝ × ℝ × ℝ ↦ deriv (fun x ↦ deriv (fun x' ↦ f (x', p.2.1, p.2.2)) x) p.1) =
        fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ f q (1, 0, 0)) p (1, 0, 0) := by
    funext p
    have hinner : (fun x ↦ deriv (fun x' ↦ f (x', p.2.1, p.2.2)) x) =
        fun x ↦ fderiv ℝ f (x, p.2.1, p.2.2) (1, 0, 0) := by
      funext x
      exact partialX_eq_fderiv hdiff (x, p.2.1, p.2.2)
    rw [hinner]
    exact partialX_eq_fderiv (h1.differentiable one_ne_zero) p
  rw [heq]
  exact ((h1.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const

private theorem continuous_partialYY {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous
      (fun p : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ deriv (fun y' ↦ f (p.1, y', p.2.2)) y) p.2.1) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by decide)
  have h1 : ContDiff ℝ 1 (fun p ↦ fderiv ℝ f p (0, 1, 0)) := contDiff_fderiv_apply hf (0, 1, 0)
  have heq :
      (fun p : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ deriv (fun y' ↦ f (p.1, y', p.2.2)) y) p.2.1) =
        fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ f q (0, 1, 0)) p (0, 1, 0) := by
    funext p
    have hinner : (fun y ↦ deriv (fun y' ↦ f (p.1, y', p.2.2)) y) =
        fun y ↦ fderiv ℝ f (p.1, y, p.2.2) (0, 1, 0) := by
      funext y
      exact partialY_eq_fderiv hdiff (p.1, y, p.2.2)
    rw [hinner]
    exact partialY_eq_fderiv (h1.differentiable one_ne_zero) p
  rw [heq]
  exact ((h1.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const

private theorem continuous_partialZZ {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous
      (fun p : ℝ × ℝ × ℝ ↦ deriv (fun z ↦ deriv (fun z' ↦ f (p.1, p.2.1, z')) z) p.2.2) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by decide)
  have h1 : ContDiff ℝ 1 (fun p ↦ fderiv ℝ f p (0, 0, 1)) := contDiff_fderiv_apply hf (0, 0, 1)
  have heq :
      (fun p : ℝ × ℝ × ℝ ↦ deriv (fun z ↦ deriv (fun z' ↦ f (p.1, p.2.1, z')) z) p.2.2) =
        fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ f q (0, 0, 1)) p (0, 0, 1) := by
    funext p
    have hinner : (fun z ↦ deriv (fun z' ↦ f (p.1, p.2.1, z')) z) =
        fun z ↦ fderiv ℝ f (p.1, p.2.1, z) (0, 0, 1) := by
      funext z
      exact partialZ_eq_fderiv hdiff (p.1, p.2.1, z)
    rw [hinner]
    exact partialZ_eq_fderiv (h1.differentiable one_ne_zero) p
  rw [heq]
  exact ((h1.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const

private theorem intervalIntegral_swap_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → E} (hF : Continuous F) :
    ∫ x in a..b, ∫ y in c..d, F (x, y) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine MeasureTheory.integral_integral_swap ?_
  rw [Measure.prod_restrict]
  have hsub : Ioc a b ×ˢ Ioc c d ⊆ Icc a b ×ˢ Icc c d :=
    Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub

private theorem intervalIntegral2D_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b c d : ℝ} {f g : ℝ × ℝ → E}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, ∫ y in c..d, (f (x, y) - g (x, y))) =
      (∫ x in a..b, ∫ y in c..d, f (x, y)) - (∫ x in a..b, ∫ y in c..d, g (x, y)) := by
  have hsub_y : ∀ x : ℝ,
      (∫ y in c..d, (f (x, y) - g (x, y))) =
        (∫ y in c..d, f (x, y)) - (∫ y in c..d, g (x, y)) := fun x ↦
    intervalIntegral.integral_sub
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hsub_y]
  have hcf : Continuous (fun x ↦ ∫ y in c..d, f (x, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ f (x, y)) hf _ _
  have hcg : Continuous (fun x ↦ ∫ y in c..d, g (x, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ g (x, y)) hg _ _
  exact intervalIntegral.integral_sub (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _)

private theorem intervalIntegral3D_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b c d e f' : ℝ} {F G : ℝ × ℝ × ℝ → E}
    (hF : Continuous F) (hG : Continuous G) :
    (∫ x in a..b, ∫ y in c..d, ∫ z in e..f', (F (x, y, z) + G (x, y, z))) =
      (∫ x in a..b, ∫ y in c..d, ∫ z in e..f', F (x, y, z)) +
        (∫ x in a..b, ∫ y in c..d, ∫ z in e..f', G (x, y, z)) := by
  have hadd_z : ∀ x y : ℝ,
      (∫ z in e..f', (F (x, y, z) + G (x, y, z))) =
        (∫ z in e..f', F (x, y, z)) + (∫ z in e..f', G (x, y, z)) := fun x y ↦
    intervalIntegral.integral_add
      ((hF.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
      ((hG.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
  simp_rw [hadd_z]
  have hFy : ∀ x : ℝ, Continuous (fun y ↦ ∫ z in e..f', F (x, y, z)) := fun x ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y z ↦ F (x, y, z))
      (hF.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) _ _
  have hGy : ∀ x : ℝ, Continuous (fun y ↦ ∫ z in e..f', G (x, y, z)) := fun x ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y z ↦ G (x, y, z))
      (hG.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) _ _
  have hadd_y : ∀ x : ℝ,
      (∫ y in c..d, ((∫ z in e..f', F (x, y, z)) + (∫ z in e..f', G (x, y, z)))) =
        (∫ y in c..d, ∫ z in e..f', F (x, y, z)) +
          (∫ y in c..d, ∫ z in e..f', G (x, y, z)) := fun x ↦
    intervalIntegral.integral_add
      ((hFy x).intervalIntegrable _ _) ((hGy x).intervalIntegrable _ _)
  simp_rw [hadd_y]
  have hFx : Continuous (fun x ↦ ∫ y in c..d, ∫ z in e..f', F (x, y, z)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ ∫ z in e..f', F (x, y, z)) ?_ _ _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) z ↦ F (q.1, q.2, z))
      (hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))) _ _
  have hGx : Continuous (fun x ↦ ∫ y in c..d, ∫ z in e..f', G (x, y, z)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ ∫ z in e..f', G (x, y, z)) ?_ _ _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) z ↦ G (q.1, q.2, z))
      (hG.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))) _ _
  exact intervalIntegral.integral_add (hFx.intervalIntegrable _ _) (hGx.intervalIntegrable _ _)

private theorem intervalIntegral_deriv2_mul_cexp_eq {a b κ : ℝ} {f : ℝ → ℝ} {n : ℤ}
    (hf : ContDiff ℝ 2 f) (hper : ∀ t : ℝ, f (t + (b - a)) = f t)
    (hκ : κ * (b - a) = 2 * π * n) :
    ∫ t in a..b, ((deriv (deriv f) t : ℝ) : ℂ) * Complex.exp (Complex.I * ((κ * t : ℝ) : ℂ)) =
      -((κ ^ 2 : ℝ) : ℂ) *
        ∫ t in a..b, (f t : ℂ) * Complex.exp (Complex.I * ((κ * t : ℝ) : ℂ)) := by
  let E : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((κ * t : ℝ) : ℂ))
  let c : ℂ := Complex.I * (κ : ℂ)
  have hE_eq : ∀ t : ℝ, E t = Complex.exp (c * (t : ℂ)) := by
    intro t
    dsimp [E, c]
    congr 1
    push_cast
    ring
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (c * E t) t := by
    intro t
    have hfun : E = fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) := funext hE_eq
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    simpa [mul_comm] using hlin.cexp
  have hE_per : E b = E a := by
    dsimp [E]
    have harg : Complex.I * ((κ * b : ℝ) : ℂ) =
        Complex.I * ((κ * a : ℝ) : ℂ) + (n : ℂ) * (2 * π * Complex.I) := by
      have hreal : κ * b = κ * a + 2 * π * n := by linarith
      rw [hreal]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hf_per_ab : f b = f a := by
    have hb : b = a + (b - a) := by ring
    rw [hb, hper a]
  have hf'_per_ab : deriv f b = deriv f a := by
    have hb : b = a + (b - a) := by ring
    rw [hb]
    have hshift : deriv (fun u : ℝ ↦ f (u + (b - a))) a = deriv f (a + (b - a)) :=
      deriv_comp_add_const f (b - a) a
    rw [← hshift]
    simp_rw [hper]
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  let df : ℝ → ℝ := deriv f
  let ddf : ℝ → ℝ := deriv (deriv f)
  have hf0_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (df t : ℂ) t := fun t ↦
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hf.differentiable (by decide) t).hasDerivAt)
  have hf1_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (df s : ℂ)) (ddf t : ℂ) t := fun t ↦
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hf1.differentiable one_ne_zero t).hasDerivAt)
  have hE'_int : IntervalIntegrable (fun t : ℝ ↦ c * E t) volume a b := by
    have hcont : Continuous (fun t : ℝ ↦ c * E t) :=
      continuous_const.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
    exact hcont.intervalIntegrable _ _
  have hf'_int : IntervalIntegrable (fun t : ℝ ↦ (df t : ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp hf1.continuous).intervalIntegrable _ _
  have hf''_int : IntervalIntegrable (fun t : ℝ ↦ (ddf t : ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp (hf1.continuous_deriv le_rfl)).intervalIntegrable _ _
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := E) (u' := fun t ↦ c * E t)
    (v := fun t ↦ (df t : ℂ)) (v' := fun t ↦ (ddf t : ℂ))
    (fun t _ ↦ hE_deriv t) (fun t _ ↦ hf1_deriv t) hE'_int hf''_int
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := E) (u' := fun t ↦ c * E t)
    (v := fun t ↦ (f t : ℂ)) (v' := fun t ↦ (df t : ℂ))
    (fun t _ ↦ hE_deriv t) (fun t _ ↦ hf0_deriv t) hE'_int hf'_int
  have hstep1 :
      ∫ t in a..b, E t * (ddf t : ℂ) = -c * ∫ t in a..b, E t * (df t : ℂ) := by
    have hdf_per : df b = df a := hf'_per_ab
    rw [hibp1, hE_per, hdf_per, sub_self, zero_sub]
    have hmul : (fun t : ℝ ↦ c * E t * (df t : ℂ)) =
        fun t : ℝ ↦ c * (E t * (df t : ℂ)) := by
      funext t; ring
    rw [hmul, intervalIntegral.integral_const_mul]
    ring
  have hstep2 :
      ∫ t in a..b, E t * (df t : ℂ) = -c * ∫ t in a..b, E t * (f t : ℂ) := by
    rw [hibp2, hE_per, hf_per_ab, sub_self, zero_sub]
    have hmul : (fun t : ℝ ↦ c * E t * (f t : ℂ)) =
        fun t : ℝ ↦ c * (E t * (f t : ℂ)) := by
      funext t; ring
    rw [hmul, intervalIntegral.integral_const_mul]
    ring
  have hcomm1 :
      (∫ t in a..b, (ddf t : ℂ) * E t) = ∫ t in a..b, E t * (ddf t : ℂ) :=
    intervalIntegral.integral_congr (fun t _ ↦ mul_comm _ _)
  have hcomm2 :
      (∫ t in a..b, E t * (f t : ℂ)) = ∫ t in a..b, (f t : ℂ) * E t :=
    intervalIntegral.integral_congr (fun t _ ↦ mul_comm _ _)
  change (∫ t in a..b, (ddf t : ℂ) * E t) =
    -((κ ^ 2 : ℝ) : ℂ) * ∫ t in a..b, (f t : ℂ) * E t
  rw [hcomm1, hstep1, hstep2, hcomm2]
  have hc2 : (-c) * (-c) = -((κ ^ 2 : ℝ) : ℂ) := by
    dsimp [c]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [← mul_assoc, hc2]

/-! ### Section 1: Spectral Poisson Equation in Fourier Space -/

/-- Fourier-space Laplacian symbol on a triply periodic box `[0, L_x] × [0, L_y] × [-L_z/2, L_z/2]`:
for `C²`, `(L_x, L_y, L_z)`-periodic `Φ` and commensurate wave-vector `k`,
`widehat{ΔΦ}(k) = -(k_x² + k_y² + k_z²) Φ̂(k)` (`aa57659-25.tex`, Sect. 1, Eq. (2)). -/
theorem boxFourierCoeff_laplacian3D {Lx Ly Lz : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    {k : ℝ × ℝ × ℝ} {nx ny nz : ℤ}
    (hkx : k.1 * Lx = 2 * π * nx) (hky : k.2.1 * Ly = 2 * π * ny)
    (hkz : k.2.2 * Lz = 2 * π * nz) {Φ : ℝ × ℝ × ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hPer : IsPeriodicXYZ Lx Ly Lz Φ) :
    boxFourierCoeff Lx Ly Lz k (laplacian3D Φ) =
      -((k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2 : ℝ) : ℂ) * boxFourierCoeff Lx Ly Lz k Φ := by
  rw [isPeriodicXYZ_iff] at hPer
  rcases hPer with ⟨hPerX, hPerY, hPerZ⟩
  let E : ℝ × ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (Complex.I * ((k.1 * p.1 + k.2.1 * p.2.1 + k.2.2 * p.2.2 : ℝ) : ℂ))
  let Ex : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((k.1 * x : ℝ) : ℂ))
  let Ey : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((k.2.1 * y : ℝ) : ℂ))
  let Ez : ℝ → ℂ := fun z ↦ Complex.exp (Complex.I * ((k.2.2 * z : ℝ) : ℂ))
  have hE_cont : Continuous E :=
    Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (((continuous_const.mul continuous_fst).add
            (continuous_const.mul (continuous_fst.comp continuous_snd))).add
            (continuous_const.mul (continuous_snd.comp continuous_snd)))))
  have hE_split : ∀ x y z : ℝ, E (x, y, z) = Ex x * Ey y * Ez z := by
    intro x y z
    dsimp [E, Ex, Ey, Ez]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  let Φxx : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun x ↦ deriv (fun x' ↦ Φ (x', p.2.1, p.2.2)) x) p.1
  let Φyy : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ deriv (fun y' ↦ Φ (p.1, y', p.2.2)) y) p.2.1
  let Φzz : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun z ↦ deriv (fun z' ↦ Φ (p.1, p.2.1, z')) z) p.2.2
  have hcont_ΦE : Continuous (fun p ↦ (Φ p : ℂ) * E p) :=
    (Complex.continuous_ofReal.comp hΦ.continuous).mul hE_cont
  have hcont_xxE : Continuous (fun p ↦ (Φxx p : ℂ) * E p) :=
    (Complex.continuous_ofReal.comp (continuous_partialXX hΦ)).mul hE_cont
  have hcont_yyE : Continuous (fun p ↦ (Φyy p : ℂ) * E p) :=
    (Complex.continuous_ofReal.comp (continuous_partialYY hΦ)).mul hE_cont
  have hcont_zzE : Continuous (fun p ↦ (Φzz p : ℂ) * E p) :=
    (Complex.continuous_ofReal.comp (continuous_partialZZ hΦ)).mul hE_cont
  have hLz_le : -Lz / 2 ≤ Lz / 2 := by linarith
  have hsplit :
      boxFourierCoeff Lx Ly Lz k (laplacian3D Φ) =
        (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
            (Φxx (x, y, z) : ℂ) * E (x, y, z)) +
          (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
            (Φyy (x, y, z) : ℂ) * E (x, y, z)) +
          (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
            (Φzz (x, y, z) : ℂ) * E (x, y, z)) := by
    rw [boxFourierCoeff_def]
    have hpt : ∀ x y z : ℝ,
        ((laplacian3D Φ (x, y, z) : ℝ) : ℂ) * E (x, y, z) =
          ((Φxx (x, y, z) : ℂ) * E (x, y, z) + (Φyy (x, y, z) : ℂ) * E (x, y, z)) +
            (Φzz (x, y, z) : ℂ) * E (x, y, z) := by
      intro x y z
      rw [laplacian3D_def]
      dsimp [Φxx, Φyy, Φzz]
      push_cast
      ring
    simp_rw [show ∀ x y z : ℝ,
      ((laplacian3D Φ (x, y, z) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((k.1 * x + k.2.1 * y + k.2.2 * z : ℝ) : ℂ)) =
        ((Φxx (x, y, z) : ℂ) * E (x, y, z) + (Φyy (x, y, z) : ℂ) * E (x, y, z)) +
          (Φzz (x, y, z) : ℂ) * E (x, y, z) from hpt]
    have hcont_xyE : Continuous (fun p ↦ (Φxx p : ℂ) * E p + (Φyy p : ℂ) * E p) :=
      hcont_xxE.add hcont_yyE
    exact (intervalIntegral3D_add hcont_xyE hcont_zzE).trans
      (congrArg (· + _) (intervalIntegral3D_add hcont_xxE hcont_yyE))
  have hIz :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
          (Φzz (x, y, z) : ℂ) * E (x, y, z)) =
        -((k.2.2 ^ 2 : ℝ) : ℂ) * boxFourierCoeff Lx Ly Lz k Φ := by
    have hinner : ∀ x y : ℝ,
        (∫ z in (-Lz / 2)..(Lz / 2), (Φzz (x, y, z) : ℂ) * E (x, y, z)) =
          -((k.2.2 ^ 2 : ℝ) : ℂ) *
            (∫ z in (-Lz / 2)..(Lz / 2), (Φ (x, y, z) : ℂ) * E (x, y, z)) := by
      intro x y
      have h1 : (fun z ↦ (Φzz (x, y, z) : ℂ) * E (x, y, z)) =
          fun z ↦ (Ex x * Ey y) * ((Φzz (x, y, z) : ℂ) * Ez z) := by
        funext z; rw [hE_split]; ring
      have h2 : (fun z ↦ (Φ (x, y, z) : ℂ) * E (x, y, z)) =
          fun z ↦ (Ex x * Ey y) * ((Φ (x, y, z) : ℂ) * Ez z) := by
        funext z; rw [hE_split]; ring
      rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hslice : ContDiff ℝ 2 (fun z ↦ Φ (x, y, z)) :=
        hΦ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      have hsub_z : Lz / 2 - (-Lz / 2) = Lz := by ring
      have hibp := intervalIntegral_deriv2_mul_cexp_eq (a := -Lz / 2) (b := Lz / 2) (κ := k.2.2)
        (n := nz) hslice (fun z ↦ by rw [hsub_z]; exact hPerZ x y z) (by rw [hsub_z]; exact hkz)
      change (Ex x * Ey y) * (∫ z in (-Lz / 2)..(Lz / 2),
          ((deriv (deriv (fun z' ↦ Φ (x, y, z'))) z : ℝ) : ℂ) * Ez z) = _
      rw [hibp]
      ring
    simp_rw [hinner, intervalIntegral.integral_const_mul]
    rw [boxFourierCoeff_def]
  have hIy :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
          (Φyy (x, y, z) : ℂ) * E (x, y, z)) =
        -((k.2.1 ^ 2 : ℝ) : ℂ) * boxFourierCoeff Lx Ly Lz k Φ := by
    have hswap1 : ∀ x : ℝ,
        (∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), (Φyy (x, y, z) : ℂ) * E (x, y, z)) =
          ∫ z in (-Lz / 2)..(Lz / 2), ∫ y in (0 : ℝ)..Ly, (Φyy (x, y, z) : ℂ) * E (x, y, z) :=
      fun x ↦ intervalIntegral_swap_of_continuous hLy.le hLz_le
        (hcont_yyE.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
    have hinner : ∀ x z : ℝ,
        (∫ y in (0 : ℝ)..Ly, (Φyy (x, y, z) : ℂ) * E (x, y, z)) =
          -((k.2.1 ^ 2 : ℝ) : ℂ) * (∫ y in (0 : ℝ)..Ly, (Φ (x, y, z) : ℂ) * E (x, y, z)) := by
      intro x z
      have h1 : (fun y ↦ (Φyy (x, y, z) : ℂ) * E (x, y, z)) =
          fun y ↦ (Ex x * Ez z) * ((Φyy (x, y, z) : ℂ) * Ey y) := by
        funext y; rw [hE_split]; ring
      have h2 : (fun y ↦ (Φ (x, y, z) : ℂ) * E (x, y, z)) =
          fun y ↦ (Ex x * Ez z) * ((Φ (x, y, z) : ℂ) * Ey y) := by
        funext y; rw [hE_split]; ring
      rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hslice : ContDiff ℝ 2 (fun y ↦ Φ (x, y, z)) :=
        hΦ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
      have hibp := intervalIntegral_deriv2_mul_cexp_eq (a := 0) (b := Ly) (κ := k.2.1)
        (n := ny) hslice (fun y ↦ by rw [sub_zero]; exact hPerY x y z) (by rw [sub_zero]; exact hky)
      change (Ex x * Ez z) * (∫ y in (0 : ℝ)..Ly,
          ((deriv (deriv (fun y' ↦ Φ (x, y', z))) y : ℝ) : ℂ) * Ey y) = _
      rw [hibp]
      ring
    have hswap2 : ∀ x : ℝ,
        (∫ z in (-Lz / 2)..(Lz / 2), ∫ y in (0 : ℝ)..Ly, (Φ (x, y, z) : ℂ) * E (x, y, z)) =
          ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), (Φ (x, y, z) : ℂ) * E (x, y, z) :=
      fun x ↦ (intervalIntegral_swap_of_continuous hLy.le hLz_le
        (hcont_ΦE.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))).symm
    simp_rw [hswap1, hinner, intervalIntegral.integral_const_mul, hswap2]
    rw [boxFourierCoeff_def]
  have hIx :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
          (Φxx (x, y, z) : ℂ) * E (x, y, z)) =
        -((k.1 ^ 2 : ℝ) : ℂ) * boxFourierCoeff Lx Ly Lz k Φ := by
    have hcont_xx_xy : Continuous
        (fun q : ℝ × ℝ ↦ ∫ z in (-Lz / 2)..(Lz / 2), (Φxx (q.1, q.2, z) : ℂ) * E (q.1, q.2, z)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : ℝ × ℝ) z ↦ (Φxx (q.1, q.2, z) : ℂ) * E (q.1, q.2, z))
        (hcont_xxE.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))) _ _
    have hcont_Φ_xy : Continuous
        (fun q : ℝ × ℝ ↦ ∫ z in (-Lz / 2)..(Lz / 2), (Φ (q.1, q.2, z) : ℂ) * E (q.1, q.2, z)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : ℝ × ℝ) z ↦ (Φ (q.1, q.2, z) : ℂ) * E (q.1, q.2, z))
        (hcont_ΦE.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))) _ _
    rw [intervalIntegral_swap_of_continuous hLx.le hLy.le hcont_xx_xy]
    have hswap_xz : ∀ y : ℝ,
        (∫ x in (0 : ℝ)..Lx, ∫ z in (-Lz / 2)..(Lz / 2), (Φxx (x, y, z) : ℂ) * E (x, y, z)) =
          ∫ z in (-Lz / 2)..(Lz / 2), ∫ x in (0 : ℝ)..Lx, (Φxx (x, y, z) : ℂ) * E (x, y, z) :=
      fun y ↦ intervalIntegral_swap_of_continuous hLx.le hLz_le
        (hcont_xxE.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    have hinner : ∀ y z : ℝ,
        (∫ x in (0 : ℝ)..Lx, (Φxx (x, y, z) : ℂ) * E (x, y, z)) =
          -((k.1 ^ 2 : ℝ) : ℂ) * (∫ x in (0 : ℝ)..Lx, (Φ (x, y, z) : ℂ) * E (x, y, z)) := by
      intro y z
      have h1 : (fun x ↦ (Φxx (x, y, z) : ℂ) * E (x, y, z)) =
          fun x ↦ (Ey y * Ez z) * ((Φxx (x, y, z) : ℂ) * Ex x) := by
        funext x; rw [hE_split]; ring
      have h2 : (fun x ↦ (Φ (x, y, z) : ℂ) * E (x, y, z)) =
          fun x ↦ (Ey y * Ez z) * ((Φ (x, y, z) : ℂ) * Ex x) := by
        funext x; rw [hE_split]; ring
      rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hslice : ContDiff ℝ 2 (fun x ↦ Φ (x, y, z)) :=
        hΦ.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
      have hibp := intervalIntegral_deriv2_mul_cexp_eq (a := 0) (b := Lx) (κ := k.1)
        (n := nx) hslice (fun x ↦ by rw [sub_zero]; exact hPerX x y z) (by rw [sub_zero]; exact hkx)
      change (Ey y * Ez z) * (∫ x in (0 : ℝ)..Lx,
          ((deriv (deriv (fun x' ↦ Φ (x', y, z))) x : ℝ) : ℂ) * Ex x) = _
      rw [hibp]
      ring
    have hswap_zx : ∀ y : ℝ,
        (∫ z in (-Lz / 2)..(Lz / 2), ∫ x in (0 : ℝ)..Lx, (Φ (x, y, z) : ℂ) * E (x, y, z)) =
          ∫ x in (0 : ℝ)..Lx, ∫ z in (-Lz / 2)..(Lz / 2), (Φ (x, y, z) : ℂ) * E (x, y, z) :=
      fun y ↦ (intervalIntegral_swap_of_continuous hLx.le hLz_le
        (hcont_ΦE.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))).symm
    simp_rw [hswap_xz, hinner, intervalIntegral.integral_const_mul, hswap_zx]
    rw [← intervalIntegral_swap_of_continuous hLx.le hLy.le hcont_Φ_xy, boxFourierCoeff_def]
  rw [hsplit, hIx, hIy, hIz]
  push_cast
  ring

/-- Spectral Poisson equation in Fourier space: for a `C²`, `(L_x, L_y, L_z)`-periodic potential
`Φ` solving `ΔΦ = 4 π G ρ` and any nonzero commensurate wave-vector `k ≠ 0`,
`Φ̂(k) = -4 π G ρ̂(k) / ‖k‖²` (`aa57659-25.tex`, Sect. 1, Eqs. (1)–(2)). -/
theorem poisson_spectral_eq {G Lx Ly Lz : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    {k : ℝ × ℝ × ℝ} {nx ny nz : ℤ}
    (hkx : k.1 * Lx = 2 * π * nx) (hky : k.2.1 * Ly = 2 * π * ny)
    (hkz : k.2.2 * Lz = 2 * π * nz) (hk : k ≠ (0, 0, 0))
    {Φ ρ : ℝ × ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hPer : IsPeriodicXYZ Lx Ly Lz Φ)
    (hPois : ∀ p : ℝ × ℝ × ℝ, laplacian3D Φ p = 4 * π * G * ρ p) :
    boxFourierCoeff Lx Ly Lz k Φ =
      -((4 * π * G : ℝ) : ℂ) * boxFourierCoeff Lx Ly Lz k ρ /
        ((k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2 : ℝ) : ℂ) := by
  have hsym := boxFourierCoeff_laplacian3D hLx hLy hLz hkx hky hkz hΦ hPer
  have hrhs : boxFourierCoeff Lx Ly Lz k (laplacian3D Φ) =
      ((4 * π * G : ℝ) : ℂ) * boxFourierCoeff Lx Ly Lz k ρ := by
    rw [boxFourierCoeff_def, boxFourierCoeff_def]
    simp_rw [hPois]
    have hmul : ∀ x y z : ℝ,
        ((4 * π * G * ρ (x, y, z) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((k.1 * x + k.2.1 * y + k.2.2 * z : ℝ) : ℂ)) =
          ((4 * π * G : ℝ) : ℂ) *
            ((ρ (x, y, z) : ℂ) *
              Complex.exp (Complex.I * ((k.1 * x + k.2.1 * y + k.2.2 * z : ℝ) : ℂ))) := by
      intro x y z
      push_cast
      ring
    simp_rw [hmul, intervalIntegral.integral_const_mul]
  have hk2_ne : (k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2 : ℝ) ≠ 0 := by
    intro h0
    apply hk
    have h1 : k.1 = 0 := by nlinarith [sq_nonneg k.1, sq_nonneg k.2.1, sq_nonneg k.2.2]
    have h2 : k.2.1 = 0 := by nlinarith [sq_nonneg k.1, sq_nonneg k.2.1, sq_nonneg k.2.2]
    have h3 : k.2.2 = 0 := by nlinarith [sq_nonneg k.1, sq_nonneg k.2.1, sq_nonneg k.2.2]
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hk2_neC : ((k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hk2_ne
  have heq : -((k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2 : ℝ) : ℂ) * boxFourierCoeff Lx Ly Lz k Φ =
      ((4 * π * G : ℝ) : ℂ) * boxFourierCoeff Lx Ly Lz k ρ :=
    hsym.symm.trans hrhs
  apply eq_div_of_mul_eq hk2_neC
  linear_combination -heq

/-! ### Section 2.1: Shearing-Box Mapping to Fully Periodic Points -/

/-- The azimuthal shear offset `Δy₀(t)` is nonnegative whenever `0 < L_y`
(`aa57659-25.tex`, Sect. 2.1, Eq. (3)). -/
theorem shearOffset_nonneg (Ω Lx : ℝ) {Ly : ℝ} (hLy : 0 < Ly) (t : ℝ) :
    0 ≤ shearOffset Ω Lx Ly t := by
  rw [shearOffset_def]
  exact mul_nonneg (Int.fract_nonneg _) hLy.le

/-- The azimuthal shear offset `Δy₀(t)` lies strictly below `L_y` whenever `0 < L_y`
(`aa57659-25.tex`, Sect. 2.1, Eq. (3)). -/
theorem shearOffset_lt (Ω Lx : ℝ) {Ly : ℝ} (hLy : 0 < Ly) (t : ℝ) :
    shearOffset Ω Lx Ly t < Ly := by
  rw [shearOffset_def]
  calc
    Int.fract ((3 / 2 * Ω * Lx * t) / Ly) * Ly < 1 * Ly :=
      mul_lt_mul_of_pos_right (Int.fract_lt_one _) hLy
    _ = Ly := one_mul Ly

/-- The azimuthal shear offset `Δy₀(t)` is periodic in time with period `2 L_y / (3 Ω L_x)`
(`aa57659-25.tex`, Sect. 2.1, Eq. (3)). -/
theorem shearOffset_periodic {Ω Lx : ℝ} (hΩ : Ω ≠ 0) (hLx : Lx ≠ 0) (Ly t : ℝ) :
    shearOffset Ω Lx Ly (t + (2 * Ly) / (3 * Ω * Lx)) = shearOffset Ω Lx Ly t := by
  by_cases hLy : Ly = 0
  · simp [shearOffset_def, hLy]
  · rw [shearOffset_def, shearOffset_def]
    have harg : (3 / 2 * Ω * Lx * (t + (2 * Ly) / (3 * Ω * Lx))) / Ly =
        (3 / 2 * Ω * Lx * t) / Ly + 1 := by
      field_simp [hΩ, hLx, hLy]
    rw [harg, Int.fract_add_one]

/-- `unshearedWaveVector` is left-inverse to `shearedWaveVector` (`aa57659-25.tex`, Sect. 2.1,
Eq. (3)). -/
@[simp]
theorem unshearedWaveVector_shearedWaveVector (Δy0 Lx : ℝ) (K : ℝ × ℝ × ℝ) :
    unshearedWaveVector Δy0 Lx (shearedWaveVector Δy0 Lx K) = K := by
  rw [unshearedWaveVector_def, shearedWaveVector_def]
  ext <;> ring

/-- `shearedWaveVector` is left-inverse to `unshearedWaveVector` (`aa57659-25.tex`, Sect. 2.1,
Eq. (3)). -/
@[simp]
theorem shearedWaveVector_unshearedWaveVector (Δy0 Lx : ℝ) (k : ℝ × ℝ × ℝ) :
    shearedWaveVector Δy0 Lx (unshearedWaveVector Δy0 Lx k) = k := by
  rw [shearedWaveVector_def, unshearedWaveVector_def]
  ext <;> ring

/-- `toPeriodicCoords` is left-inverse to `fromPeriodicCoords` (`aa57659-25.tex`, Sect. 2.1). -/
@[simp]
theorem toPeriodicCoords_fromPeriodicCoords (Δy0 Lx : ℝ) (p' : ℝ × ℝ × ℝ) :
    toPeriodicCoords Δy0 Lx (fromPeriodicCoords Δy0 Lx p') = p' := by
  rw [toPeriodicCoords_def, fromPeriodicCoords_def]
  ext <;> ring

/-- `fromPeriodicCoords` is left-inverse to `toPeriodicCoords` (`aa57659-25.tex`, Sect. 2.1). -/
@[simp]
theorem fromPeriodicCoords_toPeriodicCoords (Δy0 Lx : ℝ) (p : ℝ × ℝ × ℝ) :
    fromPeriodicCoords Δy0 Lx (toPeriodicCoords Δy0 Lx p) = p := by
  rw [fromPeriodicCoords_def, toPeriodicCoords_def]
  ext <;> ring

/-- Fourier phase invariance `k(t) · r = K · r'` under `r' = toPeriodicCoords Δy0 Lx r` and
`k = shearedWaveVector Δy0 Lx K` (`aa57659-25.tex`, Sect. 2.1, Eq. (3)). -/
theorem waveVector_phase_invariant (Δy0 Lx : ℝ) (K p : ℝ × ℝ × ℝ) :
    let k := shearedWaveVector Δy0 Lx K
    k.1 * p.1 + k.2.1 * p.2.1 + k.2.2 * p.2.2 =
      K.1 * (toPeriodicCoords Δy0 Lx p).1 +
        K.2.1 * (toPeriodicCoords Δy0 Lx p).2.1 +
        K.2.2 * (toPeriodicCoords Δy0 Lx p).2.2 := by
  dsimp only
  rw [shearedWaveVector_def, toPeriodicCoords_def]
  dsimp
  ring

/-- Equivalent Fourier phase invariance `k(t) · r = K · r'` written in periodic-frame coordinates
`r = fromPeriodicCoords Δy0 Lx r'` (`aa57659-25.tex`, Sect. 2.1, Eq. (3)). -/
theorem waveVector_phase_invariant_fromPeriodic (Δy0 Lx : ℝ) (K p' : ℝ × ℝ × ℝ) :
    let k := shearedWaveVector Δy0 Lx K
    k.1 * (fromPeriodicCoords Δy0 Lx p').1 +
        k.2.1 * (fromPeriodicCoords Δy0 Lx p').2.1 +
        k.2.2 * (fromPeriodicCoords Δy0 Lx p').2.2 =
      K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * p'.2.2 := by
  dsimp only
  rw [shearedWaveVector_def, fromPeriodicCoords_def]
  dsimp
  ring

/-- Lower bound `K_x ≤ k_x(t)` on the sheared radial wavenumber for `0 ≤ K_y`
(`aa57659-25.tex`, Sect. 2.1, Eq. (3)). -/
theorem le_shearedWaveVector_kx (Ω t : ℝ) {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {K : ℝ × ℝ × ℝ} (hKy : 0 ≤ K.2.1) :
    K.1 ≤ (shearedWaveVector (shearOffset Ω Lx Ly t) Lx K).1 := by
  rw [shearedWaveVector_def]
  dsimp
  have h0 : 0 ≤ shearOffset Ω Lx Ly t / Lx :=
    div_nonneg (shearOffset_nonneg Ω Lx hLy t) hLx.le
  linarith [mul_nonneg h0 hKy]

/-- Non-strict upper bound `k_x(t) ≤ K_x + (L_y / L_x) K_y` on the sheared radial wavenumber for
`0 ≤ K_y` (`aa57659-25.tex`, Sect. 2.1, Eq. (3)). -/
theorem shearedWaveVector_kx_le (Ω t : ℝ) {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {K : ℝ × ℝ × ℝ} (hKy : 0 ≤ K.2.1) :
    (shearedWaveVector (shearOffset Ω Lx Ly t) Lx K).1 ≤ K.1 + (Ly / Lx) * K.2.1 := by
  rw [shearedWaveVector_def]
  dsimp
  have hdiv : shearOffset Ω Lx Ly t / Lx ≤ Ly / Lx :=
    div_le_div_of_nonneg_right (shearOffset_lt Ω Lx hLy t).le hLx.le
  linarith [mul_le_mul_of_nonneg_right hdiv hKy]

/-- Strict upper bound `k_x(t) < K_x + (L_y / L_x) K_y` on the sheared radial wavenumber for
`0 < K_y` (`aa57659-25.tex`, Sect. 2.1, Eq. (3)). -/
theorem shearedWaveVector_kx_lt (Ω t : ℝ) {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {K : ℝ × ℝ × ℝ} (hKy : 0 < K.2.1) :
    (shearedWaveVector (shearOffset Ω Lx Ly t) Lx K).1 < K.1 + (Ly / Lx) * K.2.1 := by
  rw [shearedWaveVector_def]
  dsimp
  have hdiv : shearOffset Ω Lx Ly t / Lx < Ly / Lx :=
    div_lt_div_of_pos_right (shearOffset_lt Ω Lx hLy t) hLx
  linarith [mul_lt_mul_of_pos_right hdiv hKy]

/-- Cuboid bounds `K_x ≤ k_x(t) < K_x + (L_y / L_x) K_y` for the time-dependent sheared radial
wavenumber when `0 < K_y` (`aa57659-25.tex`, Sect. 2.1, Eq. (3)). -/
theorem shearedWaveVector_kx_bounds (Ω t : ℝ) {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {K : ℝ × ℝ × ℝ} (hKy : 0 < K.2.1) :
    K.1 ≤ (shearedWaveVector (shearOffset Ω Lx Ly t) Lx K).1 ∧
      (shearedWaveVector (shearOffset Ω Lx Ly t) Lx K).1 < K.1 + (Ly / Lx) * K.2.1 :=
  ⟨le_shearedWaveVector_kx Ω t hLx hLy hKy.le, shearedWaveVector_kx_lt Ω t hLx hLy hKy⟩

/-- Pulling back a `Δy₀`-shear-periodic and `L_y`-azimuthally-periodic field along
`fromPeriodicCoords Δy0 Lx` yields a strictly `(L_x, L_y)`-periodic field in `(x', y')`
(`aa57659-25.tex`, Sect. 2.1). -/
theorem isPeriodicXY_comp_fromPeriodicCoords (Δy0 : ℝ) {Lx : ℝ} (hLx : Lx ≠ 0) (Ly : ℝ)
    {Φ : ℝ × ℝ × ℝ → ℝ} (hShear : IsShearPeriodicX Lx Δy0 Φ)
    (hPerY : ∀ x y z : ℝ, Φ (x, y + Ly, z) = Φ (x, y, z)) :
    IsPeriodicXY Lx Ly (fun p' ↦ Φ (fromPeriodicCoords Δy0 Lx p')) := by
  rw [isPeriodicXY_iff]
  rw [isShearPeriodicX_iff] at hShear
  refine ⟨fun x' y' z' ↦ ?_, fun x' y' z' ↦ ?_⟩
  · simp only [fromPeriodicCoords_apply]
    have hy : y' - (Δy0 / Lx) * (x' + Lx) = (y' - (Δy0 / Lx) * x') - Δy0 := by
      field_simp [hLx]
      ring
    rw [hy, hShear x' ((y' - (Δy0 / Lx) * x') - Δy0) z']
    ring_nf
  · simp only [fromPeriodicCoords_apply]
    have hy : y' + Ly - (Δy0 / Lx) * x' = (y' - (Δy0 / Lx) * x') + Ly := by ring
    rw [hy, hPerY]

/-- Conversely, pulling back a strictly `(L_x, L_y)`-periodic field along `toPeriodicCoords Δy0 Lx`
yields a `Δy₀`-shear-periodic field (`aa57659-25.tex`, Sect. 2.1). -/
theorem isShearPeriodicX_comp_toPeriodicCoords (Δy0 : ℝ) {Lx : ℝ} (hLx : Lx ≠ 0) (Ly : ℝ)
    {Φtilde : ℝ × ℝ × ℝ → ℝ} (hPer : IsPeriodicXY Lx Ly Φtilde) :
    IsShearPeriodicX Lx Δy0 (fun p ↦ Φtilde (toPeriodicCoords Δy0 Lx p)) := by
  rw [isShearPeriodicX_iff]
  rw [isPeriodicXY_iff] at hPer
  intro x y z
  simp only [toPeriodicCoords_apply]
  have hy : y + (Δy0 / Lx) * (x + Lx) = (y + Δy0) + (Δy0 / Lx) * x := by
    field_simp [hLx]
    ring
  rw [hy, hPer.1]

private theorem hasDerivAt_comp_toPeriodicCoords_x (s : ℝ) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : Differentiable ℝ f) (x y z : ℝ) :
    HasDerivAt (fun x' ↦ f (x', y + s * x', z)) (shearedDerivX s f (x, y + s * x, z)) x := by
  let q : ℝ × ℝ × ℝ := (x, y + s * x, z)
  have hγ : HasDerivAt (fun x' : ℝ ↦ (x', y + s * x', z)) (1, s, 0) x := by
    have hy : HasDerivAt (fun x' : ℝ ↦ y + s * x') s x := by
      simpa using ((hasDerivAt_id x).const_mul s).const_add y
    exact (hasDerivAt_id x).prodMk (hy.prodMk (hasDerivAt_const x z))
  have hcomp : HasDerivAt (fun x' ↦ f (x', y + s * x', z)) (fderiv ℝ f q (1, s, 0)) x :=
    (hf q).hasFDerivAt.comp_hasDerivAt x hγ
  have hvec : (1, s, 0) = ((1, 0, 0) : ℝ × ℝ × ℝ) + s • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  have hval : fderiv ℝ f q (1, s, 0) = shearedDerivX s f q := by
    rw [hvec, map_add, map_smul, smul_eq_mul, shearedDerivX_def,
      partialX_eq_fderiv hf q, partialY_eq_fderiv hf q]
  simpa [q, hval] using hcomp

/-- General `C²` chain rule for the shearing-box coordinate transformation: pulling back a `C²`
periodic-frame field `Φ̃` along `toPeriodicCoords Δy0 Lx` transforms the Cartesian 3D Laplacian
into the sheared Laplacian `shearedLaplacian3D (Δy₀ / L_x)` (`aa57659-25.tex`, Sect. 2.1,
Eq. (3)). -/
theorem laplacian3D_comp_toPeriodicCoords (Δy0 Lx : ℝ) {Φtilde : ℝ × ℝ × ℝ → ℝ}
    (hΦtilde : ContDiff ℝ 2 Φtilde) (p : ℝ × ℝ × ℝ) :
    laplacian3D (fun q ↦ Φtilde (toPeriodicCoords Δy0 Lx q)) p =
      shearedLaplacian3D (Δy0 / Lx) Φtilde (toPeriodicCoords Δy0 Lx p) := by
  let s : ℝ := Δy0 / Lx
  have hdiff : Differentiable ℝ Φtilde := hΦtilde.differentiable (by decide)
  have hsd_diff : Differentiable ℝ (shearedDerivX s Φtilde) := by
    have heq : shearedDerivX s Φtilde =
        fun q ↦ fderiv ℝ Φtilde q (1, 0, 0) + s * fderiv ℝ Φtilde q (0, 1, 0) := by
      funext q
      rw [shearedDerivX_def, partialX_eq_fderiv hdiff q, partialY_eq_fderiv hdiff q]
    rw [heq]
    exact ((contDiff_fderiv_apply hΦtilde (1, 0, 0)).differentiable one_ne_zero).add
      (((contDiff_fderiv_apply hΦtilde (0, 1, 0)).differentiable one_ne_zero).const_mul s)
  have hx1 : (fun x ↦ deriv (fun x' ↦ Φtilde (toPeriodicCoords Δy0 Lx (x', p.2.1, p.2.2))) x) =
      fun x ↦ shearedDerivX s Φtilde (x, p.2.1 + s * x, p.2.2) := by
    funext x
    simp only [toPeriodicCoords_def]
    exact (hasDerivAt_comp_toPeriodicCoords_x s hdiff x p.2.1 p.2.2).deriv
  have hx2 :
      deriv (fun x ↦ deriv (fun x' ↦ Φtilde (toPeriodicCoords Δy0 Lx (x', p.2.1, p.2.2))) x) p.1 =
        shearedDerivX s (shearedDerivX s Φtilde) (p.1, p.2.1 + s * p.1, p.2.2) := by
    rw [hx1]
    exact (hasDerivAt_comp_toPeriodicCoords_x s hsd_diff p.1 p.2.1 p.2.2).deriv
  have hy1 : (fun y ↦ deriv (fun y' ↦ Φtilde (toPeriodicCoords Δy0 Lx (p.1, y', p.2.2))) y) =
      fun y ↦ deriv (fun y' ↦ Φtilde (p.1, y', p.2.2)) (y + s * p.1) := by
    funext y
    simp only [toPeriodicCoords_def]
    exact deriv_comp_add_const (fun y' ↦ Φtilde (p.1, y', p.2.2)) (s * p.1) y
  have hy2 :
      deriv (fun y ↦ deriv (fun y' ↦ Φtilde (toPeriodicCoords Δy0 Lx (p.1, y', p.2.2))) y) p.2.1 =
        deriv (fun y ↦ deriv (fun y' ↦ Φtilde (p.1, y', p.2.2)) y) (p.2.1 + s * p.1) := by
    rw [hy1]
    exact deriv_comp_add_const (fun y ↦ deriv (fun y' ↦ Φtilde (p.1, y', p.2.2)) y) (s * p.1) p.2.1
  rw [laplacian3D_def, shearedLaplacian3D_def, toPeriodicCoords_def]
  dsimp only
  rw [hx2, hy2]
  simp only [toPeriodicCoords_apply, s]

/-- Auxiliary plane-wave action of `shearedLaplacian3D` on `q ↦ g (K_x x' + K_y y' + K_z z')` for
a twice differentiable scalar profile `g`. -/
private theorem shearedLaplacian3D_planeWave (s : ℝ) (K : ℝ × ℝ × ℝ) {g g' g'' : ℝ → ℝ}
    (hg : ∀ u : ℝ, HasDerivAt g (g' u) u) (hg' : ∀ u : ℝ, HasDerivAt g' (g'' u) u)
    (p' : ℝ × ℝ × ℝ) :
    shearedLaplacian3D s
        (fun q ↦ g (K.1 * q.1 + K.2.1 * q.2.1 + K.2.2 * q.2.2)) p' =
      ((K.1 + s * K.2.1) ^ 2 + K.2.1 ^ 2 + K.2.2 ^ 2) *
        g'' (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * p'.2.2) := by
  have hx : ∀ x y z : ℝ,
      HasDerivAt (fun x' ↦ g (K.1 * x' + K.2.1 * y + K.2.2 * z))
        (K.1 * g' (K.1 * x + K.2.1 * y + K.2.2 * z)) x := by
    intro x y z
    have hlin : HasDerivAt (fun x' ↦ K.1 * x' + K.2.1 * y + K.2.2 * z) K.1 x := by
      simpa using (((hasDerivAt_id x).const_mul K.1).add_const (K.2.1 * y)).add_const (K.2.2 * z)
    simpa [Function.comp_def, mul_comm] using (hg (K.1 * x + K.2.1 * y + K.2.2 * z)).comp x hlin
  have hy : ∀ x y z : ℝ,
      HasDerivAt (fun y' ↦ g (K.1 * x + K.2.1 * y' + K.2.2 * z))
        (K.2.1 * g' (K.1 * x + K.2.1 * y + K.2.2 * z)) y := by
    intro x y z
    have hlin : HasDerivAt (fun y' ↦ K.1 * x + K.2.1 * y' + K.2.2 * z) K.2.1 y := by
      simpa using (((hasDerivAt_id y).const_mul K.2.1).const_add (K.1 * x)).add_const (K.2.2 * z)
    simpa [Function.comp_def, mul_comm] using (hg (K.1 * x + K.2.1 * y + K.2.2 * z)).comp y hlin
  have hz : ∀ x y z : ℝ,
      HasDerivAt (fun z' ↦ g (K.1 * x + K.2.1 * y + K.2.2 * z'))
        (K.2.2 * g' (K.1 * x + K.2.1 * y + K.2.2 * z)) z := by
    intro x y z
    have hlin : HasDerivAt (fun z' ↦ K.1 * x + K.2.1 * y + K.2.2 * z') K.2.2 z := by
      simpa using ((hasDerivAt_id z).const_mul K.2.2).const_add (K.1 * x + K.2.1 * y)
    simpa [Function.comp_def, mul_comm] using (hg (K.1 * x + K.2.1 * y + K.2.2 * z)).comp z hlin
  have hsd : ∀ q : ℝ × ℝ × ℝ,
      shearedDerivX s (fun r ↦ g (K.1 * r.1 + K.2.1 * r.2.1 + K.2.2 * r.2.2)) q =
        (K.1 + s * K.2.1) * g' (K.1 * q.1 + K.2.1 * q.2.1 + K.2.2 * q.2.2) := by
    intro q
    rw [shearedDerivX_def, (hx q.1 q.2.1 q.2.2).deriv, (hy q.1 q.2.1 q.2.2).deriv]
    ring
  have hsd_x : HasDerivAt
      (fun x' ↦ shearedDerivX s
        (fun r ↦ g (K.1 * r.1 + K.2.1 * r.2.1 + K.2.2 * r.2.2)) (x', p'.2.1, p'.2.2))
      ((K.1 + s * K.2.1) * (K.1 * g'' (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * p'.2.2))) p'.1 := by
    simp_rw [hsd]
    have hlin : HasDerivAt (fun x' ↦ K.1 * x' + K.2.1 * p'.2.1 + K.2.2 * p'.2.2) K.1 p'.1 := by
      simpa using (((hasDerivAt_id p'.1).const_mul K.1).add_const (K.2.1 * p'.2.1)).add_const
        (K.2.2 * p'.2.2)
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      ((hg' (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * p'.2.2)).comp p'.1 hlin).const_mul
        (K.1 + s * K.2.1)
  have hsd_y : HasDerivAt
      (fun y' ↦ shearedDerivX s
        (fun r ↦ g (K.1 * r.1 + K.2.1 * r.2.1 + K.2.2 * r.2.2)) (p'.1, y', p'.2.2))
      ((K.1 + s * K.2.1) * (K.2.1 * g'' (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * p'.2.2)))
      p'.2.1 := by
    simp_rw [hsd]
    have hlin : HasDerivAt (fun y' ↦ K.1 * p'.1 + K.2.1 * y' + K.2.2 * p'.2.2) K.2.1 p'.2.1 := by
      simpa using (((hasDerivAt_id p'.2.1).const_mul K.2.1).const_add (K.1 * p'.1)).add_const
        (K.2.2 * p'.2.2)
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      ((hg' (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * p'.2.2)).comp p'.2.1 hlin).const_mul
        (K.1 + s * K.2.1)
  have hy2 : HasDerivAt
      (fun y ↦ deriv (fun y' ↦ g (K.1 * p'.1 + K.2.1 * y' + K.2.2 * p'.2.2)) y)
      (K.2.1 * (K.2.1 * g'' (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * p'.2.2))) p'.2.1 := by
    have hfun : (fun y ↦ deriv (fun y' ↦ g (K.1 * p'.1 + K.2.1 * y' + K.2.2 * p'.2.2)) y) =
        fun y ↦ K.2.1 * g' (K.1 * p'.1 + K.2.1 * y + K.2.2 * p'.2.2) := by
      funext y
      exact (hy p'.1 y p'.2.2).deriv
    rw [hfun]
    have hlin : HasDerivAt (fun y ↦ K.1 * p'.1 + K.2.1 * y + K.2.2 * p'.2.2) K.2.1 p'.2.1 := by
      simpa using (((hasDerivAt_id p'.2.1).const_mul K.2.1).const_add (K.1 * p'.1)).add_const
        (K.2.2 * p'.2.2)
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      ((hg' (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * p'.2.2)).comp p'.2.1 hlin).const_mul K.2.1
  have hz2 : HasDerivAt
      (fun z ↦ deriv (fun z' ↦ g (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * z')) z)
      (K.2.2 * (K.2.2 * g'' (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * p'.2.2))) p'.2.2 := by
    have hfun : (fun z ↦ deriv (fun z' ↦ g (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * z')) z) =
        fun z ↦ K.2.2 * g' (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * z) := by
      funext z
      exact (hz p'.1 p'.2.1 z).deriv
    rw [hfun]
    have hlin : HasDerivAt (fun z ↦ K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * z) K.2.2 p'.2.2 := by
      simpa using ((hasDerivAt_id p'.2.2).const_mul K.2.2).const_add (K.1 * p'.1 + K.2.1 * p'.2.1)
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      ((hg' (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * p'.2.2)).comp p'.2.2 hlin).const_mul K.2.2
  rw [shearedLaplacian3D_def, shearedDerivX_def, hsd_x.deriv, hsd_y.deriv, hy2.deriv, hz2.deriv]
  ring

/-- Eigenvalue identity for the sheared Laplacian on periodic-frame cosine plane waves
`cos(K_x x' + K_y y' + K_z z')`:
`((∂_{x'} + (Δy₀/L_x) ∂_{y'})² + ∂_{y'}² + ∂_{z'}²) ψ = -(k_x² + k_y² + k_z²) ψ`
where `k = shearedWaveVector Δy0 Lx K` (`aa57659-25.tex`, Sect. 2.1, Eq. (3)). -/
theorem shearedLaplacian3D_planeWave_cos (Δy0 Lx : ℝ) (K p' : ℝ × ℝ × ℝ) :
    let k := shearedWaveVector Δy0 Lx K
    shearedLaplacian3D (Δy0 / Lx)
        (fun q ↦ Real.cos (K.1 * q.1 + K.2.1 * q.2.1 + K.2.2 * q.2.2)) p' =
      -(k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2) *
        Real.cos (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * p'.2.2) := by
  intro k
  have hmain := shearedLaplacian3D_planeWave (Δy0 / Lx) K
    (fun u ↦ Real.hasDerivAt_cos u)
    (fun u ↦ (Real.hasDerivAt_sin u).neg) p'
  have hk : K.1 + (Δy0 / Lx) * K.2.1 = k.1 ∧ K.2.1 = k.2.1 ∧ K.2.2 = k.2.2 := by
    dsimp [k]
    rw [shearedWaveVector_def]
    exact ⟨rfl, rfl, rfl⟩
  rw [hmain, hk.1, hk.2.1, hk.2.2]
  ring

/-- Eigenvalue identity for the sheared Laplacian on periodic-frame sine plane waves
`sin(K_x x' + K_y y' + K_z z')` with `k = shearedWaveVector Δy0 Lx K`
(`aa57659-25.tex`, Sect. 2.1, Eq. (3)). -/
theorem shearedLaplacian3D_planeWave_sin (Δy0 Lx : ℝ) (K p' : ℝ × ℝ × ℝ) :
    let k := shearedWaveVector Δy0 Lx K
    shearedLaplacian3D (Δy0 / Lx)
        (fun q ↦ Real.sin (K.1 * q.1 + K.2.1 * q.2.1 + K.2.2 * q.2.2)) p' =
      -(k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2) *
        Real.sin (K.1 * p'.1 + K.2.1 * p'.2.1 + K.2.2 * p'.2.2) := by
  intro k
  have hmain := shearedLaplacian3D_planeWave (Δy0 / Lx) K
    (fun u ↦ Real.hasDerivAt_sin u)
    (fun u ↦ Real.hasDerivAt_cos u) p'
  have hk : K.1 + (Δy0 / Lx) * K.2.1 = k.1 ∧ K.2.1 = k.2.1 ∧ K.2.2 = k.2.2 := by
    dsimp [k]
    rw [shearedWaveVector_def]
    exact ⟨rfl, rfl, rfl⟩
  rw [hmain, hk.1, hk.2.1, hk.2.2]
  ring

/-- Physical-frame Cartesian Laplacian of a sheared cosine plane wave obtained by pulling back
`cos(K · r')` along `toPeriodicCoords Δy0 Lx`: its eigenvalue is `-‖k‖²` where
`k = shearedWaveVector Δy0 Lx K` (`aa57659-25.tex`, Sect. 2.1, Eq. (3)). -/
theorem laplacian3D_shearedPlaneWave_cos (Δy0 Lx : ℝ) (K p : ℝ × ℝ × ℝ) :
    let k := shearedWaveVector Δy0 Lx K
    laplacian3D
        (fun q ↦ Real.cos
          (K.1 * (toPeriodicCoords Δy0 Lx q).1 +
            K.2.1 * (toPeriodicCoords Δy0 Lx q).2.1 +
            K.2.2 * (toPeriodicCoords Δy0 Lx q).2.2)) p =
      -(k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2) *
        Real.cos (k.1 * p.1 + k.2.1 * p.2.1 + k.2.2 * p.2.2) := by
  intro k
  have hΦ : ContDiff ℝ 2
      (fun q : ℝ × ℝ × ℝ ↦ Real.cos (K.1 * q.1 + K.2.1 * q.2.1 + K.2.2 * q.2.2)) :=
    Real.contDiff_cos.comp
      (((contDiff_const.mul contDiff_fst).add
        (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).add
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
  rw [laplacian3D_comp_toPeriodicCoords Δy0 Lx hΦ p,
    shearedLaplacian3D_planeWave_cos Δy0 Lx K (toPeriodicCoords Δy0 Lx p),
    ← waveVector_phase_invariant Δy0 Lx K p]

/-- Any cosine plane wave with commensurate horizontal wavenumbers `(2π n_x / L_x, 2π n_y / L_y)`
is strictly `(L_x, L_y)`-periodic in the periodic frame (`aa57659-25.tex`, Sect. 2.1). -/
theorem isPeriodicXY_planeWave_cos {Lx Ly : ℝ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0)
    (nx ny : ℤ) (Kz : ℝ) :
    IsPeriodicXY Lx Ly
      (fun q ↦ Real.cos ((2 * π * nx / Lx) * q.1 + (2 * π * ny / Ly) * q.2.1 + Kz * q.2.2)) := by
  rw [isPeriodicXY_iff]
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have harg :
        (2 * π * nx / Lx) * (x + Lx) + (2 * π * ny / Ly) * y + Kz * z =
          ((2 * π * nx / Lx) * x + (2 * π * ny / Ly) * y + Kz * z) + nx * (2 * π) := by
      field_simp [hLx]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  · have harg :
        (2 * π * nx / Lx) * x + (2 * π * ny / Ly) * (y + Ly) + Kz * z =
          ((2 * π * nx / Lx) * x + (2 * π * ny / Ly) * y + Kz * z) + ny * (2 * π) := by
      field_simp [hLy]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]

/-- Non-degeneracy witness for the shearing-box periodicity hypotheses: for any `0 < L_x`,
`0 < L_y`, and `Δy₀`, there exists a smooth, non-constant, `Δy₀`-shear-periodic and
`L_y`-azimuthally-periodic field `Φ` (`aa57659-25.tex`, Sect. 2.1). -/
theorem exists_shearPeriodic_nondegenerate {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (Δy0 : ℝ) :
    ∃ Φ : ℝ × ℝ × ℝ → ℝ,
      ContDiff ℝ 2 Φ ∧
        IsShearPeriodicX Lx Δy0 Φ ∧
        (∀ x y z : ℝ, Φ (x, y + Ly, z) = Φ (x, y, z)) ∧
        Φ (0, 0, 0) ≠ Φ (0, Ly / 2, 0) := by
  let Φtilde : ℝ × ℝ × ℝ → ℝ := fun q ↦
    Real.cos ((2 * π * (0 : ℤ) / Lx) * q.1 + (2 * π * (1 : ℤ) / Ly) * q.2.1 + 0 * q.2.2)
  refine ⟨fun p ↦ Φtilde (toPeriodicCoords Δy0 Lx p), ?_, ?_, ?_, ?_⟩
  · have hlin : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦
        (2 * π * (0 : ℤ) / Lx) * p.1 +
          (2 * π * (1 : ℤ) / Ly) * (p.2.1 + (Δy0 / Lx) * p.1) + 0 * p.2.2) :=
      (((contDiff_const.mul contDiff_fst).add
        (contDiff_const.mul
          ((contDiff_fst.comp contDiff_snd).add (contDiff_const.mul contDiff_fst)))).add
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
    have hfun : (fun p : ℝ × ℝ × ℝ ↦ Φtilde (toPeriodicCoords Δy0 Lx p)) =
        fun p ↦ Real.cos
          ((2 * π * (0 : ℤ) / Lx) * p.1 +
            (2 * π * (1 : ℤ) / Ly) * (p.2.1 + (Δy0 / Lx) * p.1) + 0 * p.2.2) := by
      funext p
      simp only [Φtilde, toPeriodicCoords_def]
    rw [hfun]
    exact Real.contDiff_cos.comp hlin
  · exact isShearPeriodicX_comp_toPeriodicCoords Δy0 hLx.ne' Ly
      (isPeriodicXY_planeWave_cos hLx.ne' hLy.ne' 0 1 0)
  · intro x y z
    have hPerY := (isPeriodicXY_iff Lx Ly Φtilde).mp
      (isPeriodicXY_planeWave_cos hLx.ne' hLy.ne' 0 1 0) |>.2
    simp only [toPeriodicCoords_apply]
    have hy : y + Ly + (Δy0 / Lx) * x = (y + (Δy0 / Lx) * x) + Ly := by ring
    rw [hy, hPerY]
  · simp only [Φtilde, toPeriodicCoords_apply, Int.cast_zero, Int.cast_one, mul_zero, zero_div,
      zero_mul, zero_add, add_zero, mul_one]
    have harg : 2 * π / Ly * (Ly / 2) = π := by
      field_simp [hLy.ne']
    rw [harg, Real.cos_zero, Real.cos_pi]
    norm_num

/-! ### Section 2.2: Superposition Analytical-Spectral Hybrid Approach (SASHA) -/

/-- Differentiability and exact derivative `Φ₀'(z) = 4 π G ⟨ρ⟩ (z - z₀)` of the SASHA parabolic
background potential (`aa57659-25.tex`, Sect. 2.2, Eq. (5)). -/
theorem hasDerivAt_sashaBackgroundPotential (G ρMean z0 z : ℝ) :
    HasDerivAt (sashaBackgroundPotential G ρMean z0) (4 * π * G * ρMean * (z - z0)) z := by
  have hfn : sashaBackgroundPotential G ρMean z0 =
      fun ζ ↦ 4 * π * G * ρMean * ζ * (ζ / 2 - z0) := by
    funext ζ
    exact sashaBackgroundPotential_def G ρMean z0 ζ
  rw [hfn]
  have h1 : HasDerivAt (fun ζ : ℝ ↦ 4 * π * G * ρMean * ζ) (4 * π * G * ρMean) z := by
    simpa using (hasDerivAt_id z).const_mul (4 * π * G * ρMean)
  have h2 : HasDerivAt (fun ζ : ℝ ↦ ζ / 2 - z0) (1 / 2 : ℝ) z := by
    simpa using ((hasDerivAt_id z).div_const (2 : ℝ)).sub_const z0
  convert h1.mul h2 using 1
  ring

/-- First derivative `Φ₀'(z) = 4 π G ⟨ρ⟩ (z - z₀)` of the SASHA background potential
(`aa57659-25.tex`, Sect. 2.2, Eq. (5)). -/
theorem deriv_sashaBackgroundPotential (G ρMean z0 z : ℝ) :
    deriv (sashaBackgroundPotential G ρMean z0) z = 4 * π * G * ρMean * (z - z0) :=
  (hasDerivAt_sashaBackgroundPotential G ρMean z0 z).deriv

/-- Second derivative `Φ₀''(z) = 4 π G ⟨ρ⟩` of the SASHA background potential
(`aa57659-25.tex`, Sect. 2.2, Eq. (5)). -/
theorem deriv2_sashaBackgroundPotential (G ρMean z0 z : ℝ) :
    deriv2 (sashaBackgroundPotential G ρMean z0) z = 4 * π * G * ρMean := by
  rw [deriv2_apply]
  have hfun : deriv (sashaBackgroundPotential G ρMean z0) =
      fun ζ ↦ 4 * π * G * ρMean * (ζ - z0) := by
    funext ζ
    exact deriv_sashaBackgroundPotential G ρMean z0 ζ
  rw [hfun]
  have hd : HasDerivAt (fun ζ : ℝ ↦ 4 * π * G * ρMean * (ζ - z0)) (4 * π * G * ρMean) z := by
    simpa using ((hasDerivAt_id z).sub_const z0).const_mul (4 * π * G * ρMean)
  exact hd.deriv

/-- Three-dimensional Laplacian `Δ Φ₀ = 4 π G ⟨ρ⟩` of the vertically varying SASHA background
potential (`aa57659-25.tex`, Sect. 2.2, Eqs. (4)–(5)). -/
theorem laplacian3D_sashaBackgroundPotential (G ρMean z0 : ℝ) (p : ℝ × ℝ × ℝ) :
    laplacian3D (fun q ↦ sashaBackgroundPotential G ρMean z0 q.2.2) p =
      4 * π * G * ρMean := by
  rw [laplacian3D_def]
  have hx : deriv (fun x ↦ deriv (fun _ : ℝ ↦ sashaBackgroundPotential G ρMean z0 p.2.2) x) p.1 =
      0 := by
    simp [deriv_const]
  have hy : deriv (fun y ↦ deriv (fun _ : ℝ ↦ sashaBackgroundPotential G ρMean z0 p.2.2) y) p.2.1 =
      0 := by
    simp [deriv_const]
  have hz : deriv (fun z ↦ deriv (fun z' ↦ sashaBackgroundPotential G ρMean z0 z') z) p.2.2 =
      4 * π * G * ρMean := by
    simpa [deriv2_apply] using deriv2_sashaBackgroundPotential G ρMean z0 p.2.2
  rw [hx, hy, hz]
  ring

/-- The SASHA background potential has a critical point (zero vertical gravitational acceleration
`-∂_z Φ₀(z₀) = 0`) at the center of mass `z = z₀` (`aa57659-25.tex`, Sect. 2.2, Eq. (5)). -/
theorem sashaBackgroundPotential_vertex (G ρMean z0 : ℝ) :
    deriv (sashaBackgroundPotential G ρMean z0) z0 = 0 := by
  rw [deriv_sashaBackgroundPotential]
  ring

/-- Reflection symmetry `Φ₀(z₀ + ζ) = Φ₀(z₀ - ζ)` of the SASHA background potential around the
vertical center of mass `z₀` (`aa57659-25.tex`, Sect. 2.2, Eq. (5)). -/
theorem sashaBackgroundPotential_symm (G ρMean z0 ζ : ℝ) :
    sashaBackgroundPotential G ρMean z0 (z0 + ζ) =
      sashaBackgroundPotential G ρMean z0 (z0 - ζ) := by
  rw [sashaBackgroundPotential_def, sashaBackgroundPotential_def]
  ring

/-- Volume average of a constant function over a non-degenerate box `[0, L_x] × [0, L_y] ×
[-L_z/2, L_z/2]` (`aa57659-25.tex`, Sect. 2.2, Eq. (4)). -/
theorem boxMean_const {Lx Ly Lz : ℝ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0) (hLz : Lz ≠ 0) (c : ℝ) :
    boxMean Lx Ly Lz (fun _ ↦ c) = c := by
  rw [boxMean_def]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hz : Lz / 2 - -Lz / 2 = Lz := by ring
  have hy : Ly - 0 = Ly := sub_zero Ly
  have hx : Lx - 0 = Lx := sub_zero Lx
  rw [hz, hy, hx]
  field_simp [hLx, hLy, hLz]

/-- Linearity of `boxMean` under subtraction for continuous functions (`aa57659-25.tex`,
Sect. 2.2, Eqs. (4)–(6)). -/
theorem boxMean_sub (Lx Ly Lz : ℝ) {f g : ℝ × ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    boxMean Lx Ly Lz (fun p ↦ f p - g p) = boxMean Lx Ly Lz f - boxMean Lx Ly Lz g := by
  rw [boxMean_def, boxMean_def, boxMean_def]
  have hfz : ∀ x y : ℝ, IntervalIntegrable (fun z ↦ f (x, y, z)) volume (-Lz / 2) (Lz / 2) :=
    fun x y ↦
      (hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable
        _ _
  have hgz : ∀ x y : ℝ, IntervalIntegrable (fun z ↦ g (x, y, z)) volume (-Lz / 2) (Lz / 2) :=
    fun x y ↦
      (hg.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable
        _ _
  have hsub_z : ∀ x y : ℝ,
      (∫ z in (-Lz / 2)..(Lz / 2), (f (x, y, z) - g (x, y, z))) =
        (∫ z in (-Lz / 2)..(Lz / 2), f (x, y, z)) -
          (∫ z in (-Lz / 2)..(Lz / 2), g (x, y, z)) :=
    fun x y ↦ intervalIntegral.integral_sub (hfz x y) (hgz x y)
  simp_rw [hsub_z]
  have hcont_fy : ∀ x : ℝ, Continuous (fun y ↦ ∫ z in (-Lz / 2)..(Lz / 2), f (x, y, z)) := by
    intro x
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y z ↦ f (x, y, z))
      (hf.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) _ _
  have hcont_gy : ∀ x : ℝ, Continuous (fun y ↦ ∫ z in (-Lz / 2)..(Lz / 2), g (x, y, z)) := by
    intro x
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y z ↦ g (x, y, z))
      (hg.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) _ _
  have hsub_y : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..Ly,
        ((∫ z in (-Lz / 2)..(Lz / 2), f (x, y, z)) -
          (∫ z in (-Lz / 2)..(Lz / 2), g (x, y, z)))) =
        (∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), f (x, y, z)) -
          (∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), g (x, y, z)) :=
    fun x ↦ intervalIntegral.integral_sub
      ((hcont_fy x).intervalIntegrable _ _) ((hcont_gy x).intervalIntegrable _ _)
  simp_rw [hsub_y]
  have hcont_fx : Continuous
      (fun x ↦ ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), f (x, y, z)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ ∫ z in (-Lz / 2)..(Lz / 2), f (x, y, z)) ?_ _ _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) z ↦ f (q.1, q.2, z))
      (hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))) _ _
  have hcont_gx : Continuous
      (fun x ↦ ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), g (x, y, z)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ ∫ z in (-Lz / 2)..(Lz / 2), g (x, y, z)) ?_ _ _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) z ↦ g (q.1, q.2, z))
      (hg.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))) _ _
  rw [intervalIntegral.integral_sub (hcont_fx.intervalIntegrable _ _)
    (hcont_gx.intervalIntegrable _ _), mul_sub]

/-- Consistency condition for the periodic SASHA subproblem: the volume average of the density
fluctuation `ρ - ⟨ρ⟩` vanishes identically (`aa57659-25.tex`, Sect. 2.2, Eq. (6)). -/
theorem boxMean_sub_boxMean_eq_zero {Lx Ly Lz : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    {ρ : ℝ × ℝ × ℝ → ℝ} (hρ : Continuous ρ) :
    boxMean Lx Ly Lz (fun p ↦ ρ p - boxMean Lx Ly Lz ρ) = 0 := by
  rw [boxMean_sub Lx Ly Lz hρ continuous_const, boxMean_const hLx.ne' hLy.ne' hLz.ne', sub_self]

/-- Divergence theorem on the computational box `[0, L_x] × [0, L_y] × [-L_z/2, L_z/2]`:
for `C²` `Φ_P`, the volume integral `∭ ΔΦ_P d³r` equals the sum of the six outward
normal-derivative boundary face integrals `∬ (∂Φ_P/∂n) d²S`
(`aa57659-25.tex`, Sect. 2.2, Eq. (6)). -/
theorem integral_laplacian3D_eq_boundary_flux {Lx Ly Lz : ℝ}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hLz : 0 ≤ Lz)
    {ΦP : ℝ × ℝ × ℝ → ℝ} (hΦP : ContDiff ℝ 2 ΦP) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
        laplacian3D ΦP (x, y, z)) =
      ((∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
          deriv (fun x' ↦ ΦP (x', y, z)) Lx) -
        (∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
          deriv (fun x' ↦ ΦP (x', y, z)) 0)) +
      ((∫ x in (0 : ℝ)..Lx, ∫ z in (-Lz / 2)..(Lz / 2),
          deriv (fun y' ↦ ΦP (x, y', z)) Ly) -
        (∫ x in (0 : ℝ)..Lx, ∫ z in (-Lz / 2)..(Lz / 2),
          deriv (fun y' ↦ ΦP (x, y', z)) 0)) +
      ((∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
          deriv (fun z' ↦ ΦP (x, y, z')) (Lz / 2)) -
        (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
          deriv (fun z' ↦ ΦP (x, y, z')) (-Lz / 2))) := by
  let Φxx : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun x ↦ deriv (fun x' ↦ ΦP (x', p.2.1, p.2.2)) x) p.1
  let Φyy : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ deriv (fun y' ↦ ΦP (p.1, y', p.2.2)) y) p.2.1
  let Φzz : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun z ↦ deriv (fun z' ↦ ΦP (p.1, p.2.1, z')) z) p.2.2
  have hcxx : Continuous Φxx := continuous_partialXX hΦP
  have hcyy : Continuous Φyy := continuous_partialYY hΦP
  have hczz : Continuous Φzz := continuous_partialZZ hΦP
  have hcx : Continuous (fun p : ℝ × ℝ × ℝ ↦ deriv (fun x' ↦ ΦP (x', p.2.1, p.2.2)) p.1) :=
    continuous_partialX hΦP
  have hcy : Continuous (fun p : ℝ × ℝ × ℝ ↦ deriv (fun y' ↦ ΦP (p.1, y', p.2.2)) p.2.1) :=
    continuous_partialY hΦP
  have hcz : Continuous (fun p : ℝ × ℝ × ℝ ↦ deriv (fun z' ↦ ΦP (p.1, p.2.1, z')) p.2.2) :=
    continuous_partialZ hΦP
  have hLz_le : -Lz / 2 ≤ Lz / 2 := by linarith
  have hsplit :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
          laplacian3D ΦP (x, y, z)) =
        (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), Φxx (x, y, z)) +
          (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), Φyy (x, y, z)) +
          (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), Φzz (x, y, z)) := by
    simp_rw [laplacian3D_def]
    exact (intervalIntegral3D_add (hcxx.add hcyy) hczz).trans
      (congrArg (· + _) (intervalIntegral3D_add hcxx hcyy))
  have hIz :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), Φzz (x, y, z)) =
        (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, deriv (fun z' ↦ ΦP (x, y, z')) (Lz / 2)) -
          (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, deriv (fun z' ↦ ΦP (x, y, z')) (-Lz / 2)) := by
    have hftc : ∀ x y : ℝ,
        (∫ z in (-Lz / 2)..(Lz / 2), Φzz (x, y, z)) =
          deriv (fun z' ↦ ΦP (x, y, z')) (Lz / 2) - deriv (fun z' ↦ ΦP (x, y, z')) (-Lz / 2) := by
      intro x y
      have hslice : ContDiff ℝ 2 (fun z ↦ ΦP (x, y, z)) :=
        hΦP.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      have hd1 : ContDiff ℝ 1 (deriv (fun z ↦ ΦP (x, y, z))) :=
        (contDiff_succ_iff_deriv.mp hslice).2.2
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ ↦ (hd1.differentiable one_ne_zero z).hasDerivAt)
        ((hczz.comp (continuous_const.prodMk
          (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    simp_rw [hftc]
    exact intervalIntegral2D_sub
      (hcz.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
      (hcz.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have hIy :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), Φyy (x, y, z)) =
        (∫ x in (0 : ℝ)..Lx, ∫ z in (-Lz / 2)..(Lz / 2), deriv (fun y' ↦ ΦP (x, y', z)) Ly) -
          (∫ x in (0 : ℝ)..Lx, ∫ z in (-Lz / 2)..(Lz / 2), deriv (fun y' ↦ ΦP (x, y', z)) 0) := by
    have hswap : ∀ x : ℝ,
        (∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), Φyy (x, y, z)) =
          ∫ z in (-Lz / 2)..(Lz / 2), ∫ y in (0 : ℝ)..Ly, Φyy (x, y, z) :=
      fun x ↦ intervalIntegral_swap_of_continuous hLy hLz_le
        (hcyy.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
    have hftc : ∀ x z : ℝ,
        (∫ y in (0 : ℝ)..Ly, Φyy (x, y, z)) =
          deriv (fun y' ↦ ΦP (x, y', z)) Ly - deriv (fun y' ↦ ΦP (x, y', z)) 0 := by
      intro x z
      have hslice : ContDiff ℝ 2 (fun y ↦ ΦP (x, y, z)) :=
        hΦP.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
      have hd1 : ContDiff ℝ 1 (deriv (fun y ↦ ΦP (x, y, z))) :=
        (contDiff_succ_iff_deriv.mp hslice).2.2
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ (hd1.differentiable one_ne_zero y).hasDerivAt)
        ((hcyy.comp (continuous_const.prodMk
          (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
    simp_rw [hswap, hftc]
    exact intervalIntegral2D_sub
      (hcy.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      (hcy.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  have hIx :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), Φxx (x, y, z)) =
        (∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), deriv (fun x' ↦ ΦP (x', y, z)) Lx) -
          (∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), deriv (fun x' ↦ ΦP (x', y, z)) 0) := by
    have hcont_xy : Continuous (fun q : ℝ × ℝ ↦ ∫ z in (-Lz / 2)..(Lz / 2), Φxx (q.1, q.2, z)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : ℝ × ℝ) z ↦ Φxx (q.1, q.2, z))
        (hcxx.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))) _ _
    rw [intervalIntegral_swap_of_continuous hLx hLy hcont_xy]
    have hswap : ∀ y : ℝ,
        (∫ x in (0 : ℝ)..Lx, ∫ z in (-Lz / 2)..(Lz / 2), Φxx (x, y, z)) =
          ∫ z in (-Lz / 2)..(Lz / 2), ∫ x in (0 : ℝ)..Lx, Φxx (x, y, z) :=
      fun y ↦ intervalIntegral_swap_of_continuous hLx hLz_le
        (hcxx.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    have hftc : ∀ y z : ℝ,
        (∫ x in (0 : ℝ)..Lx, Φxx (x, y, z)) =
          deriv (fun x' ↦ ΦP (x', y, z)) Lx - deriv (fun x' ↦ ΦP (x', y, z)) 0 := by
      intro y z
      have hslice : ContDiff ℝ 2 (fun x ↦ ΦP (x, y, z)) :=
        hΦP.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
      have hd1 : ContDiff ℝ 1 (deriv (fun x ↦ ΦP (x, y, z))) :=
        (contDiff_succ_iff_deriv.mp hslice).2.2
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hd1.differentiable one_ne_zero x).hasDerivAt)
        ((hcxx.comp (continuous_id.prodMk
          (continuous_const.prodMk continuous_const))).intervalIntegrable _ _)
    simp_rw [hswap, hftc]
    exact intervalIntegral2D_sub
      (hcx.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
      (hcx.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  rw [hsplit, hIx, hIy, hIz]

/-- Vanishing of the volume integral and boundary normal-derivative flux of `ΔΦ_P` for any `C²`,
triply `(L_x, L_y, L_z)`-periodic potential `Φ_P`: `∭ ΔΦ_P d³r = ∬ (∂Φ_P/∂n) d²S = 0`
(`aa57659-25.tex`, Sect. 2.2, Eq. (6)). -/
theorem integral_laplacian3D_eq_zero_of_isPeriodicXYZ {Lx Ly Lz : ℝ}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hLz : 0 ≤ Lz)
    {ΦP : ℝ × ℝ × ℝ → ℝ} (hΦP : ContDiff ℝ 2 ΦP) (hPer : IsPeriodicXYZ Lx Ly Lz ΦP) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
        laplacian3D ΦP (x, y, z)) = 0 := by
  rw [integral_laplacian3D_eq_boundary_flux hLx hLy hLz hΦP]
  rw [isPeriodicXYZ_iff] at hPer
  rcases hPer with ⟨hPerX, hPerY, hPerZ⟩
  have hdx : ∀ y z : ℝ,
      deriv (fun x' ↦ ΦP (x', y, z)) Lx = deriv (fun x' ↦ ΦP (x', y, z)) 0 := by
    intro y z
    have hshift : deriv (fun x' ↦ ΦP (x' + Lx, y, z)) 0 = deriv (fun x' ↦ ΦP (x', y, z)) (0 + Lx) :=
      deriv_comp_add_const (fun x' ↦ ΦP (x', y, z)) Lx 0
    rw [zero_add] at hshift
    rw [← hshift]
    simp_rw [hPerX]
  have hdy : ∀ x z : ℝ,
      deriv (fun y' ↦ ΦP (x, y', z)) Ly = deriv (fun y' ↦ ΦP (x, y', z)) 0 := by
    intro x z
    have hshift : deriv (fun y' ↦ ΦP (x, y' + Ly, z)) 0 = deriv (fun y' ↦ ΦP (x, y', z)) (0 + Ly) :=
      deriv_comp_add_const (fun y' ↦ ΦP (x, y', z)) Ly 0
    rw [zero_add] at hshift
    rw [← hshift]
    simp_rw [hPerY]
  have hdz : ∀ x y : ℝ,
      deriv (fun z' ↦ ΦP (x, y, z')) (Lz / 2) = deriv (fun z' ↦ ΦP (x, y, z')) (-Lz / 2) := by
    intro x y
    have hshift : deriv (fun z' ↦ ΦP (x, y, z' + Lz)) (-Lz / 2) =
        deriv (fun z' ↦ ΦP (x, y, z')) (-Lz / 2 + Lz) :=
      deriv_comp_add_const (fun z' ↦ ΦP (x, y, z')) Lz (-Lz / 2)
    have hmid : -Lz / 2 + Lz = Lz / 2 := by ring
    rw [hmid] at hshift
    rw [← hshift]
    simp_rw [hPerZ]
  simp_rw [hdx, hdy, hdz, sub_self, add_zero]

/-- Mathematical consistency of the periodic SASHA subproblem: if a `C²`, triply
`(L_x, L_y, L_z)`-periodic potential `Φ_P` solves `ΔΦ_P = 4 π G (ρ - ρMean)` with `G ≠ 0`, then
the subtracted constant MUST equal the volume-averaged density `ρMean = ⟨ρ⟩`
(`aa57659-25.tex`, Sect. 2.2, Eq. (6)). -/
theorem sasha_consistency_eq {G Lx Ly Lz ρMean : ℝ} (hG : G ≠ 0)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    {ρ ΦP : ℝ × ℝ × ℝ → ℝ} (hρ : Continuous ρ)
    (hΦP : ContDiff ℝ 2 ΦP) (hPer : IsPeriodicXYZ Lx Ly Lz ΦP)
    (hPois : ∀ p : ℝ × ℝ × ℝ, laplacian3D ΦP p = 4 * π * G * (ρ p - ρMean)) :
    ρMean = boxMean Lx Ly Lz ρ := by
  have hzero := integral_laplacian3D_eq_zero_of_isPeriodicXYZ hLx.le hLy.le hLz.le hΦP hPer
  simp_rw [hPois, intervalIntegral.integral_const_mul] at hzero
  have h4πG : 4 * π * G ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  have hint0 :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
          (ρ (x, y, z) - ρMean)) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left h4πG
  have hmean0 : boxMean Lx Ly Lz (fun p ↦ ρ p - ρMean) = 0 := by
    rw [boxMean_def, hint0, mul_zero]
  rw [boxMean_sub Lx Ly Lz hρ continuous_const,
    boxMean_const hLx.ne' hLy.ne' hLz.ne' ρMean] at hmean0
  linarith

/-- Superposition of the SASHA gravitational potential `Φ = Φ₀ + Φ_P`: if `Φ_P` is twice
continuously differentiable and satisfies `Δ Φ_P = 4 π G (ρ - ρMean)`, then `Φ = Φ₀ + Φ_P`
solves Poisson's equation `Δ Φ = 4 π G ρ` (`aa57659-25.tex`, Sect. 2.2, Eqs. (4)–(5)). -/
theorem laplacian3D_sashaPotential (G ρMean z0 : ℝ) {ΦP : ℝ × ℝ × ℝ → ℝ}
    (hΦP : ContDiff ℝ 2 ΦP) {ρ : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hPoisP : laplacian3D ΦP p = 4 * π * G * (ρ p - ρMean)) :
    laplacian3D (sashaPotential G ρMean z0 ΦP) p = 4 * π * G * ρ p := by
  have hfn : sashaPotential G ρMean z0 ΦP =
      fun q ↦ sashaBackgroundPotential G ρMean z0 q.2.2 + ΦP q := by
    funext q
    exact sashaPotential_def G ρMean z0 ΦP q
  rw [hfn, laplacian3D_def]
  have hdiffP : Differentiable ℝ ΦP := hΦP.differentiable (by decide)
  have hdx1 : ∀ x : ℝ,
      deriv (fun x' ↦ sashaBackgroundPotential G ρMean z0 p.2.2 + ΦP (x', p.2.1, p.2.2)) x =
        deriv (fun x' ↦ ΦP (x', p.2.1, p.2.2)) x := by
    intro x
    rw [deriv_const_add]
  have hdy1 : ∀ y : ℝ,
      deriv (fun y' ↦ sashaBackgroundPotential G ρMean z0 p.2.2 + ΦP (p.1, y', p.2.2)) y =
        deriv (fun y' ↦ ΦP (p.1, y', p.2.2)) y := by
    intro y
    rw [deriv_const_add]
  have hdz1 : ∀ z : ℝ,
      deriv (fun z' ↦ sashaBackgroundPotential G ρMean z0 z' + ΦP (p.1, p.2.1, z')) z =
        deriv (sashaBackgroundPotential G ρMean z0) z + deriv (fun z' ↦ ΦP (p.1, p.2.1, z')) z := by
    intro z
    have hd0 : DifferentiableAt ℝ (sashaBackgroundPotential G ρMean z0) z :=
      (hasDerivAt_sashaBackgroundPotential G ρMean z0 z).differentiableAt
    have hdP : DifferentiableAt ℝ (fun z' ↦ ΦP (p.1, p.2.1, z')) z :=
      (hdiffP (p.1, p.2.1, z)).comp z
        ((differentiableAt_const p.1).prodMk
          ((differentiableAt_const p.2.1).prodMk differentiableAt_id))
    exact deriv_add hd0 hdP
  have hdz_diff : DifferentiableAt ℝ (fun z ↦ deriv (fun z' ↦ ΦP (p.1, p.2.1, z')) z) p.2.2 := by
    have hslice : ContDiff ℝ 2 (fun z' ↦ ΦP (p.1, p.2.1, z')) :=
      hΦP.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    exact ((contDiff_succ_iff_deriv.mp hslice).2.2.differentiable one_ne_zero).differentiableAt
  have hdz0_diff : DifferentiableAt ℝ (deriv (sashaBackgroundPotential G ρMean z0)) p.2.2 := by
    have hfun : deriv (sashaBackgroundPotential G ρMean z0) =
        fun ζ ↦ 4 * π * G * ρMean * (ζ - z0) := by
      funext ζ
      exact deriv_sashaBackgroundPotential G ρMean z0 ζ
    rw [hfun]
    exact (((hasDerivAt_id p.2.2).sub_const z0).const_mul (4 * π * G * ρMean)).differentiableAt
  simp_rw [hdx1, hdy1, hdz1]
  rw [deriv_fun_add hdz0_diff hdz_diff]
  have h0 : deriv (deriv (sashaBackgroundPotential G ρMean z0)) p.2.2 = 4 * π * G * ρMean := by
    simpa [deriv2_apply] using deriv2_sashaBackgroundPotential G ρMean z0 p.2.2
  rw [h0]
  have hlapP :
      deriv (fun x ↦ deriv (fun x' ↦ ΦP (x', p.2.1, p.2.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ ΦP (p.1, y', p.2.2)) y) p.2.1 +
        deriv (fun z ↦ deriv (fun z' ↦ ΦP (p.1, p.2.1, z')) z) p.2.2 =
      4 * π * G * (ρ p - ρMean) := by
    simpa [laplacian3D_def] using hPoisP
  linarith

/-- Non-degeneracy witness for triple box periodicity `IsPeriodicXYZ` and the SASHA consistency
and superposition theorems (`aa57659-25.tex`, Sect. 1 & 2.2, Eqs. (1)–(6)): for any `G ≠ 0`,
`0 < L_x, L_y, L_z`, and `ρMean, z₀ : ℝ`, there exist a smooth, non-constant,
`(L_x, L_y, L_z)`-periodic potential `Φ_P` and continuous density `ρ` solving
`ΔΦ_P = 4 π G (ρ - ρMean)`, `⟨ρ⟩ = ρMean`, and `Δ(Φ₀ + Φ_P) = 4 π G ρ`. -/
theorem exists_isPeriodicXYZ_sasha_nondegenerate {G Lx Ly Lz : ℝ} (hG : G ≠ 0)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (ρMean z0 : ℝ) :
    ∃ (ΦP : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ → ℝ),
      ContDiff ℝ 2 ΦP ∧
        Continuous ρ ∧
        IsPeriodicXYZ Lx Ly Lz ΦP ∧
        ΦP (0, 0, 0) ≠ ΦP (Lx / 2, 0, 0) ∧
        (∀ p : ℝ × ℝ × ℝ, laplacian3D ΦP p = 4 * π * G * (ρ p - ρMean)) ∧
        boxMean Lx Ly Lz ρ = ρMean ∧
        (∀ p : ℝ × ℝ × ℝ, laplacian3D (sashaPotential G ρMean z0 ΦP) p = 4 * π * G * ρ p) := by
  let K : ℝ × ℝ × ℝ := (2 * π / Lx, 2 * π / Ly, 2 * π / Lz)
  let ΦP : ℝ × ℝ × ℝ → ℝ := fun q ↦ Real.cos (K.1 * q.1 + K.2.1 * q.2.1 + K.2.2 * q.2.2)
  let k2 : ℝ := K.1 ^ 2 + K.2.1 ^ 2 + K.2.2 ^ 2
  let ρ : ℝ × ℝ × ℝ → ℝ := fun q ↦ ρMean - (k2 / (4 * π * G)) * ΦP q
  have hΦP_c2 : ContDiff ℝ 2 ΦP :=
    Real.contDiff_cos.comp
      (((contDiff_const.mul contDiff_fst).add
        (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).add
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
  have hρ_cont : Continuous ρ := by fun_prop
  have hPer : IsPeriodicXYZ Lx Ly Lz ΦP := by
    refine (isPeriodicXYZ_iff _ _ _ _).mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · dsimp only [ΦP]; rw [show K.1 * (x + Lx) + K.2.1 * y + K.2.2 * z =
        (K.1 * x + K.2.1 * y + K.2.2 * z) + 2 * π from by dsimp [K]; field_simp [hLx.ne']; ring,
        Real.cos_add_two_pi]
    · dsimp only [ΦP]; rw [show K.1 * x + K.2.1 * (y + Ly) + K.2.2 * z =
        (K.1 * x + K.2.1 * y + K.2.2 * z) + 2 * π from by dsimp [K]; field_simp [hLy.ne']; ring,
        Real.cos_add_two_pi]
    · dsimp only [ΦP]; rw [show K.1 * x + K.2.1 * y + K.2.2 * (z + Lz) =
        (K.1 * x + K.2.1 * y + K.2.2 * z) + 2 * π from by dsimp [K]; field_simp [hLz.ne']; ring,
        Real.cos_add_two_pi]
  have hnonconst : ΦP (0, 0, 0) ≠ ΦP (Lx / 2, 0, 0) := by
    simp only [ΦP, mul_zero, add_zero]
    rw [show K.1 * (Lx / 2) = π from by dsimp [K]; field_simp [hLx.ne'],
      Real.cos_zero, Real.cos_pi]
    norm_num
  have hPoisP : ∀ p : ℝ × ℝ × ℝ, laplacian3D ΦP p = 4 * π * G * (ρ p - ρMean) := by
    intro p
    have hsw := laplacian3D_shearedPlaneWave_cos 0 Lx K p
    dsimp only at hsw
    simp only [toPeriodicCoords_def, shearedWaveVector_def, zero_div, zero_mul, add_zero] at hsw
    change laplacian3D ΦP p = -(K.1 ^ 2 + K.2.1 ^ 2 + K.2.2 ^ 2) * ΦP p at hsw
    rw [hsw]; dsimp only [ρ, k2, ΦP]; field_simp [hG, Real.pi_ne_zero]; ring
  exact ⟨ΦP, ρ, hΦP_c2, hρ_cont, hPer, hnonconst, hPoisP,
    (sasha_consistency_eq hG hLx hLy hLz hρ_cont hΦP_c2 hPer hPoisP).symm,
    fun p ↦ laplacian3D_sashaPotential G ρMean z0 hΦP_c2 (hPoisP p)⟩

end Papers.arxiv_2510_10070
