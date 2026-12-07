module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Giovanni S. Alberti,
   Matteo Santacesaria, "MAD: Manifold Attracted Diffusion", arXiv:2509.24710 (v3),
   https://arxiv.org/abs/2509.24710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24710.GaussianTail

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.Support

/-!
# Consistency of the Extended Score on Positive Densities (Lemma 3.2)

Formalizes Lemma 3.2 (`lem:extension`) of `arXiv:2509.24710v3`, proving unconditionally that for
every positive `C¹` probability density `p ∈ P(ℝ^d)` (without global boundedness assumptions on
`p` or `∇ p`), the extended score `H_0(p)` exists everywhere on `ℝ^d` and equals `S(p)`:

1. Approximate identity limits (`tendsto_integral_smul_gaussianDensity`,
   `tendsto_integral_smul_weightedGaussianDensity`) and `IsPositiveDensity.continuous_gradient`.
2. Parametric differentiation for bounded `C¹` functions (`hasGradientAt_functionGaussianConv`,
   `gradient_functionGaussianConv`, `hasDerivAt_functionGaussianConv_gamma`,
   `hasDerivAt_gradient_functionGaussianConv_gamma`).
3. Smooth bump localization (using off-ball Gaussian tail decay bounds from `GaussianTail`) and
   unconditional Lemma 3.2 (`tendsto_score_measureGaussianConv_densityMeasure`,
   `tendsto_gamma_deriv_score_measureGaussianConv_densityMeasure`,
   `tendsto_regularizedExtendedScore_densityMeasure`, `hasExtendedScore_densityMeasure`,
   `extendedScore_densityMeasure_apply`, `extendedScore_densityMeasure_eq_score`), plus concrete
   non-vacuity witnesses on `g_1` (`hasExtendedScore_gaussianDensity_one`,
   `extendedScore_gaussianDensity_one`).

## Source correspondence

- `sec:proofs`, Proof of Lemma `lem:extension` and `sec:concept`, Lemma `lem:extension`
  (`arxiv-v2.tex`).
-/

namespace Papers.arxiv_2509_24710

open MeasureTheory Filter Topology InnerProductSpace
open scoped Gradient

@[expose] public section

noncomputable section

/-! ### 1. Approximate identity limits as `γ → 0⁺` -/

private lemma tendsto_integral_smul_kernel {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_nonneg : ∀ z, 0 ≤ K 1 z) (hK_int : Integrable (K 1) volume)
    (hK_scale : ∀ {γ : ℝ}, 0 < γ → ∀ z, K γ (√γ • z) = ((√γ) ^ d)⁻¹ * K 1 z)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Continuous f) (hbdd : ∃ M, ∀ y, ‖f y‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ ∫ y, K γ (x - y) • f y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((∫ z, K 1 z) • f x)) := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M := max M₀ 0
  have hM : ∀ y, ‖f y‖ ≤ M := fun y ↦ (hM₀ y).trans (le_max_left _ _)
  have hcongr : (fun γ ↦ ∫ y, K γ (x - y) • f y) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun γ ↦ ∫ z, K 1 z • f (x - √γ • z)) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    have hr_ne : (√γ) ^ d ≠ 0 := pow_ne_zero d (Real.sqrt_pos.mpr hγ).ne'
    calc (∫ y, K γ (x - y) • f y) = ∫ z, K γ z • f (x - z) := by
          simpa using MeasureTheory.integral_sub_left_eq_self (fun z ↦ K γ z • f (x - z)) volume x
      _ = ((√γ) ^ d) • ∫ z, K γ (√γ • z) • f (x - √γ • z) := by
          rw [Measure.integral_comp_smul_of_nonneg volume (fun z ↦ K γ z • f (x - z)) (√γ),
            finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
          exact Real.sqrt_nonneg γ
      _ = ((√γ) ^ d) • ∫ z, (((√γ) ^ d)⁻¹ * K 1 z) • f (x - √γ • z) := by simp_rw [hK_scale hγ]
      _ = ∫ z, K 1 z • f (x - √γ • z) := by
          simp_rw [mul_smul]; rw [integral_smul, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
  rw [tendsto_congr' hcongr]
  have hlim_int : Filter.Tendsto (fun γ ↦ ∫ z, K 1 z • f (x - √γ • z))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ z, K 1 z • f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ M * K 1 z)
      (Eventually.of_forall fun γ ↦ hK_int.1.smul (hf.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun γ ↦ Eventually.of_forall fun z ↦ ?_)
      (hK_int.const_mul M) (Eventually.of_forall fun z ↦ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (hK_nonneg z), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (hK_nonneg z)
    · have hsqrt : Filter.Tendsto (fun γ : ℝ ↦ √γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.smul (hf.continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.sub (hsqrt.smul_const z)))
  simpa [integral_smul_const] using hlim_int

/-- Approximate identity property of `g_γ` as `γ → 0⁺`: for any bounded continuous function
`f : ℝ^d → E`, `lim_{γ → 0⁺} ∫ g_γ(x - y) • f(y) dy = f(x)`. -/
theorem tendsto_integral_smul_gaussianDensity {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : Continuous f) (hbdd : ∃ M, ∀ y, ‖f y‖ ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ ∫ y, gaussianDensity d γ (x - y) • f y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) := by
  simpa [integral_gaussianDensity d one_pos] using tendsto_integral_smul_kernel
    (fun z ↦ gaussianDensity_nonneg one_pos z) (integrable_gaussianDensity d one_pos)
    (fun hγ z ↦ gaussianDensity_sqrt_smul hγ z) hf hbdd x

/-- Approximate identity property of `h_γ(x) = (‖x‖² / γ) g_γ(x)` as `γ → 0⁺`: for any bounded
continuous function `f : ℝ^d → E`, `lim_{γ → 0⁺} ∫ h_γ(x - y) • f(y) dy = d • f(x)`. -/
theorem tendsto_integral_smul_weightedGaussianDensity {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : Continuous f) (hbdd : ∃ M, ∀ y, ‖f y‖ ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ ∫ y, weightedGaussianDensity d γ (x - y) • f y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((d : ℝ) • f x)) := by
  simpa [integral_weightedGaussianDensity d one_pos] using tendsto_integral_smul_kernel
    (fun z ↦ mul_nonneg (div_nonneg (sq_nonneg _) zero_le_one) (gaussianDensity_nonneg one_pos z))
    (integrable_weightedGaussianDensity d one_pos)
    (fun hγ z ↦ weightedGaussianDensity_sqrt_smul hγ z) hf hbdd x

/-! ### 2. Parametric differentiation and small-`γ` limits for bounded `C¹` functions -/

private lemma continuous_gradient_of_contDiff {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ContDiff ℝ 1 q) : Continuous (gradient q) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp (hq.continuous_fderiv one_ne_zero)

/-- For any positive `C¹` density `p ∈ P(ℝ^d)`, its gradient `∇ p` is continuous on `ℝ^d`. -/
theorem IsPositiveDensity.continuous_gradient {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) : Continuous (gradient p) :=
  continuous_gradient_of_contDiff hp.contDiff

private lemma integrable_kernel_smul_of_bdd {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Integrable K volume)
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : Continuous g) (hM : ∃ M, ∀ x, ‖g x‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ K (x - y) • g y) volume := by
  obtain ⟨M, hM⟩ := hM
  refine ((hK.comp_sub_left x).norm.const_mul (max M 0)).mono'
    ((hK.comp_sub_left x).1.smul hg.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM y).trans (le_max_left _ _)) (norm_nonneg _)

/-- Spatial gradient of the Gaussian-convolved function `q * g_γ` for `γ > 0`:
`∇_x (q * g_γ)(x) = ∫ g_γ(x - y) • ∇q(y) dy`. -/
theorem hasGradientAt_functionGaussianConv {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ContDiff ℝ 1 q) (hM₀ : ∃ M₀, ∀ x, |q x| ≤ M₀)
    (hM₁ : ∃ M₁, ∀ x, ‖gradient q x‖ ≤ M₁) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (functionGaussianConv q γ)
      (∫ y, gaussianDensity d γ (x - y) • gradient q y) x := by
  obtain ⟨M₁, hM₁⟩ := hM₁
  let M := max M₁ 0
  have hM : ∀ z, ‖gradient q z‖ ≤ M := fun z ↦ (hM₁ z).trans (le_max_left _ _)
  let F := fun u z ↦ q (u - z) * gaussianDensity d γ z
  let F' := fun u z ↦
    (toDual ℝ (EuclideanSpace ℝ (Fin d))) (gaussianDensity d γ z • gradient q (u - z))
  have hF_meas : ∀ᶠ u in 𝓝 x, AEStronglyMeasurable (F u) volume :=
    Eventually.of_forall fun u ↦ ((hq.continuous.comp (continuous_const.sub continuous_id)).mul
      (continuous_gaussianDensity hγ)).aestronglyMeasurable
  have hF_int : Integrable (F x) volume := by
    simpa [F, smul_eq_mul, mul_comm] using (integrable_kernel_smul_of_bdd
      (integrable_gaussianDensity d hγ) hq.continuous
      (by simpa [Real.norm_eq_abs] using hM₀) x).comp_sub_left x
  have hF'_meas : AEStronglyMeasurable (F' x) volume :=
    ((toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp ((continuous_gaussianDensity hγ).smul
      ((continuous_gradient_of_contDiff hq).comp
        (continuous_const.sub continuous_id)))).aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂volume, ∀ u ∈ Set.univ, ‖F' u z‖ ≤ M * gaussianDensity d γ z := by
    refine Eventually.of_forall fun z u _ ↦ ?_
    dsimp [F']; rw [LinearIsometryEquiv.norm_map, norm_smul,
      Real.norm_of_nonneg (gaussianDensity_nonneg hγ z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (gaussianDensity_nonneg hγ z)
  have h_diff : ∀ᵐ z ∂volume, ∀ u ∈ Set.univ, HasFDerivAt (F · z) (F' u z) u := by
    refine Eventually.of_forall fun z u _ ↦ ?_
    have hq_grad : HasFDerivAt q
        ((toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient q (u - z))) (u - z) :=
      (hq.differentiable_one (u - z)).hasGradientAt
    refine ((hq_grad.comp u ((hasFDerivAt_id u).sub_const z)).mul_const _).congr_fderiv ?_
    ext w; simp [F']
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas hF_int
    hF'_meas h_bound ((integrable_gaussianDensity d hγ).const_mul M) h_diff
  have hint_F' := (integrable_kernel_smul_of_bdd (integrable_gaussianDensity d hγ)
    (continuous_gradient_of_contDiff hq) ⟨M, hM⟩ x).comp_sub_left x
  have hcomm : (∫ z, F' x z) =
      (toDual ℝ (EuclideanSpace ℝ (Fin d))) (∫ z, gaussianDensity d γ z • gradient q (x - z)) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap.integral_comp_comm
      (by simpa only [sub_sub_cancel] using hint_F')
  have hfun : functionGaussianConv q γ = fun u ↦ ∫ z, F u z := by
    ext u; rw [functionGaussianConv_def]
    simpa [F, mul_comm] using (MeasureTheory.integral_sub_left_eq_self
      (fun y ↦ q y * gaussianDensity d γ (u - y)) volume u).symm
  have hshift_back : (∫ z, gaussianDensity d γ z • gradient q (x - z)) =
      ∫ y, gaussianDensity d γ (x - y) • gradient q y := by
    simpa using MeasureTheory.integral_sub_left_eq_self
      (fun y ↦ gaussianDensity d γ (x - y) • gradient q y) volume x
  rw [hfun, hasGradientAt_iff_hasFDerivAt, ← hshift_back, ← hcomm]; exact hfderiv

/-- Explicit formula `∇_x (q * g_γ)(x) = ∫ g_γ(x - y) • ∇q(y) dy` for `γ > 0`. -/
theorem gradient_functionGaussianConv {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ContDiff ℝ 1 q) (hM₀ : ∃ M₀, ∀ x, |q x| ≤ M₀)
    (hM₁ : ∃ M₁, ∀ x, ‖gradient q x‖ ≤ M₁) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (functionGaussianConv q γ) x = ∫ y, gaussianDensity d γ (x - y) • gradient q y :=
  (hasGradientAt_functionGaussianConv hq hM₀ hM₁ hγ x).gradient

private lemma gaussianDensity_le_of_mem_Ioo {d : ℕ} {γ t : ℝ} (hγ : 0 < γ)
    (ht : t ∈ Set.Ioo (γ / 2) (2 * γ)) (z : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity d t z ≤ 4 ^ ((d : ℝ) / 2) * gaussianDensity d (2 * γ) z := by
  have ht_pos : 0 < t := lt_trans (half_pos hγ) ht.1
  have hpi_half : 0 < 2 * Real.pi * (γ / 2) := mul_pos (mul_pos two_pos Real.pi_pos) (half_pos hγ)
  have hrpow1 : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤ (2 * Real.pi * (γ / 2)) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hpi_half (by gcongr; exact ht.1.le)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) zero_le_two)
  have hrpow2 : (2 * Real.pi * (γ / 2)) ^ (-(d : ℝ) / 2) =
      4 ^ ((d : ℝ) / 2) * (2 * Real.pi * (2 * γ)) ^ (-(d : ℝ) / 2) := by
    rw [show 2 * Real.pi * (2 * γ) = (2 * Real.pi * (γ / 2)) * 4 by ring,
      Real.mul_rpow hpi_half.le (by norm_num : (0 : ℝ) ≤ 4), ← mul_assoc,
      mul_comm ((4 : ℝ) ^ ((d : ℝ) / 2)), mul_assoc ((2 * Real.pi * (γ / 2)) ^ _),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, mul_one]
  have hexp : Real.exp (-‖z‖ ^ 2 / (2 * t)) ≤ Real.exp (-‖z‖ ^ 2 / (2 * (2 * γ))) := by
    apply Real.exp_le_exp.mpr; rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg ‖z‖) (by positivity) (by linarith [ht.2])
  rw [gaussianDensity_def, gaussianDensity_def]
  calc (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t))
      ≤ (2 * Real.pi * (γ / 2)) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * (2 * γ))) := by
        gcongr
    _ = 4 ^ ((d : ℝ) / 2) *
          ((2 * Real.pi * (2 * γ)) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * (2 * γ)))) := by
        rw [hrpow2]; ring

private lemma abs_deriv_gaussianDensity_le {d : ℕ} {γ t : ℝ} (hγ : 0 < γ)
    (ht : t ∈ Set.Ioo (γ / 2) (2 * γ)) (z : EuclideanSpace ℝ (Fin d)) :
    |(1 / (2 * t)) * (weightedGaussianDensity d t z - (d : ℝ) * gaussianDensity d t z)| ≤
      γ⁻¹ * 4 ^ ((d : ℝ) / 2) *
        (4 * weightedGaussianDensity d (2 * γ) z + (d : ℝ) * gaussianDensity d (2 * γ) z) := by
  have ht_pos : 0 < t := lt_trans (half_pos hγ) ht.1
  have h2 : 1 / (2 * t) ≤ γ⁻¹ := by
    rw [one_div, inv_le_inv₀ (mul_pos two_pos ht_pos) hγ]; linarith [ht.1]
  have hw_nn : 0 ≤ weightedGaussianDensity d t z :=
    mul_nonneg (div_nonneg (sq_nonneg _) ht_pos.le) (gaussianDensity_nonneg ht_pos z)
  have hg_nn : 0 ≤ (d : ℝ) * gaussianDensity d t z :=
    mul_nonneg (Nat.cast_nonneg d) (gaussianDensity_nonneg ht_pos z)
  have hw_le : weightedGaussianDensity d t z ≤
      4 * 4 ^ ((d : ℝ) / 2) * weightedGaussianDensity d (2 * γ) z := by
    rw [weightedGaussianDensity_def, weightedGaussianDensity_def]
    have hdiv : ‖z‖ ^ 2 / t ≤ 4 * (‖z‖ ^ 2 / (2 * γ)) := calc
      ‖z‖ ^ 2 / t ≤ ‖z‖ ^ 2 / (γ / 2) := by gcongr; exact ht.1.le
      _ = 4 * (‖z‖ ^ 2 / (2 * γ)) := by ring
    calc (‖z‖ ^ 2 / t) * gaussianDensity d t z
        ≤ (4 * (‖z‖ ^ 2 / (2 * γ))) * (4 ^ ((d : ℝ) / 2) * gaussianDensity d (2 * γ) z) :=
          mul_le_mul hdiv (gaussianDensity_le_of_mem_Ioo hγ ht z)
            (gaussianDensity_nonneg ht_pos z) (by positivity)
      _ = 4 * 4 ^ ((d : ℝ) / 2) * ((‖z‖ ^ 2 / (2 * γ)) * gaussianDensity d (2 * γ) z) := by ring
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / (2 * t)) * |weightedGaussianDensity d t z - (d : ℝ) * gaussianDensity d t z|
      ≤ γ⁻¹ * (weightedGaussianDensity d t z + (d : ℝ) * gaussianDensity d t z) :=
        mul_le_mul h2 ((abs_sub _ _).trans (by rw [abs_of_nonneg hw_nn, abs_of_nonneg hg_nn]))
          (abs_nonneg _) (inv_nonneg.mpr hγ.le)
    _ ≤ γ⁻¹ * (4 * 4 ^ ((d : ℝ) / 2) * weightedGaussianDensity d (2 * γ) z +
          (d : ℝ) * (4 ^ ((d : ℝ) / 2) * gaussianDensity d (2 * γ) z)) :=
        mul_le_mul_of_nonneg_left (add_le_add hw_le (mul_le_mul_of_nonneg_left
          (gaussianDensity_le_of_mem_Ioo hγ ht z) (Nat.cast_nonneg d))) (inv_nonneg.mpr hγ.le)
    _ = γ⁻¹ * 4 ^ ((d : ℝ) / 2) *
          (4 * weightedGaussianDensity d (2 * γ) z + (d : ℝ) * gaussianDensity d (2 * γ) z) := by
        ring

private lemma hasDerivAt_integral_gaussianDensity_smul_gamma {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : Continuous g)
    (hbdd : ∃ M, ∀ y, ‖g y‖ ≤ M) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t ↦ ∫ y, gaussianDensity d t (x - y) • g y)
      ((1 / (2 * γ)) • ((∫ y, weightedGaussianDensity d γ (x - y) • g y) -
        (d : ℝ) • ∫ y, gaussianDensity d γ (x - y) • g y)) γ := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M := max M₀ 0
  have hM : ∀ y, ‖g y‖ ≤ M := fun y ↦ (hM₀ y).trans (le_max_left _ _)
  let s := Set.Ioo (γ / 2) (2 * γ)
  have hs : s ∈ 𝓝 γ := Ioo_mem_nhds (half_lt_self hγ) (lt_two_mul_self hγ)
  let F := fun t y ↦ gaussianDensity d t (x - y) • g y
  let F' := fun t y ↦ ((1 / (2 * t)) *
    (weightedGaussianDensity d t (x - y) - (d : ℝ) * gaussianDensity d t (x - y))) • g y
  have hF_meas : ∀ᶠ t in 𝓝 γ, AEStronglyMeasurable (F t) volume := by
    filter_upwards [Ioi_mem_nhds hγ] with t (ht : 0 < t)
    exact ((continuous_gaussianDensity ht).comp (continuous_const.sub continuous_id)).smul
      hg |>.aestronglyMeasurable
  have hF_int : Integrable (F γ) volume :=
    integrable_kernel_smul_of_bdd (integrable_gaussianDensity d hγ) hg ⟨M, hM⟩ x
  have hF'_meas : AEStronglyMeasurable (F' γ) volume := by
    have hw : Continuous (weightedGaussianDensity d γ) :=
      ((continuous_norm.pow 2).div_const γ).mul (continuous_gaussianDensity hγ)
    exact ((continuous_const.mul ((hw.comp (continuous_const.sub continuous_id)).sub
      (continuous_const.mul ((continuous_gaussianDensity hγ).comp
        (continuous_const.sub continuous_id))))).smul hg).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, ∀ t ∈ s,
      ‖F' t y‖ ≤ M * (γ⁻¹ * 4 ^ ((d : ℝ) / 2) *
        (4 * weightedGaussianDensity d (2 * γ) (x - y) +
          (d : ℝ) * gaussianDensity d (2 * γ) (x - y))) := by
    refine Eventually.of_forall fun y t ht ↦ ?_
    dsimp [F']; rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (hM y) (abs_deriv_gaussianDensity_le hγ ht (x - y))
      (abs_nonneg _) (le_max_right _ _)
  have h2γ : 0 < 2 * γ := mul_pos two_pos hγ
  have hint_bound := (((((integrable_weightedGaussianDensity d h2γ).const_mul 4).add
    ((integrable_gaussianDensity d h2γ).const_mul (d : ℝ))).const_mul
      (γ⁻¹ * 4 ^ ((d : ℝ) / 2))).comp_sub_left x).const_mul M
  have h_diff : ∀ᵐ y ∂volume, ∀ t ∈ s, HasDerivAt (F · y) (F' t y) t :=
    Eventually.of_forall fun y t ht ↦
      (hasDerivAt_gaussianDensity_gamma (lt_trans (half_pos hγ) ht.1) (x - y)).smul_const (g y)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hint_bound h_diff).2
  have hw_int := integrable_kernel_smul_of_bdd (integrable_weightedGaussianDensity d hγ) hg
    ⟨M, hM⟩ x
  have hg_int := integrable_kernel_smul_of_bdd (integrable_gaussianDensity d hγ) hg ⟨M, hM⟩ x
  refine hderiv.congr_deriv ?_
  have hrew : (fun y ↦ F' γ y) = fun y ↦ (1 / (2 * γ)) •
      (weightedGaussianDensity d γ (x - y) • g y -
        (d : ℝ) • (gaussianDensity d γ (x - y) • g y)) := by
    funext y; dsimp [F']
    rw [mul_sub, sub_smul, smul_sub, ← smul_smul, ← smul_smul, ← smul_smul]
  rw [hrew, integral_smul]
  simpa [integral_smul] using congrArg ((1 / (2 * γ)) • ·)
    (integral_sub hw_int (hg_int.smul (d : ℝ)))

/-- Derivative with respect to `γ > 0` of `(q * g_γ)(x)`. -/
theorem hasDerivAt_functionGaussianConv_gamma {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ContDiff ℝ 1 q) (hM₀ : ∃ M₀, ∀ x, |q x| ≤ M₀) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t ↦ functionGaussianConv q t x)
      ((1 / (2 * γ)) * ((∫ y, weightedGaussianDensity d γ (x - y) * q y) -
        (d : ℝ) * functionGaussianConv q γ x)) γ := by
  have h := hasDerivAt_integral_gaussianDensity_smul_gamma hq.continuous
    (by simpa [Real.norm_eq_abs] using hM₀) hγ x
  have hfun : (fun t ↦ functionGaussianConv q t x) =
      fun t ↦ ∫ y, gaussianDensity d t (x - y) • q y := by
    ext t; rw [functionGaussianConv_def]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hconv : (∫ y, gaussianDensity d γ (x - y) * q y) = functionGaussianConv q γ x := by
    rw [functionGaussianConv_def]; exact integral_congr_ae (.of_forall fun y ↦ mul_comm _ _)
  rw [hfun]; simpa [smul_eq_mul, hconv] using h

/-- Derivative with respect to `γ > 0` of the spatial gradient `∇_x (q * g_γ)(x)`. -/
theorem hasDerivAt_gradient_functionGaussianConv_gamma {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ContDiff ℝ 1 q) (hM₀ : ∃ M₀, ∀ x, |q x| ≤ M₀)
    (hM₁ : ∃ M₁, ∀ x, ‖gradient q x‖ ≤ M₁) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t ↦ gradient (functionGaussianConv q t) x)
      ((1 / (2 * γ)) • ((∫ y, weightedGaussianDensity d γ (x - y) • gradient q y) -
        (d : ℝ) • gradient (functionGaussianConv q γ) x)) γ := by
  have h := hasDerivAt_integral_gaussianDensity_smul_gamma (continuous_gradient_of_contDiff hq)
    hM₁ hγ x
  have heq : (fun t ↦ gradient (functionGaussianConv q t) x) =ᶠ[𝓝 γ]
      (fun t ↦ ∫ y, gaussianDensity d t (x - y) • gradient q y) := by
    filter_upwards [Ioi_mem_nhds hγ] with t (ht : 0 < t)
    exact gradient_functionGaussianConv hq hM₀ hM₁ ht x
  simpa [gradient_functionGaussianConv hq hM₀ hM₁ hγ x] using h.congr_of_eventuallyEq heq

private lemma tendsto_functionGaussianConv_nhdsGT {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ContDiff ℝ 1 q) (hM₀ : ∃ M₀, ∀ y, |q y| ≤ M₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ functionGaussianConv q γ x₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (q x₀)) := by
  refine (tendsto_integral_smul_gaussianDensity hq.continuous hM₀ x₀).congr fun γ ↦ ?_
  rw [functionGaussianConv_def]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

private lemma tendsto_gradient_functionGaussianConv_nhdsGT {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : ContDiff ℝ 1 q) (hM₀ : ∃ M₀, ∀ y, |q y| ≤ M₀)
    (hM₁ : ∃ M₁, ∀ y, ‖gradient q y‖ ≤ M₁) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ gradient (functionGaussianConv q γ) x₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gradient q x₀)) := by
  refine (tendsto_integral_smul_gaussianDensity (continuous_gradient_of_contDiff hq) hM₁
    x₀).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  exact (gradient_functionGaussianConv hq hM₀ hM₁ hγ x₀).symm

private lemma tendsto_gamma_mul_deriv_functionGaussianConv_nhdsGT {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : ContDiff ℝ 1 q) (hM₀ : ∃ M₀, ∀ y, |q y| ≤ M₀)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ γ * deriv (fun t ↦ functionGaussianConv q t x₀) γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hw_lim : Filter.Tendsto (fun γ ↦ ∫ y, weightedGaussianDensity d γ (x₀ - y) * q y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((d : ℝ) * q x₀)) := by
    simpa [smul_eq_mul] using tendsto_integral_smul_weightedGaussianDensity hq.continuous hM₀ x₀
  have h1 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
    (hw_lim.sub ((tendsto_const_nhds (x := (d : ℝ))).mul
      (tendsto_functionGaussianConv_nhdsGT hq hM₀ x₀)))
  rw [show (1 / 2 : ℝ) * ((d : ℝ) * q x₀ - (d : ℝ) * q x₀) = 0 by ring] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  rw [(hasDerivAt_functionGaussianConv_gamma hq hM₀ hγ x₀).deriv]; field_simp [hγ.ne']

private lemma tendsto_gamma_smul_deriv_gradient_functionGaussianConv_nhdsGT {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : ContDiff ℝ 1 q) (hM₀ : ∃ M₀, ∀ y, |q y| ≤ M₀)
    (hM₁ : ∃ M₁, ∀ y, ‖gradient q y‖ ≤ M₁) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ γ • deriv (fun t ↦ gradient (functionGaussianConv q t) x₀) γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hw_lim := tendsto_integral_smul_weightedGaussianDensity
    (continuous_gradient_of_contDiff hq) hM₁ x₀
  have h1 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).smul
    (hw_lim.sub ((tendsto_const_nhds (x := (d : ℝ))).smul
      (tendsto_gradient_functionGaussianConv_nhdsGT hq hM₀ hM₁ x₀)))
  rw [show (1 / 2 : ℝ) • ((d : ℝ) • gradient q x₀ - (d : ℝ) • gradient q x₀) = 0 by
    rw [sub_self, smul_zero]] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  rw [(hasDerivAt_gradient_functionGaussianConv_gamma hq hM₀ hM₁ hγ x₀).deriv, smul_smul]
  congr 1; field_simp [hγ.ne']

/-! ### 3. Smooth bump localization and unconditional Lemma 3.2 -/

private def cutoffBump {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) : ContDiffBump x₀ :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private def cutoffPrincipal {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ y : EuclideanSpace ℝ (Fin d)) : ℝ := cutoffBump x₀ y * p y

private def cutoffRemainder {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ y : EuclideanSpace ℝ (Fin d)) : ℝ := (1 - cutoffBump x₀ y) * p y

private lemma cutoffPrincipal_contDiff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (cutoffPrincipal p x₀) := (cutoffBump x₀).contDiff.mul hp.contDiff

private lemma cutoffPrincipal_bdd {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ M₀, ∀ y, |cutoffPrincipal p x₀ y| ≤ M₀ := by
  simpa [Real.norm_eq_abs] using (cutoffPrincipal_contDiff hp
    x₀).continuous.bounded_above_of_compact_support (cutoffBump x₀).hasCompactSupport.mul_right

private lemma cutoffPrincipal_gradient_bdd {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ M₁, ∀ y, ‖gradient (cutoffPrincipal p x₀) y‖ ≤ M₁ := by
  have hfderiv : HasCompactSupport (fderiv ℝ (cutoffPrincipal p x₀)) :=
    HasCompactSupport.fderiv (𝕜 := ℝ) (cutoffBump x₀).hasCompactSupport.mul_right
  have hsuppeq : Function.support (gradient (cutoffPrincipal p x₀)) =
      Function.support (fderiv ℝ (cutoffPrincipal p x₀)) := by ext y; simp [gradient]
  exact (continuous_gradient_of_contDiff
    (cutoffPrincipal_contDiff hp x₀)).bounded_above_of_compact_support
    (by simpa only [HasCompactSupport, tsupport, hsuppeq] using hfderiv)

private lemma cutoffPrincipal_eventuallyEq {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : cutoffPrincipal p x₀ =ᶠ[𝓝 x₀] p := by
  filter_upwards [(cutoffBump x₀).eventuallyEq_one] with y hy; simp [cutoffPrincipal, hy]

private lemma cutoffRemainder_nonneg {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (x₀ y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cutoffRemainder p x₀ y := mul_nonneg (sub_nonneg.mpr (cutoffBump x₀).le_one) (hp.nonneg y)

private lemma cutoffRemainder_integrable {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (cutoffRemainder p x₀) volume := by
  refine hp.integrable.mono'
    (((continuous_const.sub (cutoffBump x₀).continuous).mul hp.continuous).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (cutoffRemainder_nonneg hp x₀ y)]
  exact mul_le_of_le_one_left (hp.nonneg y) (sub_le_self 1 (cutoffBump x₀).nonneg)

private lemma isFiniteMeasure_densityMeasure_cutoffRemainder {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsFiniteMeasure (densityMeasure (cutoffRemainder p x₀)) := by
  constructor
  rw [densityMeasure_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (cutoffRemainder_integrable hp x₀)
      (Eventually.of_forall (cutoffRemainder_nonneg hp x₀))]
  exact ENNReal.ofReal_lt_top

private lemma cutoffRemainder_eq_zero_of_norm_sub_lt {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ y : EuclideanSpace ℝ (Fin d)) (hy : ‖x₀ - y‖ < 1) :
    cutoffRemainder p x₀ y = 0 := by
  simp [cutoffRemainder, (cutoffBump x₀).one_of_mem_closedBall
    (by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hy.le)]

private lemma measureGaussianConv_densityMeasure_eq_add {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    (x₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    measureGaussianConv (densityMeasure p) γ x =
      functionGaussianConv (cutoffPrincipal p x₀) γ x +
        measureGaussianConv (densityMeasure (cutoffRemainder p x₀)) γ x := by
  rw [measureGaussianConv_densityMeasure hp.nonneg hp.integrable hγ x,
    measureGaussianConv_densityMeasure (cutoffRemainder_nonneg hp x₀)
      (cutoffRemainder_integrable hp x₀) hγ x]
  simp only [functionGaussianConv_def]
  have hint₁ : Integrable (fun y ↦ cutoffPrincipal p x₀ y * gaussianDensity d γ (x -
    y)) volume := by
    simpa only [smul_eq_mul, mul_comm] using integrable_kernel_smul_of_bdd
      (integrable_gaussianDensity d hγ) (cutoffPrincipal_contDiff hp x₀).continuous
      (by simpa [Real.norm_eq_abs] using cutoffPrincipal_bdd hp x₀) x
  have hint₂ : Integrable (fun y ↦ cutoffRemainder p x₀ y * gaussianDensity d γ (x -
    y)) volume := by
    have hmeas : AEStronglyMeasurable
        (fun y ↦ cutoffRemainder p x₀ y * gaussianDensity d γ (x - y)) volume :=
      (((continuous_const.sub (cutoffBump x₀).continuous).mul hp.continuous).mul
        ((continuous_gaussianDensity hγ).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
    refine ((cutoffRemainder_integrable hp x₀).mul_const
      ((2 * Real.pi * γ) ^ (-(d : ℝ) / 2))).mono' hmeas (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (cutoffRemainder_nonneg hp x₀ y)
      (gaussianDensity_nonneg hγ (x - y)))]
    exact mul_le_mul_of_nonneg_left (gaussianDensity_le_peak hγ (x - y))
      (cutoffRemainder_nonneg hp x₀ y)
  rw [← integral_add hint₁ hint₂]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only [cutoffPrincipal, cutoffRemainder]; ring)

private lemma gradient_measureGaussianConv_densityMeasure_eq_add {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    (x₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) :
    gradient (measureGaussianConv (densityMeasure p) γ) x₀ =
      gradient (functionGaussianConv (cutoffPrincipal p x₀) γ) x₀ +
        gradient (measureGaussianConv (densityMeasure (cutoffRemainder p x₀)) γ) x₀ := by
  have := isFiniteMeasure_densityMeasure_cutoffRemainder hp x₀
  have h₁ := (hasGradientAt_functionGaussianConv (cutoffPrincipal_contDiff hp x₀)
    (cutoffPrincipal_bdd hp x₀) (cutoffPrincipal_gradient_bdd hp x₀)
    hγ x₀).differentiableAt.hasGradientAt
  have h₂ := (hasGradientAt_measureGaussianConv (densityMeasure (cutoffRemainder p x₀))
    hγ x₀).differentiableAt.hasGradientAt
  have hadd := (hasGradientAt_iff_hasFDerivAt.mp h₁).add (hasGradientAt_iff_hasFDerivAt.mp h₂)
  rw [← map_add] at hadd
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hadd.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ measureGaussianConv_densityMeasure_eq_add hp x₀ hγ x))).gradient

private lemma hasDerivAt_measureGaussianConv_densityMeasure_gamma {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    (x₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun t ↦ measureGaussianConv (densityMeasure p) t x₀)
      (deriv (fun t ↦ functionGaussianConv (cutoffPrincipal p x₀) t x₀) γ +
        deriv (fun t ↦ measureGaussianConv (densityMeasure (cutoffRemainder p x₀)) t x₀) γ) γ := by
  have := isFiniteMeasure_densityMeasure_cutoffRemainder hp x₀
  refine ((hasDerivAt_functionGaussianConv_gamma (cutoffPrincipal_contDiff hp x₀)
    (cutoffPrincipal_bdd hp x₀) hγ x₀).differentiableAt.hasDerivAt.add
    (hasDerivAt_measureGaussianConv_gamma (densityMeasure (cutoffRemainder p x₀))
      hγ x₀).differentiableAt.hasDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hγ] with t ht
  exact measureGaussianConv_densityMeasure_eq_add hp x₀ ht x₀

private lemma hasDerivAt_gradient_measureGaussianConv_densityMeasure_gamma {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    (x₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun t ↦ gradient (measureGaussianConv (densityMeasure p) t) x₀)
      (deriv (fun t ↦ gradient (functionGaussianConv (cutoffPrincipal p x₀) t) x₀) γ +
        deriv (fun t ↦ gradient (measureGaussianConv (densityMeasure (cutoffRemainder p x₀)) t)
          x₀) γ) γ := by
  have := isFiniteMeasure_densityMeasure_cutoffRemainder hp x₀
  refine ((hasDerivAt_gradient_functionGaussianConv_gamma (cutoffPrincipal_contDiff hp x₀)
    (cutoffPrincipal_bdd hp x₀) (cutoffPrincipal_gradient_bdd hp x₀)
    hγ x₀).differentiableAt.hasDerivAt.add
    (hasDerivAt_gradient_measureGaussianConv_gamma (densityMeasure (cutoffRemainder p x₀))
      hγ x₀).differentiableAt.hasDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hγ] with t ht
  exact gradient_measureGaussianConv_densityMeasure_eq_add hp x₀ ht

private lemma tendsto_add_of_eq_on_Ioi {E : Type*} [NormedAddCommGroup E]
    {f f₁ f₂ : ℝ → E} {L : E} (h₁ : Filter.Tendsto f₁ (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (h₂ : Filter.Tendsto f₂ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (heq : ∀ {γ : ℝ}, 0 < γ → f γ = f₁ γ + f₂ γ) :
    Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  refine (by simpa using h₁.add h₂ : Filter.Tendsto (fun γ ↦ f₁ γ + f₂ γ) _ _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ); exact (heq hγ).symm

private lemma tendsto_measureGaussianConv_densityMeasure_nhdsGT {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ measureGaussianConv (densityMeasure p) γ x₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p x₀)) := by
  have h₁ := tendsto_functionGaussianConv_nhdsGT (cutoffPrincipal_contDiff hp x₀)
    (cutoffPrincipal_bdd hp x₀) x₀
  rw [(cutoffPrincipal_eventuallyEq p x₀).eq_of_nhds] at h₁
  exact tendsto_add_of_eq_on_Ioi h₁ (tendsto_measureGaussianConv_tail_zero
    (cutoffRemainder_nonneg hp x₀) (cutoffRemainder_integrable hp x₀) x₀
    (cutoffRemainder_eq_zero_of_norm_sub_lt p x₀))
    (fun hγ ↦ measureGaussianConv_densityMeasure_eq_add hp x₀ hγ x₀)

private lemma tendsto_gradient_measureGaussianConv_densityMeasure_nhdsGT {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ gradient (measureGaussianConv (densityMeasure p) γ) x₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gradient p x₀)) := by
  have h₁ := tendsto_gradient_functionGaussianConv_nhdsGT (cutoffPrincipal_contDiff hp x₀)
    (cutoffPrincipal_bdd hp x₀) (cutoffPrincipal_gradient_bdd hp x₀) x₀
  rw [show gradient (cutoffPrincipal p x₀) x₀ = gradient p x₀ by
    simp only [gradient, (cutoffPrincipal_eventuallyEq p x₀).fderiv_eq]] at h₁
  exact tendsto_add_of_eq_on_Ioi h₁ (tendsto_gradient_measureGaussianConv_tail_zero
    (cutoffRemainder_nonneg hp x₀) (cutoffRemainder_integrable hp x₀)
    (isFiniteMeasure_densityMeasure_cutoffRemainder hp x₀) x₀
    (cutoffRemainder_eq_zero_of_norm_sub_lt p x₀))
    (fun hγ ↦ gradient_measureGaussianConv_densityMeasure_eq_add hp x₀ hγ)

private lemma tendsto_gamma_mul_deriv_measureGaussianConv_densityMeasure_nhdsGT {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ γ * deriv (fun t ↦ measureGaussianConv (densityMeasure p) t x₀) γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_add_of_eq_on_Ioi (tendsto_gamma_mul_deriv_functionGaussianConv_nhdsGT
    (cutoffPrincipal_contDiff hp x₀) (cutoffPrincipal_bdd hp x₀) x₀)
    (tendsto_gamma_mul_deriv_measureGaussianConv_tail_zero (cutoffRemainder_nonneg hp x₀)
      (cutoffRemainder_integrable hp x₀) (isFiniteMeasure_densityMeasure_cutoffRemainder hp x₀) x₀
      (cutoffRemainder_eq_zero_of_norm_sub_lt p x₀))
    (fun hγ ↦ by rw [(hasDerivAt_measureGaussianConv_densityMeasure_gamma hp x₀ hγ).deriv, mul_add])

private lemma tendsto_gamma_smul_deriv_gradient_measureGaussianConv_densityMeasure_nhdsGT {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto
      (fun γ ↦ γ • deriv (fun t ↦ gradient (measureGaussianConv (densityMeasure p) t) x₀) γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_add_of_eq_on_Ioi (tendsto_gamma_smul_deriv_gradient_functionGaussianConv_nhdsGT
    (cutoffPrincipal_contDiff hp x₀) (cutoffPrincipal_bdd hp x₀)
    (cutoffPrincipal_gradient_bdd hp x₀) x₀)
    (tendsto_gamma_smul_deriv_gradient_measureGaussianConv_tail_zero
      (cutoffRemainder_nonneg hp x₀) (cutoffRemainder_integrable hp x₀)
      (isFiniteMeasure_densityMeasure_cutoffRemainder hp x₀) x₀
      (cutoffRemainder_eq_zero_of_norm_sub_lt p x₀))
    (fun hγ ↦ by
      rw [(hasDerivAt_gradient_measureGaussianConv_densityMeasure_gamma hp x₀ hγ).deriv, smul_add])

private lemma score_measureGaussianConv_densityMeasure_eq {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    score (measureGaussianConv (densityMeasure p) γ) x =
      (measureGaussianConv (densityMeasure p) γ x)⁻¹ •
        gradient (measureGaussianConv (densityMeasure p) γ) x := by
  have := hp.isProbabilityMeasure_densityMeasure
  have := isFiniteMeasure_densityMeasure_cutoffRemainder hp x
  have hpos := measureGaussianConv_pos (densityMeasure p) hγ x
  have h₁ := hasGradientAt_functionGaussianConv (cutoffPrincipal_contDiff hp x)
    (cutoffPrincipal_bdd hp x) (cutoffPrincipal_gradient_bdd hp x) hγ x
  have h₂ := hasGradientAt_measureGaussianConv (densityMeasure (cutoffRemainder p x)) hγ x
  have hdiff : DifferentiableAt ℝ (measureGaussianConv (densityMeasure p) γ) x :=
    ((hasGradientAt_iff_hasFDerivAt.mp h₁).add (hasGradientAt_iff_hasFDerivAt.mp
      h₂)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
        measureGaussianConv_densityMeasure_eq_add hp x hγ y) |>.differentiableAt
  exact score_eq_inv_smul_gradient hdiff hpos.ne'

/-- Convergence of the regularized score `S(p * g_γ)(x) → S(p)(x)` as `γ → 0⁺` for every
positive `C¹` density `p ∈ P(ℝ^d)`. -/
theorem tendsto_score_measureGaussianConv_densityMeasure {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ score (measureGaussianConv (densityMeasure p) γ) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (score p x)) := by
  have hu_lim := tendsto_measureGaussianConv_densityMeasure_nhdsGT hp x
  have hV_lim := tendsto_gradient_measureGaussianConv_densityMeasure_nhdsGT hp x
  have hcongr : (fun γ ↦ score (measureGaussianConv (densityMeasure p) γ) x) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)] (fun γ ↦ (measureGaussianConv (densityMeasure p) γ x)⁻¹ •
      gradient (measureGaussianConv (densityMeasure p) γ) x) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    exact score_measureGaussianConv_densityMeasure_eq hp hγ x
  rw [tendsto_congr' hcongr, hp.score_apply x]; exact (hu_lim.inv₀ (hp.ne_zero x)).smul hV_lim

/-- Vanishing of the `γ`-derivative term `γ (d/dγ) S(p * g_γ)(x) → 0` as `γ → 0⁺` for every
positive `C¹` density `p ∈ P(ℝ^d)`. -/
theorem tendsto_gamma_deriv_score_measureGaussianConv_densityMeasure {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto
      (fun γ ↦ γ • deriv (fun t ↦ score (measureGaussianConv (densityMeasure p) t) x) γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have := hp.isProbabilityMeasure_densityMeasure
  let u := fun t ↦ measureGaussianConv (densityMeasure p) t x
  let V := fun t ↦ gradient (measureGaussianConv (densityMeasure p) t) x
  have hcongr :
      (fun γ ↦ γ • deriv (fun t ↦ score (measureGaussianConv (densityMeasure p) t) x) γ) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
      (fun γ ↦ (u γ)⁻¹ • (γ • deriv V γ) - ((γ * deriv u γ) / u γ ^ 2) • V γ) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    have hu_ne : u γ ≠ 0 := (measureGaussianConv_pos (densityMeasure p) hγ x).ne'
    have hu_deriv := (hasDerivAt_measureGaussianConv_densityMeasure_gamma hp x
      hγ).differentiableAt.hasDerivAt
    have hV_deriv := (hasDerivAt_gradient_measureGaussianConv_densityMeasure_gamma hp x
      hγ).differentiableAt.hasDerivAt
    have hquot := (hu_deriv.inv hu_ne).smul hV_deriv
    have hscore_eq : (fun t ↦ score (measureGaussianConv (densityMeasure p) t) x) =ᶠ[𝓝 γ]
        (fun t ↦ (u t)⁻¹ • V t) := by
      filter_upwards [lt_mem_nhds hγ] with t ht
      exact score_measureGaussianConv_densityMeasure_eq hp ht x
    rw [(hquot.congr_of_eventuallyEq hscore_eq).deriv, smul_add, smul_smul, smul_smul]
    dsimp only [u, V]
    rw [mul_comm γ _, ← smul_smul, sub_eq_add_neg, ← neg_smul]; congr 2; ring
  rw [tendsto_congr' hcongr]
  have hu_lim := tendsto_measureGaussianConv_densityMeasure_nhdsGT hp x
  have hV_lim := tendsto_gradient_measureGaussianConv_densityMeasure_nhdsGT hp x
  have hdu_lim := tendsto_gamma_mul_deriv_measureGaussianConv_densityMeasure_nhdsGT hp x
  have hdV_lim := tendsto_gamma_smul_deriv_gradient_measureGaussianConv_densityMeasure_nhdsGT hp x
  have hterm1 := (hu_lim.inv₀ (hp.ne_zero x)).smul hdV_lim
  have hterm2 := (hdu_lim.div (hu_lim.pow 2) (pow_ne_zero 2 (hp.ne_zero x))).smul hV_lim
  simpa using hterm1.sub hterm2

/-- Convergence of the regularized extended score `H_γ(p)(x) → S(p)(x)` as `γ → 0⁺` for every
positive `C¹` density `p ∈ P(ℝ^d)`. -/
theorem tendsto_regularizedExtendedScore_densityMeasure {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ regularizedExtendedScore (densityMeasure p) γ x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (score p x)) := by
  have h1 : Filter.Tendsto (fun γ : ℝ ↦ 1 + γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
    have h_id : Filter.Tendsto (fun γ : ℝ ↦ γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h_id
  simpa [regularizedExtendedScore_def] using
    (h1.smul (tendsto_score_measureGaussianConv_densityMeasure hp x)).add
      (tendsto_gamma_deriv_score_measureGaussianConv_densityMeasure hp x)

/-- Lemma 3.2 (`lem:extension`), part 1: every positive `C¹` probability density `p ∈ P(ℝ^d)`
belongs to `\widetilde{M}(ℝ^d)`. -/
theorem hasExtendedScore_densityMeasure {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) : HasExtendedScore (densityMeasure p) :=
  ⟨hp.isProbabilityMeasure_densityMeasure,
    fun x ↦ ⟨score p x, tendsto_regularizedExtendedScore_densityMeasure hp x⟩⟩

/-- Lemma 3.2 (`lem:extension`), pointwise form: `H_0(p)(x) = S(p)(x)` for every `x ∈ ℝ^d`. -/
theorem extendedScore_densityMeasure_apply {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (x : EuclideanSpace ℝ (Fin d)) :
    extendedScore (densityMeasure p) x = score p x :=
  extendedScore_eq_of_tendsto (tendsto_regularizedExtendedScore_densityMeasure hp x)

/-- Lemma 3.2 (`lem:extension`): for every positive `C¹` probability density `p ∈ P(ℝ^d)`,
`H_0(p) = S(p)`. -/
theorem extendedScore_densityMeasure_eq_score {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) : extendedScore (densityMeasure p) = score p :=
  funext fun x ↦ extendedScore_densityMeasure_apply hp x

/-- Non-vacuity witness for Lemma 3.2: the unit-variance isotropic Gaussian density `g_1`
belongs to `\widetilde{M}(ℝ^d)`. -/
theorem hasExtendedScore_gaussianDensity_one (d : ℕ) :
    HasExtendedScore (densityMeasure (gaussianDensity d 1)) :=
  hasExtendedScore_densityMeasure (isPositiveDensity_gaussianDensity d one_pos)

/-- Non-vacuity witness for Lemma 3.2: `H_0(g_1) = S(g_1)` on `ℝ^d`. -/
theorem extendedScore_gaussianDensity_one (d : ℕ) :
    extendedScore (densityMeasure (gaussianDensity d 1)) = score (gaussianDensity d 1) :=
  extendedScore_densityMeasure_eq_score (isPositiveDensity_gaussianDensity d one_pos)

end
end
end Papers.arxiv_2509_24710
