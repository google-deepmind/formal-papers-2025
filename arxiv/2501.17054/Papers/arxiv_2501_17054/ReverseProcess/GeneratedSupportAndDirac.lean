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

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2501_17054.ReverseProcess.KernelsAndPastFuture
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Generated Terminal Distribution, Support Containment, and Empirical Dirac Mixtures

Formalization in Lean 4 under standard Lean axioms of Section 3.2 (,
lines 572--656) of `reverse_diff.tex` (`arXiv:2501.17054`):

1. **Reverse-kernel to reverse Fokker--Planck density bridge**: for $0 < s < T_*$, evolving an
   initial density $q_{0,\mathrm{dens}}$ along `ouReverseKernel μ₀ T_star 0 s` produces the
   classical reverse Fokker--Planck density `ouReverseDensityFromRatio`
   (`bind_ouReverseKernel_zero_eq_withDensity_ouReverseDensityFromRatio`), linking `\eqref{eq:ds_q}`
   and `\eqref{eq:forward_reverse}` directly to the reverse transition kernel and generated
   terminal law.
2. **Terminal transition limit of $\cev{u}$ (`\eqref{eq:q_T_star_x0}`,
   `\eqref{eq:explicit_q_y_T_x_0}`, lines 578--599)**: `ouUReverse`, its terminal convergence as
   $s \to T_*^-$ (`tendsto_ouUReverse_terminal`), measure- and density-level terminal reverse
   kernels (`ouReverseKernel_zero_T_star_eq_withDensity`, `ouReverseTerminalCondDensity`), and
   Gaussian prefactor cancellation (`ouReverseTerminalCondDensity_eq_explicit_gaussian`).
3. **Generated terminal law (`\ref{cor:law_q_T_star}`, `\eqref{eq:final_q}`, lines 603--623)**:
   `ouGeneratedTerminalMeasure`, `ouGeneratedTerminalWeightENNReal`,
   `ouGeneratedTerminalDensity` (defined directly from $\rho_0$ via `volume.withDensity`),
   Radon--Nikodym and Lebesgue-density characterizations, exact recovery at $q_0 = \mu_{T_*}$
   (`ouGeneratedTerminalMeasure_ouForwardMeasure`, `ouGeneratedTerminalDensity_ouForwardDensity`),
   and large-$T_*$ pointwise convergence $q(y, T_*) \to \rho_0(y)$
   (`tendsto_ouGeneratedTerminalDensity_stdGaussian_atTop`).
4. **Support containment and non-generalization (`\ref{cor:support}`, `\eqref{eq:support}`,
   `\eqref{eq:rho_0_dirac_masses}`, lines 634--656)**: absolute continuity
   `ouGeneratedTerminalMeasure_absolutelyContinuous`, support inclusion
   `support_ouGeneratedTerminalMeasure_subset`, zero-density inheritance
   (`ouGeneratedTerminalDensity_eq_zero_of_eq_zero`), and empirical Dirac mixture weights on
   `TauCeti.Probability.empiricalMeasureOfFintype` (`ouGeneratedDiracWeight`,
   `sum_ouGeneratedDiracWeight_eq_one`, `ouGeneratedTerminalMeasure_empiricalMeasureOfFintype`).

## Main declarations

* `Papers.arxiv_2501_17054.bind_ouReverseKernel_zero_eq_withDensity_ouReverseDensityFromRatio`,
  `Papers.arxiv_2501_17054.ouUReverse`,
  `Papers.arxiv_2501_17054.tendsto_ouUReverse_terminal`.
* `Papers.arxiv_2501_17054.ouReverseTerminalCondDensity`,
  `Papers.arxiv_2501_17054.ouReverseKernel_zero_T_star_eq_withDensity`,
  `Papers.arxiv_2501_17054.ouReverseKernel_zero_T_star_eq_withDensity_of_density`,
  `Papers.arxiv_2501_17054.ouTransitionDensity_div_ouForwardDensity_eq_explicit`,
  `Papers.arxiv_2501_17054.ouReverseTerminalCondDensity_eq_explicit_gaussian`.
* `Papers.arxiv_2501_17054.ouGeneratedTerminalMeasure`,
  `Papers.arxiv_2501_17054.ouGeneratedTerminalWeightENNReal`,
  `Papers.arxiv_2501_17054.ouGeneratedTerminalWeight`,
  `Papers.arxiv_2501_17054.ouGeneratedTerminalDensity`,
  `Papers.arxiv_2501_17054.ouGeneratedTerminalMeasure_eq_withDensity_ennreal`,
  `Papers.arxiv_2501_17054.ouGeneratedTerminalMeasure_eq_withDensity_densities`,
  `Papers.arxiv_2501_17054.ouGeneratedTerminalMeasure_ouForwardMeasure`,
  `Papers.arxiv_2501_17054.ouGeneratedTerminalDensity_ouForwardDensity`,
  `Papers.arxiv_2501_17054.tendsto_ouGeneratedTerminalDensity_atTop`,
  `Papers.arxiv_2501_17054.tendsto_ouGeneratedTerminalDensity_stdGaussian_atTop`.
* `Papers.arxiv_2501_17054.ouGeneratedTerminalMeasure_absolutelyContinuous`,
  `Papers.arxiv_2501_17054.support_ouGeneratedTerminalMeasure_subset`,
  `Papers.arxiv_2501_17054.ouGeneratedTerminalDensity_eq_zero_of_eq_zero`,
  `Papers.arxiv_2501_17054.ouGeneratedDiracWeight`,
  `Papers.arxiv_2501_17054.ouGeneratedDiracWeight_nonneg`,
  `Papers.arxiv_2501_17054.sum_ouGeneratedDiracWeight_eq_one`,
  `Papers.arxiv_2501_17054.ouGeneratedTerminalMeasure_empiricalMeasureOfFintype`,
  `Papers.arxiv_2501_17054.support_ouGeneratedTerminalMeasure_empiricalMeasureOfFintype_subset`.

## Source correspondence

`reverse_diff.tex`:
*  (`\eqref{eq:forward_reverse}`):
  `bind_ouReverseKernel_zero_eq_withDensity_ouReverseDensityFromRatio`.
* :
  * `\eqref{eq:u_reverse}`, `\eqref{eq:q_T_star_x0}`, `\eqref{eq:explicit_q_y_T_x_0}`:
    `ouUReverse`, `tendsto_ouUReverse_terminal`, `ouReverseTerminalCondDensity`,
    `ouReverseKernel_zero_T_star_eq_withDensity_of_density`,
    `ouReverseTerminalCondDensity_eq_explicit_gaussian`.
  *  (`\eqref{eq:final_q}`), line 619, Remark (lines 621--623):
    `ouGeneratedTerminalMeasure`, `ouGeneratedTerminalMeasure_eq_withDensity_densities`,
    `ouGeneratedTerminalMeasure_ouForwardMeasure`,
    `ouGeneratedTerminalDensity_ouForwardDensity`,
    `tendsto_ouGeneratedTerminalDensity_stdGaussian_atTop`.
  *  (`\eqref{eq:support}`, lines 641, 646--656,
    `\eqref{eq:rho_0_dirac_masses}`):
    `ouGeneratedTerminalMeasure_absolutelyContinuous`, `support_ouGeneratedTerminalMeasure_subset`,
    `ouGeneratedTerminalDensity_eq_zero_of_eq_zero`, `ouGeneratedDiracWeight`,
    `ouGeneratedTerminalMeasure_empiricalMeasureOfFintype`,
    `support_ouGeneratedTerminalMeasure_empiricalMeasureOfFintype_subset`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open Topology WithLp
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2501_17054

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 4. Reverse-Kernel Density Evolution, Generated Terminal Law, and Support Containment -/

section GeneratedDistributionAndSupport

/-- **Reverse-kernel to reverse Fokker--Planck density bridge**:
for $0 < s < T_*$, finite $\mu_0$, and measurable nonnegative initial density
$q_{0,\mathrm{dens}}$ defining a $\sigma$-finite initial measure $q_0 = q_{0,\mathrm{dens}}\,
\mathrm{d}x$, pushing $q_0$ forward along `ouReverseKernel μ₀ T_star 0 s` yields the
Lebesgue-density measure with density
`ouReverseDensityFromRatio μ₀ T_star (fun x ↦ q₀_dens x / ouForwardDensity μ₀ T_star x) s`,
connecting the reverse transition kernel directly to the reverse Fokker--Planck equation
$\partial_s q = R^*[q, s]$. -/
theorem bind_ouReverseKernel_zero_eq_withDensity_ouReverseDensityFromRatio {d : ℕ}
    (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀] {T_star s : ℝ}
    (hs0 : 0 < s) (hsT : s < T_star) {q₀_dens : Euc(d) → ℝ} (hq₀_m : Measurable q₀_dens)
    (hq₀_nn : ∀ x, 0 ≤ q₀_dens x)
    (hint : ∀ y : Euc(d), Integrable
      (fun x ↦ ouTransitionDensity s y x * (q₀_dens x / ouForwardDensity μ₀ T_star x)) volume) :
    let q₀ := volume.withDensity fun x : Euc(d) ↦ ENNReal.ofReal (q₀_dens x)
    q₀.bind (ouReverseKernel μ₀ T_star 0 s) =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (ouReverseDensityFromRatio μ₀ T_star
          (fun x ↦ q₀_dens x / ouForwardDensity μ₀ T_star x) s y)) := by
  classical
  intro q₀
  have hT : 0 < T_star := hs0.trans hsT
  have hts : 0 < T_star - s := sub_pos.mpr hsT
  have hm_denT : Measurable (ouForwardDensity μ₀ T_star) :=
    (continuous_ouForwardDensity μ₀ hT).measurable
  have hm_dens : Measurable (ouForwardDensity μ₀ (T_star - s)) :=
    (continuous_ouForwardDensity μ₀ hts).measurable
  have hm_w : Measurable (fun x : Euc(d) ↦ q₀_dens x / ouForwardDensity μ₀ T_star x) :=
    hq₀_m.div hm_denT
  have hm_pair : Measurable (fun p : Euc(d) × Euc(d) ↦ ENNReal.ofReal
      (q₀_dens p.1 * ouBackwardCondDensity μ₀ (T_star - s) T_star p.1 p.2)) := by
    have hbd : Measurable (fun p : Euc(d) × Euc(d) ↦
        ouBackwardCondDensity μ₀ (T_star - s) T_star p.1 p.2) := by
      simp_rw [ouBackwardCondDensity_def, show T_star - (T_star - s) = s by ring]
      exact ((hm_dens.comp measurable_snd).mul
        ((measurable_ouTransitionDensity_pair s).comp measurable_swap)).div
        (hm_denT.comp measurable_fst)
    exact ((hq₀_m.comp measurable_fst).mul hbd).ennreal_ofReal
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul _ hq₀_m.ennreal_ofReal (Kernel.measurable_coe _ hA),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  dsimp only [Pi.mul_apply]
  have hlhs : ∫⁻ x : Euc(d),
      ENNReal.ofReal (q₀_dens x) * ouReverseKernel μ₀ T_star 0 s x A ∂volume =
      ∫⁻ x : Euc(d), ∫⁻ y : Euc(d), (if y ∈ A then ENNReal.ofReal
        (q₀_dens x * ouBackwardCondDensity μ₀ (T_star - s) T_star x y) else 0) ∂volume ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    have hm_b : Measurable (fun y : Euc(d) ↦
        ENNReal.ofReal (ouBackwardCondDensity μ₀ (T_star - s) T_star x y)) := by
      simp_rw [ouBackwardCondDensity_def, show T_star - (T_star - s) = s by ring]
      exact ((hm_dens.mul (continuous_ouTransitionDensity_left hs0 x).measurable).div_const
        _).ennreal_ofReal
    rw [ouReverseKernel_eq_ouBackwardCondKernel μ₀ le_rfl hs0 hsT.le, sub_zero,
      ouBackwardCondKernel_eq_withDensity_ouBackwardCondDensity μ₀ hts (sub_lt_self T_star hs0) x,
      withDensity_apply _ hA, ← lintegral_indicator hA,
      ← lintegral_const_mul _ (hm_b.indicator hA)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A
    · simp only [Set.indicator_of_mem hy, hy, ↓reduceIte,
        ← ENNReal.ofReal_mul (hq₀_nn x)]
    · simp [hy]
  rw [hlhs, lintegral_lintegral_swap (Measurable.ite (hA.preimage measurable_snd)
    hm_pair measurable_const).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ A
  · simp only [Set.indicator_of_mem hy, hy, ↓reduceIte]
    have h_int_y : Integrable (fun x : Euc(d) ↦
        q₀_dens x * ouBackwardCondDensity μ₀ (T_star - s) T_star x y) volume := by
      have heq_f : (fun x : Euc(d) ↦
          q₀_dens x * ouBackwardCondDensity μ₀ (T_star - s) T_star x y) =
          fun x ↦ ouForwardDensity μ₀ (T_star - s) y *
            (ouTransitionDensity s y x * (q₀_dens x / ouForwardDensity μ₀ T_star x)) :=
        funext fun x ↦ by
          rw [ouBackwardCondDensity_def, show T_star - (T_star - s) = s by ring]
          ring
      rw [heq_f]
      exact (hint y).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_y (.of_forall fun x ↦
        mul_nonneg (hq₀_nn x) (ouBackwardCondDensity_nonneg _ _ _ _ _))]
    congr 1
    rw [ouReverseDensityFromRatio_def, ouBackwardSol_eq_integral_density hm_w hs0 y,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [ouBackwardCondDensity_def, show T_star - (T_star - s) = s by ring]
    ring
  · simp [hy]

/-- Reverse forward expectation $\cev{u}(x, s) = \mathbb{E}[\varphi(\cev{X}_s) \mid \cev{X}_0 = x]$
for $0 < s \le T_*$, extending to $\varphi(x)$ for $s \le 0$ and to the $s = T_*$ kernel integral
for $s > T_*$. -/
def ouUReverse {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀] (T_star : ℝ)
    (φ : Euc(d) → ℝ) (s : ℝ) (x : Euc(d)) : ℝ :=
  if s ≤ 0 then φ x
  else if s ≤ T_star then ∫ y : Euc(d), φ y ∂(ouReverseKernel μ₀ T_star 0 s x)
  else ∫ y : Euc(d), φ y ∂(ouReverseKernel μ₀ T_star 0 T_star x)

/-- Evaluation of `ouUReverse` for `0 < s ≤ T_star`. -/
theorem ouUReverse_of_pos_le {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {T_star s : ℝ} (hs0 : 0 < s) (hsT : s ≤ T_star) (φ : Euc(d) → ℝ) (x : Euc(d)) :
    ouUReverse μ₀ T_star φ s x = ∫ y : Euc(d), φ y ∂(ouReverseKernel μ₀ T_star 0 s x) := by
  rw [ouUReverse, ite_eq_right (not_le_of_gt hs0), ite_eq_left hsT]

/-- At `s = T_star` (`0 < T_star`), `ouUReverse` integrates `φ` against
`ouReverseKernel μ₀ T_star 0 T_star x`. -/
theorem ouUReverse_terminal {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {T_star : ℝ} (hT : 0 < T_star) (φ : Euc(d) → ℝ) (x : Euc(d)) :
    ouUReverse μ₀ T_star φ T_star x =
      ∫ y : Euc(d), φ y ∂(ouReverseKernel μ₀ T_star 0 T_star x) :=
  ouUReverse_of_pos_le μ₀ hT le_rfl φ x

/-- For $0 < s < T_*$, Bayes inversion expresses $\cev{u}(x, s)$ as the forward-density integral
`(ouForwardDensity μ₀ T_star x)⁻¹ * ∫ y, φ y * ouTransitionDensity s y x ∂(ouForwardMeasure μ₀
(T_star - s))`. -/
theorem ouUReverse_eq_integral_forwardMeasure {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {T_star s : ℝ} (hs0 : 0 < s) (hsT : s < T_star) (φ : Euc(d) → ℝ) (x : Euc(d)) :
    ouUReverse μ₀ T_star φ s x =
      (ouForwardDensity μ₀ T_star x)⁻¹ *
        ∫ y : Euc(d), φ y * ouTransitionDensity s y x
          ∂(ouForwardMeasure μ₀ (T_star - s)) := by
  rw [ouUReverse_of_pos_le μ₀ hs0 hsT.le,
    ouReverseKernel_eq_ouBackwardCondKernel μ₀ le_rfl hs0 hsT.le, sub_zero,
    integral_ouBackwardCondKernel μ₀ (sub_lt_self T_star hs0) φ x]
  have hsub : T_star - (T_star - s) = s := by ring
  rw [hsub]
  simp_rw [div_eq_mul_inv, ← mul_assoc]
  rw [integral_mul_const, mul_comm]

private lemma ouTransitionKernel_eq_map_stdGaussian {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (y : Euc(d)) :
    ouTransitionKernel t y =
      (stdGaussian (Euc(d))).map (fun z ↦ Real.exp (-t) • y + Real.sqrt (ouVariance t) • z) := by
  have h1 : stdGaussian (Euc(d)) = multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp [multivariateGaussian]
  have hmap := map_add_smul_multivariateGaussian (0 : Euc(d)) Matrix.PosSemidef.one
    (Real.exp (-t) • y) (Real.sqrt (ouVariance t))
  simp only [smul_zero, add_zero, Real.sq_sqrt (ouVariance_nonneg ht)] at hmap
  rw [ouTransitionKernel_of_nonneg ht, ouEuclideanKernelMeasure_eq_multivariateGaussian ht,
    ← hmap, ← h1]

/-- **Terminal expectation limit**: for any nonzero finite initial measure $\mu_0$ and bounded
continuous test function $\varphi$, as $s \to T_*^-$,
$$\cev{u}(x, s) \to \int_{y \in \mathbb{R}^d} \varphi(y)\,\frac{p_{T_*}(y, x)}{\rho(x, T_*)}
\,\mathrm{d}\mu_0(y) = \cev{u}(x, T_*).$$ -/
theorem tendsto_ouUReverse_terminal {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {T_star : ℝ} (hT : 0 < T_star) {φ : Euc(d) → ℝ} (hφ : Continuous φ)
    {M : ℝ} (hbdd : ∀ y, |φ y| ≤ M) (x : Euc(d)) :
    Tendsto (fun s ↦ ouUReverse μ₀ T_star φ s x) (𝓝[<] T_star)
      (𝓝 (ouUReverse μ₀ T_star φ T_star x)) := by
  let P := μ₀.prod (stdGaussian (Euc(d)))
  have hρ_pos : 0 < ouForwardDensity μ₀ T_star x := ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ hT x
  have h_eval_T : ouUReverse μ₀ T_star φ T_star x =
      (ouForwardDensity μ₀ T_star x)⁻¹ *
        ∫ y : Euc(d), φ y * ouTransitionDensity T_star y x ∂μ₀ := by
    rw [ouUReverse_terminal μ₀ hT,
      ouReverseKernel_eq_ouBackwardCondKernel μ₀ le_rfl hT le_rfl, sub_zero, sub_self,
      integral_ouBackwardCondKernel μ₀ hT φ x, ouForwardMeasure_zero, sub_zero]
    simp_rw [div_eq_mul_inv, ← mul_assoc]
    rw [integral_mul_const, mul_comm]
  have h_prod_T : ∫ y : Euc(d), φ y * ouTransitionDensity T_star y x ∂μ₀ =
      ∫ p : Euc(d) × Euc(d), φ p.1 * ouTransitionDensity T_star p.1 x ∂P := by
    have hint_f : Integrable (fun p : Euc(d) × Euc(d) ↦
        φ p.1 * ouTransitionDensity T_star p.1 x) P :=
      (integrable_const ((max M 0) * (2 * Real.pi * ouVariance T_star) ^ (-(d : ℝ) / 2))).mono'
        ((hφ.comp continuous_fst).mul ((continuous_ouTransitionDensity_left hT x).comp
          continuous_fst)).aestronglyMeasurable
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouTransitionDensity_nonneg T_star p.1 x)]
          exact mul_le_mul ((hbdd p.1).trans (le_max_left _ _))
            (ouTransitionDensity_le hT p.1 x) (ouTransitionDensity_nonneg _ _ _) (le_max_right _ _))
    rw [MeasureTheory.integral_prod _ hint_f]
    simp [integral_const]
  have heq_s : ∀ s ∈ Set.Ioo (0 : ℝ) T_star,
      ouUReverse μ₀ T_star φ s x =
        (ouForwardDensity μ₀ T_star x)⁻¹ *
          ∫ p : Euc(d) × Euc(d),
            φ (Real.exp (-(T_star - s)) • p.1 +
                Real.sqrt (ouVariance (T_star - s)) • p.2) *
              ouTransitionDensity s (Real.exp (-(T_star - s)) • p.1 +
                Real.sqrt (ouVariance (T_star - s)) • p.2) x ∂P := fun s hs ↦ by
    have hs0 : 0 < s := hs.1
    have hsT : s < T_star := hs.2
    have ht : 0 ≤ T_star - s := (sub_pos.mpr hsT).le
    rw [ouUReverse_eq_integral_forwardMeasure μ₀ hs0 hsT φ x]
    congr 1
    let g : Euc(d) → ℝ := fun w ↦ φ w * ouTransitionDensity s w x
    have hg_cont : Continuous g := hφ.mul (continuous_ouTransitionDensity_left hs0 x)
    have hg_bound : ∀ w, |g w| ≤
        (max M 0) * (2 * Real.pi * ouVariance s) ^ (-(d : ℝ) / 2) := fun w ↦ by
      rw [abs_mul, abs_of_nonneg (ouTransitionDensity_nonneg s w x)]
      exact mul_le_mul ((hbdd w).trans (le_max_left _ _)) (ouTransitionDensity_le hs0 w x)
        (ouTransitionDensity_nonneg _ _ _) (le_max_right _ _)
    have hjoint_int : Integrable (fun q : Euc(d) × Euc(d) ↦ g q.2)
        (μ₀ ⊗ₘ ouTransitionKernel (T_star - s)) :=
      Integrable.of_bound (hg_cont.comp continuous_snd).aestronglyMeasurable _
        (.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hg_bound q.2)
    have hmap_cont : Continuous (fun p : Euc(d) × Euc(d) ↦
        Real.exp (-(T_star - s)) • p.1 + Real.sqrt (ouVariance (T_star - s)) • p.2) :=
      ((continuous_const_smul (Real.exp (-(T_star - s)))).comp continuous_fst).add
        ((continuous_const_smul (Real.sqrt (ouVariance (T_star - s)))).comp continuous_snd)
    have hprod_int : Integrable (fun p : Euc(d) × Euc(d) ↦
        g (Real.exp (-(T_star - s)) • p.1 + Real.sqrt (ouVariance (T_star - s)) • p.2)) P :=
      Integrable.of_bound (hg_cont.comp hmap_cont).aestronglyMeasurable _
        (.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hg_bound _)
    have hsnd : ∫ y : Euc(d), g y ∂(ouForwardMeasure μ₀ (T_star - s)) =
        ∫ q : Euc(d) × Euc(d), g q.2 ∂(μ₀ ⊗ₘ ouTransitionKernel (T_star - s)) := by
      rw [ouForwardMeasure_def, ← Measure.snd_compProd μ₀ (ouTransitionKernel (T_star - s)),
        Measure.snd, integral_map measurable_snd.aemeasurable hg_cont.aestronglyMeasurable]
    rw [hsnd, Measure.integral_compProd hjoint_int, MeasureTheory.integral_prod _ hprod_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    have hm_z : Measurable (fun z : Euc(d) ↦
        Real.exp (-(T_star - s)) • y + Real.sqrt (ouVariance (T_star - s)) • z) := by fun_prop
    rw [ouTransitionKernel_eq_map_stdGaussian ht y,
      integral_map hm_z.aemeasurable hg_cont.aestronglyMeasurable]
  let s₀ : ℝ := T_star / 2
  have hs₀ : 0 < s₀ := half_pos hT
  let B : ℝ := (max M 0) * (2 * Real.pi * ouVariance s₀) ^ (-(d : ℝ) / 2)
  have hmem_Ioo : Set.Ioo s₀ T_star ∈ 𝓝[<] T_star := by
    have h_gt : Set.Ioi s₀ ∈ 𝓝 T_star := isOpen_Ioi.mem_nhds (half_lt_self hT)
    exact inter_mem (nhdsWithin_le_nhds h_gt) self_mem_nhdsWithin
  have htend_int : Tendsto (fun s ↦ ∫ p : Euc(d) × Euc(d),
      φ (Real.exp (-(T_star - s)) • p.1 + Real.sqrt (ouVariance (T_star - s)) • p.2) *
        ouTransitionDensity s (Real.exp (-(T_star - s)) • p.1 +
          Real.sqrt (ouVariance (T_star - s)) • p.2) x ∂P)
      (𝓝[<] T_star)
      (𝓝 (∫ p : Euc(d) × Euc(d), φ p.1 * ouTransitionDensity T_star p.1 x ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ B) ?_ ?_
      (integrable_const B) (.of_forall fun p ↦ ?_)
    · refine Eventually.mono hmem_Ioo fun s hs ↦ ?_
      have hs0 : 0 < s := hs₀.trans hs.1
      have hmap_c : Continuous (fun p : Euc(d) × Euc(d) ↦
          Real.exp (-(T_star - s)) • p.1 + Real.sqrt (ouVariance (T_star - s)) • p.2) :=
        ((continuous_const_smul (Real.exp (-(T_star - s)))).comp continuous_fst).add
          ((continuous_const_smul (Real.sqrt (ouVariance (T_star - s)))).comp continuous_snd)
      exact ((hφ.mul (continuous_ouTransitionDensity_left hs0 x)).comp hmap_c).aestronglyMeasurable
    · refine Eventually.mono hmem_Ioo fun s hs ↦ .of_forall fun p ↦ ?_
      have hs0 : 0 < s := hs₀.trans hs.1
      have hv_le : ouVariance s₀ ≤ ouVariance s := by
        simp only [ouVariance_apply, sub_le_sub_iff_left]
        exact Real.exp_le_exp.mpr (by linarith [hs.1])
      have hpow : (2 * Real.pi * ouVariance s) ^ (-(d : ℝ) / 2) ≤
          (2 * Real.pi * ouVariance s₀) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos
          (mul_pos (mul_pos two_pos Real.pi_pos) (ouVariance_pos hs₀))
          (mul_le_mul_of_nonneg_left hv_le (by positivity))
          (by linarith [Nat.cast_nonneg (α := ℝ) d])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouTransitionDensity_nonneg s _ x)]
      exact mul_le_mul ((hbdd _).trans (le_max_left _ _))
        ((ouTransitionDensity_le hs0 _ x).trans hpow) (ouTransitionDensity_nonneg _ _ _)
        (le_max_right _ _)
    · have hsub_0 : Tendsto (fun s ↦ T_star - s) (𝓝[<] T_star) (𝓝 0) := by
        have ht : Tendsto (fun s : ℝ ↦ T_star - s) (𝓝 T_star) (𝓝 (T_star - T_star)) :=
          Filter.Tendsto.sub tendsto_const_nhds tendsto_id
        rw [sub_self] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      have h_exp : Tendsto (fun s ↦ Real.exp (-(T_star - s))) (𝓝[<] T_star) (𝓝 1) := by
        have hneg : Tendsto (fun s ↦ -(T_star - s)) (𝓝[<] T_star) (𝓝 0) := by
          simpa using hsub_0.neg
        have hc : Tendsto (Real.exp ∘ fun s ↦ -(T_star - s)) (𝓝[<] T_star) (𝓝 1) := by
          simpa using (Real.continuous_exp.tendsto 0).comp hneg
        exact hc
      have h_sqrt : Tendsto (fun s ↦ Real.sqrt (ouVariance (T_star - s))) (𝓝[<] T_star) (𝓝 0) := by
        have hc : Tendsto (fun t ↦ Real.sqrt (ouVariance t)) (𝓝 0) (𝓝 0) := by
          have hcont : Continuous (fun t ↦ Real.sqrt (ouVariance t)) :=
            Real.continuous_sqrt.comp (continuous_const.sub
              (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
          simpa [ouVariance_zero] using hcont.tendsto 0
        exact hc.comp hsub_0
      have h_vec : Tendsto (fun s ↦
          Real.exp (-(T_star - s)) • p.1 + Real.sqrt (ouVariance (T_star - s)) • p.2)
          (𝓝[<] T_star) (𝓝 p.1) := by
        simpa using (h_exp.smul_const p.1).add (h_sqrt.smul_const p.2)
      have h_s : Tendsto (fun s : ℝ ↦ s) (𝓝[<] T_star) (𝓝 T_star) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h_cat : ContinuousAt
          (fun q : ℝ × Euc(d) × Euc(d) ↦ ouTransitionDensity q.1 q.2.1 q.2.2) (T_star, p.1, x) :=
        continuousOn_ouTransitionDensity.continuousAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hT, trivial⟩)
      have h_triple : Tendsto (fun s ↦ (s,
          (Real.exp (-(T_star - s)) • p.1 + Real.sqrt (ouVariance (T_star - s)) • p.2, x)))
          (𝓝[<] T_star) (𝓝 (T_star, p.1, x)) :=
        h_s.prodMk_nhds (h_vec.prodMk_nhds tendsto_const_nhds)
      exact (hφ.continuousAt.tendsto.comp h_vec).mul (h_cat.tendsto.comp h_triple)
  have hev_eq : ∀ᶠ s in 𝓝[<] T_star,
      ouUReverse μ₀ T_star φ s x =
        (ouForwardDensity μ₀ T_star x)⁻¹ *
          ∫ p : Euc(d) × Euc(d),
            φ (Real.exp (-(T_star - s)) • p.1 +
                Real.sqrt (ouVariance (T_star - s)) • p.2) *
              ouTransitionDensity s (Real.exp (-(T_star - s)) • p.1 +
                Real.sqrt (ouVariance (T_star - s)) • p.2) x ∂P :=
    Eventually.mono hmem_Ioo fun s hs ↦ heq_s s ⟨hs₀.trans hs.1, hs.2⟩
  rw [h_eval_T, h_prod_T]
  exact (htend_int.const_mul (ouForwardDensity μ₀ T_star x)⁻¹).congr'
    (hev_eq.mono fun _ h ↦ h.symm)

/-- Measure-level terminal reverse kernel: at $s = T_*$ ($T_* > 0$), $q(\cdot, T_* \mid x, 0)$ is
the $\mu_0$-weighted measure with Radon--Nikodym density
$y \mapsto p_{T_*}(y, x) / \rho(x, T_*)$. -/
theorem ouReverseKernel_zero_T_star_eq_withDensity {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {T_star : ℝ} (hT : 0 < T_star) (x : Euc(d)) :
    ouReverseKernel μ₀ T_star 0 T_star x =
      μ₀.withDensity (fun y ↦
        ENNReal.ofReal (ouTransitionDensity T_star y x / ouForwardDensity μ₀ T_star x)) := by
  rw [ouReverseKernel_eq_ouBackwardCondKernel μ₀ le_rfl hT le_rfl, sub_self,
    ouBackwardCondKernel_apply, ouForwardMeasure_zero, sub_zero, sub_zero]

/-- Conditional terminal density $q(y, T_* \mid x, 0) =
\rho_0(y)\,\frac{p_{T_*}(y, x)}{\rho(x, T_*)}$ when $\mu_0$ has Lebesgue density $\rho_0$. -/
def ouReverseTerminalCondDensity {d : ℕ} (ρ₀ : Euc(d) → ℝ) (T_star : ℝ) (x y : Euc(d)) : ℝ :=
  ρ₀ y * (ouTransitionDensity T_star y x /
    ouForwardDensity (volume.withDensity fun z ↦ ENNReal.ofReal (ρ₀ z)) T_star x)

/-- Definitional unfolding of `ouReverseTerminalCondDensity`. -/
theorem ouReverseTerminalCondDensity_def {d : ℕ} (ρ₀ : Euc(d) → ℝ) (T_star : ℝ) (x y : Euc(d)) :
    ouReverseTerminalCondDensity ρ₀ T_star x y =
      ρ₀ y * (ouTransitionDensity T_star y x /
        ouForwardDensity (volume.withDensity fun z ↦ ENNReal.ofReal (ρ₀ z)) T_star x) := rfl

/-- Lebesgue density identification for the terminal reverse kernel when $\mu_0$ has measurable
nonnegative density $\rho_0$. -/
theorem ouReverseKernel_zero_T_star_eq_withDensity_of_density {d : ℕ} {ρ₀ : Euc(d) → ℝ}
    (hρ₀_m : Measurable ρ₀) (hρ₀_nn : ∀ y, 0 ≤ ρ₀ y)
    [IsFiniteMeasure (volume.withDensity fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y))]
    {T_star : ℝ} (ht : 0 < T_star) (x : Euc(d)) :
    ouReverseKernel (volume.withDensity fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y)) T_star 0 T_star x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ouReverseTerminalCondDensity ρ₀ T_star x y)) := by
  let μ₀ := volume.withDensity fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y)
  rw [ouReverseKernel_zero_T_star_eq_withDensity μ₀ ht x,
    ← withDensity_mul volume hρ₀_m.ennreal_ofReal
      ((continuous_ouTransitionDensity_left ht x).measurable.div_const _).ennreal_ofReal]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hρ₀_nn y), ouReverseTerminalCondDensity_def]

/-- **Explicit Gaussian formula** for general initial measure $\mu_0$: cancelling the common
normalizing prefactor $(2\pi\sigma_{T_*}^2)^{-d/2}$ gives
$$\frac{p_{T_*}(y, x)}{\rho(x, T_*)} = \frac{\exp\big(-\|\mathrm{e}^{-T_*} y - x\|^2 /
(2\sigma_{T_*}^2)\big)}{\int \exp\big(-\|\mathrm{e}^{-T_*} z - x\|^2 /
(2\sigma_{T_*}^2)\big)\,\mathrm{d}\mu_0(z)}.$$ -/
theorem ouTransitionDensity_div_ouForwardDensity_eq_explicit {d : ℕ} (μ₀ : Measure (Euc(d)))
    {T_star : ℝ} (ht : 0 < T_star) (x y : Euc(d)) :
    ouTransitionDensity T_star y x / ouForwardDensity μ₀ T_star x =
      Real.exp (-‖Real.exp (-T_star) • y - x‖ ^ 2 / (2 * ouVariance T_star)) /
        ∫ z : Euc(d),
          Real.exp (-‖Real.exp (-T_star) • z - x‖ ^ 2 / (2 * ouVariance T_star)) ∂μ₀ := by
  have hv : 0 < ouVariance T_star := ouVariance_pos ht
  have hpref : (2 * Real.pi * ouVariance T_star) ^ (-(d : ℝ) / 2) ≠ 0 := by positivity
  rw [ouTransitionDensity_of_pos ht, ouForwardDensity_apply]
  simp_rw [ouTransitionDensity_of_pos ht, norm_sub_rev (Real.exp (-T_star) • _) x]
  rw [integral_const_mul, mul_div_mul_left _ _ hpref]

/-- **Explicit Gaussian formula** for `ouReverseTerminalCondDensity` when $\mu_0$ has measurable
nonnegative density $\rho_0$. -/
theorem ouReverseTerminalCondDensity_eq_explicit_gaussian {d : ℕ} {ρ₀ : Euc(d) → ℝ}
    (hρ₀_m : Measurable ρ₀) (hρ₀_nn : ∀ y, 0 ≤ ρ₀ y) {T_star : ℝ} (ht : 0 < T_star)
    (x y : Euc(d)) :
    ouReverseTerminalCondDensity ρ₀ T_star x y =
      ρ₀ y * (Real.exp (-‖Real.exp (-T_star) • y - x‖ ^ 2 / (2 * ouVariance T_star)) /
        ∫ z : Euc(d), ρ₀ z *
          Real.exp (-‖Real.exp (-T_star) • z - x‖ ^ 2 / (2 * ouVariance T_star)) ∂volume) := by
  let μ₀ := volume.withDensity fun z : Euc(d) ↦ ENNReal.ofReal (ρ₀ z)
  rw [ouReverseTerminalCondDensity_def, ouTransitionDensity_div_ouForwardDensity_eq_explicit μ₀ ht]
  congr 2
  rw [integral_withDensity_eq_integral_toReal_smul hρ₀_m.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hρ₀_nn z), smul_eq_mul])

/-- Generated terminal measure $q(\cdot, T_*) = q_0 \circ q(\cdot, T_* \mid \cdot, 0)$. -/
def ouGeneratedTerminalMeasure {d : ℕ} (μ₀ q₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] (T_star : ℝ) : Measure (Euc(d)) :=
  q₀.bind (ouReverseKernel μ₀ T_star 0 T_star)

/-- Definitional unfolding of `ouGeneratedTerminalMeasure`. -/
theorem ouGeneratedTerminalMeasure_def {d : ℕ} (μ₀ q₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] (T_star : ℝ) :
    ouGeneratedTerminalMeasure μ₀ q₀ T_star = q₀.bind (ouReverseKernel μ₀ T_star 0 T_star) := rfl

/-- `ouGeneratedTerminalMeasure μ₀ q₀ T_star` is a probability measure whenever `μ₀ ≠ 0` is finite,
`q₀` is a probability measure, and `T_star > 0`. -/
theorem isProbabilityMeasure_ouGeneratedTerminalMeasure {d : ℕ}
    (μ₀ q₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀] [IsProbabilityMeasure q₀]
    (hμ₀ : μ₀ ≠ 0) {T_star : ℝ} (hT : 0 < T_star) :
    IsProbabilityMeasure (ouGeneratedTerminalMeasure μ₀ q₀ T_star) := by
  have : IsMarkovKernel (ouReverseKernel μ₀ T_star 0 T_star) :=
    isMarkovKernel_ouReverseKernel μ₀ hμ₀ le_rfl hT le_rfl
  rw [ouGeneratedTerminalMeasure_def]; infer_instance

/-- Extended-nonnegative Radon--Nikodym weight of $q(\cdot, T_*)$ wrt $\mu_0$:
$w(y) = \int \frac{p_{T_*}(y, x)}{\rho(x, T_*)}\,\mathrm{d}q_0(x)$. -/
def ouGeneratedTerminalWeightENNReal {d : ℕ} (μ₀ q₀ : Measure (Euc(d))) (T_star : ℝ)
    (y : Euc(d)) : ℝ≥0∞ :=
  ∫⁻ x : Euc(d),
    ENNReal.ofReal (ouTransitionDensity T_star y x / ouForwardDensity μ₀ T_star x) ∂q₀

/-- Real-valued Radon--Nikodym weight of $q(\cdot, T_*)$ wrt $\mu_0$:
$w(y) = \int \frac{p_{T_*}(y, x)}{\rho(x, T_*)}\,\mathrm{d}q_0(x)$. -/
def ouGeneratedTerminalWeight {d : ℕ} (μ₀ q₀ : Measure (Euc(d))) (T_star : ℝ)
    (y : Euc(d)) : ℝ :=
  ∫ x : Euc(d), ouTransitionDensity T_star y x / ouForwardDensity μ₀ T_star x ∂q₀

/-- Generated terminal density associated to an initial Lebesgue density $\rho_0$ and prior density
$q_{0,\mathrm{dens}}$:
$q(y, T_*) = \rho_0(y) \int_{x \in \mathbb{R}^d} p_{T_*}(y, x)\,\frac{q_0(x)}{\rho(x, T_*)}
\,\mathrm{d}x$, where $\rho(\cdot, T_*)$ is the forward density of
$\mu_0 = \mathrm{volume.withDensity}(\rho_0)$. -/
def ouGeneratedTerminalDensity {d : ℕ} (ρ₀ q₀_dens : Euc(d) → ℝ)
    (T_star : ℝ) (y : Euc(d)) : ℝ :=
  ρ₀ y * ∫ x : Euc(d),
    ouTransitionDensity T_star y x *
      (q₀_dens x / ouForwardDensity
        (volume.withDensity fun z ↦ ENNReal.ofReal (ρ₀ z)) T_star x) ∂volume

/-- Definitional unfolding of `ouGeneratedTerminalDensity`. -/
theorem ouGeneratedTerminalDensity_def {d : ℕ} (ρ₀ q₀_dens : Euc(d) → ℝ)
    (T_star : ℝ) (y : Euc(d)) :
    ouGeneratedTerminalDensity ρ₀ q₀_dens T_star y =
      ρ₀ y * ∫ x : Euc(d),
        ouTransitionDensity T_star y x *
          (q₀_dens x / ouForwardDensity
            (volume.withDensity fun z ↦ ENNReal.ofReal (ρ₀ z)) T_star x) ∂volume := rfl

/-- Unconditional measure-level terminal law representation: for every finite $\mu_0$ and
$\sigma$-finite $q_0$,
`ouGeneratedTerminalMeasure μ₀ q₀ T_star = μ₀.withDensity (ouGeneratedTerminalWeightENNReal ...)`.
-/
theorem ouGeneratedTerminalMeasure_eq_withDensity_ennreal {d : ℕ} (μ₀ q₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] [SFinite q₀] {T_star : ℝ} (hT : 0 < T_star) :
    ouGeneratedTerminalMeasure μ₀ q₀ T_star =
      μ₀.withDensity (ouGeneratedTerminalWeightENNReal μ₀ q₀ T_star) := by
  classical
  have hm_den : Measurable (ouForwardDensity μ₀ T_star) :=
    (continuous_ouForwardDensity μ₀ hT).measurable
  have hm_pair : Measurable (fun p : Euc(d) × Euc(d) ↦ ENNReal.ofReal
      (ouTransitionDensity T_star p.2 p.1 / ouForwardDensity μ₀ T_star p.1)) :=
    (((continuous_ouTransitionDensity_pair hT).measurable.comp measurable_swap).div
      (hm_den.comp measurable_fst)).ennreal_ofReal
  ext A hA
  rw [ouGeneratedTerminalMeasure_def, Measure.bind_apply hA (Kernel.aemeasurable _),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  have hrhs_eq : ∫⁻ y : Euc(d), A.indicator (ouGeneratedTerminalWeightENNReal μ₀ q₀ T_star) y ∂μ₀ =
      ∫⁻ y : Euc(d), ∫⁻ x : Euc(d),
        (if y ∈ A then ENNReal.ofReal
          (ouTransitionDensity T_star y x / ouForwardDensity μ₀ T_star x) else 0) ∂q₀ ∂μ₀ := by
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A
    · simp only [hy, Set.indicator_of_mem, ↓reduceIte, ouGeneratedTerminalWeightENNReal]
    · simp [hy]
  rw [hrhs_eq]
  simp_rw [ouReverseKernel_zero_T_star_eq_withDensity μ₀ hT, withDensity_apply _ hA,
    ← lintegral_indicator hA]
  have hlhs_eq : ∫⁻ x : Euc(d), ∫⁻ y : Euc(d), A.indicator (fun z ↦ ENNReal.ofReal
      (ouTransitionDensity T_star z x / ouForwardDensity μ₀ T_star x)) y ∂μ₀ ∂q₀ =
      ∫⁻ x : Euc(d), ∫⁻ y : Euc(d),
        (if y ∈ A then ENNReal.ofReal
          (ouTransitionDensity T_star y x / ouForwardDensity μ₀ T_star x) else 0) ∂μ₀ ∂q₀ :=
    lintegral_congr fun x ↦ lintegral_congr fun y ↦ by by_cases hy : y ∈ A <;> simp [hy]
  rw [hlhs_eq]
  exact lintegral_lintegral_swap (Measurable.ite (hA.preimage measurable_snd)
    hm_pair measurable_const).aemeasurable

/-- Real-valued weight version of the generated terminal law when the Radon--Nikodym weight is
`q₀`-integrable for all `y`. -/
theorem ouGeneratedTerminalMeasure_eq_withDensity_of_integrable {d : ℕ}
    (μ₀ q₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀] [SFinite q₀] {T_star : ℝ} (hT : 0 < T_star)
    (hint : ∀ y : Euc(d), Integrable
      (fun x ↦ ouTransitionDensity T_star y x / ouForwardDensity μ₀ T_star x) q₀) :
    ouGeneratedTerminalMeasure μ₀ q₀ T_star =
      μ₀.withDensity (fun y ↦ ENNReal.ofReal (ouGeneratedTerminalWeight μ₀ q₀ T_star y)) := by
  rw [ouGeneratedTerminalMeasure_eq_withDensity_ennreal μ₀ q₀ hT]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  exact (ofReal_integral_eq_lintegral_ofReal (hint y) (.of_forall fun x ↦
    div_nonneg (ouTransitionDensity_nonneg T_star y x)
      (ouForwardDensity_nonneg μ₀ T_star x))).symm

/-- Lebesgue-density version of the generated terminal law when $\mu_0 = \rho_0\,\mathrm{d}y$ and
$q_0 = q_{0,\mathrm{dens}}\,\mathrm{d}x$. -/
theorem ouGeneratedTerminalMeasure_eq_withDensity_densities {d : ℕ} {ρ₀ q₀_dens : Euc(d) → ℝ}
    (hρ₀_m : Measurable ρ₀) (hρ₀_nn : ∀ y, 0 ≤ ρ₀ y)
    (hq₀_m : Measurable q₀_dens) (hq₀_nn : ∀ x, 0 ≤ q₀_dens x)
    [IsFiniteMeasure (volume.withDensity fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y))]
    [SFinite (volume.withDensity fun x : Euc(d) ↦ ENNReal.ofReal (q₀_dens x))]
    {T_star : ℝ} (hT : 0 < T_star)
    (hint : ∀ y : Euc(d), Integrable (fun x ↦ ouTransitionDensity T_star y x *
      (q₀_dens x / ouForwardDensity
        (volume.withDensity fun z ↦ ENNReal.ofReal (ρ₀ z)) T_star x)) volume) :
    let μ₀ := volume.withDensity fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y)
    let q₀ := volume.withDensity fun x : Euc(d) ↦ ENNReal.ofReal (q₀_dens x)
    ouGeneratedTerminalMeasure μ₀ q₀ T_star =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (ouGeneratedTerminalDensity ρ₀ q₀_dens T_star y)) := by
  intro μ₀ q₀
  have hwt : ∀ y : Euc(d), ouGeneratedTerminalWeight μ₀ q₀ T_star y =
      ∫ x : Euc(d), ouTransitionDensity T_star y x *
        (q₀_dens x / ouForwardDensity μ₀ T_star x) ∂volume := fun y ↦ by
    rw [ouGeneratedTerminalWeight, integral_withDensity_eq_integral_toReal_smul
      hq₀_m.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hq₀_nn x), smul_eq_mul]; ring)
  have hm_den : Measurable (ouForwardDensity μ₀ T_star) :=
    (continuous_ouForwardDensity μ₀ hT).measurable
  have hm_w : Measurable (fun y : Euc(d) ↦ ouGeneratedTerminalWeight μ₀ q₀ T_star y) := by
    simp_rw [hwt]
    have hm_pair : Measurable (fun p : Euc(d) × Euc(d) ↦
        ouTransitionDensity T_star p.1 p.2 * (q₀_dens p.2 / ouForwardDensity μ₀ T_star p.2)) :=
      (measurable_ouTransitionDensity_pair T_star).mul
        ((hq₀_m.comp measurable_snd).div (hm_den.comp measurable_snd))
    exact hm_pair.stronglyMeasurable.integral_prod_right.measurable
  have hint_q₀ : ∀ y : Euc(d), Integrable
      (fun x ↦ ouTransitionDensity T_star y x / ouForwardDensity μ₀ T_star x) q₀ := fun y ↦ by
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hq₀_m.aemeasurable
      (.of_forall hq₀_nn)]
    exact (hint y).congr (.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul]; ring)
  rw [ouGeneratedTerminalMeasure_eq_withDensity_of_integrable μ₀ q₀ hT hint_q₀,
    ← withDensity_mul volume hρ₀_m.ennreal_ofReal hm_w.ennreal_ofReal]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hρ₀_nn y), hwt y, ouGeneratedTerminalDensity_def]

/-- **Exact terminal recovery**: if $q_0 = \mu_{T_*}$ (`ouForwardMeasure μ₀ T_star`),
then $q(\cdot, T_*) = \mu_0$. -/
theorem ouGeneratedTerminalMeasure_ouForwardMeasure {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≠ 0) {T_star : ℝ} (hT : 0 < T_star) :
    ouGeneratedTerminalMeasure μ₀ (ouForwardMeasure μ₀ T_star) T_star = μ₀ := by
  have h := ouForwardMeasure_bind_ouReverseKernel μ₀ hμ₀ le_rfl hT le_rfl (s₁ := 0)
  simpa [ouGeneratedTerminalMeasure_def, sub_zero, sub_self, ouForwardMeasure_zero] using h

/-- Density-level **exact terminal recovery**: when $q_0$ has density
$\rho(\cdot, T_*) = \mathrm{ouForwardDensity}\ (\mathrm{volume.withDensity}(\rho_0))\ T_*$,
we recover $q(y, T_*) = \rho_0(y)$. -/
theorem ouGeneratedTerminalDensity_ouForwardDensity {d : ℕ} {ρ₀ : Euc(d) → ℝ}
    [IsFiniteMeasure (volume.withDensity fun z : Euc(d) ↦ ENNReal.ofReal (ρ₀ z))]
    (hμ₀ : (volume.withDensity fun z : Euc(d) ↦ ENNReal.ofReal (ρ₀ z)) ≠ 0)
    {T_star : ℝ} (hT : 0 < T_star) (y : Euc(d)) :
    ouGeneratedTerminalDensity ρ₀
        (ouForwardDensity (volume.withDensity fun z ↦ ENNReal.ofReal (ρ₀ z)) T_star) T_star y =
      ρ₀ y := by
  let μ₀ := volume.withDensity fun z : Euc(d) ↦ ENNReal.ofReal (ρ₀ z)
  have heq : (fun x : Euc(d) ↦ ouTransitionDensity T_star y x *
      (ouForwardDensity μ₀ T_star x / ouForwardDensity μ₀ T_star x)) =
      ouTransitionDensity T_star y := funext fun x ↦ by
    rw [div_self (ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ hT x).ne', mul_one]
  rw [ouGeneratedTerminalDensity_def, heq, integral_ouTransitionDensity_eq_one hT y, mul_one]

private lemma integrable_exp_mul_stdGaussPDF (d : ℕ) :
    Integrable (fun x : Euc(d) ↦
      Real.exp ‖x‖ * multivariateGaussianPDFReal (0 : Euc(d)) 1 x) volume := by
  have hS : ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have h_prob : IsProbabilityMeasure
      (volume.withDensity fun x : Euc(d) ↦
        ENNReal.ofReal (multivariateGaussianPDFReal 0 ((2 : ℝ) • 1) x)) := by
    rw [← TauCeti.Probability.multivariateGaussianPDF_def,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS (0 : Euc(d))]
    infer_instance
  have h_int2 : Integrable
      (multivariateGaussianPDFReal (0 : Euc(d)) ((2 : ℝ) • 1)) volume := by
    refine ⟨(measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable, ?_⟩
    have hm : ∫⁻ x : Euc(d),
        ENNReal.ofReal (multivariateGaussianPDFReal 0 ((2 : ℝ) • 1) x) ∂volume = 1 := by
      simpa [withDensity_apply _ MeasurableSet.univ] using
        (h_prob.measure_univ : (volume.withDensity fun x : Euc(d) ↦
          ENNReal.ofReal (multivariateGaussianPDFReal 0 ((2 : ℝ) • 1) x)) Set.univ = 1)
    have hnn : (fun x : Euc(d) ↦ ‖multivariateGaussianPDFReal (0 : Euc(d)) ((2 : ℝ) • 1) x‖ₑ) =
        fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal 0 ((2 : ℝ) • 1) x) := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ x)]
    rw [HasFiniteIntegral, hnn, hm]; exact ENNReal.one_lt_top
  have h2_eq (x : Euc(d)) : multivariateGaussianPDFReal (0 : Euc(d)) ((2 : ℝ) • 1) x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((2 : ℝ) ^ d) ^ (-(1 : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 4) := by
    rw [multivariateGaussianPDFReal_def]
    have hinv : ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
        ((2 : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      simp only [smul_mul_smul, one_mul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
    simp only [Fintype.card_fin, Matrix.det_smul, Matrix.det_one, mul_one,
      hinv, Matrix.toEuclideanLin, map_smul, Matrix.toLpLin_one, sub_zero,
      LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
    congr 2; ring
  have h1_eq (x : Euc(d)) : multivariateGaussianPDFReal (0 : Euc(d)) 1 x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
    rw [multivariateGaussianPDFReal_def]
    simp [Matrix.det_one, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, Fintype.card_fin]
  refine (h_int2.const_mul (Real.exp 1 * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ))).mono'
    ((Real.continuous_exp.comp continuous_norm).aestronglyMeasurable.mul
      (measurable_multivariateGaussianPDFReal 0 1).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  have h_nn : 0 ≤ Real.exp ‖x‖ * multivariateGaussianPDFReal (0 : Euc(d)) 1 x :=
    mul_nonneg (Real.exp_pos _).le (multivariateGaussianPDFReal_nonneg _ _ _)
  rw [Real.norm_of_nonneg h_nn, h1_eq, h2_eq]
  have h_poly : ‖x‖ - ‖x‖ ^ 2 / 2 ≤ 1 - ‖x‖ ^ 2 / 4 := by
    nlinarith [sq_nonneg (‖x‖ / 2 - 1)]
  have h_exp : Real.exp ‖x‖ * Real.exp (-‖x‖ ^ 2 / 2) ≤ Real.exp 1 * Real.exp (-‖x‖ ^ 2 / 4) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpow : ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ d) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity),
      show (1 / 2 : ℝ) + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  calc Real.exp ‖x‖ * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
      = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.exp ‖x‖ * Real.exp (-‖x‖ ^ 2 / 2)) := by ring
    _ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.exp 1 * Real.exp (-‖x‖ ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left h_exp (by positivity)
    _ = (Real.exp 1 * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ)) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ((2 : ℝ) ^ d) ^ (-(1 : ℝ) / 2) *
            Real.exp (-‖x‖ ^ 2 / 4)) := by
        calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.exp 1 * Real.exp (-‖x‖ ^ 2 / 4))
            = (2 * Real.pi) ^ (-(d : ℝ) / 2) * 1 * (Real.exp 1 * Real.exp (-‖x‖ ^ 2 / 4)) := by
              rw [mul_one]
          _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) *
                (((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ d) ^ (-(1 : ℝ) / 2)) *
                (Real.exp 1 * Real.exp (-‖x‖ ^ 2 / 4)) := by rw [hpow]
          _ = _ := by ring

private lemma exists_pos_closedBall_measure {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) :
    ∃ R : ℝ, 0 ≤ R ∧ 0 < μ₀.real (Metric.closedBall 0 R) := by
  have h_univ : (⋃ n : ℕ, Metric.closedBall (0 : Euc(d)) n) = Set.univ := by
    ext z; simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ,
      iff_true]
    exact exists_nat_ge ‖z‖
  by_contra! h_le
  have h0 : ∀ n : ℕ, μ₀ (Metric.closedBall (0 : Euc(d)) n) = 0 := fun n ↦ by
    have hr0 : μ₀.real (Metric.closedBall (0 : Euc(d)) n) = 0 :=
      le_antisymm (h_le (n : ℝ) (Nat.cast_nonneg n)) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top μ₀ _)).mp hr0
  have h_empty : μ₀ Set.univ = 0 := by
    rw [← h_univ]
    exact measure_iUnion_null h0
  exact hμ₀ (Measure.measure_univ_eq_zero.mp h_empty)

private lemma ouTransitionDensity_div_ouForwardDensity_le_of_ball {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {R : ℝ} (hm_pos : 0 < μ₀.real (Metric.closedBall 0 R))
    {t : ℝ} (ht : 0 < t) (y x : Euc(d)) :
    ouTransitionDensity t y x / ouForwardDensity μ₀ t x ≤
      (μ₀.real (Metric.closedBall 0 R))⁻¹ *
        Real.exp ((Real.exp (-t) * (‖y‖ + R) * ‖x‖ + Real.exp (-2 * t) * R ^ 2 / 2) /
          ouVariance t) := by
  have hv : 0 < ouVariance t := ouVariance_pos ht
  let K : ℝ := Real.exp ((Real.exp (-t) * (‖y‖ + R) * ‖x‖ + Real.exp (-2 * t) * R ^ 2 / 2) /
    ouVariance t)
  have hK_pos : 0 < K := Real.exp_pos _
  have hpt : ∀ z ∈ Metric.closedBall (0 : Euc(d)) R,
      ouTransitionDensity t y x ≤ K * ouTransitionDensity t z x := fun z hz ↦ by
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hR0 : 0 ≤ R := (norm_nonneg z).trans hzR
    have hdiff_sq :
        ‖x - Real.exp (-t) • z‖ ^ 2 - ‖x - Real.exp (-t) • y‖ ^ 2 ≤
          2 * Real.exp (-t) * (‖y‖ + R) * ‖x‖ + Real.exp (-2 * t) * R ^ 2 := by
      have hsub1 : ‖x - Real.exp (-t) • z‖ ^ 2 =
          ‖x‖ ^ 2 - 2 * Real.exp (-t) * ⟪x, z⟫ + Real.exp (-2 * t) * ‖z‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
          ← Real.exp_nat_mul, inner_smul_right]; ring_nf
      have hsub2 : ‖x - Real.exp (-t) • y‖ ^ 2 =
          ‖x‖ ^ 2 - 2 * Real.exp (-t) * ⟪x, y⟫ + Real.exp (-2 * t) * ‖y‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
          ← Real.exp_nat_mul, inner_smul_right]; ring_nf
      have hin_yz : ⟪x, y - z⟫ ≤ ‖x‖ * (‖y‖ + R) := by
        calc ⟪x, y - z⟫ ≤ |⟪x, y - z⟫| := le_abs_self _
          _ ≤ ‖x‖ * ‖y - z‖ := abs_real_inner_le_norm x (y - z)
          _ ≤ ‖x‖ * (‖y‖ + R) := mul_le_mul_of_nonneg_left
              (by linarith [norm_sub_le y z]) (norm_nonneg _)
      have hz2 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzR 2
      rw [hsub1, hsub2]
      have h_id : 2 * Real.exp (-t) * ⟪x, y⟫ - 2 * Real.exp (-t) * ⟪x, z⟫ =
          2 * Real.exp (-t) * ⟪x, y - z⟫ := by rw [inner_sub_right]; ring
      nlinarith [Real.exp_pos (-t), Real.exp_pos (-2 * t), sq_nonneg ‖y‖]
    have hexp_le :
        Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) ≤
          K * Real.exp (-‖x - Real.exp (-t) • z‖ ^ 2 / (2 * ouVariance t)) := by
      dsimp only [K]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiv := div_le_div_of_nonneg_right hdiff_sq (show 0 ≤ 2 * ouVariance t by positivity)
      rw [sub_div] at hdiv
      have h_lhs_eq : (Real.exp (-t) * (‖y‖ + R) * ‖x‖ + Real.exp (-2 * t) * R ^ 2 / 2) /
          ouVariance t + -‖x - Real.exp (-t) • z‖ ^ 2 / (2 * ouVariance t) =
          (2 * Real.exp (-t) * (‖y‖ + R) * ‖x‖ + Real.exp (-2 * t) * R ^ 2) / (2 * ouVariance t) -
            ‖x - Real.exp (-t) • z‖ ^ 2 / (2 * ouVariance t) := by ring
      rw [neg_div]
      linarith
    rw [ouTransitionDensity_of_pos ht, ouTransitionDensity_of_pos ht]
    calc (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t))
        ≤ (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
            (K * Real.exp (-‖x - Real.exp (-t) • z‖ ^ 2 / (2 * ouVariance t))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = K * ((2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖x - Real.exp (-t) • z‖ ^ 2 / (2 * ouVariance t))) := by ring
  have hint_ball : IntegrableOn (ouTransitionDensity t · x) (Metric.closedBall 0 R) μ₀ :=
    (integrable_ouTransitionDensity_left μ₀ ht x).integrableOn
  have hm_int : ∫ z in Metric.closedBall 0 R, ouTransitionDensity t y x ∂μ₀ ≤
      ∫ z in Metric.closedBall 0 R, K * ouTransitionDensity t z x ∂μ₀ :=
    setIntegral_mono_on (integrableOn_const (measure_ne_top μ₀ _)) (hint_ball.const_mul K)
      measurableSet_closedBall hpt
  have hm_eq : ∫ z in Metric.closedBall 0 R, ouTransitionDensity t y x ∂μ₀ =
      μ₀.real (Metric.closedBall 0 R) * ouTransitionDensity t y x := by
    simp [smul_eq_mul]
  have hle_fwd : ∫ z in Metric.closedBall 0 R, ouTransitionDensity t z x ∂μ₀ ≤
      ouForwardDensity μ₀ t x := by
    rw [ouForwardDensity_apply]
    exact setIntegral_le_integral (integrable_ouTransitionDensity_left μ₀ ht x)
      (.of_forall fun z ↦ ouTransitionDensity_nonneg t z x)
  rw [hm_eq, integral_const_mul] at hm_int
  have h_fin : μ₀.real (Metric.closedBall 0 R) * ouTransitionDensity t y x ≤
      K * ouForwardDensity μ₀ t x :=
    hm_int.trans (mul_le_mul_of_nonneg_left hle_fwd hK_pos.le)
  have hfwd_pos : 0 < ouForwardDensity μ₀ t x := by
    have : 0 < μ₀.real (Metric.closedBall 0 R) * ouTransitionDensity t y x :=
      mul_pos hm_pos (ouTransitionDensity_pos ht y x)
    nlinarith [div_pos this hK_pos]
  rw [div_le_iff₀ hfwd_pos]
  calc ouTransitionDensity t y x
      = (μ₀.real (Metric.closedBall 0 R))⁻¹ *
          (μ₀.real (Metric.closedBall 0 R) * ouTransitionDensity t y x) := by
        field_simp [hm_pos.ne']
    _ ≤ (μ₀.real (Metric.closedBall 0 R))⁻¹ * (K * ouForwardDensity μ₀ t x) :=
        mul_le_mul_of_nonneg_left h_fin (inv_nonneg.mpr hm_pos.le)
    _ = ((μ₀.real (Metric.closedBall 0 R))⁻¹ * K) * ouForwardDensity μ₀ t x := by ring

/-- **Pointwise large-$T_*$ convergence of the Radon--Nikodym weight**:
for any probability measure $\mu_0$ on $\mathbb{R}^d$ and any nonnegative probability density
$q_{0,\mathrm{dens}}$ satisfying an exponential moment bound
`Integrable (fun x ↦ Real.exp (r * ‖x‖) * q₀_dens x) volume` for some $r > 0$,
$$\int_{x \in \mathbb{R}^d} p_{T_*}(y, x)\,\frac{q_{0,\mathrm{dens}}(x)}{\rho(x, T_*)}
\,\mathrm{d}x \xrightarrow{T_* \to +\infty} 1.$$ -/
theorem tendsto_ouGeneratedTerminalWeight_dens_atTop {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] {q₀_dens : Euc(d) → ℝ} (hq₀_m : Measurable q₀_dens)
    (hq₀_nn : ∀ x, 0 ≤ q₀_dens x) (hq₀_int : ∫ x : Euc(d), q₀_dens x ∂volume = 1)
    {r : ℝ} (hr : 0 < r)
    (hq₀_exp : Integrable (fun x : Euc(d) ↦ Real.exp (r * ‖x‖) * q₀_dens x) volume)
    (y : Euc(d)) :
    Tendsto (fun T_star : ℝ ↦ ∫ x : Euc(d),
        ouTransitionDensity T_star y x * (q₀_dens x / ouForwardDensity μ₀ T_star x) ∂volume)
      atTop (𝓝 1) := by
  obtain ⟨R, hR0, hm_pos⟩ := exists_pos_closedBall_measure μ₀ (IsProbabilityMeasure.ne_zero μ₀)
  have h_et : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h_e2t : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (by norm_num : (-2 : ℝ) < 0) tendsto_id)
  have h_var : Tendsto ouVariance atTop (𝓝 1) := by
    have h1' : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h_e2t
    rwa [show (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) = ouVariance from
      (funext ouVariance_apply).symm, sub_zero] at h1'
  have h_slope : Tendsto (fun t : ℝ ↦ Real.exp (-t) * (‖y‖ + R) / ouVariance t) atTop (𝓝 0) := by
    have h0 := ((h_et.mul (tendsto_const_nhds (x := ‖y‖ + R))).div h_var one_ne_zero)
    simpa [Pi.div_def] using h0
  have h_ev : ∀ᶠ t : ℝ in atTop,
      1 ≤ t ∧ Real.exp (-t) * (‖y‖ + R) / ouVariance t ≤ r :=
    (eventually_ge_atTop (1 : ℝ)).and (h_slope.eventually (Iic_mem_nhds hr))
  let C₀ : ℝ := (μ₀.real (Metric.closedBall 0 R))⁻¹ *
    Real.exp (R ^ 2 / (2 * ouVariance 1))
  let bound : Euc(d) → ℝ := fun x ↦ C₀ * (Real.exp (r * ‖x‖) * q₀_dens x)
  rw [← hq₀_int]
  refine tendsto_integral_filter_of_dominated_convergence (bound := bound) ?_ ?_
    (hq₀_exp.const_mul C₀) (.of_forall fun x ↦ ?_)
  · refine Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun t ht ↦ ?_
    exact ((continuous_ouTransitionDensity_right ht y).measurable.mul
      (hq₀_m.div (continuous_ouForwardDensity μ₀ ht).measurable)).aestronglyMeasurable
  · refine Eventually.mono h_ev fun t ⟨ht1, htr⟩ ↦ .of_forall fun x ↦ ?_
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have h_nn : 0 ≤ ouTransitionDensity t y x * (q₀_dens x / ouForwardDensity μ₀ t x) :=
      mul_nonneg (ouTransitionDensity_nonneg t y x)
        (div_nonneg (hq₀_nn x) (ouForwardDensity_nonneg μ₀ t x))
    rw [Real.norm_of_nonneg h_nn, mul_div_left_comm]
    have h_rat := ouTransitionDensity_div_ouForwardDensity_le_of_ball μ₀ hm_pos ht y x
    have hv1 : ouVariance 1 ≤ ouVariance t := by
      simp only [ouVariance_apply, sub_le_sub_iff_left]
      exact Real.exp_le_exp.mpr (by linarith)
    have h_const : Real.exp (-2 * t) * R ^ 2 / 2 / ouVariance t ≤
        R ^ 2 / (2 * ouVariance 1) := by
      have he1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hnum : Real.exp (-2 * t) * R ^ 2 ≤ 1 * R ^ 2 :=
        mul_le_mul_of_nonneg_right he1 (sq_nonneg R)
      rw [one_mul] at hnum
      calc Real.exp (-2 * t) * R ^ 2 / 2 / ouVariance t
          = Real.exp (-2 * t) * R ^ 2 / (2 * ouVariance t) := by ring
        _ ≤ R ^ 2 / (2 * ouVariance 1) := div_le_div₀ (sq_nonneg R) hnum
            (mul_pos two_pos (ouVariance_pos one_pos))
            (mul_le_mul_of_nonneg_left hv1 zero_le_two)
    have h_lin : Real.exp (-t) * (‖y‖ + R) * ‖x‖ / ouVariance t ≤ r * ‖x‖ := by
      rw [show Real.exp (-t) * (‖y‖ + R) * ‖x‖ / ouVariance t =
          (Real.exp (-t) * (‖y‖ + R) / ouVariance t) * ‖x‖ by ring]
      exact mul_le_mul_of_nonneg_right htr (norm_nonneg x)
    have h_exp_le :
        Real.exp ((Real.exp (-t) * (‖y‖ + R) * ‖x‖ + Real.exp (-2 * t) * R ^ 2 / 2) /
          ouVariance t) ≤ Real.exp (R ^ 2 / (2 * ouVariance 1)) * Real.exp (r * ‖x‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [add_div]; linarith
    have h_tot : ouTransitionDensity t y x / ouForwardDensity μ₀ t x ≤ C₀ * Real.exp (r * ‖x‖) := by
      refine h_rat.trans ?_
      dsimp only [C₀]
      calc (μ₀.real (Metric.closedBall 0 R))⁻¹ *
            Real.exp ((Real.exp (-t) * (‖y‖ + R) * ‖x‖ + Real.exp (-2 * t) * R ^ 2 / 2) /
              ouVariance t)
          ≤ (μ₀.real (Metric.closedBall 0 R))⁻¹ *
              (Real.exp (R ^ 2 / (2 * ouVariance 1)) * Real.exp (r * ‖x‖)) :=
            mul_le_mul_of_nonneg_left h_exp_le (inv_nonneg.mpr hm_pos.le)
        _ = C₀ * Real.exp (r * ‖x‖) := by ring
    dsimp only [bound]
    calc q₀_dens x * (ouTransitionDensity t y x / ouForwardDensity μ₀ t x)
        ≤ q₀_dens x * (C₀ * Real.exp (r * ‖x‖)) :=
          mul_le_mul_of_nonneg_left h_tot (hq₀_nn x)
      _ = C₀ * (Real.exp (r * ‖x‖) * q₀_dens x) := by ring
  · have h_dirac : Tendsto (fun T_star : ℝ ↦ ouTransitionDensity T_star y x) atTop
        (𝓝 (multivariateGaussianPDFReal (0 : Euc(d)) 1 x)) := by
      simpa [ouForwardDensity_apply] using
        tendsto_ouForwardDensity_atTop (Measure.dirac y) x
    have h_fwd : Tendsto (fun T_star : ℝ ↦ ouForwardDensity μ₀ T_star x) atTop
        (𝓝 (multivariateGaussianPDFReal (0 : Euc(d)) 1 x)) :=
      tendsto_ouForwardDensity_atTop μ₀ x
    have hpdf_pos : 0 < multivariateGaussianPDFReal (0 : Euc(d)) 1 x :=
      multivariateGaussianPDFReal_pos (by simp : (0 : ℝ) < (1 : Matrix (Fin d) (Fin d) ℝ).det) 0 x
    have h_div : Tendsto (fun T_star : ℝ ↦ q₀_dens x / ouForwardDensity μ₀ T_star x) atTop
        (𝓝 (q₀_dens x / multivariateGaussianPDFReal (0 : Euc(d)) 1 x)) :=
      tendsto_const_nhds.div h_fwd hpdf_pos.ne'
    simpa only [mul_div_cancel₀ _ hpdf_pos.ne'] using h_dirac.mul h_div

/-- **Pointwise large-$T_*$ convergence**: for any probability density $\rho_0$ (inducing
$\mu_0 = \mathrm{volume.withDensity}(\rho_0)$) and any $q_{0,\mathrm{dens}}$ with an exponential
moment, $q(y, T_*) \to \rho_0(y)$ pointwise as $T_* \to +\infty$. -/
theorem tendsto_ouGeneratedTerminalDensity_atTop {d : ℕ} {ρ₀ : Euc(d) → ℝ}
    [IsProbabilityMeasure (volume.withDensity fun z : Euc(d) ↦ ENNReal.ofReal (ρ₀ z))]
    {q₀_dens : Euc(d) → ℝ} (hq₀_m : Measurable q₀_dens)
    (hq₀_nn : ∀ x, 0 ≤ q₀_dens x) (hq₀_int : ∫ x : Euc(d), q₀_dens x ∂volume = 1)
    {r : ℝ} (hr : 0 < r)
    (hq₀_exp : Integrable (fun x : Euc(d) ↦ Real.exp (r * ‖x‖) * q₀_dens x) volume)
    (y : Euc(d)) :
    Tendsto (fun T_star : ℝ ↦ ouGeneratedTerminalDensity ρ₀ q₀_dens T_star y)
      atTop (𝓝 (ρ₀ y)) := by
  let μ₀ := volume.withDensity fun z : Euc(d) ↦ ENNReal.ofReal (ρ₀ z)
  simpa only [ouGeneratedTerminalDensity_def, mul_one] using
    (tendsto_ouGeneratedTerminalWeight_dens_atTop μ₀ hq₀_m hq₀_nn hq₀_int hr hq₀_exp y).const_mul
      (ρ₀ y)

/-- **Pointwise large-$T_*$ convergence for standard Gaussian initialization
$q_0 = \mathcal{N}(0, \mathrm{Id})$**: for any probability density $\rho_0$,
$q(y, T_*) \to \rho_0(y)$ as $T_* \to +\infty$. -/
theorem tendsto_ouGeneratedTerminalDensity_stdGaussian_atTop {d : ℕ} {ρ₀ : Euc(d) → ℝ}
    [IsProbabilityMeasure (volume.withDensity fun z : Euc(d) ↦ ENNReal.ofReal (ρ₀ z))]
    (y : Euc(d)) :
    Tendsto (fun T_star : ℝ ↦
        ouGeneratedTerminalDensity ρ₀ (multivariateGaussianPDFReal 0 1) T_star y)
      atTop (𝓝 (ρ₀ y)) := by
  have hint_one : ∫ x : Euc(d), multivariateGaussianPDFReal (0 : Euc(d)) 1 x ∂volume = 1 := by
    have hS : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
    have h_prob : IsProbabilityMeasure
        (volume.withDensity fun x : Euc(d) ↦
          ENNReal.ofReal (multivariateGaussianPDFReal 0 1 x)) := by
      rw [← TauCeti.Probability.multivariateGaussianPDF_def,
        ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS (0 : Euc(d))]
      infer_instance
    have hm : (volume.withDensity fun x : Euc(d) ↦
        ENNReal.ofReal (multivariateGaussianPDFReal 0 1 x)) Set.univ = 1 :=
      h_prob.measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hm
    have hint : Integrable (multivariateGaussianPDFReal (0 : Euc(d)) 1) volume := by
      refine ⟨(measurable_multivariateGaussianPDFReal 0 1).aestronglyMeasurable, ?_⟩
      have hnn : (fun x : Euc(d) ↦ ‖multivariateGaussianPDFReal (0 : Euc(d)) 1 x‖ₑ) =
          fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal 0 1 x) := funext fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ x)]
      rw [HasFiniteIntegral, hnn, hm]; exact ENNReal.one_lt_top
    rw [← ENNReal.ofReal_eq_one,
      ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall (multivariateGaussianPDFReal_nonneg 0 1))]
    exact hm
  have hexp : Integrable (fun x : Euc(d) ↦
      Real.exp (1 * ‖x‖) * multivariateGaussianPDFReal (0 : Euc(d)) 1 x) volume := by
    simpa only [one_mul] using integrable_exp_mul_stdGaussPDF d
  exact tendsto_ouGeneratedTerminalDensity_atTop (ρ₀ := ρ₀)
    (measurable_multivariateGaussianPDFReal 0 1) (multivariateGaussianPDFReal_nonneg 0 1)
    hint_one one_pos hexp y

/-- **Absolute continuity**: for any finite $\mu_0$, $\sigma$-finite $q_0$, and $T_* > 0$,
`ouGeneratedTerminalMeasure μ₀ q₀ T_star ≪ μ₀`. -/
theorem ouGeneratedTerminalMeasure_absolutelyContinuous {d : ℕ} (μ₀ q₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] [SFinite q₀] {T_star : ℝ} (hT : 0 < T_star) :
    ouGeneratedTerminalMeasure μ₀ q₀ T_star ≪ μ₀ := by
  rw [ouGeneratedTerminalMeasure_eq_withDensity_ennreal μ₀ q₀ hT]
  exact MeasureTheory.withDensity_absolutelyContinuous _ _

/-- **Support containment**: $\mathrm{Supp}(q(\cdot, T_*)) \subseteq \mathrm{Supp}(\mu_0)$. -/
theorem support_ouGeneratedTerminalMeasure_subset {d : ℕ} (μ₀ q₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] [SFinite q₀] {T_star : ℝ} (hT : 0 < T_star) :
    (ouGeneratedTerminalMeasure μ₀ q₀ T_star).support ⊆ μ₀.support :=
  (ouGeneratedTerminalMeasure_absolutelyContinuous μ₀ q₀ hT).support_mono

/-- **Zero-density inheritance**: if $\rho_0(x) = 0$, then $q(x, T_*) = 0$. -/
theorem ouGeneratedTerminalDensity_eq_zero_of_eq_zero {d : ℕ}
    (ρ₀ q₀_dens : Euc(d) → ℝ) (T_star : ℝ) {x : Euc(d)} (hx : ρ₀ x = 0) :
    ouGeneratedTerminalDensity ρ₀ q₀_dens T_star x = 0 := by
  simp [ouGeneratedTerminalDensity_def, hx]

/-- Generated terminal mixture weight associated to the empirical sample distribution
$\mu_0 = \frac{1}{N} \sum_{i=1}^N \delta_{\mathbf{x}_i}$:
$$\omega_i = \int_{\mathbb{R}^d}
\frac{\exp\big(-\|\mathrm{e}^{-T_*}\mathbf{x}_i - x\|^2 / (2\sigma_{T_*}^2)\big)}
{\sum_{j=1}^N \exp\big(-\|\mathrm{e}^{-T_*}\mathbf{x}_j - x\|^2 / (2\sigma_{T_*}^2)\big)}
\,\mathrm{d}q_0(x).$$ -/
def ouGeneratedDiracWeight {d N : ℕ} (xData : Fin N → Euc(d)) (q₀ : Measure (Euc(d)))
    (T_star : ℝ) (i : Fin N) : ℝ :=
  ∫ x : Euc(d),
    Real.exp (-‖Real.exp (-T_star) • xData i - x‖ ^ 2 / (2 * ouVariance T_star)) /
      ∑ j : Fin N,
        Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 / (2 * ouVariance T_star)) ∂q₀

/-- Nonnegativity of `ouGeneratedDiracWeight`. -/
theorem ouGeneratedDiracWeight_nonneg {d N : ℕ} (xData : Fin N → Euc(d))
    (q₀ : Measure (Euc(d))) (T_star : ℝ) (i : Fin N) :
    0 ≤ ouGeneratedDiracWeight xData q₀ T_star i :=
  integral_nonneg fun _ ↦ div_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

private lemma integrable_ouGeneratedDiracIntegrand {d N : ℕ} [NeZero N] (xData : Fin N → Euc(d))
    (q₀ : Measure (Euc(d))) [IsFiniteMeasure q₀] (T_star : ℝ) (i : Fin N) :
    Integrable (fun x : Euc(d) ↦
      Real.exp (-‖Real.exp (-T_star) • xData i - x‖ ^ 2 / (2 * ouVariance T_star)) /
        ∑ j : Fin N,
          Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 / (2 * ouVariance T_star))) q₀ := by
  have hcont : Continuous (fun x : Euc(d) ↦
      Real.exp (-‖Real.exp (-T_star) • xData i - x‖ ^ 2 / (2 * ouVariance T_star)) /
        ∑ j : Fin N,
          Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 / (2 * ouVariance T_star))) := by
    refine Continuous.div ?_ ?_ (fun x ↦ (Finset.sum_pos (fun j _ ↦ Real.exp_pos _)
      Finset.univ_nonempty).ne')
    · exact Real.continuous_exp.comp
        ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const _)
    · fun_prop
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hnum : 0 ≤ Real.exp (-‖Real.exp (-T_star) • xData i - x‖ ^ 2 / (2 * ouVariance T_star)) :=
    (Real.exp_pos _).le
  have hden : 0 < ∑ j : Fin N,
      Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 / (2 * ouVariance T_star)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [Real.norm_of_nonneg (div_nonneg hnum hden.le), div_le_one hden]
  exact Finset.single_le_sum
    (f := fun j : Fin N ↦ Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 /
      (2 * ouVariance T_star)))
    (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)

/-- **Convex combination normalization**: for any probability measure $q_0$ and $N \ge 1$,
$\sum_{i=1}^N \omega_i = 1$. -/
theorem sum_ouGeneratedDiracWeight_eq_one {d N : ℕ} [NeZero N] (xData : Fin N → Euc(d))
    (q₀ : Measure (Euc(d))) [IsProbabilityMeasure q₀] (T_star : ℝ) :
    ∑ i : Fin N, ouGeneratedDiracWeight xData q₀ T_star i = 1 := by
  simp_rw [ouGeneratedDiracWeight]
  have h_int_finset : ∀ S : Finset (Fin N),
      Integrable (fun x : Euc(d) ↦ ∑ i ∈ S,
        Real.exp (-‖Real.exp (-T_star) • xData i - x‖ ^ 2 / (2 * ouVariance T_star)) /
          ∑ j : Fin N,
            Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 / (2 * ouVariance T_star))) q₀ := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h_eq : (fun x : Euc(d) ↦ ∑ i ∈ insert a s,
            Real.exp (-‖Real.exp (-T_star) • xData i - x‖ ^ 2 / (2 * ouVariance T_star)) /
              ∑ j : Fin N,
                Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 / (2 * ouVariance T_star))) =
          fun x : Euc(d) ↦
            (Real.exp (-‖Real.exp (-T_star) • xData a - x‖ ^ 2 / (2 * ouVariance T_star)) /
              ∑ j : Fin N,
                Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 / (2 * ouVariance T_star))) +
            (∑ i ∈ s,
              Real.exp (-‖Real.exp (-T_star) • xData i - x‖ ^ 2 / (2 * ouVariance T_star)) /
                ∑ j : Fin N,
                  Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 /
                    (2 * ouVariance T_star))) := by
        ext x; exact Finset.sum_insert ha
      rw [h_eq]
      exact (integrable_ouGeneratedDiracIntegrand xData q₀ T_star a).add ih
  have h_sum_int : ∀ S : Finset (Fin N),
      ∑ i ∈ S, ∫ x : Euc(d),
        Real.exp (-‖Real.exp (-T_star) • xData i - x‖ ^ 2 / (2 * ouVariance T_star)) /
          ∑ j : Fin N,
            Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 / (2 * ouVariance T_star)) ∂q₀ =
      ∫ x : Euc(d), ∑ i ∈ S,
        Real.exp (-‖Real.exp (-T_star) • xData i - x‖ ^ 2 / (2 * ouVariance T_star)) /
          ∑ j : Fin N,
            Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 / (2 * ouVariance T_star)) ∂q₀ := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih,
        ← integral_add (integrable_ouGeneratedDiracIntegrand xData q₀ T_star a) (h_int_finset s)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [Finset.sum_insert ha]
  rw [h_sum_int Finset.univ]
  have h1 : ∀ x : Euc(d),
      ∑ i : Fin N,
        Real.exp (-‖Real.exp (-T_star) • xData i - x‖ ^ 2 / (2 * ouVariance T_star)) /
          ∑ j : Fin N,
            Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 / (2 * ouVariance T_star)) =
        1 := fun x ↦ by
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  rw [integral_congr_ae (.of_forall h1), integral_const, probReal_univ, one_smul]

/-- **Empirical Dirac mixture output**: for the empirical sample measure
$\mu_0 = \frac{1}{N} \sum_{i=1}^N \delta_{\mathbf{x}_i}$
(`TauCeti.Probability.empiricalMeasureOfFintype xData`) and any finite initial law $q_0$,
$q(\cdot, T_*) = \sum_{i=1}^N \omega_i\,\delta_{\mathbf{x}_i}$ with weights
`ouGeneratedDiracWeight xData q₀ T_star i`. -/
theorem ouGeneratedTerminalMeasure_empiricalMeasureOfFintype {d N : ℕ} [NeZero N]
    (xData : Fin N → Euc(d)) (q₀ : Measure (Euc(d))) [IsFiniteMeasure q₀]
    {T_star : ℝ} (hT : 0 < T_star) :
    ouGeneratedTerminalMeasure
        (TauCeti.Probability.empiricalMeasureOfFintype xData : Measure (Euc(d))) q₀ T_star =
      ∑ i : Fin N, ENNReal.ofReal (ouGeneratedDiracWeight xData q₀ T_star i) •
        Measure.dirac (xData i) := by
  let μ₀ : Measure (Euc(d)) :=
    (TauCeti.Probability.empiricalMeasureOfFintype xData : Measure (Euc(d)))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_enn : ((N : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (N : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]
  have h_wt_eq (i : Fin N) :
      ((N : ℕ) : ℝ≥0∞)⁻¹ * ouGeneratedTerminalWeightENNReal μ₀ q₀ T_star (xData i) =
        ENNReal.ofReal (ouGeneratedDiracWeight xData q₀ T_star i) := by
    have h_int := integrable_ouGeneratedDiracIntegrand xData q₀ T_star i
    rw [hN_enn, ouGeneratedTerminalWeightENNReal,
      ← lintegral_const_mul _ (by
        have hm_den : Measurable (ouForwardDensity μ₀ T_star) :=
          (continuous_ouForwardDensity μ₀ hT).measurable
        exact ((continuous_ouTransitionDensity_right hT (xData i)).measurable.div
          hm_den).ennreal_ofReal),
      ouGeneratedDiracWeight]
    calc ∫⁻ x : Euc(d),
          ENNReal.ofReal (N : ℝ)⁻¹ *
            ENNReal.ofReal (ouTransitionDensity T_star (xData i) x / ouForwardDensity μ₀ T_star x)
          ∂q₀
        = ∫⁻ x : Euc(d),
            ENNReal.ofReal
              (Real.exp (-‖Real.exp (-T_star) • xData i - x‖ ^ 2 / (2 * ouVariance T_star)) /
                ∑ j : Fin N,
                  Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 / (2 * ouVariance T_star)))
            ∂q₀ := by
          refine lintegral_congr fun x ↦ ?_
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le),
            ouTransitionDensity_div_ouForwardDensity_eq_explicit μ₀ hT x (xData i)]
          congr 1
          have h_int_μ₀ :
              ∫ z : Euc(d),
                Real.exp (-‖Real.exp (-T_star) • z - x‖ ^ 2 / (2 * ouVariance T_star)) ∂μ₀ =
                (N : ℝ)⁻¹ * ∑ j : Fin N,
                  Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 / (2 * ouVariance T_star)) := by
            have hcont : Continuous (fun z : Euc(d) ↦
                Real.exp (-‖Real.exp (-T_star) • z - x‖ ^ 2 / (2 * ouVariance T_star))) := by
              fun_prop
            simpa [μ₀, Fintype.card_fin, smul_eq_mul] using
              TauCeti.Probability.integral_empiricalMeasureOfFintype (x := xData)
                hcont.stronglyMeasurable
          rw [h_int_μ₀]; field_simp [hN_pos.ne']
      _ = ENNReal.ofReal
            (∫ x : Euc(d),
              Real.exp (-‖Real.exp (-T_star) • xData i - x‖ ^ 2 / (2 * ouVariance T_star)) /
                ∑ j : Fin N,
                  Real.exp (-‖Real.exp (-T_star) • xData j - x‖ ^ 2 / (2 * ouVariance T_star))
              ∂q₀) :=
          (ofReal_integral_eq_lintegral_ofReal h_int (.of_forall fun _ ↦
            div_nonneg (Real.exp_pos _).le
              (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))).symm
  rw [ouGeneratedTerminalMeasure_eq_withDensity_ennreal μ₀ q₀ hT]
  ext A hA
  rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  have hmeas_w : Measurable (ouGeneratedTerminalWeightENNReal μ₀ q₀ T_star) := by
    have hm_den : Measurable (ouForwardDensity μ₀ T_star) :=
      (continuous_ouForwardDensity μ₀ hT).measurable
    have hm_pair : Measurable (fun p : Euc(d) × Euc(d) ↦ ENNReal.ofReal
        (ouTransitionDensity T_star p.1 p.2 / ouForwardDensity μ₀ T_star p.2)) :=
      ((continuous_ouTransitionDensity_pair hT).measurable.div
        (hm_den.comp measurable_snd)).ennreal_ofReal
    exact hm_pair.lintegral_prod_right'
  have hlint := TauCeti.Probability.lintegral_empiricalMeasureOfFintype (x := xData)
    (hmeas_w.indicator hA)
  rw [Fintype.card_fin] at hlint
  rw [show μ₀ = (TauCeti.Probability.empiricalMeasureOfFintype xData : Measure (Euc(d))) from rfl,
    hlint, Finset.mul_sum, ← Measure.sum_fintype, Measure.sum_apply _ hA, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases hi : xData i ∈ A
  · simp only [hi, Set.indicator_of_mem, Pi.one_apply, mul_one]
    exact h_wt_eq i
  · simp [hi]

/-- Support containment for the empirical Dirac mixture:
`(ouGeneratedTerminalMeasure (empiricalMeasureOfFintype xData) q₀ T_star).support ⊆
Set.range xData`. -/
theorem support_ouGeneratedTerminalMeasure_empiricalMeasureOfFintype_subset {d N : ℕ} [NeZero N]
    (xData : Fin N → Euc(d)) (q₀ : Measure (Euc(d))) [IsFiniteMeasure q₀]
    {T_star : ℝ} (hT : 0 < T_star) :
    (ouGeneratedTerminalMeasure
        (TauCeti.Probability.empiricalMeasureOfFintype xData : Measure (Euc(d)))
        q₀ T_star).support ⊆ Set.range xData := by
  have h_eq := ouGeneratedTerminalMeasure_empiricalMeasureOfFintype xData q₀ hT
  rw [h_eq]
  intro y hy
  by_contra hy_not
  have h_open : IsOpen (Set.range xData)ᶜ := (Set.finite_range xData).isClosed.isOpen_compl
  have h_mem : y ∈ (Set.range xData)ᶜ := hy_not
  have h_zero : (∑ i : Fin N, ENNReal.ofReal (ouGeneratedDiracWeight xData q₀ T_star i) •
      Measure.dirac (xData i)) (Set.range xData)ᶜ = 0 := by
    rw [← Measure.sum_fintype, Measure.sum_apply _ h_open.measurableSet, tsum_fintype]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ h_open.measurableSet]
    have hx_not : xData i ∉ (Set.range xData)ᶜ := fun hc ↦ hc ⟨i, rfl⟩
    simp [hx_not]
  have h_small : ∀ᶠ s in (𝓝 y).smallSets,
      (∑ i : Fin N, ENNReal.ofReal (ouGeneratedDiracWeight xData q₀ T_star i) •
        Measure.dirac (xData i)) s = 0 :=
    Filter.eventually_smallSets.mpr ⟨(Set.range xData)ᶜ, h_open.mem_nhds h_mem,
      fun s hs ↦ measure_mono_null hs h_zero⟩
  exact (Measure.notMem_support_iff.mpr h_small) hy

end GeneratedDistributionAndSupport

end Papers.arxiv_2501_17054

end
