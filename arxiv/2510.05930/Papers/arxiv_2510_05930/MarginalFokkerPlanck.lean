module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Bamberger, Iolo Jones, Dennis Duncan,
   Michael M. Bronstein, Pierre Vandergheynst, Adam Gosztolai, "Carré du champ flow matching:
   better quality-generalisation tradeoff in generative models", arXiv:2510.05930 (v2),
   https://arxiv.org/abs/2510.05930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.FokkerPlanckPotential
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2510_05930.FlowMatching
public import Papers.arxiv_2510_05930.FokkerPlanckDirichlet
public import Papers.arxiv_2510_05930.MarginalFokkerPlanckKernel
public import Papers.arxiv_2510_05930.MarginalFokkerPlanckBayes
public import Papers.arxiv_2510_05930.MarginalFokkerPlanckCalculus

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Marginal Fokker–Planck PDE via Bayes Marginalization (`\ref{eq:diffusion}`)

This module proves the marginal Fokker–Planck PDE `\ref{eq:diffusion}` of Section 3.1 (L266)
and Appendix D (L809–811, L875–884) of `arXiv:2510.05930v2` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2510_05930.fokkerPlanckOperator_marginalDensity_eq_integral`,
  `marginalFokkerPlanck_hasDerivWithinAt_Ico`: integral identity for `L^* p_t(x)` and half-open
  `[0, 1)` marginal Fokker–Planck PDE together with `marginalPath`, `bayesJointMeasure`, and
  Bayes conditional expectations `\mathbb{E}_\nu[X_1 \mid X_t]` and
  `\mathbb{E}_\nu[\dot{\Sigma}_t(X_1) \mid X_t]`.
- `Papers.arxiv_2510_05930.marginalFokkerPlanck_mem_Ioo`,
  `marginalFokkerPlanck_mem_Ioo_of_posSemidef_memLp`, `marginalFokkerPlanck_of_bdd`: two-sided
  `(0, 1)` and `[0, 1)` marginal PDE regimes under polynomial domination, `MemLp` (`id ∈ L⁴`,
  `Γ ∈ L²`), and bounded-covariance conditions.
- `Papers.arxiv_2510_05930.marginalFokkerPlanck_empirical`,
  `marginalFokkerPlanck_empirical_bayes`: unconditional empirical-mixture PDE on `[0, 1)` and
  Bayes specialization.
- `Papers.arxiv_2510_05930.marginalFokkerPlanck_gaussian_witness`,
  `marginalFokkerPlanck_empirical_fin2_witness`: non-vacuity witnesses on unbounded Gaussian and
  rank-1 singular empirical data.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2510_05930

section MarginalPdeRegimes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise integral representation of `fokkerPlanckOperator` applied to `marginalDensity ν Γ t`.
-/
theorem fokkerPlanckOperator_marginalDensity_eq_integral {ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure ν] {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hdom : Integrable
      (fun x₁ ↦ (1 + ‖x₁‖ ^ 2) * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)) ν)
    (x : ι → ℝ) :
    ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t) (marginalDiffusion ν Γ t)
        (marginalDensity ν Γ t) x =
      ∫ x₁, cdcCondKernelTimeDeriv Γ t x₁ x ∂ν := by
  have hint_id : Integrable id ν :=
    integrable_id_of_mul_nonneg (fun x₁ ↦ sq_nonneg _) hdom
  have hc1_meas : ∀ α : ι, Measurable (fun x₁ : ι → ℝ ↦ x₁ α) := fun α ↦ measurable_pi_apply α
  have hc1_int : ∀ α : ι, Integrable (fun x₁ : ι → ℝ ↦ |x₁ α| * (1 + ‖x₁‖)) ν := fun α ↦ by
    refine (hdom.const_mul 2).mono
      ((continuous_abs.measurable.comp (hc1_meas α)).mul
        (measurable_const.add measurable_id.norm)).aestronglyMeasurable
      (ae_of_all ν fun x₁ ↦ ?_)
    have h1 : |x₁ α| * (1 + ‖x₁‖) ≤ 2 * (1 + ‖x₁‖ ^ 2) := by
      have hx : |x₁ α| ≤ ‖x₁‖ := norm_le_pi_norm x₁ α
      nlinarith [norm_nonneg x₁, sq_nonneg (‖x₁‖ - 1)]
    have h2 : (1 : ℝ) ≤ 1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg (x₁ α)) (add_nonneg zero_le_one (norm_nonneg x₁))),
      Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg zero_le_two
        (mul_nonneg (add_nonneg zero_le_one (sq_nonneg ‖x₁‖))
          (add_nonneg zero_le_one (sq_nonneg ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖))))]
    exact h1.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) h2)
      (by norm_num))
  have hc2_meas : ∀ α β : ι, Measurable (fun x₁ : ι → ℝ ↦ cdcCondCovDeriv (Γ x₁) t α β) :=
    fun α β ↦ (Matrix.measurable_apply (i := α) (j := β)).comp (measurable_cdcCondCovDeriv hΓm t)
  have hc2_int : ∀ α β : ι,
      Integrable (fun x₁ : ι → ℝ ↦ |cdcCondCovDeriv (Γ x₁) t α β| * (1 + ‖x₁‖ ^ 2)) ν :=
    fun α β ↦ by
      let D : ℝ := 12 * (Fintype.card ι : ℝ)
      have hD_nn : 0 ≤ D := by positivity
      have ht_abs : |t| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine (hdom.const_mul D).mono
        ((continuous_abs.measurable.comp (hc2_meas α β)).mul
          (measurable_const.add (measurable_id.norm.pow_const 2))).aestronglyMeasurable
        (ae_of_all ν fun x₁ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity)),
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD_nn (mul_nonneg (by positivity)
          (by positivity)))]
      calc |cdcCondCovDeriv (Γ x₁) t α β| * (1 + ‖x₁‖ ^ 2)
          ≤ (D * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)) * (1 + ‖x₁‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (norm_cdcCondCovDeriv_le ht_abs α β) (by positivity)
        _ = D * ((1 + ‖x₁‖ ^ 2) * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)) := by ring
  have hdrift_fun : ∀ α : ι, (fun y ↦ marginalDrift ν Γ t y α * marginalDensity ν Γ t y) =
      fun y ↦ ∫ x₁, x₁ α * cdcCondKernel Γ t x₁ y ∂ν := fun α ↦
    funext fun y ↦ marginalDrift_mul_marginalDensity hΓm ht0 ht1 hint_id y α
  have hdiff_fun : ∀ α β : ι,
      (fun y ↦ marginalDiffusion ν Γ t y α β * marginalDensity ν Γ t y) =
      fun y ↦ ∫ x₁, cdcCondCovDeriv (Γ x₁) t α β * cdcCondKernel Γ t x₁ y ∂ν := fun α β ↦
    funext fun y ↦ marginalDiffusion_mul_marginalDensity hΓm ht0 ht1 y α β
  have hpart1 : ∀ α : ι,
      Integrable (fun x₁ ↦ coordPartial α (fun z ↦ x₁ α * cdcCondKernel Γ t x₁ z) x) ν ∧
      coordPartial α (fun y ↦ marginalDrift ν Γ t y α * marginalDensity ν Γ t y) x =
        ∫ x₁, coordPartial α (fun z ↦ x₁ α * cdcCondKernel Γ t x₁ z) x ∂ν := fun α ↦ by
    rw [hdrift_fun α]
    exact coordPartial_integral_cdcCondKernel hΓm ht0 ht1 (hc1_meas α) (hc1_int α) x α
  have hpart2 : ∀ α β : ι,
      Integrable (fun x₁ ↦ coordPartial α (coordPartial β
        (fun z ↦ cdcCondCovDeriv (Γ x₁) t α β * cdcCondKernel Γ t x₁ z)) x) ν ∧
      coordPartial α (coordPartial β
        (fun y ↦ marginalDiffusion ν Γ t y α β * marginalDensity ν Γ t y)) x =
        ∫ x₁, coordPartial α (coordPartial β
          (fun z ↦ cdcCondCovDeriv (Γ x₁) t α β * cdcCondKernel Γ t x₁ z)) x ∂ν := fun α β ↦ by
    rw [hdiff_fun α β]
    exact coordPartial_coordPartial_integral_cdcCondKernel hΓm ht0 ht1 (hc2_meas α β)
      (hc2_int α β) x α β
  rw [ProbabilityTheory.fokkerPlanckOperator_apply]
  have hs1 :
      -(∑ α : ι, coordPartial α (fun y ↦ marginalDrift ν Γ t y α * marginalDensity ν Γ t y) x) =
      ∫ x₁, -(∑ α : ι, coordPartial α (fun z ↦ x₁ α * cdcCondKernel Γ t x₁ z) x) ∂ν := by
    simp_rw [fun α ↦ (hpart1 α).2]
    rw [← integral_finsetSum Finset.univ (fun α _ ↦ (hpart1 α).1), ← integral_neg]
  have hs2 : (1 / 2 : ℝ) * ∑ α : ι, ∑ β : ι, coordPartial α (coordPartial β
        (fun y ↦ marginalDiffusion ν Γ t y α β * marginalDensity ν Γ t y)) x =
      ∫ x₁, (1 / 2 : ℝ) * ∑ α : ι, ∑ β : ι, coordPartial α (coordPartial β
        (fun z ↦ cdcCondCovDeriv (Γ x₁) t α β * cdcCondKernel Γ t x₁ z)) x ∂ν := by
    simp_rw [fun α β ↦ (hpart2 α β).2]
    have hinner : ∀ α : ι, Integrable (fun x₁ ↦ ∑ β : ι, coordPartial α (coordPartial β
        (fun z ↦ cdcCondCovDeriv (Γ x₁) t α β * cdcCondKernel Γ t x₁ z)) x) ν := fun α ↦
      integrable_finsetSum Finset.univ fun β _ ↦ (hpart2 α β).1
    simp_rw [← integral_finsetSum Finset.univ (fun β _ ↦ (hpart2 _ β).1)]
    rw [← integral_finsetSum Finset.univ (fun α _ ↦ hinner α), ← integral_const_mul]
  rw [hs1, hs2, ← integral_add]
  · refine integral_congr_ae (ae_of_all ν fun x₁ ↦ ?_)
    exact cdcCondKernel_fokkerPlanck Γ x₁ ht0 ht1 x
  · exact (integrable_finsetSum Finset.univ fun α _ ↦ (hpart1 α).1).neg
  · exact (integrable_finsetSum Finset.univ fun α _ ↦
      integrable_finsetSum Finset.univ fun β _ ↦ (hpart2 α β).1).const_mul _

/-- **Marginal Fokker–Planck PDE (`\ref{eq:diffusion}`, Sec 3.1 L266, App D L809–811, L875–884)**:
for `t ∈ [0, 1)`, measurable `Γ`, and any probability distribution `ν` satisfying the polynomial
growth condition `(1 + ‖x₁‖^2)(1 + ‖\Gamma(x₁)^{1/2}‖_F^2) ∈ L¹(ν)`, the marginal density
`p_t(x) = \int p_t(x \mid x_1)\,\nu(dx_1)` is strictly positive everywhere and solves
`\partial_t p_t(x) = -\nabla\cdot(u_t(x) p_t(x)) +
\frac{1}{2}\sum_{q,r}\partial_q\partial_r(A_t(x)_{qr} p_t(x))`
within `[0, 1)`, where `u_t = \mathbb{E}_\nu[X_1 \mid X_t]` and
`A_t = \mathbb{E}_\nu[\dot{\Sigma}_t(X_1) \mid X_t]` under `bayesJointMeasure`. -/
theorem marginalFokkerPlanck_hasDerivWithinAt_Ico {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hdom : Integrable
      (fun x₁ ↦ (1 + ‖x₁‖ ^ 2) * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)) ν)
    (x : ι → ℝ) :
    0 < marginalDensity ν Γ t x ∧
      HasDerivWithinAt (fun s ↦ marginalDensity ν Γ s x)
        (ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
          (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x)
        (Ico 0 1) t ∧
      derivWithin (fun s ↦ marginalDensity ν Γ s x) (Ico 0 1) t =
        ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
          (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x ∧
      (marginalPath ν (fun x₁ ↦ (cdcCondPath (Γ x₁) t (WithLp.toLp 2 x₁)).map WithLp.ofLp) =
        (bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd) ∧
      ((bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd =
        volume.withDensity (fun y ↦ ENNReal.ofReal (marginalDensity ν Γ t y))) ∧
      (let P := bayesJointMeasure ν volume (cdcCondKernel Γ t);
        (P[fun z ↦ z.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
          fun z ↦ marginalDrift ν Γ t z.2) ∧
        (P[fun z q r ↦ cdcCondCovDeriv (Γ z.1) t q r |
            MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
          fun z q r ↦ marginalDiffusion ν Γ t z.2 q r)) := by
  have hint_id : Integrable id ν :=
    integrable_id_of_mul_nonneg (fun x₁ ↦ sq_nonneg _) hdom
  have hsqrt_sq_meas : Measurable (fun x₁ ↦ ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2) :=
    (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
      (Matrix.measurable_apply (i := a) (j := b)).comp
        (Matrix.measurable_cfc_sqrt.comp hΓm)).norm.pow_const 2
  have hint_frob : Integrable (fun x₁ ↦ 1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2) ν :=
    integrable_one_add_of_mul_nonneg hsqrt_sq_meas (fun x₁ ↦ sq_nonneg _) hdom
  let r₀ : ℝ := (1 - t) / 2
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * r₀ ^ (-(Fintype.card ι : ℝ)) *
    (6 * (Fintype.card ι : ℝ) ^ 3 * r₀⁻¹ ^ 2 +
      2 * (Fintype.card ι : ℝ) ^ 2 * r₀⁻¹ ^ 2 * (‖x‖ + 2) +
      12 * (Fintype.card ι : ℝ) ^ 5 * r₀⁻¹ ^ 4 * (‖x‖ + 2) ^ 2)
  have hs_mem : ∀ s ∈ Icc (t / 2) ((t + 1) / 2), 0 ≤ s ∧ s < 1 ∧ r₀ ≤ 1 - s ∧ |s| ≤ 2 :=
    fun s hs ↦ by
      refine ⟨by linarith [hs.1], by linarith [hs.2], ?_,
        abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
      dsimp only [r₀]; linarith [hs.2]
  have hlow_s : ∀ s ∈ Icc (t / 2) ((t + 1) / 2), ∀ x₁ (v : ι → ℝ),
      r₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (cdcSqrtFactor (Γ x₁) s *ᵥ v) := fun s hs x₁ v ↦ by
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    exact (mul_le_mul_of_nonneg_right (hs_mem s hs).2.2.1 hvv).trans
      (cdcSqrtFactor_lower_of_nonneg (hs_mem s hs).1 v)
  have htd := hasDerivWithinAt_integral_Ico_of_deriv_le (ν := ν)
    (F := fun s x₁ ↦ cdcCondKernel Γ s x₁ x)
    (F' := fun s x₁ ↦ cdcCondKernelTimeDeriv Γ s x₁ x)
    (bound := fun x₁ ↦ C * ((1 + ‖x₁‖ ^ 2) * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)))
    ht0 ht1
    (fun s _ ↦ (measurable_cdcCondKernel_left hΓm s x).aestronglyMeasurable)
    (fun s hs ↦ integrable_cdcCondKernel hΓm (hs_mem s hs).1 (hs_mem s hs).2.1 x)
    (measurable_cdcCondKernelTimeDeriv hΓm t x).aestronglyMeasurable
    (ae_of_all ν fun x₁ s hs ↦ by
      rw [Real.norm_eq_abs]
      exact abs_cdcCondKernelTimeDeriv_le hr₀ x (hs_mem s hs).2.2.2 x₁ (hlow_s s hs x₁))
    (hdom.const_mul C)
    (ae_of_all ν fun x₁ s hs ↦ hasDerivAt_cdcCondKernel_of_lower Γ hr₀ x₁ x (hlow_s s hs x₁))
  have hfp := fokkerPlanckOperator_marginalDensity_eq_integral hΓm ht0 ht1 hdom x
  have hhas : HasDerivWithinAt (fun s ↦ marginalDensity ν Γ s x)
      (ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
        (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x) (Ico 0 1) t := by
    have heq : (fun s ↦ marginalDensity ν Γ s x) = fun s ↦ ∫ x₁, cdcCondKernel Γ s x₁ x ∂ν :=
      funext fun s ↦ marginalDensity_apply ν Γ s x
    rw [heq, hfp]
    exact htd.2
  have hud : UniqueDiffWithinAt ℝ (Ico 0 1) t := uniqueDiffOn_Ico (0 : ℝ) 1 t ⟨ht0, ht1⟩
  have hmp := marginalPath_cdcCondPath_eq_map_snd (ν := ν) hΓm ht0 ht1
  have hProb := isProbabilityMeasure_bayesJointMeasure_cdcCondKernel (ν := ν) hΓm ht0 ht1
  have hbayes := bayes_marginalDrift_marginalDiffusion_eq (ν := ν) hΓm ht0 ht1 hint_id hint_frob
    (P := bayesJointMeasure ν volume (cdcCondKernel Γ t)) rfl
  exact ⟨marginalDensity_pos hΓm ht0 ht1 x, hhas, hhas.derivWithin hud, hmp.1, hmp.2,
    hbayes.1, hbayes.2.1⟩

/-- Two-sided marginal Fokker–Planck PDE (`\ref{eq:diffusion}`) on the open interval `(0, 1)`. -/
theorem marginalFokkerPlanck_mem_Ioo {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hdom : Integrable
      (fun x₁ ↦ (1 + ‖x₁‖ ^ 2) * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)) ν)
    (x : ι → ℝ) :
    0 < marginalDensity ν Γ t x ∧
      HasDerivAt (fun s ↦ marginalDensity ν Γ s x)
        (ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
          (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x) t ∧
      deriv (fun s ↦ marginalDensity ν Γ s x) t =
        ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
          (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x ∧
      (marginalPath ν (fun x₁ ↦ (cdcCondPath (Γ x₁) t (WithLp.toLp 2 x₁)).map WithLp.ofLp) =
        (bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd) ∧
      ((bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd =
        volume.withDensity (fun y ↦ ENNReal.ofReal (marginalDensity ν Γ t y))) ∧
      (let P := bayesJointMeasure ν volume (cdcCondKernel Γ t);
        (P[fun z ↦ z.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
          fun z ↦ marginalDrift ν Γ t z.2) ∧
        (P[fun z q r ↦ cdcCondCovDeriv (Γ z.1) t q r |
            MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
          fun z q r ↦ marginalDiffusion ν Γ t z.2 q r)) := by
  have h := marginalFokkerPlanck_hasDerivWithinAt_Ico hΓm ht0.le ht1 hdom x
  have hnhds : Ico (0 : ℝ) 1 ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩) Ioo_subset_Ico_self
  have hhas : HasDerivAt (fun s ↦ marginalDensity ν Γ s x)
      (ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
        (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x) t :=
    h.2.1.hasDerivAt hnhds
  exact ⟨h.1, hhas, hhas.deriv, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Marginal Fokker–Planck PDE (`\ref{eq:diffusion}`) on `(0, 1)` for positive semidefinite
`Γ ∈ L²(ν)` and `ν` with finite 4th moment (`MemLp id 4 ν`), proved via
`norm_cfc_sqrt_sq_le_of_posSemidef` and `L² × L² → L¹` Hölder Cauchy–Schwarz. -/
theorem marginalFokkerPlanck_mem_Ioo_of_posSemidef_memLp {ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure ν] {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (hΓ_psd : ∀ x₁, (Γ x₁).PosSemidef) (hid4 : MemLp id 4 ν)
    (hΓ2 : MemLp (fun x₁ a b ↦ Γ x₁ a b) 2 ν) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (x : ι → ℝ) :
    0 < marginalDensity ν Γ t x ∧
      HasDerivAt (fun s ↦ marginalDensity ν Γ s x)
        (ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
          (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x) t ∧
      deriv (fun s ↦ marginalDensity ν Γ s x) t =
        ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
          (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x ∧
      (marginalPath ν (fun x₁ ↦ (cdcCondPath (Γ x₁) t (WithLp.toLp 2 x₁)).map WithLp.ofLp) =
        (bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd) ∧
      ((bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd =
        volume.withDensity (fun y ↦ ENNReal.ofReal (marginalDensity ν Γ t y))) ∧
      (let P := bayesJointMeasure ν volume (cdcCondKernel Γ t);
        (P[fun z ↦ z.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
          fun z ↦ marginalDrift ν Γ t z.2) ∧
        (P[fun z q r ↦ cdcCondCovDeriv (Γ z.1) t q r |
            MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
          fun z q r ↦ marginalDiffusion ν Γ t z.2 q r)) := by
  have hm_norm2 : MemLp (fun x₁ ↦ ‖x₁‖ ^ 2) 2 ν := by
    have h4 : Integrable (fun x₁ ↦ (‖id x₁‖ ^ 2) ^ 2) ν := by
      simpa only [← pow_mul] using hid4.integrable_norm_pow (by norm_num)
    exact (memLp_two_iff_integrable_sq
      (measurable_id.norm.pow_const 2).aestronglyMeasurable).mpr h4
  have hf1 : MemLp (fun x₁ : ι → ℝ ↦ 1 + ‖x₁‖ ^ 2) 2 ν := (memLp_const 1).add hm_norm2
  have hΓ_norm : MemLp (fun x₁ ↦ ‖fun a b ↦ Γ x₁ a b‖) 2 ν := hΓ2.norm
  have hf2 : MemLp (fun x₁ ↦ 1 + (Fintype.card ι : ℝ) * ‖fun a b ↦ Γ x₁ a b‖) 2 ν :=
    (memLp_const 1).add (hΓ_norm.const_mul _)
  have hprod_int : Integrable
      (fun x₁ ↦ (1 + ‖x₁‖ ^ 2) * (1 + (Fintype.card ι : ℝ) * ‖fun a b ↦ Γ x₁ a b‖)) ν :=
    hf1.integrable_mul hf2
  have hm_sqrt : Measurable (fun x₁ ↦ (1 + ‖x₁‖ ^ 2) * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)) :=
    (measurable_const.add (measurable_id.norm.pow_const 2)).mul
      (measurable_const.add ((Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
        (Matrix.measurable_apply (i := a) (j := b)).comp
          (Matrix.measurable_cfc_sqrt.comp hΓm)).norm.pow_const 2))
  have hdom : Integrable
      (fun x₁ ↦ (1 + ‖x₁‖ ^ 2) * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)) ν := by
    refine hprod_int.mono hm_sqrt.aestronglyMeasurable (ae_of_all ν fun x₁ ↦ ?_)
    have hsq := norm_cfc_sqrt_sq_le_of_posSemidef (hΓ_psd x₁)
    simp only [cdcSqrtFactor_one] at hsq
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (by positivity)),
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (by positivity))]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) (by positivity)
  exact marginalFokkerPlanck_mem_Ioo hΓm ht0 ht1 hdom x

/-- Marginal Fokker–Planck PDE (`\ref{eq:diffusion}`) on the full half-open interval `[0, 1)`
(including two-sided differentiability at `t = 0`) when `ν` has finite second moment
(`MemLp id 2 ν`) and `‖\Gamma(x₁)^{1/2}‖_F` is `ν`-a.e. bounded. -/
theorem marginalFokkerPlanck_of_bdd {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (hid2 : MemLp id 2 ν) (hΓ_bdd : ∃ B : ℝ, ∀ᵐ x₁ ∂ν, ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ≤ B)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (x : ι → ℝ) :
    0 < marginalDensity ν Γ t x ∧
      HasDerivAt (fun s ↦ marginalDensity ν Γ s x)
        (ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
          (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x) t ∧
      deriv (fun s ↦ marginalDensity ν Γ s x) t =
        ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
          (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x ∧
      (marginalPath ν (fun x₁ ↦ (cdcCondPath (Γ x₁) t (WithLp.toLp 2 x₁)).map WithLp.ofLp) =
        (bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd) ∧
      ((bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd =
        volume.withDensity (fun y ↦ ENNReal.ofReal (marginalDensity ν Γ t y))) ∧
      (let P := bayesJointMeasure ν volume (cdcCondKernel Γ t);
        (P[fun z ↦ z.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
          fun z ↦ marginalDrift ν Γ t z.2) ∧
        (P[fun z q r ↦ cdcCondCovDeriv (Γ z.1) t q r |
            MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
          fun z q r ↦ marginalDiffusion ν Γ t z.2 q r)) := by
  obtain ⟨B, hB⟩ := hΓ_bdd
  have h2_int : Integrable (fun x₁ : ι → ℝ ↦ 1 + ‖x₁‖ ^ 2) ν :=
    (integrable_const 1).add (hid2.integrable_norm_pow (by norm_num))
  have hm_dom : Measurable (fun x₁ ↦ (1 + ‖x₁‖ ^ 2) * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)) :=
    (measurable_const.add (measurable_id.norm.pow_const 2)).mul
      (measurable_const.add ((Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
        (Matrix.measurable_apply (i := a) (j := b)).comp
          (Matrix.measurable_cfc_sqrt.comp hΓm)).norm.pow_const 2))
  have hdom : Integrable
      (fun x₁ ↦ (1 + ‖x₁‖ ^ 2) * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)) ν := by
    refine (h2_int.const_mul (1 + (max B 0) ^ 2)).mono hm_dom.aestronglyMeasurable ?_
    filter_upwards [hB] with x₁ hx₁
    have hle : ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ≤ max B 0 := hx₁.trans (le_max_left B 0)
    have hsq : ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2 ≤ (max B 0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (by positivity)),
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (by positivity))]
    calc (1 + ‖x₁‖ ^ 2) * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)
        ≤ (1 + ‖x₁‖ ^ 2) * (1 + (max B 0) ^ 2) := by gcongr
      _ = (1 + (max B 0) ^ 2) * (1 + ‖x₁‖ ^ 2) := by ring
  by_cases ht_zero : t = 0
  · subst ht_zero
    have hico := marginalFokkerPlanck_hasDerivWithinAt_Ico hΓm le_rfl zero_lt_one hdom x
    let B₀ : ℝ := max B 0
    let δ : ℝ := min (1 / 2 : ℝ) (1 / (2 * (1 + B₀ * (Fintype.card ι : ℝ))))
    have hδ_pos : 0 < δ := by dsimp only [δ, B₀]; positivity
    have hlow_ae : ∀ᵐ x₁ ∂ν, ∀ s ∈ Metric.ball (0 : ℝ) δ, ∀ v : ι → ℝ,
        (1 / 2 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (cdcSqrtFactor (Γ x₁) s *ᵥ v) := by
      filter_upwards [hB] with x₁ hx₁ s hs v
      have hs_abs : |s| ≤ 1 / (2 * (1 + B₀ * (Fintype.card ι : ℝ))) := by
        have hlt : |s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        exact hlt.le.trans (min_le_right _ _)
      exact cdcSqrtFactor_lower_of_norm_le hx₁ hs_abs v
    have hs_abs : ∀ s ∈ Metric.ball (0 : ℝ) δ, |s| ≤ 2 := fun s hs ↦ by
      have hlt : |s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      exact hlt.le.trans ((min_le_left _ _).trans (by norm_num))
    let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (1 / 2 : ℝ) ^ (-(Fintype.card ι : ℝ)) *
      (6 * (Fintype.card ι : ℝ) ^ 3 * (1 / 2 : ℝ)⁻¹ ^ 2 +
        2 * (Fintype.card ι : ℝ) ^ 2 * (1 / 2 : ℝ)⁻¹ ^ 2 * (‖x‖ + 2) +
        12 * (Fintype.card ι : ℝ) ^ 5 * (1 / 2 : ℝ)⁻¹ ^ 4 * (‖x‖ + 2) ^ 2)
    have hderiv_ball := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
      (F := fun s x₁ ↦ cdcCondKernel Γ s x₁ x)
      (F' := fun s x₁ ↦ cdcCondKernelTimeDeriv Γ s x₁ x)
      (bound := fun x₁ ↦ C * ((1 + ‖x₁‖ ^ 2) * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)))
      (Metric.ball_mem_nhds 0 hδ_pos)
      (Filter.Eventually.of_forall fun s ↦
        (measurable_cdcCondKernel_left hΓm s x).aestronglyMeasurable)
      (integrable_cdcCondKernel hΓm le_rfl zero_lt_one x)
      (measurable_cdcCondKernelTimeDeriv hΓm 0 x).aestronglyMeasurable
      (hlow_ae.mono fun x₁ hx₁ s hs ↦ by
        rw [Real.norm_eq_abs]
        exact abs_cdcCondKernelTimeDeriv_le (by norm_num) x (hs_abs s hs) x₁ (hx₁ s hs))
      (hdom.const_mul C)
      (hlow_ae.mono fun x₁ hx₁ s hs ↦
        hasDerivAt_cdcCondKernel_of_lower Γ (by norm_num) x₁ x (hx₁ s hs))
    have hfp := fokkerPlanckOperator_marginalDensity_eq_integral hΓm le_rfl zero_lt_one hdom x
    have hhas : HasDerivAt (fun s ↦ marginalDensity ν Γ s x)
        (ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ 0)
          (marginalDiffusion ν Γ 0) (marginalDensity ν Γ 0) x) 0 := by
      have heq : (fun s ↦ marginalDensity ν Γ s x) = fun s ↦ ∫ x₁, cdcCondKernel Γ s x₁ x ∂ν :=
        funext fun s ↦ marginalDensity_apply ν Γ s x
      rw [heq, hfp]
      exact hderiv_ball.2
    exact ⟨hico.1, hhas, hhas.deriv, hico.2.2.2.1, hico.2.2.2.2.1, hico.2.2.2.2.2⟩
  · exact marginalFokkerPlanck_mem_Ioo hΓm (lt_of_le_of_ne ht0 (Ne.symm ht_zero)) ht1 hdom x

/-- **Unconditional empirical-mixture marginal Fokker–Planck PDE (`\ref{eq:diffusion}`,
`\ref{eq:CDCapprox}`)**: for any finite dataset `pts : Fin N → ι → ℝ` (`[NeZero N]`) and
**arbitrary** (not necessarily measurable) covariance assignment `Γ : (ι → ℝ) → Matrix ι ι ℝ`,
the empirical marginal density solves the Fokker–Planck PDE everywhere on `[0, 1)`. -/
theorem marginalFokkerPlanck_empirical {N : ℕ} [NeZero N] (pts : Fin N → ι → ℝ)
    (Γ : (ι → ℝ) → Matrix ι ι ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (x : ι → ℝ) :
    let ν : Measure (ι → ℝ) := ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) • Measure.dirac (pts i)
    0 < marginalDensity ν Γ t x ∧
      HasDerivAt (fun s ↦ marginalDensity ν Γ s x)
        (ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
          (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x) t ∧
      deriv (fun s ↦ marginalDensity ν Γ s x) t =
        ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
          (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x := by
  intro ν
  have hp_sum : ∀ s y, marginalDensity ν Γ s y =
      (N : ℝ)⁻¹ * ∑ i : Fin N, cdcCondKernel Γ s (pts i) y := fun s y ↦ by
    rw [marginalDensity_apply, integral_empiricalMeasure pts (fun x₁ ↦ cdcCondKernel Γ s x₁ y),
      smul_eq_mul]
  have hp_pos : ∀ y, 0 < marginalDensity ν Γ t y := fun y ↦ by
    rw [hp_sum]
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))) ?_
    refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩
    rw [cdcCondKernel_apply]
    exact gaussDensityCoord_pos (posDef_cdcCondCov_of_mem_Ico (Γ (pts i)) ht0 ht1).det_pos _ _
  have hdrift_sum : ∀ y α, marginalDrift ν Γ t y α * marginalDensity ν Γ t y =
      (N : ℝ)⁻¹ * ∑ i : Fin N, pts i α * cdcCondKernel Γ t (pts i) y := fun y α ↦ by
    have hsm : (∫ x₁, cdcCondKernel Γ t x₁ y • x₁ ∂ν) α =
        (N : ℝ)⁻¹ * ∑ i : Fin N, pts i α * cdcCondKernel Γ t (pts i) y := by
      rw [integral_empiricalMeasure pts (fun x₁ ↦ cdcCondKernel Γ t x₁ y • x₁)]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [marginalDrift_apply, Pi.smul_apply, smul_eq_mul, hsm]
    calc ((marginalDensity ν Γ t y)⁻¹ *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, pts i α * cdcCondKernel Γ t (pts i) y)) *
          marginalDensity ν Γ t y
        = ((marginalDensity ν Γ t y)⁻¹ * marginalDensity ν Γ t y) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, pts i α * cdcCondKernel Γ t (pts i) y) := by ring
      _ = (N : ℝ)⁻¹ * ∑ i : Fin N, pts i α * cdcCondKernel Γ t (pts i) y := by
          rw [inv_mul_cancel₀ (hp_pos y).ne', one_mul]
  have hdiff_sum : ∀ y α β, marginalDiffusion ν Γ t y α β * marginalDensity ν Γ t y =
      (N : ℝ)⁻¹ * ∑ i : Fin N, cdcCondCovDeriv (Γ (pts i)) t α β * cdcCondKernel Γ t (pts i) y :=
    fun y α β ↦ by
      have hint_e : ∫ x₁, cdcCondKernel Γ t x₁ y * cdcCondCovDeriv (Γ x₁) t α β ∂ν =
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            cdcCondCovDeriv (Γ (pts i)) t α β * cdcCondKernel Γ t (pts i) y := by
        rw [integral_empiricalMeasure pts
          (fun x₁ ↦ cdcCondKernel Γ t x₁ y * cdcCondCovDeriv (Γ x₁) t α β), smul_eq_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [marginalDiffusion_apply, hint_e]
      calc ((marginalDensity ν Γ t y)⁻¹ *
              ((N : ℝ)⁻¹ * ∑ i : Fin N,
                cdcCondCovDeriv (Γ (pts i)) t α β * cdcCondKernel Γ t (pts i) y)) *
            marginalDensity ν Γ t y
          = ((marginalDensity ν Γ t y)⁻¹ * marginalDensity ν Γ t y) *
              ((N : ℝ)⁻¹ * ∑ i : Fin N,
                cdcCondCovDeriv (Γ (pts i)) t α β * cdcCondKernel Γ t (pts i) y) := by ring
        _ = (N : ℝ)⁻¹ * ∑ i : Fin N,
              cdcCondCovDeriv (Γ (pts i)) t α β * cdcCondKernel Γ t (pts i) y := by
            rw [inv_mul_cancel₀ (hp_pos y).ne', one_mul]
  have hderiv_sum : HasDerivAt (fun s ↦ marginalDensity ν Γ s x)
      ((N : ℝ)⁻¹ * ∑ i : Fin N, cdcCondKernelTimeDeriv Γ t (pts i) x) t := by
    have heq : (fun s ↦ marginalDensity ν Γ s x) =
        fun s ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, cdcCondKernel Γ s (pts i) x :=
      funext fun s ↦ hp_sum s x
    rw [heq]
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_cdcCondKernel_of_lower Γ (sub_pos.mpr ht1) (pts i) x
        (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)
    exact hsum.const_mul (N : ℝ)⁻¹
  have hfp_eq : ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
        (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, cdcCondKernelTimeDeriv Γ t (pts i) x := by
    have h1_diff : ∀ i : Fin N, ∀ α : ι, ∀ y : ι → ℝ,
        DifferentiableAt ℝ (fun u : ℝ ↦
          pts i α * cdcCondKernel Γ t (pts i) (Function.update y α u)) (y α) := fun i α y ↦
      ((hasDerivAt_const_mul_cdcCondKernel_update Γ t (pts i α) (pts i) y α
        (y α)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).differentiableAt
    have h2_diff_inner : ∀ i : Fin N, ∀ α β : ι, ∀ y : ι → ℝ,
        DifferentiableAt ℝ (fun u : ℝ ↦
          cdcCondCovDeriv (Γ (pts i)) t α β *
            cdcCondKernel Γ t (pts i) (Function.update y β u)) (y β) := fun i α β y ↦
      ((hasDerivAt_const_mul_cdcCondKernel_update Γ t
        (cdcCondCovDeriv (Γ (pts i)) t α β) (pts i) y β (y β)).differentiableAt)
    have h2_diff_outer : ∀ i : Fin N, ∀ α β : ι,
        DifferentiableAt ℝ (fun u : ℝ ↦ coordPartial β
          (fun z ↦ cdcCondCovDeriv (Γ (pts i)) t α β * cdcCondKernel Γ t (pts i) z)
          (Function.update x α u)) (x α) := fun i α β ↦
      (hasDerivAt_coordPartial_const_mul_cdcCondKernel_update Γ ht0 ht1
        (cdcCondCovDeriv (Γ (pts i)) t α β) (pts i) x α β (x α)).differentiableAt
    have hdrift_fun : ∀ α : ι, (fun y ↦ marginalDrift ν Γ t y α * marginalDensity ν Γ t y) =
        fun y ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, pts i α * cdcCondKernel Γ t (pts i) y :=
      fun α ↦ funext fun y ↦ hdrift_sum y α
    have hdiff_fun : ∀ α β : ι,
        (fun y ↦ marginalDiffusion ν Γ t y α β * marginalDensity ν Γ t y) =
        fun y ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
          cdcCondCovDeriv (Γ (pts i)) t α β * cdcCondKernel Γ t (pts i) y :=
      fun α β ↦ funext fun y ↦ hdiff_sum y α β
    rw [ProbabilityTheory.fokkerPlanckOperator_apply]
    have hterm1 : ∀ α : ι,
        coordPartial α (fun y ↦ marginalDrift ν Γ t y α * marginalDensity ν Γ t y) x =
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          coordPartial α (fun z ↦ pts i α * cdcCondKernel Γ t (pts i) z) x := fun α ↦ by
      rw [hdrift_fun α, coordPartial_const_mul_at,
        coordPartial_finset_sum_at Finset.univ α (fun i _ ↦ h1_diff i α x)]
    have hterm2 : ∀ α β : ι, coordPartial α (coordPartial β
          (fun y ↦ marginalDiffusion ν Γ t y α β * marginalDensity ν Γ t y)) x =
        (N : ℝ)⁻¹ * ∑ i : Fin N, coordPartial α (coordPartial β
          (fun z ↦ cdcCondCovDeriv (Γ (pts i)) t α β * cdcCondKernel Γ t (pts i) z)) x :=
      fun α β ↦ by
        have hinner : coordPartial β
            (fun y ↦ marginalDiffusion ν Γ t y α β * marginalDensity ν Γ t y) =
            fun y ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, coordPartial β
              (fun z ↦ cdcCondCovDeriv (Γ (pts i)) t α β * cdcCondKernel Γ t (pts i) z) y := by
          funext y
          rw [hdiff_fun α β, coordPartial_const_mul_at,
            coordPartial_finset_sum_at Finset.univ β (fun i _ ↦ h2_diff_inner i α β y)]
        rw [hinner, coordPartial_const_mul_at,
          coordPartial_finset_sum_at Finset.univ α (fun i _ ↦ h2_diff_outer i α β)]
    have hs1 :
        -(∑ α : ι, coordPartial α (fun y ↦ marginalDrift ν Γ t y α * marginalDensity ν Γ t y) x) =
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          -(∑ α : ι, coordPartial α (fun z ↦ pts i α * cdcCondKernel Γ t (pts i) z) x) := by
      simp_rw [hterm1, ← Finset.mul_sum]
      rw [Finset.sum_comm, ← mul_neg, ← Finset.sum_neg_distrib]
    have hs2 : (1 / 2 : ℝ) * ∑ α : ι, ∑ β : ι, coordPartial α (coordPartial β
          (fun y ↦ marginalDiffusion ν Γ t y α β * marginalDensity ν Γ t y)) x =
        (N : ℝ)⁻¹ * ∑ i : Fin N, (1 / 2 : ℝ) * ∑ α : ι, ∑ β : ι, coordPartial α (coordPartial β
          (fun z ↦ cdcCondCovDeriv (Γ (pts i)) t α β * cdcCondKernel Γ t (pts i) z)) x := by
      simp_rw [hterm2, ← Finset.mul_sum]
      have hswap : ∑ α : ι, ∑ β : ι, ∑ i : Fin N, coordPartial α (coordPartial β
            (fun z ↦ cdcCondCovDeriv (Γ (pts i)) t α β * cdcCondKernel Γ t (pts i) z)) x =
          ∑ i : Fin N, ∑ α : ι, ∑ β : ι, coordPartial α (coordPartial β
            (fun z ↦ cdcCondCovDeriv (Γ (pts i)) t α β * cdcCondKernel Γ t (pts i) z)) x := by
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin N)))]
      rw [hswap, mul_left_comm, Finset.mul_sum]
    rw [hs1, hs2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact cdcCondKernel_fokkerPlanck Γ (pts i) ht0 ht1 x
  rw [← hfp_eq] at hderiv_sum
  exact ⟨hp_pos x, hderiv_sum, hderiv_sum.deriv⟩

/-- Empirical-mixture Bayes marginal Fokker–Planck PDE (`\ref{eq:diffusion}`) when `Γ` is
measurable, adding `IsProbabilityMeasure`, `marginalPath`, and Bayes conditional-expectation
identities on `[0, 1)`. -/
theorem marginalFokkerPlanck_empirical_bayes {N : ℕ} [NeZero N] (pts : Fin N → ι → ℝ)
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (x : ι → ℝ) :
    let ν : Measure (ι → ℝ) := ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) • Measure.dirac (pts i)
    IsProbabilityMeasure ν ∧
      0 < marginalDensity ν Γ t x ∧
      HasDerivAt (fun s ↦ marginalDensity ν Γ s x)
        (ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
          (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x) t ∧
      deriv (fun s ↦ marginalDensity ν Γ s x) t =
        ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ t)
          (marginalDiffusion ν Γ t) (marginalDensity ν Γ t) x ∧
      (marginalPath ν (fun x₁ ↦ (cdcCondPath (Γ x₁) t (WithLp.toLp 2 x₁)).map WithLp.ofLp) =
        (bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd) ∧
      ((bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd =
        volume.withDensity (fun y ↦ ENNReal.ofReal (marginalDensity ν Γ t y))) ∧
      (let P := bayesJointMeasure ν volume (cdcCondKernel Γ t);
        (P[fun z ↦ z.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
          fun z ↦ marginalDrift ν Γ t z.2) ∧
        (P[fun z q r ↦ cdcCondCovDeriv (Γ z.1) t q r |
            MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
          fun z q r ↦ marginalDiffusion ν Γ t z.2 q r)) := by
  intro ν
  have hProb_ν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [← lintegral_one]
    simp only [ν, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N)
  have hint_id : Integrable id ν := by
    rw [integrable_finsetSum_measure]
    intro i _
    exact (integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  have hint_frob : Integrable (fun x₁ ↦ 1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2) ν := by
    rw [integrable_finsetSum_measure]
    intro i _
    exact (integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  have hmp := marginalPath_cdcCondPath_eq_map_snd (ν := ν) hΓm ht0 ht1
  have hProbP := isProbabilityMeasure_bayesJointMeasure_cdcCondKernel (ν := ν) hΓm ht0 ht1
  have hbayes := bayes_marginalDrift_marginalDiffusion_eq (ν := ν) hΓm ht0 ht1
    hint_id hint_frob (P := bayesJointMeasure ν volume (cdcCondKernel Γ t)) rfl
  have hemp := marginalFokkerPlanck_empirical pts Γ ht0 ht1 x
  exact ⟨hProb_ν, hemp.1, hemp.2.1, hemp.2.2, hmp.1, hmp.2, hbayes.1, hbayes.2.1⟩

/-- Non-vacuity witness: the standard 1D Gaussian target `ν = N(0, 1)` with unbounded,
state-dependent positive-semidefinite covariance `Γ(x₁) = x₁₀² I` jointly satisfies every
hypothesis of `marginalFokkerPlanck_mem_Ioo_of_posSemidef_memLp` at `t = 1 / 2`. -/
theorem marginalFokkerPlanck_gaussian_witness :
    let ν : Measure (Fin 1 → ℝ) :=
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))).map WithLp.ofLp
    let Γ : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun x₁ ↦ ((x₁ 0) ^ 2) • 1
    IsProbabilityMeasure ν ∧
      0 < marginalDensity ν Γ (1 / 2) 0 ∧
      HasDerivAt (fun s ↦ marginalDensity ν Γ s 0)
        (ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ (1 / 2))
          (marginalDiffusion ν Γ (1 / 2)) (marginalDensity ν Γ (1 / 2)) 0) (1 / 2) ∧
      deriv (fun s ↦ marginalDensity ν Γ s 0) (1 / 2) =
        ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ (1 / 2))
          (marginalDiffusion ν Γ (1 / 2)) (marginalDensity ν Γ (1 / 2)) 0 := by
  intro ν Γ
  have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable
  have hProb : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hof.aemeasurable).mpr inferInstance
  have hΓm : Measurable Γ := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    exact (((measurable_pi_apply 0).pow_const 2).mul measurable_const)
  have hΓ_psd : ∀ x₁, (Γ x₁).PosSemidef := fun x₁ ↦ Matrix.PosSemidef.one.smul (sq_nonneg _)
  have hid4_gauss : MemLp id 4 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
    ProbabilityTheory.IsGaussian.memLp_id _ 4 (by norm_num)
  have hid4 : MemLp id 4 ν := by
    rw [memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable hof.aemeasurable]
    refine hid4_gauss.mono (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    change ‖WithLp.ofLp y‖ ≤ ‖y‖
    exact pi_norm_le_iff_of_nonneg (norm_nonneg y) |>.mpr fun i ↦ PiLp.norm_apply_le y i
  have hm_sq : Measurable (fun x₁ : Fin 1 → ℝ ↦ ‖x₁‖ ^ 2) := measurable_id.norm.pow_const 2
  have hm_norm2 : MemLp (fun x₁ : Fin 1 → ℝ ↦ ‖x₁‖ ^ 2) 2 ν :=
    (memLp_two_iff_integrable_sq hm_sq.aestronglyMeasurable).mpr (by
      simpa [← pow_mul] using hid4.integrable_norm_pow (by norm_num))
  have hm_Γ : Measurable (fun x₁ a b ↦ Γ x₁ a b) :=
    Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
      (Matrix.measurable_apply (i := a) (j := b)).comp hΓm
  have hΓ2 : MemLp (fun x₁ a b ↦ Γ x₁ a b) 2 ν := by
    refine hm_norm2.mono hm_Γ.aestronglyMeasurable (ae_of_all ν fun x₁ ↦ ?_)
    have hnorm : ‖fun a b ↦ Γ x₁ a b‖ ≤ ‖x₁‖ ^ 2 := by
      rw [pi_norm_le_iff_of_nonneg (sq_nonneg _)]
      intro a
      rw [pi_norm_le_iff_of_nonneg (sq_nonneg _)]
      intro b
      by_cases hab : a = b
      · subst hab
        have ha0 : a = 0 := Fin.eq_zero a
        subst ha0
        dsimp only [Γ]
        rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _), ← sq_abs (x₁ 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x₁ 0) 2
      · simp [Γ, hab]
    exact hnorm.trans (le_abs_self _)
  have hres := marginalFokkerPlanck_mem_Ioo_of_posSemidef_memLp hΓm hΓ_psd hid4 hΓ2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) 0
  exact ⟨hProb, hres.1, hres.2.1, hres.2.2.1⟩

/-- Non-vacuity witness: a 2D two-point empirical distribution with a rank-1 singular covariance
matrix satisfies the marginal Fokker–Planck PDE and Bayes identities at `t = 0`. -/
theorem marginalFokkerPlanck_empirical_fin2_witness :
    let pts : Fin 2 → Fin 2 → ℝ := ![fun _ ↦ 0, ![1, 2]]
    let ν : Measure (Fin 2 → ℝ) := ∑ i : Fin 2, ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (pts i)
    let Γ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
    IsProbabilityMeasure ν ∧
      0 < marginalDensity ν Γ 0 0 ∧
      HasDerivAt (fun s ↦ marginalDensity ν Γ s 0)
        (ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ 0)
          (marginalDiffusion ν Γ 0) (marginalDensity ν Γ 0) 0) 0 ∧
      deriv (fun s ↦ marginalDensity ν Γ s 0) 0 =
        ProbabilityTheory.fokkerPlanckOperator (marginalDrift ν Γ 0)
          (marginalDiffusion ν Γ 0) (marginalDensity ν Γ 0) 0 := by
  intro pts ν Γ
  have h := marginalFokkerPlanck_empirical_bayes pts (Γ := Γ) measurable_const
    (t := 0) le_rfl zero_lt_one 0
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end MarginalPdeRegimes

end Papers.arxiv_2510_05930

end
