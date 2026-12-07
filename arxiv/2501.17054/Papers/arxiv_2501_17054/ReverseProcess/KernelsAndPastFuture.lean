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

public import Papers.arxiv_2501_17054.ReverseProcess.DoobTimeReversal

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Backward and Reverse Markov Kernels and Past--Future Duality

Formalization in Lean 4 under standard Lean axioms of Section 3.1 ("The past of $\rho$ is the
future of $q$") of `reverse_diff.tex` (`arXiv:2501.17054`):

1. Backward conditional density `ouBackwardCondDensity` and Markov transition kernel
   `ouBackwardCondKernel` ($\rho(\cdot, t_1 \mid \cdot, t_2)$), its Markov property,
   Chapman--Kolmogorov semigroup composition, and **non-tautological swapped joint-law
   disintegration** (`compProd_ouBackwardCondKernel_eq_map_swap`,
   `ouJointLaw_map_swap_eq_compProd`).
2. Space-time harmonic Doob $h$-transform weight `ouDoobWeight`
   ($h(s, z) = \rho(z, T_* - s) / \mathcal{N}(0, \mathrm{Id})(z)$), forward-in-$s$ Doob
   $h$-transform reverse transition density `ouReverseCondDensity` and Markov kernel
   `ouReverseKernel` ($q(\cdot, s_2 \mid \cdot, s_1)$), identification with
   `ProbabilityTheory.doobInhomogOp` (`integral_ouReverseKernel_eq_doobInhomogOp`),
   detailed-balance identification with `ouBackwardCondKernel`
   (`ouReverseKernel_eq_ouBackwardCondKernel`), and time-homogeneity of the forward OU kernel
   vs. witness of non-homogeneity for `ouReverseKernel` (`ouReverseKernel_not_time_homogeneous`).
3. Reverse past expectation `ouReversePastExpectation` ($a(y, s) = \mathbb{E}[\varphi(X_{t_1})
   \mid X_{T_* - s} = y]$), its reverse Kolmogorov backward PDE
   (`hasDerivAt_ouReversePastExpectation`, Eq. (3.9)), terminal limit
   (`tendsto_ouReversePastExpectation_terminal`), and past--future duality (`past_future_duality`,
   Eq. (3.4)). Uniqueness of the backward PDE is in
   `Papers.arxiv_2501_17054.ReverseProcess.DoobTimeReversal`, and the PDE/kernel proof of
   Theorem 1 is completed in this module.

## Main declarations

* `Papers.arxiv_2501_17054.ouBackwardCondDensity`,
  `Papers.arxiv_2501_17054.ouBackwardCondKernel`,
  `Papers.arxiv_2501_17054.isMarkovKernel_ouBackwardCondKernel`,
  `Papers.arxiv_2501_17054.integral_ouBackwardCondKernel`,
  `Papers.arxiv_2501_17054.ouBackwardCondKernel_eq_withDensity_ouBackwardCondDensity`,
  `Papers.arxiv_2501_17054.integral_ouBackwardCondKernel_zero_eq_ouCevV`,
  `Papers.arxiv_2501_17054.ouForwardMeasure_bind_ouBackwardCondKernel`,
  `Papers.arxiv_2501_17054.compProd_ouBackwardCondKernel_eq_map_swap`,
  `Papers.arxiv_2501_17054.ouJointLaw_map_swap_eq_compProd`,
  `Papers.arxiv_2501_17054.ouBackwardCondKernel_comp`.
* `Papers.arxiv_2501_17054.ouDoobWeight`,
  `Papers.arxiv_2501_17054.ouSemigroupOp_ouDoobWeight`,
  `Papers.arxiv_2501_17054.ouReverseCondDensity`,
  `Papers.arxiv_2501_17054.ouReverseKernel`,
  `Papers.arxiv_2501_17054.integral_ouReverseKernel_eq_doobInhomogOp`,
  `Papers.arxiv_2501_17054.ouReverseCondDensity_eq_ouBackwardCondDensity`,
  `Papers.arxiv_2501_17054.ouReverseKernel_eq_ouBackwardCondKernel`,
  `Papers.arxiv_2501_17054.isMarkovKernel_ouReverseKernel`,
  `Papers.arxiv_2501_17054.ouForwardMeasure_bind_ouReverseKernel`,
  `Papers.arxiv_2501_17054.ouReverseKernel_comp`,
  `Papers.arxiv_2501_17054.ouTransitionKernel_time_homogeneous`,
  `Papers.arxiv_2501_17054.ouReverseKernel_not_time_homogeneous`.
* `Papers.arxiv_2501_17054.ouReversePastExpectation`,
  `Papers.arxiv_2501_17054.ouReversePastExpectation_eq_ouCevV_forward`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouReversePastExpectation`,
  `Papers.arxiv_2501_17054.tendsto_ouReversePastExpectation_terminal`,
  `Papers.arxiv_2501_17054.past_future_duality`.

## Source correspondence

`reverse_diff.tex`:
* Section 3.1 ("The past of $\rho$ is the future of $q$"):
  * Remark 2 (Eq. (2.35) time-dependency): `ouTransitionKernel_time_homogeneous`,
    `ouReverseKernel_not_time_homogeneous`.
  * Theorem 1 (Eq. (3.4), Eq. (3.9)):
    `compProd_ouBackwardCondKernel_eq_map_swap`, `ouDoobWeight`, `ouSemigroupOp_ouDoobWeight`,
    `integral_ouReverseKernel_eq_doobInhomogOp`, `ouReverseKernel_eq_ouBackwardCondKernel`,
    `ouReversePastExpectation`, `hasDerivAt_ouReversePastExpectation`,
    `tendsto_ouReversePastExpectation_terminal`, `past_future_duality`.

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

/-! ### 3. Backward and Reverse Markov Kernels and Past--Future Duality -/

section ReverseKernelAndPastFuture

/-- Forward-time backward conditional density
$\rho(x, t_1 \mid y, t_2) = \rho(x, t_1)\,p_{t_2 - t_1}(x, y) / \rho(y, t_2)$ for $0 < t_1 < t_2$.
-/
def ouBackwardCondDensity {d : ℕ} (μ₀ : Measure (Euc(d))) (t₁ t₂ : ℝ) (y x : Euc(d)) : ℝ :=
  ouForwardDensity μ₀ t₁ x * ouTransitionDensity (t₂ - t₁) x y / ouForwardDensity μ₀ t₂ y

/-- Definitional unfolding of `ouBackwardCondDensity`. -/
theorem ouBackwardCondDensity_def {d : ℕ} (μ₀ : Measure (Euc(d))) (t₁ t₂ : ℝ) (y x : Euc(d)) :
    ouBackwardCondDensity μ₀ t₁ t₂ y x =
      ouForwardDensity μ₀ t₁ x * ouTransitionDensity (t₂ - t₁) x y /
        ouForwardDensity μ₀ t₂ y := by
  unfold ouBackwardCondDensity; rfl

/-- Nonnegativity of `ouBackwardCondDensity`. -/
theorem ouBackwardCondDensity_nonneg {d : ℕ} (μ₀ : Measure (Euc(d))) (t₁ t₂ : ℝ)
    (y x : Euc(d)) : 0 ≤ ouBackwardCondDensity μ₀ t₁ t₂ y x :=
  div_nonneg (mul_nonneg (ouForwardDensity_nonneg μ₀ t₁ x)
    (ouTransitionDensity_nonneg (t₂ - t₁) x y)) (ouForwardDensity_nonneg μ₀ t₂ y)

/-- Nonzero forward marginal law when the initial measure `μ₀` is nonzero. -/
lemma ouForwardMeasure_ne_zero {d : ℕ} (μ₀ : Measure (Euc(d)))
    (hμ₀ : μ₀ ≠ 0) (t : ℝ) : ouForwardMeasure μ₀ t ≠ 0 := by
  intro h0
  have hu : (ouForwardMeasure μ₀ t) Set.univ = 0 := by simp [h0]
  rw [ouForwardMeasure_def, Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)] at hu
  simp only [measure_univ, lintegral_const, one_mul, Measure.measure_univ_eq_zero] at hu
  exact hμ₀ hu

/-- Forward transition integral against `ouForwardMeasure μ₀ t₁` recovers `ouForwardDensity μ₀ t₂`.
-/
lemma integral_ouTransitionDensity_ouForwardMeasure {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂) (y : Euc(d)) :
    ∫ x : Euc(d), ouTransitionDensity (t₂ - t₁) x y ∂(ouForwardMeasure μ₀ t₁) =
      ouForwardDensity μ₀ t₂ y := by
  rcases eq_or_lt_of_le ht₁ with rfl | hpos
  · simp [ouForwardMeasure_zero, ouForwardDensity_apply]
  · have hck := ouForwardDensity_chapmanKolmogorov μ₀ hpos (sub_pos.mpr hlt) y
    rw [add_sub_cancel] at hck
    rw [ouForwardMeasure_eq_withDensity μ₀ hpos, integral_withDensity_eq_integral_toReal_smul
      (continuous_ouForwardDensity μ₀ hpos).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), hck]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (ouForwardDensity_nonneg μ₀ t₁ x), smul_eq_mul])

/-- Backward conditional Markov kernel $y \mapsto \rho(\cdot, t_1 \mid y, t_2)$
for $0 \le t_1 < t_2$ and $\mu_0 \ne 0$. -/
def ouBackwardCondKernel {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (t₁ t₂ : ℝ) : Kernel (Euc(d)) (Euc(d)) :=
  ⟨fun y ↦ (ouForwardMeasure μ₀ t₁).withDensity fun x ↦
      ENNReal.ofReal (ouTransitionDensity (t₂ - t₁) x y / ouForwardDensity μ₀ t₂ y),
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      classical
      have hm_den : Measurable (ouForwardDensity μ₀ t₂) := by
        rw [ouForwardDensity_def]
        exact (measurable_ouTransitionDensity_pair t₂).stronglyMeasurable
          |>.integral_prod_left.measurable
      have hm : Measurable (fun p : Euc(d) × Euc(d) ↦ if p.1 ∈ s then ENNReal.ofReal
          (ouTransitionDensity (t₂ - t₁) p.1 p.2 / ouForwardDensity μ₀ t₂ p.2) else 0) :=
        Measurable.ite (hs.preimage measurable_fst)
          ((measurable_ouTransitionDensity_pair (t₂ - t₁)).div
            (hm_den.comp measurable_snd)).ennreal_ofReal measurable_const
      have heq : (fun y ↦ ((ouForwardMeasure μ₀ t₁).withDensity fun x ↦ ENNReal.ofReal
            (ouTransitionDensity (t₂ - t₁) x y / ouForwardDensity μ₀ t₂ y)) s) =
          fun y ↦ ∫⁻ x, (if x ∈ s then ENNReal.ofReal (ouTransitionDensity (t₂ - t₁) x y /
            ouForwardDensity μ₀ t₂ y) else 0) ∂(ouForwardMeasure μ₀ t₁) := funext fun y ↦ by
        rw [withDensity_apply _ hs, ← lintegral_indicator hs]
        exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]
      rw [heq]; exact hm.lintegral_prod_left'⟩

/-- Kernel application unfolding for `ouBackwardCondKernel`. -/
theorem ouBackwardCondKernel_apply {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (t₁ t₂ : ℝ) (y : Euc(d)) :
    ouBackwardCondKernel μ₀ t₁ t₂ y =
      (ouForwardMeasure μ₀ t₁).withDensity fun x ↦
        ENNReal.ofReal (ouTransitionDensity (t₂ - t₁) x y / ouForwardDensity μ₀ t₂ y) := by
  unfold ouBackwardCondKernel; rfl

/-- `ouBackwardCondKernel μ₀ t₁ t₂` is a Markov kernel for `0 ≤ t₁ < t₂` and `μ₀ ≠ 0`. -/
theorem isMarkovKernel_ouBackwardCondKernel {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂) :
    IsMarkovKernel (ouBackwardCondKernel μ₀ t₁ t₂) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [ouBackwardCondKernel_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hden := ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ (lt_of_le_of_lt ht₁ hlt) y
  have hint : Integrable (fun x ↦ ouTransitionDensity (t₂ - t₁) x y / ouForwardDensity μ₀ t₂ y)
      (ouForwardMeasure μ₀ t₁) :=
    (integrable_ouTransitionDensity_left (ouForwardMeasure μ₀ t₁) (sub_pos.mpr hlt) y).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦
      div_nonneg (ouTransitionDensity_nonneg _ x y) hden.le),
    integral_div, integral_ouTransitionDensity_ouForwardMeasure μ₀ ht₁ hlt y,
    div_self hden.ne', ENNReal.ofReal_one]

/-- Disintegration of any function `φ` against `ouBackwardCondKernel μ₀ t₁ t₂ y`. -/
theorem integral_ouBackwardCondKernel {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t₁ t₂ : ℝ} (hlt : t₁ < t₂) (φ : Euc(d) → ℝ) (y : Euc(d)) :
    ∫ x : Euc(d), φ x ∂(ouBackwardCondKernel μ₀ t₁ t₂ y) =
      ∫ x : Euc(d), φ x * (ouTransitionDensity (t₂ - t₁) x y /
        ouForwardDensity μ₀ t₂ y) ∂(ouForwardMeasure μ₀ t₁) := by
  rw [ouBackwardCondKernel_apply, integral_withDensity_eq_integral_toReal_smul
    ((continuous_ouTransitionDensity_left (sub_pos.mpr hlt) y).measurable.div_const
      _).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (ouTransitionDensity_nonneg _ x y)
    (ouForwardDensity_nonneg μ₀ t₂ y)), smul_eq_mul, mul_comm]

/-- For `0 < t₁ < t₂`, `ouBackwardCondKernel μ₀ t₁ t₂ y` has Lebesgue density
`ouBackwardCondDensity μ₀ t₁ t₂ y`. -/
theorem ouBackwardCondKernel_eq_withDensity_ouBackwardCondDensity {d : ℕ}
    (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀] {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hlt : t₁ < t₂)
    (y : Euc(d)) :
    ouBackwardCondKernel μ₀ t₁ t₂ y =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ouBackwardCondDensity μ₀ t₁ t₂ y x)) := by
  rw [ouBackwardCondKernel_apply, ouForwardMeasure_eq_withDensity μ₀ ht₁,
    ← withDensity_mul volume (continuous_ouForwardDensity μ₀ ht₁).measurable.ennreal_ofReal
      ((continuous_ouTransitionDensity_left (sub_pos.mpr hlt) y).measurable.div_const
        _).ennreal_ofReal]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_); simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (ouForwardDensity_nonneg μ₀ t₁ x), ouBackwardCondDensity_def,
    mul_div_assoc]

/-- At `t₁ = 0`, integrating `φ` against `ouBackwardCondKernel μ₀ 0 (T_star - s) y` equals
`ouCevV μ₀ T_star φ s y`. -/
theorem integral_ouBackwardCondKernel_zero_eq_ouCevV {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {T_star s : ℝ} (hs : s < T_star) (φ : Euc(d) → ℝ) (y : Euc(d)) :
    ∫ x : Euc(d), φ x ∂(ouBackwardCondKernel μ₀ 0 (T_star - s) y) =
      ouCevV μ₀ T_star φ s y := by
  rw [integral_ouBackwardCondKernel μ₀ (sub_pos.mpr hs) φ y, ouForwardMeasure_zero, sub_zero,
    ouCevV_of_lt μ₀ hs]
  simp_rw [← mul_div_assoc, integral_div]

/-- Marginal backward transport:
`(ouForwardMeasure μ₀ t₂).bind (ouBackwardCondKernel μ₀ t₁ t₂) = ouForwardMeasure μ₀ t₁`. -/
theorem ouForwardMeasure_bind_ouBackwardCondKernel {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≠ 0) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂) :
    (ouForwardMeasure μ₀ t₂).bind (ouBackwardCondKernel μ₀ t₁ t₂) = ouForwardMeasure μ₀ t₁ := by
  classical
  have ht₂ : 0 < t₂ := lt_of_le_of_lt ht₁ hlt
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), ouForwardMeasure_eq_withDensity μ₀ ht₂,
    lintegral_withDensity_eq_lintegral_mul _ (continuous_ouForwardDensity μ₀
      ht₂).measurable.ennreal_ofReal (Kernel.measurable_coe _ hA)]
  dsimp only [Pi.mul_apply]
  simp_rw [ouBackwardCondKernel_apply, withDensity_apply _ hA]
  calc ∫⁻ y, ENNReal.ofReal (ouForwardDensity μ₀ t₂ y) * ∫⁻ x in A, ENNReal.ofReal
        (ouTransitionDensity (t₂ - t₁) x y / ouForwardDensity μ₀ t₂ y) ∂(ouForwardMeasure μ₀ t₁)
      = ∫⁻ y, ∫⁻ x, (if x ∈ A then ENNReal.ofReal (ouTransitionDensity (t₂ - t₁) x y) else 0)
          ∂(ouForwardMeasure μ₀ t₁) ∂volume := lintegral_congr fun y ↦ by
        have hden := ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ ht₂ y
        rw [← lintegral_const_mul _ ((continuous_ouTransitionDensity_left (sub_pos.mpr hlt)
          y).measurable.div_const _).ennreal_ofReal, ← lintegral_indicator hA]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ A
        · simp only [Set.indicator_of_mem hx, hx, ↓reduceIte]
          rw [← ENNReal.ofReal_mul hden.le, mul_div_cancel₀ _ hden.ne']
        · simp [hx]
    _ = ∫⁻ x, ∫⁻ y, (if x ∈ A then ENNReal.ofReal (ouTransitionDensity (t₂ - t₁) x y) else 0)
          ∂volume ∂(ouForwardMeasure μ₀ t₁) := lintegral_lintegral_swap (Measurable.ite
        (hA.preimage measurable_snd)
        ((measurable_ouTransitionDensity_pair (t₂ - t₁)).comp measurable_swap).ennreal_ofReal
        measurable_const).aemeasurable
    _ = ∫⁻ x, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(ouForwardMeasure μ₀ t₁) :=
        lintegral_congr fun x ↦ by
          by_cases hx : x ∈ A
          · simp only [Set.indicator_of_mem hx, hx, ↓reduceIte]
            rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ouTransitionDensity
                (sub_pos.mpr hlt) x) (.of_forall (ouTransitionDensity_nonneg _ x)),
              integral_ouTransitionDensity_eq_one (sub_pos.mpr hlt) x, ENNReal.ofReal_one]
          · simp [hx]
    _ = (ouForwardMeasure μ₀ t₁) A := by rw [lintegral_indicator hA, setLIntegral_const, one_mul]

/-- **Non-tautological swapped joint-law disintegration**: for $0 \le t_1 < t_2$ and $\mu_0 \ne 0$,
reversing the time pair $(X_{t_1}, X_{t_2})$ on the two-time forward Markov distribution equals
disintegrating $\mu_{t_2}$ against the backward conditional Markov kernel
`ouBackwardCondKernel μ₀ t₁ t₂`. -/
theorem compProd_ouBackwardCondKernel_eq_map_swap {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≠ 0) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂) :
    ((ouForwardMeasure μ₀ t₁) ⊗ₘ ouTransitionKernel (t₂ - t₁)).map Prod.swap =
      (ouForwardMeasure μ₀ t₂) ⊗ₘ ouBackwardCondKernel μ₀ t₁ t₂ := by
  have ht₂ : 0 < t₂ := lt_of_le_of_lt ht₁ hlt
  have hΔ : 0 < t₂ - t₁ := sub_pos.mpr hlt
  have : IsMarkovKernel (ouBackwardCondKernel μ₀ t₁ t₂) :=
    isMarkovKernel_ouBackwardCondKernel μ₀ hμ₀ ht₁ hlt
  refine Measure.ext_prod fun {B A} hB hA ↦ ?_
  rw [Measure.map_apply measurable_swap (hB.prod hA),
    show Prod.swap ⁻¹' (B ×ˢ A) = A ×ˢ B from by ext p; simp [and_comm],
    Measure.compProd_apply (hA.prod hB), Measure.compProd_apply (hB.prod hA)]
  have hsec_L : (fun x : Euc(d) ↦ ouTransitionKernel (t₂ - t₁) x (Prod.mk x ⁻¹' (A ×ˢ B))) =
      Set.indicator A fun x ↦ ∫⁻ y in B, ENNReal.ofReal (ouTransitionDensity (t₂ - t₁) x y)
        ∂volume := by
    ext x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, show Prod.mk x ⁻¹' (A ×ˢ B) = B from by ext y; simp [hx],
        ouTransitionKernel_of_nonneg hΔ.le,
        ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity hΔ x, withDensity_apply _ hB]
    · simp [hx]
  have hsec_R : (fun y : Euc(d) ↦ ouBackwardCondKernel μ₀ t₁ t₂ y (Prod.mk y ⁻¹' (B ×ˢ A))) =
      Set.indicator B fun y ↦ ouBackwardCondKernel μ₀ t₁ t₂ y A := by
    ext y; by_cases hy : y ∈ B <;> simp [hy]
  rw [hsec_L, lintegral_indicator hA, hsec_R, lintegral_indicator hB,
    ouForwardMeasure_eq_withDensity μ₀ ht₂,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      (continuous_ouForwardDensity μ₀ ht₂).measurable.ennreal_ofReal
      ((ouBackwardCondKernel μ₀ t₁ t₂).measurable_coe hA) hB]
  dsimp only [Pi.mul_apply]
  have h_eq_y : ∀ y ∈ B, ENNReal.ofReal (ouForwardDensity μ₀ t₂ y) *
        (ouBackwardCondKernel μ₀ t₁ t₂ y A) =
      ∫⁻ x in A, ENNReal.ofReal (ouTransitionDensity (t₂ - t₁) x y)
        ∂(ouForwardMeasure μ₀ t₁) := fun y _ ↦ by
    have hden := ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ ht₂ y
    rw [ouBackwardCondKernel_apply, withDensity_apply _ hA,
      ← lintegral_const_mul _ ((continuous_ouTransitionDensity_left hΔ y).measurable.div_const
        _).ennreal_ofReal]
    refine setLIntegral_congr_fun hA fun x _ ↦ ?_
    rw [← ENNReal.ofReal_mul hden.le, mul_div_cancel₀ _ hden.ne']
  rw [setLIntegral_congr_fun hB h_eq_y]
  exact lintegral_lintegral_swap ((measurable_ouTransitionDensity_pair (t₂ - t₁)).ennreal_ofReal
    ).aemeasurable

/-- Chapman--Kolmogorov composition for `ouBackwardCondKernel`. -/
theorem ouBackwardCondKernel_comp {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {t₁ t₂ t₃ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃) :
    ouBackwardCondKernel μ₀ t₁ t₂ ∘ₖ ouBackwardCondKernel μ₀ t₂ t₃ =
      ouBackwardCondKernel μ₀ t₁ t₃ := by
  classical
  ext y A hA
  have ht₂ : 0 < t₂ := lt_of_le_of_lt ht₁ h12
  have hden2 (z : Euc(d)) := ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ ht₂ z
  have hden3 := ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ (lt_trans ht₂ h23) y
  have hm_k : Measurable (fun b ↦ (ouBackwardCondKernel μ₀ t₁ t₂ b) A) :=
    Kernel.measurable_coe _ hA
  rw [Kernel.comp_apply' _ _ _ hA]
  conv_lhs =>
    rw [ouBackwardCondKernel_apply, lintegral_withDensity_eq_lintegral_mul _
      ((continuous_ouTransitionDensity_left (sub_pos.mpr h23) y).measurable.div_const
        _).ennreal_ofReal hm_k,
      ouForwardMeasure_eq_withDensity μ₀ ht₂, lintegral_withDensity_eq_lintegral_mul _
        (continuous_ouForwardDensity μ₀ ht₂).measurable.ennreal_ofReal
        (((continuous_ouTransitionDensity_left (sub_pos.mpr h23) y).measurable.div_const
          _).ennreal_ofReal.mul hm_k)]
  dsimp only [Pi.mul_apply]
  calc ∫⁻ z, ENNReal.ofReal (ouForwardDensity μ₀ t₂ z) *
        (ENNReal.ofReal (ouTransitionDensity (t₃ - t₂) z y / ouForwardDensity μ₀ t₃ y) *
          (ouBackwardCondKernel μ₀ t₁ t₂ z) A) ∂volume
      = ∫⁻ z, ∫⁻ x, (if x ∈ A then ENNReal.ofReal ((ouTransitionDensity (t₂ - t₁) x z *
          ouTransitionDensity (t₃ - t₂) z y) / ouForwardDensity μ₀ t₃ y) else 0)
          ∂(ouForwardMeasure μ₀ t₁) ∂volume := lintegral_congr fun z ↦ by
        rw [ouBackwardCondKernel_apply, withDensity_apply _ hA, ← mul_assoc,
          ← lintegral_const_mul _ ((continuous_ouTransitionDensity_left (sub_pos.mpr h12)
            z).measurable.div_const _).ennreal_ofReal, ← lintegral_indicator hA]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ A
        · simp only [Set.indicator_of_mem hx, hx, ↓reduceIte]
          rw [← ENNReal.ofReal_mul (hden2 z).le,
            ← ENNReal.ofReal_mul (mul_nonneg (hden2 z).le
              (div_nonneg (ouTransitionDensity_nonneg _ z y) hden3.le))]
          have h2ne : ouForwardDensity μ₀ t₂ z ≠ 0 := (hden2 z).ne'
          have h3ne : ouForwardDensity μ₀ t₃ y ≠ 0 := hden3.ne'
          congr 1; field_simp
        · simp [hx]
    _ = ∫⁻ x, ∫⁻ z, (if x ∈ A then ENNReal.ofReal ((ouTransitionDensity (t₂ - t₁) x z *
          ouTransitionDensity (t₃ - t₂) z y) / ouForwardDensity μ₀ t₃ y) else 0) ∂volume
          ∂(ouForwardMeasure μ₀ t₁) := lintegral_lintegral_swap (Measurable.ite
        (hA.preimage measurable_snd) (((measurable_ouTransitionDensity_pair _).comp
          measurable_swap).mul ((continuous_ouTransitionDensity_left
            (sub_pos.mpr h23) y).measurable.comp measurable_fst) |>.div_const _).ennreal_ofReal
        measurable_const).aemeasurable
    _ = ((ouBackwardCondKernel μ₀ t₁ t₃) y) A := by
        rw [ouBackwardCondKernel_apply, withDensity_apply _ hA, ← lintegral_indicator hA]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ A
        · simp only [Set.indicator_of_mem hx, hx, ↓reduceIte]
          have hint_z : Integrable (fun z ↦ (ouTransitionDensity (t₂ - t₁) x z *
              ouTransitionDensity (t₃ - t₂) z y) / ouForwardDensity μ₀ t₃ y) volume :=
            ((integrable_ouTransitionDensity (sub_pos.mpr h12) x).mul_const
              ((2 * Real.pi * ouVariance (t₃ - t₂)) ^ (-(d : ℝ) / 2) /
                ouForwardDensity μ₀ t₃ y)).mono' (by fun_prop) (.of_forall fun z ↦ by
              rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (ouTransitionDensity_nonneg _ x z)
                (ouTransitionDensity_nonneg _ z y)) hden3.le), div_eq_mul_inv, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (ouTransitionDensity_le (sub_pos.mpr h23) z y) (inv_nonneg.mpr hden3.le))
                (ouTransitionDensity_nonneg _ x z))
          rw [← ofReal_integral_eq_lintegral_ofReal hint_z (.of_forall fun z ↦ div_nonneg
              (mul_nonneg (ouTransitionDensity_nonneg _ x z) (ouTransitionDensity_nonneg _ z y))
              hden3.le),
            integral_div, ouTransitionDensity_chapmanKolmogorov (sub_pos.mpr h12)
              (sub_pos.mpr h23) x y, show (t₂ - t₁) + (t₃ - t₂) = t₃ - t₁ by ring]
        · simp [hx]

/-- Space-time harmonic Doob $h$-transform weight
$h(s, z) = \rho(z, T_* - s) / \mathcal{N}(0, \mathrm{Id})(z)$ generating the reverse drift
$z + 2 \nabla \log \rho(z, T_* - s) = -z + 2 \nabla \log h(s, z)$. -/
def ouDoobWeight {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star s : ℝ) (z : Euc(d)) : ℝ :=
  ouForwardDensity μ₀ (T_star - s) z / multivariateGaussianPDFReal (0 : Euc(d)) 1 z

/-- Definitional unfolding of `ouDoobWeight`. -/
theorem ouDoobWeight_def {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star s : ℝ) (z : Euc(d)) :
    ouDoobWeight μ₀ T_star s z =
      ouForwardDensity μ₀ (T_star - s) z / multivariateGaussianPDFReal (0 : Euc(d)) 1 z := by
  unfold ouDoobWeight; rfl

/-- Space-time harmonicity of `ouDoobWeight` under the forward Ornstein--Uhlenbeck semigroup
`ouSemigroupOp` for `s₁ ≤ s₂ < T_star`:
$(P_{s_2 - s_1} h(s_2, \cdot))(y) = h(s_1, y)$. -/
theorem ouSemigroupOp_ouDoobWeight {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {T_star s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ < T_star) (y : Euc(d)) :
    ouSemigroupOp (s₂ - s₁) (ouDoobWeight μ₀ T_star s₂) y = ouDoobWeight μ₀ T_star s₁ y := by
  rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
  · simp
  · have hΔ : 0 < s₂ - s₁ := sub_pos.mpr hlt
    have ht₁ : 0 < T_star - s₂ := sub_pos.mpr hs₂
    rw [ouSemigroupOp_of_pos hΔ]
    have hcongr : (fun x : Euc(d) ↦
        ouTransitionDensity (s₂ - s₁) y x * ouDoobWeight μ₀ T_star s₂ x) =
        fun x ↦ (ouForwardDensity μ₀ (T_star - s₂) x * ouTransitionDensity (s₂ - s₁) x y) /
          multivariateGaussianPDFReal (0 : Euc(d)) 1 y := funext fun x ↦ by
      have hFx := (multivariateGaussianPDFReal_zero_one_pos d x).ne'
      have hFy := (multivariateGaussianPDFReal_zero_one_pos d y).ne'
      have hdb := ouTransitionDensity_detailedBalance hΔ y x
      rw [ouDoobWeight_def]
      field_simp [hFx, hFy]
      linear_combination (ouForwardDensity μ₀ (T_star - s₂) x) * hdb
    rw [hcongr, integral_div, ← ouForwardDensity_chapmanKolmogorov μ₀ ht₁ hΔ y,
      show (T_star - s₂) + (s₂ - s₁) = T_star - s₁ by ring, ouDoobWeight_def]

/-- Reverse-time conditional density $q(x, s_2 \mid y, s_1)$ for $0 \le s_1 < s_2 \le T_*$,
defined as the forward-in-$s$ Doob $h$-transform
$\frac{h(s_2, x)}{h(s_1, y)}\,p_{s_2 - s_1}(y, x)$ of the forward OU transition density from $y$
to $x$ (and `0` outside the valid reverse-time domain). -/
def ouReverseCondDensity {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star s₁ s₂ : ℝ)
    (y x : Euc(d)) : ℝ :=
  if 0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ T_star then
    (ouDoobWeight μ₀ T_star s₂ x / ouDoobWeight μ₀ T_star s₁ y) *
      ouTransitionDensity (s₂ - s₁) y x
  else 0

/-- Definitional unfolding of `ouReverseCondDensity`. -/
theorem ouReverseCondDensity_def {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star s₁ s₂ : ℝ)
    (y x : Euc(d)) :
    ouReverseCondDensity μ₀ T_star s₁ s₂ y x =
      if 0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ T_star then
        (ouDoobWeight μ₀ T_star s₂ x / ouDoobWeight μ₀ T_star s₁ y) *
          ouTransitionDensity (s₂ - s₁) y x
      else 0 := by
  unfold ouReverseCondDensity; rfl

/-- Evaluation of `ouReverseCondDensity` on the reverse-time simplex `0 ≤ s₁ < s₂ ≤ T_star`. -/
theorem ouReverseCondDensity_of_lt {d : ℕ} (μ₀ : Measure (Euc(d))) {T_star s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) (hs₂ : s₂ ≤ T_star) (y x : Euc(d)) :
    ouReverseCondDensity μ₀ T_star s₁ s₂ y x =
      (ouDoobWeight μ₀ T_star s₂ x / ouDoobWeight μ₀ T_star s₁ y) *
        ouTransitionDensity (s₂ - s₁) y x := by
  rw [ouReverseCondDensity_def, ite_eq_left ⟨hs₁, hlt, hs₂⟩]

/-- Detailed-balance identity equating the forward-in-$s$ Doob $h$-transform density
`ouReverseCondDensity μ₀ T_star s₁ s₂ y x` with the backward conditional density
`ouBackwardCondDensity μ₀ (T_star - s₂) (T_star - s₁) y x` for `0 ≤ s₁ < s₂ ≤ T_star`. -/
theorem ouReverseCondDensity_eq_ouBackwardCondDensity {d : ℕ} (μ₀ : Measure (Euc(d)))
    {T_star s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) (hs₂ : s₂ ≤ T_star) (y x : Euc(d)) :
    ouReverseCondDensity μ₀ T_star s₁ s₂ y x =
      ouBackwardCondDensity μ₀ (T_star - s₂) (T_star - s₁) y x := by
  rw [ouReverseCondDensity_of_lt μ₀ hs₁ hlt hs₂, ouDoobWeight_def, ouDoobWeight_def,
    ouBackwardCondDensity_def, show T_star - s₁ - (T_star - s₂) = s₂ - s₁ by ring]
  have hFx := (multivariateGaussianPDFReal_zero_one_pos d x).ne'
  have hFy := (multivariateGaussianPDFReal_zero_one_pos d y).ne'
  by_cases hρy : ouForwardDensity μ₀ (T_star - s₁) y = 0
  · simp only [hρy, div_zero, zero_div, zero_mul]
  · have hdb := ouTransitionDensity_detailedBalance (sub_pos.mpr hlt) y x
    field_simp [hFx, hFy, hρy]
    linear_combination (ouForwardDensity μ₀ (T_star - s₂) x) * hdb

/-- Reverse-time Markov transition kernel $q(\cdot, s_2 \mid \cdot, s_1)$ for
$0 \le s_1 < s_2 \le T_*$, defined via the forward-in-$s$ Doob $h$-transform of the OU transition
density $p_{s_2 - s_1}(y, x)$ (and extending to `Kernel.id` outside $0 \le s_1 < s_2 \le T_*$). -/
def ouReverseKernel {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (T_star s₁ s₂ : ℝ) : Kernel (Euc(d)) (Euc(d)) :=
  @ite _ (0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ T_star) (Classical.propDecidable _)
    ⟨fun y ↦ (ouForwardMeasure μ₀ (T_star - s₂)).withDensity fun x ↦
        ENNReal.ofReal (multivariateGaussianPDFReal (0 : Euc(d)) 1 y *
          ouTransitionDensity (s₂ - s₁) y x /
          (multivariateGaussianPDFReal (0 : Euc(d)) 1 x *
            ouForwardDensity μ₀ (T_star - s₁) y)),
      Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        classical
        have hm_F : Measurable (multivariateGaussianPDFReal (0 : Euc(d)) 1) :=
          measurable_multivariateGaussianPDFReal (0 : Euc(d)) 1
        have hm_den : Measurable (ouForwardDensity μ₀ (T_star - s₁)) := by
          rw [ouForwardDensity_def]
          exact (measurable_ouTransitionDensity_pair (T_star - s₁)).stronglyMeasurable
            |>.integral_prod_left.measurable
        have hm_td : Measurable (fun p : Euc(d) × Euc(d) ↦
            ouTransitionDensity (s₂ - s₁) p.2 p.1) := by
          simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
            (measurable_ouTransitionDensity_pair (s₂ - s₁)).comp measurable_swap
        have hm_num : Measurable (fun p : Euc(d) × Euc(d) ↦
            multivariateGaussianPDFReal (0 : Euc(d)) 1 p.2 *
              ouTransitionDensity (s₂ - s₁) p.2 p.1) :=
          (hm_F.comp measurable_snd).mul hm_td
        have hm_den2 : Measurable (fun p : Euc(d) × Euc(d) ↦
            multivariateGaussianPDFReal (0 : Euc(d)) 1 p.1 *
              ouForwardDensity μ₀ (T_star - s₁) p.2) :=
          (hm_F.comp measurable_fst).mul (hm_den.comp measurable_snd)
        have hm : Measurable (fun p : Euc(d) × Euc(d) ↦ if p.1 ∈ s then ENNReal.ofReal
            (multivariateGaussianPDFReal (0 : Euc(d)) 1 p.2 *
              ouTransitionDensity (s₂ - s₁) p.2 p.1 /
              (multivariateGaussianPDFReal (0 : Euc(d)) 1 p.1 *
                ouForwardDensity μ₀ (T_star - s₁) p.2)) else 0) :=
          Measurable.ite (hs.preimage measurable_fst)
            (hm_num.div hm_den2).ennreal_ofReal measurable_const
        simp_rw [withDensity_apply _ hs, ← lintegral_indicator hs, Set.indicator_apply]
        exact hm.lintegral_prod_left'⟩
    Kernel.id

/-- Kernel application of `ouReverseKernel` on the reverse-time simplex `0 ≤ s₁ < s₂ ≤ T_star`. -/
theorem ouReverseKernel_apply_of_lt {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {T_star s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) (hs₂ : s₂ ≤ T_star) (y : Euc(d)) :
    ouReverseKernel μ₀ T_star s₁ s₂ y =
      (ouForwardMeasure μ₀ (T_star - s₂)).withDensity fun x ↦
        ENNReal.ofReal (multivariateGaussianPDFReal (0 : Euc(d)) 1 y *
          ouTransitionDensity (s₂ - s₁) y x /
          (multivariateGaussianPDFReal (0 : Euc(d)) 1 x *
            ouForwardDensity μ₀ (T_star - s₁) y)) := by
  dsimp only [ouReverseKernel]
  split_ifs with h
  · rfl
  · exact absurd ⟨hs₁, hlt, hs₂⟩ h

/-- **Identification of `ouReverseKernel` with `ProbabilityTheory.doobInhomogOp`**:
for $0 \le s_1 < s_2 < T_*$, integrating any observable $\varphi$ against
`ouReverseKernel μ₀ T_star s₁ s₂ y` coincides directly with the inhomogeneous Doob $h$-transform
`doobInhomogOp ouSemigroupOp (ouDoobWeight μ₀ T_star) s₁ s₂ φ y`. -/
theorem integral_ouReverseKernel_eq_doobInhomogOp {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {T_star s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂)
    (hs₂ : s₂ < T_star) (φ : Euc(d) → ℝ) (y : Euc(d)) :
    ∫ x : Euc(d), φ x ∂(ouReverseKernel μ₀ T_star s₁ s₂ y) =
      doobInhomogOp ouSemigroupOp (ouDoobWeight μ₀ T_star) s₁ s₂ φ y := by
  have ht₂ : 0 < T_star - s₂ := sub_pos.mpr hs₂
  have hΔ : 0 < s₂ - s₁ := sub_pos.mpr hlt
  have hm_F : Measurable (multivariateGaussianPDFReal (0 : Euc(d)) 1) :=
    measurable_multivariateGaussianPDFReal 0 1
  have hm_w : Measurable (fun x : Euc(d) ↦
      multivariateGaussianPDFReal (0 : Euc(d)) 1 y * ouTransitionDensity (s₂ - s₁) y x /
        (multivariateGaussianPDFReal (0 : Euc(d)) 1 x *
          ouForwardDensity μ₀ (T_star - s₁) y)) :=
    (measurable_const.mul (continuous_ouTransitionDensity_right hΔ y).measurable).div
      (hm_F.mul measurable_const)
  rw [ouReverseKernel_apply_of_lt μ₀ hs₁ hlt hs₂.le,
    ouForwardMeasure_eq_withDensity μ₀ ht₂,
    ← withDensity_mul volume (continuous_ouForwardDensity μ₀ ht₂).measurable.ennreal_ofReal
      hm_w.ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul
      ((continuous_ouForwardDensity μ₀ ht₂).measurable.ennreal_ofReal.mul hm_w.ennreal_ofReal)
      (.of_forall fun _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top),
    doobInhomogOp_apply, ouSemigroupOp_of_pos hΔ, ← integral_div]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [Pi.mul_apply]
  have hnn1 := ouForwardDensity_nonneg μ₀ (T_star - s₂) x
  have hnn2 : 0 ≤ multivariateGaussianPDFReal (0 : Euc(d)) 1 y *
      ouTransitionDensity (s₂ - s₁) y x /
      (multivariateGaussianPDFReal (0 : Euc(d)) 1 x *
        ouForwardDensity μ₀ (T_star - s₁) y) :=
    div_nonneg (mul_nonneg (multivariateGaussianPDFReal_zero_one_pos d y).le
      (ouTransitionDensity_nonneg _ y x))
      (mul_nonneg (multivariateGaussianPDFReal_zero_one_pos d x).le
        (ouForwardDensity_nonneg μ₀ (T_star - s₁) y))
  rw [← ENNReal.ofReal_mul hnn1, ENNReal.toReal_ofReal (mul_nonneg hnn1 hnn2),
    smul_eq_mul, ouDoobWeight_def, ouDoobWeight_def]
  have hFx := (multivariateGaussianPDFReal_zero_one_pos d x).ne'
  have hFy := (multivariateGaussianPDFReal_zero_one_pos d y).ne'
  by_cases hρy : ouForwardDensity μ₀ (T_star - s₁) y = 0
  · simp only [hρy, mul_zero, div_zero, zero_div, zero_mul]
  · field_simp [hFx, hFy, hρy]

/-- **Detailed-balance identification of `ouReverseKernel` with `ouBackwardCondKernel`**:
for $0 \le s_1 < s_2 \le T_*$, detailed balance of the OU transition density wrt
$\mathcal{N}(0, \mathrm{Id})$ identifies the forward-in-$s$ Doob $h$-transform kernel
`ouReverseKernel μ₀ T_star s₁ s₂` with `ouBackwardCondKernel μ₀ (T_star - s₂) (T_star - s₁)`. -/
theorem ouReverseKernel_eq_ouBackwardCondKernel {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {T_star s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) (hs₂ : s₂ ≤ T_star) :
    ouReverseKernel μ₀ T_star s₁ s₂ =
      ouBackwardCondKernel μ₀ (T_star - s₂) (T_star - s₁) := by
  ext y : 1
  rw [ouReverseKernel_apply_of_lt μ₀ hs₁ hlt hs₂, ouBackwardCondKernel_apply]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  have hFx := (multivariateGaussianPDFReal_zero_one_pos d x).ne'
  have hdb := ouTransitionDensity_detailedBalance (sub_pos.mpr hlt) y x
  rw [show T_star - s₁ - (T_star - s₂) = s₂ - s₁ by ring,
    show multivariateGaussianPDFReal (0 : Euc(d)) 1 y * ouTransitionDensity (s₂ - s₁) y x =
      multivariateGaussianPDFReal (0 : Euc(d)) 1 x * ouTransitionDensity (s₂ - s₁) x y from by
        linear_combination hdb,
    mul_div_mul_left _ _ hFx]

/-- `ouReverseKernel μ₀ T_star s₁ s₂` is a Markov kernel for `0 ≤ s₁ < s₂ ≤ T_star` and `μ₀ ≠ 0`.
-/
theorem isMarkovKernel_ouReverseKernel {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {T_star s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) (hs₂ : s₂ ≤ T_star) :
    IsMarkovKernel (ouReverseKernel μ₀ T_star s₁ s₂) := by
  rw [ouReverseKernel_eq_ouBackwardCondKernel μ₀ hs₁ hlt hs₂]
  exact isMarkovKernel_ouBackwardCondKernel μ₀ hμ₀ (sub_nonneg.mpr hs₂) (sub_lt_sub_left hlt T_star)

/-- Forward measure transport along `ouReverseKernel`:
`μ_{T_* - s₁}.bind (ouReverseKernel μ₀ T_star s₁ s₂) = μ_{T_* - s₂}`. -/
theorem ouForwardMeasure_bind_ouReverseKernel {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {T_star s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) (hs₂ : s₂ ≤ T_star) :
    (ouForwardMeasure μ₀ (T_star - s₁)).bind (ouReverseKernel μ₀ T_star s₁ s₂) =
      ouForwardMeasure μ₀ (T_star - s₂) := by
  rw [ouReverseKernel_eq_ouBackwardCondKernel μ₀ hs₁ hlt hs₂]
  exact ouForwardMeasure_bind_ouBackwardCondKernel μ₀ hμ₀ (sub_nonneg.mpr hs₂)
    (sub_lt_sub_left hlt T_star)

/-- Joint-law time-reversal identity: `(ouJointLaw μ₀ t).map Prod.swap = μ_t ⊗ₘ ouReverseKernel`. -/
theorem ouJointLaw_map_swap_eq_compProd {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {t : ℝ} (ht : 0 < t) :
    (ouJointLaw μ₀ t).map Prod.swap =
      (ouForwardMeasure μ₀ t) ⊗ₘ (ouReverseKernel μ₀ t 0 t) := by
  rw [ouReverseKernel_eq_ouBackwardCondKernel μ₀ le_rfl ht le_rfl, sub_self, sub_zero,
    ouJointLaw_def]
  simpa [ouForwardMeasure_zero, sub_zero] using
    compProd_ouBackwardCondKernel_eq_map_swap μ₀ hμ₀ le_rfl ht

/-- Chapman--Kolmogorov composition for `ouReverseKernel`. -/
theorem ouReverseKernel_comp {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {T_star s₁ s₂ s₃ : ℝ} (hs₁ : 0 ≤ s₁) (h12 : s₁ < s₂) (h23 : s₂ < s₃)
    (hs₃ : s₃ ≤ T_star) :
    ouReverseKernel μ₀ T_star s₂ s₃ ∘ₖ ouReverseKernel μ₀ T_star s₁ s₂ =
      ouReverseKernel μ₀ T_star s₁ s₃ := by
  rw [ouReverseKernel_eq_ouBackwardCondKernel μ₀ (hs₁.trans h12.le) h23 hs₃,
    ouReverseKernel_eq_ouBackwardCondKernel μ₀ hs₁ h12 (h23.le.trans hs₃),
    ouReverseKernel_eq_ouBackwardCondKernel μ₀ hs₁ (h12.trans h23) hs₃]
  exact ouBackwardCondKernel_comp μ₀ hμ₀ (sub_nonneg.mpr hs₃)
    (sub_lt_sub_left h23 T_star) (sub_lt_sub_left h12 T_star)

/-- Time-homogeneity of the forward OU transition kernel:
$p(t_2 + t_0 \mid t_1 + t_0) = p(t_2 \mid t_1)$. -/
theorem ouTransitionKernel_time_homogeneous {d : ℕ} (t₁ t₂ t₀ : ℝ) :
    ouTransitionKernel ((t₂ + t₀) - (t₁ + t₀)) = ouTransitionKernel (t₂ - t₁) (d := d) := by
  ring_nf

/-- Non-homogeneity witness for `ouReverseKernel`. -/
theorem ouReverseKernel_not_time_homogeneous :
    ∃ (d : ℕ) (μ₀ : Measure (Euc(d))) (_ : IsFiniteMeasure μ₀) (T_star s₁ s₂ s₀ : ℝ),
      0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ + s₀ ≤ T_star ∧ 0 ≤ s₀ ∧ μ₀ ≠ 0 ∧
        ouReverseKernel μ₀ T_star (s₁ + s₀) (s₂ + s₀) ≠ ouReverseKernel μ₀ T_star s₁ s₂ := by
  refine ⟨1, Measure.dirac (0 : Euc(1)), inferInstance, 2, 0, 1, 1 / 2, le_rfl, zero_lt_one,
    by norm_num, by norm_num, Measure.dirac_ne_zero, fun h ↦ ?_⟩
  let μ₀ := Measure.dirac (0 : Euc(1))
  have hca : Continuous (ouBackwardCondDensity μ₀ (1 / 2) (3 / 2) 0) :=
    ((continuous_ouForwardDensity μ₀ (by norm_num)).mul
      (continuous_ouTransitionDensity_left (by norm_num : (0 : ℝ) < 3 / 2 - 1 / 2) 0)).div_const _
  have hcb : Continuous (ouBackwardCondDensity μ₀ 1 2 0) :=
    ((continuous_ouForwardDensity μ₀ one_pos).mul
      (continuous_ouTransitionDensity_left (by norm_num : (0 : ℝ) < 2 - 1) 0)).div_const _
  have h0 : ouReverseKernel μ₀ 2 (0 + 1 / 2) (1 + 1 / 2) 0 =
      ouReverseKernel μ₀ 2 0 1 0 := congrArg (fun κ : Kernel (Euc(1)) (Euc(1)) ↦ κ 0) h
  rw [ouReverseKernel_eq_ouBackwardCondKernel μ₀ (by norm_num) (by norm_num) (by norm_num),
    ouReverseKernel_eq_ouBackwardCondKernel μ₀ le_rfl one_pos (by norm_num),
    ouBackwardCondKernel_eq_withDensity_ouBackwardCondDensity μ₀ (by norm_num) (by norm_num) 0,
    ouBackwardCondKernel_eq_withDensity_ouBackwardCondDensity μ₀ (by norm_num) (by norm_num) 0]
    at h0
  simp only [show (2 : ℝ) - (0 + 1 / 2) = 3 / 2 by norm_num,
    show (2 : ℝ) - (1 + 1 / 2) = 1 / 2 by norm_num, sub_zero,
    show (2 : ℝ) - 1 = 1 by norm_num] at h0
  have hae : (fun x : Euc(1) ↦ ENNReal.ofReal (ouBackwardCondDensity μ₀ (1 / 2) (3 / 2) 0 x))
      =ᵐ[volume] fun x ↦ ENNReal.ofReal (ouBackwardCondDensity μ₀ 1 2 0 x) := by
    have ha := Measure.rnDeriv_withDensity (volume : Measure (Euc(1))) hca.measurable.ennreal_ofReal
    have hb := Measure.rnDeriv_withDensity (volume : Measure (Euc(1))) hcb.measurable.ennreal_ofReal
    exact ha.symm.trans (h0 ▸ hb)
  have hreal : ouBackwardCondDensity μ₀ (1 / 2) (3 / 2) 0 =ᵐ[volume]
      ouBackwardCondDensity μ₀ 1 2 0 := hae.mono fun x hx ↦ by
    have hc := congrArg ENNReal.toReal hx; dsimp only at hc
    rwa [ENNReal.toReal_ofReal (ouBackwardCondDensity_nonneg _ _ _ _ _),
      ENNReal.toReal_ofReal (ouBackwardCondDensity_nonneg _ _ _ _ _)] at hc
  have heq0 := congrFun ((Continuous.ae_eq_iff_eq volume hca hcb).mp hreal) 0
  have hρ_dirac (t : ℝ) (ht : 0 < t) :
      ouForwardDensity μ₀ t 0 = (2 * Real.pi * ouVariance t) ^ (-(1 : ℝ) / 2) := by
    simp [μ₀, ouForwardDensity_apply, ouTransitionDensity_of_pos ht]
  simp only [ouBackwardCondDensity_def, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num] at heq0
  rw [hρ_dirac (1 / 2) (by norm_num), hρ_dirac (3 / 2) (by norm_num), hρ_dirac 1 one_pos,
    hρ_dirac 2 two_pos, ouTransitionDensity_of_pos one_pos] at heq0
  simp only [Nat.cast_one, smul_zero, sub_self, norm_zero, sq, mul_zero, neg_zero, zero_div,
    Real.exp_zero, mul_one] at heq0
  have hsq := congrArg (fun r : ℝ ↦ (2 * Real.pi) * r ^ 2) heq0
  have hv12 := ouVariance_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hv1 := ouVariance_pos (one_pos : (0 : ℝ) < 1)
  have hv32 := ouVariance_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hv2 := ouVariance_pos (two_pos : (0 : ℝ) < 2)
  have hsimp (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      2 * Real.pi * ((2 * Real.pi * a) ^ (-(1 : ℝ) / 2) *
        (2 * Real.pi * b) ^ (-(1 : ℝ) / 2) / (2 * Real.pi * c) ^ (-(1 : ℝ) / 2)) ^ 2 =
      c / (a * b) := by
    rw [div_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one]; field_simp
  rw [hsimp _ _ _ hv12 hv1 hv32, hsimp _ _ _ hv1 hv1 hv2] at hsq
  have hval : ouVariance (1 / 2) * ouVariance 2 = ouVariance 1 * ouVariance (3 / 2) := by
    field_simp [hv12.ne', hv1.ne', hv32.ne', hv2.ne'] at hsq; linarith
  simp only [ouVariance_apply, show -2 * (3 / 2 : ℝ) = -1 + -2 by ring,
    show -2 * (2 : ℝ) = -2 + -2 by ring, show -2 * (1 / 2 : ℝ) = -1 by ring,
    show -2 * (1 : ℝ) = -2 by ring, Real.exp_add] at hval
  have he2sq : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h1 : 0 < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have h2 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  nlinarith [mul_pos (mul_pos h1 (Real.exp_pos (-1))) h2]

/-- Reverse past-expectation function $a(y, s) = \mathbb{E}[\varphi(X_{t_1}) \mid X_{T_* - s} = y]$
for $s < T_* - t_1$, extending to $\varphi(y)$ at $s \ge T_* - t_1$. -/
def ouReversePastExpectation {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (T_star t₁ : ℝ) (φ : Euc(d) → ℝ) (s : ℝ) (y : Euc(d)) : ℝ :=
  if s < T_star - t₁ then ∫ x : Euc(d), φ x ∂(ouBackwardCondKernel μ₀ t₁ (T_star - s) y)
  else φ y

/-- Identification of `ouReversePastExpectation` with `ouCevV` started from
`ouForwardMeasure μ₀ t₁`. -/
theorem ouReversePastExpectation_eq_ouCevV_forward {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {T_star t₁ : ℝ} (ht₁ : 0 ≤ t₁) (φ : Euc(d) → ℝ) (s : ℝ) (y : Euc(d)) :
    ouReversePastExpectation μ₀ T_star t₁ φ s y =
      ouCevV (ouForwardMeasure μ₀ t₁) (T_star - t₁) φ s y := by
  by_cases hs : s < T_star - t₁
  · have hlt : t₁ < T_star - s := by linarith
    rw [ouReversePastExpectation, ite_eq_left hs, ouCevV_of_lt _ hs,
      integral_ouBackwardCondKernel μ₀ hlt φ y,
      show (T_star - t₁) - s = (T_star - s) - t₁ by ring,
      ← integral_ouTransitionDensity_ouForwardMeasure μ₀ ht₁ hlt y, ← ouForwardDensity_apply]
    simp_rw [← mul_div_assoc, integral_div]
  · simp [ouReversePastExpectation, hs, ouCevV_of_le _ (le_of_not_gt hs)]

/-- **Reverse Kolmogorov backward PDE for `ouReversePastExpectation`**:
$\partial_s a(y, s) = -R[a(\cdot, s), s](y)$ for $0 \le t_1$ and $s < T_* - t_1$. -/
theorem hasDerivAt_ouReversePastExpectation {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {T_star t₁ s : ℝ} (ht₁ : 0 ≤ t₁) (hs : s < T_star - t₁)
    {φ : Euc(d) → ℝ} (hφ : IsBoundedMeasurable φ) (y : Euc(d)) :
    HasDerivAt (fun u ↦ ouReversePastExpectation μ₀ T_star t₁ φ u y)
      (-reverseGenerator (fun z t ↦ ouForwardDensity μ₀ t z) T_star
        (ouReversePastExpectation μ₀ T_star t₁ φ s) s y) s := by
  have hlt : t₁ < T_star - s := by linarith
  have hd := hasDerivAt_ouCevV (ouForwardMeasure μ₀ t₁) (ouForwardMeasure_ne_zero μ₀ hμ₀ t₁) hs hφ y
  simp_rw [ouReversePastExpectation_eq_ouCevV_forward μ₀ ht₁ φ]
  rw [show ouReversePastExpectation μ₀ T_star t₁ φ s =
      ouCevV (ouForwardMeasure μ₀ t₁) (T_star - t₁) φ s from
    funext (ouReversePastExpectation_eq_ouCevV_forward μ₀ ht₁ φ s)]
  have hgen : reverseGenerator (fun z t ↦ ouForwardDensity (ouForwardMeasure μ₀ t₁) t z)
      (T_star - t₁) (ouCevV (ouForwardMeasure μ₀ t₁) (T_star - t₁) φ s) s y =
      reverseGenerator (fun z t ↦ ouForwardDensity μ₀ t z) T_star
        (ouCevV (ouForwardMeasure μ₀ t₁) (T_star - t₁) φ s) s y := by
    have hfun : (fun z ↦ ouForwardDensity (ouForwardMeasure μ₀ t₁) ((T_star - t₁) - s) z) =
        fun z ↦ ouForwardDensity μ₀ (T_star - s) z := funext fun z ↦ by
      rw [show (T_star - t₁) - s = (T_star - s) - t₁ by ring,
        ← integral_ouTransitionDensity_ouForwardMeasure μ₀ ht₁ hlt z, ouForwardDensity_apply]
    simp only [reverseGenerator_apply, hfun]
  rwa [← hgen]

/-- Terminal convergence of `ouReversePastExpectation` as $s \to (T_* - t_1)^-$ for $t_1 > 0$. -/
theorem tendsto_ouReversePastExpectation_terminal {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≠ 0) {T_star t₁ : ℝ} (ht₁ : 0 < t₁)
    {φ : Euc(d) → ℝ} (hφ : IsBoundedMeasurable φ) (y : Euc(d)) (hφ_cont : ContinuousAt φ y) :
    Filter.Tendsto (fun s ↦ ouReversePastExpectation μ₀ T_star t₁ φ s y)
      (𝓝[<] (T_star - t₁)) (𝓝 (φ y)) := by
  have hm_eq := ouForwardMeasure_eq_withDensity μ₀ ht₁
  let ρ₁ := ouForwardDensity μ₀ t₁
  have hρ₁_le : ∀ z, ρ₁ z ≤ (2 * Real.pi * ouVariance t₁) ^ (-(d : ℝ) / 2) *
      (μ₀ univ).toReal := fun z ↦ by
    rw [show ρ₁ z = ∫ w, ouTransitionDensity t₁ w z ∂μ₀ from ouForwardDensity_apply _ _ _]
    calc ∫ w, ouTransitionDensity t₁ w z ∂μ₀
        ≤ ∫ _, (2 * Real.pi * ouVariance t₁) ^ (-(d : ℝ) / 2) ∂μ₀ :=
          integral_mono (integrable_ouTransitionDensity_left μ₀ ht₁ z) (integrable_const _)
            fun w ↦ ouTransitionDensity_le ht₁ w z
      _ = _ := by simp [Measure.real_def, mul_comm]
  have : IsFiniteMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (ρ₁ z)) := by
    rw [← hm_eq]; infer_instance
  refine (tendsto_ouCevV_terminal (continuous_ouForwardDensity μ₀ ht₁).measurable
    (ouForwardDensity_nonneg μ₀ t₁) hρ₁_le (T_star - t₁)
    (continuous_ouForwardDensity μ₀ ht₁).continuousAt
    (ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ ht₁ y) hφ hφ_cont).congr fun s ↦ ?_
  rw [← hm_eq]
  exact (ouReversePastExpectation_eq_ouCevV_forward μ₀ ht₁.le φ s y).symm

/-- **Past--future duality**:
for $0 \le t_1 < t_2 \le T_*$ and nonzero finite $\mu_0$, with $s_1 = T_* - t_1$ and
$s_2 = T_* - t_2$, the forward-time backward conditional kernel $\rho(\cdot, t_1 \mid \cdot, t_2)$
and the reverse-time Doob $h$-transform kernel $q(\cdot, s_1 \mid \cdot, s_2)$ are Markov kernels
that coincide measure-wise, density-wise, and in expectation. -/
theorem past_future_duality {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {T_star t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂) (ht₂ : t₂ ≤ T_star) :
    let s₁ := T_star - t₁
    let s₂ := T_star - t₂
    IsMarkovKernel (ouBackwardCondKernel μ₀ t₁ t₂) ∧
      IsMarkovKernel (ouReverseKernel μ₀ T_star s₂ s₁) ∧
      ouBackwardCondKernel μ₀ t₁ t₂ = ouReverseKernel μ₀ T_star s₂ s₁ ∧
      (∀ y x, ouBackwardCondDensity μ₀ t₁ t₂ y x = ouReverseCondDensity μ₀ T_star s₂ s₁ y x) ∧
      (∀ (φ : Euc(d) → ℝ) (y : Euc(d)),
        ∫ x, φ x ∂(ouBackwardCondKernel μ₀ t₁ t₂ y) =
          ∫ x, φ x ∂(ouReverseKernel μ₀ T_star s₂ s₁ y)) := by
  intro s₁ s₂
  have hs₂_nn : 0 ≤ s₂ := sub_nonneg.mpr ht₂
  have hs_lt : s₂ < s₁ := sub_lt_sub_left hlt T_star
  have hs₁_le : s₁ ≤ T_star := sub_le_self T_star ht₁
  have h1 : T_star - s₁ = t₁ := sub_sub_cancel T_star t₁
  have h2 : T_star - s₂ = t₂ := sub_sub_cancel T_star t₂
  have hmk : IsMarkovKernel (ouBackwardCondKernel μ₀ t₁ t₂) :=
    isMarkovKernel_ouBackwardCondKernel μ₀ hμ₀ ht₁ hlt
  have hmk_rev : IsMarkovKernel (ouReverseKernel μ₀ T_star s₂ s₁) :=
    isMarkovKernel_ouReverseKernel μ₀ hμ₀ hs₂_nn hs_lt hs₁_le
  have hker : ouBackwardCondKernel μ₀ t₁ t₂ = ouReverseKernel μ₀ T_star s₂ s₁ := by
    rw [ouReverseKernel_eq_ouBackwardCondKernel μ₀ hs₂_nn hs_lt hs₁_le, h1, h2]
  refine ⟨hmk, hmk_rev, hker, fun y x ↦ ?_, fun φ y ↦ by rw [hker]⟩
  rw [ouReverseCondDensity_eq_ouBackwardCondDensity μ₀ hs₂_nn hs_lt hs₁_le, h1, h2]

end ReverseKernelAndPastFuture

end Papers.arxiv_2501_17054

end
