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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2501_17054.KernelAndForward
public import Papers.arxiv_2501_17054.PDE

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Conditional Origin, Score Identity, and Hyperbolic Reverse Drifts

Formalization in Lean 4 under standard Lean axioms of the conditional-origin formulation of
the Ornstein--Uhlenbeck reverse diffusion drift (`reverse_diff.tex`,
Section 4.1, ):

1. The expected initial position $\overline{\mathbf{x}}_0(x, t)$ (`ouExpectedOrigin`), its
   Bayes conditional-expectation characterization (`condExp_fst_ouJointLaw`), and the score
   identity $\nabla_x \log \rho(x, t) =
   \frac{\mathrm{e}^{-t}\overline{\mathbf{x}}_0(x, t) - x}{1 - \mathrm{e}^{-2t}}$
   (`eucGrad_log_ouForwardDensity_eq`).
2. The reverse SDE drift `ouReverseDrift` and its two hyperbolic trigonometric forms
   (`reverseDrift_eq_tanh_cosh`, `reverseDrift_eq_tanh_half_csch`).
3. Large-$t$ and small-$t$ asymptotics of `reverseDriftOfOrigin`
   (`tendsto_reverseDriftOfOrigin_atTop`, `tendsto_reverseDriftOfOrigin_sub_inv_mul`).

## Main declarations

* `Papers.arxiv_2501_17054.ouExpectedOrigin`,
  `Papers.arxiv_2501_17054.condExp_fst_ouJointLaw`,
  `Papers.arxiv_2501_17054.eucGrad_log_ouForwardDensity_eq`.
* `Papers.arxiv_2501_17054.ouReverseDrift`,
  `Papers.arxiv_2501_17054.ouReverseDrift_eq_expectedOrigin`,
  `Papers.arxiv_2501_17054.reverseDrift_eq_tanh_cosh`,
  `Papers.arxiv_2501_17054.reverseDrift_eq_tanh_half_csch`.
* `Papers.arxiv_2501_17054.reverseDriftOfOrigin`,
  `Papers.arxiv_2501_17054.tendsto_reverseDriftOfOrigin_atTop`,
  `Papers.arxiv_2501_17054.tendsto_reverseDriftOfOrigin_sub_inv_mul`.

## Source correspondence

`reverse_diff.tex`:
* :
  `\eqref{eq:rev_dynam}`, `\eqref{eq:exp_x0}`--`\eqref{eq:reverse_SDE_alternative_form}`,
  , ,
  `\eqref{eq:reverse_SDE_alternative1}`--`\eqref{eq:reverse_SDE_alternative2}`,
  `\eqref{eq:reverse_SDE_simplified}`, `\eqref{eq:reverse_SDE_t0}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2501_17054

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)


/-! ### 1. Conditional Origin, Score Formula, and Hyperbolic Reverse Drifts -/

section ConditionalOriginAndScore

/-- Average foot of characteristics (expected origin)
$\overline{\mathbf{x}}_0(x, t) = \rho(x, t)^{-1} \int y\,p_t(y, x)\,\mathrm{d}\mu_0(y)$
for initial law `μ₀` at forward time `t`. -/
def ouExpectedOrigin {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) (x : Euc(d)) : Euc(d) :=
  (ouForwardDensity μ₀ t x)⁻¹ • ∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀

/-- Definitional unfolding of `ouExpectedOrigin`. -/
theorem ouExpectedOrigin_def {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) :
    ouExpectedOrigin μ₀ t = fun x ↦
      (ouForwardDensity μ₀ t x)⁻¹ • ∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀ := rfl

/-- Pointwise evaluation of `ouExpectedOrigin`. -/
@[simp, grind =]
theorem ouExpectedOrigin_apply {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) (x : Euc(d)) :
    ouExpectedOrigin μ₀ t x =
      (ouForwardDensity μ₀ t x)⁻¹ • ∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀ := rfl

private lemma norm_exp_neg_half_sq_mul_le (u : ℝ) :
    u * Real.exp (-u ^ 2 / 2) ≤ 1 := by
  have h1 : u ≤ u ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (u - 1)]
  have h2 : u ^ 2 / 2 + 1 ≤ Real.exp (u ^ 2 / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (u ^ 2 / 2)
  have hexp : Real.exp (-u ^ 2 / 2) = (Real.exp (u ^ 2 / 2))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  rw [hexp]
  exact (mul_le_mul_of_nonneg_right (h1.trans h2) (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq
    (mul_inv_cancel₀ (Real.exp_pos _).ne')

private lemma norm_ouTransitionDensity_smul_id_le {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc(d)) :
    ‖ouTransitionDensity t y x • y‖ ≤
      (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) * Real.exp t *
        (Real.sqrt (ouVariance t) + ‖x‖) := by
  have hv : 0 < ouVariance t := ouVariance_pos ht
  have hs : 0 < Real.sqrt (ouVariance t) := Real.sqrt_pos.mpr hv
  let u : ℝ := ‖x - Real.exp (-t) • y‖ / Real.sqrt (ouVariance t)
  have hu_sq : -‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t) = -u ^ 2 / 2 := by
    dsimp only [u]; rw [div_pow, Real.sq_sqrt hv.le]; ring
  have hbound_u : ‖x - Real.exp (-t) • y‖ *
      Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) ≤ Real.sqrt (ouVariance t) := by
    rw [hu_sq]
    have heq : ‖x - Real.exp (-t) • y‖ = Real.sqrt (ouVariance t) * u := by
      dsimp only [u]; exact (mul_div_cancel₀ _ hs.ne').symm
    rw [heq, mul_assoc]
    exact mul_le_of_le_one_right hs.le (norm_exp_neg_half_sq_mul_le u)
  have hy_le : ‖y‖ ≤ Real.exp t * (‖x - Real.exp (-t) • y‖ + ‖x‖) := by
    have htr : ‖Real.exp (-t) • y‖ ≤ ‖x‖ + ‖x - Real.exp (-t) • y‖ := by
      calc ‖Real.exp (-t) • y‖ = ‖x - (x - Real.exp (-t) • y)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖x - Real.exp (-t) • y‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at htr
    have he := mul_le_mul_of_nonneg_left htr (Real.exp_pos t).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at he
    exact he.trans_eq (by ring)
  have hexp_le : Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hcore :
      Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) * ‖y‖ ≤
        Real.exp t * (Real.sqrt (ouVariance t) + ‖x‖) := by
    calc Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) * ‖y‖
        ≤ Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) *
            (Real.exp t * (‖x - Real.exp (-t) • y‖ + ‖x‖)) :=
          mul_le_mul_of_nonneg_left hy_le (Real.exp_pos _).le
      _ = Real.exp t * (‖x - Real.exp (-t) • y‖ *
            Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) +
            ‖x‖ * Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t))) := by ring
      _ ≤ Real.exp t * (Real.sqrt (ouVariance t) + ‖x‖ * 1) := by gcongr
      _ = Real.exp t * (Real.sqrt (ouVariance t) + ‖x‖) := by ring
  calc ‖ouTransitionDensity t y x • y‖
      = (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
          (Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t)) * ‖y‖) := by
        rw [norm_smul, Real.norm_of_nonneg (ouTransitionDensity_nonneg t y x),
          ouTransitionDensity_of_pos ht y x, mul_assoc]
    _ ≤ (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) *
          (Real.exp t * (Real.sqrt (ouVariance t) + ‖x‖)) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) * Real.exp t *
          (Real.sqrt (ouVariance t) + ‖x‖) := by ring

/-- For any finite measure `μ₀`, `t > 0`, and `x : Euc(d)`, `y ↦ p_t(y, x) • y` is bounded and
hence `μ₀`-integrable. -/
theorem integrable_ouTransitionDensity_smul_id {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    Integrable (fun y : Euc(d) ↦ ouTransitionDensity t y x • y) μ₀ :=
  (integrable_const ((2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) * Real.exp t *
    (Real.sqrt (ouVariance t) + ‖x‖))).mono'
    ((continuous_ouTransitionDensity_left ht x).smul continuous_id).aestronglyMeasurable
    (.of_forall fun y ↦ norm_ouTransitionDensity_smul_id_le ht y x)

/-- Continuity of `x ↦ ∫ y, p_t(y, x) • y ∂μ₀` for finite `μ₀` and `t > 0`. -/
theorem continuous_integral_ouTransitionDensity_smul_id {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {t : ℝ} (ht : 0 < t) :
    Continuous (fun x : Euc(d) ↦ ∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let R : ℝ := ‖x₀‖ + 1
  have hv_pos : 0 < ouVariance t := ouVariance_pos ht
  have hmem : closedBall x₀ 1 ∈ 𝓝 x₀ := closedBall_mem_nhds x₀ zero_lt_one
  refine continuousAt_of_dominated (F := fun x y ↦ ouTransitionDensity t y x • y)
    (bound := fun _ ↦ (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) * Real.exp t *
      (Real.sqrt (ouVariance t) + R))
    (.of_forall fun x ↦
      ((continuous_ouTransitionDensity_left ht x).smul continuous_id).aestronglyMeasurable)
    (Filter.Eventually.mono hmem fun x hx ↦ .of_forall fun y ↦ by
      have hx_dist : dist x x₀ ≤ 1 := hx
      have hxR : ‖x‖ ≤ R := by
        have h1 := norm_le_norm_add_norm_sub' x x₀
        rw [← dist_eq_norm] at h1
        linarith
      exact (norm_ouTransitionDensity_smul_id_le ht y x).trans (by gcongr))
    (integrable_const _)
    (.of_forall fun y ↦ ((continuous_ouTransitionDensity_right ht y).smul
      continuous_const).continuousAt)

/-- Measurability of `ouExpectedOrigin μ₀ t` for finite `μ₀` and `t > 0`. -/
@[fun_prop]
theorem measurable_ouExpectedOrigin {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 < t) : Measurable (ouExpectedOrigin μ₀ t) := by
  rw [ouExpectedOrigin_def]
  exact ((continuous_ouForwardDensity μ₀ ht).measurable.inv).smul
    (continuous_integral_ouTransitionDensity_smul_id μ₀ ht).measurable

/-- Explicit density integral formula (`\eqref{eq:exp_x0_explicit}`) when `μ₀` has Lebesgue density
`ρ₀ ≥ 0`. -/
theorem ouExpectedOrigin_withDensity {d : ℕ} {ρ₀ : Euc(d) → ℝ} (hρ₀_m : Measurable ρ₀)
    (hρ₀_nn : ∀ y, 0 ≤ ρ₀ y) (t : ℝ) (x : Euc(d)) :
    ouExpectedOrigin (volume.withDensity fun y ↦ ENNReal.ofReal (ρ₀ y)) t x =
      (ouForwardDensity (volume.withDensity fun y ↦ ENNReal.ofReal (ρ₀ y)) t x)⁻¹ •
        ∫ y : Euc(d), (ouTransitionDensity t y x * ρ₀ y) • y ∂volume := by
  rw [ouExpectedOrigin_apply]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul hρ₀_m.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hρ₀_nn y), smul_smul, mul_comm (ρ₀ y)]

/-- Bayes set-integral identity on `(Euc(d) × Euc(d), ouJointLaw μ₀ t)`: for any measurable set `A`,
$\int_{\{X_t \in A\}} X_0\,\mathrm{d}(\mathrm{ouJointLaw}\;\mu_0\;t) =
\int_A \overline{\mathbf{x}}_0(x, t)\,\mathrm{d}(\mathrm{ouForwardMeasure}\;\mu_0\;t)$. -/
theorem setIntegral_fst_ouJointLaw_eq_ouExpectedOrigin {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_int : Integrable (id : Euc(d) → Euc(d)) μ₀)
    {t : ℝ} (ht : 0 < t) {A : Set (Euc(d))} (hA : MeasurableSet A) :
    ∫ p in Prod.snd ⁻¹' A, p.1 ∂(ouJointLaw μ₀ t) =
      ∫ x in A, ouExpectedOrigin μ₀ t x ∂(ouForwardMeasure μ₀ t) := by
  have hint_prod : Integrable (fun p : Euc(d) × Euc(d) ↦ ouTransitionDensity t p.1 p.2 • p.1)
      (μ₀.prod volume) := by
    refine (integrable_prod_iff (((continuous_ouTransitionDensity_pair ht).smul
        continuous_fst).aestronglyMeasurable)).mpr ⟨.of_forall fun y ↦ ?_, ?_⟩
    · exact (integrable_ouTransitionDensity ht y).smul_const y
    · change Integrable (fun y : Euc(d) ↦ ∫ x : Euc(d), ‖ouTransitionDensity t y x • y‖ ∂volume) μ₀
      have heq : (fun y : Euc(d) ↦ ∫ x : Euc(d), ‖ouTransitionDensity t y x • y‖ ∂volume) =
          fun y : Euc(d) ↦ ‖y‖ := funext fun y ↦ by
        simp_rw [norm_smul, Real.norm_of_nonneg (ouTransitionDensity_nonneg t y _),
          integral_mul_const, integral_ouTransitionDensity_eq_one ht y, one_mul]
      rw [heq]
      exact hμ₀_int.norm
  have hpre : (Prod.snd ⁻¹' A : Set (Euc(d) × Euc(d))) = Set.univ ×ˢ A := by
    ext ⟨_, _⟩; simp
  have hint_fst : Integrable (Prod.fst : Euc(d) × Euc(d) → Euc(d)) (ouJointLaw μ₀ t) := by
    have hmap : (ouJointLaw μ₀ t).map Prod.fst = μ₀ := ouJointLaw_fst μ₀ t
    have hid : Integrable (id ∘ Prod.fst : Euc(d) × Euc(d) → Euc(d)) (ouJointLaw μ₀ t) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable
        measurable_fst.aemeasurable).mp (hmap.symm ▸ hμ₀_int)
    simpa only [Function.id_comp] using hid
  have hlhs : ∫ p in Prod.snd ⁻¹' A, p.1 ∂(ouJointLaw μ₀ t) =
      ∫ y : Euc(d), ∫ x in A, ouTransitionDensity t y x • y ∂volume ∂μ₀ := by
    rw [hpre, ouJointLaw_def, Measure.setIntegral_compProd MeasurableSet.univ hA
      hint_fst.integrableOn, Measure.restrict_univ]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [ouTransitionKernel_of_nonneg ht.le,
      ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity ht y,
      ← integral_indicator hA, integral_withDensity_eq_integral_toReal_smul
        (continuous_ouTransitionDensity_right ht y).measurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A
    · simp only [hx, indicator_of_mem, ENNReal.toReal_ofReal (ouTransitionDensity_nonneg t y x)]
    · simp [hx]
  have hswap : (∫ y : Euc(d), ∫ x in A, ouTransitionDensity t y x • y ∂volume ∂μ₀) =
      ∫ x in A, ∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀ ∂volume := by
    have hint_A : Integrable (fun p : Euc(d) × Euc(d) ↦
        ouTransitionDensity t p.1 p.2 • p.1) (μ₀.prod (volume.restrict A)) :=
      hint_prod.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    exact integral_integral_swap hint_A
  have hrhs : ∫ x in A, ouExpectedOrigin μ₀ t x ∂(ouForwardMeasure μ₀ t) =
      ∫ x in A, ∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀ ∂volume := by
    rw [ouForwardMeasure_eq_withDensity μ₀ ht, ← integral_indicator hA,
      integral_withDensity_eq_integral_toReal_smul
        (continuous_ouForwardDensity μ₀ ht).measurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A
    · have hpos := ouForwardDensity_pos μ₀ ht x
      simp only [hx, indicator_of_mem, ENNReal.toReal_ofReal hpos.le,
        ouExpectedOrigin_apply, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    · simp [hx]
  exact hlhs.trans (hswap.trans hrhs.symm)

/-- **Conditional expectation characterization (`\eqref{eq:exp_x0}`)** of `ouExpectedOrigin`:
under `ouJointLaw μ₀ t`, $\mathbb{E}[X_0 \mid X_t] = \overline{\mathbf{x}}_0(X_t, t)$ almost
surely. -/
theorem condExp_fst_ouJointLaw {d : ℕ} (μ₀ : Measure (Euc(d))) [IsProbabilityMeasure μ₀]
    (hμ₀_int : Integrable (id : Euc(d) → Euc(d)) μ₀) {t : ℝ} (ht : 0 < t) :
    (ouJointLaw μ₀ t)[Prod.fst |
        MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace (Euc(d)))] =ᵐ[
        ouJointLaw μ₀ t]
      fun p : Euc(d) × Euc(d) ↦ ouExpectedOrigin μ₀ t p.2 := by
  have hint_fst : Integrable (Prod.fst : Euc(d) × Euc(d) → Euc(d)) (ouJointLaw μ₀ t) := by
    have hmap : (ouJointLaw μ₀ t).map Prod.fst = μ₀ := ouJointLaw_fst μ₀ t
    have hid : Integrable (id ∘ Prod.fst : Euc(d) × Euc(d) → Euc(d)) (ouJointLaw μ₀ t) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable
        measurable_fst.aemeasurable).mp (hmap.symm ▸ hμ₀_int)
    simpa only [Function.id_comp] using hid
  have hint_exp : Integrable (fun p : Euc(d) × Euc(d) ↦ ouExpectedOrigin μ₀ t p.2)
      (ouJointLaw μ₀ t) := by
    have hmap : (ouJointLaw μ₀ t).map Prod.snd = ouForwardMeasure μ₀ t := ouJointLaw_snd μ₀ t
    refine (integrable_map_measure
      ((measurable_ouExpectedOrigin μ₀ ht).aestronglyMeasurable)
      measurable_snd.aemeasurable).mp ?_
    rw [hmap, ouForwardMeasure_eq_withDensity μ₀ ht,
      integrable_withDensity_iff_integrable_smul'
        (continuous_ouForwardDensity μ₀ ht).measurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun x ↦ (ENNReal.ofReal (ouForwardDensity μ₀ t x)).toReal •
        ouExpectedOrigin μ₀ t x) =
        fun x ↦ ∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀ := by
      ext x
      have hpos := ouForwardDensity_pos μ₀ ht x
      rw [ENNReal.toReal_ofReal hpos.le, ouExpectedOrigin_apply, smul_smul,
        mul_inv_cancel₀ hpos.ne', one_smul]
    rw [heq]
    have hint_prod : Integrable (fun p : Euc(d) × Euc(d) ↦ ouTransitionDensity t p.1 p.2 • p.1)
        (μ₀.prod volume) := by
      refine (integrable_prod_iff (((continuous_ouTransitionDensity_pair ht).smul
          continuous_fst).aestronglyMeasurable)).mpr
        ⟨.of_forall fun y ↦ (integrable_ouTransitionDensity ht y).smul_const y, ?_⟩
      change Integrable (fun y : Euc(d) ↦ ∫ x : Euc(d), ‖ouTransitionDensity t y x • y‖ ∂volume) μ₀
      have heq' : (fun y : Euc(d) ↦ ∫ x : Euc(d), ‖ouTransitionDensity t y x • y‖ ∂volume) =
          fun y : Euc(d) ↦ ‖y‖ := by
        ext y
        simp_rw [norm_smul, Real.norm_of_nonneg (ouTransitionDensity_nonneg t y _),
          integral_mul_const, integral_ouTransitionDensity_eq_one ht y, one_mul]
      rw [heq']; exact hμ₀_int.norm
    exact Integrable.integral_prod_right hint_prod
  have hfin_joint : IsFiniteMeasure (ouJointLaw μ₀ t) := by
    rw [ouJointLaw_def]; infer_instance
  have hm : MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace (Euc(d))) ≤
      (inferInstance : MeasurableSpace (Euc(d) × Euc(d))) := measurable_snd.comap_le
  have : SigmaFinite ((ouJointLaw μ₀ t).trim hm) :=
    (inferInstance : IsFiniteMeasure ((ouJointLaw μ₀ t).trim hm)).toSigmaFinite
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint_fst
    (fun _ _ _ ↦ hint_exp.integrableOn) (fun s hs _ ↦ ?_)
    ((measurable_ouExpectedOrigin μ₀ ht).comp (comap_measurable Prod.snd)).aestronglyMeasurable
      ).symm
  rcases hs with ⟨A, hA, rfl⟩
  have heq_rhs : ∫ p in Prod.snd ⁻¹' A, ouExpectedOrigin μ₀ t p.2 ∂(ouJointLaw μ₀ t) =
      ∫ x in A, ouExpectedOrigin μ₀ t x ∂(ouForwardMeasure μ₀ t) := by
    have hmap : (ouJointLaw μ₀ t).map Prod.snd = ouForwardMeasure μ₀ t := ouJointLaw_snd μ₀ t
    rw [← hmap, setIntegral_map hA (measurable_ouExpectedOrigin μ₀ ht).aestronglyMeasurable
      measurable_snd.aemeasurable]
  rw [heq_rhs, setIntegral_fst_ouJointLaw_eq_ouExpectedOrigin μ₀ hμ₀_int ht hA]

/-- Spatial gradient of `ouForwardDensity μ₀ t` in terms of `ouExpectedOrigin`. -/
theorem eucGrad_ouForwardDensity_eq {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    eucGrad (ouForwardDensity μ₀ t) x =
      (ouVariance t)⁻¹ • (Real.exp (-t) •
        (∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀) - ouForwardDensity μ₀ t x • x) := by
  apply ext_inner_right ℝ; intro v
  have hint_fd : Integrable (fun y : Euc(d) ↦ fderiv ℝ (ouTransitionDensity t y) x) μ₀ :=
    (integrable_const ((2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) /
      Real.sqrt (ouVariance t))).mono'
      (by have heq : (fun y : Euc(d) ↦ fderiv ℝ (ouTransitionDensity t y) x) = fun y ↦
              (-(ouTransitionDensity t y x / ouVariance t)) • innerSL ℝ (x - Real.exp (-t) • y) :=
            funext fun y ↦ (hasFDerivAt_ouTransitionDensity ht y x).fderiv
          rw [heq]
          exact (((continuous_ouTransitionDensity_left ht x).div_const _).neg.smul
            ((InnerProductSpace.toDual ℝ (Euc(d))).continuous.comp
              (continuous_const.sub (continuous_const_smul (Real.exp (-t)))))).aestronglyMeasurable)
      (.of_forall fun y ↦ norm_fderiv_ouTransitionDensity_le ht le_rfl y x)
  rw [inner_eucGrad, (hasFDerivAt_ouForwardDensity μ₀ ht x).fderiv]
  change (ContinuousLinearMap.apply ℝ ℝ v)
      (∫ y : Euc(d), fderiv ℝ (ouTransitionDensity t y) x ∂μ₀) = _
  rw [← (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint_fd]
  simp_rw [ContinuousLinearMap.apply_apply,
    fun y : Euc(d) ↦ (hasFDerivAt_ouTransitionDensity ht y x).fderiv,
    FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    inner_sub_left]
  have hint1 := (integrable_ouTransitionDensity_left μ₀ ht x).const_mul (-(ouVariance t)⁻¹)
  have hint2 : Integrable (fun y ↦ ouTransitionDensity t y x * ⟪Real.exp (-t) • y, v⟫) μ₀ := by
    have h : (fun y : Euc(d) ↦ ouTransitionDensity t y x * ⟪Real.exp (-t) • y, v⟫) =
        fun y ↦ ⟪v, Real.exp (-t) • (ouTransitionDensity t y x • y)⟫ := by
      ext y
      rw [real_inner_comm, inner_smul_right, inner_smul_right, inner_smul_right]
      ring
    rw [h]
    exact (innerSL ℝ v).integrable_comp
      ((integrable_ouTransitionDensity_smul_id μ₀ ht x).smul (Real.exp (-t)))
  have hfun : (fun y ↦ -(ouTransitionDensity t y x / ouVariance t) *
      (⟪x, v⟫ - ⟪Real.exp (-t) • y, v⟫)) =
      fun y ↦ (-(ouVariance t)⁻¹ * ouTransitionDensity t y x) * ⟪x, v⟫ +
        (ouVariance t)⁻¹ * (ouTransitionDensity t y x * ⟪Real.exp (-t) • y, v⟫) := by
    ext y; ring
  have hint_inner :
      (∫ y : Euc(d), ouTransitionDensity t y x * ⟪Real.exp (-t) • y, v⟫ ∂μ₀) =
        Real.exp (-t) * ⟪∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀, v⟫ := by
    have h1 : (fun y : Euc(d) ↦ ouTransitionDensity t y x * ⟪Real.exp (-t) • y, v⟫) =
        fun y ↦ Real.exp (-t) * (innerSL ℝ v (ouTransitionDensity t y x • y)) := by
      ext y
      rw [innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
        real_inner_comm v y]
      ring
    rw [h1, integral_const_mul,
      (innerSL ℝ v).integral_comp_comm (integrable_ouTransitionDensity_smul_id μ₀ ht x),
      innerSL_apply_apply, real_inner_comm v]
  rw [hfun, integral_add (hint1.mul_const _) (hint2.const_mul _), integral_mul_const,
    integral_const_mul, integral_const_mul, hint_inner, ← ouForwardDensity_apply, inner_smul_left,
    RCLike.conj_to_real, inner_sub_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real]
  ring

/-- **Score identity (`Lemma \ref{lem:x_hat}`, `\eqref{eq:exp_grad_ln_rho}`)**:
for any probability law `μ₀`, `t > 0`, and `x : Euc(d)`,
$$\nabla_x \log \rho(x, t) = \frac{\mathrm{e}^{-t}\,\overline{\mathbf{x}}_0(x, t) - x}
{1 - \mathrm{e}^{-2t}}.$$ -/
theorem eucGrad_log_ouForwardDensity_eq {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    eucGrad (fun z ↦ Real.log (ouForwardDensity μ₀ t z)) x =
      (ouVariance t)⁻¹ • (Real.exp (-t) • ouExpectedOrigin μ₀ t x - x) := by
  have hpos := ouForwardDensity_pos μ₀ ht x
  have hdiff : DifferentiableAt ℝ (ouForwardDensity μ₀ t) x :=
    (hasFDerivAt_ouForwardDensity μ₀ ht x).differentiableAt
  rw [eucGrad_log hdiff hpos, eucGrad_ouForwardDensity_eq μ₀ ht x, smul_smul, mul_comm,
    ← smul_smul, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul,
    ouExpectedOrigin_apply, smul_smul, mul_comm (ouForwardDensity μ₀ t x)⁻¹]

/-- Reverse SDE drift $x + 2\,\nabla_x \log \rho(x, T_* - s)$ from `\eqref{eq:rev_dynam}`. -/
def ouReverseDrift {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star s : ℝ) (x : Euc(d)) : Euc(d) :=
  x + (2 : ℝ) • eucGrad (fun z ↦ Real.log (ouForwardDensity μ₀ (T_star - s) z)) x

/-- Definitional unfolding of `ouReverseDrift`. -/
theorem ouReverseDrift_def {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star s : ℝ) :
    ouReverseDrift μ₀ T_star s = fun x ↦
      x + (2 : ℝ) • eucGrad (fun z ↦ Real.log (ouForwardDensity μ₀ (T_star - s) z)) x := rfl

/-- Pointwise evaluation of `ouReverseDrift`. -/
@[simp, grind =]
theorem ouReverseDrift_apply {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star s : ℝ) (x : Euc(d)) :
    ouReverseDrift μ₀ T_star s x =
      x + (2 : ℝ) • eucGrad (fun z ↦ Real.log (ouForwardDensity μ₀ (T_star - s) z)) x := rfl

/-- Connection between `ouReverseDrift` and `reverseGenerator` (`\eqref{eq:R}`,
`\eqref{eq:rev_dynam}`). -/
theorem reverseGenerator_ouForwardDensity_eq {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star : ℝ)
    (φ : Euc(d) → ℝ) (s : ℝ) (x : Euc(d)) :
    reverseGenerator (fun y t ↦ ouForwardDensity μ₀ t y) T_star φ s x =
      ⟪ouReverseDrift μ₀ T_star s x, eucGrad φ x⟫ + eucLaplacian φ x := rfl

/-- **Explicit score form of the reverse drift (`Proposition \ref{prop:xhat_dynam}`,
`\eqref{eq:reverse_SDE_alternative_form}`)**: for $s < T_*$ and $t = T_* - s$,
$$x + 2\,\nabla_x \log \rho(x, t) =
x + \frac{2}{1 - \mathrm{e}^{-2t}}\left(\mathrm{e}^{-t}\,\overline{\mathbf{x}}_0(x, t) - x\right).$$
-/
theorem ouReverseDrift_eq_expectedOrigin {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] {T_star s : ℝ} (hs : s < T_star) (x : Euc(d)) :
    ouReverseDrift μ₀ T_star s x =
      x + (2 / ouVariance (T_star - s)) •
        (Real.exp (-(T_star - s)) • ouExpectedOrigin μ₀ (T_star - s) x - x) := by
  rw [ouReverseDrift_apply, eucGrad_log_ouForwardDensity_eq μ₀ (sub_pos.mpr hs) x, smul_smul,
    div_eq_mul_inv]

/-- First hyperbolic form (`\eqref{eq:reverse_SDE_alternative1}`) of the reverse drift for $t > 0$:
$x + \frac{2}{1 - \mathrm{e}^{-2t}}(\mathrm{e}^{-t}\overline{x}_0 - x)
= \frac{1}{\tanh t}\left(\frac{\overline{x}_0}{\cosh t} - x\right)$. -/
theorem reverseDrift_eq_tanh_cosh {d : ℕ} {t : ℝ} (ht : 0 < t) (xbar₀ x : Euc(d)) :
    x + (2 / (1 - Real.exp (-2 * t))) • (Real.exp (-t) • xbar₀ - x) =
      (Real.tanh t)⁻¹ • ((Real.cosh t)⁻¹ • xbar₀ - x) := by
  set e : ℝ := Real.exp (t / 2)
  have he_pos : 0 < e := Real.exp_pos _
  have h1_lt : 1 < e := Real.one_lt_exp_iff.mpr (by positivity)
  have het : Real.exp t = e ^ 2 := by
    rw [show t = ((2 : ℕ) : ℝ) * (t / 2) by norm_num; ring, Real.exp_nat_mul]
  have hemt : Real.exp (-t) = e⁻¹ ^ 2 := by
    rw [Real.exp_neg, het, inv_pow]
  have he2mt : Real.exp (-2 * t) = e⁻¹ ^ 4 := by
    rw [show -2 * t = -(2 * t) by ring, Real.exp_neg,
      show 2 * t = ((4 : ℕ) : ℝ) * (t / 2) by norm_num; ring, Real.exp_nat_mul, inv_pow]
  have hse : e ^ 2 - e⁻¹ ^ 2 ≠ 0 := by
    have : e⁻¹ < e := (inv_lt_one_of_one_lt₀ h1_lt).trans h1_lt
    nlinarith [inv_pos.mpr he_pos]
  have hce : e ^ 2 + e⁻¹ ^ 2 ≠ 0 := by positivity
  have hd4 : 1 - e⁻¹ ^ 4 ≠ 0 := by
    have : e⁻¹ ^ 4 < 1 := pow_lt_one₀ (inv_nonneg.mpr he_pos.le) (inv_lt_one_of_one_lt₀ h1_lt)
      (by norm_num)
    linarith
  have he4 : -1 + e ^ 4 ≠ 0 := by
    have : 1 < e ^ 4 := one_lt_pow₀ h1_lt (by norm_num)
    linarith
  have hc1 :
      2 / (1 - Real.exp (-2 * t)) * Real.exp (-t) = (Real.tanh t)⁻¹ * (Real.cosh t)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, inv_div, Real.cosh_eq, Real.sinh_eq, het, hemt, he2mt]
    field_simp [hd4, he4, hse, hce, he_pos.ne']
  have hc2 : 1 - 2 / (1 - Real.exp (-2 * t)) = -(Real.tanh t)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, inv_div, Real.sinh_eq, Real.cosh_eq, het, hemt, he2mt]
    field_simp [hd4, he4, hse, he_pos.ne']
    linear_combination -mul_inv_cancel₀ he4
  rw [smul_sub, smul_smul, smul_sub, smul_smul]
  calc x + ((2 / (1 - Real.exp (-2 * t)) * Real.exp (-t)) • xbar₀ -
          (2 / (1 - Real.exp (-2 * t))) • x)
      = (2 / (1 - Real.exp (-2 * t)) * Real.exp (-t)) • xbar₀ +
          (1 - 2 / (1 - Real.exp (-2 * t))) • x := by
        rw [sub_smul, one_smul]; abel
    _ = ((Real.tanh t)⁻¹ * (Real.cosh t)⁻¹) • xbar₀ - (Real.tanh t)⁻¹ • x := by
        rw [hc1, hc2, neg_smul, sub_eq_add_neg]

/-- Second hyperbolic form (`\eqref{eq:reverse_SDE_alternative2}`) of the reverse drift for $t > 0$:
$x + \frac{2}{1 - \mathrm{e}^{-2t}}(\mathrm{e}^{-t}\overline{x}_0 - x)
= -\tanh(t/2)\,x + \mathrm{csch}(t)\,(\overline{x}_0 - x)$. -/
theorem reverseDrift_eq_tanh_half_csch {d : ℕ} {t : ℝ} (ht : 0 < t) (xbar₀ x : Euc(d)) :
    x + (2 / (1 - Real.exp (-2 * t))) • (Real.exp (-t) • xbar₀ - x) =
      (-Real.tanh (t / 2)) • x + (Real.sinh t)⁻¹ • (xbar₀ - x) := by
  set e : ℝ := Real.exp (t / 2)
  have he_pos : 0 < e := Real.exp_pos _
  have h1_lt : 1 < e := Real.one_lt_exp_iff.mpr (by positivity)
  have het : Real.exp t = e ^ 2 := by
    rw [show t = ((2 : ℕ) : ℝ) * (t / 2) by norm_num; ring, Real.exp_nat_mul]
  have hemt : Real.exp (-t) = e⁻¹ ^ 2 := by
    rw [Real.exp_neg, het, inv_pow]
  have he2mt : Real.exp (-2 * t) = e⁻¹ ^ 4 := by
    rw [show -2 * t = -(2 * t) by ring, Real.exp_neg,
      show 2 * t = ((4 : ℕ) : ℝ) * (t / 2) by norm_num; ring, Real.exp_nat_mul, inv_pow]
  have hem2 : Real.exp (-(t / 2)) = e⁻¹ := Real.exp_neg (t / 2)
  have hse : e ^ 2 - e⁻¹ ^ 2 ≠ 0 := by
    have : e⁻¹ < e := (inv_lt_one_of_one_lt₀ h1_lt).trans h1_lt
    nlinarith [inv_pos.mpr he_pos]
  have hd4 : 1 - e⁻¹ ^ 4 ≠ 0 := by
    have : e⁻¹ ^ 4 < 1 := pow_lt_one₀ (inv_nonneg.mpr he_pos.le) (inv_lt_one_of_one_lt₀ h1_lt)
      (by norm_num)
    linarith
  have he4 : -1 + e ^ 4 ≠ 0 := by
    have : 1 < e ^ 4 := one_lt_pow₀ h1_lt (by norm_num)
    linarith
  have hc1 : 2 / (1 - Real.exp (-2 * t)) * Real.exp (-t) = (Real.sinh t)⁻¹ := by
    rw [Real.sinh_eq, inv_div, het, hemt, he2mt]
    field_simp [hd4, he4, hse, he_pos.ne']
  have hc2 : 1 - 2 / (1 - Real.exp (-2 * t)) = -Real.tanh (t / 2) - (Real.sinh t)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, inv_div, het,
      hemt, he2mt, hem2, show Real.exp (t / 2) = e from rfl]
    have hden_pos : e + e⁻¹ ≠ 0 := by positivity
    field_simp [hd4, he4, hse, hden_pos, he_pos.ne']
    linear_combination -(2 * e ^ 2) * mul_inv_cancel₀ he4
  rw [smul_sub, smul_smul, smul_sub]
  calc x + ((2 / (1 - Real.exp (-2 * t)) * Real.exp (-t)) • xbar₀ -
          (2 / (1 - Real.exp (-2 * t))) • x)
      = (2 / (1 - Real.exp (-2 * t)) * Real.exp (-t)) • xbar₀ +
          (1 - 2 / (1 - Real.exp (-2 * t))) • x := by
        rw [sub_smul, one_smul]; abel
    _ = (Real.sinh t)⁻¹ • xbar₀ + (-Real.tanh (t / 2) - (Real.sinh t)⁻¹) • x := by
        rw [hc1, hc2]
    _ = (-Real.tanh (t / 2)) • x + ((Real.sinh t)⁻¹ • xbar₀ - (Real.sinh t)⁻¹ • x) := by
        rw [sub_smul]; abel

/-- First hyperbolic form of `ouReverseDrift` (`\eqref{eq:reverse_SDE_alternative1}`). -/
theorem ouReverseDrift_eq_tanh_cosh {d : ℕ} (μ₀ : Measure (Euc(d))) [IsProbabilityMeasure μ₀]
    {T_star s : ℝ} (hs : s < T_star) (x : Euc(d)) :
    ouReverseDrift μ₀ T_star s x = (Real.tanh (T_star - s))⁻¹ •
      ((Real.cosh (T_star - s))⁻¹ • ouExpectedOrigin μ₀ (T_star - s) x - x) := by
  rw [ouReverseDrift_eq_expectedOrigin μ₀ hs x, ouVariance_apply]
  exact reverseDrift_eq_tanh_cosh (sub_pos.mpr hs) _ x

/-- Second hyperbolic form of `ouReverseDrift` (`\eqref{eq:reverse_SDE_alternative2}`). -/
theorem ouReverseDrift_eq_tanh_half_csch {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] {T_star s : ℝ} (hs : s < T_star) (x : Euc(d)) :
    ouReverseDrift μ₀ T_star s x =
      (-Real.tanh ((T_star - s) / 2)) • x +
        (Real.sinh (T_star - s))⁻¹ • (ouExpectedOrigin μ₀ (T_star - s) x - x) := by
  rw [ouReverseDrift_eq_expectedOrigin μ₀ hs x, ouVariance_apply]
  exact reverseDrift_eq_tanh_half_csch (sub_pos.mpr hs) _ x


/-- Reverse-drift formula parametrized by a conditional-origin vector `xbar₀`. -/
def reverseDriftOfOrigin {d : ℕ} (t : ℝ) (xbar₀ x : Euc(d)) : Euc(d) :=
  x + (2 / ouVariance t) • (Real.exp (-t) • xbar₀ - x)

/-- Definitional unfolding of `reverseDriftOfOrigin`. -/
theorem reverseDriftOfOrigin_def {d : ℕ} (t : ℝ) (xbar₀ x : Euc(d)) :
    reverseDriftOfOrigin t xbar₀ x = x + (2 / ouVariance t) • (Real.exp (-t) • xbar₀ - x) := rfl

/-- Pointwise evaluation of `reverseDriftOfOrigin`. -/
@[simp, grind =]
theorem reverseDriftOfOrigin_apply {d : ℕ} (t : ℝ) (xbar₀ x : Euc(d)) :
    reverseDriftOfOrigin t xbar₀ x = x + (2 / ouVariance t) • (Real.exp (-t) • xbar₀ - x) := rfl

/-- **Large-$t$ asymptotic (`\eqref{eq:reverse_SDE_simplified}`)**: as $t = T_* - s \to +\infty$,
$x + \frac{2}{1 - \mathrm{e}^{-2t}}(\mathrm{e}^{-t}\overline{x}_0 - x) \to -x$. -/
theorem tendsto_reverseDriftOfOrigin_atTop {d : ℕ} (xbar₀ x : Euc(d)) :
    Tendsto (fun t ↦ reverseDriftOfOrigin t xbar₀ x) atTop (𝓝 (-x)) := by
  have h_exp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h_exp2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id)
  have h_var : Tendsto (fun t ↦ ouVariance t) atTop (𝓝 1) := by
    simpa only [ouVariance_apply, sub_zero] using tendsto_const_nhds.sub h_exp2
  have h_coeff : Tendsto (fun t ↦ 2 / ouVariance t) atTop (𝓝 2) := by
    have h2 : Tendsto (fun t ↦ (2 : ℝ) / ouVariance t) atTop (𝓝 (2 / 1)) :=
      tendsto_const_nhds.div h_var one_ne_zero
    simpa only [div_one] using h2
  have h_smul : Tendsto (fun t ↦ Real.exp (-t) • xbar₀ - x) atTop (𝓝 (-x)) := by
    simpa only [zero_smul, zero_sub] using (h_exp.smul_const xbar₀).sub_const x
  have h_tot : Tendsto (fun t ↦ reverseDriftOfOrigin t xbar₀ x) atTop
      (𝓝 (x + (2 : ℝ) • (-x))) :=
    tendsto_const_nhds.add (h_coeff.smul h_smul)
  simpa only [smul_neg, two_smul, neg_add, ← add_assoc, add_neg_cancel, zero_add] using h_tot

private lemma sinh_sub_self_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Real.sinh t - t ∧ Real.sinh t - t ≤ (9 / 8 : ℝ) * t ^ 3 := by
  have hcosh_bound : ∀ u ∈ Icc (0 : ℝ) t,
      0 ≤ Real.cosh u - 1 ∧ Real.cosh u - 1 ≤ (9 / 8 : ℝ) * t ^ 2 := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2.trans ht1
    have hexp_pos : Real.exp (u / 2) ≤ 1 + u := by
      have h1 : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by
        simpa [add_comm] using Real.add_one_le_exp (-(u / 2))
      have hpos : 0 < 1 - u / 2 := by linarith
      have hinv : Real.exp (u / 2) ≤ (1 - u / 2)⁻¹ := by
        rw [show Real.exp (u / 2) = (Real.exp (-(u / 2)))⁻¹ by rw [Real.exp_neg, inv_inv]]
        exact inv_anti₀ hpos h1
      refine hinv.trans ?_
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith [sq_nonneg u]
    have hexp_neg : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by
      simpa [add_comm] using Real.add_one_le_exp (-(u / 2))
    have hsinh_half_nn : 0 ≤ Real.sinh (u / 2) := by
      rw [Real.sinh_eq]
      have hle : Real.exp (-(u / 2)) ≤ Real.exp (u / 2) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hsinh_half_le : Real.sinh (u / 2) ≤ (3 / 4 : ℝ) * u := by
      rw [Real.sinh_eq]; linarith
    have hcosh_id : Real.cosh u - 1 = 2 * Real.sinh (u / 2) ^ 2 := by
      have h2 := Real.cosh_two_mul (u / 2)
      have hch_sq := Real.cosh_sq (u / 2)
      rw [show 2 * (u / 2) = u by ring] at h2
      linarith
    rw [hcosh_id]
    refine ⟨by positivity, ?_⟩
    calc 2 * Real.sinh (u / 2) ^ 2
        ≤ 2 * ((3 / 4 : ℝ) * u) ^ 2 := by gcongr
      _ ≤ 2 * ((3 / 4 : ℝ) * t) ^ 2 := by gcongr; exact hu.2
      _ = (9 / 8 : ℝ) * t ^ 2 := by ring
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  have hmvt : ∃ c ∈ Ioo 0 t,
      (Real.cosh c - 1) = ((Real.sinh t - t) - (Real.sinh 0 - 0)) / (t - 0) :=
    exists_hasDerivAt_eq_slope (fun r ↦ Real.sinh r - r) (fun r ↦ Real.cosh r - 1)
      ht_pos (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun r _ ↦ (Real.hasDerivAt_sinh r).sub (hasDerivAt_id r))
  rcases hmvt with ⟨c, hc, hslope⟩
  rw [Real.sinh_zero, sub_zero, sub_zero, sub_zero] at hslope
  have hc_bnd := hcosh_bound c ⟨hc.1.le, hc.2.le⟩
  have heq : Real.sinh t - t = t * (Real.cosh c - 1) := by
    field_simp [ht_pos.ne'] at hslope ⊢; linarith
  rw [heq]
  refine ⟨mul_nonneg ht0 hc_bnd.1, ?_⟩
  calc t * (Real.cosh c - 1) ≤ t * ((9 / 8 : ℝ) * t ^ 2) :=
        mul_le_mul_of_nonneg_left hc_bnd.2 ht0
    _ = (9 / 8 : ℝ) * t ^ 3 := by ring

/-- **Small-$t$ asymptotic (`\eqref{eq:reverse_SDE_t0}`)**: as $t = T_* - s \to 0^+$,
$x + \frac{2}{1 - \mathrm{e}^{-2t}}(\mathrm{e}^{-t}\overline{x}_0 - x) -
\frac{1}{t}(\overline{x}_0 - x) \to 0$. -/
theorem tendsto_reverseDriftOfOrigin_sub_inv_mul {d : ℕ} (xbar₀ x : Euc(d)) :
    Tendsto (fun t : ℝ ↦ reverseDriftOfOrigin t xbar₀ x - t⁻¹ • (xbar₀ - x)) (𝓝[>] 0) (𝓝 0) := by
  have heq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      reverseDriftOfOrigin t xbar₀ x - t⁻¹ • (xbar₀ - x) =
        (-Real.tanh (t / 2)) • x + ((Real.sinh t)⁻¹ - t⁻¹) • (xbar₀ - x) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t > 0 at ht
    rw [reverseDriftOfOrigin_apply, ouVariance_apply, reverseDrift_eq_tanh_half_csch ht xbar₀ x,
      sub_smul]
    abel
  rw [tendsto_congr' heq]
  have htanh : Tendsto (fun t : ℝ ↦ -Real.tanh (t / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ -Real.tanh (t / 2)) := by
      simp_rw [Real.tanh_eq_sinh_div_cosh]
      exact ((Real.continuous_sinh.comp (continuous_id.div_const 2)).div
        (Real.continuous_cosh.comp (continuous_id.div_const 2))
        (fun x ↦ (Real.cosh_pos _).ne')).neg
    have hc0 : -Real.tanh ((0 : ℝ) / 2) = 0 := by simp
    simpa [hc0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hcsch : Tendsto (fun t : ℝ ↦ (Real.sinh t)⁻¹ - t⁻¹) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min 1 (8 * ε / 9), lt_min one_pos (by positivity), fun t ht_mem ht_dist ↦ ?_⟩
    change 0 < t at ht_mem
    rw [Real.dist_eq, sub_zero] at ht_dist ⊢
    rw [abs_of_pos ht_mem] at ht_dist
    have ht1 : t ≤ 1 := (ht_dist.le).trans (min_le_left _ _)
    have hsb := sinh_sub_self_le ht_mem.le ht1
    have hsh_ge : t ≤ Real.sinh t := by linarith [hsb.1]
    have hsh_pos : 0 < Real.sinh t := lt_of_lt_of_le ht_mem hsh_ge
    have hdiff : |(Real.sinh t)⁻¹ - t⁻¹| = (Real.sinh t - t) / (t * Real.sinh t) := by
      have hnonpos : (Real.sinh t)⁻¹ - t⁻¹ ≤ 0 :=
        sub_nonpos.mpr (inv_anti₀ ht_mem hsh_ge)
      rw [abs_of_nonpos hnonpos]
      field_simp [ht_mem.ne', hsh_pos.ne']
      ring
    rw [hdiff]
    have hbound : (Real.sinh t - t) / (t * Real.sinh t) ≤ (9 / 8 : ℝ) * t := by
      rw [div_le_iff₀ (mul_pos ht_mem hsh_pos)]
      calc Real.sinh t - t ≤ (9 / 8 : ℝ) * t ^ 3 := hsb.2
        _ = (9 / 8 : ℝ) * t * (t * t) := by ring
        _ ≤ (9 / 8 : ℝ) * t * (t * Real.sinh t) := by gcongr
    calc (Real.sinh t - t) / (t * Real.sinh t) ≤ (9 / 8 : ℝ) * t := hbound
      _ < (9 / 8 : ℝ) * (8 * ε / 9) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le ht_dist (min_le_right _ _)) (by norm_num)
      _ = ε := by ring
  simpa only [zero_smul, add_zero] using (htanh.smul_const x).add (hcsch.smul_const (xbar₀ - x))


end ConditionalOriginAndScore

end Papers.arxiv_2501_17054

end
