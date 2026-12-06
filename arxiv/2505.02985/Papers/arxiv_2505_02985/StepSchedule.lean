module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Partohaghighi, Roummel Marcia,
   YangQuan Chen, "More Optimal Fractional-Order Stochastic Gradient Descent for Non-Convex
   Optimization Problems", arXiv:2505.02985 (v1), https://arxiv.org/abs/2505.02985. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2505_02985.FractionalSGD

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multi-Layer Stochastic Gradients, Step-Size Schedule, and Bounded Iterates

Formalization of Section IV-A (multi-layer parameter space, stochastic gradient second-moment
bounds, polynomial step-size schedule $\mu_t = \mu_0 / t^\rho$) and Section IV-B Proposition 5.1
from `arXiv:2505.02985v1`, proved under standard Lean
axioms:

1. **Multi-Layer Parameter Carrier & Stochastic Gradient Bounds** (Section IV-A, lines 476–504):
   `LayerEuclideanSpace`, `norm_grad_layer_sq_le`, `stochasticGrad_second_moment_eq`,
   `stochasticGrad_second_moment_le`, `stochasticGrad_second_moment_le_of_integral_eq` (Eq. (13)),
   and the probability-space counterexample
   `exists_random_grad_exceeding_rms` showing that an unbiased bounded-variance stochastic
   gradient satisfies $\mathbb{E}[\|g\|^2] \le \sigma^2 + G^2$ without satisfying the pointwise
   bound $\|g(\omega)\| \le \sqrt{\sigma^2 + G^2}$ almost surely.
2. **Polynomial Step-Size Schedule $\mu_t = \mu_0 / t^\rho$ ($0.5 < \rho < 1$)** (Sections IV-A &
   IV-C, lines 543–556): `powerStepSchedule`, exact integral identities `integral_rpow_neg_rho`
   and `integral_rpow_neg_two_rho`, integral-comparison bounds `sum_powerStepSchedule_ge_rpow`,
   `sum_powerStepSchedule_ge_integral_bound`, `sum_sq_powerStepSchedule_le_integral_bound`,
   `sum_sq_powerStepSchedule_le`, and the Robbins–Monro property
   `isRobbinsMonroStepSize_powerStepSchedule`.
3. **Proposition 5.1 (Bounded Iterates)** (Section IV-B, Proposition 1,
   lines 560–601): `twoSedFosgdTrajectory`, `norm_twoSedFosgdTrajectory_sub_le`,
   `exists_RDelta_norm_twoSedFosgdTrajectory_sub_le`, `exists_selfConsistent_RDelta`, and the
   genuine-trajectory counterexamples `not_init_step_le_of_CDelta_lt_cGamma` and
   `not_init_step_le_of_exact_paper_RDelta`.

## Main declarations

- `Papers.arxiv_2505_02985.LayerEuclideanSpace`,
  `Papers.arxiv_2505_02985.norm_grad_layer_sq_le`,
  `Papers.arxiv_2505_02985.stochasticGrad_second_moment_eq`,
  `Papers.arxiv_2505_02985.stochasticGrad_second_moment_le`,
  `Papers.arxiv_2505_02985.stochasticGrad_second_moment_le_of_integral_eq`,
  `Papers.arxiv_2505_02985.exists_random_grad_exceeding_rms`.
- `Papers.arxiv_2505_02985.powerStepSchedule`,
  `Papers.arxiv_2505_02985.integral_rpow_neg_rho`,
  `Papers.arxiv_2505_02985.integral_rpow_neg_two_rho`,
  `Papers.arxiv_2505_02985.sum_powerStepSchedule_ge_rpow`,
  `Papers.arxiv_2505_02985.sum_powerStepSchedule_ge_integral_bound`,
  `Papers.arxiv_2505_02985.sum_sq_powerStepSchedule_le_integral_bound`,
  `Papers.arxiv_2505_02985.sum_sq_powerStepSchedule_le`,
  `Papers.arxiv_2505_02985.isRobbinsMonroStepSize_powerStepSchedule`.
- `Papers.arxiv_2505_02985.twoSedFosgdTrajectory`,
  `Papers.arxiv_2505_02985.norm_twoSedFosgdTrajectory_sub_le`,
  `Papers.arxiv_2505_02985.exists_RDelta_norm_twoSedFosgdTrajectory_sub_le`,
  `Papers.arxiv_2505_02985.exists_selfConsistent_RDelta`,
  `Papers.arxiv_2505_02985.not_init_step_le_of_CDelta_lt_cGamma`,
  `Papers.arxiv_2505_02985.not_init_step_le_of_exact_paper_RDelta`.

## Source correspondence

- `nonconvex-cdc25.tex`:
  - Section IV-A (lines 476–504, Eq. (13)): `LayerEuclideanSpace`, `norm_grad_layer_sq_le`,
    `stochasticGrad_second_moment_eq`, `stochasticGrad_second_moment_le`,
    `stochasticGrad_second_moment_le_of_integral_eq`,
    `exists_random_grad_exceeding_rms`.
  - Section IV-A (lines 543–556, Eq. (15)) & Section IV-C (lines 870–888): `powerStepSchedule`,
    `integral_rpow_neg_rho`, `integral_rpow_neg_two_rho`, `sum_powerStepSchedule_ge_rpow`,
    `sum_powerStepSchedule_ge_integral_bound`, `sum_sq_powerStepSchedule_le_integral_bound`,
    `sum_sq_powerStepSchedule_le`, `isRobbinsMonroStepSize_powerStepSchedule`.
  - Section IV-B, Proposition 5.1 / Proposition 1 (lines 560–601, Eq. (16)):
    `twoSedFosgdTrajectory`, `norm_twoSedFosgdTrajectory_sub_le`,
    `exists_RDelta_norm_twoSedFosgdTrajectory_sub_le`, `exists_selfConsistent_RDelta`,
    `not_init_step_le_of_CDelta_lt_cGamma`, `not_init_step_le_of_exact_paper_RDelta`.

## Formalization Notes

- Section IV-A (line 504): derives the pointwise norm bound
  $\|g^j(\theta^t)\| \le \sqrt{\mathbb{E}[\|g^j(\theta^t)\|^2]} \le \sqrt{\sigma^2 + G^2}$
  from the second-moment bound $\mathbb{E}[\|g^j(\theta^t)\|^2] \le \sigma^2 + G^2$. On a
  uniform two-point space, an unbiased stochastic gradient with $v = 1$, $\sigma = 1$, $G = 1$
  attains $\|g(\mathrm{true})\| = 2 > \sqrt{2} = \sqrt{\sigma^2 + G^2}$ with probability
  $1 / 2$ (`exists_random_grad_exceeding_rms`). Accordingly, `stochasticGrad_second_moment_le`
  records the $L^2$ bound $\sqrt{\mathbb{E}[\|g\|^2]} \le \sqrt{\sigma^2 + G^2}$, while
  Proposition 5.1 assumes the pointwise norm bound explicitly.
- Section IV-B, Proposition 5.1 / Proposition 1 (lines 560–601): at
  $t = 1$, $\|\theta_1^j - \theta_0^j\| = \mu_0 \|g^j(\theta^0)\|$ is bounded by
  $R_\Delta = \mu_0 \frac{C_\Delta}{c_\Gamma} \sqrt{\sigma^2 + G^2}$ when
  $C_\Delta \ge c_\Gamma$. Both when $R_\Delta = 1 / 8, \mu_0 = 1$
  (`not_init_step_le_of_CDelta_lt_cGamma`) and at an exact fixed-point value
  $R_\Delta = \mu_0 \frac{C_\Delta}{c_\Gamma} \sqrt{\sigma^2 + G^2} = 1 / 8$ with
  $\mu_0 = 1 / 4$ on a $1$-smooth, $1$-bounded-gradient objective
  (`not_init_step_le_of_exact_paper_RDelta`), a 1-layer 2SEDFOSGD trajectory has
  $\|\theta_1^0 - \theta_0^0\| = \mu_0 > R_\Delta$. Here we establish the trajectory bound
  under the self-consistent closure condition
  $C_\Delta^* \ge \max(c_\Gamma, C_\Delta(R_\Delta))$ (`norm_twoSedFosgdTrajectory_sub_le`,
  `exists_RDelta_norm_twoSedFosgdTrajectory_sub_le`, `exists_selfConsistent_RDelta`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_02985

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace Topology

/-! ### Section IV-A: Multi-Layer Parameter Carrier and Stochastic Gradient Bounds -/

section StochasticGradientBounds

/-- Multi-layer Euclidean parameter space $\bigoplus_{j=1}^L \mathbb{R}^{d_j}$ equipped with the
Euclidean $L^2$ norm (`PiLp 2`) (Section IV-A, line 476). -/
@[nolint defsWithUnderscore]
abbrev LayerEuclideanSpace {L : ℕ} (d : Fin L → ℕ) : Type :=
  PiLp 2 fun j : Fin L ↦ EuclideanSpace ℝ (Fin (d j))

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)]

/-- Each layer gradient block $\nabla^j f(\theta)$ has squared norm bounded by the full squared
gradient norm $\|\nabla f(\theta)\|^2$, and hence by $G^2$ whenever $\|\nabla f(\theta)\| \le G$
(Section IV-A, lines 484–501). -/
theorem norm_grad_layer_sq_le {gradF : PiLp 2 H → PiLp 2 H} {G : ℝ}
    (hGrad : ∀ θ, ‖gradF θ‖ ≤ G) (θ : PiLp 2 H) (j : ι) :
    ‖gradF θ j‖ ^ 2 ≤ G ^ 2 := by
  have hsingle : ‖gradF θ j‖ ^ 2 ≤ ∑ k : ι, ‖gradF θ k‖ ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖gradF θ k‖) (Finset.mem_univ j)
  rw [← PiLp.norm_sq_eq_of_L2] at hsingle
  exact hsingle.trans (pow_le_pow_left₀ (norm_nonneg _) (hGrad θ) 2)

/-- Pythagorean second-moment decomposition for an unbiased layer stochastic gradient estimator
(Section IV-A, Eq. (13), lines 495–501):
$$\mathbb{E}\bigl[\|g^j(\theta^t)\|^2\bigr] =
\mathbb{E}\bigl[\|g^j(\theta^t) - \nabla^j f(\theta^t)\|^2\bigr] +
\|\nabla^j f(\theta^t)\|^2.$$ -/
theorem stochasticGrad_second_moment_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → E) (v : E)
    (hint_err : Integrable (fun ω ↦ ‖g ω - v‖ ^ 2) P)
    (hint_inner : Integrable (fun ω ↦ ⟪g ω - v, v⟫) P)
    (hunbiased : (∫ ω, ⟪g ω - v, v⟫ ∂P) = 0) :
    (∫ ω, ‖g ω‖ ^ 2 ∂P) = (∫ ω, ‖g ω - v‖ ^ 2 ∂P) + ‖v‖ ^ 2 := by
  have hpoint : (fun ω ↦ ‖g ω‖ ^ 2) =
      fun ω ↦ (‖g ω - v‖ ^ 2 + 2 * ⟪g ω - v, v⟫) + ‖v‖ ^ 2 := by
    ext ω
    have hadd := norm_add_sq_real (g ω - v) v
    rw [sub_add_cancel] at hadd
    linarith
  have hint_two : Integrable (fun ω ↦ 2 * ⟪g ω - v, v⟫) P := hint_inner.const_mul 2
  have hint_sum1 : Integrable (fun ω ↦ ‖g ω - v‖ ^ 2 + 2 * ⟪g ω - v, v⟫) P :=
    hint_err.add hint_two
  rw [hpoint, integral_add hint_sum1 (integrable_const _),
    integral_add hint_err hint_two, integral_const_mul, hunbiased, mul_zero,
    add_zero, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- Second-moment upper bound for an unbiased layer stochastic gradient with variance bounded by
$\sigma^2$ and gradient norm bounded by $G$ (Section IV-A, Eq. (13), lines 497–504):
$$\mathbb{E}\bigl[\|g^j(\theta^t)\|^2\bigr] \le \sigma^2 + G^2 \quad \text{and} \quad
\sqrt{\mathbb{E}\bigl[\|g^j(\theta^t)\|^2\bigr]} \le \sqrt{\sigma^2 + G^2}.$$ -/
theorem stochasticGrad_second_moment_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → E) (v : E) {σ G : ℝ}
    (hint_err : Integrable (fun ω ↦ ‖g ω - v‖ ^ 2) P)
    (hint_inner : Integrable (fun ω ↦ ⟪g ω - v, v⟫) P)
    (hunbiased : (∫ ω, ⟪g ω - v, v⟫ ∂P) = 0)
    (hvar : (∫ ω, ‖g ω - v‖ ^ 2 ∂P) ≤ σ ^ 2)
    (hgrad : ‖v‖ ≤ G) :
    (∫ ω, ‖g ω‖ ^ 2 ∂P) ≤ σ ^ 2 + G ^ 2 ∧
      Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P) ≤ Real.sqrt (σ ^ 2 + G ^ 2) := by
  have heq := stochasticGrad_second_moment_eq P g v hint_err hint_inner hunbiased
  have hv_sq : ‖v‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hgrad 2
  have hle : (∫ ω, ‖g ω‖ ^ 2 ∂P) ≤ σ ^ 2 + G ^ 2 := by linarith
  exact ⟨hle, Real.sqrt_le_sqrt hle⟩

/-- Second-moment upper bound for an unbiased stochastic gradient under the literal expectation
hypothesis $\mathbb{E}[g] = v$, variance bound $\mathbb{E}[\|g - v\|^2] \le \sigma^2$, and
$\|v\| \le G$ (Section IV-A, Eq. (13), lines 497–504). -/
theorem stochasticGrad_second_moment_le_of_integral_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → E) (v : E) {σ G : ℝ}
    (hint_g : Integrable g P)
    (hint_err : Integrable (fun ω ↦ ‖g ω - v‖ ^ 2) P)
    (hunbiased : (∫ ω, g ω ∂P) = v)
    (hvar : (∫ ω, ‖g ω - v‖ ^ 2 ∂P) ≤ σ ^ 2)
    (hgrad : ‖v‖ ≤ G) :
    (∫ ω, ‖g ω‖ ^ 2 ∂P) ≤ σ ^ 2 + G ^ 2 ∧
      Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P) ≤ Real.sqrt (σ ^ 2 + G ^ 2) := by
  have hsub : Integrable (fun ω ↦ g ω - v) P := hint_g.sub (integrable_const v)
  have heq : (fun ω ↦ ⟪g ω - v, v⟫) = fun ω ↦ innerSL ℝ v (g ω - v) := by
    ext ω
    exact real_inner_comm v (g ω - v)
  have hint_inner : Integrable (fun ω ↦ ⟪g ω - v, v⟫) P := by
    rw [heq]
    exact (innerSL ℝ v).integrable_comp hsub
  have horth : (∫ ω, ⟪g ω - v, v⟫ ∂P) = 0 := by
    by_cases hE : CompleteSpace E
    · rw [heq, (innerSL ℝ v).integral_comp_comm hsub,
        integral_sub hint_g (integrable_const v), hunbiased,
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
        sub_self, map_zero]
    · have hv : v = 0 := by
        rw [← hunbiased]
        exact integral_of_not_completeSpace hE
      subst hv
      simp only [sub_zero, inner_zero_right, integral_zero]
  exact stochasticGrad_second_moment_le P g v hint_err hint_inner horth hvar hgrad

/-- Counterexample to the literal pointwise implication on Section IV-A, line 504: on `Bool`
equipped with the uniform probability measure, the unbiased stochastic gradient
$g(\mathrm{true}) = 2$, $g(\mathrm{false}) = 0$ around $v = 1$ with $\sigma = G = 1$ satisfies
$\mathbb{E}[g] = v$, $\mathbb{E}[\|g - v\|^2] = \sigma^2$, and
$\mathbb{E}[\|g\|^2] = \sigma^2 + G^2 = 2$, yet
$\|g(\mathrm{true})\| = 2 > \sqrt{2} = \sqrt{\mathbb{E}[\|g\|^2]} = \sqrt{\sigma^2 + G^2}$ on an
event of probability $1 / 2$. -/
theorem exists_random_grad_exceeding_rms :
    ∃ (P : Measure Bool) (g : Bool → ℝ) (v σ G : ℝ),
      IsProbabilityMeasure P ∧ 0 < σ ∧ 0 < G ∧ ‖v‖ ≤ G ∧
      (∫ ω, g ω ∂P) = v ∧
      (∫ ω, ‖g ω - v‖ ^ 2 ∂P) ≤ σ ^ 2 ∧
      (∫ ω, ‖g ω‖ ^ 2 ∂P) ≤ σ ^ 2 + G ^ 2 ∧
      P {ω | Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂P) < ‖g ω‖} = 1 / 2 ∧
      ∃ ω, Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂P) < ‖g ω‖ ∧ Real.sqrt (σ ^ 2 + G ^ 2) < ‖g ω‖ := by
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP_univ : P Set.univ = 1 := by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hP_int : ∀ f : Bool → ℝ, (∫ ω, f ω ∂P) = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    intro f
    have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := .of_finite
    have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := .of_finite
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  let g : Bool → ℝ := fun b ↦ if b then 2 else 0
  have hsec : (∫ x, ‖g x‖ ^ 2 ∂P) = 2 := by rw [hP_int]; norm_num [g]
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  refine ⟨P, g, 1, 1, 1, hP_prob, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP_int]; norm_num [g]
  · rw [hP_int]; norm_num [g]
  · rw [hP_int]; norm_num [g]
  · have hset : {ω : Bool | Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂P) < ‖g ω‖} = {true} := by
      ext b
      cases b with
      | true => rw [Set.mem_ofPred_eq, hsec]; simp [g, hsqrt_lt]
      | false =>
        rw [Set.mem_ofPred_eq, hsec]
        simp [g, Real.sqrt_nonneg]
    rw [hset]
    simp [P]
  · refine ⟨true, ?_, ?_⟩
    · rw [hsec]; simp [g, hsqrt_lt]
    · rw [show (1 : ℝ) ^ 2 + 1 ^ 2 = 2 by norm_num]; simp [g, hsqrt_lt]

end StochasticGradientBounds

/-! ### Section IV-A & IV-C: Step-Size Schedule $\mu_t = \mu_0 / t^\rho$ ($0.5 < \rho < 1$) -/

section StepSizeSchedule

/-- Polynomial decaying learning-rate schedule $\mu_t = \mu_0 / t^\rho$
(Section IV-A, line 543). -/
@[nolint defsWithUnderscore]
def powerStepSchedule (μ₀ ρ : ℝ) (t : ℕ) : ℝ := μ₀ / (t : ℝ) ^ ρ

/-- Definitional expansion of `powerStepSchedule`. -/
theorem powerStepSchedule_def (μ₀ ρ : ℝ) (t : ℕ) :
    powerStepSchedule μ₀ ρ t = μ₀ / (t : ℝ) ^ ρ := by rfl

/-- At $t = 1$, $\mu_1 = \mu_0$. -/
@[simp, grind =]
theorem powerStepSchedule_one (μ₀ ρ : ℝ) : powerStepSchedule μ₀ ρ 1 = μ₀ := by
  simp [powerStepSchedule]

/-- Identification of `powerStepSchedule μ₀ ρ (n + 1)` with
`ProbabilityTheory.polyStepSize μ₀ 1 ρ n`. -/
theorem powerStepSchedule_succ_eq_polyStepSize (μ₀ ρ : ℝ) (n : ℕ) :
    powerStepSchedule μ₀ ρ (n + 1) = ProbabilityTheory.polyStepSize μ₀ 1 ρ n := by
  simp [powerStepSchedule, ProbabilityTheory.polyStepSize_apply]

/-- For $\mu_0 \ge 0$, $\rho \ge 0$, and $t \ge 1$, $0 \le \mu_t \le \mu_0$
(Section IV-B, Proposition 5.1, lines 590–592). -/
theorem powerStepSchedule_le_init {μ₀ ρ : ℝ} (hμ₀ : 0 ≤ μ₀) (hρ : 0 ≤ ρ) {t : ℕ} (ht : 1 ≤ t) :
    powerStepSchedule μ₀ ρ t ≤ μ₀ := by
  rw [powerStepSchedule_def]
  exact div_le_self hμ₀ (Real.one_le_rpow (Nat.one_le_cast.mpr ht) hρ)

/-- Nonnegativity of `powerStepSchedule` for $\mu_0 \ge 0$. -/
theorem powerStepSchedule_nonneg {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) (ρ : ℝ) (t : ℕ) :
    0 ≤ powerStepSchedule μ₀ ρ t :=
  div_nonneg hμ₀ (Real.rpow_nonneg (Nat.cast_nonneg t) ρ)

/-- Strict positivity of `powerStepSchedule` for $\mu_0 > 0$ and $t \ge 1$. -/
theorem powerStepSchedule_pos {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (ρ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    0 < powerStepSchedule μ₀ ρ t := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  exact div_pos hμ₀ (Real.rpow_pos_of_pos ht_pos ρ)

/-- Antitonicity of `powerStepSchedule` on $t \ge 1$ for $\mu_0 \ge 0$ and $\rho \ge 0$. -/
theorem powerStepSchedule_antitoneOn {μ₀ ρ : ℝ} (hμ₀ : 0 ≤ μ₀) (hρ : 0 ≤ ρ)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    powerStepSchedule μ₀ ρ t₂ ≤ powerStepSchedule μ₀ ρ t₁ := by
  have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  exact div_le_div_of_nonneg_left hμ₀ (Real.rpow_pos_of_pos ht₁_pos ρ)
    (Real.rpow_le_rpow ht₁_pos.le (Nat.cast_le.mpr hle) hρ)

/-- Exact integral formula $\int_1^T x^{-\rho}\,dx = \frac{T^{1 - \rho} - 1}{1 - \rho}$ for
$\rho \ne 1$ and $T \ge 1$ (Section IV-C, Eq. (38), lines 884–886). -/
theorem integral_rpow_neg_rho {ρ : ℝ} (hρ : ρ ≠ 1) {T : ℕ} (hT : 1 ≤ T) :
    (∫ x in (1 : ℝ)..(T : ℝ), x ^ (-ρ)) = ((T : ℝ) ^ (1 - ρ) - 1) / (1 - ρ) := by
  have hne : -ρ ≠ -1 := fun h ↦ hρ (by linarith)
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (T : ℝ) := by
    rw [Set.uIcc_of_le (Nat.one_le_cast.mpr hT), Set.mem_Icc]
    intro h
    linarith [h.1]
  rw [integral_rpow (Or.inr ⟨hne, h0⟩), show -ρ + 1 = 1 - ρ by ring, Real.one_rpow]

/-- Exact integral formula $\int_1^T x^{-2\rho}\,dx = \frac{T^{1 - 2\rho} - 1}{1 - 2\rho}$ for
$2\rho \ne 1$ and $T \ge 1$ (Section IV-C, line 873). -/
theorem integral_rpow_neg_two_rho {ρ : ℝ} (hρ : 2 * ρ ≠ 1) {T : ℕ} (hT : 1 ≤ T) :
    (∫ x in (1 : ℝ)..(T : ℝ), x ^ (-2 * ρ)) = ((T : ℝ) ^ (1 - 2 * ρ) - 1) / (1 - 2 * ρ) := by
  simpa [neg_mul] using integral_rpow_neg_rho (ρ := 2 * ρ) hρ hT

/-- Direct lower bound $\mu_0 T^{1 - \rho} \le \sum_{t=1}^T \mu_t$ for all $T \ge 1$,
$\mu_0 \ge 0$, and $\rho \ge 0$. -/
theorem sum_powerStepSchedule_ge_rpow {μ₀ ρ : ℝ} (hμ₀ : 0 ≤ μ₀) (hρ : 0 ≤ ρ)
    {T : ℕ} (hT : 1 ≤ T) :
    μ₀ * (T : ℝ) ^ (1 - ρ) ≤ ∑ t ∈ Finset.Icc 1 T, powerStepSchedule μ₀ ρ t := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hle : (∑ _t ∈ Finset.Icc 1 T, powerStepSchedule μ₀ ρ T) ≤
      ∑ t ∈ Finset.Icc 1 T, powerStepSchedule μ₀ ρ t :=
    Finset.sum_le_sum fun t ht ↦
      powerStepSchedule_antitoneOn hμ₀ hρ (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hle
  refine le_trans ?_ hle
  rw [powerStepSchedule_def, Real.rpow_sub hT_pos, Real.rpow_one]
  exact le_of_eq (by ring)

private lemma rpow_one_sub_step_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (((k : ℝ) + 1) ^ (1 - ρ) - (k : ℝ) ^ (1 - ρ)) / (1 - ρ) ≤ (k : ℝ) ^ (-ρ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  let φ : ℝ → ℝ := fun x ↦ x ^ (1 - ρ) / (1 - ρ)
  have hderiv : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
      HasDerivWithinAt φ (x ^ (-ρ)) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) x := fun x hx ↦ by
    have hx_pos : 0 < x := hk_pos.trans_le hx.1
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - ρ) (Or.inl hx_pos.ne')).div_const (1 - ρ)
    rw [show 1 - ρ - 1 = -ρ by ring, mul_div_cancel_left₀ _ h1ρ_pos.ne'] at hd
    exact hd.hasDerivWithinAt
  have hcont : ContinuousOn φ (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := fun x hx ↦
    (hderiv x hx).continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (Set.Ioo (k : ℝ) ((k : ℝ) + 1)) := fun x hx ↦
    ((hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt).mono Set.Ioo_subset_Icc_self
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope φ (by linarith : (k : ℝ) < (k : ℝ) + 1)
    hcont hdiff
  have hc_pos : 0 < c := hk_pos.trans hc_mem.1
  have hdc : deriv φ c = c ^ (-ρ) := by
    have hd := (Real.hasDerivAt_rpow_const (x := c) (p := 1 - ρ)
      (Or.inl hc_pos.ne')).div_const (1 - ρ)
    rw [show 1 - ρ - 1 = -ρ by ring, mul_div_cancel_left₀ _ h1ρ_pos.ne'] at hd
    exact hd.deriv
  rw [hdc, show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, div_one] at hc_eq
  dsimp [φ] at hc_eq
  rw [sub_div, ← hc_eq]
  exact Real.rpow_le_rpow_of_nonpos hk_pos hc_mem.1.le (neg_nonpos.mpr hρ0)

/-- Integral-comparison lower bound on $\sum_{t=1}^T \mu_t$
(Section IV-C, Eq. (38), lines 881–888): for $\mu_0 \ge 0$, $0 \le \rho < 1$, and $T \ge 1$,
$$\mu_0 \frac{T^{1 - \rho} - 1}{1 - \rho} \le
\mu_0 \frac{(T + 1)^{1 - \rho} - 1}{1 - \rho} \le \sum_{t=1}^T \mu_t.$$ -/
theorem sum_powerStepSchedule_ge_integral_bound {μ₀ ρ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {T : ℕ} (hT : 1 ≤ T) :
    μ₀ * (((T : ℝ) ^ (1 - ρ) - 1) / (1 - ρ)) ≤
      μ₀ * ((((T : ℝ) + 1) ^ (1 - ρ) - 1) / (1 - ρ)) ∧
    μ₀ * ((((T : ℝ) + 1) ^ (1 - ρ) - 1) / (1 - ρ)) ≤
      ∑ t ∈ Finset.Icc 1 T, powerStepSchedule μ₀ ρ t := by
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hsum : (((T : ℝ) + 1) ^ (1 - ρ) - 1) / (1 - ρ) ≤ ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-ρ) := by
    induction T, hT using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      simpa using rpow_one_sub_step_le hρ0 hρ1 (le_rfl : 1 ≤ 1)
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep := rpow_one_sub_step_le hρ0 hρ1 (by omega : 1 ≤ k + 1)
      push_cast at hstep ⊢; rw [sub_div] at ih hstep ⊢; linarith
  have hfirst : μ₀ * (((T : ℝ) ^ (1 - ρ) - 1) / (1 - ρ)) ≤
      μ₀ * ((((T : ℝ) + 1) ^ (1 - ρ) - 1) / (1 - ρ)) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ h1ρ_pos.le) hμ₀
    exact sub_le_sub_right (Real.rpow_le_rpow (Nat.cast_nonneg T) (by linarith) h1ρ_pos.le) 1
  refine ⟨hfirst, ?_⟩
  have hrew : (∑ t ∈ Finset.Icc 1 T, powerStepSchedule μ₀ ρ t) =
      μ₀ * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-ρ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [powerStepSchedule_def, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg t)]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hsum hμ₀

private lemma rpow_one_sub_two_rho_step_ge {ρ : ℝ} (hρ : 1 / 2 < ρ) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) ^ (-2 * ρ) ≤
      (((k : ℝ) + 1) ^ (1 - 2 * ρ) - (k : ℝ) ^ (1 - 2 * ρ)) / (1 - 2 * ρ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have h12ρ_neg : 1 - 2 * ρ < 0 := by linarith
  let φ : ℝ → ℝ := fun x ↦ x ^ (1 - 2 * ρ) / (1 - 2 * ρ)
  have hderiv : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
      HasDerivWithinAt φ (x ^ (-2 * ρ)) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) x := fun x hx ↦ by
    have hx_pos : 0 < x := hk_pos.trans_le hx.1
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - 2 * ρ)
      (Or.inl hx_pos.ne')).div_const (1 - 2 * ρ)
    rw [show 1 - 2 * ρ - 1 = -2 * ρ by ring, mul_div_cancel_left₀ _ h12ρ_neg.ne] at hd
    exact hd.hasDerivWithinAt
  have hcont : ContinuousOn φ (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := fun x hx ↦
    (hderiv x hx).continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (Set.Ioo (k : ℝ) ((k : ℝ) + 1)) := fun x hx ↦
    ((hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt).mono Set.Ioo_subset_Icc_self
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope φ (by linarith : (k : ℝ) < (k : ℝ) + 1)
    hcont hdiff
  have hc_pos : 0 < c := hk_pos.trans hc_mem.1
  have hdc : deriv φ c = c ^ (-2 * ρ) := by
    have hd := (Real.hasDerivAt_rpow_const (x := c) (p := 1 - 2 * ρ)
      (Or.inl hc_pos.ne')).div_const (1 - 2 * ρ)
    rw [show 1 - 2 * ρ - 1 = -2 * ρ by ring, mul_div_cancel_left₀ _ h12ρ_neg.ne] at hd
    exact hd.deriv
  rw [hdc, show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, div_one] at hc_eq
  dsimp [φ] at hc_eq
  rw [sub_div, ← hc_eq]
  exact Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)

/-- Integral-comparison upper bound on $\sum_{t=1}^T \mu_t^2$
(Section IV-A, Eq. (15), lines 548–554, and Section IV-C, lines 870–874):
for $1 / 2 < \rho$ and $T \ge 1$,
$$\sum_{t=1}^T \mu_t^2 \le \mu_0^2 \left(1 + \frac{T^{1 - 2\rho} - 1}{1 - 2\rho}\right).$$ -/
theorem sum_sq_powerStepSchedule_le_integral_bound (μ₀ : ℝ) {ρ : ℝ} (hρ : 1 / 2 < ρ)
    {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 1 T, (powerStepSchedule μ₀ ρ t) ^ 2) ≤
      μ₀ ^ 2 * (1 + ((T : ℝ) ^ (1 - 2 * ρ) - 1) / (1 - 2 * ρ)) := by
  have hsum : (∑ t ∈ Finset.Icc 1 T, ((t : ℝ) ^ ρ)⁻¹ ^ 2) ≤
      1 + ((T : ℝ) ^ (1 - 2 * ρ) - 1) / (1 - 2 * ρ) := by
    induction T, hT using Nat.le_induction with
    | base => rw [Finset.Icc_self, Finset.sum_singleton]; simp
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep := rpow_one_sub_two_rho_step_ge hρ hk
      have hterm : (((k + 1 : ℕ) : ℝ) ^ ρ)⁻¹ ^ 2 = ((k : ℝ) + 1) ^ (-2 * ρ) := by
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_neg hpos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hpos.le]
        ring_nf
      rw [hterm]; push_cast; rw [sub_div] at ih hstep ⊢; linarith
  have hrew : (∑ t ∈ Finset.Icc 1 T, (powerStepSchedule μ₀ ρ t) ^ 2) =
      μ₀ ^ 2 * ∑ t ∈ Finset.Icc 1 T, ((t : ℝ) ^ ρ)⁻¹ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [powerStepSchedule_def, div_eq_mul_inv, mul_pow]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hsum (sq_nonneg μ₀)

/-- Uniform horizon-independent upper bound on $\sum_{t=1}^T \mu_t^2$ for $1 / 2 < \rho$ and
$T \ge 1$ (Section IV-A, Eq. (15), line 552):
$$\sum_{t=1}^T \mu_t^2 \le \mu_0^2 \left(1 + \frac{1}{2\rho - 1}\right).$$ -/
theorem sum_sq_powerStepSchedule_le (μ₀ : ℝ) {ρ : ℝ} (hρ : 1 / 2 < ρ) {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 1 T, (powerStepSchedule μ₀ ρ t) ^ 2) ≤
      μ₀ ^ 2 * (1 + 1 / (2 * ρ - 1)) := by
  refine (sum_sq_powerStepSchedule_le_integral_bound μ₀ hρ hT).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (sq_nonneg μ₀)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hrpow_pos : 0 < (T : ℝ) ^ (1 - 2 * ρ) := Real.rpow_pos_of_pos hT_pos (1 - 2 * ρ)
  have h2ρ1 : 0 < 2 * ρ - 1 := by linarith
  have hrew : ((T : ℝ) ^ (1 - 2 * ρ) - 1) / (1 - 2 * ρ) =
      (1 - (T : ℝ) ^ (1 - 2 * ρ)) / (2 * ρ - 1) := by
    rw [show 1 - 2 * ρ = -(2 * ρ - 1) by ring, div_neg, ← neg_div]; ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) h2ρ1.le

/-- Robbins–Monro step-size property of the shifted polynomial schedule
$n \mapsto \mu_{n+1} = \mu_0 / (n + 1)^\rho$ for $\mu_0 > 0$ and $1 / 2 < \rho \le 1$
(Section IV-A, lines 543–556). -/
theorem isRobbinsMonroStepSize_powerStepSchedule {μ₀ ρ : ℝ} (hμ₀ : 0 < μ₀)
    (hρ_half : 1 / 2 < ρ) (hρ1 : ρ ≤ 1) :
    ProbabilityTheory.IsRobbinsMonroStepSize (fun n ↦ powerStepSchedule μ₀ ρ (n + 1)) := by
  have heq : (fun n ↦ powerStepSchedule μ₀ ρ (n + 1)) = ProbabilityTheory.polyStepSize μ₀ 1 ρ :=
    funext (powerStepSchedule_succ_eq_polyStepSize μ₀ ρ)
  rw [heq, ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff hμ₀ zero_lt_one]
  exact ⟨hρ_half, hρ1⟩

end StepSizeSchedule

/-! ### Section IV-B, Proposition 5.1: Bounded Iterates -/

section BoundedIterates

variable {ι : Type*} {H : ι → Type*}
  [∀ j, NormedAddCommGroup (H j)] [∀ j, NormedSpace ℝ (H j)]

/-- Recursive 2SEDFOSGD trajectory $\theta : \mathbb{N} \to \mathrm{PiLp}\ 2\ H$ generated from
initial parameter $\theta^0$, initial step size $\mu_0$, decaying schedule $\mu_t$, adaptive
exponents $\alpha_t^j$, offset $\delta$, and stochastic gradient sequence $g_t$
(Algorithm 1 and Section IV-B, Proposition 5.1 / Proposition 1). -/
@[nolint defsWithUnderscore]
def twoSedFosgdTrajectory (μ₀ : ℝ) (μ : ℕ → ℝ) (α : ℕ → ι → ℝ) (δ : ℝ)
    (θ₀ : PiLp 2 H) (g : ℕ → PiLp 2 H) : ℕ → PiLp 2 H
  | 0 => θ₀
  | 1 => WithLp.toLp 2 fun j ↦ twoSedFosgdInitStep μ₀ (θ₀ j) (g 0 j)
  | t + 2 =>
      twoSedFosgdMultiLayerStep (μ (t + 1)) (α (t + 1)) δ
        (twoSedFosgdTrajectory μ₀ μ α δ θ₀ g (t + 1))
        (twoSedFosgdTrajectory μ₀ μ α δ θ₀ g t) (g (t + 1))

/-- At $t = 0$, `twoSedFosgdTrajectory` returns $\theta^0$. -/
@[simp, grind =] theorem twoSedFosgdTrajectory_zero (μ₀ : ℝ) (μ : ℕ → ℝ) (α : ℕ → ι → ℝ) (δ : ℝ)
    (θ₀ : PiLp 2 H) (g : ℕ → PiLp 2 H) :
    twoSedFosgdTrajectory μ₀ μ α δ θ₀ g 0 = θ₀ := by rfl

/-- At $t = 1$, `twoSedFosgdTrajectory` performs the initial classical SGD step
$\theta_1^j = \theta_0^j - \mu_0 g_0^j$. -/
@[simp, grind =] theorem twoSedFosgdTrajectory_one_apply (μ₀ : ℝ) (μ : ℕ → ℝ) (α : ℕ → ι → ℝ)
    (δ : ℝ) (θ₀ : PiLp 2 H) (g : ℕ → PiLp 2 H) (j : ι) :
    twoSedFosgdTrajectory μ₀ μ α δ θ₀ g 1 j = θ₀ j - μ₀ • g 0 j := by
  simp [twoSedFosgdTrajectory, twoSedFosgdInitStep_def]

/-- For $t \ge 1$ (written as $t + 1$), `twoSedFosgdTrajectory` at step $t + 2$ equals
`twoSedFosgdMultiLayerStep` applied to the two preceding iterates. -/
theorem twoSedFosgdTrajectory_add_two_eq (μ₀ : ℝ) (μ : ℕ → ℝ) (α : ℕ → ι → ℝ)
    (δ : ℝ) (θ₀ : PiLp 2 H) (g : ℕ → PiLp 2 H) (t : ℕ) :
    twoSedFosgdTrajectory μ₀ μ α δ θ₀ g (t + 2) =
      twoSedFosgdMultiLayerStep (μ (t + 1)) (α (t + 1)) δ
        (twoSedFosgdTrajectory μ₀ μ α δ θ₀ g (t + 1))
        (twoSedFosgdTrajectory μ₀ μ α δ θ₀ g t) (g (t + 1)) := by rfl

/-- For $t \ge 1$ (written as $t + 1$), `twoSedFosgdTrajectory` at step $t + 2$ updates each layer
via `twoSedFosgdLayerStep`. -/
@[simp, grind =] theorem twoSedFosgdTrajectory_add_two_apply (μ₀ : ℝ) (μ : ℕ → ℝ) (α : ℕ → ι → ℝ)
    (δ : ℝ) (θ₀ : PiLp 2 H) (g : ℕ → PiLp 2 H) (t : ℕ) (j : ι) :
    twoSedFosgdTrajectory μ₀ μ α δ θ₀ g (t + 2) j =
      twoSedFosgdLayerStep (μ (t + 1)) (α (t + 1) j) δ
        (twoSedFosgdTrajectory μ₀ μ α δ θ₀ g (t + 1) j)
        (twoSedFosgdTrajectory μ₀ μ α δ θ₀ g t j) (g (t + 1) j) := by
  simp [twoSedFosgdTrajectory, twoSedFosgdMultiLayerStep_apply]

/-- **Proposition 5.1 (Bounded Iterates)** (Section IV-B, Proposition 1,
lines 560–601):
For $\mu_t = \mu_0 / t^\rho$ ($\mu_0 \ge 0$, $\rho \ge 0$), $\delta > 0$, adaptive fractional
orders $\alpha_t^j \in [\alpha_{\min}, \alpha_{\max}] \subseteq [0, 1]$, and layer stochastic
gradients satisfying $\|g_t^j\| \le \sqrt{\sigma^2 + G^2}$, if $C_\Delta^* \ge c_\Gamma$ satisfies
$\mathrm{CDelta}\ \delta\ R_\Delta\ \alpha_{\min}\ \alpha_{\max} \le C_\Delta^*$ where
$R_\Delta = \mu_0 \frac{C_\Delta^*}{c_\Gamma} \sqrt{\sigma^2 + G^2}$, then for every $t \ge 1$ and
every layer $j : \iota$,
$$\|\theta_t^j - \theta_{t-1}^j\| \le R_\Delta =
\mu_0 \frac{C_\Delta^*}{c_\Gamma} \sqrt{\sigma^2 + G^2}.$$ -/
theorem norm_twoSedFosgdTrajectory_sub_le
    {μ₀ ρ δ α_min α_max σ G CDeltaStar : ℝ}
    (hμ₀ : 0 ≤ μ₀) (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hα0 : 0 ≤ α_min) (hα1 : α_max ≤ 1)
    (hC_ge : cGamma ≤ CDeltaStar)
    (hC_closed :
      CDelta δ (μ₀ * (CDeltaStar / cGamma) * Real.sqrt (σ ^ 2 + G ^ 2)) α_min α_max ≤ CDeltaStar)
    (α : ℕ → ι → ℝ) (hα_mem : ∀ t j, α t j ∈ Icc α_min α_max)
    (θ₀ : PiLp 2 H) (g : ℕ → PiLp 2 H)
    (hg_bound : ∀ t j, ‖g t j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2))
    {t : ℕ} (ht : 1 ≤ t) (j : ι) :
    ‖twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) α δ θ₀ g t j -
        twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) α δ θ₀ g (t - 1) j‖ ≤
      μ₀ * (CDeltaStar / cGamma) * Real.sqrt (σ ^ 2 + G ^ 2) := by
  set R_Delta : ℝ := μ₀ * (CDeltaStar / cGamma) * Real.sqrt (σ ^ 2 + G ^ 2)
  have hcG_pos : 0 < cGamma := cGamma_pos
  have hratio_ge_one : 1 ≤ CDeltaStar / cGamma := (one_le_div hcG_pos).mpr hC_ge
  have hsqrt_nn : 0 ≤ Real.sqrt (σ ^ 2 + G ^ 2) := Real.sqrt_nonneg _
  induction t, ht using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, twoSedFosgdTrajectory_one_apply, twoSedFosgdTrajectory_zero,
      sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hμ₀]
    calc μ₀ * ‖g 0 j‖
        ≤ μ₀ * Real.sqrt (σ ^ 2 + G ^ 2) := mul_le_mul_of_nonneg_left (hg_bound 0 j) hμ₀
      _ = μ₀ * 1 * Real.sqrt (σ ^ 2 + G ^ 2) := by ring
      _ ≤ μ₀ * (CDeltaStar / cGamma) * Real.sqrt (σ ^ 2 + G ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_ge_one hμ₀) hsqrt_nn
  | succ k hk ih =>
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [twoSedFosgdTrajectory_add_two_apply, twoSedFosgdLayerStep_def, sub_sub_cancel_left,
      norm_neg, norm_smul]
    set stepNorm :=
      ‖twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) α δ θ₀ g (m + 1) j -
        twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) α δ θ₀ g m j‖
    have hμ_nn : 0 ≤ powerStepSchedule μ₀ ρ (m + 1) := powerStepSchedule_nonneg hμ₀ ρ (m + 1)
    have hμ_le : powerStepSchedule μ₀ ρ (m + 1) ≤ μ₀ :=
      powerStepSchedule_le_init hμ₀ hρ (by omega : 1 ≤ m + 1)
    obtain ⟨hα_low, hα_high⟩ := hα_mem (m + 1) j
    have hη_mem := effectiveStepSize_mem_Icc hμ_nn hδ (norm_nonneg _) ih hα0 hα_low hα_high hα1
    have hη_nn : 0 ≤ effectiveStepSize (powerStepSchedule μ₀ ρ (m + 1)) (α (m + 1) j) δ stepNorm :=
      (mul_nonneg hμ_nn (div_nonneg (cDelta_pos hδ α_min α_max).le CGamma_pos.le)).trans hη_mem.1
    have hη_le :
        effectiveStepSize (powerStepSchedule μ₀ ρ (m + 1)) (α (m + 1) j) δ stepNorm ≤
          μ₀ * (CDeltaStar / cGamma) :=
      hη_mem.2.trans (mul_le_mul hμ_le (div_le_div_of_nonneg_right hC_closed hcG_pos.le)
        (div_nonneg (CDelta_pos hδ (by positivity) α_min α_max).le hcG_pos.le) hμ₀)
    rw [Real.norm_of_nonneg hη_nn]
    exact mul_le_mul hη_le (hg_bound (m + 1) j) (norm_nonneg _)
      (mul_nonneg hμ₀ (div_nonneg (hcG_pos.le.trans hC_ge) hcG_pos.le))

/-- Unconditional trajectory step-norm bound (Proposition 5.1, lines 560–601):
for any $\mu_0 \ge 0$, $\rho \ge 0$, $\delta > 0$, $0 < \alpha_{\min} \le \alpha_{\max} \le 1$, and
layer stochastic gradients satisfying $\|g_t^j\| \le \sqrt{\sigma^2 + G^2}$, there exists a finite
bound $R_\Delta \ge 0$ such that $\|\theta_t^j - \theta_{t-1}^j\| \le R_\Delta$ for all $t \ge 1$
and $j : \iota$ along `twoSedFosgdTrajectory`. -/
theorem exists_RDelta_norm_twoSedFosgdTrajectory_sub_le
    {μ₀ ρ δ α_min α_max σ G : ℝ}
    (hμ₀ : 0 ≤ μ₀) (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hα0 : 0 < α_min) (hα_le : α_min ≤ α_max) (hα1 : α_max ≤ 1)
    (α : ℕ → ι → ℝ) (hα_mem : ∀ t j, α t j ∈ Set.Icc α_min α_max)
    (θ₀ : PiLp 2 H) (g : ℕ → PiLp 2 H)
    (hg_bound : ∀ t j, ‖g t j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2)) :
    ∃ R_Delta ≥ 0, ∀ {t : ℕ}, 1 ≤ t → ∀ j : ι,
      ‖twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) α δ θ₀ g t j -
          twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) α δ θ₀ g (t - 1) j‖ ≤ R_Delta := by
  set K : ℝ := (μ₀ / cGamma) * Real.sqrt (σ ^ 2 + G ^ 2)
  set M : ℝ := max 1 (δ + K)
  have hM1 : 1 ≤ M := le_max_left 1 (δ + K)
  have hM_ge : δ + K ≤ M := le_max_right 1 (δ + K)
  set q : ℝ := (1 - α_min) / α_min
  have h1α_nn : 0 ≤ 1 - α_min := sub_nonneg.mpr (hα_le.trans hα1)
  set CDeltaStar : ℝ := M ^ q
  have hC1 : 1 ≤ CDeltaStar := Real.one_le_rpow hM1 (div_nonneg h1α_nn hα0.le)
  have hC_ge : cGamma ≤ CDeltaStar := by rw [cGamma_def]; linarith
  set R_Delta : ℝ := μ₀ * (CDeltaStar / cGamma) * Real.sqrt (σ ^ 2 + G ^ 2)
  have hR_nn : 0 ≤ R_Delta :=
    mul_nonneg (mul_nonneg hμ₀ (div_nonneg (cGamma_pos.le.trans hC_ge) cGamma_pos.le))
      (Real.sqrt_nonneg _)
  have hsum_le : δ + R_Delta ≤ M * CDeltaStar := by
    have hδC : δ ≤ δ * CDeltaStar := le_mul_of_one_le_right hδ.le hC1
    have hRK : R_Delta = K * CDeltaStar := by dsimp [R_Delta, K]; ring
    calc δ + R_Delta ≤ (δ + K) * CDeltaStar := by linarith
      _ ≤ M * CDeltaStar := mul_le_mul_of_nonneg_right hM_ge (zero_le_one.trans hC1)
  have hMC1 : 1 ≤ M * CDeltaStar := one_le_mul_of_one_le_of_one_le hM1 hC1
  have hMC_pow : (M * CDeltaStar) ^ (1 - α_min) = CDeltaStar := by
    have hM_nn : 0 ≤ M := zero_le_one.trans hM1
    rw [Real.mul_rpow hM_nn (zero_le_one.trans hC1),
      show CDeltaStar ^ (1 - α_min) = M ^ (q * (1 - α_min)) from
        (Real.rpow_mul hM_nn q (1 - α_min)).symm,
      ← Real.rpow_add (zero_lt_one.trans_le hM1)]
    congr 1; dsimp [q]; have : α_min ≠ 0 := hα0.ne'; field_simp; ring
  have hpow_le : ∀ p : ℝ, 0 ≤ p → p ≤ 1 - α_min → (δ + R_Delta) ^ p ≤ CDeltaStar :=
    fun p hp0 hp1 ↦
      ((Real.rpow_le_rpow (by linarith) hsum_le hp0).trans
        (Real.rpow_le_rpow_of_exponent_le hMC1 hp1)).trans_eq hMC_pow
  have hC_closed : CDelta δ R_Delta α_min α_max ≤ CDeltaStar := by
    rw [CDelta_def]
    exact max_le (hpow_le (1 - α_min) h1α_nn le_rfl)
      (hpow_le (1 - α_max) (sub_nonneg.mpr hα1) (sub_le_sub_left hα_le 1))
  exact ⟨R_Delta, hR_nn, fun {t} ht j ↦
    norm_twoSedFosgdTrajectory_sub_le hμ₀ hρ hδ hα0.le hα1 hC_ge hC_closed α hα_mem θ₀ g
      hg_bound ht j⟩

/-- Existence of a positive self-consistent iterate-step bound $R_\Delta > 0$ solving the exact
fixed-point equation
$$R_\Delta = \mu_0 \frac{(\delta + R_\Delta)^{1 - \alpha_{\min}}}{c_\Gamma} \sqrt{\sigma^2 + G^2}$$
for any $\mu_0 > 0$, $\delta > 0$, $\sigma^2 + G^2 > 0$, and $\alpha_{\min} \in (0, 1]$
(Section IV-B, Proposition 5.1, line 564). -/
theorem exists_selfConsistent_RDelta {μ₀ δ α_min σ G : ℝ}
    (hμ₀ : 0 < μ₀) (hδ : 0 < δ) (hα0 : 0 < α_min) (hα1 : α_min ≤ 1)
    (hGσ : 0 < σ ^ 2 + G ^ 2) :
    ∃ R_Delta > 0,
      R_Delta = μ₀ * ((δ + R_Delta) ^ (1 - α_min) / cGamma) * Real.sqrt (σ ^ 2 + G ^ 2) := by
  set K : ℝ := (μ₀ / cGamma) * Real.sqrt (σ ^ 2 + G ^ 2)
  have hK_pos : 0 < K := mul_pos (div_pos hμ₀ cGamma_pos) (Real.sqrt_pos.mpr hGσ)
  set p : ℝ := 1 - α_min
  have hp0 : 0 ≤ p := sub_nonneg.mpr hα1
  have hp1 : p < 1 := by dsimp [p]; linarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  set B : ℝ := 2 * max 1 (K + δ)
  have hB_ge_two : 2 ≤ B := by dsimp [B]; linarith [le_max_left (1 : ℝ) (K + δ)]
  have hB_ge_2Kδ : 2 * K + 2 * δ ≤ B := by dsimp [B]; linarith [le_max_right (1 : ℝ) (K + δ)]
  set U : ℝ := B ^ (1 / (1 - p))
  have h1_le_div : 1 ≤ 1 / (1 - p) := (one_le_div h1p_pos).mpr (by linarith)
  have hU_ge_B : B ≤ U := by
    simpa [U] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ B) h1_le_div
  set R_hi : ℝ := U - δ
  have hR_hi_pos : 0 < R_hi := by dsimp [R_hi]; linarith
  have hU_pos : 0 < U := by linarith
  have hU_one_sub_p : U ^ (1 - p) = B := by
    dsimp [U]
    rw [← Real.rpow_mul (by linarith : 0 ≤ B), one_div_mul_cancel h1p_pos.ne', Real.rpow_one]
  have hK_Up_le : K * U ^ p ≤ R_hi := by
    have hprod : U ^ p * B = U := by
      rw [← hU_one_sub_p, ← Real.rpow_add hU_pos, add_sub_cancel, Real.rpow_one]
    have hmul : 2 * (K * U ^ p) ≤ U := by
      calc 2 * (K * U ^ p) = (2 * K) * U ^ p := by ring
        _ ≤ B * U ^ p := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hU_pos.le p)
        _ = U := by linarith [hprod]
    dsimp [R_hi]; linarith
  let Ψ : ℝ → ℝ := fun R ↦ R - K * (δ + R) ^ p
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 R_hi) :=
    continuousOn_id.sub (continuousOn_const.mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr hp0))
  have hΨ0 : Ψ 0 ≤ 0 := by
    dsimp [Ψ]; rw [add_zero, zero_sub, neg_nonpos]
    exact mul_nonneg hK_pos.le (Real.rpow_nonneg hδ.le p)
  have hΨ_hi : 0 ≤ Ψ R_hi := by dsimp [Ψ]; rw [add_sub_cancel δ U]; linarith
  obtain ⟨R_Delta, hR_mem, hΨ_eq⟩ :=
    intermediate_value_Icc hR_hi_pos.le hΨ_cont ⟨hΨ0, hΨ_hi⟩
  have hR_eq : R_Delta = K * (δ + R_Delta) ^ p := sub_eq_zero.mp hΨ_eq
  have hR_pos : 0 < R_Delta := by
    rcases eq_or_lt_of_le hR_mem.1 with rfl | hpos
    · exfalso; linarith [hR_eq, mul_pos hK_pos (Real.rpow_pos_of_pos (by linarith : 0 < δ + 0) p)]
    · exact hpos
  refine ⟨R_Delta, hR_pos, hR_eq.trans ?_⟩
  dsimp [K, p]; ring

/-- Counterexample on a 1-layer `LayerEuclideanSpace (fun _ : Fin 1 ↦ 1)` `twoSedFosgdTrajectory`
showing that at $t = 1$, when $\delta = R_\Delta = 1 / 8$, $\alpha_{\min} = 1 / 2$,
$c_\Gamma = 1$, $\mu_0 = 1$, $\sigma = 0$, $G = 1$, and $g_0 = (1)$ (unit vector), the initial
step norm satisfies
$$\|\theta_1^0 - \theta_0^0\| = 1 > \frac{1}{2} =
\mu_0 \frac{(\delta + R_\Delta)^{1 - \alpha_{\min}}}{1} \sqrt{\sigma^2 + G^2}$$
(Section IV-B, Proposition 5.1, lines 560–573). -/
theorem not_init_step_le_of_CDelta_lt_cGamma :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let δ : ℝ := 1 / 8
    let R_Delta : ℝ := 1 / 8
    let α_min : ℝ := 1 / 2
    let ρ : ℝ := 3 / 4
    let c_Gamma_paper : ℝ := 1
    let C_Delta_paper : ℝ := (δ + R_Delta) ^ (1 - α_min)
    let μ₀ : ℝ := 1
    let σ : ℝ := 0
    let G : ℝ := 1
    let α : ℕ → Fin 1 → ℝ := fun _ _ ↦ α_min
    let θ₀ : LayerEuclideanSpace d := 0
    let g₀ : LayerEuclideanSpace d :=
      WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
    let g : ℕ → LayerEuclideanSpace d := fun _ ↦ g₀
    let θ := twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) α δ θ₀ g
    0 < δ ∧ 0 < R_Delta ∧ 0 < μ₀ ∧ α_min ∈ Set.Ioc (0 : ℝ) 1 ∧
      ρ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      (∀ t j, ‖g t j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2)) ∧
      ‖θ 1 0 - θ 0 0‖ = 1 ∧
      μ₀ * (C_Delta_paper / c_Gamma_paper) * Real.sqrt (σ ^ 2 + G ^ 2) = 1 / 2 ∧
      ¬ (‖θ 1 0 - θ 0 0‖ ≤
        μ₀ * (C_Delta_paper / c_Gamma_paper) * Real.sqrt (σ ^ 2 + G ^ 2)) := by
  intro d δ R_Delta α_min ρ c_Gamma_paper C_Delta_paper μ₀ σ G α θ₀ g₀ g θ
  have hg₀_norm : ∀ j : Fin 1, ‖g₀ j‖ = 1 := fun j ↦ by
    have hsq : ‖g₀ j‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [g₀]
    nlinarith [norm_nonneg (g₀ j)]
  have hstep1 : ‖θ 1 0 - θ 0 0‖ = 1 := by
    simp [θ, twoSedFosgdTrajectory_one_apply, twoSedFosgdTrajectory_zero, μ₀, g, hg₀_norm 0]
  have hrhs : μ₀ * (C_Delta_paper / c_Gamma_paper) * Real.sqrt (σ ^ 2 + G ^ 2) = 1 / 2 := by
    dsimp only [μ₀, C_Delta_paper, c_Gamma_paper, δ, R_Delta, α_min, σ, G]
    rw [show (1 / 8 : ℝ) + 1 / 8 = (1 / 2 : ℝ) ^ 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  refine ⟨by norm_num [δ], by norm_num [R_Delta], by norm_num [μ₀],
    ⟨by norm_num [α_min], by norm_num [α_min]⟩, ⟨by norm_num [ρ], by norm_num [ρ]⟩,
    fun t j ↦ ?_, hstep1, hrhs, ?_⟩
  · rw [show g t j = g₀ j from rfl, hg₀_norm j]
    norm_num [σ, G]
  · rw [hstep1, hrhs]
    norm_num

/-- Counterexample on a 1-layer `LayerEuclideanSpace (fun _ : Fin 1 ↦ 1)` `twoSedFosgdTrajectory`
with the linear $1$-smooth, $1$-bounded-gradient objective $f(\theta) = \theta_{0,0}$ ($\nabla f
\equiv g_0 = (1)$) showing that even when $R_\Delta = 1 / 8$ satisfies the exact fixed-point
equation $R_\Delta = \mu_0 \frac{(\delta + R_\Delta)^{1 - \alpha_{\min}}}{1} \sqrt{\sigma^2 + G^2}$
for $\delta = 1 / 8$, $\alpha_{\min} = 1 / 2$, $\mu_0 = 1 / 4$, $\sigma = 0$, $G = 1$, and
$c_\Gamma = 1$, the initial step norm satisfies
$$\|\theta_1^0 - \theta_0^0\| = \frac{1}{4} > \frac{1}{8} = R_\Delta$$
(Section IV-B, Proposition 5.1, lines 560–573). -/
theorem not_init_step_le_of_exact_paper_RDelta :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let g₀ : LayerEuclideanSpace d :=
      WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
    let f : LayerEuclideanSpace d → ℝ := fun θ ↦ θ 0 0
    let gradF : LayerEuclideanSpace d → LayerEuclideanSpace d := fun _ ↦ g₀
    let δ : ℝ := 1 / 8
    let R_Delta : ℝ := 1 / 8
    let α_min : ℝ := 1 / 2
    let ρ : ℝ := 3 / 4
    let c_Gamma_paper : ℝ := 1
    let C_Delta_paper : ℝ := (δ + R_Delta) ^ (1 - α_min)
    let μ₀ : ℝ := 1 / 4
    let σ : ℝ := 0
    let G : ℝ := 1
    let α : ℕ → Fin 1 → ℝ := fun _ _ ↦ α_min
    let θ₀ : LayerEuclideanSpace d := 0
    let g : ℕ → LayerEuclideanSpace d := fun _ ↦ g₀
    let θ := twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) α δ θ₀ g
    0 < δ ∧ 0 < R_Delta ∧ 0 < μ₀ ∧ α_min ∈ Set.Ioc (0 : ℝ) 1 ∧
      ρ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      TauCeti.HasLipschitzGrad 1 f gradF ∧
      (∀ x, ‖gradF x‖ ≤ G) ∧
      (∀ t, g t = gradF (θ t)) ∧
      (∀ t j, ‖g t j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2)) ∧
      R_Delta = μ₀ * (C_Delta_paper / c_Gamma_paper) * Real.sqrt (σ ^ 2 + G ^ 2) ∧
      ‖θ 1 0 - θ 0 0‖ = 1 / 4 ∧
      ¬ (‖θ 1 0 - θ 0 0‖ ≤ R_Delta) := by
  intro d g₀ f gradF δ R_Delta α_min ρ c_Gamma_paper C_Delta_paper μ₀ σ G α θ₀ g θ
  have hg₀_norm_layer : ∀ j : Fin 1, ‖g₀ j‖ = 1 := fun j ↦ by
    have hsq : ‖g₀ j‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [g₀]
    nlinarith [norm_nonneg (g₀ j)]
  have hg₀_norm : ‖g₀‖ = 1 := by
    have hsq : ‖g₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [hg₀_norm_layer]
    nlinarith [norm_nonneg g₀]
  have hf_eq_inner : f = (innerSL ℝ g₀ : LayerEuclideanSpace d → ℝ) := by
    ext x
    simp [f, g₀, PiLp.inner_apply]
  have hSmooth : TauCeti.HasLipschitzGrad 1 f gradF := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hf_eq_inner]
      exact (innerSL ℝ g₀).hasFDerivAt
    · simp [gradF, norm_nonneg]
  have hstep1 : ‖θ 1 0 - θ 0 0‖ = 1 / 4 := by
    rw [show θ 1 0 = θ₀ 0 - μ₀ • g 0 0 from
        twoSedFosgdTrajectory_one_apply μ₀ (powerStepSchedule μ₀ ρ) α δ θ₀ g 0,
      show θ 0 = θ₀ from twoSedFosgdTrajectory_zero μ₀ (powerStepSchedule μ₀ ρ) α δ θ₀ g,
      sub_sub_cancel_left, norm_neg, norm_smul, show g 0 = g₀ from rfl, hg₀_norm_layer 0,
      mul_one, Real.norm_of_nonneg (by norm_num [μ₀])]
  have hR_eq : R_Delta = μ₀ * (C_Delta_paper / c_Gamma_paper) * Real.sqrt (σ ^ 2 + G ^ 2) := by
    dsimp only [R_Delta, μ₀, C_Delta_paper, c_Gamma_paper, δ, α_min, σ, G]
    rw [show (1 / 8 : ℝ) + 1 / 8 = (1 / 2 : ℝ) ^ 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  refine ⟨by norm_num [δ], by norm_num [R_Delta], by norm_num [μ₀],
    ⟨by norm_num [α_min], by norm_num [α_min]⟩, ⟨by norm_num [ρ], by norm_num [ρ]⟩,
    hSmooth, fun x ↦ by simp [gradF, hg₀_norm, G], fun _ ↦ rfl, fun t j ↦ ?_, hR_eq,
    hstep1, ?_⟩
  · rw [show g t j = g₀ j from rfl, hg₀_norm_layer j]
    norm_num [σ, G]
  · rw [hstep1]
    norm_num [R_Delta]

end BoundedIterates

end Papers.arxiv_2505_02985

end
