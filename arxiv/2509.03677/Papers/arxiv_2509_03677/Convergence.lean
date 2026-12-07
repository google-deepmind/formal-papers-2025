module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent-Daniel Yun, "Insights from Gradient
   Dynamics: Gradient Autoscaled Normalization", arXiv:2509.03677 (v2),
   https://arxiv.org/abs/2509.03677v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2509_03677.GradientTransform

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Convergence Analysis of Gradient Autoscaled Normalization on Scaled SGD

Formalization of Section 4 and Appendix B of Vincent-Daniel Yun,
*"Insights from Gradient Dynamics: Gradient Autoscaled Normalization"* (`arXiv:2509.03677v2`),
including Assumption 1 ($\beta$-smoothness), Assumption 2 (conditional unbiasedness of the
stochastic gradient $\mathbb{E}[\nabla L_t(w_t) \mid \mathcal{F}_t] = \nabla L(w_t)$ and bounded
variance), all intermediate proof steps (`contents/appendix_proof.tex`, lines 34–84, including
`\label{eq23}` and `\label{eq24}`), Lemma 1, Theorem 2 (both the constant-scale statement and its
time-varying scale generalizations), compiling counterexamples for the Assumption 1 equivalence
remark and time-varying index substitution in Theorem 2, and a multi-step ($T = 2$) filtered
stochastic quadratic witness.

## Main declarations

- `Papers.arxiv_2509_03677.IsBetaSmoothLoss`,
  `Papers.arxiv_2509_03677.IsBetaSmoothLoss.descent_lemma`,
  `Papers.arxiv_2509_03677.not_isBetaSmoothLoss_of_descent_lemma`: Assumption 1
  ($\beta$-smoothness of $L$ via `TauCeti.HasLipschitzGrad`), its quadratic upper bound, and a
  counterexample showing the one-sided descent inequality does not imply $\beta$-Lipschitz
  gradient without convexity.
- `Papers.arxiv_2509_03677.IsUnbiasedStochGradAt`,
  `Papers.arxiv_2509_03677.IsCondUnbiasedStochGrad`,
  `Papers.arxiv_2509_03677.isCondUnbiasedStochGrad_bot_iff`,
  `Papers.arxiv_2509_03677.IsBoundedVarianceStochGrad`: Assumption 2 (conditional unbiasedness
  via `MeasureTheory.condExp` and bounded variance
  $\mathbb{E}[\|\nabla L_t(w_t) - \nabla L(w_t)\|^2] \le \sigma^2 / b$).
- `Papers.arxiv_2509_03677.scaled_sgd_step_descent_pointwise`,
  `Papers.arxiv_2509_03677.integral_inner_grad_stochGrad_eq`,
  `Papers.arxiv_2509_03677.integral_sub_inner_grad_eq_zero`,
  `Papers.arxiv_2509_03677.integral_norm_sq_stochGrad_eq`,
  `Papers.arxiv_2509_03677.integral_norm_sq_stochGrad_le`,
  `Papers.arxiv_2509_03677.effective_step_quadratic_lower_bound`: intermediate steps of
  Appendix B (`contents/appendix_proof.tex`, lines 34–84), derived
  directly from conditional unbiasedness via $L^2$ conditional expectation orthogonality.
- `Papers.arxiv_2509_03677.one_step_scaled_sgd_descent`,
  `Papers.arxiv_2509_03677.one_step_scaled_sgd_descent_det`: Lemma 1 one-step expected descent
  bound for scaled SGD $w_{t+1} = w_t - \eta a_t \nabla L_t(w_t)$.
- `Papers.arxiv_2509_03677.scaled_sgd_convergence_const_scale`,
  `Papers.arxiv_2509_03677.scaled_sgd_convergence_const_scale_det_init`,
  `Papers.arxiv_2509_03677.scaled_sgd_convergence_weighted`,
  `Papers.arxiv_2509_03677.scaled_sgd_convergence_time_varying_envelope`: Theorem 2 ergodic
  stationarity rate for constant scales $a_t \equiv a$ and time-varying scales $a_t > 0$ on a
  filtered probability space (`MeasureTheory.Filtration`).
- `Papers.arxiv_2509_03677.not_const_scale_rhs_for_varying_scale`,
  `Papers.arxiv_2509_03677.stochasticQuadraticConvergenceWitness`: full-hypothesis
  counterexample to evaluating the constant-scale Theorem 2 right-hand side at a single index
  when $a_t$ varies, and a 2-step filtered stochastic quadratic intended-domain witness.

## Source correspondence

- `contents/appendix_proof.tex`, Appendix B, Assumption 1:
  `IsBetaSmoothLoss`, `IsBetaSmoothLoss.descent_lemma`, `not_isBetaSmoothLoss_of_descent_lemma`.
- `contents/appendix_proof.tex`, Appendix B, Assumption 2:
  `IsUnbiasedStochGradAt`, `IsCondUnbiasedStochGrad`, `isCondUnbiasedStochGrad_bot_iff`,
  `IsBoundedVarianceStochGrad`.
- `contents/4-theoretical-analysis.tex` & `contents/appendix_proof.tex` (`\label{eq23}`, Lemma
  1): `scaled_sgd_step_descent_pointwise`,
  `integral_inner_grad_stochGrad_eq`, `integral_sub_inner_grad_eq_zero`,
  `integral_norm_sq_stochGrad_eq`, `integral_norm_sq_stochGrad_le`,
  `effective_step_quadratic_lower_bound`, `one_step_scaled_sgd_descent`,
  `one_step_scaled_sgd_descent_det`.
- `contents/4-theoretical-analysis.tex` & `contents/appendix_proof.tex` (Theorem 2):
  `scaled_sgd_convergence_const_scale`, `scaled_sgd_convergence_const_scale_det_init`,
  `scaled_sgd_convergence_weighted`, `scaled_sgd_convergence_time_varying_envelope`,
  `not_const_scale_rhs_for_varying_scale`, `stochasticQuadraticConvergenceWitness`.

## Formalization Notes

3. In `contents/4-theoretical-analysis.tex` and `contents/appendix_proof.tex` (Theorem 2), the
   proof factors $a_t$ outside the sum over $t = 0, \dots, T-1$ and leaves an unbound index $t$
   on the right-hand side, which holds verbatim when $a_t \equiv a$ is constant
   (`scaled_sgd_convergence_const_scale`) and generalizes to time-varying $a_t > 0$ via
   step-size weighting (`scaled_sgd_convergence_weighted`) or uniform bounds
   $0 < a_{\min} \le a_t \le a_{\max}$ (`scaled_sgd_convergence_time_varying_envelope`),
   whereas substituting an arbitrary single $a_{t_0}$ into the constant-scale formula can fail
   even when all standing and local hypotheses hold (`not_const_scale_rhs_for_varying_scale`).
4. In `contents/appendix_proof.tex` (Assumption 1, lines 7–10), the prose states that
   $\beta$-Lipschitz continuity of $\nabla L$ is equivalent to the one-sided quadratic upper
   bound $L(u) \le L(v) + \langle \nabla L(v), u - v \rangle + \frac{\beta}{2}\|u - v\|^2$.
   Without convexity, the forward implication holds (`IsBetaSmoothLoss.descent_lemma`) while the
   converse fails (`not_isBetaSmoothLoss_of_descent_lemma`).
-/

@[expose] public section

namespace Papers.arxiv_2509_03677

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

section SmoothnessAndNoiseAssumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Assumption 1: $\beta$-smoothness of the loss
$L : E \to \mathbb{R}$ with gradient field $\nabla L : E \to E$, stated via
`TauCeti.HasLipschitzGrad`. -/
def IsBetaSmoothLoss (β : ℝ) (L : E → ℝ) (gradL : E → E) : Prop :=
  TauCeti.HasLipschitzGrad β L gradL

/-- Characterization of `IsBetaSmoothLoss`. -/
@[simp]
lemma isBetaSmoothLoss_iff {β : ℝ} {L : E → ℝ} {gradL : E → E} :
    IsBetaSmoothLoss β L gradL ↔
      0 ≤ β ∧ (∀ x : E, HasFDerivAt L (innerSL ℝ (gradL x)) x) ∧
        ∀ x y : E, ‖gradL x - gradL y‖ ≤ β * ‖x - y‖ :=
  TauCeti.hasLipschitzGrad_iff

/-- Quadratic descent lemma (Appendix B, `contents/appendix_proof.tex`, line 9): for any
$\beta$-smooth loss $L$ and $u, v \in E$,
$L(u) \le L(v) + \langle \nabla L(v), u - v \rangle + \frac{\beta}{2}\|u - v\|^2$. -/
theorem IsBetaSmoothLoss.descent_lemma {β : ℝ} {L : E → ℝ} {gradL : E → E}
    (hL : IsBetaSmoothLoss β L gradL) (u v : E) :
    L u ≤ L v + ⟪gradL v, u - v⟫ + (β / 2) * ‖u - v‖ ^ 2 :=
  hL.apply_le_add_inner_add_div_norm_sq v u

/-- Counterexample for Discrepancy 4: the concave quadratic $L(x) = -x^2$ with
$\nabla L(x) = -2x$ satisfies the one-sided descent inequality for $\beta = 0$ (hence every
$\beta \ge 0$), yet is not $0$-smooth (nor $1$-smooth) because $\|\nabla L(1) - \nabla L(0)\|
= 2$. -/
theorem not_isBetaSmoothLoss_of_descent_lemma :
    let L : ℝ → ℝ := fun x ↦ -(x ^ 2)
    let gradL : ℝ → ℝ := fun x ↦ -2 * x
    (∀ x : ℝ, HasFDerivAt L (innerSL ℝ (gradL x)) x) ∧
      (∀ u v : ℝ, L u ≤ L v + ⟪gradL v, u - v⟫ + ((0 : ℝ) / 2) * ‖u - v‖ ^ 2) ∧
      ¬ IsBetaSmoothLoss 0 L gradL := by
  dsimp only
  refine ⟨fun x ↦ ?_, fun u v ↦ ?_, ?_⟩
  · have hquad := (TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := ℝ) (L := 2)
      (by norm_num)).hasFDerivAt x
    have hneg := hquad.neg
    have hf : (-fun t : ℝ ↦ (2 / 2 : ℝ) * ‖t‖ ^ 2) = fun t : ℝ ↦ -(t ^ 2) := by
      ext t; simp [Real.norm_eq_abs, sq_abs]
    have hclm : -(innerSL ℝ ((2 : ℝ) • x)) = innerSL ℝ (-2 * x) := by
      ext; simp [smul_eq_mul]
    simpa only [hf, hclm] using hneg
  · simp only [RCLike.inner_apply, conj_trivial, zero_div, zero_mul, add_zero]
    nlinarith [sq_nonneg (u - v)]
  · intro h0
    have hlip := h0.lipschitz 1 0
    norm_num at hlip

/-- If $L$ is $\beta$-smooth and $w \in L^2(\mu)$ on a finite measure space, then
$\nabla L \circ w \in L^2(\mu)$. -/
theorem IsBetaSmoothLoss.memLp_grad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {β : ℝ} {L : E → ℝ} {gradL : E → E}
    (hL : IsBetaSmoothLoss β L gradL) {w : Ω → E} (hw : MemLp w 2 μ) :
    MemLp (fun ω ↦ gradL (w ω)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ gradL (w ω)) μ :=
    hL.continuous_grad.comp_aestronglyMeasurable hw.aestronglyMeasurable
  have hdom : MemLp (fun ω ↦ β * ‖w ω‖ + ‖gradL 0‖) 2 μ :=
    (hw.norm.const_mul β).add (memLp_const _)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlip : ‖gradL (w ω) - gradL 0‖ ≤ β * ‖w ω - 0‖ := hL.lipschitz (w ω) 0
  have htri : ‖gradL (w ω)‖ ≤ ‖gradL (w ω) - gradL 0‖ + ‖gradL 0‖ := by
    simpa [sub_add_cancel] using norm_add_le (gradL (w ω) - gradL 0) (gradL 0)
  rw [sub_zero] at hlip
  linarith

/-- If $L$ is $\beta$-smooth and $w \in L^2(\mu)$ on a finite measure space, then
$L \circ w$ is Bochner integrable. -/
theorem IsBetaSmoothLoss.integrable_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {β : ℝ} {L : E → ℝ} {gradL : E → E}
    (hL : IsBetaSmoothLoss β L gradL) {w : Ω → E} (hw : MemLp w 2 μ) :
    Integrable (fun ω ↦ L (w ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ L (w ω)) μ :=
    hL.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable
  have h1 : Integrable (fun ω ↦ |L 0| + ‖gradL 0‖ * ‖w ω‖) μ :=
    (integrable_const _).add ((hw.integrable one_le_two).norm.const_mul _)
  have h2 : Integrable (fun ω ↦ (β / 2) * ‖w ω‖ ^ 2) μ :=
    hw.norm.integrable_sq.const_mul _
  refine (h1.add h2).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have habs := hL.abs_sub_sub_inner_le 0 (w ω)
  rw [sub_zero] at habs
  have hinner : |⟪gradL 0, w ω⟫| ≤ ‖gradL 0‖ * ‖w ω‖ := abs_real_inner_le_norm _ _
  have htri : |L (w ω)| ≤ |L (w ω) - L 0 - ⟪gradL 0, w ω⟫| + |L 0| + |⟪gradL 0, w ω⟫| := by
    have h := abs_add_le (L (w ω) - L 0 - ⟪gradL 0, w ω⟫) (L 0 + ⟪gradL 0, w ω⟫)
    have h' := abs_add_le (L 0) ⟪gradL 0, w ω⟫
    have heq : L (w ω) - L 0 - ⟪gradL 0, w ω⟫ + (L 0 + ⟪gradL 0, w ω⟫) = L (w ω) := by ring
    rw [heq] at h
    linarith
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  linarith

/-- Assumption 2 at a deterministic iterate $w$: the stochastic
gradient $g_{\mathrm{stoch}}(\omega)$ is Bochner integrable and satisfies
$\mathbb{E}[g_{\mathrm{stoch}}] = \nabla L(w)$. -/
def IsUnbiasedStochGradAt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (gradL : E → E) (w : E) (gStoch : Ω → E) : Prop :=
  Integrable gStoch μ ∧ ∫ ω, gStoch ω ∂μ = gradL w

/-- Assumption 2 along a filtered trajectory: conditioned on the
history sub-$\sigma$-algebra $m$, the stochastic gradient is an unbiased estimator of the true
gradient, $\mathbb{E}[\nabla L_t(w_t) \mid \mathcal{F}_t] = \nabla L(w_t)$ almost surely. -/
def IsCondUnbiasedStochGrad {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (μ : @Measure Ω m₀) (gradL : E → E) (w gStoch : Ω → E) : Prop :=
  μ[gStoch | m] =ᵐ[μ] fun ω ↦ gradL (w ω)

/-- Characterization of `IsCondUnbiasedStochGrad`. -/
@[simp]
lemma isCondUnbiasedStochGrad_iff {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} {μ : @Measure Ω m₀} {gradL : E → E} {w gStoch : Ω → E} :
    IsCondUnbiasedStochGrad m μ gradL w gStoch ↔ μ[gStoch | m] =ᵐ[μ] fun ω ↦ gradL (w ω) :=
  Iff.rfl

/-- At the trivial $\sigma$-algebra $\bot$ with a deterministic iterate $w_0$, conditional
unbiasedness `IsCondUnbiasedStochGrad ⊥` reduces exactly to the unconditional expectation
identity $\mathbb{E}[g_{\mathrm{stoch}}] = \nabla L(w_0)$. -/
theorem isCondUnbiasedStochGrad_bot_iff {Ω : Type*} [m₀ : MeasurableSpace Ω] [CompleteSpace E]
    {μ : @Measure Ω m₀} [IsProbabilityMeasure μ] {gradL : E → E} {w₀ : E} {gStoch : Ω → E} :
    IsCondUnbiasedStochGrad ⊥ μ gradL (fun _ ↦ w₀) gStoch ↔ ∫ ω, gStoch ω ∂μ = gradL w₀ := by
  rw [isCondUnbiasedStochGrad_iff, condExp_bot]
  constructor
  · intro h
    by_contra hne
    have hzero : μ Set.univ = 0 :=
      measure_mono_null (fun _ _ ↦ hne) h
    exact IsProbabilityMeasure.ne_zero μ (Measure.measure_univ_eq_zero.mp hzero)
  · intro h
    rw [h]

/-- Bounded variance condition for minibatch size $b > 0$:
$\mathbb{E}[\|\nabla L_t(w_t) - \nabla L(w_t)\|^2] \le \sigma^2 / b$. -/
def IsBoundedVarianceStochGrad {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (gradL : E → E) (w gStoch : Ω → E) (σ b : ℝ) : Prop :=
  0 < b ∧ (∫ ω, ‖gStoch ω - gradL (w ω)‖ ^ 2 ∂μ) ≤ σ ^ 2 / b

omit [InnerProductSpace ℝ E] in
/-- Characterization of `IsBoundedVarianceStochGrad`. -/
@[simp]
lemma isBoundedVarianceStochGrad_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {gradL : E → E} {w gStoch : Ω → E} {σ b : ℝ} :
    IsBoundedVarianceStochGrad μ gradL w gStoch σ b ↔
      0 < b ∧ (∫ ω, ‖gStoch ω - gradL (w ω)‖ ^ 2 ∂μ) ≤ σ ^ 2 / b :=
  Iff.rfl

end SmoothnessAndNoiseAssumptions

section IntermediateSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise $\beta$-smooth descent step (Appendix B, `contents/appendix_proof.tex`, lines 34–39)
for the scaled SGD update $w_{t+1} = w_t - \eta a_t g$:
$L(w - (\eta a) g) \le L(w) - \eta a \langle \nabla L(w), g \rangle +
\frac{(\eta a)^2 \beta}{2} \|g\|^2$. -/
theorem scaled_sgd_step_descent_pointwise {β : ℝ} {L : E → ℝ} {gradL : E → E}
    (hL : IsBetaSmoothLoss β L gradL) (w g : E) (η a : ℝ) :
    L (w - (η * a) • g) ≤
      L w - (η * a) * ⟪gradL w, g⟫ + ((η * a) ^ 2 * β / 2) * ‖g‖ ^ 2 := by
  have hdesc := hL.descent_lemma (w - (η * a) • g) w
  have hdiff : (w - (η * a) • g) - w = -((η * a) • g) := by abel
  rw [hdiff, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at hdesc
  linarith

/-- Step-size quadratic factor lower bound (Appendix B, `contents/appendix_proof.tex`, line 79):
when $0 \le \eta a$ and $\eta a \beta \le 1$, we have
$\eta a - \frac{(\eta a)^2 \beta}{2} \ge \frac{\eta a}{2}$. -/
theorem effective_step_quadratic_lower_bound {η a β : ℝ} (hηa_nonneg : 0 ≤ η * a)
    (hηa_le : η * a * β ≤ 1) :
    (η * a) / 2 ≤ η * a - ((η * a) ^ 2 * β) / 2 := by
  have hfactor : (1 : ℝ) / 2 ≤ 1 - (η * a * β) / 2 := by linarith
  calc
    (η * a) / 2 = (η * a) * ((1 : ℝ) / 2) := by ring
    _ ≤ (η * a) * (1 - (η * a * β) / 2) :=
        mul_le_mul_of_nonneg_left hfactor hηa_nonneg
    _ = η * a - ((η * a) ^ 2 * β) / 2 := by ring

/-- Expectation identity for the inner product term (Appendix B, `contents/appendix_proof.tex`,
lines 44–45), proved directly from conditional unbiasedness via $L^2$ conditional expectation
orthogonality:
$\mathbb{E}[\langle \nabla L(w_t), \nabla L_t(w_t) \rangle] = \mathbb{E}[\|\nabla L(w_t)\|^2]$. -/
theorem integral_inner_grad_stochGrad_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω} [CompleteSpace E]
    (hm : m ≤ m₀) {μ : Measure Ω} [IsFiniteMeasure μ]
    {gradL : E → E} {w gStoch : Ω → E}
    (hu : IsCondUnbiasedStochGrad m μ gradL w gStoch)
    (hgrad_meas : AEStronglyMeasurable[m] (fun ω ↦ gradL (w ω)) μ)
    (hgrad_L2 : MemLp (fun ω ↦ gradL (w ω)) 2 μ)
    (hg_L2 : MemLp gStoch 2 μ) :
    (∫ ω, ⟪gradL (w ω), gStoch ω⟫ ∂μ) = ∫ ω, ‖gradL (w ω)‖ ^ 2 ∂μ := by
  have hce_ae : (condExpL2 E ℝ hm hg_L2.toLp : Ω → E) =ᵐ[μ] fun ω ↦ gradL (w ω) :=
    (hg_L2.condExpL2_ae_eq_condExp hm).trans hu
  have hmeas_toLp : AEStronglyMeasurable[m] (hgrad_L2.toLp : Ω → E) μ :=
    hgrad_meas.congr hgrad_L2.coeFn_toLp.symm
  have horth : ⟪(condExpL2 E ℝ hm hg_L2.toLp : Lp E 2 μ), hgrad_L2.toLp⟫ =
      ⟪hg_L2.toLp, hgrad_L2.toLp⟫ :=
    inner_condExpL2_eq_inner_fun hm hg_L2.toLp hgrad_L2.toLp hmeas_toLp
  rw [L2.inner_def, L2.inner_def] at horth
  have hlhs : (∫ ω, ⟪(condExpL2 E ℝ hm hg_L2.toLp : Ω → E) ω, (hgrad_L2.toLp : Ω → E) ω⟫ ∂μ) =
      ∫ ω, ‖gradL (w ω)‖ ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hce_ae, hgrad_L2.coeFn_toLp] with ω h1 h2
    rw [h1, h2, real_inner_self_eq_norm_sq]
  have hrhs : (∫ ω, ⟪(hg_L2.toLp : Ω → E) ω, (hgrad_L2.toLp : Ω → E) ω⟫ ∂μ) =
      ∫ ω, ⟪gradL (w ω), gStoch ω⟫ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg_L2.coeFn_toLp, hgrad_L2.coeFn_toLp] with ω h1 h2
    rw [h1, h2, real_inner_comm]
  rw [← hrhs, ← horth, hlhs]

/-- Vanishing of the noise cross term (Appendix B, `contents/appendix_proof.tex`, lines 61–64),
proved directly from conditional unbiasedness:
$\mathbb{E}[\langle \nabla L_t(w_t) - \nabla L(w_t), \nabla L(w_t) \rangle] = 0$. -/
theorem integral_sub_inner_grad_eq_zero {Ω : Type*} {m m₀ : MeasurableSpace Ω} [CompleteSpace E]
    (hm : m ≤ m₀) {μ : Measure Ω} [IsFiniteMeasure μ]
    {gradL : E → E} {w gStoch : Ω → E}
    (hu : IsCondUnbiasedStochGrad m μ gradL w gStoch)
    (hgrad_meas : AEStronglyMeasurable[m] (fun ω ↦ gradL (w ω)) μ)
    (hgrad_L2 : MemLp (fun ω ↦ gradL (w ω)) 2 μ)
    (hg_L2 : MemLp gStoch 2 μ) :
    (∫ ω, ⟪gStoch ω - gradL (w ω), gradL (w ω)⟫ ∂μ) = 0 := by
  have h1 : Integrable (fun ω ↦ ⟪gradL (w ω), gStoch ω⟫) μ :=
    hgrad_L2.integrable_inner hg_L2
  have h2 : Integrable (fun ω ↦ ‖gradL (w ω)‖ ^ 2) μ := hgrad_L2.norm.integrable_sq
  have hfun : (fun ω ↦ ⟪gStoch ω - gradL (w ω), gradL (w ω)⟫) =
      fun ω ↦ ⟪gradL (w ω), gStoch ω⟫ - ‖gradL (w ω)‖ ^ 2 := by
    ext ω
    rw [inner_sub_left, real_inner_comm, real_inner_self_eq_norm_sq]
  rw [hfun, integral_sub h1 h2,
    integral_inner_grad_stochGrad_eq hm hu hgrad_meas hgrad_L2 hg_L2, sub_self]

/-- Variance decomposition of the stochastic gradient second moment (Appendix B,
`contents/appendix_proof.tex`):
$\mathbb{E}[\|\nabla L_t(w_t)\|^2] = \mathbb{E}[\|\nabla L_t(w_t) - \nabla L(w_t)\|^2] +
\mathbb{E}[\|\nabla L(w_t)\|^2]$. -/
theorem integral_norm_sq_stochGrad_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω} [CompleteSpace E]
    (hm : m ≤ m₀) {μ : Measure Ω} [IsFiniteMeasure μ]
    {gradL : E → E} {w gStoch : Ω → E}
    (hu : IsCondUnbiasedStochGrad m μ gradL w gStoch)
    (hgrad_meas : AEStronglyMeasurable[m] (fun ω ↦ gradL (w ω)) μ)
    (hgrad_L2 : MemLp (fun ω ↦ gradL (w ω)) 2 μ)
    (hg_L2 : MemLp gStoch 2 μ) :
    (∫ ω, ‖gStoch ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖gStoch ω - gradL (w ω)‖ ^ 2 ∂μ) + (∫ ω, ‖gradL (w ω)‖ ^ 2 ∂μ) := by
  have hint_var : Integrable (fun ω ↦ ‖gStoch ω - gradL (w ω)‖ ^ 2) μ :=
    (hg_L2.sub hgrad_L2).norm.integrable_sq
  have hint_norm : Integrable (fun ω ↦ ‖gradL (w ω)‖ ^ 2) μ := hgrad_L2.norm.integrable_sq
  have hint_cross : Integrable (fun ω ↦ ⟪gStoch ω - gradL (w ω), gradL (w ω)⟫) μ :=
    (hg_L2.sub hgrad_L2).integrable_inner hgrad_L2
  have hdecomp : (fun ω ↦ ‖gStoch ω‖ ^ 2) =
      fun ω ↦ (‖gStoch ω - gradL (w ω)‖ ^ 2 + ‖gradL (w ω)‖ ^ 2) +
        2 * ⟪gStoch ω - gradL (w ω), gradL (w ω)⟫ := by
    ext ω
    have hvec : gStoch ω = (gStoch ω - gradL (w ω)) + gradL (w ω) := by abel
    conv_lhs => rw [hvec, norm_add_sq_real]
    ring
  have hint12 : Integrable (fun ω ↦ ‖gStoch ω - gradL (w ω)‖ ^ 2 + ‖gradL (w ω)‖ ^ 2) μ :=
    hint_var.add hint_norm
  rw [hdecomp, integral_add hint12 (hint_cross.const_mul 2),
    integral_add hint_var hint_norm, integral_const_mul,
    integral_sub_inner_grad_eq_zero hm hu hgrad_meas hgrad_L2 hg_L2, mul_zero, add_zero]

/-- Second-moment upper bound (Appendix B, `contents/appendix_proof.tex`):
$\mathbb{E}[\|\nabla L_t(w_t)\|^2] \le \mathbb{E}[\|\nabla L(w_t)\|^2] + \frac{\sigma^2}{b}$. -/
theorem integral_norm_sq_stochGrad_le {Ω : Type*} {m m₀ : MeasurableSpace Ω} [CompleteSpace E]
    (hm : m ≤ m₀) {μ : Measure Ω} [IsFiniteMeasure μ]
    {gradL : E → E} {w gStoch : Ω → E} {σ b : ℝ}
    (hu : IsCondUnbiasedStochGrad m μ gradL w gStoch)
    (hbv : IsBoundedVarianceStochGrad μ gradL w gStoch σ b)
    (hgrad_meas : AEStronglyMeasurable[m] (fun ω ↦ gradL (w ω)) μ)
    (hgrad_L2 : MemLp (fun ω ↦ gradL (w ω)) 2 μ)
    (hg_L2 : MemLp gStoch 2 μ) :
    (∫ ω, ‖gStoch ω‖ ^ 2 ∂μ) ≤ (∫ ω, ‖gradL (w ω)‖ ^ 2 ∂μ) + σ ^ 2 / b := by
  rw [integral_norm_sq_stochGrad_eq hm hu hgrad_meas hgrad_L2 hg_L2]
  linarith [hbv.2]

end IntermediateSteps

section LemmaOneAndTheoremTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Lemma 1** (`contents/4-theoretical-analysis.tex` & `contents/appendix_proof.tex`):
If $L$ is $\beta$-smooth, $w_t$ is $\mathcal{F}_t$-measurable in $L^2(\mu)$, the stochastic
gradient $\nabla L_t(w_t) \in L^2(\mu)$ is conditionally unbiased
($\mathbb{E}[\nabla L_t(w_t) \mid \mathcal{F}_t] = \nabla L(w_t)$) with bounded variance
$\mathbb{E}[\|\nabla L_t(w_t) - \nabla L(w_t)\|^2] \le \sigma^2 / b$, and the effective step size
satisfies $0 \le \eta a_t$ with $\eta a_t \beta \le 1$, then the scaled SGD step
$w_{t+1} = w_t - \eta a_t \nabla L_t(w_t)$ satisfies
$$\mathbb{E}[L(w_{t+1})] \le \mathbb{E}[L(w_t)] -
\frac{\eta a_t}{2}\mathbb{E}[\|\nabla L(w_t)\|^2] + \frac{(\eta a_t)^2 \beta \sigma^2}{2b}.$$ -/
theorem one_step_scaled_sgd_descent {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β η a σ b : ℝ} {L : E → ℝ} {gradL : E → E} {w gStoch : Ω → E}
    (hL : IsBetaSmoothLoss β L gradL)
    (hw_meas : AEStronglyMeasurable[m] w μ)
    (hw_L2 : MemLp w 2 μ) (hg_L2 : MemLp gStoch 2 μ)
    (hu : IsCondUnbiasedStochGrad m μ gradL w gStoch)
    (hbv : IsBoundedVarianceStochGrad μ gradL w gStoch σ b)
    (hηa_nonneg : 0 ≤ η * a) (hηa_le : η * a * β ≤ 1) :
    (∫ ω, L (w ω - (η * a) • gStoch ω) ∂μ) ≤
      (∫ ω, L (w ω) ∂μ) - (η * a / 2) * (∫ ω, ‖gradL (w ω)‖ ^ 2 ∂μ) +
        ((η * a) ^ 2 * β * σ ^ 2) / (2 * b) := by
  have hgrad_meas : AEStronglyMeasurable[m] (fun ω ↦ gradL (w ω)) μ :=
    hL.continuous_grad.comp_aestronglyMeasurable hw_meas
  have hgrad_L2 : MemLp (fun ω ↦ gradL (w ω)) 2 μ := hL.memLp_grad hw_L2
  have hw1_L2 : MemLp (fun ω ↦ w ω - (η * a) • gStoch ω) 2 μ :=
    hw_L2.sub (hg_L2.const_smul (η * a))
  have hint_L0 : Integrable (fun ω ↦ L (w ω)) μ := hL.integrable_comp hw_L2
  have hint_L1 : Integrable (fun ω ↦ L (w ω - (η * a) • gStoch ω)) μ :=
    hL.integrable_comp hw1_L2
  have hint_inner : Integrable (fun ω ↦ ⟪gradL (w ω), gStoch ω⟫) μ :=
    hgrad_L2.integrable_inner hg_L2
  have hint_stoch_norm : Integrable (fun ω ↦ ‖gStoch ω‖ ^ 2) μ := hg_L2.norm.integrable_sq
  have hint12 : Integrable (fun ω ↦ L (w ω) - (η * a) * ⟪gradL (w ω), gStoch ω⟫) μ :=
    hint_L0.sub (hint_inner.const_mul (η * a))
  have hint3 : Integrable (fun ω ↦ ((η * a) ^ 2 * β / 2) * ‖gStoch ω‖ ^ 2) μ :=
    hint_stoch_norm.const_mul ((η * a) ^ 2 * β / 2)
  have hmono : (∫ ω, L (w ω - (η * a) • gStoch ω) ∂μ) ≤
      ∫ ω, ((L (w ω) - (η * a) * ⟪gradL (w ω), gStoch ω⟫) +
        ((η * a) ^ 2 * β / 2) * ‖gStoch ω‖ ^ 2) ∂μ :=
    integral_mono hint_L1 (hint12.add hint3) fun ω ↦
      scaled_sgd_step_descent_pointwise hL (w ω) (gStoch ω) η a
  rw [integral_add hint12 hint3, integral_sub hint_L0 (hint_inner.const_mul (η * a)),
    integral_const_mul, integral_const_mul,
    integral_inner_grad_stochGrad_eq hm hu hgrad_meas hgrad_L2 hg_L2] at hmono
  have h2nd := integral_norm_sq_stochGrad_le hm hu hbv hgrad_meas hgrad_L2 hg_L2
  have hcoeff_nonneg : 0 ≤ (η * a) ^ 2 * β / 2 := by
    have hβ : 0 ≤ β := hL.nonneg
    positivity
  have hnorm_int_nonneg : 0 ≤ ∫ ω, ‖gradL (w ω)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hquad := effective_step_quadratic_lower_bound hηa_nonneg hηa_le
  have hmul_quad : (η * a / 2) * (∫ ω, ‖gradL (w ω)‖ ^ 2 ∂μ) ≤
      (η * a - ((η * a) ^ 2 * β) / 2) * (∫ ω, ‖gradL (w ω)‖ ^ 2 ∂μ) :=
    mul_le_mul_of_nonneg_right hquad hnorm_int_nonneg
  have hmul_2nd : ((η * a) ^ 2 * β / 2) * (∫ ω, ‖gStoch ω‖ ^ 2 ∂μ) ≤
      ((η * a) ^ 2 * β / 2) * ((∫ ω, ‖gradL (w ω)‖ ^ 2 ∂μ) + σ ^ 2 / b) :=
    mul_le_mul_of_nonneg_left h2nd hcoeff_nonneg
  have hnoise_eq : ((η * a) ^ 2 * β / 2) * (σ ^ 2 / b) =
      ((η * a) ^ 2 * β * σ ^ 2) / (2 * b) := by ring
  linarith

/-- Deterministic-iterate specialization of Lemma 1 (`m = ⊥`, $w_t \equiv w_0$):
$\mathbb{E}[L(w_0 - \eta a g)] \le L(w_0) - \frac{\eta a}{2}\|\nabla L(w_0)\|^2 +
\frac{(\eta a)^2 \beta \sigma^2}{2b}$. -/
theorem one_step_scaled_sgd_descent_det {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {β η a σ b : ℝ} {L : E → ℝ} {gradL : E → E} {w₀ : E}
    {gStoch : Ω → E} (hL : IsBetaSmoothLoss β L gradL) (hg_L2 : MemLp gStoch 2 μ)
    (hu : IsUnbiasedStochGradAt μ gradL w₀ gStoch)
    (hbv : IsBoundedVarianceStochGrad μ gradL (fun _ ↦ w₀) gStoch σ b)
    (hηa_nonneg : 0 ≤ η * a) (hηa_le : η * a * β ≤ 1) :
    (∫ ω, L (w₀ - (η * a) • gStoch ω) ∂μ) ≤
      L w₀ - (η * a / 2) * ‖gradL w₀‖ ^ 2 + ((η * a) ^ 2 * β * σ ^ 2) / (2 * b) := by
  have h1 := one_step_scaled_sgd_descent (bot_le : (⊥ : MeasurableSpace Ω) ≤ _) hL
    aestronglyMeasurable_const (memLp_const w₀) hg_L2
    (isCondUnbiasedStochGrad_bot_iff.mpr hu.2) hbv hηa_nonneg hηa_le
  simpa only [integral_const, probReal_univ, one_smul] using h1

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Telescoping sum helper for expected loss differences $\sum_{t=0}^{T-1} (\mathbb{E}[L(w_t)] -
\mathbb{E}[L(w_{t+1})]) = \mathbb{E}[L(w_0)] - \mathbb{E}[L(w_T)]$. -/
private lemma sum_range_expected_loss_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : E → ℝ) (w : ℕ → Ω → E) (T : ℕ) :
    (∑ t ∈ Finset.range T, ((∫ ω, L (w t ω) ∂μ) - (∫ ω, L (w (t + 1) ω) ∂μ))) =
      (∫ ω, L (w 0 ω) ∂μ) - (∫ ω, L (w T ω) ∂μ) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

omit [CompleteSpace E] in
/-- Inductive $L^2(\mu)$ regularity along a scaled SGD trajectory: if $w_0 \in L^2(\mu)$ and
each stochastic gradient $g_t \in L^2(\mu)$ for $t < T$, then $w_t \in L^2(\mu)$ for all
$t \le T$. -/
private lemma memLp_iterates {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : ℝ} {a : ℕ → ℝ} {w gStoch : ℕ → Ω → E} {T : ℕ}
    (hstep : ∀ t < T, w (t + 1) = fun ω ↦ w t ω - (η * a t) • gStoch t ω)
    (hw0_L2 : MemLp (w 0) 2 μ) (hg_L2 : ∀ t < T, MemLp (gStoch t) 2 μ) :
    ∀ t ≤ T, MemLp (w t) 2 μ := by
  intro t ht
  induction t with
  | zero => exact hw0_L2
  | succ k ih =>
    have hk : k < T := by omega
    rw [hstep k hk]
    exact (ih (by omega)).sub ((hg_L2 k hk).const_smul (η * a k))

/-- **Theorem 2 (Time-Varying Weighted Convergence Bound)**:
For any $\mathcal{F}_t$-adapted trajectory $w_{t+1} = w_t - \eta a_t \nabla L_t(w_t)$
($t = 0, \dots, T-1$) with $w_0, \nabla L_t(w_t) \in L^2(\mu)$, conditionally unbiased
stochastic gradients of bounded variance $\sigma^2 / b$, and positive effective step sizes
$0 < \eta a_t$ satisfying $\eta a_t \beta \le 1$, the weighted average expected squared gradient
norm satisfies
$$\frac{\sum_{t=0}^{T-1} \eta a_t \mathbb{E}[\|\nabla L(w_t)\|^2]}{\sum_{t=0}^{T-1} \eta a_t}
\le \frac{2 (\mathbb{E}[L(w_0)] - \mathbb{E}[L(w_T)])}{\sum_{t=0}^{T-1} \eta a_t} +
\frac{\beta \sigma^2 \sum_{t=0}^{T-1} (\eta a_t)^2}{b \sum_{t=0}^{T-1} \eta a_t}.$$ -/
theorem scaled_sgd_convergence_weighted {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β η σ b : ℝ} {a : ℕ → ℝ} {L : E → ℝ} {gradL : E → E} {w gStoch : ℕ → Ω → E}
    {T : ℕ} (hT : 1 ≤ T) (hb : 0 < b)
    (hL : IsBetaSmoothLoss β L gradL)
    (hstep : ∀ t < T, w (t + 1) = fun ω ↦ w t ω - (η * a t) • gStoch t ω)
    (hw0_L2 : MemLp (w 0) 2 μ)
    (hw_adapted : ∀ t < T, AEStronglyMeasurable[ℱ t] (w t) μ)
    (hg_L2 : ∀ t < T, MemLp (gStoch t) 2 μ)
    (hu : ∀ t < T, IsCondUnbiasedStochGrad (ℱ t) μ gradL (w t) (gStoch t))
    (hbv : ∀ t < T, IsBoundedVarianceStochGrad μ gradL (w t) (gStoch t) σ b)
    (hηa_pos : ∀ t < T, 0 < η * a t)
    (hηa_le : ∀ t < T, η * a t * β ≤ 1) :
    (∑ t ∈ Finset.range T, (η * a t) * (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ)) /
        (∑ t ∈ Finset.range T, η * a t) ≤
      2 * ((∫ ω, L (w 0 ω) ∂μ) - (∫ ω, L (w T ω) ∂μ)) / (∑ t ∈ Finset.range T, η * a t) +
        (β * σ ^ 2 * ∑ t ∈ Finset.range T, (η * a t) ^ 2) /
          (b * ∑ t ∈ Finset.range T, η * a t) := by
  have hw_L2 := memLp_iterates hstep hw0_L2 hg_L2
  have hterm : ∀ t ∈ Finset.range T,
      (η * a t) * (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ) ≤
        2 * ((∫ ω, L (w t ω) ∂μ) - (∫ ω, L (w (t + 1) ω) ∂μ)) +
          ((η * a t) ^ 2 * β * σ ^ 2) / b := by
    intro t ht
    have ht' : t < T := Finset.mem_range.mp ht
    have h1 := one_step_scaled_sgd_descent (ℱ.le t) hL (hw_adapted t ht')
      (hw_L2 t (by omega)) (hg_L2 t ht') (hu t ht') (hbv t ht')
      (hηa_pos t ht').le (hηa_le t ht')
    have hw_succ : ∀ ω, w t ω - (η * a t) • gStoch t ω = w (t + 1) ω :=
      fun ω ↦ congr_fun (hstep t ht').symm ω
    simp_rw [hw_succ] at h1
    have h1_mul2 : 2 * (∫ ω, L (w (t + 1) ω) ∂μ) ≤
        2 * (∫ ω, L (w t ω) ∂μ) - (η * a t) * (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ) +
          ((η * a t) ^ 2 * β * σ ^ 2) / b := by
      have ha1 : 2 * (η * a t / 2 * ∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ) =
          (η * a t) * ∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ := by ring
      have ha2 : 2 * ((η * a t) ^ 2 * β * σ ^ 2 / (2 * b)) =
          ((η * a t) ^ 2 * β * σ ^ 2) / b := by ring
      linarith
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_expected_loss_sub, ← Finset.sum_div,
    ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  have hW_pos : 0 < ∑ t ∈ Finset.range T, η * a t :=
    Finset.sum_pos (fun t ht ↦ hηa_pos t (Finset.mem_range.mp ht))
      ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [div_le_iff₀ hW_pos]
  have hdiv_eq :
      (2 * ((∫ ω, L (w 0 ω) ∂μ) - (∫ ω, L (w T ω) ∂μ)) / (∑ t ∈ Finset.range T, η * a t) +
        (β * σ ^ 2 * ∑ t ∈ Finset.range T, (η * a t) ^ 2) /
          (b * ∑ t ∈ Finset.range T, η * a t)) * (∑ t ∈ Finset.range T, η * a t) =
      2 * ((∫ ω, L (w 0 ω) ∂μ) - (∫ ω, L (w T ω) ∂μ)) +
        ((∑ t ∈ Finset.range T, (η * a t) ^ 2) * β * σ ^ 2) / b := by
    field_simp [hW_pos.ne', hb.ne']
  rw [hdiv_eq]
  exact hsum

/-- **Theorem 2 (Time-Varying Uniform Envelope Bound)**:
When $0 < a_{\min} \le a_t \le a_{\max}$ for all $t < T$, $\eta > 0$, and
$\eta a_{\max} \beta \le 1$, the unweighted ergodic average satisfies
$$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}[\|\nabla L(w_t)\|^2] \le
\frac{2 (\mathbb{E}[L(w_0)] - \mathbb{E}[L(w_T)])}{T \eta a_{\min}} +
\frac{\eta a_{\max}^2 \beta \sigma^2}{a_{\min} b}.$$ -/
theorem scaled_sgd_convergence_time_varying_envelope {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β η aMin aMax σ b : ℝ} {a : ℕ → ℝ} {L : E → ℝ} {gradL : E → E}
    {w gStoch : ℕ → Ω → E} {T : ℕ} (hT : 1 ≤ T) (hb : 0 < b)
    (hη : 0 < η) (haMin : 0 < aMin) (ha_bounds : ∀ t < T, aMin ≤ a t ∧ a t ≤ aMax)
    (hL : IsBetaSmoothLoss β L gradL)
    (hstep : ∀ t < T, w (t + 1) = fun ω ↦ w t ω - (η * a t) • gStoch t ω)
    (hw0_L2 : MemLp (w 0) 2 μ)
    (hw_adapted : ∀ t < T, AEStronglyMeasurable[ℱ t] (w t) μ)
    (hg_L2 : ∀ t < T, MemLp (gStoch t) 2 μ)
    (hu : ∀ t < T, IsCondUnbiasedStochGrad (ℱ t) μ gradL (w t) (gStoch t))
    (hbv : ∀ t < T, IsBoundedVarianceStochGrad μ gradL (w t) (gStoch t) σ b)
    (hηa_le : η * aMax * β ≤ 1) :
    (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ)) ≤
      (2 / ((T : ℝ) * η * aMin)) * ((∫ ω, L (w 0 ω) ∂μ) - (∫ ω, L (w T ω) ∂μ)) +
        (η * aMax ^ 2 * β * σ ^ 2) / (aMin * b) := by
  have hw_L2 := memLp_iterates hstep hw0_L2 hg_L2
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hηa_pos : ∀ t < T, 0 < η * a t := fun t ht ↦
    mul_pos hη (haMin.trans_le (ha_bounds t ht).1)
  have hηa_step_le : ∀ t < T, η * a t * β ≤ 1 := by
    intro t ht
    have h1 : η * a t ≤ η * aMax := mul_le_mul_of_nonneg_left (ha_bounds t ht).2 hη.le
    exact (mul_le_mul_of_nonneg_right h1 hL.nonneg).trans hηa_le
  have hterm : ∀ t ∈ Finset.range T,
      (η * aMin) * (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ) ≤
        2 * ((∫ ω, L (w t ω) ∂μ) - (∫ ω, L (w (t + 1) ω) ∂μ)) +
          ((η * aMax) ^ 2 * β * σ ^ 2) / b := by
    intro t ht
    have ht' : t < T := Finset.mem_range.mp ht
    have h1 := one_step_scaled_sgd_descent (ℱ.le t) hL (hw_adapted t ht')
      (hw_L2 t (by omega)) (hg_L2 t ht') (hu t ht') (hbv t ht')
      (hηa_pos t ht').le (hηa_step_le t ht')
    have hw_succ : ∀ ω, w t ω - (η * a t) • gStoch t ω = w (t + 1) ω :=
      fun ω ↦ congr_fun (hstep t ht').symm ω
    simp_rw [hw_succ] at h1
    have hnorm_nonneg : 0 ≤ ∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hlow : (η * aMin) * (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ) ≤
        (η * a t) * (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha_bounds t ht').1 hη.le) hnorm_nonneg
    have hhigh_base : (η * a t) ^ 2 ≤ (η * aMax) ^ 2 := by
      have ha_nonneg : 0 ≤ η * a t := (hηa_pos t ht').le
      have ha_le : η * a t ≤ η * aMax := mul_le_mul_of_nonneg_left (ha_bounds t ht').2 hη.le
      nlinarith
    have hβσ : 0 ≤ β * σ ^ 2 / b := by
      have hβ : 0 ≤ β := hL.nonneg
      positivity
    have hhigh : ((η * a t) ^ 2 * β * σ ^ 2) / b ≤ ((η * aMax) ^ 2 * β * σ ^ 2) / b := by
      rw [show ((η * a t) ^ 2 * β * σ ^ 2) / b = (η * a t) ^ 2 * (β * σ ^ 2 / b) by ring,
        show ((η * aMax) ^ 2 * β * σ ^ 2) / b = (η * aMax) ^ 2 * (β * σ ^ 2 / b) by ring]
      exact mul_le_mul_of_nonneg_right hhigh_base hβσ
    have h1_mul2 : 2 * (∫ ω, L (w (t + 1) ω) ∂μ) ≤
        2 * (∫ ω, L (w t ω) ∂μ) - (η * a t) * (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ) +
          ((η * a t) ^ 2 * β * σ ^ 2) / b := by
      have ha1 : 2 * (η * a t / 2 * ∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ) =
          (η * a t) * ∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ := by ring
      have ha2 : 2 * ((η * a t) ^ 2 * β * σ ^ 2 / (2 * b)) =
          ((η * a t) ^ 2 * β * σ ^ 2) / b := by ring
      linarith
    linarith [hlow, hhigh]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_expected_loss_sub,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hden_pos : 0 < (T : ℝ) * η * aMin := by positivity
  have hscaled : ((T : ℝ) * η * aMin) *
      ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ)) ≤
      ((T : ℝ) * η * aMin) *
        ((2 / ((T : ℝ) * η * aMin)) * ((∫ ω, L (w 0 ω) ∂μ) - (∫ ω, L (w T ω) ∂μ)) +
          (η * aMax ^ 2 * β * σ ^ 2) / (aMin * b)) := by
    have hlhs_eq : ((T : ℝ) * η * aMin) *
        ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ)) =
        (η * aMin) * ∑ t ∈ Finset.range T, (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ) := by
      field_simp [hT_pos.ne']
    have hrhs_eq : ((T : ℝ) * η * aMin) *
        ((2 / ((T : ℝ) * η * aMin)) * ((∫ ω, L (w 0 ω) ∂μ) - (∫ ω, L (w T ω) ∂μ)) +
          (η * aMax ^ 2 * β * σ ^ 2) / (aMin * b)) =
        2 * ((∫ ω, L (w 0 ω) ∂μ) - (∫ ω, L (w T ω) ∂μ)) +
          (T : ℝ) * (((η * aMax) ^ 2 * β * σ ^ 2) / b) := by
      field_simp [hT_pos.ne', hη.ne', haMin.ne', hb.ne']
    rw [hlhs_eq, hrhs_eq]
    exact hsum
  exact le_of_mul_le_mul_left hscaled hden_pos

/-- **Theorem 2 (Constant-Scale Ergodic Convergence Guarantee)**:
Verbatim specialization of Theorem 2 (`contents/4-theoretical-analysis.tex` &
`contents/appendix_proof.tex`) when the autoscale factor $a_t \equiv a > 0$ is constant across
$t = 0, \dots, T-1$ with $\eta > 0$, $\eta a \beta \le 1$, and $T \ge 1$:
$$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}[\|\nabla L(w_t)\|^2] \le
\frac{2}{T \eta a} (\mathbb{E}[L(w_0)] - \mathbb{E}[L(w_T)]) + \frac{\eta a \beta \sigma^2}{b}.$$ -/
theorem scaled_sgd_convergence_const_scale {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β η a σ b : ℝ} {L : E → ℝ} {gradL : E → E} {w gStoch : ℕ → Ω → E}
    {T : ℕ} (hT : 1 ≤ T) (hb : 0 < b) (hη : 0 < η) (ha : 0 < a)
    (hL : IsBetaSmoothLoss β L gradL)
    (hstep : ∀ t < T, w (t + 1) = fun ω ↦ w t ω - (η * a) • gStoch t ω)
    (hw0_L2 : MemLp (w 0) 2 μ)
    (hw_adapted : ∀ t < T, AEStronglyMeasurable[ℱ t] (w t) μ)
    (hg_L2 : ∀ t < T, MemLp (gStoch t) 2 μ)
    (hu : ∀ t < T, IsCondUnbiasedStochGrad (ℱ t) μ gradL (w t) (gStoch t))
    (hbv : ∀ t < T, IsBoundedVarianceStochGrad μ gradL (w t) (gStoch t) σ b)
    (hηa_le : η * a * β ≤ 1) :
    (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ)) ≤
      (2 / ((T : ℝ) * η * a)) * ((∫ ω, L (w 0 ω) ∂μ) - (∫ ω, L (w T ω) ∂μ)) +
        (η * a * β * σ ^ 2) / b := by
  have henv := scaled_sgd_convergence_time_varying_envelope ℱ (aMin := a) (aMax := a)
    (a := fun _ ↦ a) hT hb hη ha (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hL hstep hw0_L2 hw_adapted
    hg_L2 hu hbv hηa_le
  have hsimplify : (η * a ^ 2 * β * σ ^ 2) / (a * b) = (η * a * β * σ ^ 2) / b := by
    field_simp [ha.ne', hb.ne']
  rwa [hsimplify] at henv

/-- **Theorem 2 with deterministic initial iterate $w_0$**:
When $w_0(\omega) \equiv w_{\mathrm{init}}$, $w_0 \in L^2(\mu)$ is automatic and
$\mathbb{E}[L(w_0)] = L(w_{\mathrm{init}})$, matching Theorem 2
(`contents/4-theoretical-analysis.tex`, line 11) verbatim. -/
theorem scaled_sgd_convergence_const_scale_det_init {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β η a σ b : ℝ} {L : E → ℝ} {gradL : E → E}
    {wInit : E} {w gStoch : ℕ → Ω → E} {T : ℕ} (hT : 1 ≤ T) (hb : 0 < b)
    (hη : 0 < η) (ha : 0 < a) (hw0 : w 0 = fun _ ↦ wInit)
    (hL : IsBetaSmoothLoss β L gradL)
    (hstep : ∀ t < T, w (t + 1) = fun ω ↦ w t ω - (η * a) • gStoch t ω)
    (hw_adapted : ∀ t < T, AEStronglyMeasurable[ℱ t] (w t) μ)
    (hg_L2 : ∀ t < T, MemLp (gStoch t) 2 μ)
    (hu : ∀ t < T, IsCondUnbiasedStochGrad (ℱ t) μ gradL (w t) (gStoch t))
    (hbv : ∀ t < T, IsBoundedVarianceStochGrad μ gradL (w t) (gStoch t) σ b)
    (hηa_le : η * a * β ≤ 1) :
    (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ)) ≤
      (2 / ((T : ℝ) * η * a)) * (L wInit - (∫ ω, L (w T ω) ∂μ)) +
        (η * a * β * σ ^ 2) / b := by
  have hw0_L2 : MemLp (w 0) 2 μ := by rw [hw0]; exact memLp_const wInit
  have hmain := scaled_sgd_convergence_const_scale ℱ hT hb hη ha hL hstep hw0_L2 hw_adapted
    hg_L2 hu hbv hηa_le
  have hw0_int : (∫ ω, L (w 0 ω) ∂μ) = L wInit := by
    rw [hw0, integral_const, probReal_univ, one_smul]
  rwa [hw0_int] at hmain

/-- Counterexample for Discrepancy 3 satisfying all standing and local hypotheses of Theorem 2
(including $1$-smoothness, $a_t \in (0, 1]$, $\eta a_t \beta \le 1$, probability measure
$\mu = \delta_{()}$, conditional unbiasedness, bounded variance with $\sigma = 0$, $b = 1$, and
the exact scaled SGD recursion): for $T = 2$, $a_0 = 1/4$, $a_1 = 1$, $w_0 = 2$, and $\eta = 1/2$
on $L(w) = \frac{1}{2}w^2$, LHS $= \frac{113}{32}$ while evaluating the constant-scale Theorem 2
right-hand side at $a_1 = 1$ gives $\frac{207}{64} < \frac{113}{32}$. -/
theorem not_const_scale_rhs_for_varying_scale :
    let L : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
    let gradL : ℝ → ℝ := id
    let μ : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
      { seq := fun _ ↦ inferInstance
        mono' := fun _ _ _ ↦ le_rfl
        le' := fun _ ↦ le_rfl }
    let η : ℝ := 1 / 2
    let a : ℕ → ℝ := fun t ↦ if t = 0 then 1 / 4 else 1
    let w : ℕ → Unit → ℝ := fun t _ ↦
      match t with
      | 0 => 2
      | 1 => 2 - (η * a 0) * 2
      | _ => (2 - (η * a 0) * 2) - (η * a 1) * (2 - (η * a 0) * 2)
    let gStoch : ℕ → Unit → ℝ := fun t ω ↦ gradL (w t ω)
    IsBetaSmoothLoss 1 L gradL ∧
      (∀ t < 2, 0 < a t ∧ a t ≤ 1 ∧ η * a t * 1 ≤ 1) ∧
      (∀ t < 2, w (t + 1) = fun ω ↦ w t ω - (η * a t) • gStoch t ω) ∧
      (∀ t < 2, IsCondUnbiasedStochGrad (ℱ t) μ gradL (w t) (gStoch t)) ∧
      (∀ t < 2, IsBoundedVarianceStochGrad μ gradL (w t) (gStoch t) 0 1) ∧
      ¬ ((1 / (2 : ℝ)) * (∑ t ∈ Finset.range 2, (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ)) ≤
          (2 / ((2 : ℝ) * η * a 1)) * (L (w 0 ()) - (∫ ω, L (w 2 ω) ∂μ)) +
            (η * a 1 * 1 * (0 : ℝ) ^ 2) / 1) := by
  intro L gradL μ ℱ η a w gStoch
  have hL : IsBetaSmoothLoss 1 L gradL := by
    simpa [IsBetaSmoothLoss, L, gradL] using
      (TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := ℝ) zero_le_one)
  refine ⟨hL, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    interval_cases t <;> simp [η, a] <;> norm_num
  · intro t ht
    interval_cases t <;> ext ω <;> simp [w, gStoch, gradL, smul_eq_mul]
  · intro t _
    rw [isCondUnbiasedStochGrad_iff]
    change μ[gStoch t | (inferInstance : MeasurableSpace Unit)] =ᵐ[μ] fun ω ↦ gradL (w t ω)
    rw [condExp_of_stronglyMeasurable le_rfl (measurable_of_finite _).stronglyMeasurable
      Integrable.of_finite]
  · intro t _
    refine ⟨zero_lt_one, ?_⟩
    simp [gStoch, μ]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      integral_dirac, μ, L, gradL, w, η, a, id_eq, Real.norm_eq_abs, sq_abs]
    norm_num

/-- Joint multi-step ($T = 2$) intended-domain stochastic witness on `EuclideanSpace ℝ (Fin 2)`
with $1$-smooth quadratic loss $L(w) = \frac{1}{2}\|w\|^2$, gradient $\nabla L(w) = w$, fair
product coin space $\Omega = \mathrm{Bool} \times \mathrm{Bool}$ with
$\mu = (\frac{1}{2}\mathrm{count}) \otimes (\frac{1}{2}\mathrm{count})$, and the non-trivial
filtration $\mathcal{F}_0 = \bot$, $\mathcal{F}_1 = \sigma(\pi_1)$, $\mathcal{F}_{t+2} = \top$.
Verifies that $w_1$ is genuinely random ($w_1(\mathrm{true}, \mathrm{false}) \ne
w_1(\mathrm{false}, \mathrm{false})$), and that Assumption 1 (`IsBetaSmoothLoss`), Assumption 2
(`IsCondUnbiasedStochGrad` at both $t = 0$ and $t = 1$), bounded variance ($\sigma = 1$, $b = 1$)
at both steps, and Theorem 2 (`scaled_sgd_convergence_const_scale_det_init` for $T = 2$) all hold
jointly. -/
theorem stochasticQuadraticConvergenceWitness :
    let E := EuclideanSpace ℝ (Fin 2)
    let L : E → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
    let gradL : E → E := id
    let μ₁ : Measure Bool := (1 / 2 : ENNReal) • Measure.count
    let μ : Measure (Bool × Bool) := μ₁.prod μ₁
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) :=
      { seq := fun t ↦ match t with
          | 0 => ⊥
          | 1 => MeasurableSpace.comap Prod.fst inferInstance
          | _ => inferInstance
        mono' := fun i j hij ↦ by
          match i, j with
          | 0, _ => exact bot_le
          | 1, 0 => omega
          | 1, 1 => exact le_rfl
          | 1, _ + 2 => exact measurable_fst.comap_le
          | _ + 2, 0 => omega
          | _ + 2, 1 => omega
          | _ + 2, _ + 2 => exact le_rfl
        le' := fun t ↦ by
          match t with
          | 0 => exact bot_le
          | 1 => exact measurable_fst.comap_le
          | _ + 2 => exact le_rfl }
    let wInit : E := EuclideanSpace.single 0 1
    let e0 : E := EuclideanSpace.single 0 1
    let e1 : E := EuclideanSpace.single 1 1
    let sign : Bool → ℝ := fun b ↦ if b then 1 else -1
    let w : ℕ → Bool × Bool → E := fun t ω ↦ match t with
      | 0 => wInit
      | 1 => wInit - (1 / 2 : ℝ) • (wInit + sign ω.1 • e0)
      | _ => (wInit - (1 / 2 : ℝ) • (wInit + sign ω.1 • e0)) -
          (1 / 2 : ℝ) • ((wInit - (1 / 2 : ℝ) • (wInit + sign ω.1 • e0)) + sign ω.2 • e1)
    let gStoch : ℕ → Bool × Bool → E := fun t ω ↦ match t with
      | 0 => w 0 ω + sign ω.1 • e0
      | _ => w t ω + sign ω.2 • e1
    IsBetaSmoothLoss 1 L gradL ∧
      w 1 (true, false) ≠ w 1 (false, false) ∧
      (∀ t < 2, IsCondUnbiasedStochGrad (ℱ t) μ gradL (w t) (gStoch t)) ∧
      (∀ t < 2, IsBoundedVarianceStochGrad μ gradL (w t) (gStoch t) 1 1) ∧
      ((1 / (2 : ℝ)) * (∑ t ∈ Finset.range 2, (∫ ω, ‖gradL (w t ω)‖ ^ 2 ∂μ)) ≤
        (2 / ((2 : ℝ) * (1 / 2) * 1)) * (L wInit - (∫ ω, L (w 2 ω) ∂μ)) +
          ((1 / 2) * 1 * 1 * (1 : ℝ) ^ 2) / 1) := by
  intro E L gradL μ₁ μ ℱ wInit e0 e1 sign w gStoch
  have hL : IsBetaSmoothLoss 1 L gradL := by
    simpa [IsBetaSmoothLoss, L, gradL] using
      (TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := E) zero_le_one)
  have hμ₁_univ : μ₁ Set.univ = 1 := by
    have hcard : (Set.toFinite (Set.univ : Set Bool)).toFinset.card = 2 := by simp
    rw [smul_apply, Measure.count_apply_finite _ (Set.toFinite _), hcard]
    simp only [Nat.cast_ofNat, one_div, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure μ₁ := ⟨hμ₁_univ⟩
  have : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure μ₁ μ₁
  have hμ_sing : ∀ ω : Bool × Bool, μ.real {ω} = 1 / 4 := by
    intro ⟨a, b⟩
    have hprod : ({(a, b)} : Set (Bool × Bool)) = {a} ×ˢ {b} := by ext ⟨x, y⟩; simp
    have hμ₁_s : ∀ x : Bool, μ₁ {x} = 1 / 2 := by
      intro x
      rw [smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
    rw [Measure.real, hprod, Measure.prod_prod, hμ₁_s a, hμ₁_s b]
    norm_num
  have hint_prod : ∀ {F : Type} [NormedAddCommGroup F] (f : Bool × Bool → F), Integrable f μ :=
    fun _ ↦ Integrable.of_finite
  have hmemLp_prod : ∀ (f : Bool × Bool → E), MemLp f 2 μ := fun _ ↦ MemLp.of_discrete
  have hw_nonconst : w 1 (true, false) ≠ w 1 (false, false) := by
    intro h
    have h0 : (0 : E) = e0 := by
      have hl : w 1 (true, false) = 0 := by
        simp only [w, wInit, e0, sign, ↓reduceIte, one_smul]; module
      have hr : w 1 (false, false) = e0 := by
        simp only [w, wInit, e0, sign, Bool.false_eq_true, ↓reduceIte]; module
      rwa [hl, hr] at h
    have hc := congrArg (fun v : E ↦ v 0) h0
    simp [e0] at hc
  have hw_adapted : ∀ t < 2, AEStronglyMeasurable[ℱ t] (w t) μ := by
    intro t ht
    interval_cases t
    · exact aestronglyMeasurable_const
    · have hg : Measurable (fun b : Bool ↦ wInit - (1 / 2 : ℝ) • (wInit + sign b • e0)) :=
        Measurable.of_discrete
      have hmeas : Measurable[ℱ 1] (w 1) := by
        change Measurable[MeasurableSpace.comap Prod.fst inferInstance]
          ((fun b : Bool ↦ wInit - (1 / 2 : ℝ) • (wInit + sign b • e0)) ∘ Prod.fst)
        exact hg.comp (comap_measurable Prod.fst)
      exact hmeas.aestronglyMeasurable
  have hu : ∀ t < 2, IsCondUnbiasedStochGrad (ℱ t) μ gradL (w t) (gStoch t) := by
    intro t ht
    interval_cases t
    · rw [isCondUnbiasedStochGrad_iff]
      change μ[gStoch 0 | ⊥] =ᵐ[μ] fun ω ↦ w 0 ω
      rw [condExp_bot]
      have hint0 : ∫ ω, gStoch 0 ω ∂μ = wInit := by
        rw [integral_fintype (hint_prod _)]
        simp [Fintype.sum_prod_type, hμ_sing, gStoch, w, sign]
        module
      rw [hint0]
      exact Filter.EventuallyEq.rfl
    · rw [isCondUnbiasedStochGrad_iff]
      refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le 1) (hint_prod _)
        (fun s _ _ ↦ (hint_prod _).integrableOn) ?_ (hw_adapted 1 (by omega))).symm
      intro s hs _
      have hs' : ∃ t : Set Bool, Prod.fst ⁻¹' t = s := by
        rcases hs with ⟨t, _, ht⟩
        exact ⟨t, ht⟩
      rcases hs' with ⟨t, rfl⟩
      classical
      have hset : ∀ f : Bool × Bool → E,
          ∫ ω in Prod.fst ⁻¹' t, f ω ∂μ =
            ∑ b ∈ (Finset.univ.filter (· ∈ t)),
              (1 / 4 : ℝ) • (f (b, true) + f (b, false)) := by
        intro f
        rw [← integral_indicator (measurable_fst (MeasurableSet.of_discrete : MeasurableSet t))]
        rw [integral_fintype (hint_prod _), Fintype.sum_prod_type, Finset.sum_filter]
        simp only [Fintype.sum_bool, hμ_sing]
        by_cases h1 : true ∈ t <;> by_cases h2 : false ∈ t <;>
          simp [h1, h2, smul_add]
      rw [hset (w 1), hset (gStoch 1)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [gStoch, sign, ↓reduceIte, Bool.false_eq_true]
      module
  have hbv : ∀ t < 2, IsBoundedVarianceStochGrad μ gradL (w t) (gStoch t) 1 1 := by
    have hnorm_single : ∀ i : Fin 2, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      intro i
      rw [EuclideanSpace.norm_eq]
      fin_cases i <;> simp
    intro t ht
    refine ⟨zero_lt_one, ?_⟩
    rw [integral_fintype (hint_prod _)]
    interval_cases t
    · simp [Fintype.sum_prod_type, hμ_sing, gStoch, gradL, sign, e0, hnorm_single]
      norm_num
    · simp [Fintype.sum_prod_type, hμ_sing, gStoch, gradL, sign, e1, hnorm_single]
      norm_num
  refine ⟨hL, hw_nonconst, hu, hbv, ?_⟩
  have hconv := scaled_sgd_convergence_const_scale_det_init ℱ (T := 2) (η := 1 / 2) (a := 1)
    (σ := 1) (b := 1) (μ := μ) (w := w) (wInit := wInit) (gStoch := gStoch) (by omega)
    zero_lt_one (by norm_num) zero_lt_one rfl hL
    (fun t ht ↦ by
      interval_cases t <;> ext ω <;> simp [w, gStoch])
    hw_adapted (fun t _ ↦ hmemLp_prod _) hu hbv (by norm_num)
  simpa only [Nat.cast_ofNat] using hconv

end LemmaOneAndTheoremTwo

end Papers.arxiv_2509_03677
