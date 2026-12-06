module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo López-Rivera, "A uniform rate of
   convergence for the entropic potentials in the quadratic Euclidean setting",
   arXiv:2502.00084v3, https://arxiv.org/abs/2502.00084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.GagliardoNirenberg.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2502_00084.Preliminaries

import PaperLib.MeasureTheory.OptimalTransport.CaffarelliContraction
import PaperLib.MeasureTheory.OptimalTransport.EntropicContraction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2502_00084.CostRate
import Papers.arxiv_2502_00084.EnergyBounds

/-!
# Section 3: Uniform Convergence Rate for Entropic Potentials and Gradients

This module formalizes Section 3 of Pablo López-Rivera,
*"A uniform rate of convergence for the entropic potentials in the quadratic Euclidean setting"*
(`arXiv:2502.00084v3`), establishing uniform convergence rates on compact sets for entropic
potentials `φ ε` and their gradients `∇ (φ ε)` toward the Brenier potential `φ₀` and its
gradient `∇ φ₀` in the quadratic Euclidean setting.

## Main declarations

* `Papers.arxiv_2502_00084.chewiPooladian_upper_le_sqrt_div`: elementary algebraic bound showing
  that the entropic Hessian upper bound `(1 / 2) * (√(4α/β + ε²α²) - εα)` is at most `√(α/β)`.
* `Papers.arxiv_2502_00084.exists_ball_large_measure_and_bump`: constructs an open ball
  `Metric.ball 0 R` containing a prescribed compact set `K` with `μ.real (Metric.ball 0 R) > 4 / 5`
  together with a smooth compactly supported cutoff function `w` equal to `1` on `K` and
  supported inside `Metric.ball 0 R`.
* `Papers.arxiv_2502_00084.integral_norm_conditionalMean_sq_le`: conditional Jensen bound
  `∫ x, ‖∫ y, y ∂π_x‖ ^ 2 ∂μ ≤ ∫ y, ‖y‖ ^ 2 ∂ν` for conditional densities `p` of a coupling in
  `Π(μ, ν)`.
* `Papers.arxiv_2502_00084.exists_correction_point`: uniform-in-`ε` selection of a point
  `xStar ∈ Metric.ball 0 R` where both `‖∇ (φ ε) xStar - ∇ φ₀ xStar‖ < M` and
  `|φ ε xStar - φ₀ xStar| < M` for entropic potential pairs `(φ ε, ψ ε)` (Lemma 3.2).
* `Papers.arxiv_2502_00084.exists_uniform_gradient_and_potential_rate`: existence of
  normalized smooth Brenier and entropic potentials satisfying both uniform convergence rates on
  any compact set under Assumptions (A1)–(A2) via Caffarelli's contraction theorem (Theorem 2.2)
  and the Chewi–Pooladian theorem (Theorem 2.3), strictly generalizing the source by omitting
  Assumption (A3) and connectedness.
* `Papers.arxiv_2502_00084.main_theorem_gradients`: Theorem 1.2 (`thm:main_theorem_gradients`),
  establishing `‖∇ (φ ε) x - ∇ φ₀ x‖ ≤ C_grad * ε ^ (1 / (d + 4))` uniformly on compact sets for
  any smooth-gradient Brenier potential `φ₀` and continuous entropic potentials `(φ ε, ψ ε)` under
  Assumptions (A1)–(A2).
* `Papers.arxiv_2502_00084.uniform_potential_rate_of_gradient_rate_and_l2_bound` and
  `Papers.arxiv_2502_00084.main_theorem_potentials`: Theorem 1.3 (`thm:main_theorem_potentials`),
  establishing `|φ ε x - φ₀ x| ≤ C_pot * (ε ^ (1 / (d + 4)) + ε)` uniformly on compact sets for
  mean-zero normalized potentials under Assumptions (A1)–(A2).

## Source correspondence

* `main.tex` Section 3 (`\label{sec:section3}`):
  * Theorem 3.1 (`\label{thm:gn_inequality}`, $(L^\infty, L^2, L^\infty)$ specialization Eq. (20)):
    `MeasureTheory.norm_gradient_le_gnInfGradConst_mul`.
  * Equation before `\label{lem:correction}`:
    `Papers.arxiv_2502_00084.chewiPooladian_upper_le_sqrt_div`.
  * Cutoff construction in Step 1 of `\label{thm:main_theorem_gradients}`:
    `Papers.arxiv_2502_00084.exists_ball_large_measure_and_bump`.
  * Conditional Jensen estimate in `\label{lem:correction}`:
    `Papers.arxiv_2502_00084.integral_norm_conditionalMean_sq_le`.
  * Lemma 3.2 (`\label{lem:correction}`):
    `Papers.arxiv_2502_00084.exists_correction_point`.
  * Theorem 1.2 (`\label{thm:main_theorem_gradients}`):
    `Papers.arxiv_2502_00084.exists_uniform_gradient_and_potential_rate`,
    `Papers.arxiv_2502_00084.main_theorem_gradients`.
  * Theorem 1.3 (`\label{thm:main_theorem_potentials}`):
    `Papers.arxiv_2502_00084.uniform_potential_rate_of_gradient_rate_and_l2_bound`,
    `Papers.arxiv_2502_00084.main_theorem_potentials`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_00084

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

private lemma gradient_sub_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (f - g) x = ∇ f x - ∇ g x := by
  simp [gradient, fderiv_sub hf hg]

private lemma continuous_gradient_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (∇ f) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have heq : ∇ f = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f := by ext x; simp [gradient]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (h1.continuous_fderiv one_ne_zero)

private lemma sq_le_two_mul_sq_add_two_mul_sq {a b c : ℝ} (ha : 0 ≤ a) (h : a ≤ b + c) :
    a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2 := by
  have h1 : a ^ 2 ≤ (b + c) ^ 2 := sq_le_sq' (by linarith) h
  nlinarith [sq_nonneg (b - c)]

private lemma norm_smulRight_le_mul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : E →L[ℝ] ℝ) (v : F) :
    ‖c.smulRight v‖ ≤ ‖c‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  have hcx : |c x| ≤ ‖c‖ * ‖x‖ := (Real.norm_eq_abs _).symm.trans_le (c.le_opNorm x)
  calc |c x| * ‖v‖ ≤ (‖c‖ * ‖x‖) * ‖v‖ := mul_le_mul_of_nonneg_right hcx (norm_nonneg v)
    _ = ‖c‖ * ‖v‖ * ‖x‖ := by ring

private lemma integral_finset_sum_apply {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure α) (s : Finset ι)
    (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun y ↦ ∑ i ∈ s, f i y) μ ∧
      ∫ y, ∑ i ∈ s, f i y ∂μ = ∑ i ∈ s, ∫ y, f i y ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    obtain ⟨h_int_s, h_eq_s⟩ := ih hf.2
    simp_rw [Finset.sum_insert ha]
    exact ⟨hf.1.add h_int_s, by rw [integral_add hf.1 h_int_s, h_eq_s]⟩

private lemma dist_le_two_mul_of_mem_closedBall {E : Type*} [SeminormedAddCommGroup E] {R : ℝ}
    {x y : E} (hx : x ∈ Metric.closedBall (0 : E) R) (hy : y ∈ Metric.closedBall (0 : E) R) :
    ‖x - y‖ ≤ 2 * R := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  linarith [norm_sub_le x y]

/-! ### 1. Algebraic Hessian comparison and smooth cutoff localization -/

/-- For positive parameters `α, β, ε > 0`, the entropic Hessian upper bound
`(1 / 2) * (√(4 * α / β + ε ^ 2 * α ^ 2) - ε * α)` is dominated by the unregularized
Caffarelli bound `√(α / β)`. -/
theorem chewiPooladian_upper_le_sqrt_div {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    (1 / 2 : ℝ) * (Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) - ε * α) ≤ Real.sqrt (α / β) := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt (α / β) := Real.sqrt_nonneg _
  suffices h : Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) ≤ 2 * Real.sqrt (α / β) + ε * α by linarith
  rw [Real.sqrt_le_left (by positivity)]
  have hsq : Real.sqrt (α / β) ^ 2 = α / β := Real.sq_sqrt (div_nonneg hα.le hβ.le)
  have hmul_div : 4 * (α / β) = 4 * α / β := by ring
  nlinarith [mul_nonneg (mul_nonneg hε.le hα.le) hsqrt_nonneg]

/-- Given a Borel probability measure `μ` on a finite-dimensional real inner product space `E` and
any compact subset `K : Set E`, there exist a radius `R > 0` and a smooth compactly supported
cutoff function `w : E → ℝ` such that `K ⊆ Metric.ball 0 R`, `4 / 5 < μ.real (Metric.ball 0 R)`,
`0 ≤ w x ≤ 1` everywhere, `w x = 1` on `K`, and `Function.support w ⊆ Metric.ball 0 R`. -/
theorem exists_ball_large_measure_and_bump
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {K : Set E} (hK : IsCompact K) :
    ∃ (R : ℝ) (w : E → ℝ),
      0 < R ∧ K ⊆ Metric.ball 0 R ∧ (4 / 5 : ℝ) < μ.real (Metric.ball 0 R) ∧
        ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ x ∈ K, w x = 1) ∧
        Function.support w ⊆ Metric.ball 0 R := by
  obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R₀ : ℝ := max r₀ 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right r₀ 1)
  have hK_sub_R₀ : K ⊆ Metric.closedBall (0 : E) R₀ :=
    hr₀.trans (Metric.closedBall_subset_closedBall (le_max_left r₀ 1))
  have hmono : Monotone (fun n : ℕ ↦ Metric.ball (0 : E) (n : ℝ)) :=
    fun _ _ hmn ↦ Metric.ball_subset_ball (Nat.cast_le.mpr hmn)
  have hunion : (⋃ n : ℕ, Metric.ball (0 : E) (n : ℝ)) = Set.univ := by
    ext x; simp only [mem_iUnion, Metric.mem_ball, dist_zero_right, mem_univ, iff_true]
    exact exists_nat_gt ‖x‖
  have htend_real :
      Tendsto (fun n : ℕ ↦ μ.real (Metric.ball (0 : E) (n : ℝ))) atTop (𝓝 (μ.real Set.univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ Set.univ)).comp
      (hunion ▸ tendsto_measure_iUnion_atTop hmono)
  rw [probReal_univ] at htend_real
  obtain ⟨N, hN⟩ := ((tendsto_order.1 htend_real).1 (4 / 5 : ℝ) (by norm_num)).exists
  let rIn : ℝ := max R₀ (N : ℝ) + 1
  let rOut : ℝ := rIn + 1
  let χ : ContDiffBump (0 : E) := ⟨rIn, rOut, by positivity, lt_add_one rIn⟩
  have hsub_in : K ⊆ Metric.closedBall (0 : E) χ.rIn :=
    hK_sub_R₀.trans (Metric.closedBall_subset_closedBall (ε₁ := R₀) (ε₂ := χ.rIn)
      (by change R₀ ≤ max R₀ (N : ℝ) + 1; linarith [le_max_left R₀ (N : ℝ)]))
  refine ⟨rOut, χ, χ.rOut_pos,
    hK_sub_R₀.trans (Metric.closedBall_subset_ball
      (by change R₀ < (max R₀ (N : ℝ) + 1) + 1; linarith [le_max_left R₀ (N : ℝ)])),
    hN.trans_le (measureReal_mono (Metric.ball_subset_ball
      (by change (N : ℝ) ≤ (max R₀ (N : ℝ) + 1) + 1; linarith [le_max_right R₀ (N : ℝ)]))),
    χ.contDiff (n := ⊤), χ.hasCompactSupport, fun _ ↦ ⟨χ.nonneg, χ.le_one⟩,
    fun _ hx ↦ χ.one_of_mem_closedBall (hsub_in hx), χ.support_eq.subset⟩

/-! ### 2. Conditional Jensen inequality and uniform correction point selection -/

private lemma integrable_and_integral_withDensity_ofReal_nonneg
    {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {ρ g : α → ℝ} (hρ_meas : Measurable ρ) (hρ_nn : ∀ y, 0 ≤ ρ y)
    (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y) :
    (Integrable g (ν.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) ↔
      Integrable (fun y ↦ ρ y * g y) ν) ∧
    ∫ y, g y ∂(ν.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) = ∫ y, ρ y * g y ∂ν := by
  let d : α → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ρ y)
  have hd_meas : Measurable d := ENNReal.measurable_ofReal.comp hρ_meas
  have hρg_nn : ∀ y, 0 ≤ ρ y * g y := fun y ↦ mul_nonneg (hρ_nn y) (hg_nn y)
  have hlint : ∫⁻ y, ENNReal.ofReal (g y) ∂(ν.withDensity d) =
      ∫⁻ y, ENNReal.ofReal (ρ y * g y) ∂ν := by
    change ∫⁻ y, (ENNReal.ofReal ∘ g) y ∂(ν.withDensity d) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀ hd_meas.aemeasurable
      (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable]
    exact lintegral_congr fun y ↦ (ENNReal.ofReal_mul (hρ_nn y)).symm
  refine ⟨⟨fun hg ↦ ⟨(hρ_meas.mul hg_meas).aestronglyMeasurable, ?_⟩,
      fun hρg ↦ ⟨hg_meas.aestronglyMeasurable, ?_⟩⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hρg_nn), ← hlint,
      ← hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nn)]
    exact hg.2
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nn), hlint,
      ← hasFiniteIntegral_iff_ofReal (Eventually.of_forall hρg_nn)]
    exact hρg.2
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn)
          hg_meas.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hρg_nn)
        (hρ_meas.mul hg_meas).aestronglyMeasurable, hlint]

private lemma isProbabilityMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {ρ : α → ℝ} (hρ_nn : ∀ y, 0 ≤ ρ y) (hρ_int1 : ∫ y, ρ y ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (ρ y)) := by
  have hρ_int : Integrable ρ ν := by
    by_contra hnot; have h0 := integral_undef hnot; rw [hρ_int1] at h0; norm_num at h0
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nn),
    hρ_int1, ENNReal.ofReal_one]

private lemma integrable_norm_of_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (π : Measure E) [IsFiniteMeasure π]
    (hsq : Integrable (fun y : E ↦ ‖y‖ ^ 2) π) :
    Integrable (fun y : E ↦ ‖y‖) π := by
  refine Integrable.mono' (hsq.add (integrable_const (1 : ℝ)))
    continuous_norm.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]
  nlinarith [sq_nonneg (‖y‖ - 1)]

private lemma aestronglyMeasurable_conditionalMean
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure ν]
    {p : E × E → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x y, 0 ≤ p (x, y))
    (hp_int_y : ∀ x, ∫ y, p (x, y) ∂ν = 1)
    (hfiber_ae : ∀ᵐ x ∂μ, Integrable (fun y ↦ p (x, y) * ‖y‖ ^ 2) ν) :
    AEStronglyMeasurable
      (fun x ↦ ∫ y, y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (p (x, y)))) μ := by
  let b := stdOrthonormalBasis ℝ E
  let fpos : Fin (Module.finrank ℝ E) → E → ℝ := fun i y ↦ max (b.repr y i) 0
  let fneg : Fin (Module.finrank ℝ E) → E → ℝ := fun i y ↦ max (-b.repr y i) 0
  have hcoord_cont : ∀ i, Continuous (fun y : E ↦ b.repr y i) := fun i ↦ by
    simpa [b.repr_apply_apply] using
      (continuous_const.inner continuous_id : Continuous fun y : E ↦ ⟪b i, y⟫_ℝ)
  have hfpos_meas : ∀ i, Measurable (fpos i) := fun i ↦
    (hcoord_cont i).measurable.max measurable_const
  have hfneg_meas : ∀ i, Measurable (fneg i) := fun i ↦
    (hcoord_cont i).measurable.neg.max measurable_const
  let rhs : E → E := fun x ↦
    ∑ i, ((∫ y, p (x, y) * fpos i y ∂ν) - (∫ y, p (x, y) * fneg i y ∂ν)) • b i
  have hrhs_meas : StronglyMeasurable rhs := by
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have h1 : StronglyMeasurable (fun x ↦ ∫ y, p (x, y) * fpos i y ∂ν) :=
      (hp_meas.mul ((hfpos_meas i).comp measurable_snd)).stronglyMeasurable.integral_prod_right
    have h2 : StronglyMeasurable (fun x ↦ ∫ y, p (x, y) * fneg i y ∂ν) :=
      (hp_meas.mul ((hfneg_meas i).comp measurable_snd)).stronglyMeasurable.integral_prod_right
    exact (h1.sub h2).smul_const (b i)
  refine hrhs_meas.aestronglyMeasurable.congr ?_
  filter_upwards [hfiber_ae] with x hx_sq
  let πx : Measure E := ν.withDensity fun y ↦ ENNReal.ofReal (p (x, y))
  have hpx_meas : Measurable (fun y ↦ p (x, y)) := hp_meas.comp measurable_prodMk_left
  have hπx_prob : IsProbabilityMeasure πx :=
    isProbabilityMeasure_withDensity_ofReal ν (hp_nonneg x) (hp_int_y x)
  have hnorm_sq_int : Integrable (fun y : E ↦ ‖y‖ ^ 2) πx :=
    ((integrable_and_integral_withDensity_ofReal_nonneg ν hpx_meas (hp_nonneg x)
      (continuous_norm.pow 2).measurable (fun y ↦ sq_nonneg ‖y‖)).1).2 hx_sq
  have hnorm_int : Integrable (fun y : E ↦ ‖y‖) πx :=
    integrable_norm_of_integrable_norm_sq πx hnorm_sq_int
  have hcoord_le : ∀ i (y : E), |b.repr y i| ≤ ‖y‖ := fun i y ↦ by
    rw [b.repr_apply_apply]
    simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) y
  have hfpos_int : ∀ i, Integrable (fpos i) πx := fun i ↦
    Integrable.mono' hnorm_int (hfpos_meas i).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hcoord_le i y)) (norm_nonneg y))
  have hfneg_int : ∀ i, Integrable (fneg i) πx := fun i ↦
    Integrable.mono' hnorm_int (hfneg_meas i).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le ((neg_le_abs _).trans (hcoord_le i y)) (norm_nonneg y))
  have hcomp_int : ∀ i, Integrable (fun y : E ↦ b.repr y i • b i) πx := fun i ↦ by
    have heq : (fun y : E ↦ b.repr y i • b i) = fun y ↦ (fpos i y - fneg i y) • b i := by
      ext y; dsimp [fpos, fneg]; congr 1; exact (max_zero_sub_max_neg_zero_eq_self _).symm
    rw [heq]; exact ((hfpos_int i).sub (hfneg_int i)).smul_const (b i)
  have hid_eq : (fun y : E ↦ y) = fun y ↦ ∑ i, b.repr y i • b i := by
    ext y; exact (b.sum_repr y).symm
  dsimp [rhs]
  rw [hid_eq, (integral_finset_sum_apply πx Finset.univ (fun i y ↦ b.repr y i • b i)
    (fun i _ ↦ hcomp_int i)).2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_const]; congr 1
  have hsplit : (fun y ↦ b.repr y i) = fun y ↦ fpos i y - fneg i y := by
    ext y; dsimp [fpos, fneg]; exact (max_zero_sub_max_neg_zero_eq_self _).symm
  rw [hsplit, integral_sub (hfpos_int i) (hfneg_int i),
    (integrable_and_integral_withDensity_ofReal_nonneg ν hpx_meas (hp_nonneg x)
      (hfpos_meas i) (fun _ ↦ le_max_right _ _)).2,
    (integrable_and_integral_withDensity_ofReal_nonneg ν hpx_meas (hp_nonneg x)
      (hfneg_meas i) (fun _ ↦ le_max_right _ _)).2]

/-- **Conditional Jensen bound for second moments**: if `p : E × E → ℝ` is a nonneg measurable
density with respect to `μ.prod ν` whose fiberwise conditional densities
`π_x = ν.withDensity (fun y ↦ ENNReal.ofReal (p (x, y)))` are probability measures and whose
second marginal is `ν`, then the `L^2(μ)` norm squared of the conditional barycenter
`x ↦ ∫ y, y ∂π_x` is bounded above by `∫ y, ‖y‖ ^ 2 ∂ν`. -/
theorem integral_norm_conditionalMean_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : E × E → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x y, 0 ≤ p (x, y))
    (hp_int_y : ∀ x, ∫ y, p (x, y) ∂ν = 1) (hp_int_x : ∀ y, ∫ x, p (x, y) ∂μ = 1)
    (hν_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν)
    (hp_prod_sq : Integrable (fun z : E × E ↦ p z * ‖z.2‖ ^ 2) (μ.prod ν)) :
    ∫ x, ‖∫ y, y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (p (x, y)))‖ ^ 2 ∂μ ≤
      ∫ y, ‖y‖ ^ 2 ∂ν := by
  have hfiber_ae : ∀ᵐ x ∂μ, Integrable (fun y ↦ p (x, y) * ‖y‖ ^ 2) ν :=
    hp_prod_sq.prod_right_ae
  have hpt_ae : ∀ᵐ x ∂μ,
      ‖∫ y, y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (p (x, y)))‖ ^ 2 ≤
        ∫ y, p (x, y) * ‖y‖ ^ 2 ∂ν := by
    filter_upwards [hfiber_ae] with x hx_sq
    let πx : Measure E := ν.withDensity fun y ↦ ENNReal.ofReal (p (x, y))
    have hpx_meas : Measurable (fun y ↦ p (x, y)) := hp_meas.comp measurable_prodMk_left
    have hπx_prob : IsProbabilityMeasure πx :=
      isProbabilityMeasure_withDensity_ofReal ν (hp_nonneg x) (hp_int_y x)
    have hnorm_sq_int : Integrable (fun y : E ↦ ‖y‖ ^ 2) πx :=
      ((integrable_and_integral_withDensity_ofReal_nonneg ν hpx_meas (hp_nonneg x)
        (continuous_norm.pow 2).measurable (fun y ↦ sq_nonneg ‖y‖)).1).2 hx_sq
    have hnorm_int : Integrable (fun y : E ↦ ‖y‖) πx :=
      integrable_norm_of_integrable_norm_sq πx hnorm_sq_int
    have hmean_sq_le : ‖∫ y, y ∂πx‖ ^ 2 ≤ (∫ y, ‖y‖ ∂πx) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (∫ y, y ∂πx),
        integral_nonneg (μ := πx) (f := fun y : E ↦ ‖y‖) (fun y ↦ norm_nonneg y)])
        (norm_integral_le_integral_norm _)
    set m : ℝ := ∫ y, ‖y‖ ∂πx
    dsimp [m] at hmean_sq_le
    have hvar_nonneg : 0 ≤ ∫ y, ((‖y‖ ^ 2 - 2 * m * ‖y‖) + m ^ 2) ∂πx :=
      integral_nonneg fun y ↦ by
        have hsq : (‖y‖ ^ 2 - 2 * m * ‖y‖) + m ^ 2 = (‖y‖ - m) ^ 2 := by ring
        rw [hsq]; exact sq_nonneg _
    rw [integral_add (f := fun y : E ↦ ‖y‖ ^ 2 - 2 * m * ‖y‖) (g := fun _ : E ↦ m ^ 2)
        (hnorm_sq_int.sub (hnorm_int.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub (f := fun y : E ↦ ‖y‖ ^ 2) (g := fun y : E ↦ 2 * m * ‖y‖)
        hnorm_sq_int (hnorm_int.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hvar_nonneg
    have hsq_int_eq : ∫ y, ‖y‖ ^ 2 ∂πx = ∫ y, p (x, y) * ‖y‖ ^ 2 ∂ν :=
      (integrable_and_integral_withDensity_ofReal_nonneg ν hpx_meas (hp_nonneg x)
        (continuous_norm.pow 2).measurable (fun y ↦ sq_nonneg ‖y‖)).2
    linarith
  have h_inner_int : Integrable (fun x ↦ ∫ y, p (x, y) * ‖y‖ ^ 2 ∂ν) μ :=
    hp_prod_sq.integral_prod_left
  have h_lhs_int : Integrable
      (fun x ↦ ‖∫ y, y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (p (x, y)))‖ ^ 2) μ :=
    Integrable.mono' h_inner_int
      ((continuous_norm.pow 2).comp_aestronglyMeasurable
        (aestronglyMeasurable_conditionalMean μ ν hp_meas hp_nonneg hp_int_y hfiber_ae))
      (by filter_upwards [hpt_ae] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hx)
  have h_fubini : ∫ x, (∫ y, p (x, y) * ‖y‖ ^ 2 ∂ν) ∂μ = ∫ y, ‖y‖ ^ 2 ∂ν := by
    calc ∫ x, (∫ y, p (x, y) * ‖y‖ ^ 2 ∂ν) ∂μ
        = ∫ z, p z * ‖z.2‖ ^ 2 ∂(μ.prod ν) := (integral_prod _ hp_prod_sq).symm
      _ = ∫ z, p z.swap * ‖z.swap.2‖ ^ 2 ∂(ν.prod μ) := (integral_prod_swap _).symm
      _ = ∫ y, (∫ x, p (x, y) * ‖y‖ ^ 2 ∂μ) ∂ν := integral_prod _ hp_prod_sq.swap
      _ = ∫ y, ‖y‖ ^ 2 ∂ν := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [integral_mul_const, hp_int_x y, one_mul]
  exact ((integral_mono_ae h_lhs_int h_inner_int hpt_ae).trans_eq h_fubini).trans
    (integral_mono hν_sq hν_sq fun _ ↦ le_rfl)

/-- **Uniform-in-$\varepsilon$ correction point on a large-measure ball.** Under
`SatisfiesAssumptionA2 μ cP`, finite second moment of $\nu$, the Brenier pushforward identity
$\nabla\varphi_{0\#}\mu = \nu$, and entropic potential pairs
$(\varphi_\varepsilon, \psi_\varepsilon)$ solving the Schrödinger system, there exists a constant
$M > 0$ independent of $\varepsilon > 0$ such that every $\varepsilon > 0$ admits
$x^*_\varepsilon \in \mathrm{B}(0, R)$ satisfying both
$\|\nabla \varphi_\varepsilon(x^*_\varepsilon) - \nabla \varphi_0(x^*_\varepsilon)\| < M$ and
$|\varphi_\varepsilon(x^*_\varepsilon) - \varphi_0(x^*_\varepsilon)| < M$. -/
theorem exists_correction_point
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E)
    {cP R : ℝ} (hA2 : SatisfiesAssumptionA2 μ cP) (hR : 0 < R)
    (hμ_ball : (4 / 5 : ℝ) < μ.real (Metric.ball 0 R))
    {φ₀ : E → ℝ} (hφ₀_cd : ContDiff ℝ ∞ φ₀) (hφ₀_int : Integrable φ₀ μ)
    (hφ₀_mean : ∫ x, φ₀ x ∂μ = 0) (hφ₀_push : Measure.map (∇ φ₀) μ = ν)
    (hν_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν)
    {φ ψ : ℝ → E → ℝ} (hφ_cd : ∀ ε > 0, ContDiff ℝ ∞ (φ ε))
    (hφ_int : ∀ ε > 0, Integrable (φ ε) μ) (hφ_mean : ∀ ε > 0, ∫ x, φ ε x ∂μ = 0)
    (hφ_mem : ∀ ε > 0, MemLp (φ ε - φ₀) 2 μ)
    (hφ_grad_mem : ∀ ε > 0, MemLp (∇ (φ ε - φ₀)) 2 μ)
    (hφ_pair : ∀ ε > 0, IsEntropicPotentialPair ε μ ν (φ ε) (ψ ε))
    (hφ_schr : ∀ ε > 0, IsSchroedingerPotentialSystem ε μ ν (φ ε) (ψ ε)) :
    ∃ M > 0, ∀ ε > 0, ∃ xStar ∈ Metric.ball 0 R,
      ‖∇ (φ ε) xStar - ∇ φ₀ xStar‖ < M ∧ |φ ε xStar - φ₀ xStar| < M := by
  have hcP : 0 < cP := ((satisfiesAssumptionA2_iff μ cP).mp hA2).1
  set K₂ : ℝ := ∫ y : E, ‖y‖ ^ 2 ∂ν
  have hK₂_nonneg : 0 ≤ K₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hgrad₀_cont : Continuous (∇ φ₀) := continuous_gradient_of_contDiff hφ₀_cd
  have hgrad₀_sq_int : Integrable (fun x : E ↦ ‖∇ φ₀ x‖ ^ 2) μ :=
    (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      hgrad₀_cont.measurable.aemeasurable).mp (hφ₀_push.symm ▸ hν_sq)
  have hgrad₀_sq_eq : ∫ x, ‖∇ φ₀ x‖ ^ 2 ∂μ = K₂ := by
    have hmap := integral_map (μ := μ) (φ := ∇ φ₀) hgrad₀_cont.measurable.aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable
    rw [hφ₀_push] at hmap; exact hmap.symm
  let M : ℝ := Real.sqrt (20 * K₂ + 1) + Real.sqrt (20 * cP * K₂ + 1) + R + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound1 : 4 * K₂ < (1 / 5 : ℝ) * M ^ 2 := by
    have h1 : Real.sqrt (20 * K₂ + 1) < M := by
      dsimp [M]; linarith [Real.sqrt_nonneg (20 * cP * K₂ + 1)]
    have hsq : Real.sqrt (20 * K₂ + 1) ^ 2 = 20 * K₂ + 1 := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (20 * K₂ + 1)]
  have hM_bound2 : cP * (4 * K₂) < (1 / 5 : ℝ) * M ^ 2 := by
    have h1 : Real.sqrt (20 * cP * K₂ + 1) < M := by
      dsimp [M]; linarith [Real.sqrt_nonneg (20 * K₂ + 1)]
    have hsq : Real.sqrt (20 * cP * K₂ + 1) ^ 2 = 20 * cP * K₂ + 1 := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (20 * cP * K₂ + 1)]
  refine ⟨M, hM_pos, fun ε hε ↦ ?_⟩
  obtain ⟨_, _, _, hφ_meas, hψ_meas, _, _, hπ_coup⟩ :=
    (isEntropicPotentialPair_iff ε μ ν (φ ε) (ψ ε)).mp (hφ_pair ε hε)
  obtain ⟨hschr_x, hschr_y, hbary⟩ :=
    (isSchroedingerPotentialSystem_iff ε μ ν (φ ε) (ψ ε)).mp (hφ_schr ε hε)
  have hp_meas : Measurable (entropicGibbsDensity ε (φ ε) (ψ ε)) :=
    measurable_entropicGibbsDensity ε hφ_meas hψ_meas
  have hp_prod_sq :
      Integrable (fun z : E × E ↦ entropicGibbsDensity ε (φ ε) (ψ ε) z * ‖z.2‖ ^ 2) (μ.prod ν) := by
    have hπ_snd_sq : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2)
        ((μ.prod ν).withDensity (ENNReal.ofReal ∘ entropicGibbsDensity ε (φ ε) (ψ ε))) := by
      have hmap : Measure.map Prod.snd
          ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (entropicGibbsDensity ε (φ ε) (ψ ε) z)) =
          ν := hπ_coup.snd_eq
      rw [← hmap] at hν_sq
      exact hν_sq.comp_aemeasurable measurable_snd.aemeasurable
    rw [integrable_withDensity_iff_integrable_smul'
      (ENNReal.measurable_ofReal.comp hp_meas)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hπ_snd_sq
    exact hπ_snd_sq.congr (ae_of_all _ fun z ↦ by
      simp only [Function.comp_apply, smul_eq_mul,
        ENNReal.toReal_ofReal (entropicGibbsDensity_pos ε (φ ε) (ψ ε) z).le])
  have hφ_grad_sq_le : ∫ x, ‖∇ (φ ε) x‖ ^ 2 ∂μ ≤ K₂ := by
    have hj := integral_norm_conditionalMean_sq_le μ ν hp_meas
      (fun x y ↦ (entropicGibbsDensity_pos ε (φ ε) (ψ ε) (x, y)).le)
      hschr_x hschr_y hν_sq hp_prod_sq
    simpa only [← hbary] using hj
  have hd_diff_sub : ∀ x : E, ∇ (φ ε - φ₀) x = ∇ (φ ε) x - ∇ φ₀ x := fun x ↦
    gradient_sub_apply ((hφ_cd ε hε).differentiable (by norm_num)).differentiableAt
      (hφ₀_cd.differentiable (by norm_num)).differentiableAt
  have hgrad_diff_sq_int : Integrable (fun x : E ↦ ‖∇ (φ ε) x - ∇ φ₀ x‖ ^ 2) μ := by
    simpa only [hd_diff_sub] using ((hφ_grad_mem ε hε).norm).integrable_sq
  have hgradε_sq_int : Integrable (fun x : E ↦ ‖∇ (φ ε) x‖ ^ 2) μ := by
    refine Integrable.mono' ((hgrad_diff_sq_int.const_mul 2).add (hgrad₀_sq_int.const_mul 2))
      ((continuous_norm.pow 2).comp_aestronglyMeasurable
        (continuous_gradient_of_contDiff (hφ_cd ε hε)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖∇ (φ ε) x‖))]
    exact sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _)
      (by simpa using norm_add_le (∇ (φ ε) x - ∇ φ₀ x) (∇ φ₀ x))
  have hgrad_diff_l2 : ∫ x, ‖∇ (φ ε) x - ∇ φ₀ x‖ ^ 2 ∂μ ≤ 4 * K₂ := by
    calc ∫ x, ‖∇ (φ ε) x - ∇ φ₀ x‖ ^ 2 ∂μ
        ≤ ∫ x, (2 * ‖∇ (φ ε) x‖ ^ 2 + 2 * ‖∇ φ₀ x‖ ^ 2) ∂μ :=
          integral_mono hgrad_diff_sq_int
            ((hgradε_sq_int.const_mul 2).add (hgrad₀_sq_int.const_mul 2))
            (fun x ↦ sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) (norm_sub_le _ _))
      _ = 2 * (∫ x, ‖∇ (φ ε) x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖∇ φ₀ x‖ ^ 2 ∂μ) := by
          rw [integral_add (hgradε_sq_int.const_mul 2) (hgrad₀_sq_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * K₂ + 2 * K₂ := by linarith [hφ_grad_sq_le, hgrad₀_sq_eq]
      _ = 4 * K₂ := by ring
  have hd_mean : ∫ x, (φ ε - φ₀) x ∂μ = 0 := by
    change ∫ x, (φ ε x - φ₀ x) ∂μ = 0
    rw [integral_sub (hφ_int ε hε) hφ₀_int, hφ_mean ε hε, hφ₀_mean, sub_zero]
  have hpot_l2 : ∫ x, (φ ε x - φ₀ x) ^ 2 ∂μ ≤ cP * (4 * K₂) := by
    have hgrad_mem_norm : MemLp (fun x ↦ ‖∇ (φ ε - φ₀) x‖) 2 μ := (hφ_grad_mem ε hε).norm
    have hp := hA2.integral_sq_le_of_integral_eq_zero ((hφ_cd ε hε).sub hφ₀_cd)
      (hφ_mem ε hε) hgrad_mem_norm hd_mean
    have heq : (fun x : E ↦ ‖∇ (fun z ↦ φ ε z - φ₀ z) x‖ ^ 2) =
        fun x : E ↦ ‖∇ (φ ε) x - ∇ φ₀ x‖ ^ 2 := funext fun x ↦ by
      change ‖∇ (φ ε - φ₀) x‖ ^ 2 = _
      rw [hd_diff_sub x]
    rw [heq] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left hgrad_diff_l2 hcP.le)
  let A₁ : Set E := {x : E | M ^ 2 ≤ ‖∇ (φ ε) x - ∇ φ₀ x‖ ^ 2}
  let A₂ : Set E := {x : E | M ^ 2 ≤ (φ ε x - φ₀ x) ^ 2}
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
  have hA₁_lt : μ.real A₁ < 1 / 5 := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hgrad_diff_sq_int (M ^ 2)
    nlinarith
  have hA₂_lt : μ.real A₂ < 1 / 5 := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ((hφ_mem ε hε).integrable_sq) (M ^ 2)
    dsimp [A₂] at hmarkov ⊢; nlinarith
  by_contra! hnone
  have hsub : Metric.ball (0 : E) R ⊆ A₁ ∪ A₂ := fun x hx ↦ by
    by_cases h1 : M ≤ ‖∇ (φ ε) x - ∇ φ₀ x‖
    · left; exact sq_le_sq' (by linarith) h1
    · right; push Not at h1
      have hsq : M ^ 2 ≤ |φ ε x - φ₀ x| ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (φ ε x - φ₀ x)]) (hnone x hx h1)
      rwa [sq_abs] at hsq
  have hmeas_le := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le A₁ A₂)
  linarith

/-! ### 3. Main synthesis theorems for gradients and potentials -/

private lemma norm_iteratedFDeriv_two_mul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d w : E → ℝ} (hd : ContDiff ℝ 2 d) (hw : ContDiff ℝ 2 w) (y : E) :
    ‖iteratedFDeriv ℝ 2 (fun z ↦ d z * w z) y‖ ≤
      ‖d y‖ * ‖iteratedFDeriv ℝ 2 w y‖ +
        2 * ‖fderiv ℝ d y‖ * ‖fderiv ℝ w y‖ +
        ‖w y‖ * ‖iteratedFDeriv ℝ 2 d y‖ := by
  have hd1 : Differentiable ℝ d := hd.differentiable (by norm_num)
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hfd_diff : Differentiable ℝ (fderiv ℝ d) :=
    (hd.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
  have hfw_diff : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
  have hf1 : fderiv ℝ (fun z ↦ d z * w z) = fun z ↦ d z • fderiv ℝ w z + w z • fderiv ℝ d z :=
    funext fun z ↦ fderiv_mul (hd1 z) (hw1 z)
  have h0 : ‖iteratedFDeriv ℝ 2 (fun z ↦ d z * w z) y‖ =
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ d z * w z)) y‖ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ (fun z ↦ d z * w z)), norm_iteratedFDeriv_fderiv]
  have hsum : fderiv ℝ (fun z ↦ d z • fderiv ℝ w z + w z • fderiv ℝ d z) y =
      fderiv ℝ (fun z ↦ d z • fderiv ℝ w z) y + fderiv ℝ (fun z ↦ w z • fderiv ℝ d z) y :=
    fderiv_add ((hd1 y).smul (hfw_diff y)) ((hw1 y).smul (hfd_diff y))
  have ht1 : fderiv ℝ (fun z ↦ d z • fderiv ℝ w z) y =
      d y • fderiv ℝ (fderiv ℝ w) y + (fderiv ℝ d y).smulRight (fderiv ℝ w y) :=
    fderiv_smul (hd1 y) (hfw_diff y)
  have ht2 : fderiv ℝ (fun z ↦ w z • fderiv ℝ d z) y =
      w y • fderiv ℝ (fderiv ℝ d) y + (fderiv ℝ w y).smulRight (fderiv ℝ d y) :=
    fderiv_smul (hw1 y) (hfd_diff y)
  rw [h0, hf1, hsum, ht1, ht2]
  have hnorm_d2w : ‖fderiv ℝ (fderiv ℝ w) y‖ = ‖iteratedFDeriv ℝ 2 w y‖ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ w), norm_iteratedFDeriv_fderiv]
  have hnorm_d2d : ‖fderiv ℝ (fderiv ℝ d) y‖ = ‖iteratedFDeriv ℝ 2 d y‖ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ d), norm_iteratedFDeriv_fderiv]
  calc ‖(d y • fderiv ℝ (fderiv ℝ w) y + (fderiv ℝ d y).smulRight (fderiv ℝ w y)) +
          (w y • fderiv ℝ (fderiv ℝ d) y + (fderiv ℝ w y).smulRight (fderiv ℝ d y))‖
      ≤ (‖d y • fderiv ℝ (fderiv ℝ w) y‖ + ‖(fderiv ℝ d y).smulRight (fderiv ℝ w y)‖) +
          (‖w y • fderiv ℝ (fderiv ℝ d) y‖ + ‖(fderiv ℝ w y).smulRight (fderiv ℝ d y)‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (‖d y‖ * ‖iteratedFDeriv ℝ 2 w y‖ + ‖fderiv ℝ d y‖ * ‖fderiv ℝ w y‖) +
          (‖w y‖ * ‖iteratedFDeriv ℝ 2 d y‖ + ‖fderiv ℝ w y‖ * ‖fderiv ℝ d y‖) := by
        rw [norm_smul, norm_smul, hnorm_d2w, hnorm_d2d]
        gcongr <;> exact norm_smulRight_le_mul _ _
    _ = ‖d y‖ * ‖iteratedFDeriv ℝ 2 w y‖ +
          2 * ‖fderiv ℝ d y‖ * ‖fderiv ℝ w y‖ + ‖w y‖ * ‖iteratedFDeriv ℝ 2 d y‖ := by ring

private lemma l2_potential_le_of_poincare {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {μ : Measure E} {cP C₁ ε : ℝ} (hcP : 0 < cP)
    (hPoincare : ∀ h : E → ℝ, ContDiff ℝ ∞ h → MemLp h 2 μ → MemLp (∇ h) 2 μ →
      ∫ x, h x ∂μ = 0 → ∫ x, h x ^ 2 ∂μ ≤ cP * ∫ x, ‖∇ h x‖ ^ 2 ∂μ)
    {φ₀ φε : E → ℝ} (hφ₀_cd : ContDiff ℝ ∞ φ₀) (hφ₀_int : Integrable φ₀ μ)
    (hφ₀_mean : ∫ x, φ₀ x ∂μ = 0)
    (hφε_cd : ContDiff ℝ ∞ φε) (hφε_int : Integrable φε μ) (hφε_mean : ∫ x, φε x ∂μ = 0)
    (hsub_mem : MemLp (φε - φ₀) 2 μ) (hsub_grad_mem : MemLp (∇ (φε - φ₀)) 2 μ)
    (hl2_grad : ∫ x, ‖∇ φε x - ∇ φ₀ x‖ ^ 2 ∂μ ≤ C₁ * ε) :
    ∫ x, (φε x - φ₀ x) ^ 2 ∂μ ≤ (cP * C₁) * ε := by
  have hd_mean : ∫ x, (φε - φ₀) x ∂μ = 0 := by
    change ∫ x, (φε x - φ₀ x) ∂μ = 0
    rw [integral_sub hφε_int hφ₀_int, hφε_mean, hφ₀_mean, sub_zero]
  have hd_grad : ∀ x : E, ∇ (φε - φ₀) x = ∇ φε x - ∇ φ₀ x := fun x ↦
    gradient_sub_apply (hφε_cd.differentiable (by norm_num)).differentiableAt
      (hφ₀_cd.differentiable (by norm_num)).differentiableAt
  have hp := hPoincare (φε - φ₀) (hφε_cd.sub hφ₀_cd) hsub_mem hsub_grad_mem hd_mean
  simp only [Pi.sub_apply, hd_grad] at hp
  nlinarith [mul_le_mul_of_nonneg_left hl2_grad hcP.le]

private theorem uniform_gradient_rate_of_hessian_and_l2_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ]
    {V : E → ℝ} (hV_cont : Continuous V)
    (hμ_dens : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    {L C₁ cP : ℝ} (hL : 0 < L) (hC₁ : 0 < C₁) (hA2 : SatisfiesAssumptionA2 μ cP)
    {φ₀ : E → ℝ} (hφ₀_cd : ContDiff ℝ ∞ φ₀) (hφ₀_mem : MemLp φ₀ 2 μ)
    (hφ₀_grad_mem : MemLp (∇ φ₀) 2 μ)
    (hφ₀_mean : ∫ x, φ₀ x ∂μ = 0) (hφ₀_push : Measure.map (∇ φ₀) μ = ν)
    (hν_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν)
    (hφ₀_hess : ∀ x, ‖iteratedFDeriv ℝ 2 φ₀ x‖ ≤ L)
    {φ ψ : ℝ → E → ℝ} (hφ_cd : ∀ ε > 0, ContDiff ℝ ∞ (φ ε))
    (hφ_mem : ∀ ε > 0, MemLp (φ ε) 2 μ) (hφ_grad_mem : ∀ ε > 0, MemLp (∇ (φ ε)) 2 μ)
    (hφ_mean : ∀ ε > 0, ∫ x, φ ε x ∂μ = 0)
    (hφ_hess : ∀ ε > 0, ∀ x, ‖iteratedFDeriv ℝ 2 (φ ε) x‖ ≤ L)
    (hφ_pair : ∀ ε > 0, IsEntropicPotentialPair ε μ ν (φ ε) (ψ ε))
    (hφ_schr : ∀ ε > 0, IsSchroedingerPotentialSystem ε μ ν (φ ε) (ψ ε))
    (hφ_l2_grad : ∀ ε > 0, ∫ x, ‖∇ (φ ε) x - ∇ φ₀ x‖ ^ 2 ∂μ ≤ C₁ * ε)
    {K : Set E} (hK : IsCompact K) :
    ∃ C_grad > 0, ∀ ε > 0, ∀ x ∈ K,
      ‖∇ (φ ε) x - ∇ φ₀ x‖ ≤ C_grad * ε ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4)) := by
  have hcP : 0 < cP := ((satisfiesAssumptionA2_iff μ cP).mp hA2).1
  have hPoincare : ∀ h : E → ℝ, ContDiff ℝ ∞ h → MemLp h 2 μ → MemLp (∇ h) 2 μ →
      ∫ x, h x ∂μ = 0 → ∫ x, h x ^ 2 ∂μ ≤ cP * ∫ x, ‖∇ h x‖ ^ 2 ∂μ :=
    fun h hh hh2 hdh2 hm ↦
      hA2.integral_sq_le_of_integral_eq_zero hh hh2 hdh2.norm hm
  obtain ⟨rK, hrK⟩ := hK.isBounded.subset_closedBall (0 : E)
  let RK : ℝ := max rK 1
  have hK_sub_ballRK : K ⊆ Metric.ball (0 : E) (RK + 1) :=
    hrK.trans ((Metric.closedBall_subset_closedBall (le_max_left rK 1)).trans
      (Metric.closedBall_subset_ball (lt_add_one RK)))
  obtain ⟨R, w, hR_pos, _, hμ_ball, hw_cd, hw_cs, hw_bounds, hw_one, hw_supp⟩ :=
    exists_ball_large_measure_and_bump μ (isCompact_closedBall (0 : E) (RK + 1))
  have hφ₀_int : Integrable φ₀ μ := hφ₀_mem.integrable one_le_two
  have hφ_int : ∀ ε > 0, Integrable (φ ε) μ := fun ε hε ↦ (hφ_mem ε hε).integrable one_le_two
  have hsub_mem : ∀ ε > 0, MemLp (φ ε - φ₀) 2 μ := fun ε hε ↦ (hφ_mem ε hε).sub hφ₀_mem
  have hsub_grad_mem : ∀ ε > 0, MemLp (∇ (φ ε - φ₀)) 2 μ := fun ε hε ↦ by
    have heq : ∇ (φ ε - φ₀) = ∇ (φ ε) - ∇ φ₀ := funext fun x ↦
      gradient_sub_apply ((hφ_cd ε hε).differentiable (by norm_num)).differentiableAt
        (hφ₀_cd.differentiable (by norm_num)).differentiableAt
    rw [heq]; exact (hφ_grad_mem ε hε).sub hφ₀_grad_mem
  obtain ⟨M, hM_pos, hM⟩ := exists_correction_point μ ν hA2 hR_pos hμ_ball
    hφ₀_cd hφ₀_int hφ₀_mean hφ₀_push hν_sq hφ_cd hφ_int hφ_mean hsub_mem hsub_grad_mem
    hφ_pair hφ_schr
  have hcb_comp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall (0 : E) R
  obtain ⟨W₀, hW₀⟩ := hcb_comp.exists_bound_of_continuousOn hw_cd.continuous.continuousOn
  obtain ⟨W₁, hW₁⟩ := hcb_comp.exists_bound_of_continuousOn
    ((hw_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨W₂, hW₂⟩ := hcb_comp.exists_bound_of_continuousOn
    ((hw_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedFDeriv (n := 2)
      le_rfl).continuousOn
  obtain ⟨CV, hCV⟩ := hcb_comp.exists_bound_of_continuousOn hV_cont.continuousOn
  let W₀' : ℝ := max W₀ 0; let W₁' : ℝ := max W₁ 0
  let W₂' : ℝ := max W₂ 0; let CV' : ℝ := max CV 0
  let G_bound : ℝ := M + 4 * L * R
  let D_bound : ℝ := M + 2 * R * G_bound
  let K_hess : ℝ := D_bound * W₂' + 2 * G_bound * W₁' + W₀' * (2 * L) + 1
  have hG_nn : 0 ≤ G_bound := by dsimp [G_bound]; positivity
  have hD_nn : 0 ≤ D_bound := by dsimp [D_bound]; positivity
  have hK_hess_pos : 0 < K_hess := by
    have : 0 ≤ W₀' := le_max_right _ _; have : 0 ≤ W₁' := le_max_right _ _
    have : 0 ≤ W₂' := le_max_right _ _; dsimp [K_hess]; positivity
  set d : ℕ := Module.finrank ℝ E
  set θ : ℝ := ((d : ℝ) + 2) / ((d : ℝ) + 4)
  set θ' : ℝ := (2 : ℝ) / ((d : ℝ) + 4)
  let C_grad : ℝ :=
    (gnInfGradConst E : ℝ) * K_hess ^ θ * (Real.sqrt (Real.exp CV' * cP * C₁)) ^ θ'
  have hC_grad_pos : 0 < C_grad :=
    mul_pos
      (mul_pos (NNReal.coe_pos.mpr (gnInfGradConst_pos E)) (Real.rpow_pos_of_pos hK_hess_pos _))
      (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by positivity)) _)
  refine ⟨C_grad, hC_grad_pos, fun ε hε x hxK ↦ ?_⟩
  let diff : E → ℝ := fun z ↦ φ ε z - φ₀ z
  let u : E → ℝ := fun z ↦ diff z * w z
  have hdiff_cd : ContDiff ℝ ∞ diff := (hφ_cd ε hε).sub hφ₀_cd
  have hu_cd : ContDiff ℝ ∞ u := hdiff_cd.mul hw_cd
  have hu_cs : HasCompactSupport u := hw_cs.mul_left
  have hu_cd2 : ContDiff ℝ 2 u := hu_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hu2 : MemLp u 2 volume := hu_cd.continuous.memLp_of_hasCompactSupport hu_cs
  have huD2 : MemLp (iteratedFDeriv ℝ 2 u) ⊤ volume :=
    (hu_cd2.continuous_iteratedFDeriv le_rfl).memLp_of_hasCompactSupport (hu_cs.iteratedFDeriv 2)
  have hgrad_eq_u : ∇ (φ ε) x - ∇ φ₀ x = ∇ u x := by
    have hnhds : u =ᶠ[𝓝 x] diff := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hK_sub_ballRK hxK)] with z hz
      change diff z * w z = diff z; rw [hw_one z (Metric.ball_subset_closedBall hz), mul_one]
    have hgrad_diff : ∇ diff x = ∇ (φ ε) x - ∇ φ₀ x :=
      gradient_sub_apply ((hφ_cd ε hε).differentiable (by norm_num)).differentiableAt
        (hφ₀_cd.differentiable (by norm_num)).differentiableAt
    rw [← hgrad_diff, gradient, gradient, hnhds.fderiv_eq]
  obtain ⟨xStar, hxStar_ball, hxStar_grad, hxStar_pot⟩ := hM ε hε
  have hxStar_cb : xStar ∈ Metric.closedBall (0 : E) R := Metric.ball_subset_closedBall hxStar_ball
  have hdiff_d2 : ∀ z : E, ‖iteratedFDeriv ℝ 2 diff z‖ ≤ 2 * L := fun z ↦ by
    have heq : iteratedFDeriv ℝ 2 diff z =
        iteratedFDeriv ℝ 2 (φ ε) z - iteratedFDeriv ℝ 2 φ₀ z :=
      congrFun (iteratedFDeriv_sub ((hφ_cd ε hε).of_le (WithTop.coe_le_coe.mpr le_top))
        (hφ₀_cd.of_le (WithTop.coe_le_coe.mpr le_top))) z
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith [hφ_hess ε hε z, hφ₀_hess z])
  have hdiff_d1 : ∀ z ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ diff z‖ ≤ G_bound := fun z hz ↦ by
    have hfd_diff : Differentiable ℝ (fderiv ℝ diff) :=
      ((hdiff_cd.of_le (WithTop.coe_le_coe.mpr le_top)).fderiv_right
        (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w' _ ↦ hfd_diff w')
      (fun w' _ ↦ by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hdiff_d2 w')
      (mem_univ xStar) (mem_univ z)
    have hdist := dist_le_two_mul_of_mem_closedBall hz hxStar_cb
    have hxStar_fderiv : ‖fderiv ℝ diff xStar‖ < M := by
      have hgrad_xStar : ∇ diff xStar = ∇ (φ ε) xStar - ∇ φ₀ xStar :=
        gradient_sub_apply ((hφ_cd ε hε).differentiable (by norm_num)).differentiableAt
          (hφ₀_cd.differentiable (by norm_num)).differentiableAt
      rw [← toDual_gradient (𝕜 := ℝ), LinearIsometryEquiv.norm_map, hgrad_xStar]; exact hxStar_grad
    have htri : ‖fderiv ℝ diff z‖ ≤
        ‖fderiv ℝ diff xStar‖ + ‖fderiv ℝ diff z - fderiv ℝ diff xStar‖ := by
      simpa using norm_add_le (fderiv ℝ diff xStar) (fderiv ℝ diff z - fderiv ℝ diff xStar)
    dsimp [G_bound]; nlinarith [norm_nonneg (fderiv ℝ diff z - fderiv ℝ diff xStar)]
  have hdiff_d0 : ∀ z ∈ Metric.closedBall (0 : E) R, ‖diff z‖ ≤ D_bound := fun z hz ↦ by
    have hmvt := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun w' _ ↦ (hdiff_cd.differentiable (by norm_num)).differentiableAt) hdiff_d1 hxStar_cb hz
    have hdist := dist_le_two_mul_of_mem_closedBall hz hxStar_cb
    have htri : ‖diff z‖ ≤ ‖diff xStar‖ + ‖diff z - diff xStar‖ := by
      simpa using norm_add_le (diff xStar) (diff z - diff xStar)
    have hxStar_pot' : |diff xStar| < M := hxStar_pot
    simp only [Real.norm_eq_abs] at hmvt htri ⊢; dsimp [D_bound]; nlinarith
  have hu_hess_bound : ∀ y : E, ‖iteratedFDeriv ℝ 2 u y‖ ≤ K_hess := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall (0 : E) R
    · have hprod := norm_iteratedFDeriv_two_mul_le
        (hdiff_cd.of_le (WithTop.coe_le_coe.mpr le_top))
        (hw_cd.of_le (WithTop.coe_le_coe.mpr le_top)) y
      have h0 : ‖diff y‖ ≤ D_bound := hdiff_d0 y hy
      have h1 : ‖fderiv ℝ diff y‖ ≤ G_bound := hdiff_d1 y hy
      have h2 : ‖iteratedFDeriv ℝ 2 diff y‖ ≤ 2 * L := hdiff_d2 y
      have hw0 : ‖w y‖ ≤ W₀' := (hW₀ y hy).trans (le_max_left W₀ 0)
      have hw1 : ‖fderiv ℝ w y‖ ≤ W₁' := (hW₁ y hy).trans (le_max_left W₁ 0)
      have hw2 : ‖iteratedFDeriv ℝ 2 w y‖ ≤ W₂' := (hW₂ y hy).trans (le_max_left W₂ 0)
      have hW0_nn : 0 ≤ W₀' := le_max_right W₀ 0; have hW1_nn : 0 ≤ W₁' := le_max_right W₁ 0
      have hW2_nn : 0 ≤ W₂' := le_max_right W₂ 0
      have h_le : ‖diff y‖ * ‖iteratedFDeriv ℝ 2 w y‖ + 2 * ‖fderiv ℝ diff y‖ * ‖fderiv ℝ w y‖ +
          ‖w y‖ * ‖iteratedFDeriv ℝ 2 diff y‖ ≤
          D_bound * W₂' + 2 * G_bound * W₁' + W₀' * (2 * L) := by gcongr
      dsimp [K_hess]; linarith
    · let U : Set E := (Metric.closedBall (0 : E) R)ᶜ
      have hEqU : Set.EqOn u (fun _ ↦ (0 : ℝ)) U := fun z hz ↦ by
        have hnot_supp : z ∉ Function.support w :=
          fun hmem ↦ hz (Metric.ball_subset_closedBall (hw_supp hmem))
        rw [Function.notMem_support] at hnot_supp; simp [u, hnot_supp]
      have hzero : iteratedFDeriv ℝ 2 u y = 0 := by
        rw [← iteratedFDerivWithin_univ,
          ← iteratedFDerivWithin_inter_open Metric.isClosed_closedBall.isOpen_compl hy,
          Set.univ_inter, iteratedFDerivWithin_congr hEqU hy]
        simp
      rw [hzero, norm_zero]; exact hK_hess_pos.le
  have hD2_top_le : (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal ≤ K_hess := by
    have hle : eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume ≤ ENNReal.ofReal K_hess := by
      rw [eLpNorm_exponent_top huD2.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hu_hess_bound)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal hK_hess_pos.le)
  have hdens_int :
      Integrable (fun z : E ↦ Real.exp (-V z) * diff z ^ 2) volume ∧
        ∫ z : E, diff z ^ 2 ∂μ = ∫ z : E, Real.exp (-V z) * diff z ^ 2 := by
    have hdiff_sq_int : Integrable (fun z : E ↦ diff z ^ 2) μ := (hsub_mem ε hε).integrable_sq
    rw [hμ_dens] at hdiff_sq_int ⊢
    have hpair := integrable_and_integral_withDensity_ofReal_nonneg volume
      (Real.measurable_exp.comp hV_cont.neg.measurable) (fun z ↦ Real.exp_nonneg (-V z))
      ((hdiff_cd.continuous.pow 2).measurable) (fun z ↦ sq_nonneg (diff z))
    exact ⟨hpair.1.mp hdiff_sq_int, hpair.2⟩
  have hu_sq_le_weighted :
      ∀ z : E, u z ^ 2 ≤ Real.exp CV' * (Real.exp (-V z) * diff z ^ 2) := fun z ↦ by
    by_cases hz : z ∈ Metric.closedBall (0 : E) R
    · have hVz : ‖V z‖ ≤ CV' := (hCV z hz).trans (le_max_left CV 0)
      rw [Real.norm_eq_abs, abs_le] at hVz
      have hexp_ge : 1 ≤ Real.exp CV' * Real.exp (-V z) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have hw_sq_le : w z ^ 2 ≤ 1 := by obtain ⟨hw_nn, hw_le⟩ := hw_bounds z; nlinarith
      calc u z ^ 2 = diff z ^ 2 * w z ^ 2 := by dsimp [u]; ring
        _ ≤ 1 * diff z ^ 2 := by nlinarith [sq_nonneg (diff z)]
        _ ≤ (Real.exp CV' * Real.exp (-V z)) * diff z ^ 2 :=
            mul_le_mul_of_nonneg_right hexp_ge (sq_nonneg _)
        _ = Real.exp CV' * (Real.exp (-V z) * diff z ^ 2) := by ring
    · have hnot_supp : z ∉ Function.support w :=
        fun hmem ↦ hz (Metric.ball_subset_closedBall (hw_supp hmem))
      rw [Function.notMem_support] at hnot_supp
      simp only [u, hnot_supp, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  have hdiff_poincare : ∫ z : E, diff z ^ 2 ∂μ ≤ (cP * C₁) * ε :=
    l2_potential_le_of_poincare hcP hPoincare hφ₀_cd hφ₀_int hφ₀_mean
      (hφ_cd ε hε) (hφ_int ε hε) (hφ_mean ε hε) (hsub_mem ε hε) (hsub_grad_mem ε hε)
      (hφ_l2_grad ε hε)
  have hu2_sq_le : (eLpNorm u 2 volume).toReal ^ 2 ≤ (Real.exp CV' * cP * C₁) * ε := by
    have h1 : (fun z : E ↦ u z ^ 2) = fun z ↦ ‖u z‖ ^ (2 : ℝ) := by
      ext z; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hnorm_sq : (eLpNorm u 2 volume).toReal ^ 2 = ∫ z : E, u z ^ 2 := by
      rw [h1, toReal_eLpNorm]
      have h2 := lpNorm_nnreal_eq_integral_norm_rpow (p := (2 : ℝ≥0)) two_ne_zero
        hu2.aestronglyMeasurable
      have hnn : 0 ≤ ∫ z : E, ‖u z‖ ^ (2 : ℝ) := integral_nonneg fun _ ↦ by positivity
      simpa using ((congrArg (fun t : ℝ ↦ t ^ (2 : ℝ)) h2).trans
        (Real.rpow_inv_rpow hnn (two_ne_zero : ((2 : ℝ≥0) : ℝ) ≠ 0)))
    rw [hnorm_sq]
    calc ∫ z : E, u z ^ 2
        ≤ ∫ z : E, Real.exp CV' * (Real.exp (-V z) * diff z ^ 2) :=
          integral_mono hu2.integrable_sq (hdens_int.1.const_mul _) hu_sq_le_weighted
      _ = Real.exp CV' * ∫ z : E, diff z ^ 2 ∂μ := by rw [integral_const_mul, ← hdens_int.2]
      _ ≤ Real.exp CV' * ((cP * C₁) * ε) :=
          mul_le_mul_of_nonneg_left hdiff_poincare (Real.exp_pos _).le
      _ = (Real.exp CV' * cP * C₁) * ε := by ring
  have hu2_le : (eLpNorm u 2 volume).toReal ≤
      Real.sqrt (Real.exp CV' * cP * C₁) * ε ^ ((1 : ℝ) / 2) := by
    have hsqrt := Real.sqrt_le_sqrt hu2_sq_le
    rwa [Real.sqrt_sq ENNReal.toReal_nonneg,
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ε] at hsqrt
  have hgn := norm_gradient_le_gnInfGradConst_mul hu_cd2 hu2 huD2 x
  have hpow1 : (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal ^ θ ≤ K_hess ^ θ :=
    Real.rpow_le_rpow (z := θ) ENNReal.toReal_nonneg hD2_top_le (by positivity)
  have hpow2 : (eLpNorm u 2 volume).toReal ^ θ' ≤
      (Real.sqrt (Real.exp CV' * cP * C₁)) ^ θ' * ε ^ ((1 : ℝ) / ((d : ℝ) + 4)) := by
    have hr := Real.rpow_le_rpow (z := θ') ENNReal.toReal_nonneg hu2_le (by positivity)
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg hε.le _),
      ← Real.rpow_mul hε.le] at hr
    have hexp : ((1 : ℝ) / 2) * θ' = (1 : ℝ) / ((d : ℝ) + 4) := by
      rw [show θ' = (2 : ℝ) / ((d : ℝ) + 4) from rfl]; ring
    rwa [hexp] at hr
  have hgn_nn : 0 ≤ (gnInfGradConst E : ℝ) := NNReal.coe_nonneg _
  rw [hgrad_eq_u]
  calc ‖∇ u x‖
      ≤ (gnInfGradConst E : ℝ) * (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal ^ θ *
          (eLpNorm u 2 volume).toReal ^ θ' := hgn
    _ ≤ (gnInfGradConst E : ℝ) * K_hess ^ θ *
          ((Real.sqrt (Real.exp CV' * cP * C₁)) ^ θ' * ε ^ ((1 : ℝ) / ((d : ℝ) + 4))) := by
        gcongr
    _ = C_grad * ε ^ ((1 : ℝ) / ((d : ℝ) + 4)) := by dsimp only [C_grad]; ring

/-- **Uniform potential convergence rate from gradient rate and `L^2(μ)` bound**: given a Borel
probability measure `μ`, a ball `Metric.ball 0 R` (`0 < R`) with `4 / 5 < μ.real (Metric.ball 0 R)`,
a subset `K ⊆ Metric.ball 0 R`, `L^2(μ)` potential integrability and convergence
`∫ x, (φ ε x - φ₀ x) ^ 2 ∂μ ≤ C₂ * ε`, and uniform gradient convergence on `Metric.closedBall 0 R`
with rate `C_grad * ε ^ (1 / (d + 4))`, there exists `C_pot > 0` such that
`|φ ε x - φ₀ x| ≤ C_pot * (ε ^ (1 / (d + 4)) + ε)` for all `ε > 0` and `x ∈ K`, where
`d = Module.finrank ℝ E`. -/
theorem uniform_potential_rate_of_gradient_rate_and_l2_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    {C₂ C_grad R : ℝ} (hC₂ : 0 < C₂) (hC_grad : 0 < C_grad) (hR : 0 < R)
    (hμ_ball : (4 / 5 : ℝ) < μ.real (Metric.ball 0 R))
    {K : Set E} (hK_sub : K ⊆ Metric.ball 0 R)
    {φ₀ : E → ℝ} (hφ₀_diff : Differentiable ℝ φ₀)
    {φ : ℝ → E → ℝ} (hφ_diff : ∀ ε > 0, Differentiable ℝ (φ ε))
    (hφ_sq_int : ∀ ε > 0, Integrable (fun x ↦ (φ ε x - φ₀ x) ^ 2) μ)
    (hφ_l2 : ∀ ε > 0, ∫ x, (φ ε x - φ₀ x) ^ 2 ∂μ ≤ C₂ * ε)
    (hφ_grad : ∀ ε > 0, ∀ x ∈ Metric.closedBall 0 R,
      ‖∇ (φ ε) x - ∇ φ₀ x‖ ≤ C_grad * ε ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4))) :
    ∃ C_pot > 0, ∀ ε > 0, ∀ x ∈ K,
      |φ ε x - φ₀ x| ≤ C_pot * (ε ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4)) + ε) := by
  set d : ℕ := Module.finrank ℝ E
  let C_pot : ℝ := Real.sqrt (26 * C₂) + 2 * R * C_grad
  have hC_pot_pos : 0 < C_pot :=
    add_pos (Real.sqrt_pos.mpr (by positivity)) (mul_pos (mul_pos two_pos hR) hC_grad)
  refine ⟨C_pot, hC_pot_pos, fun ε hε x hxK ↦ ?_⟩
  let g : E → ℝ := fun z ↦ φ ε z - φ₀ z
  let Mε : ℝ := Real.sqrt (26 * C₂ * ε)
  have hMε_pos : 0 < Mε := Real.sqrt_pos.mpr (by positivity)
  have hMε_sq : Mε ^ 2 = 26 * C₂ * ε := Real.sq_sqrt (by positivity)
  let A : Set E := {z : E | Mε ^ 2 ≤ g z ^ 2}
  have hA_lt : μ.real A < 1 / 5 := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (hφ_sq_int ε hε) (Mε ^ 2)
    have hMε2_pos : 0 < Mε ^ 2 := sq_pos_of_pos hMε_pos
    have hle := hφ_l2 ε hε
    dsimp [A, g] at hmarkov ⊢; nlinarith [mul_pos hC₂ hε]
  have hnot_sub : ¬ Metric.ball (0 : E) R ⊆ A := fun hsub ↦ by
    have hle := measureReal_mono (μ := μ) hsub; linarith
  rw [Set.not_subset] at hnot_sub
  obtain ⟨y₀, hy₀_ball, hy₀_notA⟩ := hnot_sub
  have hy₀_lt : |g y₀| < Mε := by
    have hlt : g y₀ ^ 2 < Mε ^ 2 := not_le.mp hy₀_notA
    rw [← sq_abs] at hlt; exact lt_of_pow_lt_pow_left₀ 2 hMε_pos.le hlt
  set Gε : ℝ := C_grad * ε ^ ((1 : ℝ) / ((d : ℝ) + 4))
  have hbound_fderiv : ∀ z ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ g z‖ ≤ Gε := fun z hz ↦ by
    have hgrad_eq : ∇ g z = ∇ (φ ε) z - ∇ φ₀ z :=
      gradient_sub_apply (hφ_diff ε hε z) (hφ₀_diff z)
    rw [← toDual_gradient (𝕜 := ℝ), LinearIsometryEquiv.norm_map, hgrad_eq]
    exact hφ_grad ε hε z hz
  have hx_cb : x ∈ Metric.closedBall (0 : E) R := Metric.ball_subset_closedBall (hK_sub hxK)
  have hy₀_cb : y₀ ∈ Metric.closedBall (0 : E) R := Metric.ball_subset_closedBall hy₀_ball
  have hmvt := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ ((hφ_diff ε hε).sub hφ₀_diff) z) hbound_fderiv hy₀_cb hx_cb
  have hdist := dist_le_two_mul_of_mem_closedBall hx_cb hy₀_cb
  have hGε_nn : 0 ≤ Gε := by dsimp [Gε]; positivity
  have hg_diff_le : |g x - g y₀| ≤ 2 * R * Gε := by
    simp only [Pi.sub_apply] at hmvt; dsimp [g]; rw [Real.norm_eq_abs] at hmvt; nlinarith
  have hsqrt_eps_le : ε ^ ((1 : ℝ) / 2) ≤ ε ^ ((1 : ℝ) / ((d : ℝ) + 4)) + ε := by
    rcases le_or_gt ε 1 with hε_le | hε_gt
    · have hexp_le : (1 : ℝ) / ((d : ℝ) + 4) ≤ (1 : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
      linarith [Real.rpow_le_rpow_of_exponent_ge hε hε_le hexp_le]
    · have h1 := Real.rpow_le_rpow_of_exponent_le hε_gt.le (by norm_num : (1 : ℝ) / 2 ≤ 1)
      rw [Real.rpow_one] at h1
      linarith [Real.rpow_nonneg hε.le ((1 : ℝ) / ((d : ℝ) + 4))]
  have hMε_le : Mε ≤ Real.sqrt (26 * C₂) * (ε ^ ((1 : ℝ) / ((d : ℝ) + 4)) + ε) := by
    have hMε_eq : Mε = Real.sqrt (26 * C₂) * ε ^ ((1 : ℝ) / 2) := by
      dsimp [Mε]; rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ε]
    rw [hMε_eq]; exact mul_le_mul_of_nonneg_left hsqrt_eps_le (Real.sqrt_nonneg _)
  have hgx_le : |g x| ≤ |g y₀| + |g x - g y₀| := by simpa using abs_add_le (g y₀) (g x - g y₀)
  have h2RG : 2 * R * Gε ≤ 2 * R * C_grad * (ε ^ ((1 : ℝ) / ((d : ℝ) + 4)) + ε) := by
    dsimp [Gε]; nlinarith [mul_pos two_pos (mul_pos hR hC_grad)]
  calc |φ ε x - φ₀ x| = |g x| := rfl
    _ ≤ Mε + 2 * R * Gε := by linarith
    _ ≤ Real.sqrt (26 * C₂) * (ε ^ ((1 : ℝ) / ((d : ℝ) + 4)) + ε) +
          2 * R * C_grad * (ε ^ ((1 : ℝ) / ((d : ℝ) + 4)) + ε) := by linarith
    _ = C_pot * (ε ^ ((1 : ℝ) / ((d : ℝ) + 4)) + ε) := by dsimp [C_pot]; ring

private lemma lipschitz_gradient_of_hessian_norm_le' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ2 : ContDiff ℝ 2 φ)
    {L : ℝ} (hL : 0 ≤ L) (hhess : ∀ x : E, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ L) (u v : E) :
    ‖∇ φ u - ∇ φ v‖ ≤ L * ‖u - v‖ := by
  have hfd_diff : Differentiable ℝ (∇ φ) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      (hφ2.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hfd_diff w)
    (fun w _ ↦ ContinuousLinearMap.opNorm_le_bound _ hL fun z ↦ ?_) (mem_univ v) (mem_univ u)
  have heq : ∇ φ = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ φ := by
    ext x; simp [gradient]
  have hcomp : fderiv ℝ (∇ φ) w z =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ φ) w z) := by
    rw [heq, fderiv_comp _ (InnerProductSpace.toDual ℝ E).symm.differentiableAt
      ((hφ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w),
      LinearIsometryEquiv.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  rw [hcomp, LinearIsometryEquiv.norm_map]
  have hnorm2 : ‖fderiv ℝ (fderiv ℝ φ) w‖ = ‖iteratedFDeriv ℝ 2 φ w‖ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ φ), norm_iteratedFDeriv_fderiv]
  calc ‖fderiv ℝ (fderiv ℝ φ) w z‖
      ≤ ‖fderiv ℝ (fderiv ℝ φ) w‖ * ‖z‖ := (fderiv ℝ (fderiv ℝ φ) w).le_opNorm z
    _ = ‖iteratedFDeriv ℝ 2 φ w‖ * ‖z‖ := by rw [hnorm2]
    _ ≤ L * ‖z‖ := mul_le_mul_of_nonneg_right (hhess w) (norm_nonneg z)

private lemma hasFiniteMoment_two_of_A1_A2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V W : E → ℝ} {μ ν : Measure E} {α β cP : ℝ}
    (hA1 : SatisfiesAssumptionA1 V W μ ν α β) (hA2 : SatisfiesAssumptionA2 μ cP) :
    TauCeti.HasFiniteMoment 2 μ ∧ TauCeti.HasFiniteMoment 2 ν := by
  obtain ⟨_, _, _, hν_dens, _, hW_cd, _, hβ, _, hW_hess⟩ :=
    (satisfiesAssumptionA1_iff V W μ ν α β).mp hA1
  have hμ2 : TauCeti.HasFiniteMoment 2 μ :=
    hasFiniteMoment_of_satisfiesAssumptionA2 hA2 ENNReal.ofNat_ne_top
  have hW_sc : StrongConvexOn Set.univ β W :=
    strongConvexOn_of_hessian_lower_bound (hW_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hW_hess
  have hν_eq : ν = logConcaveMeasure W :=
    hν_dens.eq_logConcaveMeasure (hW_sc.integrable_exp_neg hβ)
  have hν2 : TauCeti.HasFiniteMoment 2 ν := by
    rw [hν_eq]
    exact (hasFiniteMoment_and_finiteEntropy_of_strongConvex
      (hW_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hβ hW_hess).1 ENNReal.ofNat_ne_top
  exact ⟨hμ2, hν2⟩

/-- **Existence and uniform convergence rates for entropic potentials and gradients.** Under
Assumptions (A1)–(A2) (`SatisfiesAssumptionA1 V W μ ν α β`, `SatisfiesAssumptionA2 μ cP`), there
exist smooth mean-zero normalized Brenier potential `φ₀` and entropic potential pairs `(φ ε, ψ ε)`
solving the Schrödinger system such that on every compact `K ⊆ E`, uniform bounds of orders
`ε ^ (1 / (d + 4))` (gradients) and `ε ^ (1 / (d + 4)) + ε` (potentials) hold for all `ε > 0`,
without requiring Assumption (A3) or connectedness of `K`. -/
theorem exists_uniform_gradient_and_potential_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {V W : E → ℝ} {μ ν : Measure E} {α β cP : ℝ}
    (hA1 : SatisfiesAssumptionA1 V W μ ν α β)
    (hA2 : SatisfiesAssumptionA2 μ cP)
    {K : Set E} (hK : IsCompact K) :
    ∃ (φ₀ : E → ℝ) (φ ψ : ℝ → E → ℝ) (C_grad C_pot : ℝ),
      ContDiff ℝ ∞ φ₀ ∧ Integrable φ₀ μ ∧ ∫ x : E, φ₀ x ∂μ = 0 ∧
        TauCeti.IsKantorovichOptimalTransportMap (quadraticCost E) μ ν (∇ φ₀) ∧
      (∀ ε > 0, ContDiff ℝ ∞ (φ ε) ∧ ∫ x : E, φ ε x ∂μ = 0 ∧
        IsEntropicPotentialPair ε μ ν (φ ε) (ψ ε) ∧
        IsSchroedingerPotentialSystem ε μ ν (φ ε) (ψ ε)) ∧
      0 < C_grad ∧ 0 < C_pot ∧
      (∀ ε > 0, ∀ x ∈ K,
        ‖∇ (φ ε) x - ∇ φ₀ x‖ ≤ C_grad * ε ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4)) ∧
        |φ ε x - φ₀ x| ≤ C_pot * (ε ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4)) + ε)) := by
  obtain ⟨hμ_prob, hν_prob, hμ_dens, hν_dens, hV_cd, hW_cd, hα, hβ, hV_hess, hW_hess⟩ :=
    (satisfiesAssumptionA1_iff V W μ ν α β).mp hA1
  have hcP : 0 < cP := ((satisfiesAssumptionA2_iff μ cP).mp hA2).1
  have hPoincare : ∀ h : E → ℝ, ContDiff ℝ ∞ h → MemLp h 2 μ → MemLp (∇ h) 2 μ →
      ∫ x, h x ∂μ = 0 → ∫ x, h x ^ 2 ∂μ ≤ cP * ∫ x, ‖∇ h x‖ ^ 2 ∂μ :=
    fun h hh hh2 hdh2 hm ↦ hA2.integral_sq_le_of_integral_eq_zero hh hh2 hdh2.norm hm
  obtain ⟨hμ2, hν2⟩ := hasFiniteMoment_two_of_A1_A2 hA1 hA2
  have hμ4 : TauCeti.HasFiniteMoment 4 μ :=
    hasFiniteMoment_of_satisfiesAssumptionA2 hA2 ENNReal.ofNat_ne_top
  have hν_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := by
    simpa using (hν2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  obtain ⟨φ₀_raw, hφ₀_cd, hφ₀_conv, hφ₀_opt, hφ₀_lip, _, hφ₀_hess⟩ :=
    MeasureTheory.caffarelli_contraction_convex_lipschitz
      ((isGibbsDensityMeasure_iff V μ).mp hμ_dens)
      ((isGibbsDensityMeasure_iff W ν).mp hν_dens)
      hV_cd hW_cd hα hβ hV_hess hW_hess hμ2
  have hL_pos : 0 < Real.sqrt (α / β) := Real.sqrt_pos.mpr (div_pos hα hβ)
  have hφ₀_raw_mem : MemLp φ₀_raw 2 μ :=
    memLp_two_of_hessian_le hμ4 (hφ₀_cd.of_le (WithTop.coe_le_coe.mpr le_top))
      hL_pos.le hφ₀_hess
  have hφ₀_raw_grad_mem : MemLp (∇ φ₀_raw) 2 μ :=
    memLp_two_gradient_of_lipschitz hμ2 (continuous_gradient_of_contDiff hφ₀_cd) hφ₀_lip
  have ex := fun (ε : ℝ) (hε : 0 < ε) ↦
    MeasureTheory.chewi_pooladian_entropic_contraction_fullSystem
      ((isGibbsDensityMeasure_iff V μ).mp hμ_dens)
      ((isGibbsDensityMeasure_iff W ν).mp hν_dens)
      hV_cd hW_cd hα hβ hε hV_hess hW_hess hμ2
  let φ_raw : ℝ → E → ℝ := fun ε ↦ if hε : 0 < ε then (ex ε hε).choose else 0
  let ψ_raw : ℝ → E → ℝ := fun ε ↦ if hε : 0 < ε then (ex ε hε).choose_spec.choose else 0
  have hφ_raw_cd : ∀ ε > 0, ContDiff ℝ ∞ (φ_raw ε) := fun ε hε ↦ by
    simp only [φ_raw, hε, ↓reduceDIte]; exact (ex ε hε).choose_spec.choose_spec.1
  have hψ_raw_meas : ∀ ε > 0, Measurable (ψ_raw ε) := fun ε hε ↦ by
    simp only [ψ_raw, hε, ↓reduceDIte]; exact (ex ε hε).choose_spec.choose_spec.2.1
  have hφ_raw_int : ∀ ε > 0, Integrable (φ_raw ε) μ := fun ε hε ↦ by
    simp only [φ_raw, hε, ↓reduceDIte]; exact (ex ε hε).choose_spec.choose_spec.2.2.1
  have hψ_raw_int : ∀ ε > 0, Integrable (ψ_raw ε) ν := fun ε hε ↦ by
    simp only [ψ_raw, hε, ↓reduceDIte]; exact (ex ε hε).choose_spec.choose_spec.2.2.2.1
  have hφ_raw_pair : ∀ ε > 0, IsEntropicPotentialPair ε μ ν (φ_raw ε) (ψ_raw ε) := fun ε hε ↦ by
    simp only [φ_raw, ψ_raw, hε, ↓reduceDIte]
    rw [isEntropicPotentialPair_iff]
    exact ⟨hμ_prob, hν_prob, hε, (ex ε hε).choose_spec.choose_spec.1.continuous.measurable,
      (ex ε hε).choose_spec.choose_spec.2.1, (ex ε hε).choose_spec.choose_spec.2.2.1,
      (ex ε hε).choose_spec.choose_spec.2.2.2.1, (ex ε hε).choose_spec.choose_spec.2.2.2.2.1⟩
  have hφ_raw_schr : ∀ ε > 0, IsSchroedingerPotentialSystem ε μ ν (φ_raw ε) (ψ_raw ε) :=
    fun ε hε ↦ by
      simp only [φ_raw, ψ_raw, hε, ↓reduceDIte]
      rw [isSchroedingerPotentialSystem_iff]
      exact ⟨(ex ε hε).choose_spec.choose_spec.2.2.2.2.2.1,
        (ex ε hε).choose_spec.choose_spec.2.2.2.2.2.2.1,
        (ex ε hε).choose_spec.choose_spec.2.2.2.2.2.2.2.1⟩
  have hφ_raw_hess : ∀ ε > 0, ∀ x : E,
      ‖iteratedFDeriv ℝ 2 (φ_raw ε) x‖ ≤ Real.sqrt (α / β) := fun ε hε x ↦ by
    simp only [φ_raw, hε, ↓reduceDIte]
    exact ((ex ε hε).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2 x).trans
      (chewiPooladian_upper_le_sqrt_div hα hβ hε)
  have hφ_raw_mem : ∀ ε > 0, MemLp (φ_raw ε) 2 μ := fun ε hε ↦
    memLp_two_of_hessian_le hμ4 ((hφ_raw_cd ε hε).of_le (WithTop.coe_le_coe.mpr le_top))
      hL_pos.le (hφ_raw_hess ε hε)
  have hφ_raw_grad_mem : ∀ ε > 0, MemLp (∇ (φ_raw ε)) 2 μ := fun ε hε ↦
    memLp_two_gradient_of_lipschitz hμ2 (continuous_gradient_of_contDiff (hφ_raw_cd ε hε))
      (lipschitz_gradient_of_hessian_norm_le'
        ((hφ_raw_cd ε hε).of_le (WithTop.coe_le_coe.mpr le_top)) hL_pos.le (hφ_raw_hess ε hε))
  let m₀ : ℝ := ∫ z : E, φ₀_raw z ∂μ
  let mε : ℝ → ℝ := fun ε ↦ ∫ z : E, φ_raw ε z ∂μ
  let φ₀ : E → ℝ := fun x ↦ φ₀_raw x - m₀
  let φ : ℝ → E → ℝ := fun ε x ↦ φ_raw ε x - mε ε
  let ψ : ℝ → E → ℝ := fun ε y ↦ ψ_raw ε y + mε ε
  have hgrad₀ : ∇ φ₀ = ∇ φ₀_raw := by
    ext x; simp [φ₀, gradient, fderiv_sub_const]
  have hgrad : ∀ ε : ℝ, ∇ (φ ε) = ∇ (φ_raw ε) := fun ε ↦ by
    ext x; simp [φ, gradient, fderiv_sub_const]
  have hd2_₀ : ∀ x : E, iteratedFDeriv ℝ 2 φ₀ x = iteratedFDeriv ℝ 2 φ₀_raw x := fun x ↦ by
    have h1 : iteratedFDeriv ℝ 2 (fun z ↦ φ₀_raw z - m₀) x =
        iteratedFDeriv ℝ 2 φ₀_raw x - iteratedFDeriv ℝ 2 (fun _ : E ↦ m₀) x :=
      iteratedFDeriv_sub_apply
        ((hφ₀_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt : ContDiffAt ℝ 2 φ₀_raw x)
        (contDiff_const.contDiffAt : ContDiffAt ℝ 2 (fun _ : E ↦ m₀) x)
    change iteratedFDeriv ℝ 2 (fun z ↦ φ₀_raw z - m₀) x = _
    simp [h1, iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
  have hd2_ε : ∀ ε > 0, ∀ x : E, iteratedFDeriv ℝ 2 (φ ε) x = iteratedFDeriv ℝ 2 (φ_raw ε) x :=
    fun ε hε x ↦ by
      have h1 : iteratedFDeriv ℝ 2 (fun z ↦ φ_raw ε z - mε ε) x =
          iteratedFDeriv ℝ 2 (φ_raw ε) x - iteratedFDeriv ℝ 2 (fun _ : E ↦ mε ε) x :=
        iteratedFDeriv_sub_apply
          (((hφ_raw_cd ε hε).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt :
            ContDiffAt ℝ 2 (φ_raw ε) x)
          (contDiff_const.contDiffAt : ContDiffAt ℝ 2 (fun _ : E ↦ mε ε) x)
      change iteratedFDeriv ℝ 2 (fun z ↦ φ_raw ε z - mε ε) x = _
      simp [h1, iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
  have hφ₀_cd' : ContDiff ℝ ∞ φ₀ := hφ₀_cd.sub contDiff_const
  have hφ₀_mem : MemLp φ₀ 2 μ := hφ₀_raw_mem.sub (memLp_const m₀)
  have hφ₀_grad_mem : MemLp (∇ φ₀) 2 μ := by rwa [hgrad₀]
  have hφ₀_int : Integrable φ₀ μ := hφ₀_mem.integrable one_le_two
  have hφ₀_mean : ∫ x : E, φ₀ x ∂μ = 0 := by
    dsimp only [φ₀]
    rw [integral_sub (hφ₀_raw_mem.integrable one_le_two) (integrable_const m₀),
      integral_const, probReal_univ, one_smul, sub_self]
  have hφ₀_opt' : TauCeti.IsKantorovichOptimalTransportMap (quadraticCost E) μ ν (∇ φ₀) := by
    rw [hgrad₀, quadraticCost_def]; exact hφ₀_opt
  have hφ₀_push : Measure.map (∇ φ₀) μ = ν := hφ₀_opt'.toHasLaw.map_eq
  have hφ_cd : ∀ ε > 0, ContDiff ℝ ∞ (φ ε) := fun ε hε ↦ (hφ_raw_cd ε hε).sub contDiff_const
  have hφ_mem : ∀ ε > 0, MemLp (φ ε) 2 μ := fun ε hε ↦
    (hφ_raw_mem ε hε).sub (memLp_const (mε ε))
  have hφ_grad_mem : ∀ ε > 0, MemLp (∇ (φ ε)) 2 μ := fun ε hε ↦ by
    rw [hgrad]; exact hφ_raw_grad_mem ε hε
  have hφ_mean : ∀ ε > 0, ∫ x : E, φ ε x ∂μ = 0 := fun ε hε ↦ by
    dsimp only [φ]
    rw [integral_sub (hφ_raw_int ε hε) (integrable_const (mε ε)),
      integral_const, probReal_univ, one_smul, sub_self]
  have hdens_eq : ∀ ε : ℝ, ∀ z : E × E,
      entropicGibbsDensity ε (φ ε) (ψ ε) z = entropicGibbsDensity ε (φ_raw ε) (ψ_raw ε) z :=
    fun ε z ↦ by simp only [entropicGibbsDensity_apply, φ, ψ]; congr 2; ring
  have hφ_pair : ∀ ε > 0, IsEntropicPotentialPair ε μ ν (φ ε) (ψ ε) := fun ε hε ↦ by
    obtain ⟨_, _, _, _, _, _, _, hπ⟩ :=
      (isEntropicPotentialPair_iff ε μ ν (φ_raw ε) (ψ_raw ε)).mp (hφ_raw_pair ε hε)
    rw [isEntropicPotentialPair_iff]
    refine ⟨hμ_prob, hν_prob, hε, (hφ_cd ε hε).continuous.measurable,
      (hψ_raw_meas ε hε).add measurable_const,
      (hφ_raw_int ε hε).sub (integrable_const (mε ε)),
      (hψ_raw_int ε hε).add (integrable_const (mε ε)), ?_⟩
    convert hπ using 3 with z
    congr 1
    exact hdens_eq ε z
  have hφ_schr : ∀ ε > 0, IsSchroedingerPotentialSystem ε μ ν (φ ε) (ψ ε) := fun ε hε ↦ by
    obtain ⟨hx, hy, hb⟩ :=
      (isSchroedingerPotentialSystem_iff ε μ ν (φ_raw ε) (ψ_raw ε)).mp (hφ_raw_schr ε hε)
    rw [isSchroedingerPotentialSystem_iff]
    refine ⟨fun x ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · simp_rw [hdens_eq]; exact hx x
    · simp_rw [hdens_eq]; exact hy y
    · rw [hgrad ε, hb x]; simp_rw [hdens_eq]
  obtain ⟨C₁, hC₁_pos, hcost_l2⟩ :=
    integral_norm_gradient_entropic_sub_sq_le hA1 hμ2 hφ₀_conv
      (hφ₀_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hL_pos hφ₀_lip hφ₀_opt.toHasLaw
  have hφ_l2_grad : ∀ ε > 0, ∫ x : E, ‖∇ (φ ε) x - ∇ φ₀ x‖ ^ 2 ∂μ ≤ C₁ * ε := fun ε hε ↦ by
    simp_rw [hgrad ε, hgrad₀]
    exact hcost_l2 hε (hφ_raw_pair ε hε) (hφ_raw_schr ε hε)
  obtain ⟨R, _, hR_pos, hK_sub, hμ_ball, _, _, _, _, _⟩ :=
    exists_ball_large_measure_and_bump μ hK
  obtain ⟨C_grad, hC_grad_pos, hgrad_cb⟩ :=
    uniform_gradient_rate_of_hessian_and_l2_bound μ ν hV_cd.continuous
      ((isGibbsDensityMeasure_iff V μ).mp hμ_dens) hL_pos hC₁_pos hA2
      hφ₀_cd' hφ₀_mem hφ₀_grad_mem hφ₀_mean hφ₀_push hν_sq
      (fun x ↦ by rw [hd2_₀]; exact hφ₀_hess x)
      hφ_cd hφ_mem hφ_grad_mem hφ_mean
      (fun ε hε x ↦ by rw [hd2_ε ε hε]; exact hφ_raw_hess ε hε x)
      hφ_pair hφ_schr hφ_l2_grad (isCompact_closedBall (0 : E) R)
  have hpot_l2 : ∀ ε > 0, ∫ x : E, (φ ε x - φ₀ x) ^ 2 ∂μ ≤ (cP * C₁) * ε := fun ε hε ↦ by
    have hd_grad_mem : MemLp (∇ (φ ε - φ₀)) 2 μ := by
      have heq : ∇ (φ ε - φ₀) = ∇ (φ ε) - ∇ φ₀ := funext fun x ↦
        gradient_sub_apply ((hφ_cd ε hε).differentiable (by norm_num)).differentiableAt
          (hφ₀_cd'.differentiable (by norm_num)).differentiableAt
      rw [heq]; exact (hφ_grad_mem ε hε).sub hφ₀_grad_mem
    exact l2_potential_le_of_poincare hcP hPoincare hφ₀_cd' hφ₀_int hφ₀_mean
      (hφ_cd ε hε) ((hφ_mem ε hε).integrable one_le_two) (hφ_mean ε hε)
      ((hφ_mem ε hε).sub hφ₀_mem) hd_grad_mem (hφ_l2_grad ε hε)
  obtain ⟨C_pot, hC_pot_pos, hpot_K⟩ :=
    uniform_potential_rate_of_gradient_rate_and_l2_bound μ (mul_pos hcP hC₁_pos) hC_grad_pos
      hR_pos hμ_ball hK_sub (hφ₀_cd'.differentiable (by norm_num))
      (fun ε hε ↦ (hφ_cd ε hε).differentiable (by norm_num))
      (fun ε hε ↦ ((hφ_mem ε hε).sub hφ₀_mem).integrable_sq) hpot_l2 hgrad_cb
  exact ⟨φ₀, φ, ψ, C_grad, C_pot, hφ₀_cd', hφ₀_int, hφ₀_mean, hφ₀_opt',
    fun ε hε ↦ ⟨hφ_cd ε hε, hφ_mean ε hε, hφ_pair ε hε, hφ_schr ε hε⟩,
    hC_grad_pos, hC_pot_pos, fun ε hε x hxK ↦
      ⟨hgrad_cb ε hε x (Metric.ball_subset_closedBall (hK_sub hxK)), hpot_K ε hε x hxK⟩⟩

/-- **Uniform $O(\varepsilon^{1/(d+4)})$ convergence rate for entropic gradients on compact
sets.** Let $\mu, \nu \in \mathcal{P}(E)$ satisfy Assumptions (A1)–(A2)
(`SatisfiesAssumptionA1 V W μ ν α β`, `SatisfiesAssumptionA2 μ cP`), let $\varphi_0$ be a
Brenier potential with continuous gradient solving
`IsKantorovichOptimalTransportMap (quadraticCost E) μ ν (∇ φ₀)`, and let
$(\varphi_\varepsilon, \psi_\varepsilon)$ ($\varepsilon > 0$) be continuous entropic potential
pairs (`IsEntropicPotentialPair ε μ ν (φ ε) (ψ ε)`). Then for every compact $K \subseteq E$,
there exists $C_{\mathrm{grad}} > 0$ such that
$$\|\nabla \varphi_\varepsilon(x) - \nabla \varphi_0(x)\| \le
  C_{\mathrm{grad}}\, \varepsilon^{\frac{1}{d+4}}$$
for all $\varepsilon > 0$ and $x \in K$, where $d = \dim_{\mathbb{R}} E$ (requiring neither
Assumption (A3) nor connectedness of `K`). -/
theorem main_theorem_gradients
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {V W : E → ℝ} {μ ν : Measure E} {α β cP : ℝ}
    (hA1 : SatisfiesAssumptionA1 V W μ ν α β)
    (hA2 : SatisfiesAssumptionA2 μ cP)
    {φ₀ : E → ℝ} (hgrad₀_cont : Continuous (∇ φ₀))
    (hφ₀_opt : TauCeti.IsKantorovichOptimalTransportMap (quadraticCost E) μ ν (∇ φ₀))
    {φ ψ : ℝ → E → ℝ} (hφ_cont : ∀ ε > 0, Continuous (φ ε))
    (hφ_pair : ∀ ε > 0, IsEntropicPotentialPair ε μ ν (φ ε) (ψ ε))
    {K : Set E} (hK : IsCompact K) :
    ∃ C_grad > 0, ∀ ε > 0, ∀ x ∈ K,
      ‖∇ (φ ε) x - ∇ φ₀ x‖ ≤ C_grad * ε ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4)) := by
  obtain ⟨_, _, hμ_dens, _, hV_cd, _, _, _, _, _⟩ :=
    (satisfiesAssumptionA1_iff V W μ ν α β).mp hA1
  obtain ⟨hμ2, hν2⟩ := hasFiniteMoment_two_of_A1_A2 hA1 hA2
  obtain ⟨φ₀', φ', ψ', C_grad, _, hφ₀'_cd, _, _, hφ₀'_opt, hspec, hC_grad_pos, _, hrates⟩ :=
    exists_uniform_gradient_and_potential_rate hA1 hA2 hK
  have hgrad₀_eq : ∇ φ₀ = ∇ φ₀' :=
    gradient_eq_of_isKantorovichOptimalTransportMap hμ_dens hV_cd.continuous.measurable hμ2 hν2
      hgrad₀_cont (continuous_gradient_of_contDiff hφ₀'_cd) hφ₀_opt hφ₀'_opt
  refine ⟨C_grad, hC_grad_pos, fun ε hε x hxK ↦ ?_⟩
  have hgradε_eq : ∇ (φ ε) = ∇ (φ' ε) :=
    gradient_eq_of_isEntropicPotentialPair hμ_dens hV_cd.continuous.measurable
      (hφ_pair ε hε) (hspec ε hε).2.2.1 (hφ_cont ε hε) (hspec ε hε).1.continuous
  rw [hgrad₀_eq, hgradε_eq]
  exact (hrates ε hε x hxK).1

/-- **Uniform $O(\varepsilon^{1/(d+4)} + \varepsilon)$ convergence rate for mean-zero
entropic potentials on compact sets.** Under Assumptions (A1)–(A2), a differentiable Brenier
potential $\varphi_0$ with continuous gradient and Kantorovich optimality, continuous entropic
potential pairs $(\varphi_\varepsilon, \psi_\varepsilon)$ ($\varepsilon > 0$), and the
mean-zero normalizations $\int_E \varphi_\varepsilon\,d\mu = \int_E \varphi_0\,d\mu = 0$, for
every compact $K \subseteq E$ there exists $C_{\mathrm{pot}} > 0$ such that
$$|\varphi_\varepsilon(x) - \varphi_0(x)| \le
  C_{\mathrm{pot}}\, (\varepsilon^{\frac{1}{d+4}} + \varepsilon)$$
for all $\varepsilon > 0$ and $x \in K$, where $d = \dim_{\mathbb{R}} E$ (requiring neither
Assumption (A3) nor connectedness of `K`). -/
theorem main_theorem_potentials
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {V W : E → ℝ} {μ ν : Measure E} {α β cP : ℝ}
    (hA1 : SatisfiesAssumptionA1 V W μ ν α β)
    (hA2 : SatisfiesAssumptionA2 μ cP)
    {φ₀ : E → ℝ} (hφ₀_diff : Differentiable ℝ φ₀) (hgrad₀_cont : Continuous (∇ φ₀))
    (hφ₀_mean : ∫ x : E, φ₀ x ∂μ = 0)
    (hφ₀_opt : TauCeti.IsKantorovichOptimalTransportMap (quadraticCost E) μ ν (∇ φ₀))
    {φ ψ : ℝ → E → ℝ} (hφ_cont : ∀ ε > 0, Continuous (φ ε))
    (hφ_mean : ∀ ε > 0, ∫ x : E, φ ε x ∂μ = 0)
    (hφ_pair : ∀ ε > 0, IsEntropicPotentialPair ε μ ν (φ ε) (ψ ε))
    {K : Set E} (hK : IsCompact K) :
    ∃ C_pot > 0, ∀ ε > 0, ∀ x ∈ K,
      |φ ε x - φ₀ x| ≤ C_pot * (ε ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4)) + ε) := by
  obtain ⟨_, _, hμ_dens, _, hV_cd, _, _, _, _, _⟩ :=
    (satisfiesAssumptionA1_iff V W μ ν α β).mp hA1
  obtain ⟨hμ2, hν2⟩ := hasFiniteMoment_two_of_A1_A2 hA1 hA2
  obtain ⟨φ₀', φ', ψ', _, C_pot, hφ₀'_cd, hφ₀'_int, hφ₀'_mean, hφ₀'_opt, hspec, _, hC_pot_pos,
      hrates⟩ := exists_uniform_gradient_and_potential_rate hA1 hA2 hK
  obtain ⟨c₀, hc₀⟩ := eq_add_const_of_isKantorovichOptimalTransportMap hμ_dens
    hV_cd.continuous.measurable hμ2 hν2 hφ₀_diff (hφ₀'_cd.differentiable (by norm_num))
    hgrad₀_cont (continuous_gradient_of_contDiff hφ₀'_cd) hφ₀_opt hφ₀'_opt
  have hc₀_zero : c₀ = 0 := by
    have hmean := hφ₀_mean
    rw [hc₀, integral_add hφ₀'_int (integrable_const c₀), hφ₀'_mean, zero_add,
      integral_const, probReal_univ, one_smul] at hmean
    exact hmean
  have hφ₀_eq : φ₀ = φ₀' := by rw [hc₀, hc₀_zero]; ext x; simp
  refine ⟨C_pot, hC_pot_pos, fun ε hε x hxK ↦ ?_⟩
  obtain ⟨cε, hcε⟩ := eq_add_const_of_isEntropicPotentialPair hμ_dens
    hV_cd.continuous.measurable (hφ_pair ε hε) (hspec ε hε).2.2.1
    (hφ_cont ε hε) (hspec ε hε).1.continuous
  obtain ⟨_, _, _, _, _, hφ'_int, _, _⟩ :=
    (isEntropicPotentialPair_iff ε μ ν (φ' ε) (ψ' ε)).mp (hspec ε hε).2.2.1
  have hcε_zero : cε = 0 := by
    have hmean := hφ_mean ε hε
    rw [hcε, integral_add hφ'_int (integrable_const cε), (hspec ε hε).2.1, zero_add,
      integral_const, probReal_univ, one_smul] at hmean
    exact hmean
  have hφε_eq : φ ε = φ' ε := by rw [hcε, hcε_zero]; ext y; simp
  rw [hφ₀_eq, hφε_eq]
  exact (hrates ε hε x hxK).2

end Papers.arxiv_2502_00084
