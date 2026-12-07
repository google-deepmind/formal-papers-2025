module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Yang, Yi Zhou, Zhaosong Lu, "Nested
   Stochastic Algorithm for Generalized Sinkhorn distance-Regularized Distributionally Robust
   Optimization", arXiv:2503.22923v2, https://arxiv.org/abs/2503.22923v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22923.InnerSGD
public import Papers.arxiv_2503_22923.OuterSGD

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# End-to-End Nested SGD Convergence and Total Complexity (`O(ε⁻⁸)` and `O(ε⁻⁶)`)

Explicit inner sub-solver output measure and estimator, end-to-end nested SGD stationarity
guarantees without abstract inner-accuracy hypotheses, the unit-batch
$\mathcal{O}(\varepsilon^{-8})$ total sample complexity bound, and the large-inner-batch
$\mathcal{O}(\varepsilon^{-6})$ iteration complexity bound for `arXiv:2503.22923v2` under standard
Lean axioms (see `JointBatchSGD` for the repaired joint $(\zeta, \xi)$-minibatch
$\mathcal{O}(\varepsilon^{-4})$ analysis).

## Main declarations

* `Papers.arxiv_2503_22923.innerUniformMeasure`, `Papers.arxiv_2503_22923.alg1OutputMeasure`,
  `Papers.arxiv_2503_22923.alg1Estimator`, `Papers.arxiv_2503_22923.continuous_alg1Estimator`,
  `Papers.arxiv_2503_22923.measurable_alg1Estimator`,
  `Papers.arxiv_2503_22923.measurable_alg1Estimator_joint`,
  `Papers.arxiv_2503_22923.memLp_alg1Estimator`,
  `Papers.arxiv_2503_22923.integrable_innerGradExact_alg1Estimator_sq`,
  `Papers.arxiv_2503_22923.integral_innerGradExact_alg1Estimator_sq`.
* `Papers.arxiv_2503_22923.innerGradExact_alg1Estimator_sq_le_of_large_batch`,
  `Papers.arxiv_2503_22923.nestedSgd_end_to_end`,
  `Papers.arxiv_2503_22923.nestedSgd_total_complexity`,
  `Papers.arxiv_2503_22923.nestedSgd_large_inner_batch_end_to_end`,
  `Papers.arxiv_2503_22923.nestedSgd_large_inner_batch_complexity`.

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Algorithm `\ref{alg1}` and Corollary `\ref{thm: innersgd}`: `innerUniformMeasure`,
  `alg1OutputMeasure`, `alg1Estimator`, `integral_innerGradExact_alg1Estimator_sq`.
* Remark `\ref{remark: large batch size for inner problem}`, Theorem
  `\ref{thm: convergenestsgd}`, and Corollary `\ref{thm: total complexity bound}` ($B = 1$
  single-$\zeta$ case): `innerGradExact_alg1Estimator_sq_le_of_large_batch`,
  `nestedSgd_end_to_end`, `nestedSgd_total_complexity`, `nestedSgd_large_inner_batch_end_to_end`,
  `nestedSgd_large_inner_batch_complexity`.

## Formalization Notes

In Corollary `\ref{thm: total complexity bound}` (and Lemma `\ref{thm: boundedmoment3}`), drawing
a single outer sample $\zeta \sim \mathbb{P}$ per step leaves the $(\zeta, \hat{\eta})$-variance
unreduced, giving $\mathcal{O}(\varepsilon^{-8})$ samples for $B = \tilde{B} = 1$
(`nestedSgd_total_complexity`) and $\mathcal{O}(\varepsilon^{-6})$ iterations with large inner
batches (`nestedSgd_large_inner_batch_complexity`). The repaired joint $(\zeta, \xi)$-minibatch
$\mathcal{O}(\varepsilon^{-4})$ analysis is formalized in `Papers.arxiv_2503_22923.JointBatchSGD`.
-/

public section
noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_22923

/-! ### Uniform iterate measure and inner sub-solver stochastic oracle -/

/-- Uniform probability measure over the first `D` step indices `{0, ..., D - 1}`. -/
def innerUniformMeasure (D : ℕ) : Measure ℕ :=
  (D : ℝ≥0∞)⁻¹ • ∑ d ∈ Finset.range D, Measure.dirac d

/-- Definitional unfolding of `innerUniformMeasure`. -/
theorem innerUniformMeasure_def (D : ℕ) :
    innerUniformMeasure D = (D : ℝ≥0∞)⁻¹ • ∑ d ∈ Finset.range D, Measure.dirac d := by rfl

private lemma sum_range_dirac_univ (D : ℕ) :
    (∑ d ∈ Finset.range D, (Measure.dirac d : Measure ℕ)) Set.univ = (D : ℝ≥0∞) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, FunLike.coe_add, Pi.add_apply, ih,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, Nat.cast_succ]

/-- When `1 ≤ D`, `innerUniformMeasure D` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_innerUniformMeasure {D : ℕ} (hD : 1 ≤ D) :
    IsProbabilityMeasure (innerUniformMeasure D) :=
  ⟨by rw [innerUniformMeasure_def, smul_apply, smul_eq_mul, sum_range_dirac_univ]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top D)⟩

/-- `innerUniformMeasure D` is a probability measure whenever `D ≠ 0`. -/
instance instIsProbabilityMeasure_innerUniformMeasure (D : ℕ) [NeZero D] :
    IsProbabilityMeasure (innerUniformMeasure D) :=
  isProbabilityMeasure_innerUniformMeasure (Nat.one_le_iff_ne_zero.mpr (NeZero.ne D))

/-- `innerUniformMeasure D` is always a finite measure on `ℕ`. -/
instance instIsFiniteMeasure_innerUniformMeasure (D : ℕ) :
    IsFiniteMeasure (innerUniformMeasure D) := by
  rcases eq_or_ne D 0 with rfl | hD
  · rw [innerUniformMeasure_def]; simp only [Finset.range_zero, Finset.sum_empty, smul_zero]
    infer_instance
  · have : NeZero D := ⟨hD⟩; infer_instance

private lemma integrable_sum_range_dirac {E' : Type*} [NormedAddCommGroup E'] (D : ℕ)
    (g : ℕ → E') :
    Integrable g (∑ d ∈ Finset.range D, (Measure.dirac d : Measure ℕ)) := by
  induction D with
  | zero => simp [integrable_zero_measure]
  | succ D ih => rw [Finset.sum_range_succ]; exact ih.add_measure (integrable_dirac (by simp))

private lemma integral_sum_range_dirac {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] (D : ℕ) (g : ℕ → E') :
    ∫ d, g d ∂(∑ d ∈ Finset.range D, (Measure.dirac d : Measure ℕ)) =
      ∑ d ∈ Finset.range D, g d := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, integral_add_measure (integrable_sum_range_dirac D g)
      (integrable_dirac (by simp)), ih, integral_dirac, Finset.sum_range_succ]

private lemma integrable_innerUniformMeasure {E' : Type*} [NormedAddCommGroup E']
    (D : ℕ) (g : ℕ → E') : Integrable g (innerUniformMeasure D) := by
  rcases eq_or_ne D 0 with rfl | hD
  · rw [innerUniformMeasure_def]; simp [integrable_zero_measure]
  · rw [innerUniformMeasure_def]
    exact (integrable_sum_range_dirac D g).smul_measure
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hD))

/-- Bochner integral against `innerUniformMeasure D` equals the average over `Finset.range D`. -/
theorem integral_innerUniformMeasure {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] (D : ℕ) (g : ℕ → E') :
    ∫ d, g d ∂innerUniformMeasure D = (D : ℝ)⁻¹ • ∑ d ∈ Finset.range D, g d := by
  rcases eq_or_ne D 0 with rfl | hD
  · rw [innerUniformMeasure_def]; simp
  · rw [innerUniformMeasure_def, integral_smul_measure, integral_sum_range_dirac,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Real-valued integral against `innerUniformMeasure D` as a scalar average over `range D`. -/
theorem integral_innerUniformMeasure_real (D : ℕ) (g : ℕ → ℝ) :
    ∫ d, g d ∂innerUniformMeasure D = (D : ℝ)⁻¹ * ∑ d ∈ Finset.range D, g d := by
  rw [integral_innerUniformMeasure, smul_eq_mul]

/-- Product measure on the random step index and inner mini-batch trajectory. -/
def alg1OutputMeasure {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (D B' : ℕ) :
    Measure (ℕ × (ℕ → Fin B' → Ω)) := (innerUniformMeasure D).prod (innerTrajMeasure ν B')

/-- Definitional unfolding of `alg1OutputMeasure`. -/
theorem alg1OutputMeasure_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (D B' : ℕ) :
    alg1OutputMeasure ν D B' = (innerUniformMeasure D).prod (innerTrajMeasure ν B') := by rfl

/-- `alg1OutputMeasure ν D B'` is a probability measure whenever `D ≠ 0` and `ν` is a probability
measure. -/
instance instIsProbabilityMeasure_alg1OutputMeasure {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (D B' : ℕ) [NeZero D] :
    IsProbabilityMeasure (alg1OutputMeasure ν D B') := by
  rw [alg1OutputMeasure_def]; infer_instance

/-- `alg1OutputMeasure ν D B'` is a finite measure whenever `ν` is a probability measure. -/
instance instIsFiniteMeasure_alg1OutputMeasure {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (D B' : ℕ) :
    IsFiniteMeasure (alg1OutputMeasure ν D B') := by rw [alg1OutputMeasure_def]; infer_instance

/-- Stochastic inner-minimizer estimator returning the inner iterate at a sampled step index. -/
def alg1Estimator {E Ω : Type*} (lam beta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (η₀ : E → Ω → ℝ) (α : ℝ) {B' : ℕ}
    (x : E) (ζ : Ω) (ω : ℕ × (ℕ → Fin B' → Ω)) : ℝ :=
  innerSgdIterate lam beta ell c fStarDeriv x ζ (η₀ x ζ) α ω.2 ω.1

/-- Definitional unfolding of `alg1Estimator`. -/
theorem alg1Estimator_def {E Ω : Type*} (lam beta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (η₀ : E → Ω → ℝ) (α : ℝ) {B' : ℕ} :
    alg1Estimator (B' := B') lam beta ell c fStarDeriv η₀ α =
      fun x ζ ω ↦ innerSgdIterate lam beta ell c fStarDeriv x ζ (η₀ x ζ) α ω.2 ω.1 := by rfl

/-- Evaluation of `alg1Estimator` at `(x, ζ, ω)`. -/
@[simp] theorem alg1Estimator_apply {E Ω : Type*} (lam beta : ℝ) (ell : E → Ω → ℝ)
    (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (η₀ : E → Ω → ℝ) (α : ℝ) {B' : ℕ}
    (x : E) (ζ : Ω) (ω : ℕ × (ℕ → Fin B' → Ω)) :
    alg1Estimator lam beta ell c fStarDeriv η₀ α x ζ ω =
      innerSgdIterate lam beta ell c fStarDeriv x ζ (η₀ x ζ) α ω.2 ω.1 := by rfl

section Regularity

variable {E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P ν : Measure Ω} {lam beta G L M sigma delta : ℝ} {ell : E → Ω → ℝ}
  {gradEll : E → Ω → E} {c : Ω → Ω → ℝ} {fStar fStarDeriv : ℝ → ℝ}

private lemma continuous_fStarDeriv_alg1
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) :
    Continuous fStarDeriv := by
  have hf := hasSmoothMonotoneConj_iff.1 (assumption1_iff.1 hA1).2.2.2.1
  exact (LipschitzWith.of_dist_le_mul (K := ⟨M, hf.1.le⟩) fun u v ↦ by
    rw [Real.dist_eq]; exact hf.2.2.2.1 u v).continuous

private lemma abs_fStarDeriv_div_le
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (a b η : ℝ) :
    |fStarDeriv ((a - lam * b - η) / (lam * beta))| ≤
      |fStarDeriv 0| + M * (lam * beta)⁻¹ * (|a| + lam * |b| + |η|) := by
  obtain ⟨hl, hb, _, hf, _⟩ := assumption1_iff.1 hA1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1; have hp := mul_pos hl hb
  have hLip := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.1 ((a - lam * b - η) / (lam * beta)) 0
  rw [sub_zero, abs_div, abs_of_pos hp] at hLip
  have h2 := abs_sub a (lam * b); rw [abs_mul, abs_of_pos hl] at h2
  have htri : |a - lam * b - η| ≤ |a| + lam * |b| + |η| := by linarith [abs_sub (a - lam * b) η]
  linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htri hp.le) hM.le,
    abs_sub_abs_le_abs_sub (fStarDeriv ((a - lam * b - η) / (lam * beta))) (fStarDeriv 0),
    show M * ((|a| + lam * |b| + |η|) / (lam * beta)) =
      M * (lam * beta)⁻¹ * (|a| + lam * |b| + |η|) by ring]

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `alg1Estimator` in the outer decision variable `x` for fixed `(ζ, ω)`. -/
theorem continuous_alg1Estimator
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {η₀ : E → Ω → ℝ} (hη₀_cont : ∀ ζ, Continuous (fun x ↦ η₀ x ζ)) (α : ℝ) {B' : ℕ} :
    ∀ (ζ : Ω) (ω : ℕ × (ℕ → Fin B' → Ω)),
      Continuous (fun x ↦ alg1Estimator lam beta ell c fStarDeriv η₀ α (B' := B') x ζ ω) := by
  intro ζ ⟨d, ξs⟩; simp only [alg1Estimator_apply]
  have hf_cont := continuous_fStarDeriv_alg1 hA1
  have hL := hasLipschitzSmoothLoss_iff.1 (assumption1_iff.1 hA1).2.2.1
  have hell_cont : ∀ ξ, Continuous (fun x ↦ ell x ξ) := fun ξ ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal G) fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal G hL.1.le] using
        hL.2.2.1 ξ x y).continuous
  induction d with
  | zero => simp only [innerSgdIterate_zero]; exact hη₀_cont ζ
  | succ d ih =>
    simp_rw [innerSgdIterate_succ, innerMiniBatchGrad_def]
    exact ih.sub (continuous_const.mul (continuous_const.sub (continuous_const.mul
      (continuous_finset_sum_real Finset.univ fun i _ ↦ hf_cont.comp
        ((((hell_cont (ξs d i)).sub continuous_const).sub ih).div_const (lam * beta))))))

private lemma measurable_innerSgdIterate_comp {α : Type*} [MeasurableSpace α]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {x : E} (hell : Measurable (ell x)) (hc : Measurable (Function.uncurry c))
    {z : α → Ω} (hz : Measurable z) {η₀ : α → ℝ} (hη₀ : Measurable η₀)
    {B' : ℕ} {ξs : α → ℕ → Fin B' → Ω} (hξs : Measurable ξs) (α_step : ℝ) (d : ℕ) :
    Measurable (fun a ↦
      innerSgdIterate lam beta ell c fStarDeriv x (z a) (η₀ a) α_step (ξs a) d) := by
  have hfm := (continuous_fStarDeriv_alg1 hA1).measurable
  induction d with
  | zero => simp only [innerSgdIterate_zero]; exact hη₀
  | succ d ih =>
    simp_rw [innerSgdIterate_succ, innerMiniBatchGrad_def]
    refine ih.sub (measurable_const.mul (measurable_const.sub (measurable_const.mul ?_)))
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hξ := (measurable_pi_apply i).comp ((measurable_pi_apply d).comp hξs)
    exact hfm.comp
      ((((hell.comp hξ).sub ((hc.comp (hz.prodMk hξ)).const_mul lam)).sub ih).div_const
        (lam * beta))

/-- Joint measurability of `(ζ, ω) ↦ alg1Estimator ... x ζ ω` for every `x : E`. -/
theorem measurable_alg1Estimator
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hell : ∀ x, Measurable (ell x)) (hc : Measurable (Function.uncurry c))
    {η₀ : E → Ω → ℝ} (hη₀_meas : ∀ x, Measurable (η₀ x)) (α : ℝ) {B' : ℕ} :
    ∀ x : E, Measurable
      (Function.uncurry (alg1Estimator lam beta ell c fStarDeriv η₀ α (B' := B') x)) := by
  intro x
  have hm_swap : Measurable (fun r : ℕ × (Ω × (ℕ → Fin B' → Ω)) ↦
      innerSgdIterate lam beta ell c fStarDeriv x r.2.1 (η₀ x r.2.1) α r.2.2 r.1) :=
    measurable_from_prod_countable_right fun d ↦
      measurable_innerSgdIterate_comp hA1 (hell x) hc measurable_fst
        ((hη₀_meas x).comp measurable_fst) measurable_snd α d
  exact hm_swap.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

private lemma memLp_innerSgdIterate_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {x : E} (hell : Measurable (ell x)) (hc : Measurable (Function.uncurry c))
    {z : α → Ω} (hz : Measurable z) {η₀ : α → ℝ} (hη₀_meas : Measurable η₀)
    (hη₀_mem : MemLp η₀ 2 μ) {B' : ℕ} {ξs : α → ℕ → Fin B' → Ω} (hξs : Measurable ξs)
    (hell_mem : ∀ d i, MemLp (fun a ↦ ell x (ξs a d i)) 2 μ)
    (hc_mem : ∀ d i, MemLp (fun a ↦ c (z a) (ξs a d i)) 2 μ) (α_step : ℝ) (d : ℕ) :
    MemLp (fun a ↦ innerSgdIterate lam beta ell c fStarDeriv x (z a) (η₀ a) α_step (ξs a) d)
      2 μ := by
  induction d with
  | zero => simp only [innerSgdIterate_zero]; exact hη₀_mem
  | succ d ih =>
    rcases Nat.eq_zero_or_pos B' with rfl | _
    · exact (ih.sub (memLp_const α_step)).ae_eq
        (Eventually.of_forall fun a ↦ by simp [innerSgdIterate_succ, innerMiniBatchGrad_def])
    · have hstep_mem : ∀ i : Fin B', MemLp (fun a ↦ fStarDeriv
          ((ell x (ξs a d i) - lam * c (z a) (ξs a d i) -
            innerSgdIterate lam beta ell c fStarDeriv x (z a) (η₀ a) α_step (ξs a) d) /
            (lam * beta))) 2 μ := fun i ↦ by
        let K' := M * (lam * beta)⁻¹
        have hξm := (measurable_pi_apply i).comp ((measurable_pi_apply d).comp hξs)
        have hm_t := (continuous_fStarDeriv_alg1 hA1).measurable.comp
          ((((hell.comp hξm).sub ((hc.comp (hz.prodMk hξm)).const_mul lam)).sub
            (measurable_innerSgdIterate_comp hA1 hell hc hz hη₀_meas hξs α_step d)).div_const
            (lam * beta))
        refine (((memLp_const |fStarDeriv 0|).add
          ((((hell_mem d i).norm.add ((hc_mem d i).norm.const_mul lam)).add ih.norm).const_mul
            K'))).mono' hm_t.aestronglyMeasurable (Eventually.of_forall fun a ↦ ?_)
        have hbd := abs_fStarDeriv_div_le hA1 (ell x (ξs a d i)) (c (z a) (ξs a d i))
          (innerSgdIterate lam beta ell c fStarDeriv x (z a) (η₀ a) α_step (ξs a) d)
        simp only [Pi.add_apply, Real.norm_eq_abs]; dsimp only [K']; linarith
      have hmb_mem : MemLp (fun a ↦ innerMiniBatchGrad lam beta ell c fStarDeriv x (z a)
          (innerSgdIterate lam beta ell c fStarDeriv x (z a) (η₀ a) α_step (ξs a) d) (ξs a d))
          2 μ :=
        ((memLp_const (1 : ℝ)).sub ((memLp_finsetSum' Finset.univ fun i _ ↦
          hstep_mem i).const_mul (B' : ℝ)⁻¹)).ae_eq
          (Eventually.of_forall fun a ↦ by simp [innerMiniBatchGrad_def])
      exact (ih.sub (hmb_mem.const_mul α_step)).ae_eq
        (Eventually.of_forall fun a ↦ (innerSgdIterate_succ _ _ _ _ _ _ _ _ _ _ _).symm)

private lemma measurePreserving_traj_eval [IsProbabilityMeasure ν] (B' d : ℕ) (i : Fin B') :
    MeasurePreserving (fun ξs : ℕ → Fin B' → Ω ↦ ξs d i) (innerTrajMeasure ν B') ν := by
  rw [innerTrajMeasure_def]
  have hev : MeasurePreserving (Function.eval i) (innerBatchMeasure ν B') ν := by
    rw [innerBatchMeasure_def]; exact measurePreserving_eval (fun _ : Fin B' ↦ ν) i
  exact hev.comp (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ innerBatchMeasure ν B') d)

/-- Square-integrability of `(ζ, ω) ↦ alg1Estimator ... x ζ ω` on
`P.prod (alg1OutputMeasure ν D B')` for every `x : E`. -/
theorem memLp_alg1Estimator [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    (hell : ∀ x, Measurable (ell x)) (hc : Measurable (Function.uncurry c))
    {η₀ : E → Ω → ℝ} (hη₀_meas : ∀ x, Measurable (η₀ x))
    (hη₀_mem : ∀ x, MemLp (η₀ x) 2 P) (α : ℝ) (D B' : ℕ) :
    ∀ x : E, MemLp (fun q : Ω × (ℕ × (ℕ → Fin B' → Ω)) ↦
      alg1Estimator lam beta ell c fStarDeriv η₀ α (B' := B') x q.1 q.2) 2
      (P.prod (alg1OutputMeasure ν D B')) := by
  intro x
  have hc_prod : MemLp (Function.uncurry c) 2 (P.prod ν) := by
    obtain ⟨_, hdel, _, hcv, hcp⟩ := assumption2_iff.1 hA2
    have hdiff_mem : ∀ ξ : Ω, MemLp (fun q : Ω × Ω ↦ (c q.1 ξ - c q.2 ξ)) 2 (P.prod P) :=
      fun ξ ↦ ((hcp ξ).1.comp_measurePreserving measurePreserving_fst).sub
        ((hcp ξ).1.comp_measurePreserving measurePreserving_snd)
    have hm_diff : Measurable (fun r : Ω × (Ω × Ω) ↦ (c r.2.1 r.1 - c r.2.2 r.1) ^ 2) :=
      ((hc.comp (measurable_snd.fst.prodMk measurable_fst)).sub
        (hc.comp (measurable_snd.snd.prodMk measurable_fst))).pow_const 2
    have hlin_diff : ∫⁻ q : Ω × Ω, ∫⁻ ξ : Ω,
        ENNReal.ofReal ((c q.1 ξ - c q.2 ξ) ^ 2) ∂ν ∂(P.prod P) ≤
        ENNReal.ofReal (2 * delta ^ 2) := by
      have hm_swap : AEMeasurable (fun r : Ω × (Ω × Ω) ↦
          ENNReal.ofReal ((c r.2.1 r.1 - c r.2.2 r.1) ^ 2)) (ν.prod (P.prod P)) :=
        (ENNReal.measurable_ofReal.comp hm_diff).aemeasurable
      rw [← lintegral_prod_symm _ hm_swap, lintegral_prod _ hm_swap]
      calc ∫⁻ ξ : Ω, ∫⁻ q : Ω × Ω, ENNReal.ofReal ((c q.1 ξ - c q.2 ξ) ^ 2) ∂(P.prod P) ∂ν
          ≤ ∫⁻ _ : Ω, ENNReal.ofReal (2 * delta ^ 2) ∂ν := by
            refine lintegral_mono fun ξ ↦ ?_
            have hint2 : Integrable (fun q : Ω × Ω ↦ (c q.1 ξ - c q.2 ξ) ^ 2) (P.prod P) := by
              simpa [Real.norm_eq_abs, sq_abs] using (hdiff_mem ξ).integrable_sq
            rw [← ofReal_integral_eq_lintegral_ofReal hint2
              (Eventually.of_forall fun _ ↦ sq_nonneg _), ← var_comp_real (hcp ξ).1]
            exact ENNReal.ofReal_le_ofReal (by linarith [(hcp ξ).2])
        _ = ENNReal.ofReal (2 * delta ^ 2) := by simp
    have hm_l : AEMeasurable (fun s : Ω × (Ω × Ω) ↦
        ENNReal.ofReal ((c s.2.1 s.2.2 - c s.1 s.2.2) ^ 2)) (P.prod (P.prod ν)) :=
      (ENNReal.measurable_ofReal.comp
        (((hc.comp (measurable_snd.fst.prodMk measurable_snd.snd)).sub
          (hc.comp (measurable_fst.prodMk measurable_snd.snd))).pow_const 2)).aemeasurable
    have hfin_lt : (∫⁻ ζ₀ : Ω, ∫⁻ r : Ω × Ω,
        ENNReal.ofReal ((c r.1 r.2 - c ζ₀ r.2) ^ 2) ∂(P.prod ν) ∂P) < ⊤ := by
      let e : (Ω × (Ω × Ω)) ≃ᵐ ((Ω × Ω) × Ω) :=
        { toFun := fun s ↦ ((s.2.1, s.1), s.2.2)
          invFun := fun w ↦ (w.1.2, (w.1.1, w.2))
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          measurable_toFun := (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd
          measurable_invFun := measurable_fst.snd.prodMk
            (measurable_fst.fst.prodMk measurable_snd) }
      have hmp_e : MeasurePreserving e (P.prod (P.prod ν)) ((P.prod P).prod ν) := by
        have h1 : MeasurePreserving MeasurableEquiv.prodAssoc
            ((P.prod P).prod ν) (P.prod (P.prod ν)) :=
          ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
        have h2 : MeasurePreserving (Prod.map Prod.swap id)
            ((P.prod P).prod ν) ((P.prod P).prod ν) :=
          Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)
        have he_eq : (e : Ω × (Ω × Ω) → (Ω × Ω) × Ω) =
            Prod.map Prod.swap id ∘ MeasurableEquiv.prodAssoc.symm := funext fun ⟨_, _, _⟩ ↦ rfl
        rw [he_eq]
        exact h2.comp (MeasurePreserving.symm MeasurableEquiv.prodAssoc h1)
      have hm_q_meas : Measurable (fun w : (Ω × Ω) × Ω ↦
          ENNReal.ofReal ((c w.1.1 w.2 - c w.1.2 w.2) ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          (((hc.comp (measurable_fst.fst.prodMk measurable_snd)).sub
            (hc.comp (measurable_fst.snd.prodMk measurable_snd))).pow_const 2)
      have h_use : ∫⁻ q : Ω × (Ω × Ω),
          ENNReal.ofReal ((c q.2.1 q.2.2 - c q.1 q.2.2) ^ 2) ∂(P.prod (P.prod ν)) ≤
          ENNReal.ofReal (2 * delta ^ 2) := by
        have hm_comp : ∫⁻ q : Ω × (Ω × Ω),
            ENNReal.ofReal ((c (e q).1.1 (e q).2 - c (e q).1.2 (e q).2) ^ 2)
              ∂(P.prod (P.prod ν)) =
            ∫⁻ w : (Ω × Ω) × Ω, ENNReal.ofReal ((c w.1.1 w.2 - c w.1.2 w.2) ^ 2)
              ∂((P.prod P).prod ν) := by
          rw [← hmp_e.map_eq, lintegral_map hm_q_meas e.measurable]
        calc ∫⁻ q : Ω × (Ω × Ω),
              ENNReal.ofReal ((c q.2.1 q.2.2 - c q.1 q.2.2) ^ 2) ∂(P.prod (P.prod ν))
            = ∫⁻ w : (Ω × Ω) × Ω, ENNReal.ofReal ((c w.1.1 w.2 - c w.1.2 w.2) ^ 2)
                ∂((P.prod P).prod ν) := by simpa [e] using hm_comp
          _ = ∫⁻ q : Ω × Ω, ∫⁻ ξ : Ω, ENNReal.ofReal ((c q.1 ξ - c q.2 ξ) ^ 2) ∂ν
                ∂(P.prod P) := lintegral_prod _ hm_q_meas.aemeasurable
          _ ≤ ENNReal.ofReal (2 * delta ^ 2) := hlin_diff
      rw [← lintegral_prod _ hm_l]
      exact lt_of_le_of_lt h_use ENNReal.ofReal_lt_top
    have hae_lt : ∀ᵐ ζ₀ ∂P, (∫⁻ r : Ω × Ω,
        ENNReal.ofReal ((c r.1 r.2 - c ζ₀ r.2) ^ 2) ∂(P.prod ν)) < ⊤ :=
      ae_lt_top' (AEMeasurable.lintegral_prod_right' hm_l) hfin_lt.ne
    obtain ⟨ζ₀, hζ₀⟩ := hae_lt.exists
    have hdiff_memLp : MemLp (fun r : Ω × Ω ↦ c r.1 r.2 - c ζ₀ r.2) 2 (P.prod ν) := by
      refine (memLp_two_iff_integrable_sq_norm ?_).2 ?_
      · exact ((hc.sub (hc.comp (measurable_const.prodMk measurable_snd))).stronglyMeasurable
          |>.aestronglyMeasurable)
      · refine ⟨((hc.sub (hc.comp (measurable_const.prodMk measurable_snd))).norm.pow_const
            2).aestronglyMeasurable, ?_⟩
        refine (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).2 ?_
        simpa only [Real.norm_eq_abs, sq_abs] using hζ₀
    have hcζ₀ : MemLp (fun r : Ω × Ω ↦ c ζ₀ r.2) 2 (P.prod ν) :=
      (hcv ζ₀).1.comp_measurePreserving measurePreserving_snd
    exact (hdiff_memLp.add hcζ₀).ae_eq (Eventually.of_forall fun r ↦ by simp [Function.uncurry])
  rw [alg1OutputMeasure_def]
  let μU := innerUniformMeasure D; let μT := innerTrajMeasure ν B'
  have hmp1 : MeasurePreserving MeasurableEquiv.prodAssoc ((μU.prod P).prod μT)
      (μU.prod (P.prod μT)) := ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have hmp2 : MeasurePreserving (Prod.map Prod.swap id) ((P.prod μU).prod μT)
      ((μU.prod P).prod μT) := Measure.measurePreserving_swap.prod (MeasurePreserving.id μT)
  have hmp3 : MeasurePreserving MeasurableEquiv.prodAssoc ((P.prod μU).prod μT)
      (P.prod (μU.prod μT)) := ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have hmp := hmp1.comp (hmp2.comp (MeasurePreserving.symm MeasurableEquiv.prodAssoc hmp3))
  let H : ℕ × (Ω × (ℕ → Fin B' → Ω)) → ℝ := fun r ↦
    innerSgdIterate lam beta ell c fStarDeriv x r.2.1 (η₀ x r.2.1) α r.2.2 r.1
  have hmH : Measurable H := measurable_from_prod_countable_right fun d ↦
    measurable_innerSgdIterate_comp hA1 (hell x) hc measurable_fst
      ((hη₀_meas x).comp measurable_fst) measurable_snd α d
  have hH_mem : MemLp H 2 (μU.prod (P.prod μT)) := by
    refine (memLp_two_iff_integrable_sq_norm hmH.aestronglyMeasurable).2 ?_
    rw [integrable_prod_iff (hmH.norm.pow_const 2).aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun d ↦ ?_, integrable_innerUniformMeasure D _⟩
    have hmd := memLp_innerSgdIterate_comp hA1 (hell x) hc measurable_fst
      ((hη₀_meas x).comp measurable_fst) ((hη₀_mem x).comp_measurePreserving
        (measurePreserving_fst (μ := P) (ν := μT))) measurable_snd
      (fun k i ↦ ((assumption2_iff.1 hA2).2.2.1 x).1.comp_measurePreserving
        ((measurePreserving_traj_eval B' k i).comp measurePreserving_snd))
      (fun k i ↦ hc_prod.comp_measurePreserving
        ((MeasurePreserving.id P).prod (measurePreserving_traj_eval B' k i))) α d
    exact (memLp_two_iff_integrable_sq_norm hmd.aestronglyMeasurable).1 hmd
  exact (hH_mem.comp_measurePreserving hmp).ae_eq
    (Eventually.of_forall fun ⟨ζ, d, ξs⟩ ↦ by simp [H, MeasurableEquiv.prodAssoc])

/-- Joint measurability of `(x, ζ, ω) ↦ alg1Estimator ... x ζ ω` when `E` is finite-dimensional
with its Borel `σ`-algebra. -/
theorem measurable_alg1Estimator_joint [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hell : ∀ x, Measurable (ell x)) (hc : Measurable (Function.uncurry c))
    {η₀ : E → Ω → ℝ} (hη₀_cont : ∀ ζ, Continuous (fun x ↦ η₀ x ζ))
    (hη₀_meas : ∀ x, Measurable (η₀ x)) (α : ℝ) {B' : ℕ} :
    Measurable (fun q : E × Ω × (ℕ × (ℕ → Fin B' → Ω)) ↦
      alg1Estimator lam beta ell c fStarDeriv η₀ α (B' := B') q.1 q.2.1 q.2.2) := by
  classical
  have hg_cont : ∀ z : Ω × (ℕ × (ℕ → Fin B' → Ω)),
      Continuous (fun x : E ↦ alg1Estimator lam beta ell c fStarDeriv η₀ α x z.1 z.2) :=
    fun z ↦ continuous_alg1Estimator hA1 hη₀_cont α z.1 z.2
  have hg_meas : ∀ x : E,
      Measurable (fun z : Ω × (ℕ × (ℕ → Fin B' → Ω)) ↦
        alg1Estimator lam beta ell c fStarDeriv η₀ α x z.1 z.2) :=
    fun x ↦ measurable_alg1Estimator hA1 hell hc hη₀_meas α x
  have hF : StronglyMeasurable (Prod.fst : E × Ω × (ℕ × (ℕ → Fin B' → Ω)) → E) :=
    measurable_fst.stronglyMeasurable
  refine measurable_of_tendsto_metrizable
    (f := fun n (q : E × Ω × (ℕ × (ℕ → Fin B' → Ω))) ↦
      alg1Estimator lam beta ell c fStarDeriv η₀ α (hF.approx n q) q.2.1 q.2.2)
    (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun q ↦
      (hg_cont q.2).continuousAt.tendsto.comp (hF.tendsto_approx q))
  have hsum : (fun q : E × Ω × (ℕ × (ℕ → Fin B' → Ω)) ↦
        alg1Estimator lam beta ell c fStarDeriv η₀ α (hF.approx n q) q.2.1 q.2.2) =
      fun q ↦ ∑ e ∈ (hF.approx n).range,
        ((hF.approx n) ⁻¹' {e}).indicator
          (fun q' ↦ alg1Estimator lam beta ell c fStarDeriv η₀ α e q'.2.1 q'.2.2) q := by
    ext q
    rw [Finset.sum_indicator_eq_sum_filter]
    have hmem : hF.approx n q ∈ (hF.approx n).range := SimpleFunc.mem_range_self _ q
    have hflt : Finset.filter (fun e ↦ q ∈ (hF.approx n) ⁻¹' {e}) (hF.approx n).range =
        {hF.approx n q} := by
      ext e
      simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hmem, h.symm⟩⟩
    rw [hflt, Finset.sum_singleton]
  rw [hsum]
  exact Finset.measurable_sum _ fun e _ ↦
    ((hg_meas e).comp measurable_snd).indicator ((hF.approx n).measurableSet_fiber e)

/-- Integrability of the squared exact inner gradient evaluated at `alg1Estimator`. -/
theorem integrable_innerGradExact_alg1Estimator_sq [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hc : Measurable (Function.uncurry c)) (η₀ : E → Ω → ℝ) (α : ℝ) (D B' : ℕ) :
    ∀ (x : E) (ζ : Ω), Integrable (fun ω : ℕ × (ℕ → Fin B' → Ω) ↦
      innerGradExact ν lam beta ell c fStarDeriv x ζ
        (alg1Estimator lam beta ell c fStarDeriv η₀ α (B' := B') x ζ ω) ^ 2)
      (alg1OutputMeasure ν D B') := by
  intro x ζ; rw [alg1OutputMeasure_def]
  have hlip := hasLipschitzGrad_dualInnerObj (P := P) hA1 ζ x
  have hm_d : ∀ d, Measurable (fun ξs : ℕ → Fin B' → Ω ↦
      innerSgdIterate lam beta ell c fStarDeriv x ζ (η₀ x ζ) α ξs d) := fun d ↦
    measurable_innerSgdIterate_comp hA1 (hell x) hc measurable_const measurable_const
      measurable_id α d
  have hm : Measurable (fun ω : ℕ × (ℕ → Fin B' → Ω) ↦
      innerGradExact ν lam beta ell c fStarDeriv x ζ
        (alg1Estimator lam beta ell c fStarDeriv η₀ α (B' := B') x ζ ω) ^ 2) :=
    (hlip.continuous_grad.measurable.comp (measurable_from_prod_countable_right hm_d)).pow_const 2
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun d ↦ ?_, integrable_innerUniformMeasure D _⟩
  have hη : MemLp (fun ξs : ℕ → Fin B' → Ω ↦
      innerSgdIterate lam beta ell c fStarDeriv x ζ (η₀ x ζ) α ξs d) 2 (innerTrajMeasure ν B') :=
    memLp_innerSgdIterate_comp hA1 (hell x) hc measurable_const measurable_const
      (memLp_const (η₀ x ζ)) measurable_id
      (fun k i ↦ ((assumption2_iff.1 hA2).2.2.1 x).1.comp_measurePreserving
        (measurePreserving_traj_eval B' k i))
      (fun k i ↦ ((assumption2_iff.1 hA2).2.2.2.1 ζ).1.comp_measurePreserving
        (measurePreserving_traj_eval B' k i)) α d
  let g0 := |innerGradExact ν lam beta ell c fStarDeriv x ζ 0|
  have hg_mem : MemLp (fun ξs : ℕ → Fin B' → Ω ↦ innerGradExact ν lam beta ell c fStarDeriv
      x ζ (innerSgdIterate lam beta ell c fStarDeriv x ζ (η₀ x ζ) α ξs d)) 2
      (innerTrajMeasure ν B') := by
    refine ((memLp_const g0).add (hη.norm.const_mul (M * (lam * beta)⁻¹))).mono'
      (hlip.continuous_grad.measurable.comp (hm_d d)).aestronglyMeasurable
      (Eventually.of_forall fun ξs ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have h1 := hlip.lipschitz (innerSgdIterate lam beta ell c fStarDeriv x ζ (η₀ x ζ) α ξs d) 0
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    dsimp only [g0]; linarith [abs_sub_abs_le_abs_sub
      (innerGradExact ν lam beta ell c fStarDeriv x ζ
        (innerSgdIterate lam beta ell c fStarDeriv x ζ (η₀ x ζ) α ξs d))
      (innerGradExact ν lam beta ell c fStarDeriv x ζ 0)]
  exact hg_mem.integrable_sq

/-- Expected squared inner gradient of `alg1Estimator` equals the average over `range D`. -/
theorem integral_innerGradExact_alg1Estimator_sq [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hc : Measurable (Function.uncurry c)) (η₀ : E → Ω → ℝ) (α : ℝ) (D B' : ℕ) (x : E) (ζ : Ω) :
    ∫ ω, innerGradExact ν lam beta ell c fStarDeriv x ζ
        (alg1Estimator lam beta ell c fStarDeriv η₀ α (B' := B') x ζ ω) ^ 2
        ∂alg1OutputMeasure ν D B' =
      (D : ℝ)⁻¹ * ∑ d ∈ Finset.range D, ∫ ξs, innerGradExact ν lam beta ell c fStarDeriv x ζ
        (innerSgdIterate lam beta ell c fStarDeriv x ζ (η₀ x ζ) α ξs d) ^ 2
        ∂innerTrajMeasure ν B' := by
  have hint := integrable_innerGradExact_alg1Estimator_sq hA1 hA2 hell hc η₀ α D B' x ζ
  rw [alg1OutputMeasure_def] at hint ⊢
  rw [integral_prod _ hint, integral_innerUniformMeasure_real]; rfl

end Regularity

/-! ### End-to-end stationarity and large-inner-batch complexity (`B = 1`) -/

section EndToEndSingleOuter

private lemma nat_ceil_max_div_le {a b ε : ℝ} {p q : ℕ} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hpq : p ≤ q) :
    ((max 1 (Nat.ceil (max (a / ε ^ p) (b / ε ^ q))) : ℕ) : ℝ) ≤ (max a b + 1) / ε ^ q := by
  have hεq1 : ε ^ q ≤ 1 := pow_le_one₀ hε.le hε1
  have hεqp : ε ^ q ≤ ε ^ p := pow_le_pow_of_le_one hε.le hε1 hpq
  have h0 : 0 ≤ max (a / ε ^ p) (b / ε ^ q) := le_trans (by positivity) (le_max_left _ _)
  have hceil : ((max 1 (Nat.ceil (max (a / ε ^ p) (b / ε ^ q))) : ℕ) : ℝ) ≤
      max (a / ε ^ p) (b / ε ^ q) + 1 := by
    rcases le_or_gt (Nat.ceil (max (a / ε ^ p) (b / ε ^ q))) 1 with hc1 | hc1
    · rw [max_eq_left hc1, Nat.cast_one]
      linarith
    · rw [max_eq_right hc1.le]
      exact (Nat.ceil_lt_add_one h0).le
  have hm1 : a / ε ^ p ≤ max a b / ε ^ q := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right (le_max_left a b) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hεqp (ha.trans (le_max_left a b)))
  have hm2 : b / ε ^ q ≤ max a b / ε ^ q :=
    div_le_div_of_nonneg_right (le_max_right a b) (by positivity)
  linarith [max_le hm1 hm2, (one_le_div (by positivity)).2 hεq1,
    show (max a b + 1) / ε ^ q = max a b / ε ^ q + 1 / ε ^ q by ring]

variable {E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P ν : Measure Ω} {lam beta G L M sigma delta : ℝ}
  {ell : E → Ω → ℝ} {gradEll : E → Ω → E} {c : Ω → Ω → ℝ} {fStar fStarDeriv : ℝ → ℝ}

/-- Large-batch inner SGD oracle error bound `(ε / G)^2` for `alg1Estimator`. -/
theorem innerGradExact_alg1Estimator_sq_le_of_large_batch [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hc : Measurable (Function.uncurry c)) (η₀ : ℝ) {ε deltaHat : ℝ} (hε : 0 < ε)
    (hΔ_in : ∀ x ζ, dualInnerObj ν lam beta ell c fStar ζ x η₀ -
      dualPsi ν lam beta ell c fStar ζ x ≤ deltaHat)
    {B' D : ℕ} (hB'_pos : 0 < B') (hB'_large : G ^ (-2 : ℤ) * (ε / G) ^ (-2 : ℤ) ≤ B')
    (hD1 : 1 ≤ D) (hD_small : 4 * deltaHat * (M * (lam * beta)⁻¹) * G ^ 2 / ε ^ 2 ≤ D)
    (hD_large : 8 * deltaHat * (M * (lam * beta)⁻¹) *
      (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)) *
      G ^ 4 / ε ^ 2 ≤ D) :
    let K' := M * (lam * beta)⁻¹
    let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
    let α := min K'⁻¹ (2 * K' * R2 * G ^ 2)⁻¹
    ∀ x ζ, ∫ ω, innerGradExact ν lam beta ell c fStarDeriv x ζ
        (alg1Estimator lam beta ell c fStarDeriv (fun _ _ ↦ η₀) α (B' := B') x ζ ω) ^ 2
        ∂alg1OutputMeasure ν D B' ≤ (ε / G) ^ 2 := by
  intro K' R2 α x ζ
  rw [integral_innerGradExact_alg1Estimator_sq hA1 hA2 hell hc (fun _ _ ↦ η₀) α D B' x ζ]
  exact innerSgd_large_batch hA1 hA2 (hell x)
    (hc.comp ((measurable_const (a := ζ)).prodMk measurable_id)) η₀ hε (hΔ_in x ζ)
    hB'_pos hB'_large hD1 hD_small hD_large

/-- End-to-end `7 ε^2` stationarity guarantee for nested SGD with unit batches `B = B' = 1`. -/
theorem nestedSgd_end_to_end [FiniteDimensional ℝ E] [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x)) (hc : Measurable (Function.uncurry c))
    (η₀ : ℝ) {ε Δ deltaHat : ℝ} (hε : 0 < ε)
    (hΔ_in : ∀ x ζ, dualInnerObj ν lam beta ell c fStar ζ x η₀ -
      dualPsi ν lam beta ell c fStar ζ x ≤ deltaHat)
    (x₀ : E) (hΔ_out : ∀ y : E, dualOuterObj P ν lam beta ell c fStar x₀ -
      dualOuterObj P ν lam beta ell c fStar y ≤ Δ)
    {D : ℕ} (hD1 : 1 ≤ D) (hD_small : 4 * deltaHat * (M * (lam * beta)⁻¹) * G ^ 2 / ε ^ 2 ≤ D)
    (hD_large : 8 * deltaHat * (M * (lam * beta)⁻¹) *
      (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)) *
      G ^ 4 / ε ^ 4 ≤ D)
    {T : ℕ} (hT1 : 1 ≤ T) (hT_small : 96 * Δ * (G ^ 2 * (lam * beta)⁻¹ * M + L) / ε ^ 2 ≤ T)
    (hT_large : 8 * Δ * (G ^ 2 * (lam * beta)⁻¹ * M + L) *
      outerNoiseConst G M lam beta sigma delta / ε ^ 4 ≤ T) :
    let K' := M * (lam * beta)⁻¹; let K := G ^ 2 * (lam * beta)⁻¹ * M + L
    let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
    let R1 := outerNoiseConst G M lam beta sigma delta
    let α := min K'⁻¹ ((ε / G) ^ 2 / (2 * R2 * K'))
    let γ := min (24 * K)⁻¹ (ε ^ 2 / (2 * K * R1))
    let μ_eta := alg1OutputMeasure ν D 1
    let etaHat := alg1Estimator lam beta ell c fStarDeriv (fun _ _ ↦ η₀) α (B' := 1)
    let traj := nestedSgdTrajMeasure P ν μ_eta 1
    let X := nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X ws t) ∂P‖ ^ 2
          ∂traj ≤ 7 * ε ^ 2 := by
  intro K' K R2 R1 α γ μ_eta etaHat traj X
  have : NeZero D := ⟨by omega⟩
  have hG : 0 < G := (hasLipschitzSmoothLoss_iff.1 (assumption1_iff.1 hA1).2.2.1).1
  have hGne : G ≠ 0 := hG.ne'
  let : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  refine nestedSgd_convergence hA1 hA2 hell hgradEll hc
    (measurable_alg1Estimator_joint hA1 hell hc (fun _ ↦ continuous_const)
      (fun _ ↦ measurable_const) α)
    (integrable_innerGradExact_alg1Estimator_sq hA1 hA2 hell hc (fun _ _ ↦ η₀) α D 1)
    hε (fun x ζ ↦ ?_) x₀ hΔ_out hT1 hT_small hT_large
  rw [integral_innerGradExact_alg1Estimator_sq hA1 hA2 hell hc (fun _ _ ↦ η₀) α D 1 x ζ]
  exact innerSgd_convergence_repaired hA1 hA2 (hell x)
    (hc.comp ((measurable_const (a := ζ)).prodMk measurable_id)) η₀ (div_pos hε hG)
    (hΔ_in x ζ) hD1
    (by rwa [show 4 * deltaHat * (M * (lam * beta)⁻¹) / (ε / G) ^ 2 =
      4 * deltaHat * (M * (lam * beta)⁻¹) * G ^ 2 / ε ^ 2 by field_simp])
      (by rwa [show 8 * deltaHat * (M * (lam * beta)⁻¹) *
        (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)) / (ε / G) ^ 4 =
        8 * deltaHat * (M * (lam * beta)⁻¹) *
        (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)) *
        G ^ 4 / ε ^ 4 by field_simp])

private lemma delta_deltaHat_nonneg [IsProbabilityMeasure P]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {η₀ : ℝ} {Δ deltaHat : ℝ}
    (hΔ_in : ∀ x ζ, dualInnerObj ν lam beta ell c fStar ζ x η₀ -
      dualPsi ν lam beta ell c fStar ζ x ≤ deltaHat)
    (x₀ : E) (hΔ_out : ∀ y : E, dualOuterObj P ν lam beta ell c fStar x₀ -
      dualOuterObj P ν lam beta ell c fStar y ≤ Δ) :
    0 ≤ Δ ∧ 0 ≤ deltaHat := by
  have hΔ0 : 0 ≤ Δ := by simpa only [sub_self] using hΔ_out x₀
  have ⟨ζ₀⟩ : Nonempty Ω := by_contra fun h ↦ by
    rw [not_nonempty_iff] at h
    have h1 : (1 : ℝ≥0∞) = 0 := by
      calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
        _ = P ∅ := by rw [Set.univ_eq_empty_iff.mpr h]
        _ = 0 := measure_empty
    exact one_ne_zero h1
  obtain ⟨ηStar, hmin⟩ := (assumption1_iff.1 hA1).2.2.2.2.2.2.2.1 x₀ ζ₀
  have hΔ_hat := hΔ_in x₀ ζ₀
  rw [dualPsi_eq_of_isMinOn hmin] at hΔ_hat
  have hle0 := hmin (mem_univ η₀)
  dsimp only [Set.mem_ofPred_eq] at hle0
  exact ⟨hΔ0, by linarith⟩

/-- End-to-end total sample complexity bound `O(ε⁻⁸)` for single-`ζ` nested SGD with unit batches
`B = B' = 1` (`0 < ε ≤ 1`): instantiating the inner solver with `alg1Estimator` at depth
`D = max 1 ⌈max(4 Δ̂ K' G² ε⁻², 8 Δ̂ K' R_2 G⁴ ε⁻⁴)⌉` and running
`T = max 1 ⌈max(96 Δ K ε⁻², 8 Δ K R_1 ε⁻⁴)⌉` outer iterations achieves `7 ε^2` stationarity in at
most `(max(96 Δ K, 8 Δ K R_1) + 1) * (max(4 Δ̂ K' G², 8 Δ̂ K' R_2 G⁴) + 3) * ε⁻⁸` stochastic
gradient evaluations. -/
theorem nestedSgd_total_complexity [FiniteDimensional ℝ E] [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x)) (hc : Measurable (Function.uncurry c))
    (η₀ : ℝ) {ε Δ deltaHat : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hΔ_in : ∀ x ζ, dualInnerObj ν lam beta ell c fStar ζ x η₀ -
      dualPsi ν lam beta ell c fStar ζ x ≤ deltaHat)
    (x₀ : E) (hΔ_out : ∀ y : E, dualOuterObj P ν lam beta ell c fStar x₀ -
      dualOuterObj P ν lam beta ell c fStar y ≤ Δ) :
    let K' := M * (lam * beta)⁻¹; let K := G ^ 2 * (lam * beta)⁻¹ * M + L
    let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
    let R1 := outerNoiseConst G M lam beta sigma delta
    let T : ℕ := max 1 (Nat.ceil (max (96 * Δ * K / ε ^ 2) (8 * Δ * K * R1 / ε ^ 4)))
    let D : ℕ := max 1 (Nat.ceil
      (max (4 * deltaHat * K' * G ^ 2 / ε ^ 2) (8 * deltaHat * K' * R2 * G ^ 4 / ε ^ 4)))
    let α := min K'⁻¹ ((ε / G) ^ 2 / (2 * R2 * K'))
    let γ := min (24 * K)⁻¹ (ε ^ 2 / (2 * K * R1))
    let μ_eta := alg1OutputMeasure ν D 1
    let etaHat := alg1Estimator lam beta ell c fStarDeriv (fun _ _ ↦ η₀) α (B' := 1)
    let traj := nestedSgdTrajMeasure P ν μ_eta 1
    let X := nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X ws t) ∂P‖ ^ 2
          ∂traj ≤ 7 * ε ^ 2) ∧
    (((T * (D + 2) : ℕ) : ℝ) ≤
      (max (96 * Δ * K) (8 * Δ * K * R1) + 1) *
        (max (4 * deltaHat * K' * G ^ 2) (8 * deltaHat * K' * R2 * G ^ 4) + 3) *
        ε ^ (-8 : ℤ)) := by
  intro K' K R2 R1 T D α γ μ_eta etaHat traj X
  obtain ⟨hl, hb, hL, hf, _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hL_nn := (hasLipschitzSmoothLoss_iff.1 hL).2.1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  obtain ⟨hsig, hdel, _⟩ := assumption2_iff.1 hA2
  obtain ⟨hΔ0, hΔhat0⟩ := delta_deltaHat_nonneg hA1 hΔ_in x₀ hΔ_out
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hK'_pos : 0 < K' := by dsimp only [K']; positivity
  have hR2_pos : 0 < R2 := by dsimp only [R2]; positivity
  have hR1_pos : 0 < R1 := by dsimp only [R1]; rw [outerNoiseConst_def]; positivity
  have hD_ge : max (4 * deltaHat * K' * G ^ 2 / ε ^ 2)
      (8 * deltaHat * K' * R2 * G ^ 4 / ε ^ 4) ≤ (D : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hT_ge : max (96 * Δ * K / ε ^ 2) (8 * Δ * K * R1 / ε ^ 4) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  refine ⟨nestedSgd_end_to_end hA1 hA2 hell hgradEll hc η₀ hε hΔ_in x₀ hΔ_out
      (le_max_left 1 _) ((le_max_left _ _).trans hD_ge) ((le_max_right _ _).trans hD_ge)
      (le_max_left 1 _) ((le_max_left _ _).trans hT_ge) ((le_max_right _ _).trans hT_ge), ?_⟩
  have hT_le := nat_ceil_max_div_le (a := 96 * Δ * K) (b := 8 * Δ * K * R1)
    (by positivity) (by positivity) hε hε1 (by omega : 2 ≤ 4)
  have hD_le := nat_ceil_max_div_le (a := 4 * deltaHat * K' * G ^ 2)
    (b := 8 * deltaHat * K' * R2 * G ^ 4) (by positivity) (by positivity) hε hε1 (by omega : 2 ≤ 4)
  have hε4_le1 : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε1
  have h2_le : (2 : ℝ) ≤ 2 / ε ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hD2_le : (D : ℝ) + 2 ≤ (max (4 * deltaHat * K' * G ^ 2)
      (8 * deltaHat * K' * R2 * G ^ 4) + 3) / ε ^ 4 := by
    linarith [show (max (4 * deltaHat * K' * G ^ 2) (8 * deltaHat * K' * R2 * G ^ 4) + 3) / ε ^ 4 =
      (max (4 * deltaHat * K' * G ^ 2) (8 * deltaHat * K' * R2 * G ^ 4) + 1) / ε ^ 4 + 2 / ε ^ 4 by
        ring]
  calc ((T * (D + 2) : ℕ) : ℝ) = (T : ℝ) * ((D : ℝ) + 2) := by push_cast; rfl
    _ ≤ ((max (96 * Δ * K) (8 * Δ * K * R1) + 1) / ε ^ 4) *
          ((max (4 * deltaHat * K' * G ^ 2) (8 * deltaHat * K' * R2 * G ^ 4) + 3) / ε ^ 4) :=
        mul_le_mul hT_le hD2_le (by positivity) (by positivity)
    _ = _ := by
        rw [show (-8 : ℤ) = -(8 : ℕ) by rfl, zpow_neg, zpow_natCast, div_mul_div_comm, ← pow_add,
          show (4 + 4 : ℕ) = 8 by rfl, div_eq_mul_inv]

/-- End-to-end `7 ε^2` stationarity guarantee with `B = 1` and large inner batch `B'`. -/
theorem nestedSgd_large_inner_batch_end_to_end [FiniteDimensional ℝ E] [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x)) (hc : Measurable (Function.uncurry c))
    (η₀ : ℝ) {ε Δ deltaHat : ℝ} (hε : 0 < ε)
    (hΔ_in : ∀ x ζ, dualInnerObj ν lam beta ell c fStar ζ x η₀ -
      dualPsi ν lam beta ell c fStar ζ x ≤ deltaHat)
    (x₀ : E) (hΔ_out : ∀ y : E, dualOuterObj P ν lam beta ell c fStar x₀ -
      dualOuterObj P ν lam beta ell c fStar y ≤ Δ)
    {B' D : ℕ} (hB'_pos : 0 < B') (hB'_large : G ^ (-2 : ℤ) * (ε / G) ^ (-2 : ℤ) ≤ B')
    (hD1 : 1 ≤ D) (hD_small : 4 * deltaHat * (M * (lam * beta)⁻¹) * G ^ 2 / ε ^ 2 ≤ D)
    (hD_large : 8 * deltaHat * (M * (lam * beta)⁻¹) *
      (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)) *
      G ^ 4 / ε ^ 2 ≤ D)
    {T : ℕ} (hT1 : 1 ≤ T) (hT_small : 96 * Δ * (G ^ 2 * (lam * beta)⁻¹ * M + L) / ε ^ 2 ≤ T)
    (hT_large : 8 * Δ * (G ^ 2 * (lam * beta)⁻¹ * M + L) *
      outerNoiseConst G M lam beta sigma delta / ε ^ 4 ≤ T) :
    let K' := M * (lam * beta)⁻¹; let K := G ^ 2 * (lam * beta)⁻¹ * M + L
    let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
    let R1 := outerNoiseConst G M lam beta sigma delta
    let α := min K'⁻¹ (2 * K' * R2 * G ^ 2)⁻¹; let γ := min (24 * K)⁻¹ (ε ^ 2 / (2 * K * R1))
    let μ_eta := alg1OutputMeasure ν D B'
    let etaHat := alg1Estimator lam beta ell c fStarDeriv (fun _ _ ↦ η₀) α (B' := B')
    let traj := nestedSgdTrajMeasure P ν μ_eta 1
    let X := nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X ws t) ∂P‖ ^ 2
          ∂traj ≤ 7 * ε ^ 2 := by
  intro K' K R2 R1 α γ μ_eta etaHat traj X
  have : NeZero D := ⟨by omega⟩
  let : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  exact nestedSgd_convergence hA1 hA2 hell hgradEll hc
    (measurable_alg1Estimator_joint hA1 hell hc (fun _ ↦ continuous_const)
      (fun _ ↦ measurable_const) α)
    (integrable_innerGradExact_alg1Estimator_sq hA1 hA2 hell hc (fun _ _ ↦ η₀) α D B')
    hε (innerGradExact_alg1Estimator_sq_le_of_large_batch hA1 hA2 hell hc η₀ hε hΔ_in hB'_pos
      hB'_large hD1 hD_small hD_large)
    x₀ hΔ_out hT1 hT_small hT_large

/-- End-to-end single-`ζ` nested SGD total iteration complexity `T * D = O(ε^(-6))` for
`0 < ε ≤ 1` when `B = 1` and `B' = ⌈G⁻² (ε / G)⁻²⌉`: achieves `7 ε^2` stationarity in at most
`(max(96 Δ K, 8 Δ K R_1) + 1) * (max(4 Δ̂ K' G², 8 Δ̂ K' R_2 G⁴) + 1) * ε^(-6)` outer-times-inner
iterations. -/
theorem nestedSgd_large_inner_batch_complexity [FiniteDimensional ℝ E] [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x)) (hc : Measurable (Function.uncurry c))
    (η₀ : ℝ) {ε Δ deltaHat : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hΔ_in : ∀ x ζ, dualInnerObj ν lam beta ell c fStar ζ x η₀ -
      dualPsi ν lam beta ell c fStar ζ x ≤ deltaHat)
    (x₀ : E) (hΔ_out : ∀ y : E, dualOuterObj P ν lam beta ell c fStar x₀ -
      dualOuterObj P ν lam beta ell c fStar y ≤ Δ) :
    let K' := M * (lam * beta)⁻¹; let K := G ^ 2 * (lam * beta)⁻¹ * M + L
    let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
    let R1 := outerNoiseConst G M lam beta sigma delta
    let B' : ℕ := Nat.ceil (G ^ (-2 : ℤ) * (ε / G) ^ (-2 : ℤ))
    let T : ℕ := max 1 (Nat.ceil (max (96 * Δ * K / ε ^ 2) (8 * Δ * K * R1 / ε ^ 4)))
    let D : ℕ := max 1 (Nat.ceil
      (max (4 * deltaHat * K' * G ^ 2 / ε ^ 2) (8 * deltaHat * K' * R2 * G ^ 4 / ε ^ 2)))
    let α := min K'⁻¹ (2 * K' * R2 * G ^ 2)⁻¹; let γ := min (24 * K)⁻¹ (ε ^ 2 / (2 * K * R1))
    let μ_eta := alg1OutputMeasure ν D B'
    let etaHat := alg1Estimator lam beta ell c fStarDeriv (fun _ _ ↦ η₀) α (B' := B')
    let traj := nestedSgdTrajMeasure P ν μ_eta 1
    let X := nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X ws t) ∂P‖ ^ 2
          ∂traj ≤ 7 * ε ^ 2) ∧
    (((T * D : ℕ) : ℝ) ≤ (max (96 * Δ * K) (8 * Δ * K * R1) + 1) *
      (max (4 * deltaHat * K' * G ^ 2) (8 * deltaHat * K' * R2 * G ^ 4) + 1) * ε ^ (-6 : ℤ)) := by
  intro K' K R2 R1 B' T D α γ μ_eta etaHat traj X
  obtain ⟨hl, hb, hL, hf, _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hL_nn := (hasLipschitzSmoothLoss_iff.1 hL).2.1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  obtain ⟨hsig, hdel, _⟩ := assumption2_iff.1 hA2
  obtain ⟨hΔ0, hΔhat0⟩ := delta_deltaHat_nonneg hA1 hΔ_in x₀ hΔ_out
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hK'_pos : 0 < K' := by dsimp only [K']; positivity
  have hR2_pos : 0 < R2 := by dsimp only [R2]; positivity
  have hR1_pos : 0 < R1 := by dsimp only [R1]; rw [outerNoiseConst_def]; positivity
  have hB'_pos : 0 < B' := Nat.ceil_pos.2 (by positivity)
  have hD_ge : max (4 * deltaHat * K' * G ^ 2 / ε ^ 2)
      (8 * deltaHat * K' * R2 * G ^ 4 / ε ^ 2) ≤ (D : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hT_ge : max (96 * Δ * K / ε ^ 2) (8 * Δ * K * R1 / ε ^ 4) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  refine ⟨nestedSgd_large_inner_batch_end_to_end hA1 hA2 hell hgradEll hc η₀ hε hΔ_in x₀ hΔ_out
      hB'_pos (Nat.le_ceil _) (le_max_left 1 _)
      ((le_max_left _ _).trans hD_ge) ((le_max_right _ _).trans hD_ge)
      (le_max_left 1 _) ((le_max_left _ _).trans hT_ge) ((le_max_right _ _).trans hT_ge), ?_⟩
  have hT_le := nat_ceil_max_div_le (a := 96 * Δ * K) (b := 8 * Δ * K * R1)
    (by positivity) (by positivity) hε hε1 (by omega : 2 ≤ 4)
  have hD_le := nat_ceil_max_div_le (a := 4 * deltaHat * K' * G ^ 2)
    (b := 8 * deltaHat * K' * R2 * G ^ 4) (by positivity) (by positivity) hε hε1 (le_refl 2)
  calc ((T * D : ℕ) : ℝ) = (T : ℝ) * (D : ℝ) := by push_cast; rfl
    _ ≤ ((max (96 * Δ * K) (8 * Δ * K * R1) + 1) / ε ^ 4) *
          ((max (4 * deltaHat * K' * G ^ 2) (8 * deltaHat * K' * R2 * G ^ 4) + 1) / ε ^ 2) :=
        mul_le_mul hT_le hD_le (by positivity) (by positivity)
    _ = _ := by
        rw [show (-6 : ℤ) = -(6 : ℕ) by rfl, zpow_neg, zpow_natCast, div_mul_div_comm, ← pow_add,
          show (4 + 2 : ℕ) = 6 by rfl, div_eq_mul_inv]

end EndToEndSingleOuter

end Papers.arxiv_2503_22923

end
