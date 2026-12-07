module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Narimatsu, Tomoki Yamagami, "A
   study of the Antlion Random Walk", arXiv:2503.12775v3, https://arxiv.org/abs/2503.12775v3, DOI:
   https://doi.org/10.1088/1742-5468/ae0560. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2503_12775.Defs

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Antlion Random Walk: Non-Gaussian Limit and Cramér–von Mises Bounds (`arXiv:2503.12775`)

Formalization of the main non-Gaussian weak-convergence and Cramér–von Mises distance results from
Sections 3.5 and 4 of Akihiro Narimatsu and Tomoki Yamagami, *A study of the Antlion Random Walk*
(`00_paper_antlion.tex`):

- Refutation of the paper's unstandardized/erroneous left-tail bound (`\eqref{susono}`) at
  `α = 1 / 2`, `t = 3`, contrasted with the sharp threshold `-√((1 + α) / (1 - α))` from
  `ProbabilityTheory.IsAntlionRandomWalk.prob_arwStandardized_lt_neg_eq_zero`.
- Proof that for `0 ≤ α < 1`, the standardized Antlion Random Walk `A_t^(α)` does not converge
  weakly to `N(0, 1)` (`\label{thm:weakconv}`).
- Quantitative Riemann-sum convergence of `ProbabilityTheory.approxCvmDist` on `[m₁, m₂]`,
  `L²(ℝ)` integrability of `(cdf μ u - cdf ν u) ^ 2` under finite first moments, and convergence
  of truncated `Set.Icc` integrals to `ProbabilityTheory.measureCvmDist`.
- Explicit counterexample showing weak convergence alone does not imply `measureCvmDist → 0`,
  together with the repaired convergence criterion under uniform first-moment boundedness, and
  divergence of `measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1)` away from `0`.
- Strict exterior-of-support Cramér–von Mises lower bound with the repaired threshold
  `-√((1 + α) / (1 - α))` for `0 < α < 1` and `0 < t`.

## Main declarations

- `ProbabilityTheory.IsAntlionRandomWalk.isProbabilityMeasure_map_arwStandardized`
- `ProbabilityTheory.erratum_susono_counterexample`
- `ProbabilityTheory.not_tendsto_map_arwStandardized_gaussianReal`
- `ProbabilityTheory.thm_weakconv`
- `ProbabilityTheory.abs_approxCvmDist_sub_setIntegral_le`
- `ProbabilityTheory.tendsto_approxCvmDist_setIntegral`
- `ProbabilityTheory.integrable_cdf_sub_sq_of_integrable`
- `ProbabilityTheory.tendsto_setIntegral_Icc_cvmDist`
- `ProbabilityTheory.tendsto_setIntegral_Icc_Ici_cvmDist`
- `ProbabilityTheory.tendsto_setIntegral_Ici_cvmDist`
- `ProbabilityTheory.arwStandardized_integrable`
- `ProbabilityTheory.cvmCounterexampleMeasure`
- `ProbabilityTheory.cvmCounterexampleMeasure_def`
- `ProbabilityTheory.instIsProbabilityMeasureCvmCounterexampleMeasure`
- `ProbabilityTheory.erratum_weakConv_not_tendsto_cvmDist_zero`
- `ProbabilityTheory.tendsto_cvmDist_zero_of_tendsto_of_firstMoment_bdd`
- `ProbabilityTheory.arwStandardized_not_tendsto_cvmDist_zero`
- `ProbabilityTheory.arwStandardized_cvmDist_gt_two_mul_integral`

## Source correspondence

Specification file: `00_paper_antlion.tex`:
- Section 3.5, `\eqref{susono}`: `ProbabilityTheory.erratum_susono_counterexample`
  (contrasted with `ProbabilityTheory.IsAntlionRandomWalk.prob_arwStandardized_lt_neg_eq_zero`).
- Section 3.5, `\label{thm:weakconv}`:
  `ProbabilityTheory.not_tendsto_map_arwStandardized_gaussianReal`,
  `ProbabilityTheory.thm_weakconv`.
- Section 3.5, `\eqref{analyses:eq:acvm}` and numerical approximation / iterated-limit setup:
  `ProbabilityTheory.abs_approxCvmDist_sub_setIntegral_le`,
  `ProbabilityTheory.tendsto_approxCvmDist_setIntegral`,
  `ProbabilityTheory.integrable_cdf_sub_sq_of_integrable`,
  `ProbabilityTheory.tendsto_setIntegral_Icc_cvmDist`,
  `ProbabilityTheory.tendsto_setIntegral_Icc_Ici_cvmDist`,
  `ProbabilityTheory.tendsto_setIntegral_Ici_cvmDist`,
  `ProbabilityTheory.arwStandardized_integrable`.
- Section 3.5, post-`\label{thm:weakconv}` remark:
  `ProbabilityTheory.cvmCounterexampleMeasure`,
  `ProbabilityTheory.erratum_weakConv_not_tendsto_cvmDist_zero`,
  `ProbabilityTheory.tendsto_cvmDist_zero_of_tendsto_of_firstMoment_bdd`,
  `ProbabilityTheory.arwStandardized_not_tendsto_cvmDist_zero`.
- Section 4, exterior-of-support Cramér–von Mises lower bound:
  `ProbabilityTheory.arwStandardized_cvmDist_gt_two_mul_integral` (with repaired support boundary
  `-√((1 + α) / (1 - α))`; the literal `-1 / √(1 - α)` lower bound for the symmetric ARW is
  established separately in `Papers.«arxiv-2503.12775».CvmLowerBound`).

-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Interval Topology unitInterval

namespace Papers.arxiv_2503_12775

namespace ProbabilityTheory

/-! ### 1. Probability-Law Helper and Erratum 2 Counterexample -/

section WeakConvAndErrata

/-- The pushforward law `P.map (arwStandardized X α t)` of a standardized Antlion Random Walk is a
probability measure. -/
theorem IsAntlionRandomWalk.isProbabilityMeasure_map_arwStandardized {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) :
    IsProbabilityMeasure (P.map (arwStandardized X α t)) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  infer_instance

/-- Counterexample refuting the unstandardized tail claim `P(A_t^(α) < -1 / √(1 - α)) = 0` at
`α = 1 / 2` and `t = 3` on the canonical symmetric Antlion Random Walk: the all-negative prefix
`(-1, -1, -1)` gives `A_3 = -√(7 / 3) < -√2 = -1 / √(1 - 1 / 2)` with probability at least
`2⁻¹ ^ 3 = 1 / 8 > 0`, whereas the sharp threshold `-√((1 + α) / (1 - α))` has probability zero
by `ProbabilityTheory.IsAntlionRandomWalk.prob_arwStandardized_lt_neg_eq_zero`. -/
theorem erratum_susono_counterexample :
    (2⁻¹ : ℝ≥0∞) ^ 3 ≤
        arwSeqMeasure ⟨1 / 2, by norm_num⟩
          {ω | arwStandardized (canonArwWalk (1 / 2)) (1 / 2) 3 ω < -1 / √(1 - (1 / 2 : ℝ))} ∧
      0 <
        arwSeqMeasure ⟨1 / 2, by norm_num⟩
          {ω | arwStandardized (canonArwWalk (1 / 2)) (1 / 2) 3 ω < -1 / √(1 - (1 / 2 : ℝ))} := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hwalk := isAntlionRandomWalk_canonArwWalk (1 / 2) p
  have hprob :
      arwSeqMeasure p {ω | ∀ s ∈ Finset.Icc 1 3, canonArwStep s ω = -1} = (2⁻¹ : ℝ≥0∞) ^ 3 :=
    hwalk.prob_steps_prefix_eq_half rfl 3 fun _ _ ↦ Or.inl rfl
  have hsub :
      {ω | ∀ s ∈ Finset.Icc 1 3, canonArwStep s ω = -1} ⊆
        {ω | arwStandardized (canonArwWalk (1 / 2)) (1 / 2) 3 ω < -1 / √(1 - (1 / 2 : ℝ))} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [arwStandardized_apply, hwalk.eq_arwPathSum 3 ω]
    have hsum : arwPathSum (1 / 2 : ℝ) 3 (fun s ↦ canonArwStep s ω) = -(7 / 4) := by
      rw [arwPathSum_congr (η₂ := fun _ ↦ -1) hω]
      rw [arwPathSum_succ (t := 2), arwPathSum_succ (t := 1), arwPathSum_succ (t := 0),
        arwPathSum_zero]
      norm_num
    rw [hsum]
    have hcoef : (1 - (1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ (2 * 3)) = 16 / 21 := by norm_num
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hcoef, hhalf, mul_neg, neg_div, neg_lt_neg_iff]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have hsq1 : (1 / √(1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsq2 : (√(16 / 21 : ℝ) * (7 / 4)) ^ 2 = 7 / 3 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have hle :
      (2⁻¹ : ℝ≥0∞) ^ 3 ≤
        arwSeqMeasure p
          {ω | arwStandardized (canonArwWalk (1 / 2)) (1 / 2) 3 ω < -1 / √(1 - (1 / 2 : ℝ))} :=
    hprob ▸ measure_mono hsub
  exact ⟨hle, lt_of_lt_of_le (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) 3) hle⟩

/-! ### 2. Non-Convergence to the Standard Normal Distribution -/

/-- For `0 ≤ α < 1`, the standardized Antlion Random Walk `arwStandardized X α t` does not
converge weakly to `gaussianReal 0 1` as `t → ∞`. -/
theorem not_tendsto_map_arwStandardized_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ¬ Tendsto
      (fun t : ℕ ↦
        @Measure.toProbabilityMeasure ℝ _ (P.map (arwStandardized X α t))
          (h.isProbabilityMeasure_map_arwStandardized t))
      atTop (𝓝 (Measure.toProbabilityMeasure (gaussianReal 0 1))) := by
  intro htend
  let B : ℝ := √((1 + α) / (1 - α))
  let φ : ℝ → ℝ := fun x ↦ max 0 (min 1 (-B - x))
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x ↦ le_max_left _ _
  have hφ_le_one : ∀ x, φ x ≤ 1 := fun x ↦ max_le zero_le_one (min_le_left _ _)
  let f : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup φ hφ_cont 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg x)]
      exact hφ_le_one x
  have hf_int_zero : ∀ t : ℕ, ∫ x, f x ∂(P.map (arwStandardized X α t)) = 0 := by
    intro t
    have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
    have hm : AEMeasurable (arwStandardized X α t) P :=
      aemeasurable_arwStandardized (h.aemeasurable_walk t) α
    rw [integral_map hm f.continuous.aestronglyMeasurable]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h.ae_abs_arwStandardized_le hα₀ hα₁ t] with ω hω
    have hle : -B ≤ arwStandardized X α t ω := (abs_le.mp hω).1
    change max 0 (min 1 (-B - arwStandardized X α t ω)) = 0
    exact max_eq_left (min_le_of_right_le (by linarith))
  have hf_int_gauss : 0 < ∫ x, f x ∂(gaussianReal 0 1) := by
    have hpos_cdf : 0 < cdf (gaussianReal 0 1) (-B - 1) :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-B - 1)
    have hf_int : Integrable f (gaussianReal 0 1) :=
      Integrable.of_bound f.continuous.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]
          change |φ x| ≤ 1
          rw [abs_of_nonneg (hφ_nonneg x)]
          exact hφ_le_one x)
    have hset_le :
        ∫ x in Set.Iic (-B - 1), f x ∂(gaussianReal 0 1) ≤ ∫ x, f x ∂(gaussianReal 0 1) :=
      setIntegral_le_integral hf_int (ae_of_all _ fun x ↦ hφ_nonneg x)
    have hset_eq :
        ∫ x in Set.Iic (-B - 1), f x ∂(gaussianReal 0 1) = cdf (gaussianReal 0 1) (-B - 1) := by
      have hcongr :
          ∫ x in Set.Iic (-B - 1), f x ∂(gaussianReal 0 1) =
            ∫ _ in Set.Iic (-B - 1), (1 : ℝ) ∂(gaussianReal 0 1) := by
        refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
        rw [Set.mem_Iic] at hx
        change max 0 (min 1 (-B - x)) = 1
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, ← cdf_eq_real]
    linarith
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) f
  have hzero_lim :
      Tendsto (fun t : ℕ ↦ ∫ x, f x ∂(P.map (arwStandardized X α t))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun t ↦ (hf_int_zero t).symm
  have heq : (0 : ℝ) = ∫ x, f x ∂(gaussianReal 0 1) := tendsto_nhds_unique hzero_lim hlim
  linarith

/-- For `0 ≤ α < 1`, the standardized Antlion Random Walk `arwStandardized X α t` does not
converge in distribution to any random variable `Z` with standard normal law `gaussianReal 0 1`. -/
theorem thm_weakconv {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (Q : Measure Ω') (Z : Ω' → ℝ) (hZ : HasLaw Z (gaussianReal 0 1) Q) :
    ¬ Tendsto
      (fun t : ℕ ↦
        @Measure.toProbabilityMeasure ℝ _ (P.map (arwStandardized X α t))
          (h.isProbabilityMeasure_map_arwStandardized t))
      atTop
      (𝓝 (@Measure.toProbabilityMeasure ℝ _ (Q.map Z) (hZ.map_eq ▸ inferInstance))) := by
  intro htend
  refine not_tendsto_map_arwStandardized_gaussianReal h hα₀ hα₁ ?_
  have hsub :
      @Measure.toProbabilityMeasure ℝ _ (Q.map Z) (hZ.map_eq ▸ inferInstance) =
        Measure.toProbabilityMeasure (gaussianReal 0 1) :=
    Subtype.ext hZ.map_eq
  rwa [← hsub]

end WeakConvAndErrata

/-! ### 3. Cramér–von Mises Riemann-Sum and Tail Convergence -/

section CvmConvergence

private theorem cdf_sub_sq_nonneg (μ ν : Measure ℝ) (u : ℝ) :
    0 ≤ (cdf μ u - cdf ν u) ^ 2 :=
  sq_nonneg _

private theorem cdf_sub_sq_le_one (μ ν : Measure ℝ) (u : ℝ) :
    (cdf μ u - cdf ν u) ^ 2 ≤ 1 := by
  have h1 : |cdf μ u - cdf ν u| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [cdf_nonneg μ u, cdf_le_one ν u],
      by linarith [cdf_nonneg ν u, cdf_le_one μ u]⟩
  nlinarith [abs_le.mp h1]

private theorem measurable_cdf_sub_sq (μ ν : Measure ℝ) :
    Measurable (fun u ↦ (cdf μ u - cdf ν u) ^ 2) :=
  ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable).pow_const 2

private theorem intervalIntegrable_cdf_sub_sq (μ ν : Measure ℝ) (a b : ℝ) :
    IntervalIntegrable (fun u ↦ (cdf μ u - cdf ν u) ^ 2) volume a b := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIcc a b)) := ⟨by simp⟩
  refine IntegrableOn.intervalIntegrable ?_
  exact Integrable.of_bound (measurable_cdf_sub_sq μ ν).aestronglyMeasurable.restrict 1
    (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cdf_sub_sq_nonneg μ ν u)]
      exact cdf_sub_sq_le_one μ ν u)

/-- Quantitative Riemann-sum error bound for `approxCvmDist` on a bounded interval `[m₁, m₂]`:
`|approxCvmDist μ ν m₁ m₂ n - ∫ u in Set.Icc m₁ m₂, (cdf μ u - cdf ν u) ^ 2| ≤ 4 * (m₂ - m₁) / n`
for probability measures `μ, ν`, `m₁ < m₂`, and `0 < n`. -/
theorem abs_approxCvmDist_sub_setIntegral_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m₁ m₂ : ℝ} (hm : m₁ < m₂)
    {n : ℕ} (hn : 0 < n) :
    |approxCvmDist μ ν m₁ m₂ n - ∫ u in Set.Icc m₁ m₂, (cdf μ u - cdf ν u) ^ 2| ≤
      4 * (m₂ - m₁) / n := by
  let g : ℝ → ℝ := fun u ↦ (cdf μ u - cdf ν u) ^ 2
  let h : ℝ := (m₂ - m₁) / (n : ℝ)
  let x : ℕ → ℝ := fun k ↦ m₁ + h * (k : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hm) (Nat.cast_pos.mpr hn)
  have hx0 : x 0 = m₁ := by simp [x]
  have hxn : x n = m₂ := by
    simp only [x, h]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
    ring
  have hx_sub : ∀ k : ℕ, x (k + 1) - x k = h := fun k ↦ by
    simp only [x]
    push_cast
    ring
  have hx_le : ∀ k : ℕ, x k ≤ x (k + 1) := fun k ↦ by linarith [hx_sub k, hh_pos]
  have hint_eq :
      ∫ u in Set.Icc m₁ m₂, g u =
        ∑ k ∈ Finset.range n, ∫ u in x k..x (k + 1), g u := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hm.le, ← hx0, ← hxn]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      fun k _ ↦ intervalIntegrable_cdf_sub_sq μ ν (x k) (x (k + 1))).symm
  have happrox_eq :
      approxCvmDist μ ν m₁ m₂ n = ∑ k ∈ Finset.range n, h * g (x (k + 1)) := by
    rw [approxCvmDist_def, Finset.mul_sum]
    have hIcc : Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro hk
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hIcc, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, g, x, h]
  rw [show ∫ u in Set.Icc m₁ m₂, (cdf μ u - cdf ν u) ^ 2 = ∫ u in Set.Icc m₁ m₂, g u from rfl,
    hint_eq, happrox_eq, ← Finset.sum_sub_distrib]
  have hterm :
      ∀ k ∈ Finset.range n,
        |h * g (x (k + 1)) - ∫ u in x k..x (k + 1), g u| ≤
          2 * h * ((cdf μ (x (k + 1)) - cdf μ (x k)) + (cdf ν (x (k + 1)) - cdf ν (x k))) := by
    intro k _
    have hconst : h * g (x (k + 1)) = ∫ _ in x k..x (k + 1), g (x (k + 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hx_sub k]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_cdf_sub_sq μ ν (x k) (x (k + 1)))]
    have hbound :
        ∀ u ∈ Ι (x k) (x (k + 1)),
          ‖g (x (k + 1)) - g u‖ ≤
            2 * ((cdf μ (x (k + 1)) - cdf μ (x k)) + (cdf ν (x (k + 1)) - cdf ν (x k))) := by
      intro u hu
      rw [Set.uIoc_of_le (hx_le k)] at hu
      have hxk_le : x k ≤ u := hu.1.le
      have hu_le : u ≤ x (k + 1) := hu.2
      have hsum_le :
          |(cdf μ (x (k + 1)) - cdf ν (x (k + 1))) + (cdf μ u - cdf ν u)| ≤ 2 := by
        have h1 : |cdf μ (x (k + 1)) - cdf ν (x (k + 1))| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith [cdf_nonneg μ (x (k + 1)), cdf_le_one ν (x (k + 1))],
            by linarith [cdf_nonneg ν (x (k + 1)), cdf_le_one μ (x (k + 1))]⟩
        have h2 : |cdf μ u - cdf ν u| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith [cdf_nonneg μ u, cdf_le_one ν u],
            by linarith [cdf_nonneg ν u, cdf_le_one μ u]⟩
        exact (abs_add_le _ _).trans (by linarith)
      have hdiff_le :
          |(cdf μ (x (k + 1)) - cdf ν (x (k + 1))) - (cdf μ u - cdf ν u)| ≤
            (cdf μ (x (k + 1)) - cdf μ (x k)) + (cdf ν (x (k + 1)) - cdf ν (x k)) := by
        have hrew :
            (cdf μ (x (k + 1)) - cdf ν (x (k + 1))) - (cdf μ u - cdf ν u) =
              (cdf μ (x (k + 1)) - cdf μ u) - (cdf ν (x (k + 1)) - cdf ν u) := by ring
        rw [hrew]
        have hμ_mono : cdf μ (x k) ≤ cdf μ u ∧ cdf μ u ≤ cdf μ (x (k + 1)) :=
          ⟨monotone_cdf μ hxk_le, monotone_cdf μ hu_le⟩
        have hν_mono : cdf ν (x k) ≤ cdf ν u ∧ cdf ν u ≤ cdf ν (x (k + 1)) :=
          ⟨monotone_cdf ν hxk_le, monotone_cdf ν hu_le⟩
        have hμ_abs : |cdf μ (x (k + 1)) - cdf μ u| ≤ cdf μ (x (k + 1)) - cdf μ (x k) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hμ_mono.2)]
          linarith
        have hν_abs : |cdf ν (x (k + 1)) - cdf ν u| ≤ cdf ν (x (k + 1)) - cdf ν (x k) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hν_mono.2)]
          linarith
        exact (abs_sub _ _).trans (add_le_add hμ_abs hν_abs)
      have hsq :
          g (x (k + 1)) - g u =
            ((cdf μ (x (k + 1)) - cdf ν (x (k + 1))) - (cdf μ u - cdf ν u)) *
              ((cdf μ (x (k + 1)) - cdf ν (x (k + 1))) + (cdf μ u - cdf ν u)) := by
        simp only [g]
        ring
      have hnonneg_rhs :
          0 ≤ (cdf μ (x (k + 1)) - cdf μ (x k)) + (cdf ν (x (k + 1)) - cdf ν (x k)) := by
        linarith [monotone_cdf μ (hx_le k), monotone_cdf ν (hx_le k)]
      rw [Real.norm_eq_abs, hsq, abs_mul]
      calc
        |(cdf μ (x (k + 1)) - cdf ν (x (k + 1))) - (cdf μ u - cdf ν u)| *
              |(cdf μ (x (k + 1)) - cdf ν (x (k + 1))) + (cdf μ u - cdf ν u)|
            ≤ ((cdf μ (x (k + 1)) - cdf μ (x k)) + (cdf ν (x (k + 1)) - cdf ν (x k))) * 2 :=
          mul_le_mul hdiff_le hsum_le (abs_nonneg _) hnonneg_rhs
        _ = 2 * ((cdf μ (x (k + 1)) - cdf μ (x k)) + (cdf ν (x (k + 1)) - cdf ν (x k))) := by
          ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hx_le k)), hx_sub k] at hnorm
    linarith
  calc
    |∑ k ∈ Finset.range n, (h * g (x (k + 1)) - ∫ u in x k..x (k + 1), g u)|
        ≤ ∑ k ∈ Finset.range n, |h * g (x (k + 1)) - ∫ u in x k..x (k + 1), g u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n,
          2 * h * ((cdf μ (x (k + 1)) - cdf μ (x k)) + (cdf ν (x (k + 1)) - cdf ν (x k))) :=
      Finset.sum_le_sum hterm
    _ = 2 * h *
          ((∑ k ∈ Finset.range n, (cdf μ (x (k + 1)) - cdf μ (x k))) +
            (∑ k ∈ Finset.range n, (cdf ν (x (k + 1)) - cdf ν (x k)))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 2 * h * ((cdf μ m₂ - cdf μ m₁) + (cdf ν m₂ - cdf ν m₁)) := by
      rw [Finset.sum_range_sub (fun k ↦ cdf μ (x k)),
        Finset.sum_range_sub (fun k ↦ cdf ν (x k)), hx0, hxn]
    _ = 2 * h * (μ.real (Set.Ioc m₁ m₂) + ν.real (Set.Ioc m₁ m₂)) := by
      rw [μ.measureReal_Ioc_eq_cdf_sub hm.le, ν.measureReal_Ioc_eq_cdf_sub hm.le]
    _ ≤ 2 * h * (1 + 1) := by
      have hμ_le : μ.real (Set.Ioc m₁ m₂) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hν_le : ν.real (Set.Ioc m₁ m₂) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      gcongr
    _ = 4 * (m₂ - m₁) / n := by
      simp only [h]
      ring

/-- As `n → ∞`, the Riemann-sum Cramér–von Mises approximation `approxCvmDist μ ν m₁ m₂ n`
converges to `∫ u in Set.Icc m₁ m₂, (cdf μ u - cdf ν u) ^ 2`. -/
theorem tendsto_approxCvmDist_setIntegral {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m₁ m₂ : ℝ} (hm : m₁ < m₂) :
    Tendsto (fun n ↦ approxCvmDist μ ν m₁ m₂ n) atTop
      (𝓝 (∫ u in Set.Icc m₁ m₂, (cdf μ u - cdf ν u) ^ 2)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (m₂ - m₁) / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hn_real : 4 * (m₂ - m₁) / ε < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (le_trans (le_max_left N 1) hn))
  have hle := abs_approxCvmDist_sub_setIntegral_le (μ := μ) (ν := ν) hm hn_pos
  have hlt : 4 * (m₂ - m₁) / (n : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
    have hlt' : 4 * (m₂ - m₁) < ε * (n : ℝ) := by
      rw [div_lt_iff₀ hε] at hn_real
      linarith
    linarith
  exact lt_of_le_of_lt hle hlt

private theorem cdf_le_integral_abs_div_of_neg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) {u : ℝ} (hu : u < 0) :
    cdf μ u ≤ (∫ x, |x| ∂μ) / |u| := by
  have hmarkov : (-u) * μ.real {x : ℝ | -u ≤ |x|} ≤ ∫ x, |x| ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ abs_nonneg x) hμ.norm (-u)
  have hsub : Set.Iic u ⊆ {x : ℝ | -u ≤ |x|} := fun x hx ↦ by
    rw [Set.mem_Iic] at hx
    rw [Set.mem_ofPred_eq]
    have hneg : -u ≤ -x := neg_le_neg hx
    exact hneg.trans (neg_le_abs x)
  have hle : (-u) * cdf μ u ≤ ∫ x, |x| ∂μ := by
    calc
      (-u) * cdf μ u = (-u) * μ.real (Set.Iic u) := by rw [cdf_eq_real]
      _ ≤ (-u) * μ.real {x : ℝ | -u ≤ |x|} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by linarith)
      _ ≤ ∫ x, |x| ∂μ := hmarkov
  have habs_u : |u| = -u := abs_of_neg hu
  rw [habs_u, le_div_iff₀ (by linarith)]
  linarith

private theorem one_sub_cdf_le_integral_abs_div_of_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) {u : ℝ} (hu : 0 < u) :
    1 - cdf μ u ≤ (∫ x, |x| ∂μ) / |u| := by
  have hmarkov : u * μ.real {x : ℝ | u ≤ |x|} ≤ ∫ x, |x| ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ abs_nonneg x) hμ.norm u
  have hsub : Set.Ioi u ⊆ {x : ℝ | u ≤ |x|} := fun x hx ↦ by
    rw [Set.mem_Ioi] at hx
    rw [Set.mem_ofPred_eq]
    exact hx.le.trans (le_abs_self x)
  have hle : u * (1 - cdf μ u) ≤ ∫ x, |x| ∂μ := by
    calc
      u * (1 - cdf μ u) = u * μ.real (Set.Ioi u) := by
        rw [μ.measureReal_Ioi_eq_one_sub_cdf]
      _ ≤ u * μ.real {x : ℝ | u ≤ |x|} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) hu.le
      _ ≤ ∫ x, |x| ∂μ := hmarkov
  have habs_u : |u| = u := abs_of_pos hu
  rw [habs_u, le_div_iff₀ hu]
  linarith

private theorem cdf_sub_sq_le_const_mul_inv_one_add_sq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (id : ℝ → ℝ) μ) (hν : Integrable (id : ℝ → ℝ) ν) (u : ℝ) :
    (cdf μ u - cdf ν u) ^ 2 ≤
      max 2 (2 * (∫ x, |x| ∂μ + ∫ x, |x| ∂ν) ^ 2) * (1 + u ^ 2)⁻¹ := by
  let C : ℝ := ∫ x, |x| ∂μ + ∫ x, |x| ∂ν
  let M : ℝ := max 2 (2 * C ^ 2)
  have hpos_denom : 0 < 1 + u ^ 2 := by positivity
  by_cases hu : |u| ≤ 1
  · have h1u : 1 + u ^ 2 ≤ 2 := by
      have hsq : u ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg u]
      linarith
    have hinv : 1 ≤ 2 * (1 + u ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hpos_denom]
      exact h1u
    have h2M : 2 ≤ M := le_max_left _ _
    have hle_M : 1 ≤ M * (1 + u ^ 2)⁻¹ :=
      hinv.trans (mul_le_mul_of_nonneg_right h2M (by positivity))
    exact (cdf_sub_sq_le_one μ ν u).trans hle_M
  · have hu_gt : 1 < |u| := lt_of_not_ge hu
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hu_gt
      linarith
    have habs_diff : |cdf μ u - cdf ν u| ≤ C / |u| := by
      rcases lt_or_gt_of_ne hu_ne with hneg | hpos
      · have h1 := cdf_le_integral_abs_div_of_neg hμ hneg
        have h2 := cdf_le_integral_abs_div_of_neg hν hneg
        have h3 : |cdf μ u - cdf ν u| ≤ cdf μ u + cdf ν u := by
          rw [abs_le]
          exact ⟨by linarith [cdf_nonneg μ u, cdf_nonneg ν u],
            by linarith [cdf_nonneg μ u, cdf_nonneg ν u]⟩
        calc
          |cdf μ u - cdf ν u| ≤ cdf μ u + cdf ν u := h3
          _ ≤ (∫ x, |x| ∂μ) / |u| + (∫ x, |x| ∂ν) / |u| := add_le_add h1 h2
          _ = C / |u| := by simp only [C, add_div]
      · have h1 := one_sub_cdf_le_integral_abs_div_of_pos hμ hpos
        have h2 := one_sub_cdf_le_integral_abs_div_of_pos hν hpos
        have h3 : |cdf μ u - cdf ν u| ≤ (1 - cdf ν u) + (1 - cdf μ u) := by
          rw [show cdf μ u - cdf ν u = (1 - cdf ν u) - (1 - cdf μ u) from by ring, abs_le]
          exact ⟨by linarith [cdf_le_one μ u, cdf_le_one ν u],
            by linarith [cdf_le_one μ u, cdf_le_one ν u]⟩
        calc
          |cdf μ u - cdf ν u| ≤ (1 - cdf ν u) + (1 - cdf μ u) := h3
          _ ≤ (∫ x, |x| ∂ν) / |u| + (∫ x, |x| ∂μ) / |u| := add_le_add h2 h1
          _ = C / |u| := by simp only [C]; ring
    have hsq_le : (cdf μ u - cdf ν u) ^ 2 ≤ C ^ 2 * (u ^ 2)⁻¹ := by
      have hnonneg : 0 ≤ C / |u| := div_nonneg (add_nonneg
        (integral_nonneg fun _ ↦ abs_nonneg _)
        (integral_nonneg fun _ ↦ abs_nonneg _)) (abs_nonneg u)
      calc
        (cdf μ u - cdf ν u) ^ 2 = |cdf μ u - cdf ν u| ^ 2 := (sq_abs _).symm
        _ ≤ (C / |u|) ^ 2 := by nlinarith [abs_nonneg (cdf μ u - cdf ν u)]
        _ = C ^ 2 * (u ^ 2)⁻¹ := by rw [div_pow, sq_abs, div_eq_mul_inv]
    have h1_lt_sq : 1 < u ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg u]
    have hinv_le : (u ^ 2)⁻¹ ≤ 2 * (1 + u ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) hpos_denom]
      linarith
    have hC2_nonneg : 0 ≤ C ^ 2 := sq_nonneg _
    have hle_M : 2 * C ^ 2 ≤ M := le_max_right _ _
    calc
      (cdf μ u - cdf ν u) ^ 2 ≤ C ^ 2 * (u ^ 2)⁻¹ := hsq_le
      _ ≤ C ^ 2 * (2 * (1 + u ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv_le hC2_nonneg
      _ = (2 * C ^ 2) * (1 + u ^ 2)⁻¹ := by ring
      _ ≤ M * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hle_M (by positivity)

/-- If two probability measures `μ` and `ν` on `ℝ` have finite first moments, then
`u ↦ (cdf μ u - cdf ν u) ^ 2` is Lebesgue integrable on `ℝ`. -/
theorem integrable_cdf_sub_sq_of_integrable {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (id : ℝ → ℝ) μ) (hν : Integrable (id : ℝ → ℝ) ν) :
    Integrable (fun u ↦ (cdf μ u - cdf ν u) ^ 2) := by
  let M : ℝ := max 2 (2 * (∫ x, |x| ∂μ + ∫ x, |x| ∂ν) ^ 2)
  refine (integrable_inv_one_add_sq.const_mul M).mono'
    (measurable_cdf_sub_sq μ ν).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (cdf_sub_sq_nonneg μ ν u)]
  exact cdf_sub_sq_le_const_mul_inv_one_add_sq hμ hν u

/-- As `(m₁, m₂) → (-∞, +∞)`, the truncated integral `∫ u in Set.Icc m₁ m₂, (cdf μ u - cdf ν u) ^ 2`
converges to `measureCvmDist μ ν` whenever `u ↦ (cdf μ u - cdf ν u) ^ 2` is integrable. -/
theorem tendsto_setIntegral_Icc_cvmDist {μ ν : Measure ℝ}
    (h : Integrable (fun u ↦ (cdf μ u - cdf ν u) ^ 2)) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ u in Set.Icc p.1 p.2, (cdf μ u - cdf ν u) ^ 2)
      (atBot ×ˢ atTop) (𝓝 (measureCvmDist μ ν)) := by
  let g : ℝ → ℝ := fun u ↦ (cdf μ u - cdf ν u) ^ 2
  have heq : (fun p : ℝ × ℝ ↦ ∫ u in Set.Icc p.1 p.2, g u) =
      fun p : ℝ × ℝ ↦ ∫ u, (Set.Icc p.1 p.2).indicator g u := by
    ext p
    exact (integral_indicator measurableSet_Icc).symm
  rw [measureCvmDist_def, heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ g u) ?_ ?_ h ?_
  · exact Eventually.of_forall fun p ↦ h.aestronglyMeasurable.indicator measurableSet_Icc
  · refine Eventually.of_forall fun p ↦ ae_of_all _ fun u ↦ ?_
    by_cases hu : u ∈ Set.Icc p.1 p.2 <;> simp [hu, Real.norm_eq_abs, g, sq_nonneg]
  · refine ae_of_all _ fun u ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_le_atBot u).prod_mk (eventually_ge_atTop u)] with p hp
    exact (Set.indicator_of_mem hp g).symm

/-- Inner right-hand limit in the iterated Cramér–von Mises representation: for each fixed left
endpoint `m₁`, `∫ u in Set.Icc m₁ m₂, (cdf μ u - cdf ν u) ^ 2` converges as `m₂ → ∞` to
`∫ u in Set.Ici m₁, (cdf μ u - cdf ν u) ^ 2`. -/
theorem tendsto_setIntegral_Icc_Ici_cvmDist {μ ν : Measure ℝ}
    (h : Integrable (fun u ↦ (cdf μ u - cdf ν u) ^ 2)) (m₁ : ℝ) :
    Tendsto (fun m₂ : ℝ ↦ ∫ u in Set.Icc m₁ m₂, (cdf μ u - cdf ν u) ^ 2)
      atTop (𝓝 (∫ u in Set.Ici m₁, (cdf μ u - cdf ν u) ^ 2)) := by
  let g : ℝ → ℝ := fun u ↦ (cdf μ u - cdf ν u) ^ 2
  have heq : (fun m₂ : ℝ ↦ ∫ u in Set.Icc m₁ m₂, g u) =
      fun m₂ : ℝ ↦ ∫ u, (Set.Icc m₁ m₂).indicator g u := by
    ext m₂
    exact (integral_indicator measurableSet_Icc).symm
  have hlim_eq : ∫ u in Set.Ici m₁, g u = ∫ u, (Set.Ici m₁).indicator g u :=
    (integral_indicator measurableSet_Ici).symm
  rw [heq, hlim_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ g u) ?_ ?_ h ?_
  · exact Eventually.of_forall fun m₂ ↦ h.aestronglyMeasurable.indicator measurableSet_Icc
  · refine Eventually.of_forall fun m₂ ↦ ae_of_all _ fun u ↦ ?_
    by_cases hu : u ∈ Set.Icc m₁ m₂ <;> simp [hu, Real.norm_eq_abs, g, sq_nonneg]
  · refine ae_of_all _ fun u ↦ ?_
    by_cases hu : m₁ ≤ u
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop u] with m₂ hm₂
      have hmem : u ∈ Set.Icc m₁ m₂ := ⟨hu, hm₂⟩
      have hmem1 : u ∈ Set.Ici m₁ := hu
      simp [hmem, hmem1]
    · refine tendsto_const_nhds.congr' ?_
      refine Eventually.of_forall fun m₂ ↦ ?_
      have hnot1 : u ∉ Set.Icc m₁ m₂ := fun hc ↦ hu hc.1
      have hnot2 : u ∉ Set.Ici m₁ := hu
      simp [hnot1, hnot2]

/-- Outer left-hand limit in the iterated Cramér–von Mises representation:
`∫ u in Set.Ici m₁, (cdf μ u - cdf ν u) ^ 2` converges as `m₁ → -∞` to `measureCvmDist μ ν`. -/
theorem tendsto_setIntegral_Ici_cvmDist {μ ν : Measure ℝ}
    (h : Integrable (fun u ↦ (cdf μ u - cdf ν u) ^ 2)) :
    Tendsto (fun m₁ : ℝ ↦ ∫ u in Set.Ici m₁, (cdf μ u - cdf ν u) ^ 2)
      atBot (𝓝 (measureCvmDist μ ν)) := by
  let g : ℝ → ℝ := fun u ↦ (cdf μ u - cdf ν u) ^ 2
  have heq : (fun m₁ : ℝ ↦ ∫ u in Set.Ici m₁, g u) =
      fun m₁ : ℝ ↦ ∫ u, (Set.Ici m₁).indicator g u := by
    ext m₁
    exact (integral_indicator measurableSet_Ici).symm
  rw [measureCvmDist_def, heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ g u) ?_ ?_ h ?_
  · exact Eventually.of_forall fun m₁ ↦ h.aestronglyMeasurable.indicator measurableSet_Ici
  · refine Eventually.of_forall fun m₁ ↦ ae_of_all _ fun u ↦ ?_
    by_cases hu : u ∈ Set.Ici m₁ <;> simp [hu, Real.norm_eq_abs, g, sq_nonneg]
  · refine ae_of_all _ fun u ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot u] with m₁ hm₁
    exact (Set.indicator_of_mem hm₁ g).symm

/-- For every memory parameter `α : ℝ` and time `t : ℕ`, the law `P.map (arwStandardized X α t)`
of a standardized Antlion Random Walk has finite first moment. -/
theorem arwStandardized_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) :
    Integrable (id : ℝ → ℝ) (P.map (arwStandardized X α t)) := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hm : AEMeasurable (arwStandardized X α t) P :=
    aemeasurable_arwStandardized (h.aemeasurable_walk t) α
  rw [integrable_map_measure aestronglyMeasurable_id hm]
  let c : ℝ := √((1 - α ^ 2) / (1 - α ^ (2 * t)))
  let M : ℝ := |c| * ∑ s ∈ Finset.Icc 1 t, |α| ^ (t - s)
  refine Integrable.of_bound hm.aestronglyMeasurable M ?_
  filter_upwards [h.ae_forall_steps_mem] with ω hω
  change |arwStandardized X α t ω| ≤ M
  rw [arwStandardized_apply, h.eq_arwPathSum t ω, abs_mul, arwPathSum_def]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    |∑ s ∈ Finset.Icc 1 t, α ^ (t - s) * ξ s ω|
        ≤ ∑ s ∈ Finset.Icc 1 t, |α ^ (t - s) * ξ s ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s ∈ Finset.Icc 1 t, |α| ^ (t - s) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_pos : 0 < s := (Finset.mem_Icc.mp hs).1
        have hξ : ξ s ω = -1 ∨ ξ s ω = 1 := by
          simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω ⟨s, hs_pos⟩
        rw [abs_mul, abs_pow]
        rcases hξ with h1 | h1 <;> simp [h1]

end CvmConvergence

/-! ### 4. Weak Convergence Does Not Imply Cramér–von Mises Convergence Without Tail Control -/

section WeakConvVsCvm

/-- Counterexample sequence of probability measures on `ℝ`:
`(1 - 1 / (t + 2)) • gaussianReal 0 1 + (1 / (t + 2)) • Measure.dirac (-Real.exp (t + 2))`. -/
noncomputable def cvmCounterexampleMeasure (t : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - 1 / ((t : ℝ) + 2)) • gaussianReal 0 1 +
    ENNReal.ofReal (1 / ((t : ℝ) + 2)) • Measure.dirac (-Real.exp ((t : ℝ) + 2))

/-- Definitional unfolding of `ProbabilityTheory.cvmCounterexampleMeasure`. -/
theorem cvmCounterexampleMeasure_def (t : ℕ) :
    cvmCounterexampleMeasure t =
      ENNReal.ofReal (1 - 1 / ((t : ℝ) + 2)) • gaussianReal 0 1 +
        ENNReal.ofReal (1 / ((t : ℝ) + 2)) • Measure.dirac (-Real.exp ((t : ℝ) + 2)) :=
  rfl

/-- Each `ProbabilityTheory.cvmCounterexampleMeasure t` is a probability measure. -/
instance instIsProbabilityMeasureCvmCounterexampleMeasure (t : ℕ) :
    IsProbabilityMeasure (cvmCounterexampleMeasure t) := by
  refine ⟨?_⟩
  rw [cvmCounterexampleMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one]
  have h0 : 0 ≤ 1 / ((t : ℝ) + 2) := by positivity
  have h1 : 0 ≤ 1 - 1 / ((t : ℝ) + 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  rw [← ENNReal.ofReal_add h1 h0]
  norm_num

private theorem cdf_cvmCounterexampleMeasure (t : ℕ) (u : ℝ) :
    cdf (cvmCounterexampleMeasure t) u =
      (1 - 1 / ((t : ℝ) + 2)) * cdf (gaussianReal 0 1) u +
        (1 / ((t : ℝ) + 2)) * (if -Real.exp ((t : ℝ) + 2) ≤ u then 1 else 0) := by
  have h0 : 0 ≤ 1 / ((t : ℝ) + 2) := by positivity
  have h1 : 0 ≤ 1 - 1 / ((t : ℝ) + 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  rw [cdf_eq_real, measureReal_def, cvmCounterexampleMeasure_def, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h0,
    ← measureReal_def, ← cdf_eq_real, Measure.dirac_apply' _ measurableSet_Iic]
  congr 2
  split_ifs with hle
  · simp [hle]
  · simp [hle]

/-- Counterexample refuting the remark that weak convergence implies `measureCvmDist → 0`:
`cvmCounterexampleMeasure t` converges weakly to `gaussianReal 0 1`, yet its Cramér–von Mises
distance to `gaussianReal 0 1` never converges to `0` (staying at least `1 / 12` for all `t`). -/
theorem erratum_weakConv_not_tendsto_cvmDist_zero :
    Tendsto
        (fun t : ℕ ↦ Measure.toProbabilityMeasure (cvmCounterexampleMeasure t))
        atTop (𝓝 (Measure.toProbabilityMeasure (gaussianReal 0 1))) ∧
      ¬ Tendsto
        (fun t : ℕ ↦ measureCvmDist (cvmCounterexampleMeasure t) (gaussianReal 0 1))
        atTop (𝓝 0) := by
  constructor
  · have : NullSingletonClass ((Measure.toProbabilityMeasure (gaussianReal 0 1) :
        ProbabilityMeasure ℝ) : Measure ℝ) := nullSingletonClass_gaussianReal one_ne_zero
    rw [ProbabilityMeasure.tendsto_iff_tendsto_cdf]
    intro u
    change Tendsto (fun t : ℕ ↦ cdf (cvmCounterexampleMeasure t) u) atTop
      (𝓝 (cdf (gaussianReal 0 1) u))
    simp_rw [cdf_cvmCounterexampleMeasure]
    have ht_inv : Tendsto (fun t : ℕ ↦ 1 / ((t : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_left :
        Tendsto (fun t : ℕ ↦ (1 - 1 / ((t : ℝ) + 2)) * cdf (gaussianReal 0 1) u) atTop
          (𝓝 (cdf (gaussianReal 0 1) u)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_inv).mul_const
        (cdf (gaussianReal 0 1) u)
    have ht_right :
        Tendsto
          (fun t : ℕ ↦ (1 / ((t : ℝ) + 2)) * (if -Real.exp ((t : ℝ) + 2) ≤ u then (1 : ℝ) else 0))
          atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) ht_inv
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      split_ifs
      · simp
      · simp only [abs_zero, mul_zero]
        positivity
    simpa using ht_left.add ht_right
  · intro htend
    have hlow :
        ∀ t : ℕ, (1 / 12 : ℝ) ≤ measureCvmDist (cvmCounterexampleMeasure t) (gaussianReal 0 1) := by
      intro t
      let x : ℝ := (t : ℝ) + 2
      let ε : ℝ := 1 / x
      have hx_ge : 2 ≤ x := by simp [x]
      have hx_pos : 0 < x := by linarith
      have hε_nonneg : 0 ≤ ε := by positivity
      have hμ_int : Integrable (id : ℝ → ℝ) (cvmCounterexampleMeasure t) := by
        rw [cvmCounterexampleMeasure_def]
        refine Integrable.add_measure ?_ ?_
        · exact ((memLp_id_gaussianReal 1).integrable le_rfl).smul_measure ENNReal.ofReal_ne_top
        · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hν_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 1).integrable le_rfl
      have hg_int : Integrable
          (fun u ↦ (cdf (cvmCounterexampleMeasure t) u - cdf (gaussianReal 0 1) u) ^ 2) :=
        integrable_cdf_sub_sq_of_integrable hμ_int hν_int
      have hset_le :
          ∫ u in Set.Icc (-Real.exp x) 0,
              (cdf (cvmCounterexampleMeasure t) u - cdf (gaussianReal 0 1) u) ^ 2 ≤
            measureCvmDist (cvmCounterexampleMeasure t) (gaussianReal 0 1) := by
        rw [measureCvmDist_def]
        exact setIntegral_le_integral hg_int (ae_of_all _ fun u ↦ sq_nonneg _)
      have hmono_int :
          ∫ _ in Set.Icc (-Real.exp x) 0, (ε ^ 2 / 4 : ℝ) ≤
            ∫ u in Set.Icc (-Real.exp x) 0,
              (cdf (cvmCounterexampleMeasure t) u - cdf (gaussianReal 0 1) u) ^ 2 := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          hg_int.integrableOn measurableSet_Icc fun u hu ↦ ?_
        rw [Set.mem_Icc] at hu
        have hc : cdf (cvmCounterexampleMeasure t) u =
            (1 - ε) * cdf (gaussianReal 0 1) u + ε := by
          rw [cdf_cvmCounterexampleMeasure]
          simp [x, ε, hu.1]
        have hΦ : cdf (gaussianReal 0 1) u ≤ 1 / 2 := by
          calc
            cdf (gaussianReal 0 1) u ≤ cdf (gaussianReal 0 1) 0 := monotone_cdf _ hu.2
            _ = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
        have hdiff : ε / 2 ≤ cdf (cvmCounterexampleMeasure t) u - cdf (gaussianReal 0 1) u := by
          rw [hc]
          nlinarith
        nlinarith [show 0 ≤ ε / 2 by positivity]
      have hconst_int :
          ∫ _ in Set.Icc (-Real.exp x) 0, (ε ^ 2 / 4 : ℝ) = Real.exp x * (ε ^ 2 / 4) := by
        rw [setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by linarith [Real.exp_pos x]), sub_neg_eq_add, zero_add]
      have hexp : x ^ 3 / 6 ≤ Real.exp x := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp x hx_pos.le 3
      have hcalc : (1 / 12 : ℝ) ≤ Real.exp x * (ε ^ 2 / 4) := by
        have h1 : (x ^ 3 / 6) * (ε ^ 2 / 4) = x / 24 := by
          simp only [ε]
          field_simp
          ring
        calc
          (1 / 12 : ℝ) = 2 / 24 := by norm_num
          _ ≤ x / 24 := by linarith
          _ = (x ^ 3 / 6) * (ε ^ 2 / 4) := h1.symm
          _ ≤ Real.exp x * (ε ^ 2 / 4) := by gcongr
      linarith
    have hle0 : (1 / 12 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hlow)
    norm_num at hle0

private theorem tendsto_tail_inv_one_add_sq (M : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ u in (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ, M * (1 + u ^ 2)⁻¹)
      atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ ↦ (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ) := fun m n hmn ↦
    Set.compl_subset_compl.mpr <|
      Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn)
  have hinter : (⋂ n : ℕ, (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ) = ∅ := by
    ext u
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_forall, not_not]
    obtain ⟨n, hn⟩ := exists_nat_ge |u|
    exact ⟨n, neg_le.mp ((neg_le_abs u).trans hn), (le_abs_self u).trans hn⟩
  have hlim := Antitone.tendsto_setIntegral (fun _ ↦ measurableSet_Icc.compl) hanti
    (integrable_inv_one_add_sq.const_mul M).integrableOn
  simpa [hinter] using hlim

private theorem cdf_sub_sq_le_on_Icc_of_grid {μ ν : Measure ℝ} {R ε : ℝ} {K : ℕ}
    (hK_pos : 0 < K) (hR_pos : 0 < R)
    (hgrid : ∀ j ∈ Finset.range (K + 1),
      |cdf μ (-R + (2 * R / K) * j) - cdf ν (-R + (2 * R / K) * j)| < ε / (10 * R))
    (hosc : ∀ j < K,
      |cdf ν (-R + (2 * R / K) * (j + 1 : ℕ)) - cdf ν (-R + (2 * R / K) * j)| < ε / (10 * R)) :
    ∀ u ∈ Set.Icc (-R) R, (cdf μ u - cdf ν u) ^ 2 ≤ ε / (5 * R) := by
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  let step : ℝ := 2 * R / K
  let pt : ℕ → ℝ := fun j ↦ -R + step * j
  have hstep_pos : 0 < step := div_pos (by positivity) hK_real
  have hpt_K : pt K = R := by
    simp only [pt, step]
    field_simp [hK_real.ne']
    ring
  have hsum_eps : ε / (10 * R) + ε / (10 * R) = ε / (5 * R) := by ring
  intro u hu
  let j : ℕ := min (K - 1) ⌊(u + R) / step⌋₊
  have hj_lt : j < K := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hK_pos Nat.zero_lt_one)
  have hpt_j_le : pt j ≤ u := by
    by_cases hfl : ⌊(u + R) / step⌋₊ ≤ K - 1
    · dsimp only [j]
      rw [min_eq_right hfl]
      have hfl_le : (⌊(u + R) / step⌋₊ : ℝ) ≤ (u + R) / step :=
        Nat.floor_le (div_nonneg (by linarith [hu.1]) hstep_pos.le)
      have := mul_le_mul_of_nonneg_left hfl_le hstep_pos.le
      rw [mul_div_cancel₀ _ hstep_pos.ne'] at this
      simp only [pt]
      linarith
    · dsimp only [j]
      rw [min_eq_left (Nat.le_of_not_ge hfl)]
      have hk_le : K ≤ ⌊(u + R) / step⌋₊ := by omega
      have h1 : (K : ℝ) ≤ ⌊(u + R) / step⌋₊ := by exact_mod_cast hk_le
      have h2 : (⌊(u + R) / step⌋₊ : ℝ) ≤ (u + R) / step :=
        Nat.floor_le (div_nonneg (by linarith [hu.1]) hstep_pos.le)
      have hlt_K : (K : ℝ) - 1 ≤ (u + R) / step := by linarith
      have hK_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK_pos, Nat.cast_one]
      have := mul_le_mul_of_nonneg_left hlt_K hstep_pos.le
      rw [mul_div_cancel₀ _ hstep_pos.ne'] at this
      simp only [pt, hK_cast]
      linarith
  have hu_le_pt : u ≤ pt (j + 1) := by
    by_cases hfl : ⌊(u + R) / step⌋₊ ≤ K - 1
    · dsimp only [j]
      rw [min_eq_right hfl]
      have hlt := Nat.lt_floor_add_one ((u + R) / step)
      have := mul_lt_mul_of_pos_left hlt hstep_pos
      rw [mul_div_cancel₀ _ hstep_pos.ne'] at this
      simp only [pt]
      push_cast
      linarith
    · dsimp only [j]
      rw [min_eq_left (Nat.le_of_not_ge hfl), Nat.sub_add_cancel hK_pos, hpt_K]
      exact hu.2
  have hj_grid := hgrid j (Finset.mem_range.mpr (hj_lt.trans (Nat.lt_succ_self K)))
  have hj1_grid := hgrid (j + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ hj_lt))
  have hν_osc := hosc j hj_lt
  have h1 : cdf μ u - cdf ν u ≤ ε / (5 * R) := by
    have hmono1 := monotone_cdf μ hu_le_pt
    have hmono2 := monotone_cdf ν hpt_j_le
    have hga := (abs_lt.mp hj1_grid).2
    have hgb := (abs_lt.mp hν_osc).2
    linarith [hsum_eps]
  have h2 : cdf ν u - cdf μ u ≤ ε / (5 * R) := by
    have hmono1 := monotone_cdf ν hu_le_pt
    have hmono2 := monotone_cdf μ hpt_j_le
    have hga := (abs_lt.mp hj_grid).1
    have hgb := (abs_lt.mp hν_osc).2
    linarith [hsum_eps]
  have hsub_le : |cdf μ u - cdf ν u| ≤ ε / (5 * R) := abs_le.mpr ⟨by linarith, h1⟩
  have hle1 : |cdf μ u - cdf ν u| ≤ 1 := abs_le.mpr
    ⟨by linarith [cdf_nonneg μ u, cdf_le_one ν u],
      by linarith [cdf_nonneg ν u, cdf_le_one μ u]⟩
  calc
    (cdf μ u - cdf ν u) ^ 2 = |cdf μ u - cdf ν u| ^ 2 := (sq_abs _).symm
    _ ≤ |cdf μ u - cdf ν u| * 1 := by rw [sq]; exact mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
    _ = |cdf μ u - cdf ν u| := mul_one _
    _ ≤ ε / (5 * R) := hsub_le

/-- Repaired convergence theorem for `measureCvmDist`: if `μs` converges weakly to an atomless
probability measure `ν` with finite first moment, and the first moments `∫ x, |x| ∂(μs i)` are
eventually uniformly bounded (with `Integrable id (μs i)` eventually), then
`measureCvmDist (μs i) ν → 0`. -/
theorem tendsto_cvmDist_zero_of_tendsto_of_firstMoment_bdd {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hl : Tendsto μs l (𝓝 ν))
    (hν_atom : ∀ x : ℝ, (ν : Measure ℝ) {x} = 0)
    (hν_int : Integrable (id : ℝ → ℝ) (ν : Measure ℝ))
    (hμs_int : ∀ᶠ i in l, Integrable (id : ℝ → ℝ) (μs i : Measure ℝ))
    (hμs_bdd : ∃ C : ℝ, ∀ᶠ i in l, ∫ x, |x| ∂(μs i : Measure ℝ) ≤ C) :
    Tendsto (fun i ↦ measureCvmDist (μs i : Measure ℝ) (ν : Measure ℝ)) l (𝓝 0) := by
  obtain ⟨C₀, hC₀⟩ := hμs_bdd
  let C : ℝ := max C₀ 0 + ∫ x, |x| ∂(ν : Measure ℝ)
  let M : ℝ := max 2 (2 * C ^ 2)
  let B : ℝ → ℝ := fun u ↦ M * (1 + u ^ 2)⁻¹
  have hB_int : Integrable B := integrable_inv_one_add_sq.const_mul M
  have hB_tail := tendsto_tail_inv_one_add_sq M
  have : NullSingletonClass (ν : Measure ℝ) := ⟨hν_atom⟩
  have hν_cont : Continuous (cdf (ν : Measure ℝ)) :=
    Measure.continuous_cdf_of_noAtoms (ν : Measure ℝ)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((tendsto_order.1 hB_tail).2 (ε / 2) (by linarith))
  let R : ℕ := max R₀ 1
  have hR_ge_one : (1 : ℝ) ≤ R := by exact_mod_cast le_max_right R₀ 1
  have hR_pos : (0 : ℝ) < R := by linarith
  have hR_tail : ∫ u in (Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ, B u < ε / 2 := hR₀ R (le_max_left R₀ 1)
  have huc : UniformContinuousOn (cdf (ν : Measure ℝ)) (Set.Icc (-(R : ℝ)) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hν_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (10 * R)) (by positivity)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * (R : ℝ) / δ)
  let K : ℕ := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_right K₀ 1)
  have hK_real : 0 < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  let step : ℝ := 2 * (R : ℝ) / K
  have hstep_pos : 0 < step := div_pos (by positivity) hK_real
  have hstep_lt : step < δ := by
    have hK_gt : 2 * (R : ℝ) / δ < K := hK₀.trans_le (Nat.cast_le.mpr (le_max_left K₀ 1))
    dsimp [step]
    rw [div_lt_iff₀ hK_real]
    have hlt' : 2 * (R : ℝ) < δ * K := by rw [div_lt_iff₀ hδ_pos] at hK_gt; linarith
    linarith
  let pt : ℕ → ℝ := fun j ↦ -(R : ℝ) + step * (j : ℝ)
  have hpt_mem : ∀ j ≤ K, pt j ∈ Set.Icc (-(R : ℝ)) R := fun j hj ↦ by
    refine ⟨by simp only [pt]; linarith [mul_nonneg hstep_pos.le (Nat.cast_nonneg j)], ?_⟩
    simp only [pt, step]
    have hj_le : (j : ℝ) ≤ K := Nat.cast_le.mpr hj
    calc
      -(R : ℝ) + 2 * (R : ℝ) / K * j ≤ -(R : ℝ) + 2 * (R : ℝ) / K * K := by gcongr
      _ = R := by field_simp [hK_real.ne']; ring
  have hosc : ∀ j < K, |cdf (ν : Measure ℝ) (pt (j + 1)) - cdf (ν : Measure ℝ) (pt j)| <
      ε / (10 * R) := fun j hj ↦ by
    refine hδ (pt (j + 1)) (hpt_mem (j + 1) hj) (pt j) (hpt_mem j hj.le) ?_
    rw [Real.dist_eq, show pt (j + 1) - pt j = step from by simp [pt]; ring,
      abs_of_pos hstep_pos]
    exact hstep_lt
  have hgrid : ∀ j ∈ Finset.range (K + 1),
      ∀ᶠ i in l, |cdf (μs i : Measure ℝ) (pt j) - cdf (ν : Measure ℝ) (pt j)| <
        ε / (10 * R) := fun j _ ↦
    (Metric.tendsto_nhds.mp (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hl
      (hν_cont.continuousAt (x := pt j)))) (ε / (10 * R)) (by positivity)
  have hgrid_all := (eventually_all_finset (Finset.range (K + 1))).mpr hgrid
  filter_upwards [hμs_int, hC₀, hgrid_all] with i hi_int hi_bdd hi_grid
  have hi_dom : ∀ u : ℝ, (cdf (μs i : Measure ℝ) u - cdf (ν : Measure ℝ) u) ^ 2 ≤ B u := by
    intro u
    have h1 := cdf_sub_sq_le_const_mul_inv_one_add_sq hi_int hν_int u
    have hC_le : ∫ x, |x| ∂(μs i : Measure ℝ) + ∫ x, |x| ∂(ν : Measure ℝ) ≤ C :=
      add_le_add (hi_bdd.trans (le_max_left C₀ 0)) le_rfl
    have hC_nonneg : 0 ≤ ∫ x, |x| ∂(μs i : Measure ℝ) + ∫ x, |x| ∂(ν : Measure ℝ) :=
      add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
    have hM_le :
        max 2 (2 * (∫ x, |x| ∂(μs i : Measure ℝ) + ∫ x, |x| ∂(ν : Measure ℝ)) ^ 2) ≤ M :=
      max_le_max_left 2 (mul_le_mul_of_nonneg_left (by nlinarith) zero_le_two)
    exact h1.trans (mul_le_mul_of_nonneg_right hM_le (by positivity))
  have hbox_unif := cdf_sub_sq_le_on_Icc_of_grid hK_pos hR_pos hi_grid hosc
  have hg_int := integrable_cdf_sub_sq_of_integrable hi_int hν_int
  have hsplit :
      measureCvmDist (μs i : Measure ℝ) (ν : Measure ℝ) =
        (∫ u in Set.Icc (-(R : ℝ)) R,
            (cdf (μs i : Measure ℝ) u - cdf (ν : Measure ℝ) u) ^ 2) +
          ∫ u in (Set.Icc (-(R : ℝ)) R)ᶜ,
            (cdf (μs i : Measure ℝ) u - cdf (ν : Measure ℝ) u) ^ 2 := by
    rw [measureCvmDist_def]
    exact (integral_add_compl measurableSet_Icc hg_int).symm
  have hbox_int :
      ∫ u in Set.Icc (-(R : ℝ)) R,
          (cdf (μs i : Measure ℝ) u - cdf (ν : Measure ℝ) u) ^ 2 ≤ 2 * ε / 5 := by
    have hle_const := setIntegral_mono_on hg_int.integrableOn
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hbox_unif
    have hconst_val : ∫ _ in Set.Icc (-(R : ℝ)) R, (ε / (5 * R) : ℝ) = 2 * ε / 5 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      field_simp [hR_pos.ne']
      ring
    linarith
  have htail_int :
      ∫ u in (Set.Icc (-(R : ℝ)) R)ᶜ,
          (cdf (μs i : Measure ℝ) u - cdf (ν : Measure ℝ) u) ^ 2 < ε / 2 := by
    have hle_B :
        ∫ u in (Set.Icc (-(R : ℝ)) R)ᶜ,
            (cdf (μs i : Measure ℝ) u - cdf (ν : Measure ℝ) u) ^ 2 ≤
          ∫ u in (Set.Icc (-(R : ℝ)) R)ᶜ, B u :=
      setIntegral_mono_on hg_int.integrableOn hB_int.integrableOn
        measurableSet_Icc.compl fun u _ ↦ hi_dom u
    exact lt_of_le_of_lt hle_B hR_tail
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (measureCvmDist_nonneg _ _), hsplit]
  linarith

private theorem cdf_map_eq_zero_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) {R : ℝ}
    (hae : ∀ᵐ ω ∂P, |Y ω| ≤ R) {u : ℝ} (hu : u < -R) :
    cdf (P.map Y) u = 0 := by
  rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hY measurableSet_Iic]
  have hnull : P (Y ⁻¹' Set.Iic u) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
    rw [Set.mem_preimage, Set.mem_Iic] at hω
    rw [Set.mem_ofPred_eq]
    intro habs
    linarith [(abs_le.mp habs).1]
  simp [hnull]

private theorem cdf_map_eq_one_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) {R : ℝ}
    (hae : ∀ᵐ ω ∂P, |Y ω| ≤ R) {u : ℝ} (hu : R ≤ u) :
    cdf (P.map Y) u = 1 := by
  have : IsProbabilityMeasure (P.map Y) := inferInstance
  have hsub : 1 - cdf (P.map Y) u = 0 := by
    rw [← (P.map Y).measureReal_Ioi_eq_one_sub_cdf, measureReal_def,
      Measure.map_apply_of_aemeasurable hY measurableSet_Ioi]
    have hnull : P (Y ⁻¹' Set.Ioi u) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      rw [Set.mem_preimage, Set.mem_Ioi] at hω
      rw [Set.mem_ofPred_eq]
      intro habs
      linarith [(abs_le.mp habs).2]
    simp [hnull]
  linarith

/-- For `0 ≤ α < 1`, the Cramér–von Mises distance between the standardized Antlion Random Walk
`P.map (arwStandardized X α t)` and `gaussianReal 0 1` never converges to `0`. -/
theorem arwStandardized_not_tendsto_cvmDist_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ¬ Tendsto (fun t : ℕ ↦ measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1))
      atTop (𝓝 0) := by
  intro htend
  let B : ℝ := √((1 + α) / (1 - α))
  let c : ℝ := cdf (gaussianReal 0 1) (-B - 2) ^ 2
  have hc_pos : 0 < c :=
    pow_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-B - 2)) 2
  have hlow :
      ∀ t : ℕ, c ≤ measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1) := by
    intro t
    have : IsProbabilityMeasure P := h.isProbabilityMeasure
    have : IsProbabilityMeasure (P.map (arwStandardized X α t)) :=
      h.isProbabilityMeasure_map_arwStandardized t
    have hg_int :
        Integrable
          (fun u ↦ (cdf (P.map (arwStandardized X α t)) u - cdf (gaussianReal 0 1) u) ^ 2) :=
      integrable_cdf_sub_sq_of_integrable (arwStandardized_integrable h t)
        ((memLp_id_gaussianReal 1).integrable le_rfl)
    have hcdf_zero : ∀ u < -B, cdf (P.map (arwStandardized X α t)) u = 0 := fun u hu ↦
      cdf_map_eq_zero_of_ae_abs_le (aemeasurable_arwStandardized (h.aemeasurable_walk t) α)
        (h.ae_abs_arwStandardized_le hα₀ hα₁ t) hu
    have hbox_le :
        c ≤ ∫ u in Set.Icc (-B - 2) (-B - 1),
          (cdf (P.map (arwStandardized X α t)) u - cdf (gaussianReal 0 1) u) ^ 2 := by
      have hconst : c = ∫ _ in Set.Icc (-B - 2) (-B - 1), c := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        ring
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hg_int.integrableOn measurableSet_Icc fun u hu ↦ ?_
      rw [Set.mem_Icc] at hu
      rw [hcdf_zero u (by linarith), zero_sub, neg_sq]
      exact pow_le_pow_left₀ (cdf_nonneg _ _) (monotone_cdf _ hu.1) 2
    have hset_le :
        ∫ u in Set.Icc (-B - 2) (-B - 1),
            (cdf (P.map (arwStandardized X α t)) u - cdf (gaussianReal 0 1) u) ^ 2 ≤
          measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1) := by
      rw [measureCvmDist_def]
      exact setIntegral_le_integral hg_int (ae_of_all _ fun u ↦ sq_nonneg _)
    exact hbox_le.trans hset_le
  have hle0 : c ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hlow)
  linarith

end WeakConvVsCvm

/-! ### 5. Section 4 Exterior-of-Support Cramér–von Mises Lower Bound -/

section ExteriorLowerBound

/-- Strict exterior-of-support Cramér–von Mises lower bound with the repaired support boundary
`-√((1 + α) / (1 - α))`: for `0 < α < 1` and `0 < t`,
`2 * ∫ u in Set.Iic (-√((1 + α) / (1 - α))), cdf (gaussianReal 0 1) u ^ 2 <`
`measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1)`. -/
theorem arwStandardized_cvmDist_gt_two_mul_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 < α) (hα₁ : α < 1) {t : ℕ} (ht : 0 < t) :
    2 * ∫ u in Set.Iic (-√((1 + α) / (1 - α))), cdf (gaussianReal 0 1) u ^ 2 <
      measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1) := by
  let B : ℝ := √((1 + α) / (1 - α))
  let Bt : ℝ := √((1 - α ^ 2) / (1 - α ^ (2 * t))) * ((1 - α ^ t) / (1 - α))
  have hpow_pos : 0 < α ^ t := pow_pos hα₀ t
  have hpow_lt : α ^ t < 1 := pow_lt_one₀ hα₀.le hα₁ ht.ne'
  have h1a : 0 < 1 - α := sub_pos.mpr hα₁
  have h1at : 0 < 1 - α ^ t := sub_pos.mpr hpow_lt
  have h1pat : 0 < 1 + α ^ t := by linarith
  have hsq_factor : 1 - α ^ (2 * t) = (1 - α ^ t) * (1 + α ^ t) := by
    rw [two_mul, pow_add]; ring
  have h1a2t : 0 < 1 - α ^ (2 * t) := by rw [hsq_factor]; exact mul_pos h1at h1pat
  have h1a2 : 0 < 1 - α ^ 2 := by nlinarith
  have hBt_pos : 0 < Bt :=
    mul_pos (Real.sqrt_pos.mpr (div_pos h1a2 h1a2t)) (div_pos h1at h1a)
  have hBt_lt : Bt < B := by
    refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
    have hid : Bt ^ 2 = ((1 + α) / (1 - α)) * ((1 - α ^ t) / (1 + α ^ t)) := by
      simp only [Bt]
      rw [mul_pow, Real.sq_sqrt (div_nonneg h1a2.le h1a2t.le), hsq_factor]
      have h1a_ne : 1 - α ≠ 0 := h1a.ne'
      have h1at_ne : 1 - α ^ t ≠ 0 := h1at.ne'
      have h1pat_ne : 1 + α ^ t ≠ 0 := h1pat.ne'
      field_simp; ring
    have hB_sq : B ^ 2 = (1 + α) / (1 - α) := Real.sq_sqrt (div_nonneg (by linarith) h1a.le)
    rw [hid, hB_sq]
    exact mul_lt_of_lt_one_right (div_pos (by linarith) h1a) ((div_lt_one h1pat).mpr (by linarith))
  let μ : Measure ℝ := P.map (arwStandardized X α t)
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_map_arwStandardized t
  have hm : AEMeasurable (arwStandardized X α t) P :=
    aemeasurable_arwStandardized (h.aemeasurable_walk t) α
  have hae := h.ae_abs_arwStandardized_le_time hα₀.le hα₁ t
  have hcdf_zero : ∀ u < -Bt, cdf μ u = 0 := fun _ hu ↦ cdf_map_eq_zero_of_ae_abs_le hm hae hu
  have hcdf_one : ∀ u ≥ Bt, cdf μ u = 1 := fun _ hu ↦ cdf_map_eq_one_of_ae_abs_le hm hae hu
  let g : ℝ → ℝ := fun u ↦ (cdf μ u - cdf (gaussianReal 0 1) u) ^ 2
  have hg_int : Integrable g :=
    integrable_cdf_sub_sq_of_integrable (arwStandardized_integrable h t)
      ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hdisj : Disjoint (Set.Iio (-Bt)) (Set.Ici Bt) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    rw [Set.mem_Iio] at hu1
    rw [Set.mem_Ici] at hu2
    linarith
  have hunion_le : (∫ u in Set.Iio (-Bt), g u) + (∫ u in Set.Ici Bt, g u) ≤
      measureCvmDist μ (gaussianReal 0 1) := by
    rw [← setIntegral_union hdisj measurableSet_Ici hg_int.integrableOn hg_int.integrableOn,
      measureCvmDist_def]
    exact setIntegral_le_integral hg_int (ae_of_all _ fun u ↦ sq_nonneg _)
  have hleft_eq :
      ∫ u in Set.Iio (-Bt), g u = ∫ u in Set.Iic (-Bt), cdf (gaussianReal 0 1) u ^ 2 := by
    have hcongr :
        ∫ u in Set.Iio (-Bt), g u = ∫ u in Set.Iio (-Bt), cdf (gaussianReal 0 1) u ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Iio fun u hu ↦ ?_
      rw [Set.mem_Iio] at hu
      simp only [g, hcdf_zero u hu, zero_sub, neg_sq]
    rw [hcongr, Measure.restrict_congr_set Iio_ae_eq_Iic]
  have hright_eq :
      ∫ u in Set.Ici Bt, g u = ∫ u in Set.Iic (-Bt), cdf (gaussianReal 0 1) u ^ 2 := by
    have hcongr :
        ∫ u in Set.Ici Bt, g u = ∫ u in Set.Ici Bt, cdf (gaussianReal 0 1) (-u) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ici fun u hu ↦ ?_
      rw [Set.mem_Ici] at hu
      simp only [g, hcdf_one u hu, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    have hpre : Neg.neg ⁻¹' Set.Iic (-Bt) = Set.Ici Bt := by ext u; simp
    have hneg_int := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      hemb (fun u ↦ cdf (gaussianReal 0 1) u ^ 2) (Set.Iic (-Bt))
    rw [hpre] at hneg_int
    exact hcongr.trans hneg_int
  have hΦ_int_Iio : IntegrableOn (fun u ↦ cdf (gaussianReal 0 1) u ^ 2) (Set.Iio (-Bt)) := by
    refine hg_int.integrableOn.congr_fun (fun u hu ↦ ?_) measurableSet_Iio
    rw [Set.mem_Iio] at hu
    simp [g, hcdf_zero u hu]
  have hΦ_int_Iic : IntegrableOn (fun u ↦ cdf (gaussianReal 0 1) u ^ 2) (Set.Iic (-B)) :=
    hΦ_int_Iio.mono_set (Set.Iic_subset_Iio.mpr (by linarith))
  have hΦ_int_Ioo : IntegrableOn (fun u ↦ cdf (gaussianReal 0 1) u ^ 2) (Set.Ioo (-B) (-Bt)) :=
    hΦ_int_Iio.mono_set Set.Ioo_subset_Iio_self
  have hdisj_tail : Disjoint (Set.Iic (-B)) (Set.Ioo (-B) (-Bt)) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    rw [Set.mem_Iic] at hu1
    rw [Set.mem_Ioo] at hu2
    linarith
  have hsub_tail : Set.Iic (-B) ∪ Set.Ioo (-B) (-Bt) ⊆ Set.Iio (-Bt) := by
    rintro u (hu | hu)
    · rw [Set.mem_Iic] at hu
      rw [Set.mem_Iio]
      linarith
    · exact Set.Ioo_subset_Iio_self hu
  have hIoo_pos : 0 < ∫ u in Set.Ioo (-B) (-Bt), cdf (gaussianReal 0 1) u ^ 2 := by
    let c₀ : ℝ := cdf (gaussianReal 0 1) (-B) ^ 2
    have hc₀_pos : 0 < c₀ :=
      pow_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-B)) 2
    have hconst_pos : 0 < (B - Bt) * c₀ := mul_pos (sub_pos.mpr hBt_lt) hc₀_pos
    have hconst_eq : ∫ _ in Set.Ioo (-B) (-Bt), c₀ = (B - Bt) * c₀ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
      ring
    have hmono : ∫ _ in Set.Ioo (-B) (-Bt), c₀ ≤
        ∫ u in Set.Ioo (-B) (-Bt), cdf (gaussianReal 0 1) u ^ 2 := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        hΦ_int_Ioo measurableSet_Ioo fun u hu ↦ ?_
      rw [Set.mem_Ioo] at hu
      exact pow_le_pow_left₀ (cdf_nonneg _ _) (monotone_cdf _ hu.1.le) 2
    linarith
  have h1 :
      ∫ u in Set.Iic (-B), cdf (gaussianReal 0 1) u ^ 2 <
        (∫ u in Set.Iic (-B), cdf (gaussianReal 0 1) u ^ 2) +
          ∫ u in Set.Ioo (-B) (-Bt), cdf (gaussianReal 0 1) u ^ 2 :=
    lt_add_of_pos_right _ hIoo_pos
  have h2 :
      (∫ u in Set.Iic (-B), cdf (gaussianReal 0 1) u ^ 2) +
          ∫ u in Set.Ioo (-B) (-Bt), cdf (gaussianReal 0 1) u ^ 2 =
        ∫ u in Set.Iic (-B) ∪ Set.Ioo (-B) (-Bt), cdf (gaussianReal 0 1) u ^ 2 :=
    (setIntegral_union hdisj_tail measurableSet_Ioo hΦ_int_Iic hΦ_int_Ioo).symm
  have h3 :
      ∫ u in Set.Iic (-B) ∪ Set.Ioo (-B) (-Bt), cdf (gaussianReal 0 1) u ^ 2 ≤
        ∫ u in Set.Iio (-Bt), cdf (gaussianReal 0 1) u ^ 2 :=
    setIntegral_mono_set hΦ_int_Iio (ae_of_all _ fun _ ↦ sq_nonneg _) hsub_tail.eventuallySubset
  have h4 :
      ∫ u in Set.Iio (-Bt), cdf (gaussianReal 0 1) u ^ 2 =
        ∫ u in Set.Iic (-Bt), cdf (gaussianReal 0 1) u ^ 2 := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic]
  linarith

end ExteriorLowerBound

end ProbabilityTheory

end Papers.arxiv_2503_12775
