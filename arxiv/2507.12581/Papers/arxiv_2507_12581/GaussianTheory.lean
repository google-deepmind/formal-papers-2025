module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juraj Bodik, Yaxuan Huang, Bin Yu,
   "Cross-World Assumption and Refining Prediction Intervals for Individual Treatment Effects",
   arXiv:2507.12581 (v2), https://arxiv.org/abs/2507.12581. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12581.SubGaussLemma

/-!
# General Gaussian $CW(\rho)$ Marginal Coverage and Coverage-Variance Regimes

Marginal $CW(\tilde\rho)$ validity under conditional bivariate Gaussianity, CATE bias control,
and the coverage-variance expectation condition (Theorem 2 / `theorem_general_gaussian` and
Observations 1–2, `sections/4.tex:9-36`, `sections/Theorem_general_rho.tex:1-79`) for Bodik,
Huang, and Yu, *Cross-World Assumption and Refining Prediction Intervals for Individual Treatment
Effects* (`arXiv:2507.12581v2`). Counterexamples delineating the sharpness of `lemma_subGauss`,
`cwVarWeight`, and Observation 1 line 71 live in
`Papers.arxiv_2507_12581.GaussianCounterexamples`.

## Main declarations

* `Papers.arxiv_2507_12581.cwTangentWeight_mem_Icc_of_mul_le`,
  `Papers.arxiv_2507_12581.cwTangentWeight_self_mem_Icc`,
  `Papers.arxiv_2507_12581.cwUpper_coverage_mono`: valid regimes for `cwTangentWeight` and
  monotonicity of marginal coverage in $\rho$.
* `Papers.arxiv_2507_12581.coverage_variance_of_cond_coverage`,
  `Papers.arxiv_2507_12581.coverage_variance_of_similarity`,
  `Papers.arxiv_2507_12581.coverage_variance_of_const_weight`,
  `Papers.arxiv_2507_12581.cwVarWeight_const_and_extremes`,
  `Papers.arxiv_2507_12581.corrAdjEuclidDist_neg_one_bias_eq`: sufficient conditions for the
  coverage-variance condition (Observation 1) and the $\rho = -1$ bias identity (Observation 2).
* `Papers.arxiv_2507_12581.theorem_general_gaussian_tangent`,
  `Papers.arxiv_2507_12581.theorem_general_gaussian_nonpos_corr`,
  `Papers.arxiv_2507_12581.theorem_general_gaussian_zero_corr`,
  `Papers.arxiv_2507_12581.theorem_general_gaussian_of_cond_coverage`,
  `Papers.arxiv_2507_12581.theorem_general_gaussian_of_similarity`: marginal validity of
  `cwUpper` under `cwTangentWeight` and valid `cwVarWeight` regimes.

## Source correspondence

* Theorem 2 / `theorem_general_gaussian` (`sections/4.tex:9-36`,
  `sections/Theorem_general_rho.tex:1-56`): `cwUpper_coverage_mono`,
  `theorem_general_gaussian_tangent`, `theorem_general_gaussian_nonpos_corr`,
  `theorem_general_gaussian_zero_corr`, `theorem_general_gaussian_of_cond_coverage`,
  `theorem_general_gaussian_of_similarity`.
* Observations 1–2 (`sections/Theorem_general_rho.tex:58-79`):
  `coverage_variance_of_cond_coverage`, `coverage_variance_of_similarity`,
  `coverage_variance_of_const_weight`, `cwVarWeight_const_and_extremes`,
  `corrAdjEuclidDist_neg_one_bias_eq`.

## Formalization notes

* Theorem 2 (`sections/4.tex:16-35`, `sections/Theorem_general_rho.tex:1-56`): (i) the source
  uses `cwVarWeight` rather than `cwTangentWeight`; (ii) for $\rho > 0$ with unequal variances,
  `cwTangentWeight ∈ [0, 1]` can fail even under conditional coverage $\ge 19/20 > 9/10$
  (compare `sections/4.tex:32`); and (iii) concavity of $\Phi$ on $[0, \infty)$ requires
  conditional median coverage $1/2 \le \varphi_0(x), \varphi_1(x)$ even at $\rho \le 0$.
  `theorem_general_gaussian_tangent`, `_nonpos_corr`, and `_of_cond_coverage` incorporate these
  sharp conditions, while necessity counterexamples live in `GaussianCounterexamples.lean`.
* Observation 2 (`sections/4.tex:33`, `sections/Theorem_general_rho.tex:29, 74-78`): asserts at
  $\rho = -1$ that $D_{-1}(l_0, u_1) - D_{-1}(l_0 - e_0, u_1 - e_1) = e_0 + e_1$, which requires
  `0 ≤ l₀ - e₀ + (u₁ - e₁)` (`corrAdjEuclidDist_neg_one_bias_eq`) and fails strictly when
  $l_0 + u_1 < e_0 + e_1$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2507_12581

/-! ### 1. Coverage-Variance Weight Regimes and Observations 1–2 -/

section GeneralGaussianCoverage

private lemma measurable_kernel_variance {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsSFiniteKernel κ] {f : β → ℝ} (hf : Measurable f) :
    Measurable fun x ↦ Var[f; κ x] := by
  have hm_int : Measurable fun x ↦ ∫ y, f y ∂κ x := hf.stronglyMeasurable.integral_kernel.measurable
  exact (Measurable.lintegral_kernel_prod_right'
    (((hf.comp measurable_snd).sub (hm_int.comp measurable_fst)).eNorm.pow_const 2)).ennreal_toReal

private lemma integrable_weighted_cond_cov {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {S₀ S₁ : Set (α × β)} (hS₀ : MeasurableSet S₀) (hS₁ : MeasurableSet S₁)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_mem : ∀ᵐ x ∂μ, w x ∈ Set.Icc 0 1) :
    Integrable (fun x ↦ w x * (κ x).real (Prod.mk x ⁻¹' S₀) +
      (1 - w x) * (κ x).real (Prod.mk x ⁻¹' S₁)) μ := by
  have hm₀ := (Kernel.measurable_kernel_prodMk_left (κ := κ) hS₀).ennreal_toReal
  have hm₁ := (Kernel.measurable_kernel_prodMk_left (κ := κ) hS₁).ennreal_toReal
  refine Integrable.of_bound
    ((hw_meas.mul hm₀).add ((measurable_const.sub hw_meas).mul hm₁)).aestronglyMeasurable 1 ?_
  filter_upwards [hw_mem] with x ⟨hw0, hw1⟩
  have h1w : 0 ≤ 1 - w x := sub_nonneg.mpr hw1
  have h0 : 0 ≤ (κ x).real (Prod.mk x ⁻¹' S₀) := measureReal_nonneg
  have h1 : 0 ≤ (κ x).real (Prod.mk x ⁻¹' S₁) := measureReal_nonneg
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [measureReal_le_one (μ := κ x) (s := Prod.mk x ⁻¹' S₀),
    measureReal_le_one (μ := κ x) (s := Prod.mk x ⁻¹' S₁)]

/-- `cwTangentWeight ρ σ₀ σ₁` lies in `[0, 1]` whenever `0 ≤ σ₀`, `0 ≤ σ₁`, `ρ * σ₁ ≤ σ₀`, and
`ρ * σ₀ ≤ σ₁` (holding unconditionally for all `ρ ≤ 0`, and for balanced-variance `ρ ∈ (0, 1]`). -/
theorem cwTangentWeight_mem_Icc_of_mul_le {ρ σ₀ σ₁ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁)
    (h₀ : ρ * σ₁ ≤ σ₀) (h₁ : ρ * σ₀ ≤ σ₁) :
    cwTangentWeight ρ σ₀ σ₁ ∈ Set.Icc 0 1 := by
  rw [cwTangentWeight_eq]
  set d := σ₀ ^ 2 + σ₁ ^ 2 - 2 * ρ * σ₀ * σ₁
  have hnum0 : 0 ≤ σ₀ ^ 2 - ρ * σ₀ * σ₁ := by
    rw [show σ₀ ^ 2 - ρ * σ₀ * σ₁ = σ₀ * (σ₀ - ρ * σ₁) by ring]
    exact mul_nonneg hσ₀ (sub_nonneg.mpr h₀)
  have hnum1 : 0 ≤ σ₁ ^ 2 - ρ * σ₀ * σ₁ := by
    rw [show σ₁ ^ 2 - ρ * σ₀ * σ₁ = σ₁ * (σ₁ - ρ * σ₀) by ring]
    exact mul_nonneg hσ₁ (sub_nonneg.mpr h₁)
  have hd_eq : d = (σ₀ ^ 2 - ρ * σ₀ * σ₁) + (σ₁ ^ 2 - ρ * σ₀ * σ₁) := by ring
  by_cases hd : d = 0
  · change d = 0 at hd; rw [hd, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · have hd_pos : 0 < d := (hd_eq ▸ add_nonneg hnum0 hnum1).lt_of_ne' hd
    exact ⟨div_nonneg hnum0 hd_pos.le, (div_le_one hd_pos).mpr (by linarith)⟩

/-- Under equal conditional standard deviations `σ₀ = σ₁ ≥ 0` and `ρ ≤ 1`,
`cwTangentWeight ρ σ σ ∈ Set.Icc 0 1`. -/
theorem cwTangentWeight_self_mem_Icc {ρ σ : ℝ} (hρ : ρ ≤ 1) (hσ : 0 ≤ σ) :
    cwTangentWeight ρ σ σ ∈ Set.Icc 0 1 :=
  cwTangentWeight_mem_Icc_of_mul_le hσ hσ (by nlinarith) (by nlinarith)

/-- Monotonicity of one-sided $CW(\rho)$ marginal coverage in $\rho$: for `ρTilde ≤ ρ` and
nonnegative half-widths `l₀, u₁`, `cwUpper ρTilde` achieves at least the marginal coverage of
`cwUpper ρ`. -/
theorem cwUpper_coverage_mono {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ} {μHat₀ μHat₁ l₀ u₁ : α → ℝ}
    {ρ ρTilde : ℝ} (hρ : ρTilde ≤ ρ)
    (hl₀ : ∀ ω, 0 ≤ l₀ (X ω)) (hu₁ : ∀ ω, 0 ≤ u₁ (X ω)) :
    P.real {ω | Y₁ ω - Y₀ ω ≤ cwUpper ρ (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} ≤
      P.real {ω | Y₁ ω - Y₀ ω ≤
        cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  refine measureReal_mono fun ω hω ↦ ?_
  change Y₁ ω - Y₀ ω ≤ _ at hω ⊢; rw [cwUpper_eq] at hω ⊢
  linarith [corrAdjEuclidDist_antitone hρ (hl₀ ω) (hu₁ ω)]

/-- Pointwise conditional validity `q ≤ φ₀(x)` and `q ≤ φ₁(x)` a.e. implies the weighted
coverage-variance expectation bound for any measurable weight `w(x) ∈ [0, 1]` a.e. -/
theorem coverage_variance_of_cond_coverage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ w : α → ℝ} {q : ℝ}
    (hX : Measurable X) (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁) (hw : Measurable w)
    (hw_mem : ∀ᵐ x ∂P.map X, w x ∈ Set.Icc 0 1)
    (hcond : ∀ᵐ x ∂P.map X,
      q ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} ∧
        q ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x}) :
    q ≤ ∫ x, (w x * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} +
      (1 - w x) * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x})
      ∂(P.map X) := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX .univ, Set.preimage_univ, measure_univ]⟩
  have hS₀ : MeasurableSet {z : α × ℝ × ℝ | μHat₀ z.1 - l₀ z.1 ≤ z.2.1} :=
    measurableSet_le ((hμHat₀.sub hl₀).comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hS₁ : MeasurableSet {z : α × ℝ × ℝ | z.2.2 ≤ μHat₁ z.1 + u₁ z.1} :=
    measurableSet_le (measurable_snd.comp measurable_snd) ((hμHat₁.add hu₁).comp measurable_fst)
  rw [show q = ∫ _ : α, q ∂(P.map X) by simp]
  refine integral_mono_ae (integrable_const q)
    (integrable_weighted_cond_cov (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P) hS₀ hS₁ hw hw_mem) ?_
  filter_upwards [hw_mem, hcond] with x ⟨_, hw1⟩ ⟨hq0, hq1⟩
  nlinarith [sub_nonneg.mpr hw1]

/-- Under conditional coverage similarity `φ₀(x) = φ₁(x)` a.e. and marginal coverage `≥ q` for
`Y₀`, the weighted coverage-variance expectation is at least `q` for any weight `w`. -/
theorem coverage_variance_of_similarity {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ w : α → ℝ} {q : ℝ}
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hl₀ : Measurable l₀)
    (hw_sim : (fun x ↦ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1})
      =ᵐ[P.map X]
      fun x ↦ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x})
    (hmarg₀ : q ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω}) :
    q ≤ ∫ x, (w x * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} +
      (1 - w x) * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x})
      ∂(P.map X) := by
  let S₀ : Set (α × ℝ × ℝ) := {z | μHat₀ z.1 - l₀ z.1 ≤ z.2.1}
  have hS₀ : MeasurableSet S₀ :=
    measurableSet_le ((hμHat₀.sub hl₀).comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hdis := measureReal_eq_integral_condDistrib (P := P) hX.aemeasurable
    (hY₀.prodMk hY₁).aemeasurable hS₀
  have heq : (fun x ↦ w x *
        (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} +
      (1 - w x) * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x})
      =ᵐ[P.map X]
      fun x ↦ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real (Prod.mk x ⁻¹' S₀) := by
    filter_upwards [hw_sim] with x hx
    change w x * _ + (1 - w x) * _ =
      (condDistrib _ X P x).real {p : ℝ × ℝ | μHat₀ x - l₀ x ≤ p.1}
    rw [← hx]; ring
  rwa [integral_congr_ae heq, ← hdis]

/-- When `w(x) = c` a.e. for `c ∈ [0, 1]` and both potential outcomes have marginal coverage at
least `q`, the weighted coverage-variance expectation is at least `q`. -/
theorem coverage_variance_of_const_weight {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ w : α → ℝ} {c q : ℝ} (hc : c ∈ Set.Icc 0 1)
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁) (hw_const : w =ᵐ[P.map X] fun _ ↦ c)
    (hmarg₀ : q ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω})
    (hmarg₁ : q ≤ P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)}) :
    q ≤ ∫ x, (w x * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} +
      (1 - w x) * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x})
      ∂(P.map X) := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX .univ, Set.preimage_univ, measure_univ]⟩
  let S₀ : Set (α × ℝ × ℝ) := {z | μHat₀ z.1 - l₀ z.1 ≤ z.2.1}
  let S₁ : Set (α × ℝ × ℝ) := {z | z.2.2 ≤ μHat₁ z.1 + u₁ z.1}
  have hS₀ : MeasurableSet S₀ :=
    measurableSet_le ((hμHat₀.sub hl₀).comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hS₁ : MeasurableSet S₁ :=
    measurableSet_le (measurable_snd.comp measurable_snd) ((hμHat₁.add hu₁).comp measurable_fst)
  let κ := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P
  have heq : (fun x ↦ w x * (κ x).real {p | μHat₀ x - l₀ x ≤ p.1} +
      (1 - w x) * (κ x).real {p | p.2 ≤ μHat₁ x + u₁ x}) =ᵐ[P.map X]
      fun x ↦ c * (κ x).real (Prod.mk x ⁻¹' S₀) + (1 - c) * (κ x).real (Prod.mk x ⁻¹' S₁) := by
    filter_upwards [hw_const] with x hx; rw [hx]; rfl
  rw [integral_congr_ae heq, integral_add ((integrable_kernel_measureReal κ hS₀).const_mul c)
    ((integrable_kernel_measureReal κ hS₁).const_mul (1 - c)), integral_const_mul,
    integral_const_mul,
    ← measureReal_eq_integral_condDistrib hX.aemeasurable (hY₀.prodMk hY₁).aemeasurable hS₀,
    ← measureReal_eq_integral_condDistrib hX.aemeasurable (hY₀.prodMk hY₁).aemeasurable hS₁]
  change q ≤ P.real {ω | (X ω, Y₀ ω, Y₁ ω) ∈ S₀} at hmarg₀
  change q ≤ P.real {ω | (X ω, Y₀ ω, Y₁ ω) ∈ S₁} at hmarg₁
  nlinarith [hc.1, sub_nonneg.mpr hc.2]

/-- Under constant variance ratio `v₀ = k * v₁` (`k ≥ 0`, `v₁ > 0`), `cwVarWeight ρ v₀ v₁` equals
`cwVarWeight ρ k 1`; at `ρ = ±1`, `cwVarWeight (±1) v₀ v₁ = 0` unconditionally. -/
theorem cwVarWeight_const_and_extremes {ρ k v₁ : ℝ} (hk : 0 ≤ k) (hv₁ : 0 < v₁) (v₀ : ℝ) :
    cwVarWeight ρ (k * v₁) v₁ = cwVarWeight ρ k 1 ∧
      cwVarWeight 1 v₀ v₁ = 0 ∧ cwVarWeight (-1) v₀ v₁ = 0 := by
  refine ⟨?_, by simp [cwVarWeight_eq], by simp [cwVarWeight_eq]⟩
  rw [cwVarWeight_eq, cwVarWeight_eq, show k * v₁ * v₁ = k * v₁ ^ 2 by ring,
    Real.sqrt_mul hk, Real.sqrt_sq hv₁.le, mul_one,
    show k * v₁ + v₁ - 2 * ρ * (√k * v₁) = (k + 1 - 2 * ρ * √k) * v₁ by ring,
    show (1 - ρ ^ 2) * (k * v₁) = ((1 - ρ ^ 2) * k) * v₁ by ring,
    mul_div_mul_right _ _ hv₁.ne']

/-- At `ρ = -1`, whenever `0 ≤ l₀ + u₁` and `0 ≤ (l₀ - e₀) + (u₁ - e₁)`, the correlation-adjusted
distance slack equals `e₀ + e₁` identically. -/
theorem corrAdjEuclidDist_neg_one_bias_eq {l₀ u₁ e₀ e₁ : ℝ}
    (h₁ : 0 ≤ l₀ + u₁) (h₂ : 0 ≤ l₀ - e₀ + (u₁ - e₁)) :
    corrAdjEuclidDist (-1) l₀ u₁ - corrAdjEuclidDist (-1) (l₀ - e₀) (u₁ - e₁) = e₀ + e₁ := by
  rw [corrAdjEuclidDist_neg_one h₁, corrAdjEuclidDist_neg_one h₂]; ring

/-! ### 2. General Gaussian Marginal Coverage Theorems (`theorem_general_gaussian`) -/

private lemma measureReal_le_eq_cdf_std {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ} (hZ : AEMeasurable Z P) (hv : 0 < v)
    (hmap : P.map Z = gaussianReal 0 v.toNNReal) (q : ℝ) :
    P.real {ω | Z ω ≤ q} = cdf (gaussianReal 0 1) (q / √v) := by
  have hpre : {ω | Z ω ≤ q} = Z ⁻¹' Set.Iic q := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hZ measurableSet_Iic, hmap,
    gaussianReal_measureReal_Iic 0 (pos_iff_ne_zero.mp (Real.toNNReal_pos.mpr hv)),
    Real.coe_toNNReal _ hv.le, sub_zero]

private lemma cond_gaussian_cwUpper_reduce {μ : Measure (ℝ × ℝ)} [IsGaussian μ]
    {ρ ρTilde μHat₀ μHat₁ l₀ u₁ lhs : ℝ} (hρ_eq : pearsonCorr Prod.fst Prod.snd μ = ρ)
    (hbias : (μHat₀ - ∫ p, p.1 ∂μ) + ((∫ p, p.2 ∂μ) - μHat₁) ≤
      corrAdjEuclidDist ρTilde l₀ u₁ -
        corrAdjEuclidDist ρ (l₀ - (μHat₀ - ∫ p, p.1 ∂μ)) (u₁ - ((∫ p, p.2 ∂μ) - μHat₁)))
    (hle_one : lhs ≤ 1)
    (hv₀_zero : Var[Prod.fst; μ] = 0 → ρ = 0 → 0 < Var[Prod.snd; μ] →
      lhs ≤ μ.real {p | p.2 ≤ μHat₁ + u₁})
    (hv₁_zero : 0 < Var[Prod.fst; μ] → Var[Prod.snd; μ] = 0 → ρ = 0 →
      lhs ≤ μ.real {p | μHat₀ - l₀ ≤ p.1})
    (hpos : 0 < √Var[Prod.fst; μ] → 0 < √Var[Prod.snd; μ] →
      0 < Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ] →
      μ.real {p | μHat₀ - l₀ ≤ p.1} =
        cdf (gaussianReal 0 1) ((l₀ - (μHat₀ - ∫ p, p.1 ∂μ)) / √Var[Prod.fst; μ]) →
      μ.real {p | p.2 ≤ μHat₁ + u₁} =
        cdf (gaussianReal 0 1) ((u₁ - ((∫ p, p.2 ∂μ) - μHat₁)) / √Var[Prod.snd; μ]) →
      lhs ≤ cdf (gaussianReal 0 1)
        (corrAdjEuclidDist ρ (l₀ - (μHat₀ - ∫ p, p.1 ∂μ)) (u₁ - ((∫ p, p.2 ∂μ) - μHat₁)) /
          √Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ])) :
    lhs ≤ μ.real {p | p.2 - p.1 ≤ cwUpper ρTilde (μHat₁ - μHat₀) l₀ u₁} := by
  set μ₀ := ∫ p, p.1 ∂μ; set μ₁ := ∫ p, p.2 ∂μ
  set lT₀ := l₀ - (μHat₀ - μ₀); set uT₁ := u₁ - (μ₁ - μHat₁)
  set d := corrAdjEuclidDist ρ lT₀ uT₁
  refine le_trans ?_ (measureReal_mono fun p hp ↦ by
    change p.2 - p.1 ≤ _ at hp ⊢; rw [cwUpper_eq]; linarith [hbias] :
      μ.real {p | p.2 - p.1 ≤ μ₁ - μ₀ + d} ≤ _)
  have hfst_lp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 μ :=
    IsGaussian.memLp_dual μ (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  have hsnd_lp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ :=
    IsGaussian.memLp_dual μ (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  let L_diff : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have hmap_diff : μ.map (fun p : ℝ × ℝ ↦ p.2 - p.1) =
      gaussianReal (μ₁ - μ₀) Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ].toNNReal := by
    have h1 := IsGaussian.map_eq_gaussianReal (μ := μ) L_diff
    rwa [show ∫ p, L_diff p ∂μ = μ₁ - μ₀ from
      integral_sub (hsnd_lp.integrable one_le_two) (hfst_lp.integrable one_le_two)] at h1
  set v_diff := Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ]
  have hv_eq : v_diff = corrAdjEuclidDist ρ √Var[Prod.fst; μ] √Var[Prod.snd; μ] ^ 2 := by
    rw [← hρ_eq]; exact variance_sub_eq_corrAdjEuclidDist_sq hfst_lp hsnd_lp
  have hmeas_diff : Measurable (fun p : ℝ × ℝ ↦ p.2 - p.1) := measurable_snd.sub measurable_fst
  have hprob_diff : μ.real {p | p.2 - p.1 ≤ μ₁ - μ₀ + d} =
      (gaussianReal (μ₁ - μ₀) v_diff.toNNReal).real (Set.Iic (μ₁ - μ₀ + d)) := by
    change μ.real ((fun p : ℝ × ℝ ↦ p.2 - p.1) ⁻¹' Set.Iic (μ₁ - μ₀ + d)) = _
    rw [← map_measureReal_apply hmeas_diff measurableSet_Iic, hmap_diff]
  by_cases hv_pos : 0 < v_diff
  · rw [hprob_diff,
      gaussianReal_measureReal_Iic _ (pos_iff_ne_zero.mp (Real.toNNReal_pos.mpr hv_pos)),
      Real.coe_toNNReal _ hv_pos.le, add_sub_cancel_left]
    have hp0_eq (hv0 : 0 < Var[Prod.fst; μ]) :
        μ.real {p | μHat₀ - l₀ ≤ p.1} = cdf (gaussianReal 0 1) (lT₀ / √Var[Prod.fst; μ]) := by
      have hmap1 : μ.map Prod.fst = gaussianReal μ₀ Var[Prod.fst; μ].toNNReal :=
        IsGaussian.map_eq_gaussianReal (μ := μ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      change μ.real (Prod.fst ⁻¹' Set.Ici (μHat₀ - l₀)) = _
      rw [← map_measureReal_apply measurable_fst measurableSet_Ici, hmap1,
        gaussianReal_measureReal_Ici _ (pos_iff_ne_zero.mp (Real.toNNReal_pos.mpr hv0)),
        Real.coe_toNNReal _ hv0.le, show μ₀ - (μHat₀ - l₀) = lT₀ by dsimp [lT₀]; ring]
    have hp1_eq (hv1 : 0 < Var[Prod.snd; μ]) :
        μ.real {p | p.2 ≤ μHat₁ + u₁} = cdf (gaussianReal 0 1) (uT₁ / √Var[Prod.snd; μ]) := by
      have hmap2 : μ.map Prod.snd = gaussianReal μ₁ Var[Prod.snd; μ].toNNReal :=
        IsGaussian.map_eq_gaussianReal (μ := μ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      change μ.real (Prod.snd ⁻¹' Set.Iic (μHat₁ + u₁)) = _
      rw [← map_measureReal_apply measurable_snd measurableSet_Iic, hmap2,
        gaussianReal_measureReal_Iic _ (pos_iff_ne_zero.mp (Real.toNNReal_pos.mpr hv1)),
        Real.coe_toNNReal _ hv1.le, show μHat₁ + u₁ - μ₁ = uT₁ by dsimp [uT₁]; ring]
    by_cases hv0 : 0 < Var[Prod.fst; μ]
    · by_cases hv1 : 0 < Var[Prod.snd; μ]
      · exact hpos (Real.sqrt_pos.mpr hv0) (Real.sqrt_pos.mpr hv1) hv_pos (hp0_eq hv0) (hp1_eq hv1)
      · have hv1_z : Var[Prod.snd; μ] = 0 := le_antisymm (not_lt.mp hv1) (variance_nonneg _ _)
        have hρ0 : ρ = 0 := by rw [← hρ_eq, pearsonCorr_def, hv1_z]; simp
        have hv_eq0 : v_diff = Var[Prod.fst; μ] := by
          rw [hv_eq, hρ0, hv1_z, corrAdjEuclidDist_zero, Real.sqrt_zero,
            Real.sq_sqrt (by positivity), Real.sq_sqrt hv0.le]; ring
        refine (hv₁_zero hv0 hv1_z hρ0).trans ?_
        rw [hp0_eq hv0, hv_eq0]
        refine monotone_cdf (gaussianReal 0 1) (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
        dsimp [d]; rw [hρ0, corrAdjEuclidDist_zero]
        exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg uT₁])
    · have hv0_z : Var[Prod.fst; μ] = 0 := le_antisymm (not_lt.mp hv0) (variance_nonneg _ _)
      have hρ0 : ρ = 0 := by rw [← hρ_eq, pearsonCorr_def, hv0_z]; simp
      have hv_eq1 : v_diff = Var[Prod.snd; μ] := by
        rw [hv_eq, hρ0, hv0_z, corrAdjEuclidDist_zero, Real.sqrt_zero,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (variance_nonneg _ _)]; ring
      have hv1 : 0 < Var[Prod.snd; μ] := hv_eq1 ▸ hv_pos
      refine (hv₀_zero hv0_z hρ0 hv1).trans ?_
      rw [hp1_eq hv1, hv_eq1]
      refine monotone_cdf (gaussianReal 0 1) (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      dsimp [d]; rw [hρ0, corrAdjEuclidDist_zero]
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg lT₀])
  · have hv0 : v_diff = 0 := le_antisymm (not_lt.mp hv_pos) (variance_nonneg _ _)
    have hd_nn : μ₁ - μ₀ ≤ μ₁ - μ₀ + d := le_add_of_nonneg_right (corrAdjEuclidDist_nonneg _ _ _)
    rw [hprob_diff]; simpa [hv0, gaussianReal_zero_var, Measure.real, hd_nn] using hle_one

private lemma cwUpper_marginal_of_ae_weighted {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ w : α → ℝ} {ρTilde q : ℝ}
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁) (hw_meas : Measurable w)
    (hw_mem : ∀ᵐ x ∂P.map X, w x ∈ Set.Icc 0 1)
    (hcov_var : q ≤ ∫ x,
      (w x * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} +
        (1 - w x) * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x})
      ∂(P.map X))
    (hpoint : ∀ᵐ x ∂P.map X,
      let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
      w x * μ_x.real {p | μHat₀ x - l₀ x ≤ p.1} +
        (1 - w x) * μ_x.real {p | p.2 ≤ μHat₁ x + u₁ x} ≤
        μ_x.real {p | p.2 - p.1 ≤ cwUpper ρTilde (μHat₁ x - μHat₀ x) (l₀ x) (u₁ x)}) :
    q ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX .univ, Set.preimage_univ, measure_univ]⟩
  let κ := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P
  have hS₀ : MeasurableSet {z : α × ℝ × ℝ | μHat₀ z.1 - l₀ z.1 ≤ z.2.1} :=
    measurableSet_le ((hμHat₀.sub hl₀).comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hS₁ : MeasurableSet {z : α × ℝ × ℝ | z.2.2 ≤ μHat₁ z.1 + u₁ z.1} :=
    measurableSet_le (measurable_snd.comp measurable_snd) ((hμHat₁.add hu₁).comp measurable_fst)
  let Scw : Set (α × ℝ × ℝ) :=
    {z | z.2.2 - z.2.1 ≤ cwUpper ρTilde (μHat₁ z.1 - μHat₀ z.1) (l₀ z.1) (u₁ z.1)}
  have hScw : MeasurableSet Scw := by
    refine measurableSet_le ((measurable_snd.comp measurable_snd).sub
      (measurable_fst.comp measurable_snd)) ?_
    simp only [cwUpper_eq, corrAdjEuclidDist_apply]
    exact ((hμHat₁.sub hμHat₀).comp measurable_fst).add
      ((((hl₀.comp measurable_fst).pow_const 2).add ((hu₁.comp measurable_fst).pow_const 2)).sub
        (((measurable_const.mul (hl₀.comp measurable_fst)).mul
          (hu₁.comp measurable_fst)))).sqrt
  rw [show {ω | Y₁ ω - Y₀ ω ≤ cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} =
    {ω | (X ω, (Y₀ ω, Y₁ ω)) ∈ Scw} from rfl,
    measureReal_eq_integral_condDistrib hX.aemeasurable (hY₀.prodMk hY₁).aemeasurable hScw]
  exact hcov_var.trans (integral_mono_ae (integrable_weighted_cond_cov κ hS₀ hS₁ hw_meas hw_mem)
    (integrable_kernel_measureReal (μ := P.map X) κ hScw) hpoint)

private lemma measurable_cwTangentWeight_kernel {α : Type*} [MeasurableSpace α]
    (κ : Kernel α (ℝ × ℝ)) [IsSFiniteKernel κ] (ρ : ℝ) :
    Measurable fun x ↦ cwTangentWeight ρ √Var[Prod.fst; κ x] √Var[Prod.snd; κ x] := by
  have hs0 := (measurable_kernel_variance κ measurable_fst).sqrt
  have hs1 := (measurable_kernel_variance κ measurable_snd).sqrt
  simp only [cwTangentWeight_eq]
  exact ((hs0.pow_const 2).sub ((measurable_const.mul hs0).mul hs1)).div
    (((hs0.pow_const 2).add (hs1.pow_const 2)).sub ((measurable_const.mul hs0).mul hs1))

/-- Under conditional bivariate Gaussianity with correlation `ρ ∈ [-1, 1]`, tangent weight
`cwTangentWeight ρ σ₀(x) σ₁(x) ∈ [0, 1]` a.e., conditional coverages at least `1 / 2` a.e.,
CATE bias control, and `0.9` tangent-weighted coverage-variance expectation, `cwUpper ρTilde`
achieves marginal coverage at least `0.9`. -/
theorem theorem_general_gaussian_tangent {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} {ρ ρTilde : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1)
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁)
    (hgauss : ∀ᵐ x ∂P.map X, IsGaussian (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
    (hcorr : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = ρ)
    (hw_mem : ∀ᵐ x ∂P.map X,
      cwTangentWeight ρ √Var[Prod.fst; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x]
        √Var[Prod.snd; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] ∈ Set.Icc 0 1)
    (hmed : ∀ᵐ x ∂P.map X,
      1 / 2 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} ∧
        1 / 2 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x})
    (hbias : ∀ᵐ x ∂P.map X,
      let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
      let e₀ := μHat₀ x - ∫ p, p.1 ∂μ_x
      let e₁ := (∫ p, p.2 ∂μ_x) - μHat₁ x
      e₀ + e₁ ≤ corrAdjEuclidDist ρTilde (l₀ x) (u₁ x) -
        corrAdjEuclidDist ρ (l₀ x - e₀) (u₁ x - e₁))
    (hcov_var : 9 / 10 ≤ ∫ x,
      (let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
       let w := cwTangentWeight ρ √Var[Prod.fst; μ_x] √Var[Prod.snd; μ_x]
       w * μ_x.real {p | μHat₀ x - l₀ x ≤ p.1} +
         (1 - w) * μ_x.real {p | p.2 ≤ μHat₁ x + u₁ x}) ∂(P.map X)) :
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  let κ := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P
  let w : α → ℝ := fun x ↦ cwTangentWeight ρ √Var[Prod.fst; κ x] √Var[Prod.snd; κ x]
  refine cwUpper_marginal_of_ae_weighted P hX hY₀ hY₁ hμHat₀ hμHat₁ hl₀ hu₁
    (measurable_cwTangentWeight_kernel κ ρ) hw_mem hcov_var ?_
  filter_upwards [hgauss, hcorr, hw_mem, hmed, hbias] with x hxg hxc ⟨hw0, hw1⟩ ⟨hm0, hm1⟩ hxb
  have : IsGaussian (κ x) := hxg
  have h1w : 0 ≤ 1 - w x := sub_nonneg.mpr hw1
  dsimp only
  refine cond_gaussian_cwUpper_reduce (crossWorldCorr_apply P X Y₀ Y₁ x ▸ hxc) hxb
    (by nlinarith [measureReal_le_one (μ := κ x) (s := {p | μHat₀ x - l₀ x ≤ p.1}),
      measureReal_le_one (μ := κ x) (s := {p | p.2 ≤ μHat₁ x + u₁ x})])
    (fun hv0 hρ0 _ ↦ by rw [hv0, hρ0, Real.sqrt_zero, cwTangentWeight_eq]; norm_num)
    (fun hv0 hv1 hρ0 ↦ by
      have hw_one : cwTangentWeight ρ √Var[Prod.fst; κ x] √Var[Prod.snd; κ x] = 1 := by
        have hv1' : Var[Prod.snd; κ x] = 0 := hv1
        rw [hv1', hρ0, Real.sqrt_zero, cwTangentWeight_eq]
        simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_pow two_ne_zero]
        rw [Real.sq_sqrt hv0.le, div_self hv0.ne']
      rw [hw_one]; linarith)
    fun hσ0 hσ1 hv_diff hp0 hp1 ↦ ?_
  set σ₀ := √Var[Prod.fst; κ x]; set σ₁ := √Var[Prod.snd; κ x]
  set z₀ := (l₀ x - (μHat₀ x - ∫ p, p.1 ∂κ x)) / σ₀
  set z₁ := (u₁ x - ((∫ p, p.2 ∂κ x) - μHat₁ x)) / σ₁
  have hz₀_nn : 0 ≤ z₀ := by
    by_contra hlt; push Not at hlt
    have := strictMono_cdf_gaussianReal 0 one_ne_zero hlt
    rw [cdf_gaussianReal_self 0 one_ne_zero, ← hp0] at this; linarith
  have hz₁_nn : 0 ≤ z₁ := by
    by_contra hlt; push Not at hlt
    have := strictMono_cdf_gaussianReal 0 one_ne_zero hlt
    rw [cdf_gaussianReal_self 0 one_ne_zero, ← hp1] at this; linarith
  have hconc := concaveOn_Ici_cdf_gaussianReal_zero_one.2 hz₀_nn hz₁_nn hw0 h1w (by ring)
  simp only [smul_eq_mul] at hconc
  rw [hp0, hp1]
  refine hconc.trans (monotone_cdf (gaussianReal 0 1) ?_)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hv_diff), corrAdjEuclidDist_apply]
  refine Real.le_sqrt_of_sq_le ?_
  have hfst_lp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (κ x) :=
    IsGaussian.memLp_dual (κ x) (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  have hsnd_lp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (κ x) :=
    IsGaussian.memLp_dual (κ x) (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  have hv_eq : Var[fun p : ℝ × ℝ ↦ p.2 - p.1; κ x] = σ₀ ^ 2 + σ₁ ^ 2 - 2 * ρ * σ₀ * σ₁ := by
    rw [variance_sub_eq_corrAdjEuclidDist_sq hfst_lp hsnd_lp,
      show pearsonCorr Prod.fst Prod.snd (κ x) = ρ from crossWorldCorr_apply P X Y₀ Y₁ x ▸ hxc,
      corrAdjEuclidDist_sq (abs_le.mpr ⟨hρ.1, hρ.2⟩)]
  have hw_eq : w x = (σ₀ ^ 2 - ρ * σ₀ * σ₁) / (σ₀ ^ 2 + σ₁ ^ 2 - 2 * ρ * σ₀ * σ₁) := by
    dsimp only [w]; rw [cwTangentWeight_eq]
  have hdenom_ne : σ₀ ^ 2 + σ₁ ^ 2 - 2 * ρ * σ₀ * σ₁ ≠ 0 := (hv_eq ▸ hv_diff).ne'
  have h1w_eq : 1 - w x = (σ₁ ^ 2 - ρ * σ₀ * σ₁) / (σ₀ ^ 2 + σ₁ ^ 2 - 2 * ρ * σ₀ * σ₁) := by
    rw [hw_eq, one_sub_div hdenom_ne]; congr 1; ring
  have hw_v : (w x * z₀ + (1 - w x) * z₁) * Var[fun p : ℝ × ℝ ↦ p.2 - p.1; κ x] =
      (σ₀ ^ 2 - ρ * σ₀ * σ₁) * z₀ + (σ₁ ^ 2 - ρ * σ₀ * σ₁) * z₁ := by
    rw [hv_eq]
    calc (w x * z₀ + (1 - w x) * z₁) * (σ₀ ^ 2 + σ₁ ^ 2 - 2 * ρ * σ₀ * σ₁)
        = ((σ₀ ^ 2 - ρ * σ₀ * σ₁) * z₀ + (σ₁ ^ 2 - ρ * σ₀ * σ₁) * z₁) /
            (σ₀ ^ 2 + σ₁ ^ 2 - 2 * ρ * σ₀ * σ₁) * (σ₀ ^ 2 + σ₁ ^ 2 - 2 * ρ * σ₀ * σ₁) := by
          rw [h1w_eq, hw_eq]; ring
      _ = (σ₀ ^ 2 - ρ * σ₀ * σ₁) * z₀ + (σ₁ ^ 2 - ρ * σ₀ * σ₁) * z₁ :=
          div_mul_cancel₀ _ hdenom_ne
  have hl_eq : l₀ x - (μHat₀ x - ∫ p, p.1 ∂κ x) = σ₀ * z₀ := (mul_div_cancel₀ _ hσ0.ne').symm
  have hu_eq : u₁ x - ((∫ p, p.2 ∂κ x) - μHat₁ x) = σ₁ * z₁ := (mul_div_cancel₀ _ hσ1.ne').symm
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hmul : ((w x * z₀ + (1 - w x) * z₁) * √Var[fun p : ℝ × ℝ ↦ p.2 - p.1; κ x]) ^ 2 *
      Var[fun p : ℝ × ℝ ↦ p.2 - p.1; κ x] ≤
      ((σ₀ * z₀) ^ 2 + (σ₁ * z₁) ^ 2 - 2 * ρ * (σ₀ * z₀) * (σ₁ * z₁)) *
        Var[fun p : ℝ × ℝ ↦ p.2 - p.1; κ x] := by
    rw [mul_pow, Real.sq_sqrt hv_diff.le,
      show (w x * z₀ + (1 - w x) * z₁) ^ 2 * Var[fun p : ℝ × ℝ ↦ p.2 - p.1; κ x] *
        Var[fun p : ℝ × ℝ ↦ p.2 - p.1; κ x] =
        ((w x * z₀ + (1 - w x) * z₁) * Var[fun p : ℝ × ℝ ↦ p.2 - p.1; κ x]) ^ 2 by ring,
      hw_v, hv_eq]
    have hdiff : ((σ₀ * z₀) ^ 2 + (σ₁ * z₁) ^ 2 - 2 * ρ * (σ₀ * z₀) * (σ₁ * z₁)) *
        (σ₀ ^ 2 + σ₁ ^ 2 - 2 * ρ * σ₀ * σ₁) -
        ((σ₀ ^ 2 - ρ * σ₀ * σ₁) * z₀ + (σ₁ ^ 2 - ρ * σ₀ * σ₁) * z₁) ^ 2 =
        (1 - ρ ^ 2) * σ₀ ^ 2 * σ₁ ^ 2 * (z₀ - z₁) ^ 2 := by ring
    linarith [show 0 ≤ (1 - ρ ^ 2) * σ₀ ^ 2 * σ₁ ^ 2 * (z₀ - z₁) ^ 2 by positivity]
  rw [hl_eq, hu_eq]; exact le_of_mul_le_mul_right hmul hv_diff

/-- For nonpositive correlation `ρ ∈ [-1, 0]`, `cwTangentWeight ρ σ₀(x) σ₁(x) ∈ [0, 1]` holds
unconditionally without variance-balance restrictions. -/
theorem theorem_general_gaussian_nonpos_corr {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} {ρ ρTilde : ℝ} (hρ : ρ ∈ Set.Icc (-1) 0)
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁)
    (hgauss : ∀ᵐ x ∂P.map X, IsGaussian (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
    (hcorr : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = ρ)
    (hmed : ∀ᵐ x ∂P.map X,
      1 / 2 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} ∧
        1 / 2 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x})
    (hbias : ∀ᵐ x ∂P.map X,
      let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
      let e₀ := μHat₀ x - ∫ p, p.1 ∂μ_x
      let e₁ := (∫ p, p.2 ∂μ_x) - μHat₁ x
      e₀ + e₁ ≤ corrAdjEuclidDist ρTilde (l₀ x) (u₁ x) -
        corrAdjEuclidDist ρ (l₀ x - e₀) (u₁ x - e₁))
    (hcov_var : 9 / 10 ≤ ∫ x,
      (let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
       let w := cwTangentWeight ρ √Var[Prod.fst; μ_x] √Var[Prod.snd; μ_x]
       w * μ_x.real {p | μHat₀ x - l₀ x ≤ p.1} +
         (1 - w) * μ_x.real {p | p.2 ≤ μHat₁ x + u₁ x}) ∂(P.map X)) :
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} :=
  theorem_general_gaussian_tangent P ⟨hρ.1, hρ.2.trans zero_le_one⟩ hX hY₀ hY₁ hμHat₀ hμHat₁
    hl₀ hu₁ hgauss hcorr
    (Filter.Eventually.of_forall fun _ ↦ cwTangentWeight_mem_Icc_of_mul_le (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
      ((mul_nonpos_of_nonpos_of_nonneg hρ.2 (Real.sqrt_nonneg _)).trans (Real.sqrt_nonneg _))
      ((mul_nonpos_of_nonpos_of_nonneg hρ.2 (Real.sqrt_nonneg _)).trans (Real.sqrt_nonneg _)))
    hmed hbias hcov_var

/-- When `crossWorldCorr P X Y₀ Y₁ x = 0` a.e., `cwVarWeight 0` marginal validity holds
unconditionally without median-coverage or variance-balance restrictions. -/
theorem theorem_general_gaussian_zero_corr {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} {ρTilde : ℝ}
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁)
    (hgauss : ∀ᵐ x ∂P.map X, IsGaussian (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
    (hcorr : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = 0)
    (hbias : ∀ᵐ x ∂P.map X,
      let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
      let e₀ := μHat₀ x - ∫ p, p.1 ∂μ_x
      let e₁ := (∫ p, p.2 ∂μ_x) - μHat₁ x
      e₀ + e₁ ≤ corrAdjEuclidDist ρTilde (l₀ x) (u₁ x) -
        corrAdjEuclidDist 0 (l₀ x - e₀) (u₁ x - e₁))
    (hcov_var : 9 / 10 ≤ ∫ x,
      (let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
       let w := cwVarWeight 0 Var[Prod.fst; μ_x] Var[Prod.snd; μ_x]
       w * μ_x.real {p | μHat₀ x - l₀ x ≤ p.1} +
         (1 - w) * μ_x.real {p | p.2 ≤ μHat₁ x + u₁ x}) ∂(P.map X)) :
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  let κ := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P
  let w : α → ℝ := fun x ↦ cwVarWeight 0 Var[Prod.fst; κ x] Var[Prod.snd; κ x]
  have hw_meas : Measurable w := by
    have hv0 := measurable_kernel_variance κ measurable_fst
    have hv1 := measurable_kernel_variance κ measurable_snd
    have hw_eq : w = fun x ↦ Var[Prod.fst; κ x] / (Var[Prod.fst; κ x] + Var[Prod.snd; κ x]) := by
      ext x; simp [w, cwVarWeight_eq]
    rw [hw_eq]; exact hv0.div (hv0.add hv1)
  have hw_mem : ∀ᵐ x ∂P.map X, w x ∈ Set.Icc 0 1 :=
    Filter.Eventually.of_forall fun x ↦
      cwVarWeight_mem_Icc (by norm_num) (variance_nonneg _ _) (variance_nonneg _ _)
  refine cwUpper_marginal_of_ae_weighted P hX hY₀ hY₁ hμHat₀ hμHat₁ hl₀ hu₁ hw_meas hw_mem
    hcov_var ?_
  filter_upwards [hgauss, hcorr, hw_mem, hbias] with x hxg hxc ⟨_, hw1⟩ hxb
  have : IsGaussian (κ x) := hxg
  have h1w : 0 ≤ 1 - w x := sub_nonneg.mpr hw1
  dsimp only
  refine cond_gaussian_cwUpper_reduce (crossWorldCorr_apply P X Y₀ Y₁ x ▸ hxc) hxb
    (by nlinarith [measureReal_le_one (μ := κ x) (s := {p | μHat₀ x - l₀ x ≤ p.1}),
      measureReal_le_one (μ := κ x) (s := {p | p.2 ≤ μHat₁ x + u₁ x})])
    (fun hv0 _ _ ↦ by dsimp [w]; rw [hv0, cwVarWeight_eq]; norm_num)
    (fun hv0 hv1 _ ↦ by
      change 0 < Var[Prod.fst; κ x] at hv0
      have hw1' : w x = 1 := by
        dsimp [w]; rw [cwVarWeight_eq, hv1]; simp [hv0.ne']
      rw [hw1']; linarith)
    fun hσ0 hσ1 _ hp0 hp1 ↦ ?_
  have hfst_lp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (κ x) :=
    IsGaussian.memLp_dual (κ x) (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  have hsnd_lp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (κ x) :=
    IsGaussian.memLp_dual (κ x) (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  have hv_eq : Var[fun p : ℝ × ℝ ↦ p.2 - p.1; κ x] =
      √Var[Prod.fst; κ x] ^ 2 + √Var[Prod.snd; κ x] ^ 2 := by
    rw [variance_sub_eq_corrAdjEuclidDist_sq hfst_lp hsnd_lp,
      show pearsonCorr Prod.fst Prod.snd (κ x) = 0 from crossWorldCorr_apply P X Y₀ Y₁ x ▸ hxc,
      corrAdjEuclidDist_zero, Real.sq_sqrt (by positivity)]
  have hsub := subGauss_cdf_bound hσ0 hσ1 ⟨le_rfl, zero_le_one⟩ (Or.inl rfl)
    (qX := l₀ x - (μHat₀ x - ∫ p, p.1 ∂κ x)) (qY := u₁ x - ((∫ p, p.2 ∂κ x) - μHat₁ x))
  dsimp only at hsub
  have hw_eq : 1 - (1 - (0 : ℝ) ^ 2) * √Var[Prod.snd; κ x] ^ 2 /
      (√Var[Prod.fst; κ x] ^ 2 + √Var[Prod.snd; κ x] ^ 2 +
        2 * 0 * √Var[Prod.fst; κ x] * √Var[Prod.snd; κ x]) = w x := by
    dsimp [w]; rw [cwVarWeight_eq, Real.sq_sqrt (variance_nonneg _ _),
      Real.sq_sqrt (variance_nonneg _ _)]
    have hpos : 0 < Var[Prod.fst; κ x] + Var[Prod.snd; κ x] := by
      positivity [Real.sqrt_pos.mp hσ0, Real.sqrt_pos.mp hσ1]
    simp only [sq, mul_zero, sub_zero, zero_mul, add_zero]
    field_simp [hpos.ne']; ring
  rw [hp0, hp1, hv_eq, corrAdjEuclidDist_zero]
  have hsub' : w x * cdf (gaussianReal 0 1)
        ((l₀ x - (μHat₀ x - ∫ p, p.1 ∂κ x)) / √Var[Prod.fst; κ x]) +
      (1 - w x) * cdf (gaussianReal 0 1)
        ((u₁ x - ((∫ p, p.2 ∂κ x) - μHat₁ x)) / √Var[Prod.snd; κ x]) ≤
      cdf (gaussianReal 0 1)
        (√((l₀ x - (μHat₀ x - ∫ p, p.1 ∂κ x)) ^ 2 + (u₁ x - ((∫ p, p.2 ∂κ x) - μHat₁ x)) ^ 2) /
          √(√Var[Prod.fst; κ x] ^ 2 + √Var[Prod.snd; κ x] ^ 2)) := by
    rw [← hw_eq, show 1 - (1 - (1 - (0 : ℝ) ^ 2) * √Var[Prod.snd; κ x] ^ 2 /
        (√Var[Prod.fst; κ x] ^ 2 + √Var[Prod.snd; κ x] ^ 2 +
          2 * 0 * √Var[Prod.fst; κ x] * √Var[Prod.snd; κ x])) =
      (1 - (0 : ℝ) ^ 2) * √Var[Prod.snd; κ x] ^ 2 /
        (√Var[Prod.fst; κ x] ^ 2 + √Var[Prod.snd; κ x] ^ 2 +
          2 * 0 * √Var[Prod.fst; κ x] * √Var[Prod.snd; κ x]) by ring]
    simpa only [mul_zero, zero_mul, add_zero] using hsub
  exact hsub'

/-- Under conditional coverage `φ₀(x) ≥ 0.9` and `φ₁(x) ≥ 0.9` a.e. together with
`cwTangentWeight ρ σ₀(x) σ₁(x) ∈ [0, 1]` a.e., `cwUpper ρTilde` achieves marginal coverage at
least `0.9`. -/
theorem theorem_general_gaussian_of_cond_coverage {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} {ρ ρTilde : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1)
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁)
    (hgauss : ∀ᵐ x ∂P.map X, IsGaussian (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
    (hcorr : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = ρ)
    (hw_mem : ∀ᵐ x ∂P.map X,
      cwTangentWeight ρ √Var[Prod.fst; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x]
        √Var[Prod.snd; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] ∈ Set.Icc 0 1)
    (hcond : ∀ᵐ x ∂P.map X,
      9 / 10 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1} ∧
        9 / 10 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x})
    (hbias : ∀ᵐ x ∂P.map X,
      let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
      let e₀ := μHat₀ x - ∫ p, p.1 ∂μ_x
      let e₁ := (∫ p, p.2 ∂μ_x) - μHat₁ x
      e₀ + e₁ ≤ corrAdjEuclidDist ρTilde (l₀ x) (u₁ x) -
        corrAdjEuclidDist ρ (l₀ x - e₀) (u₁ x - e₁)) :
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} :=
  theorem_general_gaussian_tangent P hρ hX hY₀ hY₁ hμHat₀ hμHat₁ hl₀ hu₁ hgauss hcorr hw_mem
    (hcond.mono fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩) hbias
    (coverage_variance_of_cond_coverage P hX hμHat₀ hμHat₁ hl₀ hu₁
      (measurable_cwTangentWeight_kernel _ ρ) hw_mem hcond)

/-- Under conditional coverage similarity `φ₀(x) = φ₁(x)` a.e. and `0.9` marginal validity of `Y₀`,
`cwUpper ρTilde` achieves marginal coverage at least `0.9` for every `ρ ∈ [-1, 1]` unconditionally
(without median-coverage or variance-balance restrictions). -/
theorem theorem_general_gaussian_of_similarity {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Y₀ Y₁ : Ω → ℝ}
    {μHat₀ μHat₁ l₀ u₁ : α → ℝ} {ρ ρTilde : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1)
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hμHat₀ : Measurable μHat₀) (hμHat₁ : Measurable μHat₁)
    (hl₀ : Measurable l₀) (hu₁ : Measurable u₁)
    (hgauss : ∀ᵐ x ∂P.map X, IsGaussian (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
    (hcorr : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = ρ)
    (hsim : (fun x ↦ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ x - l₀ x ≤ p.1})
      =ᵐ[P.map X]
      fun x ↦ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ x + u₁ x})
    (hmarg₀ : 9 / 10 ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω})
    (hbias : ∀ᵐ x ∂P.map X,
      let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
      let e₀ := μHat₀ x - ∫ p, p.1 ∂μ_x
      let e₁ := (∫ p, p.2 ∂μ_x) - μHat₁ x
      e₀ + e₁ ≤ corrAdjEuclidDist ρTilde (l₀ x) (u₁ x) -
        corrAdjEuclidDist ρ (l₀ x - e₀) (u₁ x - e₁)) :
    9 / 10 ≤ P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper ρTilde (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} := by
  refine cwUpper_marginal_of_ae_weighted P (w := fun _ ↦ 1) hX hY₀ hY₁ hμHat₀ hμHat₁ hl₀ hu₁
    measurable_const (Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (coverage_variance_of_similarity P hX hY₀ hY₁ hμHat₀ hl₀ hsim hmarg₀) ?_
  filter_upwards [hgauss, hcorr, hsim, hbias] with x hxg hxc hx_sim hxb
  let κ := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P
  have : IsGaussian (κ x) := hxg
  dsimp only; rw [one_mul, sub_self, zero_mul, add_zero]
  refine cond_gaussian_cwUpper_reduce (crossWorldCorr_apply P X Y₀ Y₁ x ▸ hxc) hxb
    measureReal_le_one (fun _ _ _ ↦ le_of_eq hx_sim) (fun _ _ _ ↦ le_rfl)
    fun hσ0 hσ1 hv_diff hp0 hp1 ↦ ?_
  have hz_eq : (l₀ x - (μHat₀ x - ∫ p, p.1 ∂κ x)) / √Var[Prod.fst; κ x] =
      (u₁ x - ((∫ p, p.2 ∂κ x) - μHat₁ x)) / √Var[Prod.snd; κ x] :=
    (strictMono_cdf_gaussianReal 0 one_ne_zero).injective (hp0 ▸ hp1 ▸ hx_sim)
  set z := (l₀ x - (μHat₀ x - ∫ p, p.1 ∂κ x)) / √Var[Prod.fst; κ x]
  have hl_eq : l₀ x - (μHat₀ x - ∫ p, p.1 ∂κ x) = √Var[Prod.fst; κ x] * z :=
    (mul_div_cancel₀ _ hσ0.ne').symm
  have hu_eq : u₁ x - ((∫ p, p.2 ∂κ x) - μHat₁ x) = √Var[Prod.snd; κ x] * z := by
    rw [hz_eq]; exact (mul_div_cancel₀ _ hσ1.ne').symm
  have hfst_lp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (κ x) :=
    IsGaussian.memLp_dual (κ x) (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  have hsnd_lp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (κ x) :=
    IsGaussian.memLp_dual (κ x) (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  have hv_eq : Var[fun p : ℝ × ℝ ↦ p.2 - p.1; κ x] =
      √Var[Prod.fst; κ x] ^ 2 + √Var[Prod.snd; κ x] ^ 2 -
        2 * ρ * √Var[Prod.fst; κ x] * √Var[Prod.snd; κ x] := by
    rw [variance_sub_eq_corrAdjEuclidDist_sq hfst_lp hsnd_lp,
      show pearsonCorr Prod.fst Prod.snd (κ x) = ρ from crossWorldCorr_apply P X Y₀ Y₁ x ▸ hxc,
      corrAdjEuclidDist_sq (abs_le.mpr ⟨hρ.1, hρ.2⟩)]
  rw [hp0]
  refine monotone_cdf (gaussianReal 0 1) ((le_div_iff₀ (Real.sqrt_pos.mpr hv_diff)).mpr ?_)
  rw [hl_eq, hu_eq, corrAdjEuclidDist_apply]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt hv_diff.le, hv_eq]; linarith

end GeneralGaussianCoverage

end Papers.arxiv_2507_12581
