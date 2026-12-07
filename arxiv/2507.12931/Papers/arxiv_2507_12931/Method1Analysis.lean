module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongze Tan, Yuchen Li, "Improving DAPO from
   a Mixed-Policy Perspective", arXiv:2507.12931 (v3), https://arxiv.org/abs/2507.12931v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12931.Method1
public import Papers.arxiv_2507_12931.Method1Gradients
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Method 1 Analysis: Stationarity, Counterexamples, Adaptive Step Size, and Variance Reduction

This module formalizes the gradient-stationarity, counterexample, adaptive step-size, and
near-policy variance-reduction results of Sections 3.1.1–3.1.2 in Hongze Tan and Yuchen Li,
*"Improving DAPO from a Mixed-Policy Perspective"* (`arXiv:2507.12931v3`, `main.tex`,
lines 128–138), under standard Lean axioms.

## Main declarations

* **Section 3.1.1 stationarity equivalences (`main.tex` line 130)**:
  `Papers.arxiv_2507_12931.mixedObjective1_grad_eq_zero_iff_of_pos_scaling`,
  `Papers.arxiv_2507_12931.mixedObjective1_grad_eq_zero_iff_of_shapingDeriv_scaling`,
  `Papers.arxiv_2507_12931.mixedObjective1_grad_eq_zero_iff_and_of_inner_nonneg`.
* **Section 3.1.1 genuine global probability-policy counterexamples**:
  `Papers.arxiv_2507_12931.counterexample_mixedObjective1_stationarity_iff`,
  `Papers.arxiv_2507_12931.counterexample_expected_mixedObjective1_stationarity_iff`.
* **Section 3.1.2 adaptive step size and variance reduction (`main.tex` lines 134–138)**:
  `Papers.arxiv_2507_12931.shapingDeriv_strictAntiOn`,
  `Papers.arxiv_2507_12931.shapingDeriv_zero`,
  `Papers.arxiv_2507_12931.tendsto_shapingDeriv_nhds_zero`,
  `Papers.arxiv_2507_12931.one_lt_shapingDeriv_zero`,
  `Papers.arxiv_2507_12931.one_lt_shapingDeriv_iff`,
  `Papers.arxiv_2507_12931.one_lt_shapingDeriv_of_lt`,
  `Papers.arxiv_2507_12931.shapingDeriv_one`,
  `Papers.arxiv_2507_12931.tendsto_shapingDeriv_nhds_one`,
  `Papers.arxiv_2507_12931.shapingDeriv_one_lt_gamma`,
  `Papers.arxiv_2507_12931.tendsto_shapingDeriv_one_div_gamma`,
  `Papers.arxiv_2507_12931.variance_shapingDeriv_one_mul`,
  `Papers.arxiv_2507_12931.variance_shapingDeriv_one_mul_le_sq_gamma`,
  `Papers.arxiv_2507_12931.tendsto_variance_shapingDeriv_one_div_sq_gamma`,
  `Papers.arxiv_2507_12931.variance_shaped_offPolicy_integrand_eq`,
  `Papers.arxiv_2507_12931.variance_shaped_offPolicy_integrand_le`,
  `Papers.arxiv_2507_12931.tendsto_variance_shaped_offPolicy_integrand_div_sq_gamma`.
-/

public section

namespace Papers.arxiv_2507_12931

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace ProbabilityTheory RealInnerProductSpace Topology

/-! ### Section 3.1.1: Stationarity Equivalences -/

/-- Under positive gradient proportionality $g_{\mathrm{off}} = \kappa \, g_{\mathrm{on}}$ with
$\kappa > 0$, stationarity of $\frac{1}{2} g_{\mathrm{on}} + \frac{1}{2} g_{\mathrm{off}}$ is
equivalent to stationarity of both $g_{\mathrm{off}}$ and $g_{\mathrm{on}}$. -/
theorem mixedObjective1_grad_eq_zero_iff_of_pos_scaling
    {V : Type*} [AddCommGroup V] [Module ℝ V] [NoZeroSMulDivisors ℝ V]
    {g_on g_off : V} {κ : ℝ} (hκ : 0 < κ) (hscale : g_off = κ • g_on) :
    ((1 / 2 : ℝ) • g_on + (1 / 2 : ℝ) • g_off = 0 ↔ g_off = 0) ∧ (g_off = 0 ↔ g_on = 0) := by
  have hcoef : (0 : ℝ) < (1 / 2 : ℝ) + (1 / 2 : ℝ) * κ := by linarith
  have h_off_iff : g_off = 0 ↔ g_on = 0 := by
    rw [hscale, smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hκ.ne', fun h ↦ Or.inr h⟩
  have h_mix : (1 / 2 : ℝ) • g_on + (1 / 2 : ℝ) • g_off =
      ((1 / 2 : ℝ) + (1 / 2 : ℝ) * κ) • g_on := by
    rw [hscale, smul_smul, ← add_smul]
  refine ⟨?_, h_off_iff⟩
  rw [h_mix, smul_eq_zero, h_off_iff]
  exact ⟨fun h ↦ h.resolve_left hcoef.ne', fun h ↦ Or.inr h⟩

/-- Specialization of `mixedObjective1_grad_eq_zero_iff_of_pos_scaling` to the shaping derivative
scaling factor $\kappa = f'_\gamma(r) = \frac{\gamma}{(r + \gamma)^2}$ when $\gamma > 0$ and
$r + \gamma \ne 0$. -/
theorem mixedObjective1_grad_eq_zero_iff_of_shapingDeriv_scaling
    {V : Type*} [AddCommGroup V] [Module ℝ V] [NoZeroSMulDivisors ℝ V]
    {g_on g_off : V} {γ r : ℝ} (hγ : 0 < γ) (hr : r + γ ≠ 0)
    (hscale : g_off = shapingDeriv γ r • g_on) :
    ((1 / 2 : ℝ) • g_on + (1 / 2 : ℝ) • g_off = 0 ↔ g_off = 0) ∧ (g_off = 0 ↔ g_on = 0) :=
  mixedObjective1_grad_eq_zero_iff_of_pos_scaling (shapingDeriv_pos hγ hr) hscale

/-- In any real inner product space, if $g_{\mathrm{on}}$ and $g_{\mathrm{off}}$ satisfy
$\langle g_{\mathrm{on}}, g_{\mathrm{off}} \rangle \ge 0$, then
$\frac{1}{2} g_{\mathrm{on}} + \frac{1}{2} g_{\mathrm{off}} = 0$ if and only if
$g_{\mathrm{on}} = 0 \land g_{\mathrm{off}} = 0$. -/
theorem mixedObjective1_grad_eq_zero_iff_and_of_inner_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g_on g_off : E} (h_inner : 0 ≤ ⟪g_on, g_off⟫_ℝ) :
    (1 / 2 : ℝ) • g_on + (1 / 2 : ℝ) • g_off = 0 ↔ (g_on = 0 ∧ g_off = 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  have hsum : g_on + g_off = 0 := by
    have h2 := congrArg ((2 : ℝ) • ·) h
    simpa [smul_add, smul_smul] using h2
  have hnorm : ‖g_on + g_off‖ ^ 2 = 0 := by rw [hsum, norm_zero, sq, zero_mul]
  rw [norm_add_sq_real] at hnorm
  have h1 : 0 ≤ ‖g_on‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖g_off‖ ^ 2 := sq_nonneg _
  have h_on_sq : ‖g_on‖ ^ 2 = 0 := by linarith
  have h_off_sq : ‖g_off‖ ^ 2 = 0 := by linarith
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h_on_sq),
    norm_eq_zero.mp (sq_eq_zero_iff.mp h_off_sq)⟩

/-! ### Section 3.1.1: Genuine Global Probability-Policy Stationarity Counterexamples -/

/-- Logistic probability $\sigma(a \theta) = (1 + e^{-a \theta})^{-1} \in (0, 1)$. -/
private noncomputable def logisticProb (a θ : ℝ) : ℝ :=
  (1 + Real.exp (-a * θ))⁻¹

private theorem logisticProb_zero (a : ℝ) : logisticProb a 0 = 1 / 2 := by
  simp [logisticProb]; norm_num

private theorem logisticProb_mem_Ioo (a θ : ℝ) : logisticProb a θ ∈ Set.Ioo 0 1 := by
  have hexp : 0 < Real.exp (-a * θ) := Real.exp_pos _
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

private theorem one_sub_logisticProb_mem_Ioo (a θ : ℝ) :
    1 - logisticProb a θ ∈ Set.Ioo 0 1 := by
  have h := logisticProb_mem_Ioo a θ
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem hasDerivAt_logisticProb (a : ℝ) : HasDerivAt (logisticProb a) (a / 4) 0 := by
  unfold logisticProb
  have h1 : HasDerivAt (fun θ : ℝ ↦ -a * θ) (-a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-a)
  convert (h1.exp.const_add 1).inv (by norm_num) using 1
  simp; ring

/-- Batch-level counterexample (`main.tex` line 130) with global logistic probability policies on
`Fin 2` taking values in $(0, 1)$ and summing to $1$ for every $\theta \in \mathbb{R}$,
$\pi_{\mathrm{old}} = \pi_{\mathrm{on}}$ at $\theta_{\mathrm{old}} = 0$, constant guiding policy
$\pi_{\mathrm{guide}} \equiv 1/2$, $\gamma = \epsilon = 1/2$, and empirical batches
$R_{\mathrm{on}} = ![1, 0]$ and $R_{\mathrm{off}} = ![0, 1]$: at $\theta = 0$,
$\nabla_\theta J_{\mathrm{Mix\_1}}(0) = 0$ while $\nabla_\theta J_{\mathrm{on}}(0) \ne 0$ and
$\nabla_\theta J_{\mathrm{off}}(0) \ne 0$. -/
theorem counterexample_mixedObjective1_stationarity_iff :
    ∃ (len_on : Fin 2 → ℕ) (R_on : Fin 2 → ℝ) (π_on π_old : ℝ → Fin 2 → ℕ → ℝ) (θ_old ε : ℝ)
      (len_off : Fin 2 → ℕ) (R_off : Fin 2 → ℝ) (π_on_off π_guide : ℝ → Fin 2 → ℕ → ℝ)
      (φ γ : ℝ),
      0 < ε ∧ ε < 1 ∧ 0 < γ ∧ γ < 1 ∧ 0 < batchStd R_on ∧ 0 < batchStd R_off ∧
      (∀ θ i t, π_on θ i t ∈ Set.Ioo 0 1) ∧ (∀ θ t, π_on θ 0 t + π_on θ 1 t = 1) ∧
      π_old = π_on ∧
      (∀ θ j t, π_on_off θ j t ∈ Set.Ioo 0 1) ∧ (∀ θ t, π_on_off θ 0 t + π_on_off θ 1 t = 1) ∧
      (∀ φ j t, π_guide φ j t ∈ Set.Ioo 0 1) ∧ (∀ φ t, π_guide φ 0 t + π_guide φ 1 t = 1) ∧
      deriv (onPolicyObjective len_on R_on π_on π_old θ_old ε) 0 ≠ 0 ∧
      deriv (offPolicyObjective len_off R_off π_on_off π_guide φ γ) 0 ≠ 0 ∧
      deriv (mixedObjective1 len_on R_on π_on π_old θ_old ε
        len_off R_off π_on_off π_guide φ γ) 0 = 0 := by
  let len_on : Fin 2 → ℕ := ![1, 1]
  let len_off : Fin 2 → ℕ := ![1, 1]
  let R_on : Fin 2 → ℝ := ![1, 0]
  let R_off : Fin 2 → ℝ := ![0, 1]
  let π_on : ℝ → Fin 2 → ℕ → ℝ :=
    fun θ i _ ↦ if i = 0 then logisticProb (2 / 9) θ else 1 - logisticProb (2 / 9) θ
  let π_on_off : ℝ → Fin 2 → ℕ → ℝ :=
    fun θ j _ ↦ if j = 0 then logisticProb 1 θ else 1 - logisticProb 1 θ
  let π_guide : ℝ → Fin 2 → ℕ → ℝ := fun _ _ _ ↦ 1 / 2
  let θ_old : ℝ := 0
  let φ : ℝ := 0
  let ε : ℝ := 1 / 2
  let γ : ℝ := 1 / 2
  have hmean_on : batchMean R_on = 1 / 2 := by
    simp only [batchMean_def, R_on, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fintype.card_fin]
    norm_num
  have hvar_on : batchVariance R_on = 1 / 4 := by
    simp only [batchVariance_def, hmean_on, R_on, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fintype.card_fin]
    norm_num
  have hstd_on : batchStd R_on = 1 / 2 := by
    rw [batchStd_def, hvar_on, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hA0 : normalizedAdvantage R_on 0 = 1 := by
    simp only [normalizedAdvantage_def, R_on, hmean_on, hstd_on, Matrix.cons_val_zero]
    norm_num
  have hA1 : normalizedAdvantage R_on 1 = -1 := by
    simp only [normalizedAdvantage_def, R_on, hmean_on, hstd_on, Matrix.cons_val_one]
    norm_num
  have hmean_off : batchMean R_off = 1 / 2 := by
    simp only [batchMean_def, R_off, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fintype.card_fin]
    norm_num
  have hvar_off : batchVariance R_off = 1 / 4 := by
    simp only [batchVariance_def, hmean_off, R_off, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fintype.card_fin]
    norm_num
  have hstd_off : batchStd R_off = 1 / 2 := by
    rw [batchStd_def, hvar_off, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hB0 : normalizedAdvantage R_off 0 = -1 := by
    simp only [normalizedAdvantage_def, R_off, hmean_off, hstd_off, Matrix.cons_val_zero]
    norm_num
  have hB1 : normalizedAdvantage R_off 1 = 1 := by
    simp only [normalizedAdvantage_def, R_off, hmean_off, hstd_off, Matrix.cons_val_one]
    norm_num
  have h_on_deriv : HasDerivAt (onPolicyObjective len_on R_on π_on π_on θ_old ε) (1 / 9) 0 := by
    have h_eq : onPolicyObjective len_on R_on π_on π_on θ_old ε =
        fun θ ↦ (2 : ℝ)⁻¹ * (ppoClipSurrogate (2 * logisticProb (2 / 9) θ) 1 ε +
          ppoClipSurrogate (2 * (1 - logisticProb (2 / 9) θ)) (-1) ε) := by
      ext θ
      simp only [onPolicyObjective_def, totalTokenCount_def, len_on, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_range_one,
        tokenImportanceRatio_def, π_on, θ_old, logisticProb_zero, hA0, hA1]
      norm_num
      ring
    rw [h_eq]
    have hr0 : HasDerivAt (fun θ : ℝ ↦ 2 * logisticProb (2 / 9) θ) (1 / 9) 0 := by
      convert (hasDerivAt_logisticProb (2 / 9)).const_mul 2 using 1
      norm_num
    have hr1 : HasDerivAt (fun θ : ℝ ↦ 2 * (1 - logisticProb (2 / 9) θ)) (-1 / 9) 0 := by
      convert ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_logisticProb (2 / 9))).const_mul 2
        using 1
      norm_num
    have hclip0 : HasDerivAt (fun θ ↦ ppoClipSurrogate (2 * logisticProb (2 / 9) θ) 1 ε)
        (1 / 9) 0 := by
      have hmem : 2 * logisticProb (2 / 9) 0 ∈ Set.Ioo (1 - ε) (1 + ε) := by
        rw [logisticProb_zero]
        exact ⟨by norm_num [ε], by norm_num [ε]⟩
      convert hasDerivAt_ppoClipSurrogate_comp hr0 hmem using 1
      norm_num
    have hclip1 : HasDerivAt (fun θ ↦ ppoClipSurrogate (2 * (1 - logisticProb (2 / 9) θ)) (-1) ε)
        (1 / 9) 0 := by
      have hmem : 2 * (1 - logisticProb (2 / 9) 0) ∈ Set.Ioo (1 - ε) (1 + ε) := by
        rw [logisticProb_zero]
        exact ⟨by norm_num [ε], by norm_num [ε]⟩
      convert hasDerivAt_ppoClipSurrogate_comp hr1 hmem using 1
      norm_num
    convert (hclip0.add hclip1).const_mul (2 : ℝ)⁻¹ using 1
    norm_num
  have h_off_deriv :
      HasDerivAt (offPolicyObjective len_off R_off π_on_off π_guide φ γ) (-1 / 9) 0 := by
    have h_eq : offPolicyObjective len_off R_off π_on_off π_guide φ γ =
        fun θ ↦ (2 : ℝ)⁻¹ * (shapingFun γ (2 * logisticProb 1 θ) * (-1) +
          shapingFun γ (2 * (1 - logisticProb 1 θ)) * 1) := by
      ext θ
      simp only [offPolicyObjective_def, totalTokenCount_def, len_off, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_range_one,
        tokenImportanceRatio_def, π_on_off, π_guide, hB0, hB1]
      norm_num
      ring
    rw [h_eq]
    have hr0 : HasDerivAt (fun θ : ℝ ↦ 2 * logisticProb 1 θ) (1 / 2) 0 := by
      convert (hasDerivAt_logisticProb 1).const_mul 2 using 1
      norm_num
    have hr1 : HasDerivAt (fun θ : ℝ ↦ 2 * (1 - logisticProb 1 θ)) (-1 / 2) 0 := by
      convert ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_logisticProb 1)).const_mul 2 using 1
      norm_num
    have hsh0 : HasDerivAt (fun θ ↦ shapingFun γ (2 * logisticProb 1 θ) * (-1)) (-1 / 9) 0 := by
      have hc0 := (hasDerivAt_shapingFun (γ := γ) (x := 2 * logisticProb 1 0)
        (by rw [logisticProb_zero]; norm_num [γ])).comp (h₂ := shapingFun γ) (0 : ℝ) hr0
      rw [show (2 * logisticProb 1 0 : ℝ) = 1 by rw [logisticProb_zero]; norm_num] at hc0
      convert hc0.mul_const (-1 : ℝ) using 1
      · rfl
      · rw [shapingDeriv_def]
        norm_num [γ]
    have hsh1 : HasDerivAt (fun θ ↦ shapingFun γ (2 * (1 - logisticProb 1 θ)) * 1)
        (-1 / 9) 0 := by
      have hc1 := (hasDerivAt_shapingFun (γ := γ) (x := 2 * (1 - logisticProb 1 0))
        (by rw [logisticProb_zero]; norm_num [γ])).comp (h₂ := shapingFun γ) (0 : ℝ) hr1
      rw [show (2 * (1 - logisticProb 1 0) : ℝ) = 1 by rw [logisticProb_zero]; norm_num] at hc1
      convert hc1.mul_const (1 : ℝ) using 1
      · rfl
      · rw [shapingDeriv_def]
        norm_num [γ]
    convert (hsh0.add hsh1).const_mul (2 : ℝ)⁻¹ using 1
    norm_num
  have h_mix_deriv :
      deriv (mixedObjective1 len_on R_on π_on π_on θ_old ε
        len_off R_off π_on_off π_guide φ γ) 0 = 0 := by
    rw [deriv_mixedObjective1 len_on R_on π_on π_on θ_old ε len_off R_off π_on_off π_guide φ γ 0
      h_on_deriv.differentiableAt h_off_deriv.differentiableAt, h_on_deriv.deriv,
      h_off_deriv.deriv]
    norm_num
  refine ⟨len_on, R_on, π_on, π_on, θ_old, ε, len_off, R_off, π_on_off, π_guide, φ, γ,
    by norm_num [ε], by norm_num [ε], by norm_num [γ], by norm_num [γ],
    by rw [hstd_on]; norm_num, by rw [hstd_off]; norm_num,
    ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, h_mix_deriv⟩
  · intro θ i _
    fin_cases i
    · simpa [π_on] using logisticProb_mem_Ioo (2 / 9) θ
    · simpa [π_on] using one_sub_logisticProb_mem_Ioo (2 / 9) θ
  · intro θ _
    simp [π_on]
  · intro θ j _
    fin_cases j
    · simpa [π_on_off] using logisticProb_mem_Ioo 1 θ
    · simpa [π_on_off] using one_sub_logisticProb_mem_Ioo 1 θ
  · intro θ _
    simp [π_on_off]
  · intro _ _ _
    simp [π_guide]
    norm_num
  · intro _ _
    simp [π_guide]
    norm_num
  · rw [h_on_deriv.deriv]
    norm_num
  · rw [h_off_deriv.deriv]
    norm_num

/-- Three-outcome softmax policy $\pi_\theta(v) \propto \exp(\mathrm{logit}(\theta, v))$ with
logits $(\theta, -\theta, 0)$. -/
private noncomputable def softmaxThree (θ : ℝ) (v : Fin 3) : ℝ :=
  ![Real.exp θ, Real.exp (-θ), 1] v / (Real.exp θ + Real.exp (-θ) + 1)

private theorem softmaxThree_denom_pos (θ : ℝ) : 0 < Real.exp θ + Real.exp (-θ) + 1 := by
  have h1 := Real.exp_pos θ
  have h2 := Real.exp_pos (-θ)
  linarith

private theorem softmaxThree_pos (θ : ℝ) (v : Fin 3) : 0 < softmaxThree θ v := by
  refine div_pos ?_ (softmaxThree_denom_pos θ)
  fin_cases v <;> simp [Real.exp_pos]

private theorem hasDerivAt_softmaxThree_denom :
    HasDerivAt (fun θ : ℝ ↦ Real.exp θ + Real.exp (-θ) + 1) 0 0 := by
  have h1 : HasDerivAt (fun θ : ℝ ↦ Real.exp θ) 1 0 := by simpa using Real.hasDerivAt_exp 0
  have h2 : HasDerivAt (fun θ : ℝ ↦ Real.exp (-θ)) (-1) 0 := by
    have hn : HasDerivAt (fun θ : ℝ ↦ -θ) (-1) 0 := (hasDerivAt_id (0 : ℝ)).fun_neg
    simpa using hn.exp
  convert (h1.add h2).add_const 1 using 1
  norm_num

private theorem hasDerivAt_softmaxThree (v : Fin 3) :
    HasDerivAt (fun θ : ℝ ↦ softmaxThree θ v) (![1 / 3, -1 / 3, 0] v) 0 := by
  have hden := hasDerivAt_softmaxThree_denom
  have hden0 : Real.exp 0 + Real.exp (-0) + 1 ≠ 0 := (softmaxThree_denom_pos 0).ne'
  fin_cases v <;> dsimp only
  · unfold softmaxThree
    have hnum : HasDerivAt (fun θ : ℝ ↦ Real.exp θ) 1 0 := by simpa using Real.hasDerivAt_exp 0
    convert hnum.div hden hden0 using 1
    · rfl
    · norm_num
  · unfold softmaxThree
    have hnum : HasDerivAt (fun θ : ℝ ↦ Real.exp (-θ)) (-1) 0 := by
      have hn : HasDerivAt (fun θ : ℝ ↦ -θ) (-1) 0 := (hasDerivAt_id (0 : ℝ)).fun_neg
      simpa using hn.exp
    convert hnum.div hden hden0 using 1
    · rfl
    · norm_num
  · unfold softmaxThree
    have hnum : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const 0 (1 : ℝ)
    convert hnum.div hden hden0 using 1
    · ext θ; simp
    · norm_num

/-- Population-expectation counterexample (`main.tex` line 130) with a single global softmax
policy $\pi : \mathbb{R} \to \mathrm{Fin}\; 3 \to \mathbb{R}$ ($\pi_\theta(v) > 0$,
$\sum_v \pi_\theta(v) = 1$ for every $\theta \in \mathbb{R}$), reference policy
$\pi_{\mathrm{old}} = \pi_0$, guiding distribution $\pi_\phi = ![1/6, 2/3, 1/6]$, shared rewards
$R = ![1, 1, 0]$, and $\gamma = 1/2 \in (0, 1)$: at $\theta = 0$, the exact expected on-policy
derivative vanishes while both the expected shaped off-policy derivative and the mixed expectation
derivative are strictly non-zero. -/
theorem counterexample_expected_mixedObjective1_stationarity_iff :
    ∃ (π : ℝ → Fin 3 → ℝ) (π_old π_phi : Fin 3 → ℝ) (R : Fin 3 → ℝ) (γ : ℝ),
      0 < γ ∧ γ < 1 ∧ 0 < batchStd R ∧
      (∀ θ v, 0 < π θ v) ∧ (∀ θ, ∑ v : Fin 3, π θ v = 1) ∧
      π_old = π 0 ∧
      (∀ v, 0 < π_phi v) ∧ (∑ v : Fin 3, π_phi v = 1) ∧
      deriv (fun θ ↦ ∑ u : Fin 3, π_old u * ((π θ u / π_old u) * normalizedAdvantage R u)) 0 =
        0 ∧
      deriv (fun θ ↦ ∑ v : Fin 3,
        π_phi v * (shapingFun γ (π θ v / π_phi v) * normalizedAdvantage R v)) 0 ≠ 0 ∧
      deriv (fun θ ↦
        (1 / 2 : ℝ) * (∑ u : Fin 3, π_old u * ((π θ u / π_old u) * normalizedAdvantage R u)) +
        (1 / 2 : ℝ) * (∑ v : Fin 3,
          π_phi v * (shapingFun γ (π θ v / π_phi v) * normalizedAdvantage R v))) 0 ≠ 0 := by
  let π : ℝ → Fin 3 → ℝ := softmaxThree
  let π_old : Fin 3 → ℝ := π 0
  let π_phi : Fin 3 → ℝ := ![1 / 6, 2 / 3, 1 / 6]
  let R : Fin 3 → ℝ := ![1, 1, 0]
  let γ : ℝ := 1 / 2
  have hmean : batchMean R = 2 / 3 := by
    simp only [batchMean_def, R, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fintype.card_fin]
    norm_num
  have hvar : batchVariance R = 2 / 9 := by
    simp only [batchVariance_def, hmean, R, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fintype.card_fin]
    norm_num
  have hstd_pos : 0 < batchStd R := by
    rw [batchStd_def, hvar]
    positivity
  have hA0_pos : 0 < normalizedAdvantage R 0 := by
    rw [normalizedAdvantage_def, hmean]
    have hnum : (0 : ℝ) < R 0 - 2 / 3 := by simp [R]; norm_num
    exact div_pos hnum hstd_pos
  have hA1 : normalizedAdvantage R 1 = normalizedAdvantage R 0 := by
    simp only [normalizedAdvantage_def, R, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h_on_deriv :
      HasDerivAt
        (fun θ ↦ ∑ u : Fin 3, π_old u * ((π θ u / π_old u) * normalizedAdvantage R u)) 0 0 := by
    have h_eq :
        (fun θ ↦ ∑ u : Fin 3, π_old u * ((π θ u / π_old u) * normalizedAdvantage R u)) =
          fun θ ↦ (softmaxThree θ 0 + softmaxThree θ 1) * normalizedAdvantage R 0 +
            softmaxThree θ 2 * normalizedAdvantage R 2 := by
      ext θ
      have hp0 : π_old 0 ≠ 0 := (softmaxThree_pos 0 0).ne'
      have hp1 : π_old 1 ≠ 0 := (softmaxThree_pos 0 1).ne'
      have hp2 : π_old 2 ≠ 0 := (softmaxThree_pos 0 2).ne'
      simp only [Fin.sum_univ_three, hA1]
      rw [← mul_assoc, mul_div_cancel₀ _ hp0, ← mul_assoc, mul_div_cancel₀ _ hp1,
        ← mul_assoc, mul_div_cancel₀ _ hp2]
      simp only [π]
      ring
    rw [h_eq]
    have h0 : HasDerivAt (fun θ ↦ softmaxThree θ 0) (1 / 3) 0 := hasDerivAt_softmaxThree 0
    have h1 : HasDerivAt (fun θ ↦ softmaxThree θ 1) (-1 / 3) 0 := hasDerivAt_softmaxThree 1
    have h2 : HasDerivAt (fun θ ↦ softmaxThree θ 2) 0 0 := hasDerivAt_softmaxThree 2
    convert ((h0.add h1).mul_const (normalizedAdvantage R 0)).add
      (h2.mul_const (normalizedAdvantage R 2)) using 1
    norm_num
  have h_off_deriv :
      HasDerivAt
        (fun θ ↦ ∑ v : Fin 3,
          π_phi v * (shapingFun γ (π θ v / π_phi v) * normalizedAdvantage R v))
        ((-7 / 50) * normalizedAdvantage R 0) 0 := by
    have hpi0 : softmaxThree 0 0 = 1 / 3 := by simp [softmaxThree]; norm_num
    have hpi1 : softmaxThree 0 1 = 1 / 3 := by simp [softmaxThree]; norm_num
    have hpi2 : softmaxThree 0 2 = 1 / 3 := by simp [softmaxThree]; norm_num
    have h0 : HasDerivAt
        (fun θ ↦ π_phi 0 * (shapingFun γ (π θ 0 / π_phi 0) * normalizedAdvantage R 0))
        ((2 / 75) * normalizedAdvantage R 0) 0 := by
      have hr : HasDerivAt (fun θ ↦ π θ 0 / π_phi 0) 2 0 := by
        convert (hasDerivAt_softmaxThree 0).div_const (π_phi 0) using 1
        simp [π_phi]; norm_num
      have hs := (hasDerivAt_shapingFun (γ := γ) (x := π 0 0 / π_phi 0)
        (by simp [π, π_phi, hpi0, γ]; norm_num)).comp (h₂ := shapingFun γ) (0 : ℝ) hr
      rw [show π 0 0 / π_phi 0 = 2 by simp [π, π_phi, hpi0]; norm_num] at hs
      convert (hs.mul_const (normalizedAdvantage R 0)).const_mul (π_phi 0) using 1
      · rfl
      · rw [shapingDeriv_def]
        simp only [π_phi, γ, Matrix.cons_val_zero]
        norm_num
        ring
    have h1 : HasDerivAt
        (fun θ ↦ π_phi 1 * (shapingFun γ (π θ 1 / π_phi 1) * normalizedAdvantage R 1))
        ((-1 / 6) * normalizedAdvantage R 0) 0 := by
      have hr : HasDerivAt (fun θ ↦ π θ 1 / π_phi 1) (-1 / 2) 0 := by
        convert (hasDerivAt_softmaxThree 1).div_const (π_phi 1) using 1
        simp [π_phi]; norm_num
      have hs := (hasDerivAt_shapingFun (γ := γ) (x := π 0 1 / π_phi 1)
        (by simp [π, π_phi, hpi1, γ]; norm_num)).comp (h₂ := shapingFun γ) (0 : ℝ) hr
      rw [show π 0 1 / π_phi 1 = 1 / 2 by simp [π, π_phi, hpi1]; norm_num] at hs
      convert (hs.mul_const (normalizedAdvantage R 1)).const_mul (π_phi 1) using 1
      · rfl
      · rw [shapingDeriv_def]
        simp only [π_phi, γ, hA1, Matrix.cons_val_one, Matrix.cons_val_zero]
        norm_num
        ring
    have h2 : HasDerivAt
        (fun θ ↦ π_phi 2 * (shapingFun γ (π θ 2 / π_phi 2) * normalizedAdvantage R 2)) 0 0 := by
      have hr : HasDerivAt (fun θ ↦ π θ 2 / π_phi 2) 0 0 := by
        convert (hasDerivAt_softmaxThree 2).div_const (π_phi 2) using 1
        simp [π_phi]
      have hs := (hasDerivAt_shapingFun (γ := γ) (x := π 0 2 / π_phi 2)
        (by simp [π, π_phi, hpi2, γ]; norm_num)).comp (h₂ := shapingFun γ) (0 : ℝ) hr
      convert (hs.mul_const (normalizedAdvantage R 2)).const_mul (π_phi 2) using 1
      · rfl
      · ring
    have hsum :
        (fun θ ↦ ∑ v : Fin 3,
          π_phi v * (shapingFun γ (π θ v / π_phi v) * normalizedAdvantage R v)) =
          fun θ ↦
            π_phi 0 * (shapingFun γ (π θ 0 / π_phi 0) * normalizedAdvantage R 0) +
            π_phi 1 * (shapingFun γ (π θ 1 / π_phi 1) * normalizedAdvantage R 1) +
            π_phi 2 * (shapingFun γ (π θ 2 / π_phi 2) * normalizedAdvantage R 2) := by
      ext θ
      simp [Fin.sum_univ_three, add_assoc]
    rw [hsum]
    convert (h0.add h1).add h2 using 1
    ring
  have h_mix_deriv :
      HasDerivAt
        (fun θ ↦
          (1 / 2 : ℝ) * (∑ u : Fin 3, π_old u * ((π θ u / π_old u) * normalizedAdvantage R u)) +
          (1 / 2 : ℝ) * (∑ v : Fin 3,
            π_phi v * (shapingFun γ (π θ v / π_phi v) * normalizedAdvantage R v)))
        ((-7 / 100) * normalizedAdvantage R 0) 0 := by
    convert (h_on_deriv.const_mul (1 / 2 : ℝ)).add (h_off_deriv.const_mul (1 / 2 : ℝ)) using 1
    ring
  refine ⟨π, π_old, π_phi, R, γ, by norm_num [γ], by norm_num [γ], hstd_pos,
    softmaxThree_pos, ?_, rfl, ?_, ?_, h_on_deriv.deriv, ?_, ?_⟩
  · intro θ
    have hden : Real.exp θ + Real.exp (-θ) + 1 ≠ 0 := (softmaxThree_denom_pos θ).ne'
    simp only [π, softmaxThree, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hden]
  · intro v
    fin_cases v <;> simp [π_phi]
  · simp [π_phi, Fin.sum_univ_three]
    norm_num
  · rw [h_off_deriv.deriv]
    exact mul_ne_zero (by norm_num) hA0_pos.ne'
  · rw [h_mix_deriv.deriv]
    exact mul_ne_zero (by norm_num) hA0_pos.ne'

/-! ### Section 3.1.2: Adaptive Step Size and Variance Reduction -/

/-- For $\gamma > 0$, the shaping derivative $f'_\gamma(x) = \frac{\gamma}{(x + \gamma)^2}$ is
strictly decreasing on $[0, \infty)$. -/
theorem shapingDeriv_strictAntiOn {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (shapingDeriv γ) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have hxγ : 0 < x + γ := by linarith
  have hsq : (x + γ) ^ 2 < (y + γ) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  simp only [shapingDeriv_def]
  exact div_lt_div_of_pos_left hγ (sq_pos_of_pos hxγ) hsq

/-- At $x = 0$, $f'_\gamma(0) = \gamma^{-1}$. -/
@[simp, grind =]
theorem shapingDeriv_zero (γ : ℝ) : shapingDeriv γ 0 = γ⁻¹ := by
  rw [shapingDeriv_def, zero_add, sq]
  by_cases hγ : γ = 0
  · simp [hγ]
  · rw [div_mul_cancel_left₀ hγ]

/-- Early-training adaptive step-size limit: for $\gamma \ne 0$,
$\lim_{x \to 0} f'_\gamma(x) = \gamma^{-1}$. -/
theorem tendsto_shapingDeriv_nhds_zero {γ : ℝ} (hγ : γ ≠ 0) :
    Tendsto (shapingDeriv γ) (𝓝 0) (𝓝 γ⁻¹) := by
  rw [← shapingDeriv_zero γ]
  have hcont : ContinuousAt (fun x : ℝ ↦ γ / (x + γ) ^ 2) 0 :=
    continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2)
      (pow_ne_zero 2 (by simpa using hγ))
  have h_eq : (fun x : ℝ ↦ γ / (x + γ) ^ 2) = shapingDeriv γ :=
    funext fun x ↦ (shapingDeriv_def γ x).symm
  rw [h_eq] at hcont
  exact hcont.tendsto

/-- For $0 < \gamma < 1$, the shaping derivative at $x = 0$ exceeds $1$:
$f'_\gamma(0) = \gamma^{-1} > 1$. -/
theorem one_lt_shapingDeriv_zero {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    1 < shapingDeriv γ 0 := by
  rw [shapingDeriv_zero]
  exact (one_lt_inv₀ hγ0).mpr hγ1

/-- For $0 < \gamma < 1$ and $x \ge 0$, the shaping derivative amplifies the off-policy gradient
($f'_\gamma(x) > 1$) if and only if $x < \sqrt{\gamma} - \gamma$. -/
theorem one_lt_shapingDeriv_iff {γ x : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ < 1) (hx : 0 ≤ x) :
    1 < shapingDeriv γ x ↔ x < Real.sqrt γ - γ := by
  have hxγ : 0 < x + γ := by linarith
  rw [shapingDeriv_def, one_lt_div (sq_pos_of_pos hxγ)]
  constructor
  · intro h
    have hlt : x + γ < Real.sqrt γ := by
      rw [← Real.sqrt_sq hxγ.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h
    linarith
  · intro h
    have hlt : x + γ < Real.sqrt γ := by linarith
    have hsq : (x + γ) ^ 2 < (Real.sqrt γ) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg γ]) hlt
    simpa only [Real.sq_sqrt hγ0.le] using hsq

/-- For $0 < \gamma < 1$ and $0 \le x < \sqrt{\gamma} - \gamma$, we have $1 < f'_\gamma(x)$. -/
theorem one_lt_shapingDeriv_of_lt {γ x : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hx0 : 0 ≤ x)
    (hx : x < Real.sqrt γ - γ) : 1 < shapingDeriv γ x :=
  (one_lt_shapingDeriv_iff hγ0 hγ1 hx0).mpr hx

/-- At $x = 1$, $f'_\gamma(1) = \frac{\gamma}{(1 + \gamma)^2}$. -/
@[simp, grind =]
theorem shapingDeriv_one (γ : ℝ) : shapingDeriv γ 1 = γ / (1 + γ) ^ 2 := rfl

/-- Near-policy limit at $x = 1$: for $1 + \gamma \ne 0$,
$\lim_{x \to 1} f'_\gamma(x) = \frac{\gamma}{(1 + \gamma)^2}$. -/
theorem tendsto_shapingDeriv_nhds_one {γ : ℝ} (hγ : 1 + γ ≠ 0) :
    Tendsto (shapingDeriv γ) (𝓝 1) (𝓝 (γ / (1 + γ) ^ 2)) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ γ / (x + γ) ^ 2) 1 :=
    continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2) (pow_ne_zero 2 hγ)
  have h_eq : (fun x : ℝ ↦ γ / (x + γ) ^ 2) = shapingDeriv γ :=
    funext fun x ↦ (shapingDeriv_def γ x).symm
  rw [h_eq] at hcont
  exact hcont.tendsto

/-- For $\gamma > 0$, $f'_\gamma(1) = \frac{\gamma}{(1 + \gamma)^2} < \gamma$. -/
theorem shapingDeriv_one_lt_gamma {γ : ℝ} (hγ : 0 < γ) : shapingDeriv γ 1 < γ := by
  rw [shapingDeriv_one]
  have hsq : 1 < (1 + γ) ^ 2 := by nlinarith
  exact div_lt_self hγ hsq

/-- First-order small-$\gamma$ asymptotic at $x = 1$:
$\lim_{\gamma \to 0^+} \frac{f'_\gamma(1)}{\gamma} = 1$. -/
theorem tendsto_shapingDeriv_one_div_gamma :
    Tendsto (fun γ : ℝ ↦ shapingDeriv γ 1 / γ) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun γ : ℝ ↦ ((1 + γ) ^ 2)⁻¹) 0 :=
    ((continuousAt_const.add continuousAt_id).pow 2).inv₀ (by norm_num)
  have h0 : Tendsto (fun γ : ℝ ↦ ((1 + γ) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using ht
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hγne : γ ≠ 0 := ne_of_gt hγ
  rw [shapingDeriv_one, div_div, mul_comm ((1 + γ) ^ 2) γ, ← div_div, div_self hγne, one_div]

/-- Exact variance scaling at $\pi_\theta / \pi_\phi = 1$:
$\mathrm{Var}(f'_\gamma(1) G) = \left(\frac{\gamma}{(1 + \gamma)^2}\right)^2 \mathrm{Var}(G)$. -/
theorem variance_shapingDeriv_one_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (γ : ℝ) (G : Ω → ℝ) :
    Var[fun ω ↦ shapingDeriv γ 1 * G ω; μ] = (γ / (1 + γ) ^ 2) ^ 2 * Var[G; μ] := by
  rw [ProbabilityTheory.variance_const_mul, shapingDeriv_one]

/-- Variance reduction upper bound for $\gamma \ge 0$:
$\mathrm{Var}(f'_\gamma(1) G) \le \gamma^2 \mathrm{Var}(G)$. -/
theorem variance_shapingDeriv_one_mul_le_sq_gamma {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {γ : ℝ} (hγ : 0 ≤ γ) (G : Ω → ℝ) :
    Var[fun ω ↦ shapingDeriv γ 1 * G ω; μ] ≤ γ ^ 2 * Var[G; μ] := by
  rw [variance_shapingDeriv_one_mul]
  have hle : γ / (1 + γ) ^ 2 ≤ γ := by
    rcases eq_or_lt_of_le hγ with rfl | hpos
    · norm_num
    · exact (shapingDeriv_one_lt_gamma hpos).le
  have hnonneg : 0 ≤ γ / (1 + γ) ^ 2 := div_nonneg hγ (sq_nonneg _)
  have hsq : (γ / (1 + γ) ^ 2) ^ 2 ≤ γ ^ 2 := sq_le_sq' (by linarith) hle
  exact mul_le_mul_of_nonneg_right hsq (ProbabilityTheory.variance_nonneg G μ)

/-- Asymptotic variance-reduction limit as $\gamma \to 0^+$:
$\lim_{\gamma \to 0^+} \frac{\mathrm{Var}(f'_\gamma(1) G)}{\gamma^2} = \mathrm{Var}(G)$. -/
theorem tendsto_variance_shapingDeriv_one_div_sq_gamma {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Ω → ℝ) :
    Tendsto (fun γ : ℝ ↦ Var[fun ω ↦ shapingDeriv γ 1 * G ω; μ] / γ ^ 2)
      (𝓝[>] 0) (𝓝 Var[G; μ]) := by
  have hcont : ContinuousAt (fun γ : ℝ ↦ ((1 + γ) ^ 2)⁻¹ ^ 2 * Var[G; μ]) 0 :=
    ((((continuousAt_const.add continuousAt_id).pow 2).inv₀ (by norm_num)).pow 2).mul
      continuousAt_const
  have h0 : Tendsto (fun γ : ℝ ↦ ((1 + γ) ^ 2)⁻¹ ^ 2 * Var[G; μ]) (𝓝[>] 0) (𝓝 Var[G; μ]) := by
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using ht
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hγne : γ ≠ 0 := ne_of_gt hγ
  rw [variance_shapingDeriv_one_mul]
  field_simp [hγne]

private theorem shaped_offPolicy_integrand_eq_one_mul {Ω : Type*} (γ : ℝ)
    (π_θ π_φ score B : Ω → ℝ) (h_eq : ∀ ω, π_θ ω = π_φ ω) (h_ne : ∀ ω, π_φ ω ≠ 0) :
    (fun ω ↦ shapingDeriv γ (π_θ ω / π_φ ω) * ((π_θ ω / π_φ ω) * score ω * B ω)) =
      fun ω ↦ shapingDeriv γ 1 * ((π_θ ω / π_φ ω) * score ω * B ω) := by
  ext ω
  rw [h_eq ω, div_self (h_ne ω)]

/-- When $\pi_\theta(\omega) = \pi_\phi(\omega) \ne 0$ everywhere, the variance of the shaped
off-policy policy-gradient integrand equals
$\left(\frac{\gamma}{(1 + \gamma)^2}\right)^2 \mathrm{Var}\!\left(\frac{\pi_\theta}{\pi_\phi}
\nabla \log \pi_\theta \cdot \hat{B}\right)$. -/
theorem variance_shaped_offPolicy_integrand_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (γ : ℝ)
    (π_θ π_φ score B : Ω → ℝ)
    (h_eq : ∀ ω, π_θ ω = π_φ ω) (h_ne : ∀ ω, π_φ ω ≠ 0) :
    Var[fun ω ↦ shapingDeriv γ (π_θ ω / π_φ ω) * ((π_θ ω / π_φ ω) * score ω * B ω); μ] =
      (γ / (1 + γ) ^ 2) ^ 2 * Var[fun ω ↦ (π_θ ω / π_φ ω) * score ω * B ω; μ] := by
  rw [shaped_offPolicy_integrand_eq_one_mul γ π_θ π_φ score B h_eq h_ne]
  exact variance_shapingDeriv_one_mul μ γ (fun ω ↦ (π_θ ω / π_φ ω) * score ω * B ω)

/-- Variance reduction inequality for the shaped off-policy policy-gradient integrand when
$\pi_\theta = \pi_\phi$ and $\gamma \ge 0$. -/
theorem variance_shaped_offPolicy_integrand_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {γ : ℝ} (hγ : 0 ≤ γ)
    (π_θ π_φ score B : Ω → ℝ)
    (h_eq : ∀ ω, π_θ ω = π_φ ω) (h_ne : ∀ ω, π_φ ω ≠ 0) :
    Var[fun ω ↦ shapingDeriv γ (π_θ ω / π_φ ω) * ((π_θ ω / π_φ ω) * score ω * B ω); μ] ≤
      γ ^ 2 * Var[fun ω ↦ (π_θ ω / π_φ ω) * score ω * B ω; μ] := by
  rw [shaped_offPolicy_integrand_eq_one_mul γ π_θ π_φ score B h_eq h_ne]
  exact variance_shapingDeriv_one_mul_le_sq_gamma μ hγ
    (fun ω ↦ (π_θ ω / π_φ ω) * score ω * B ω)

/-- Asymptotic variance-reduction limit as $\gamma \to 0^+$ for the shaped off-policy
policy-gradient integrand when $\pi_\theta = \pi_\phi$. -/
theorem tendsto_variance_shaped_offPolicy_integrand_div_sq_gamma
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (π_θ π_φ score B : Ω → ℝ)
    (h_eq : ∀ ω, π_θ ω = π_φ ω) (h_ne : ∀ ω, π_φ ω ≠ 0) :
    Tendsto
      (fun γ : ℝ ↦
        Var[fun ω ↦ shapingDeriv γ (π_θ ω / π_φ ω) *
          ((π_θ ω / π_φ ω) * score ω * B ω); μ] / γ ^ 2)
      (𝓝[>] 0) (𝓝 Var[fun ω ↦ (π_θ ω / π_φ ω) * score ω * B ω; μ]) := by
  have heq :
      (fun γ : ℝ ↦
        Var[fun ω ↦ shapingDeriv γ (π_θ ω / π_φ ω) *
          ((π_θ ω / π_φ ω) * score ω * B ω); μ] / γ ^ 2) =
        fun γ : ℝ ↦
          Var[fun ω ↦ shapingDeriv γ 1 * ((π_θ ω / π_φ ω) * score ω * B ω); μ] / γ ^ 2 := by
    ext γ
    rw [shaped_offPolicy_integrand_eq_one_mul γ π_θ π_φ score B h_eq h_ne]
  rw [heq]
  exact tendsto_variance_shapingDeriv_one_div_sq_gamma μ
    (fun ω ↦ (π_θ ω / π_φ ω) * score ω * B ω)

end Papers.arxiv_2507_12931
