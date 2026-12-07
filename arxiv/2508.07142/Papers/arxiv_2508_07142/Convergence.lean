/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2508_07142.DescentLemmas

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence Theorems for Low-Precision Stochastic Gradient Descent

Formalization of Theorem 1, Theorem 2, Remark 1,
stepsize-halving and Robbins–Monro schedule properties, and the full-precision comparison from
"Why Does Stochastic Gradient Descent Slow Down in Low-Precision Training?" (`arXiv:2508.07142v4`,
Section 4 and Appendix).

## Main declarations

* `Papers.arxiv_2508_07142.fixed_stepsize_contraction_bounds`: proof that
  `0 < ᾱ * c * μ_q ≤ c / L ≤ 1` when `0 < ᾱ ≤ μ_q / (L * M̃_G)`.
* `Papers.arxiv_2508_07142.theorem1_one_step`,
  `Papers.arxiv_2508_07142.theorem1_fixed_stepsize`,
  `Papers.arxiv_2508_07142.theorem1_fixed_stepsize_deterministic_init`,
  `Papers.arxiv_2508_07142.theorem1_tendsto`,
  `Papers.arxiv_2508_07142.theorem1_shrinkage_slowdown`,
  `Papers.arxiv_2508_07142.theorem1_stepsize_halving_stage`: fixed-stepsize linear-plus-floor
  bound `(17)`, asymptotic limit `ᾱ * L * M̃ / (2 * c * μ_q)`, slowdown comparison for `q_min < 1`,
  and dyadic stepsize-halving stage bound.
* `Papers.arxiv_2508_07142.robbins_monro_not_summable`,
  `Papers.arxiv_2508_07142.robbins_monro_sq_summable`: Robbins–Monro conditions
  `∑ α_k = ∞` and `∑ α_k ^ 2 < ∞` for `α_k = β / (γ + k)`.
* `Papers.arxiv_2508_07142.theorem2_one_step`,
  `Papers.arxiv_2508_07142.theorem2_diminishing_stepsize`,
  `Papers.arxiv_2508_07142.theorem2_diminishing_stepsize_deterministic_init`,
  `Papers.arxiv_2508_07142.remark1_tendsto_zero`: diminishing-stepsize `O(1 / k)` suboptimality
  bound `(25)` and asymptotic convergence `𝔼[F(w_k) - F_*] → 0` (Theorem 2 and Remark 1).
* `Papers.arxiv_2508_07142.inflationFactor_identity`,
  `Papers.arxiv_2508_07142.nu_le_nu_q_of_one_le_inflationFactor`,
  `Papers.arxiv_2508_07142.diminishing_bound_weakened`: full-precision comparison via the
  inflation factor `ρ = (M̃ / M) * ((β * c * μ - 1) / (β * c * μ_q - 1))`.

## Source correspondence

From `contents/4-theory.tex` and
`contents/appendix.tex` (`arXiv:2508.07142v4`):

* `contents/4-theory.tex` `\label{theory1}` and `contents/appendix.tex`
  `\label{eq18}`–`\label{eq23}`: `fixed_stepsize_contraction_bounds`, `theorem1_one_step`,
  `theorem1_fixed_stepsize`, `theorem1_fixed_stepsize_deterministic_init`, `theorem1_tendsto`,
  `theorem1_shrinkage_slowdown`, `theorem1_stepsize_halving_stage`.
* `contents/4-theory.tex` `\label{theorem2}`, Remark 1, and
  `contents/appendix.tex` `\label{eq27}`–`\label{eq33}`: `robbins_monro_not_summable`,
  `robbins_monro_sq_summable`, `theorem2_one_step`, `theorem2_diminishing_stepsize`,
  `theorem2_diminishing_stepsize_deterministic_init`, `remark1_tendsto_zero`.
* `contents/4-theory.tex` (Comparison with full precision): `inflationFactor_identity`,
  `nu_le_nu_q_of_one_le_inflationFactor`, `diminishing_bound_weakened`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped MeasureTheory InnerProductSpace

namespace Papers.arxiv_2508_07142

/-! ### Theorem 1: Fixed-stepsize linear convergence with quantization floor -/

section Theorem1

/-- Contraction parameter bounds `0 < ᾱ * c * μ_q ≤ c / L ≤ 1` when `0 < c ≤ L`,
`0 < ᾱ ≤ μ_q / (L * M̃_G)`, and `0 < μ_q ^ 2 ≤ M̃_G`. -/
theorem fixed_stepsize_contraction_bounds {αBar c L μ_q M_tildeG : ℝ}
    (hc : 0 < c) (hcL : c ≤ L) (hα_pos : 0 < αBar)
    (hα_ub : αBar ≤ μ_q / (L * M_tildeG))
    (hμq_pos : 0 < μ_q) (hμq_sq : μ_q ^ 2 ≤ M_tildeG) :
    0 < αBar * c * μ_q ∧ αBar * c * μ_q ≤ c / L ∧ c / L ≤ 1 ∧
      0 ≤ 1 - αBar * c * μ_q ∧ 1 - αBar * c * μ_q < 1 := by
  have hL_pos : 0 < L := hc.trans_le hcL
  have hMG_pos : 0 < M_tildeG := lt_of_lt_of_le (sq_pos_of_pos hμq_pos) hμq_sq
  have hprod_pos : 0 < αBar * c * μ_q := by positivity
  have hstep1 : αBar * c * μ_q ≤ (μ_q / (L * M_tildeG)) * c * μ_q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_ub hc.le) hμq_pos.le
  have hstep2 : (μ_q / (L * M_tildeG)) * c * μ_q = (c * μ_q ^ 2) / (L * M_tildeG) := by ring
  have hstep3 : (c * μ_q ^ 2) / (L * M_tildeG) ≤ (c * M_tildeG) / (L * M_tildeG) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμq_sq hc.le) (by positivity)
  have hstep4 : (c * M_tildeG) / (L * M_tildeG) = c / L :=
    mul_div_mul_right c L hMG_pos.ne'
  have hcL_le_one : c / L ≤ 1 := (div_le_one hL_pos).2 hcL
  have hle_one : αBar * c * μ_q ≤ 1 := by linarith
  exact ⟨hprod_pos, by linarith, hcL_le_one, sub_nonneg.2 hle_one, sub_lt_self 1 hprod_pos⟩

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]

/-- One-step expected suboptimality contraction `(18)`–`(23)` for any stepsize `α_k` satisfying
`0 < α_k ≤ μ_q / (L * M̃_G)`. -/
theorem stepsize_one_step_contraction {μℙ : Measure Ω} [IsProbabilityMeasure μℙ]
    {ℱ : Filtration ℕ m₀} {L c μ μG qMin qMax M MV Mε MεV : ℝ}
    {F : E → ℝ} {gradF : E → E} {wStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hc : 0 < c) (hconv : StrongConvexOn univ c F)
    {w tildeG : ℕ → Ω → E} {α : ℕ → ℝ}
    (hiter : isQuantizedSgdIterates w α tildeG)
    (hmom : HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG (F wStar) μ μG qMin qMax M MV Mε MεV)
    {k : ℕ} (hk : 1 ≤ k) (hα_pos : 0 < α k)
    (hα_ub : α k ≤ effectiveStepCoeff qMin μ / (L * tildeMG qMax μG MV MεV))
    (hw_meas : StronglyMeasurable[ℱ k] (w k))
    (hFw_int : Integrable (fun ω ↦ F (w k ω)) μℙ)
    (hF_succ_int : Integrable (fun ω ↦ F (w (k + 1) ω)) μℙ)
    (htildeG_int : Integrable (tildeG k) μℙ)
    (hinner_int : Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ)
    (hgrad_sq_int : Integrable (fun ω ↦ ‖gradF (w k ω)‖ ^ 2) μℙ) :
    ∫ ω, (F (w (k + 1) ω) - F wStar) ∂μℙ ≤
      (1 - α k * c * effectiveStepCoeff qMin μ) * (∫ ω, (F (w k ω) - F wStar) ∂μℙ) +
        1 / 2 * (α k) ^ 2 * L * tildeM qMax M Mε := by
  have ⟨_, ⟨hμ, hμG, hqMin, hqMax, _⟩, _, _, ⟨_, hMV, _, hMεV⟩, _⟩ := hmom
  have ⟨_, hL_pos⟩ := strong_convex_le_smooth hc hconv hsmooth
  have hMG_pos : 0 < tildeMG qMax μG MV MεV := tildeMG_pos hμ hμG hqMin hqMax hMV hMεV
  have hlem2 := lemma2_integral hsmooth hiter hmom hk hα_pos.le hw_meas hFw_int hF_succ_int
    htildeG_int hinner_int hsq_int hgrad_sq_int
  have hα_prod : α k * L * tildeMG qMax μG MV MεV ≤ effectiveStepCoeff qMin μ := by
    have h1 := (le_div_iff₀ (mul_pos hL_pos hMG_pos)).1 hα_ub
    linarith [show α k * (L * tildeMG qMax μG MV MεV) =
      α k * L * tildeMG qMax μG MV MεV by ring]
  have hcoeff_ge :
      1 / 2 * effectiveStepCoeff qMin μ ≤
        qMin * μ - 1 / 2 * α k * L * tildeMG qMax μG MV MεV := by
    rw [effectiveStepCoeff_def] at hα_prod ⊢
    linarith
  have hgrad_int_nn : 0 ≤ ∫ ω, ‖gradF (w k ω)‖ ^ 2 ∂μℙ :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hstep19 :
      ∫ ω, F (w (k + 1) ω) ∂μℙ - ∫ ω, F (w k ω) ∂μℙ ≤
        -(1 / 2 * α k * effectiveStepCoeff qMin μ * ∫ ω, ‖gradF (w k ω)‖ ^ 2 ∂μℙ) +
          1 / 2 * (α k) ^ 2 * L * tildeM qMax M Mε := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff_ge (mul_nonneg hα_pos.le hgrad_int_nn)
    linarith
  have hpl_int :
      2 * c * (∫ ω, (F (w k ω) - F wStar) ∂μℙ) ≤ ∫ ω, ‖gradF (w k ω)‖ ^ 2 ∂μℙ := by
    have hpt :
        ∀ ω, 2 * c * (F (w k ω) - F wStar) ≤ ‖gradF (w k ω)‖ ^ 2 := fun ω ↦
      polyak_lojasiewicz_of_strongly_convex hc hconv hsmooth.hasFDerivAt (w k ω) wStar
    have hmono := integral_mono ((hFw_int.sub (integrable_const _)).const_mul (2 * c))
      hgrad_sq_int hpt
    rwa [integral_const_mul] at hmono
  have hμq_pos : 0 < effectiveStepCoeff qMin μ := mul_pos hqMin hμ
  have hstep20 :
      ∫ ω, F (w (k + 1) ω) ∂μℙ - ∫ ω, F (w k ω) ∂μℙ ≤
        -(α k * c * effectiveStepCoeff qMin μ * ∫ ω, (F (w k ω) - F wStar) ∂μℙ) +
          1 / 2 * (α k) ^ 2 * L * tildeM qMax M Mε := by
    have hmul := mul_le_mul_of_nonneg_left hpl_int
      (show 0 ≤ 1 / 2 * α k * effectiveStepCoeff qMin μ by positivity)
    linarith
  have hsub_succ :
      ∫ ω, (F (w (k + 1) ω) - F wStar) ∂μℙ = ∫ ω, F (w (k + 1) ω) ∂μℙ - F wStar := by
    rw [integral_sub hF_succ_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hsub_curr :
      ∫ ω, (F (w k ω) - F wStar) ∂μℙ = ∫ ω, F (w k ω) ∂μℙ - F wStar := by
    rw [integral_sub hFw_int (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hsub_curr] at hstep20
  rw [hsub_succ, hsub_curr]
  linarith

/-- One-step expected suboptimality contraction `(18)`–`(23)` for fixed stepsize `αBar`. -/
theorem theorem1_one_step {μℙ : Measure Ω} [IsProbabilityMeasure μℙ] {ℱ : Filtration ℕ m₀}
    {L c μ μG qMin qMax M MV Mε MεV αBar : ℝ}
    {F : E → ℝ} {gradF : E → E} {wStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hc : 0 < c) (hconv : StrongConvexOn univ c F)
    {w tildeG : ℕ → Ω → E}
    (hiter : isQuantizedSgdIterates w (fun _ ↦ αBar) tildeG)
    (hmom : HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG (F wStar) μ μG qMin qMax M MV Mε MεV)
    (hα_pos : 0 < αBar)
    (hα_ub : αBar ≤ effectiveStepCoeff qMin μ / (L * tildeMG qMax μG MV MεV))
    {k : ℕ} (hk : 1 ≤ k)
    (hw_meas : StronglyMeasurable[ℱ k] (w k))
    (hFw_int : Integrable (fun ω ↦ F (w k ω)) μℙ)
    (hF_succ_int : Integrable (fun ω ↦ F (w (k + 1) ω)) μℙ)
    (htildeG_int : Integrable (tildeG k) μℙ)
    (hinner_int : Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ)
    (hgrad_sq_int : Integrable (fun ω ↦ ‖gradF (w k ω)‖ ^ 2) μℙ) :
    ∫ ω, (F (w (k + 1) ω) - F wStar) ∂μℙ ≤
      (1 - αBar * c * effectiveStepCoeff qMin μ) * (∫ ω, (F (w k ω) - F wStar) ∂μℙ) +
        1 / 2 * αBar ^ 2 * L * tildeM qMax M Mε :=
  stepsize_one_step_contraction hsmooth hc hconv hiter hmom hk hα_pos hα_ub
    hw_meas hFw_int hF_succ_int htildeG_int hinner_int hsq_int hgrad_sq_int

/-- **Theorem 1 (`(17)`, Strongly Convex Objective, Fixed Stepsize with Quantization)**:
under Assumptions 1–3 with `F_inf = F_*` and `0 < ᾱ ≤ μ_q / (L * M̃_G)` where `μ_q = q_min * μ`,
gives the explicit non-asymptotic linear-plus-floor suboptimality bound `(17)` for all `k ≥ 1`. -/
theorem theorem1_fixed_stepsize {μℙ : Measure Ω} [IsProbabilityMeasure μℙ] {ℱ : Filtration ℕ m₀}
    {L c μ μG qMin qMax M MV Mε MεV αBar : ℝ}
    {F : E → ℝ} {gradF : E → E} {wStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hc : 0 < c) (hconv : StrongConvexOn univ c F)
    {w tildeG : ℕ → Ω → E}
    (hiter : isQuantizedSgdIterates w (fun _ ↦ αBar) tildeG)
    (hmom : HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG (F wStar) μ μG qMin qMax M MV Mε MεV)
    (hα_pos : 0 < αBar)
    (hα_ub : αBar ≤ effectiveStepCoeff qMin μ / (L * tildeMG qMax μG MV MεV))
    (hw_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (w k))
    (hFw_int : ∀ k ≥ 1, Integrable (fun ω ↦ F (w k ω)) μℙ)
    (htildeG_int : ∀ k ≥ 1, Integrable (tildeG k) μℙ)
    (hinner_int : ∀ k ≥ 1, Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ)
    (hgrad_sq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖gradF (w k ω)‖ ^ 2) μℙ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (F (w k ω) - F wStar) ∂μℙ ≤
      fixedStepLimit αBar L c qMin μ (tildeM qMax M Mε) +
        (1 - αBar * c * effectiveStepCoeff qMin μ) ^ (k - 1) *
          (∫ ω, (F (w 1 ω) - F wStar) ∂μℙ -
            fixedStepLimit αBar L c qMin μ (tildeM qMax M Mε)) := by
  have ⟨_, ⟨hμ, hμG, hqMin, hqMax, _⟩, _, _, ⟨_, hMV, _, hMεV⟩, _⟩ := hmom
  have ⟨hcL, _⟩ := strong_convex_le_smooth hc hconv hsmooth
  have hμq_pos : 0 < effectiveStepCoeff qMin μ := mul_pos hqMin hμ
  have hμq_sq : (effectiveStepCoeff qMin μ) ^ 2 ≤ tildeMG qMax μG MV MεV :=
    tildeMG_ge_effectiveStepCoeff_sq hμ hμG hqMin hqMax hMV hMεV
  have ⟨_, _, _, hnonneg, _⟩ :=
    fixed_stepsize_contraction_bounds hc hcL hα_pos hα_ub hμq_pos hμq_sq
  let limVal : ℝ := fixedStepLimit αBar L c qMin μ (tildeM qMax M Mε)
  let r : ℝ := 1 - αBar * c * effectiveStepCoeff qMin μ
  have hlim_eq :
      limVal - r * limVal = 1 / 2 * αBar ^ 2 * L * tildeM qMax M Mε := by
    dsimp only [limVal, r]
    rw [fixedStepLimit_def]
    have hden : 2 * c * effectiveStepCoeff qMin μ ≠ 0 := by positivity
    field_simp
    ring
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1step := theorem1_one_step hsmooth hc hconv hiter hmom hα_pos hα_ub hm
      (hw_meas m hm) (hFw_int m hm) (hFw_int (m + 1) (by omega)) (htildeG_int m hm)
      (hinner_int m hm) (hsq_int m hm) (hgrad_sq_int m hm)
    have hmul := mul_le_mul_of_nonneg_left ih hnonneg
    have hpow : r ^ (m + 1 - 1) = r * r ^ (m - 1) := by
      have hm1 : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hm1, pow_succ']
    dsimp only [limVal, r] at hmul hlim_eq hpow ⊢
    rw [hpow]
    linarith

/-- Specialization of Theorem 1 (`(17)`) to a deterministic initial iterate `w 1 ω = w₁`. -/
theorem theorem1_fixed_stepsize_deterministic_init {μℙ : Measure Ω} [IsProbabilityMeasure μℙ]
    {ℱ : Filtration ℕ m₀} {L c μ μG qMin qMax M MV Mε MεV αBar : ℝ}
    {F : E → ℝ} {gradF : E → E} {wStar w₁ : E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hc : 0 < c) (hconv : StrongConvexOn univ c F)
    {w tildeG : ℕ → Ω → E}
    (hiter : isQuantizedSgdIterates w (fun _ ↦ αBar) tildeG)
    (hmom : HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG (F wStar) μ μG qMin qMax M MV Mε MεV)
    (hw₁ : ∀ ω : Ω, w 1 ω = w₁)
    (hα_pos : 0 < αBar)
    (hα_ub : αBar ≤ effectiveStepCoeff qMin μ / (L * tildeMG qMax μG MV MεV))
    (hw_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (w k))
    (hFw_int : ∀ k ≥ 1, Integrable (fun ω ↦ F (w k ω)) μℙ)
    (htildeG_int : ∀ k ≥ 1, Integrable (tildeG k) μℙ)
    (hinner_int : ∀ k ≥ 1, Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ)
    (hgrad_sq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖gradF (w k ω)‖ ^ 2) μℙ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (F (w k ω) - F wStar) ∂μℙ ≤
      fixedStepLimit αBar L c qMin μ (tildeM qMax M Mε) +
        (1 - αBar * c * effectiveStepCoeff qMin μ) ^ (k - 1) *
          (F w₁ - F wStar - fixedStepLimit αBar L c qMin μ (tildeM qMax M Mε)) := by
  have hmain := theorem1_fixed_stepsize hsmooth hc hconv hiter hmom hα_pos hα_ub hw_meas
    hFw_int htildeG_int hinner_int hsq_int hgrad_sq_int hk
  have hinit : ∫ ω, (F (w 1 ω) - F wStar) ∂μℙ = F w₁ - F wStar := by
    simp only [hw₁, integral_const, probReal_univ, one_smul]
  rwa [hinit] at hmain

end Theorem1

section Theorem1Asymptotics

/-- Asymptotic limit `(17)` as `k → ∞` of the fixed-stepsize upper bound and its `1 / q_min`
scaling identity `ᾱ * L * M̃ / (2 * c * μ_q) = (1 / q_min) * (ᾱ * L * M̃ / (2 * c * μ))`. -/
theorem theorem1_tendsto {αBar L c qMin μ M_tilde initGap : ℝ}
    (hc : 0 < c) (hcL : c ≤ L) (hα_pos : 0 < αBar) (hμ_pos : 0 < μ) (hqMin : 0 < qMin)
    {M_tildeG : ℝ} (hα_ub : αBar ≤ effectiveStepCoeff qMin μ / (L * M_tildeG))
    (hμq_sq : (effectiveStepCoeff qMin μ) ^ 2 ≤ M_tildeG) :
    Tendsto
      (fun k : ℕ ↦
        fixedStepLimit αBar L c qMin μ M_tilde +
          (1 - αBar * c * effectiveStepCoeff qMin μ) ^ (k - 1) *
            (initGap - fixedStepLimit αBar L c qMin μ M_tilde))
      atTop (nhds (fixedStepLimit αBar L c qMin μ M_tilde)) ∧
    fixedStepLimit αBar L c qMin μ M_tilde =
      (1 / qMin) * (αBar * L * M_tilde / (2 * c * μ)) := by
  have hμq_pos : 0 < effectiveStepCoeff qMin μ := mul_pos hqMin hμ_pos
  have ⟨_, _, _, hnonneg, hlt_one⟩ :=
    fixed_stepsize_contraction_bounds hc hcL hα_pos hα_ub hμq_pos hμq_sq
  have hpow_lim :
      Tendsto (fun k : ℕ ↦ (1 - αBar * c * effectiveStepCoeff qMin μ) ^ (k - 1))
        atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt_one).comp
      (tendsto_sub_atTop_nat 1)
  have hlim :
      Tendsto
        (fun k : ℕ ↦
          fixedStepLimit αBar L c qMin μ M_tilde +
            (1 - αBar * c * effectiveStepCoeff qMin μ) ^ (k - 1) *
              (initGap - fixedStepLimit αBar L c qMin μ M_tilde))
        atTop (nhds (fixedStepLimit αBar L c qMin μ M_tilde)) := by
    simpa using tendsto_const_nhds.add
      (hpow_lim.mul_const (initGap - fixedStepLimit αBar L c qMin μ M_tilde))
  have hscale :
      fixedStepLimit αBar L c qMin μ M_tilde =
        (1 / qMin) * (αBar * L * M_tilde / (2 * c * μ)) := by
    rw [fixedStepLimit_def, effectiveStepCoeff_def]
    have hq0 : qMin ≠ 0 := hqMin.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hμ0 : μ ≠ 0 := hμ_pos.ne'
    field_simp
  exact ⟨hlim, hscale⟩

/-- Slowdown and error-floor inflation when `0 < q_min < 1`:
`1 - ᾱ * c * μ < 1 - ᾱ * c * μ_q` and (when `0 < M̃`)
`ᾱ * L * M̃ / (2 * c * μ) < fixedStepLimit ᾱ L c q_min μ M̃`. -/
theorem theorem1_shrinkage_slowdown {αBar L c qMin μ M_tilde : ℝ}
    (hα_pos : 0 < αBar) (hL_pos : 0 < L) (hc : 0 < c) (hμ_pos : 0 < μ)
    (hqMin_pos : 0 < qMin) (hqMin_lt : qMin < 1) (hM_pos : 0 < M_tilde) :
    1 - αBar * c * μ < 1 - αBar * c * effectiveStepCoeff qMin μ ∧
      αBar * L * M_tilde / (2 * c * μ) < fixedStepLimit αBar L c qMin μ M_tilde := by
  rw [effectiveStepCoeff_def, fixedStepLimit_def, effectiveStepCoeff_def]
  have hμq_lt : qMin * μ < μ := by nlinarith
  have hrate : 1 - αBar * c * μ < 1 - αBar * c * (qMin * μ) := by nlinarith [mul_pos hα_pos hc]
  have hden_pos : 0 < 2 * c * (qMin * μ) := by positivity
  have hden_lt : 2 * c * (qMin * μ) < 2 * c * μ := by nlinarith
  have hnum_pos : 0 < αBar * L * M_tilde := by positivity
  have hfloor : αBar * L * M_tilde / (2 * c * μ) < αBar * L * M_tilde / (2 * c * (qMin * μ)) :=
    div_lt_div_of_pos_left hnum_pos hden_pos hden_lt
  exact ⟨hrate, hfloor⟩

/-- Dyadic stepsize-halving stage complexity: for `α_r = α_1 * (1 / 2) ^ r` (`1 ≤ r`) with
`α_1 * c * μ_q ≤ 1`, if the optimality gap at the start of stage `r` satisfies
`gapStart ≤ 2 * F_{α_{r-1}}` and the stage length `m` satisfies
`Real.log 3 / (α_r * c * μ_q) ≤ m`, then after `m` fixed-stepsize updates at stepsize `α_r`
the bound drops to `≤ 2 * F_{α_r}`. -/
theorem theorem1_stepsize_halving_stage {α₁ L c qMin μ M_tilde gapStart : ℝ}
    (hα₁ : 0 < α₁) (hα₁_ub : α₁ * c * effectiveStepCoeff qMin μ ≤ 1)
    (hL : 0 ≤ L) (hc : 0 < c) (hμ : 0 < μ) (hqMin : 0 < qMin)
    (hM : 0 ≤ M_tilde) {r m : ℕ} (hr : 1 ≤ r)
    (hstart :
      gapStart ≤
        2 * fixedStepLimit (α₁ * (1 / 2 : ℝ) ^ (r - 1)) L c qMin μ M_tilde)
    (hm :
      Real.log 3 / ((α₁ * (1 / 2 : ℝ) ^ r) * c * effectiveStepCoeff qMin μ) ≤ (m : ℝ)) :
    fixedStepLimit (α₁ * (1 / 2 : ℝ) ^ r) L c qMin μ M_tilde +
      (1 - (α₁ * (1 / 2 : ℝ) ^ r) * c * effectiveStepCoeff qMin μ) ^ m *
        (gapStart - fixedStepLimit (α₁ * (1 / 2 : ℝ) ^ r) L c qMin μ M_tilde) ≤
      2 * fixedStepLimit (α₁ * (1 / 2 : ℝ) ^ r) L c qMin μ M_tilde := by
  let αr : ℝ := α₁ * (1 / 2 : ℝ) ^ r
  let Fr : ℝ := fixedStepLimit αr L c qMin μ M_tilde
  have hαr_pos : 0 < αr := by positivity
  have hFr_nn : 0 ≤ Fr := by
    dsimp only [Fr]
    rw [fixedStepLimit_def, effectiveStepCoeff_def]
    positivity
  have hhalf_pow : (1 / 2 : ℝ) ^ (r - 1) = 2 * (1 / 2 : ℝ) ^ r := by
    have hr1 : r = (r - 1) + 1 := by omega
    conv_rhs => rw [hr1, pow_succ']
    ring
  have hFprev :
      fixedStepLimit (α₁ * (1 / 2 : ℝ) ^ (r - 1)) L c qMin μ M_tilde = 2 * Fr := by
    dsimp only [Fr, αr]
    rw [fixedStepLimit_def, fixedStepLimit_def, hhalf_pow]
    ring
  have hgap_le : gapStart - Fr ≤ 3 * Fr := by linarith
  have hμq_pos : 0 < effectiveStepCoeff qMin μ := mul_pos hqMin hμ
  have hrate_pos : 0 < αr * c * effectiveStepCoeff qMin μ := by positivity
  have hhalf_le_one : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hrate_le_one : αr * c * effectiveStepCoeff qMin μ ≤ 1 := by
    calc αr * c * effectiveStepCoeff qMin μ
        = (α₁ * c * effectiveStepCoeff qMin μ) * (1 / 2 : ℝ) ^ r := by
            dsimp only [αr]; ring
      _ ≤ 1 * 1 := mul_le_mul hα₁_ub hhalf_le_one (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hbase_nn : 0 ≤ 1 - αr * c * effectiveStepCoeff qMin μ := sub_nonneg.2 hrate_le_one
  have h1_le_exp : 1 - αr * c * effectiveStepCoeff qMin μ ≤
      Real.exp (-(αr * c * effectiveStepCoeff qMin μ)) := by
    linarith [Real.add_one_le_exp (-(αr * c * effectiveStepCoeff qMin μ))]
  have hpow_le_exp : (1 - αr * c * effectiveStepCoeff qMin μ) ^ m ≤
      Real.exp (-((m : ℝ) * (αr * c * effectiveStepCoeff qMin μ))) := by
    calc (1 - αr * c * effectiveStepCoeff qMin μ) ^ m
        ≤ (Real.exp (-(αr * c * effectiveStepCoeff qMin μ))) ^ m :=
          pow_le_pow_left₀ hbase_nn h1_le_exp m
      _ = Real.exp (-((m : ℝ) * (αr * c * effectiveStepCoeff qMin μ))) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hlog_le : Real.log 3 ≤ (m : ℝ) * (αr * c * effectiveStepCoeff qMin μ) :=
    (div_le_iff₀ hrate_pos).1 hm
  have hexp_le_third :
      Real.exp (-((m : ℝ) * (αr * c * effectiveStepCoeff qMin μ))) ≤ 1 / 3 := by
    calc Real.exp (-((m : ℝ) * (αr * c * effectiveStepCoeff qMin μ)))
        ≤ Real.exp (-Real.log 3) := Real.exp_le_exp.2 (neg_le_neg hlog_le)
      _ = (Real.exp (Real.log 3))⁻¹ := Real.exp_neg (Real.log 3)
      _ = 1 / 3 := by rw [Real.exp_log (by norm_num), one_div]
  have hpow_le_third : (1 - αr * c * effectiveStepCoeff qMin μ) ^ m ≤ 1 / 3 :=
    hpow_le_exp.trans hexp_le_third
  have hpow_nn : 0 ≤ (1 - αr * c * effectiveStepCoeff qMin μ) ^ m := pow_nonneg hbase_nn m
  have hprod_le :
      (1 - αr * c * effectiveStepCoeff qMin μ) ^ m * (gapStart - Fr) ≤ Fr := by
    by_cases hsign : 0 ≤ gapStart - Fr
    · calc (1 - αr * c * effectiveStepCoeff qMin μ) ^ m * (gapStart - Fr)
          ≤ (1 / 3 : ℝ) * (3 * Fr) :=
            mul_le_mul hpow_le_third hgap_le hsign (by norm_num)
        _ = Fr := by ring
    · push Not at hsign
      have hneg : (1 - αr * c * effectiveStepCoeff qMin μ) ^ m * (gapStart - Fr) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpow_nn hsign.le
      exact hneg.trans hFr_nn
  dsimp only [Fr, αr] at hprod_le
  linarith

end Theorem1Asymptotics

/-! ### Theorem 2: Diminishing stepsizes, Robbins–Monro, and full-precision comparison -/

section RobbinsMonro

/-- Robbins–Monro divergence condition `∑_{k=1}^∞ α_k = ∞` for `α_k = β / (γ + k)`
(`0 < β`, `0 < γ`). -/
theorem robbins_monro_not_summable {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    ¬ Summable (fun k : ℕ ↦ diminishingStep β γ (k + 1)) := by
  intro hsum
  let c₀ : ℝ := β / (γ + 1)
  have hc₀_pos : 0 < c₀ := by positivity
  have hcomp : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := by
    have hscaled : Summable (fun k : ℕ ↦ c₀ * ((k : ℝ) + 1)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum
      rw [diminishingStep_def]
      dsimp only [c₀]
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hden_pos : 0 < γ + ((k + 1 : ℕ) : ℝ) := by positivity
      have hden_le : γ + ((k + 1 : ℕ) : ℝ) ≤ (γ + 1) * ((k : ℝ) + 1) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc β / (γ + 1) * ((k : ℝ) + 1)⁻¹
          = β / ((γ + 1) * ((k : ℝ) + 1)) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
        _ ≤ β / (γ + ((k + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_left hβ.le hden_pos hden_le
    simpa [hc₀_pos.ne'] using hscaled.mul_left c₀⁻¹
  have hshift : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    (summable_nat_add_iff 1).1 (by simpa [Nat.cast_add, Nat.cast_one] using hcomp)
  exact Real.not_summable_natCast_inv hshift

/-- Robbins–Monro square-summability condition `∑_{k=1}^∞ α_k ^ 2 < ∞` for `α_k = β / (γ + k)`
(`0 < β`, `0 < γ`). -/
theorem robbins_monro_sq_summable {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    Summable (fun k : ℕ ↦ (diminishingStep β γ (k + 1)) ^ 2) := by
  have hp : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  have hp_shift : Summable (fun k : ℕ ↦ β ^ 2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2))) :=
    ((summable_nat_add_iff 1).2 hp).mul_left (β ^ 2)
  refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hp_shift
  rw [diminishingStep_def]
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hle : β / (γ + ((k + 1 : ℕ) : ℝ)) ≤ β / ((k + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hβ.le hk1_pos (by linarith)
  calc (β / (γ + ((k + 1 : ℕ) : ℝ))) ^ 2
      ≤ (β / ((k + 1 : ℕ) : ℝ)) ^ 2 := by
        nlinarith [div_nonneg hβ.le (by positivity : 0 ≤ γ + ((k + 1 : ℕ) : ℝ))]
    _ = β ^ 2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) := by ring

end RobbinsMonro

section Theorem2

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]

/-- One-step expected suboptimality recurrence `(27)`–`(30)` for diminishing stepsizes
`α_k = β / (γ + k)`. -/
theorem theorem2_one_step {μℙ : Measure Ω} [IsProbabilityMeasure μℙ] {ℱ : Filtration ℕ m₀}
    {L c μ μG qMin qMax M MV Mε MεV β γ : ℝ}
    {F : E → ℝ} {gradF : E → E} {wStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hc : 0 < c) (hconv : StrongConvexOn univ c F)
    {w tildeG : ℕ → Ω → E}
    (hiter : isQuantizedSgdIterates w (diminishingStep β γ) tildeG)
    (hmom : HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG (F wStar) μ μG qMin qMax M MV Mε MεV)
    (hβ_pos : 0 < β) (hγ_pos : 0 < γ)
    (hα₁_ub : diminishingStep β γ 1 ≤ effectiveStepCoeff qMin μ / (L * tildeMG qMax μG MV MεV))
    {k : ℕ} (hk : 1 ≤ k)
    (hw_meas : StronglyMeasurable[ℱ k] (w k))
    (hFw_int : Integrable (fun ω ↦ F (w k ω)) μℙ)
    (hF_succ_int : Integrable (fun ω ↦ F (w (k + 1) ω)) μℙ)
    (htildeG_int : Integrable (tildeG k) μℙ)
    (hinner_int : Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ)
    (hgrad_sq_int : Integrable (fun ω ↦ ‖gradF (w k ω)‖ ^ 2) μℙ) :
    ∫ ω, (F (w (k + 1) ω) - F wStar) ∂μℙ ≤
      (1 - diminishingStep β γ k * c * effectiveStepCoeff qMin μ) *
          (∫ ω, (F (w k ω) - F wStar) ∂μℙ) +
        1 / 2 * (diminishingStep β γ k) ^ 2 * L * tildeM qMax M Mε := by
  have hk_cast : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
  have hαk_pos : 0 < diminishingStep β γ k := by
    rw [diminishingStep_def]
    positivity
  have hαk_le_α₁ : diminishingStep β γ k ≤ diminishingStep β γ 1 := by
    rw [diminishingStep_def, diminishingStep_def, Nat.cast_one]
    exact div_le_div_of_nonneg_left hβ_pos.le (by positivity) (by linarith)
  exact stepsize_one_step_contraction hsmooth hc hconv hiter hmom hk hαk_pos
    (hαk_le_α₁.trans hα₁_ub) hw_meas hFw_int hF_succ_int htildeG_int hinner_int
    hsq_int hgrad_sq_int

/-- **Theorem 2 (`(25)`, Strongly Convex Objective, Diminishing Stepsizes with Quantization)**:
under Assumptions 1–3 with `F_inf = F_*`, stepsize sequence `α_k = β / (γ + k)` with
`β > 1 / (c * μ_q)`, `γ > 0`, and `α_1 ≤ μ_q / (L * M̃_G)` where `μ_q = q_min * μ`, for all
`k ≥ 1`, `𝔼[F(w_k) - F_*] ≤ ν_q / (γ + k)`. -/
theorem theorem2_diminishing_stepsize {μℙ : Measure Ω} [IsProbabilityMeasure μℙ]
    {ℱ : Filtration ℕ m₀} {L c μ μG qMin qMax M MV Mε MεV β γ : ℝ}
    {F : E → ℝ} {gradF : E → E} {wStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hc : 0 < c) (hconv : StrongConvexOn univ c F)
    {w tildeG : ℕ → Ω → E}
    (hiter : isQuantizedSgdIterates w (diminishingStep β γ) tildeG)
    (hmom : HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG (F wStar) μ μG qMin qMax M MV Mε MεV)
    (hβ_gt : 1 / (c * effectiveStepCoeff qMin μ) < β)
    (hγ_pos : 0 < γ)
    (hα₁_ub : diminishingStep β γ 1 ≤ effectiveStepCoeff qMin μ / (L * tildeMG qMax μG MV MεV))
    (hw_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (w k))
    (hFw_int : ∀ k ≥ 1, Integrable (fun ω ↦ F (w k ω)) μℙ)
    (htildeG_int : ∀ k ≥ 1, Integrable (tildeG k) μℙ)
    (hinner_int : ∀ k ≥ 1, Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ)
    (hgrad_sq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖gradF (w k ω)‖ ^ 2) μℙ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (F (w k ω) - F wStar) ∂μℙ ≤
      diminishingRateConst β γ L c qMin μ (tildeM qMax M Mε)
        (∫ ω, (F (w 1 ω) - F wStar) ∂μℙ) / (γ + (k : ℝ)) := by
  have ⟨_, ⟨hμ, hμG, hqMin, hqMax, _⟩, _, _, ⟨hM, hMV, hMε, hMεV⟩, _⟩ := hmom
  have ⟨hcL, _⟩ := strong_convex_le_smooth hc hconv hsmooth
  have hμq_pos : 0 < effectiveStepCoeff qMin μ := mul_pos hqMin hμ
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ_gt
  have hα₁_pos : 0 < diminishingStep β γ 1 := by
    rw [diminishingStep_def, Nat.cast_one]
    positivity
  have hμq_sq : (effectiveStepCoeff qMin μ) ^ 2 ≤ tildeMG qMax μG MV MεV :=
    tildeMG_ge_effectiveStepCoeff_sq hμ hμG hqMin hqMax hMV hMεV
  have ⟨_, _, _, h1_nonneg, _⟩ :=
    fixed_stepsize_contraction_bounds hc hcL hα₁_pos hα₁_ub hμq_pos hμq_sq
  have hβcμq_gt_one : 1 < β * c * effectiveStepCoeff qMin μ := by
    have h1 := (div_lt_iff₀ (mul_pos hc hμq_pos)).1 hβ_gt
    linarith [show β * (c * effectiveStepCoeff qMin μ) =
      β * c * effectiveStepCoeff qMin μ by ring]
  let νq : ℝ := diminishingRateConst β γ L c qMin μ (tildeM qMax M Mε)
    (∫ ω, (F (w 1 ω) - F wStar) ∂μℙ)
  have hνq_ge_init : (γ + 1) * (∫ ω, (F (w 1 ω) - F wStar) ∂μℙ) ≤ νq :=
    le_max_right _ _
  have hνq_ge_quad :
      β ^ 2 * L * tildeM qMax M Mε / (2 * (β * c * effectiveStepCoeff qMin μ - 1)) ≤ νq :=
    le_max_left _ _
  have hνq_nn : 0 ≤ νq := by
    have htildeM_nn : 0 ≤ tildeM qMax M Mε := by rw [tildeM_def]; positivity
    have hL_nn : 0 ≤ L := hsmooth.nonneg
    have hnum_nn : 0 ≤ β ^ 2 * L * tildeM qMax M Mε := by positivity
    have hden_pos : 0 < 2 * (β * c * effectiveStepCoeff qMin μ - 1) := by linarith
    exact (div_nonneg hnum_nn hden_pos.le).trans hνq_ge_quad
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, le_div_iff₀ (by linarith)]
    linarith [show (∫ ω, (F (w 1 ω) - F wStar) ∂μℙ) * (γ + 1) =
      (γ + 1) * (∫ ω, (F (w 1 ω) - F wStar) ∂μℙ) by ring]
  | succ m hm ih =>
    have hm_cast : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
    let khat : ℝ := γ + (m : ℝ)
    have hkhat_gt_one : 1 < khat := by dsimp only [khat]; linarith
    have hkhat_pos : 0 < khat := by linarith
    have hαm_le_α₁ : diminishingStep β γ m ≤ diminishingStep β γ 1 := by
      rw [diminishingStep_def, diminishingStep_def, Nat.cast_one]
      exact div_le_div_of_nonneg_left hβ_pos.le (by positivity) (by linarith)
    have hm_nonneg : 0 ≤ 1 - diminishingStep β γ m * c * effectiveStepCoeff qMin μ := by
      have hle : diminishingStep β γ m * c * effectiveStepCoeff qMin μ ≤
          diminishingStep β γ 1 * c * effectiveStepCoeff qMin μ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hαm_le_α₁ hc.le) hμq_pos.le
      linarith
    have h1step := theorem2_one_step hsmooth hc hconv hiter hmom hβ_pos hγ_pos hα₁_ub hm
      (hw_meas m hm) (hFw_int m hm) (hFw_int (m + 1) (by omega)) (htildeG_int m hm)
      (hinner_int m hm) (hsq_int m hm) (hgrad_sq_int m hm)
    have hmul := mul_le_mul_of_nonneg_left ih hm_nonneg
    have h31 :
        ∫ ω, (F (w (m + 1) ω) - F wStar) ∂μℙ ≤
          (1 - β * c * effectiveStepCoeff qMin μ / khat) * (νq / khat) +
            β ^ 2 * L * tildeM qMax M Mε / (2 * khat ^ 2) := by
      have hαm_eq : diminishingStep β γ m = β / khat := rfl
      rw [hαm_eq] at h1step hmul
      have hterm1 :
          (1 - β / khat * c * effectiveStepCoeff qMin μ) * (νq / khat) =
            (1 - β * c * effectiveStepCoeff qMin μ / khat) * (νq / khat) := by
        ring
      have hterm2 :
          1 / 2 * (β / khat) ^ 2 * L * tildeM qMax M Mε =
            β ^ 2 * L * tildeM qMax M Mε / (2 * khat ^ 2) := by
        rw [div_pow]
        ring
      linarith
    have hquad_ineq :
        β ^ 2 * L * tildeM qMax M Mε ≤
          2 * (β * c * effectiveStepCoeff qMin μ - 1) * νq := by
      have h1 := (div_le_iff₀ (by linarith : 0 < 2 * (β * c * effectiveStepCoeff qMin μ - 1))).1
        hνq_ge_quad
      linarith [show νq * (2 * (β * c * effectiveStepCoeff qMin μ - 1)) =
        2 * (β * c * effectiveStepCoeff qMin μ - 1) * νq by ring]
    have h33 :
        (1 - β * c * effectiveStepCoeff qMin μ / khat) * (νq / khat) +
          β ^ 2 * L * tildeM qMax M Mε / (2 * khat ^ 2) ≤
        (khat - 1) / khat ^ 2 * νq := by
      have hkhat_ne : khat ≠ 0 := hkhat_pos.ne'
      have hsplit :
          (1 - β * c * effectiveStepCoeff qMin μ / khat) * (νq / khat) +
            β ^ 2 * L * tildeM qMax M Mε / (2 * khat ^ 2) =
          (khat - 1) / khat ^ 2 * νq -
            (2 * (β * c * effectiveStepCoeff qMin μ - 1) * νq -
              β ^ 2 * L * tildeM qMax M Mε) / (2 * khat ^ 2) := by
        field_simp
        ring
      have hrem_nn :
          0 ≤ (2 * (β * c * effectiveStepCoeff qMin μ - 1) * νq -
            β ^ 2 * L * tildeM qMax M Mε) / (2 * khat ^ 2) :=
        div_nonneg (sub_nonneg.2 hquad_ineq) (by positivity)
      linarith
    have h34 : (khat - 1) / khat ^ 2 * νq ≤ νq / (khat + 1) := by
      have hdiv_le : (khat - 1) / khat ^ 2 ≤ 1 / (khat + 1) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hkhat_pos) (by linarith)]
        nlinarith
      calc (khat - 1) / khat ^ 2 * νq
          ≤ 1 / (khat + 1) * νq := mul_le_mul_of_nonneg_right hdiv_le hνq_nn
        _ = νq / (khat + 1) := by ring
    have hnext_den : γ + ((m + 1 : ℕ) : ℝ) = khat + 1 := by
      dsimp only [khat]
      push_cast
      ring
    rw [hnext_den]
    exact h31.trans (h33.trans h34)

/-- Specialization of Theorem 2 (`(25)`) to a deterministic initial iterate `w 1 ω = w₁`. -/
theorem theorem2_diminishing_stepsize_deterministic_init {μℙ : Measure Ω}
    [IsProbabilityMeasure μℙ] {ℱ : Filtration ℕ m₀} {L c μ μG qMin qMax M MV Mε MεV β γ : ℝ}
    {F : E → ℝ} {gradF : E → E} {wStar w₁ : E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hc : 0 < c) (hconv : StrongConvexOn univ c F)
    {w tildeG : ℕ → Ω → E}
    (hiter : isQuantizedSgdIterates w (diminishingStep β γ) tildeG)
    (hmom : HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG (F wStar) μ μG qMin qMax M MV Mε MεV)
    (hw₁ : ∀ ω : Ω, w 1 ω = w₁)
    (hβ_gt : 1 / (c * effectiveStepCoeff qMin μ) < β)
    (hγ_pos : 0 < γ)
    (hα₁_ub : diminishingStep β γ 1 ≤ effectiveStepCoeff qMin μ / (L * tildeMG qMax μG MV MεV))
    (hw_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (w k))
    (hFw_int : ∀ k ≥ 1, Integrable (fun ω ↦ F (w k ω)) μℙ)
    (htildeG_int : ∀ k ≥ 1, Integrable (tildeG k) μℙ)
    (hinner_int : ∀ k ≥ 1, Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ)
    (hgrad_sq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖gradF (w k ω)‖ ^ 2) μℙ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (F (w k ω) - F wStar) ∂μℙ ≤
      diminishingRateConst β γ L c qMin μ (tildeM qMax M Mε) (F w₁ - F wStar) /
        (γ + (k : ℝ)) := by
  have hmain := theorem2_diminishing_stepsize hsmooth hc hconv hiter hmom hβ_gt hγ_pos
    hα₁_ub hw_meas hFw_int htildeG_int hinner_int hsq_int hgrad_sq_int hk
  have hinit : ∫ ω, (F (w 1 ω) - F wStar) ∂μℙ = F w₁ - F wStar := by
    simp only [hw₁, integral_const, probReal_univ, one_smul]
  rwa [hinit] at hmain

/-- **Remark 1 (Convergence Under Quantization)**: under the hypotheses of Theorem 2, the
expected optimality gap converges to zero: `𝔼[F(w_k) - F_*] → 0` as `k → ∞`. -/
theorem remark1_tendsto_zero {μℙ : Measure Ω} [IsProbabilityMeasure μℙ] {ℱ : Filtration ℕ m₀}
    {L c μ μG qMin qMax M MV Mε MεV β γ : ℝ}
    {F : E → ℝ} {gradF : E → E} {wStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hc : 0 < c) (hconv : StrongConvexOn univ c F) (hmin : IsMinOn F univ wStar)
    {w tildeG : ℕ → Ω → E}
    (hiter : isQuantizedSgdIterates w (diminishingStep β γ) tildeG)
    (hmom : HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG (F wStar) μ μG qMin qMax M MV Mε MεV)
    (hβ_gt : 1 / (c * effectiveStepCoeff qMin μ) < β)
    (hγ_pos : 0 < γ)
    (hα₁_ub : diminishingStep β γ 1 ≤ effectiveStepCoeff qMin μ / (L * tildeMG qMax μG MV MεV))
    (hw_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (w k))
    (hFw_int : ∀ k ≥ 1, Integrable (fun ω ↦ F (w k ω)) μℙ)
    (htildeG_int : ∀ k ≥ 1, Integrable (tildeG k) μℙ)
    (hinner_int : ∀ k ≥ 1, Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ)
    (hgrad_sq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖gradF (w k ω)‖ ^ 2) μℙ) :
    Tendsto (fun k : ℕ ↦ ∫ ω, (F (w k ω) - F wStar) ∂μℙ) atTop (nhds 0) := by
  let νq : ℝ := diminishingRateConst β γ L c qMin μ (tildeM qMax M Mε)
    (∫ ω, (F (w 1 ω) - F wStar) ∂μℙ)
  have hlower : ∀ᶠ k : ℕ in atTop, (0 : ℝ) ≤ ∫ ω, (F (w k ω) - F wStar) ∂μℙ := by
    refine Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
    exact integral_nonneg fun ω ↦ sub_nonneg.2 (hmin (mem_univ (w k ω)))
  have hupper : ∀ᶠ k : ℕ in atTop,
      ∫ ω, (F (w k ω) - F wStar) ∂μℙ ≤ νq / (γ + (k : ℝ)) := by
    refine Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
    exact theorem2_diminishing_stepsize hsmooth hc hconv hiter hmom hβ_gt hγ_pos hα₁_ub
      hw_meas hFw_int htildeG_int hinner_int hsq_int hgrad_sq_int hk
  have hden_lim : Tendsto (fun k : ℕ ↦ γ + (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop γ tendsto_natCast_atTop_atTop
  have hupper_lim : Tendsto (fun k : ℕ ↦ νq / (γ + (k : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim hlower hupper

end Theorem2

/-! ### Comparison with full precision -/

section FullPrecisionComparison

/-- Factorization identity relating the quantized noise-dominated term to the full-precision
term via the inflation factor `ρ`:
`β ^ 2 * L * M̃ / (2 * (β * c * μ_q - 1)) = ρ * (β ^ 2 * L * M / (2 * (β * c * μ - 1)))`. -/
theorem inflationFactor_identity {β c qMin μ M M_tilde L : ℝ}
    (hM : M ≠ 0) (hden_q : β * c * effectiveStepCoeff qMin μ - 1 ≠ 0)
    (hden_full : β * c * μ - 1 ≠ 0) :
    β ^ 2 * L * M_tilde / (2 * (β * c * effectiveStepCoeff qMin μ - 1)) =
      inflationFactor β c qMin μ M M_tilde * (β ^ 2 * L * M / (2 * (β * c * μ - 1))) := by
  rw [inflationFactor_def]
  field_simp

/-- When `1 ≤ ρ` and the full-precision noise term is nonnegative, the quantized rate constant
dominates the full-precision constant: `ν ≤ ν_q`. -/
theorem nu_le_nu_q_of_one_le_inflationFactor {β γ L c qMin μ M M_tilde initGap : ℝ}
    (hM : M ≠ 0) (hden_q : β * c * effectiveStepCoeff qMin μ - 1 ≠ 0)
    (hden_full : β * c * μ - 1 ≠ 0)
    (hA_nn : 0 ≤ β ^ 2 * L * M / (2 * (β * c * μ - 1)))
    (hρ : 1 ≤ inflationFactor β c qMin μ M M_tilde) :
    fullPrecisionRateConst β γ L c μ M initGap ≤
      diminishingRateConst β γ L c qMin μ M_tilde initGap := by
  rw [fullPrecisionRateConst_def, diminishingRateConst_def,
    inflationFactor_identity hM hden_q hden_full]
  have hle :
      β ^ 2 * L * M / (2 * (β * c * μ - 1)) ≤
        inflationFactor β c qMin μ M M_tilde * (β ^ 2 * L * M / (2 * (β * c * μ - 1))) := by
    nlinarith
  exact max_le_max_right _ hle

/-- Pointwise bound weakening under quantization: for all `k ≥ 1` and `γ > 0`, when `1 ≤ ρ`
(and `A ≥ 0`), `ν / (γ + k) ≤ ν_q / (γ + k)`. -/
theorem diminishing_bound_weakened {β γ L c qMin μ M M_tilde initGap : ℝ}
    (hγ : 0 < γ) (hM : M ≠ 0) (hden_q : β * c * effectiveStepCoeff qMin μ - 1 ≠ 0)
    (hden_full : β * c * μ - 1 ≠ 0)
    (hA_nn : 0 ≤ β ^ 2 * L * M / (2 * (β * c * μ - 1)))
    (hρ : 1 ≤ inflationFactor β c qMin μ M M_tilde)
    {k : ℕ} (hk : 1 ≤ k) :
    fullPrecisionRateConst β γ L c μ M initGap / (γ + (k : ℝ)) ≤
      diminishingRateConst β γ L c qMin μ M_tilde initGap / (γ + (k : ℝ)) := by
  have hk_cast : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
  exact div_le_div_of_nonneg_right
    (nu_le_nu_q_of_one_le_inflationFactor hM hden_q hden_full hA_nn hρ) (by linarith)

end FullPrecisionComparison

end Papers.arxiv_2508_07142
