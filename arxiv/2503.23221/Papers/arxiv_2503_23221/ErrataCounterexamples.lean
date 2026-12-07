module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, "Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets", arXiv:2503.23221 (v1),
https://arxiv.org/abs/2503.23221. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2503_23221.SimulationEstimation

/-!
# Source Discrepancy Counterexamples on Genuine PDMP Carriers (`arXiv:2503.23221v1`)

Constructs explicit counterexamples on genuine one- and two-state Beta–Exponential PDMP carriers
satisfying all standing assumptions of Rolando Rubilar-Torrealba, Lisandro Fermin, and
Soledad Torres, *Modeling Maximum drawdown Records with Piecewise Deterministic Markov Processe
in Capital Markets* (`arXiv:2503.23221v1`), verifying each repair documented in
`README.md#formalization-notes`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2503_23221

section Counterexamples

/-- Genuine single-regime PDMP with rate `λ_0 = 2`, transition matrix `Q = [[1]]`, and jump law
`Beta(2, 20)` (`μ_0 = 1 / 11`, `μ_{2,0} = 3 / 253`). -/
noncomputable def oneStateBetaRates : Fin 1 → ℝ := fun _ ↦ 2

theorem oneStateBetaRates_pos (i : Fin 1) : 0 < oneStateBetaRates i := by
  norm_num [oneStateBetaRates]

/-- Single-regime `1 × 1` row-stochastic transition matrix `Q = [[1]]`. -/
noncomputable def oneStateMatrix : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1

theorem oneStateMatrix_mem_rowStochastic :
    oneStateMatrix ∈ Matrix.rowStochastic ℝ (Fin 1) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun _ _ ↦ zero_le_one, funext fun i ↦ ?_⟩
  fin_cases i
  simp [oneStateMatrix, Matrix.mulVec, dotProduct]

/-- Single-regime jump distribution `Beta(2, 20)` (`μ_0 = 1 / 11`, `μ_{2,0} = 3 / 253`). -/
noncomputable def oneStateBetaLaw : Fin 1 → Measure ℝ :=
  fun _ ↦ ProbabilityTheory.betaMeasure 2 20

theorem isProbabilityMeasure_oneStateBetaLaw (i : Fin 1) :
    IsProbabilityMeasure (oneStateBetaLaw i) :=
  ProbabilityTheory.isProbabilityMeasureBeta (by norm_num) (by norm_num)

theorem oneStateBetaLaw_support_Icc (i : Fin 1) :
    oneStateBetaLaw i (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
  ae_iff.mp (TauCeti.Probability.ae_mem_Icc_betaMeasure 2 20)

private lemma setIntegral_Icc_beta220 (f : ℝ → ℝ) :
    (∫ ρ in Set.Icc (0 : ℝ) 1, f ρ ∂(ProbabilityTheory.betaMeasure 2 20)) =
      ∫ ρ, f ρ ∂(ProbabilityTheory.betaMeasure 2 20) := by
  have hae : (fun ρ ↦ (Set.Icc (0 : ℝ) 1).indicator f ρ) =ᵐ[ProbabilityTheory.betaMeasure 2 20]
      f := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure 2 20] with ρ hρ
    exact Set.indicator_of_mem hρ f
  rw [← integral_indicator measurableSet_Icc]
  exact integral_congr_ae hae

theorem oneStateBetaLaw_mean : jumpMean oneStateBetaLaw 0 = 1 / 11 := by
  rw [jumpMean_def, oneStateBetaLaw, setIntegral_Icc_beta220,
    TauCeti.Probability.integral_id_betaMeasure (by norm_num) (by norm_num)]
  norm_num

theorem oneStateBetaLaw_secondMoment : jumpSecondMoment oneStateBetaLaw 0 = 3 / 253 := by
  rw [jumpSecondMoment_def, oneStateBetaLaw, setIntegral_Icc_beta220,
    TauCeti.Probability.integral_pow_betaMeasure_eq_prod (by norm_num) (by norm_num) 2]
  norm_num [Finset.prod_range_succ]

/-- **Erratum 1 counterexample**: on a genuine one-state `Beta(2, 20)` PDMP with `λ_0 = 2` and
initial record `r = 0`, at `t = 1` the true conditional mean `m(1, 0, 0) = 1 - e^{-2/11}` differs
strictly from `1 - e^{-1/11}` (Eq. (17) in §3.1.1, which omits `\lambda_{\nu_0}`). -/
theorem erratum_oneState_mean_missing_lambda :
    let m := condMean oneStateBetaRates oneStateBetaRates_pos oneStateMatrix
      oneStateMatrix_mem_rowStochastic oneStateBetaLaw isProbabilityMeasure_oneStateBetaLaw
      1 0 0
    m = 1 - Real.exp (-(2 / 11 : ℝ)) ∧
      m ≠ 1 - (1 - (0 : ℝ)) / Real.exp (jumpMean oneStateBetaLaw 0 * 1) := by
  have hm := condMean_oneState_eq oneStateBetaRates oneStateBetaRates_pos oneStateMatrix
    oneStateMatrix_mem_rowStochastic oneStateBetaLaw isProbabilityMeasure_oneStateBetaLaw
    oneStateBetaLaw_support_Icc (t := 1) zero_le_one (r := 0) ⟨le_rfl, zero_le_one⟩ (0 : Fin 1)
  rw [oneStateBetaRates, oneStateBetaLaw_mean] at hm
  have hm_eq : condMean oneStateBetaRates oneStateBetaRates_pos oneStateMatrix
      oneStateMatrix_mem_rowStochastic oneStateBetaLaw isProbabilityMeasure_oneStateBetaLaw
      1 0 0 = 1 - Real.exp (-(2 / 11 : ℝ)) := by
    norm_num at hm
    exact hm
  refine ⟨hm_eq, fun hbad ↦ ?_⟩
  rw [hm_eq, oneStateBetaLaw_mean] at hbad
  norm_num [div_eq_mul_inv, ← Real.exp_neg] at hbad

/-- **Erratum 2 counterexample**: in Proposition 2 (Eq. (22)), putting `-\Lambda` inside the
product `H_{\text{err}} = \Lambda Q (I - 2M + M_2 - \Lambda)` differs from the true generator
`H = \Lambda Q (I - 2M + M_2) - \Lambda` whenever `Q \Lambda \neq \Lambda`, and negating the
exponent inside `\int_0^t e^{-H(t-s)} \Lambda Q \mu_2 \, ds` produces an integral exceeding `1`
(at `t = 40`) for a `[0, 1]`-valued record process. -/
theorem erratum_proposition2_matrixH_and_duhamel_sign :
    let lam0 : ℝ := 2
    let μ0 := jumpMean oneStateBetaLaw 0
    let μ20 := jumpSecondMoment oneStateBetaLaw 0
    let Htrue := lam0 * 1 * (1 - 2 * μ0 + μ20) - lam0
    let Herr := lam0 * 1 * (1 - 2 * μ0 + μ20 - lam0)
    Htrue ≠ Herr ∧
      1 < ∫ s in (0 : ℝ)..40, Real.exp (-(Htrue * (40 - s))) * (lam0 * μ20) := by
  intro lam0 μ0 μ20 Htrue Herr
  have hH_val : Htrue = -(86 / 253 : ℝ) := by
    dsimp only [Htrue, lam0, μ0, μ20]
    rw [oneStateBetaLaw_mean, oneStateBetaLaw_secondMoment]
    norm_num
  have hHerr_val : Herr = -(592 / 253 : ℝ) := by
    dsimp only [Herr, lam0, μ0, μ20]
    rw [oneStateBetaLaw_mean, oneStateBetaLaw_secondMoment]
    norm_num
  refine ⟨by linarith, ?_⟩
  have hc_val : lam0 * μ20 = 6 / 253 := by
    dsimp only [lam0, μ20]
    rw [oneStateBetaLaw_secondMoment]
    norm_num
  have hcont : Continuous
      (fun s : ℝ ↦ Real.exp (-(Htrue * (40 - s))) * (lam0 * μ20)) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)).neg).mul continuous_const
  have hsplit :
      (∫ s in (0 : ℝ)..40, Real.exp (-(Htrue * (40 - s))) * (lam0 * μ20)) =
        (∫ s in (0 : ℝ)..1, Real.exp (-(Htrue * (40 - s))) * (lam0 * μ20)) +
        (∫ s in (1 : ℝ)..40, Real.exp (-(Htrue * (40 - s))) * (lam0 * μ20)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 40)).symm
  have h01 : (384 / 253 : ℝ) ≤
      ∫ s in (0 : ℝ)..1, Real.exp (-(Htrue * (40 - s))) * (lam0 * μ20) := by
    have hle : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (384 / 253 : ℝ) ≤ Real.exp (-(Htrue * (40 - s))) * (lam0 * μ20) := by
      intro s hs
      rcases hs with ⟨hs0, hs1⟩
      have harg : ((6 : ℕ) : ℝ) * 1 ≤ -(Htrue * (40 - s)) := by
        rw [hH_val]
        norm_num
        linarith
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he6 : (64 : ℝ) ≤ Real.exp (-(Htrue * (40 - s))) := by
        calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
          _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he1 6
          _ = Real.exp ((6 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 6).symm
          _ ≤ Real.exp (-(Htrue * (40 - s))) := Real.exp_le_exp.mpr harg
      rw [hc_val]
      linarith
    have hm := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1) zero_le_one
      intervalIntegrable_const (hcont.intervalIntegrable 0 1) hle
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hm
    exact hm
  have h140 : (0 : ℝ) ≤
      ∫ s in (1 : ℝ)..40, Real.exp (-(Htrue * (40 - s))) * (lam0 * μ20) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ ?_
    rw [hc_val]
    exact mul_nonneg (Real.exp_pos _).le (by norm_num)
  linarith

/-- **Erratum 3 counterexample**: on a genuine one-state `Beta(2, 20)` PDMP with `λ_0 = 2`,
`m_2(0, r, 0) = r^2` whereas `m_2(0, 1/2, 0) = 1/4 ≠ 1/2` (contrasting with the initial condition
`m_2(0, r, \nu_0) = r` written in §3.2.2), and the one-state second moment
`m_2(1, 0, 0) = 1 - 2e^{-2/11} + e^{-86/253}` differs strictly from the printed Eq. (30)
expression `(a + b) / c + (r - 1) / ((c - \mu) e^{c t}) +
(r^2 - (a + b) / c - (r - 1) / (c - \mu)) / e^{c t}` in §3.2.1. -/
theorem erratum_secondMoment_initial_and_oneState :
    let m20 := condSecondMoment oneStateBetaRates oneStateBetaRates_pos oneStateMatrix
      oneStateMatrix_mem_rowStochastic oneStateBetaLaw isProbabilityMeasure_oneStateBetaLaw
      0 (1 / 2) 0
    let m21 := condSecondMoment oneStateBetaRates oneStateBetaRates_pos oneStateMatrix
      oneStateMatrix_mem_rowStochastic oneStateBetaLaw isProbabilityMeasure_oneStateBetaLaw
      1 0 0
    let μ := jumpMean oneStateBetaLaw 0
    let μ₂ := jumpSecondMoment oneStateBetaLaw 0
    let lam0 := oneStateBetaRates 0
    let a := lam0 * μ₂
    let b := 2 * lam0 * (μ - μ₂)
    let c := lam0 * (2 * μ - μ₂)
    m20 = 1 / 4 ∧ (m20 : ℝ) ≠ 1 / 2 ∧
      m21 = 1 - 2 * Real.exp (-(2 / 11 : ℝ)) + Real.exp (-(86 / 253 : ℝ)) ∧
      m21 ≠ (a + b) / c + (0 - 1) / ((c - μ) * Real.exp (c * 1)) +
        ((0 : ℝ) ^ 2 - (a + b) / c - (0 - 1) / (c - μ)) / Real.exp (c * 1) := by
  have h0 := condSecondMoment_zero oneStateBetaRates oneStateBetaRates_pos oneStateMatrix
    oneStateMatrix_mem_rowStochastic oneStateBetaLaw isProbabilityMeasure_oneStateBetaLaw
    oneStateBetaLaw_support_Icc (r := 1 / 2) ⟨by norm_num, by norm_num⟩ (0 : Fin 1)
  norm_num at h0
  have h1 := condSecondMoment_oneState_eq oneStateBetaRates oneStateBetaRates_pos oneStateMatrix
    oneStateMatrix_mem_rowStochastic oneStateBetaLaw isProbabilityMeasure_oneStateBetaLaw
    oneStateBetaLaw_support_Icc (t := 1) zero_le_one (r := 0) ⟨le_rfl, zero_le_one⟩ (0 : Fin 1)
  rw [oneStateBetaRates, oneStateBetaLaw_mean, oneStateBetaLaw_secondMoment] at h1
  have h1_eq : condSecondMoment oneStateBetaRates oneStateBetaRates_pos oneStateMatrix
      oneStateMatrix_mem_rowStochastic oneStateBetaLaw isProbabilityMeasure_oneStateBetaLaw
      1 0 0 = 1 - 2 * Real.exp (-(2 / 11 : ℝ)) + Real.exp (-(86 / 253 : ℝ)) := by
    norm_num at h1
    exact h1
  refine ⟨h0, by linarith, h1_eq, fun hbad ↦ ?_⟩
  rw [h1_eq, oneStateBetaRates, oneStateBetaLaw_mean, oneStateBetaLaw_secondMoment] at hbad
  have hprinted :
      ((2 * (3 / 253 : ℝ) + 2 * 2 * (1 / 11 - 3 / 253)) / (2 * (2 * (1 / 11) - 3 / 253)) +
        (0 - 1) / ((2 * (2 * (1 / 11) - 3 / 253) - 1 / 11) *
          Real.exp (2 * (2 * (1 / 11) - 3 / 253) * 1)) +
        ((0 : ℝ) ^ 2 - (2 * (3 / 253) + 2 * 2 * (1 / 11 - 3 / 253)) /
          (2 * (2 * (1 / 11) - 3 / 253)) -
          (0 - 1) / (2 * (2 * (1 / 11) - 3 / 253) - 1 / 11)) /
          Real.exp (2 * (2 * (1 / 11) - 3 / 253) * 1)) =
      1 - Real.exp (-(86 / 253 : ℝ)) := by
    norm_num [Real.exp_neg]
    field_simp
    ring
  rw [hprinted] at hbad
  have hlt : Real.exp (-(86 / 253 : ℝ)) < Real.exp (-(2 / 11 : ℝ)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- **Erratum 4 counterexample**: in Section 3.1.2 (`Table 1`), the jump distributions are
`G_0 = Beta(2, 20)` and `G_1 = Beta(2, 30)`, whose true expected values are `1/11` and `1/16`,
strictly different from `0.012 = 3/250` and `0.015 = 3/200` printed in Table 1. -/
theorem erratum_table1_beta_means :
    jumpMean table1JumpLaw 0 = 1 / 11 ∧ jumpMean table1JumpLaw 0 ≠ 3 / 250 ∧
    jumpMean table1JumpLaw 1 = 1 / 16 ∧ jumpMean table1JumpLaw 1 ≠ 3 / 200 := by
  rw [table1_jumpMean_zero, table1_jumpMean_one]
  norm_num

end Counterexamples

end Papers.arxiv_2503_23221
