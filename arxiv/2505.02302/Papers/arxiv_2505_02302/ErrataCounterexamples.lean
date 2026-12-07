module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Mokliachuk, "Modelling with given
   reliability and accuracy in the space $L_p(T)$ of stochastic processes from $Sub_\varphi(\Omega)$
   decomposable in series with independent elements", arXiv:2505.02302v1,
   https://arxiv.org/abs/2505.02302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02302.Defs

import Papers.arxiv_2505_02302.SpecificGenerators
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples for Sections 3 and 4 of `arXiv:2505.02302v1`

Formalizes concrete counterexamples on `Bool × Bool`, `TauCeti.Probability.rademacherMeasure`,
`piecewisePowerOrliczGen`, `powerOrliczGen`, `seriesModel`, and `karhunenLoeveModel` witnessing the
mathematical discrepancies in Sections 3 and 4 of Oleksandr Mokliachuk, *Modelling with given
reliability and accuracy in the space $L_p(T)$ of stochastic processes from
$\mathrm{Sub}_\varphi(\Omega)$ decomposable in series with independent elements*
(`arXiv:2505.02302v1`), verified under standard Lean axioms:

* `Papers.arxiv_2505_02302.erratum_thm5_abs_delta_in_tauPhi`: Theorem 5 replaces the signed
  difference `a_k(t) - \hat{a}_k(t)` with `δ_k(t) = |a_k(t) - \hat{a}_k(t)|` inside `τ_φ(·)`,
  which fails for asymmetric independent `ξ_k ∈ Sub_φ(Ω)`.
* `Papers.arxiv_2505_02302.erratum_thm9_missing_factor_two`: Theorem 9 omits the factor `2` from
  `(u + v)² ≤ 2(u² + v²)`.
* `Papers.arxiv_2505_02302.erratum_thm10_negative_eigenfunction`: Theorem 10 additionally uses
  a lower bound on `a_k(t)² / λ_k` that fails when `\hat{a}_k(t) < 0`.
* `Papers.arxiv_2505_02302.erratum_thm11_eigenvalue_exponent`: Theorem 11 writes `λ_k - η_k`
  instead of `\hat{λ}_k - η_k` and exponent `γ` instead of `γ / 2` in eigenvalue denominators.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_02302

private lemma piecewisePowerOrliczGen_three_even (x : ℝ) :
    piecewisePowerOrliczGen 3 (-x) = piecewisePowerOrliczGen 3 x := by
  simp [piecewisePowerOrliczGen_apply, abs_neg]

private lemma piecewisePowerOrliczGen_three_continuous :
    Continuous (piecewisePowerOrliczGen 3) := by
  have h1 : Continuous (fun t : ℝ ↦ t ^ 2 / 3) := (continuous_pow 2).div_const 3
  have h2 : Continuous (fun t : ℝ ↦ |t| ^ (3 : ℝ) / 3) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).div_const 3
  refine Continuous.if (fun t ht ↦ ?_) h1 h2
  have hcl : t ∈ closure {x : ℝ | |x| < 1} := ht.1
  have hnot : t ∉ interior {x : ℝ | |x| < 1} := ht.2
  rw [(isOpen_lt continuous_abs continuous_const).interior_eq] at hnot
  have hle : |t| ≤ 1 :=
    (closure_minimal (s := {x : ℝ | |x| < 1}) (t := {x : ℝ | |x| ≤ 1})
      (fun x (hx : |x| < 1) ↦ hx.le) (isClosed_le continuous_abs continuous_const)) hcl
  have habs : |t| = 1 := le_antisymm hle (not_lt.mp hnot)
  have hsq : t ^ 2 = 1 := by
    rw [← sq_abs, habs]
    norm_num
  rw [hsq, habs]
  norm_num

private lemma subPhiENorm_piecewisePowerOrliczGen_three_id_lt_top :
    subPhiENorm (piecewisePowerOrliczGen 3) ⊤ id TauCeti.Probability.rademacherMeasure < ⊤ := by
  have hsubG : HasSubgaussianMGF id (1 ^ 2) TauCeti.Probability.rademacherMeasure :=
    subPhiENorm_subgaussianGen_le_iff.mp subPhiENorm_id_rademacherMeasure.le
  have hmgf :
      HasSubPhiMGF (piecewisePowerOrliczGen 3) ⊤ id 2 TauCeti.Probability.rademacherMeasure := by
    refine ⟨fun h0 ↦ absurd h0 (by norm_num), fun _ lam _ ↦ ?_⟩
    refine ⟨TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure lam, ?_⟩
    refine (hsubG.mgf_le lam).trans (Real.exp_le_exp.mpr ?_)
    simp only [piecewisePowerOrliczGen_apply, NNReal.coe_ofNat, NNReal.coe_one, one_pow, one_mul]
    split_ifs with hu
    · nlinarith [sq_nonneg lam]
    · have hge : 1 ≤ |lam * 2| := not_lt.mp hu
      have hrpow : |lam * 2| ^ (2 : ℝ) ≤ |lam * 2| ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
      rw [Real.rpow_two, sq_abs] at hrpow
      nlinarith [sq_nonneg lam]
  exact lt_of_le_of_lt (subPhiENorm_le_of_hasSubPhiMGF hmgf) ENNReal.coe_lt_top

private lemma tauPhi_piecewisePowerOrliczGen_three_id_pos :
    0 < tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure := by
  rw [tauPhi_def]
  have hfin := subPhiENorm_piecewisePowerOrliczGen_three_id_lt_top
  refine ENNReal.toReal_pos ?_ hfin.ne
  intro hzero
  have hae : id =ᵐ[TauCeti.Probability.rademacherMeasure] (0 : ℝ → ℝ) :=
    (subPhiENorm_eq_zero_iff (by simp) (by simp [piecewisePowerOrliczGen_apply])
      piecewisePowerOrliczGen_three_continuous.continuousOn).mp hzero
  have hmgf_eq :
      mgf id TauCeti.Probability.rademacherMeasure 1 =
        mgf (0 : ℝ → ℝ) TauCeti.Probability.rademacherMeasure 1 :=
    mgf_congr hae
  rw [TauCeti.Probability.mgf_id_rademacherMeasure, mgf_zero_fun, probReal_univ, Real.cosh_eq]
    at hmgf_eq
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
  linarith

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private def asymQ : ℝ := 1 / 100000

private def asymBernMeas : Measure Bool :=
  ENNReal.ofReal (1 - asymQ) • Measure.dirac false +
    ENNReal.ofReal asymQ • Measure.dirac true

private instance : IsProbabilityMeasure asymBernMeas := by
  refine ⟨?_⟩
  have h1q : 0 ≤ 1 - asymQ := by dsimp [asymQ]; norm_num
  have hq : 0 ≤ asymQ := by dsimp [asymQ]; norm_num
  simp only [asymBernMeas, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add h1q hq]
  norm_num [asymQ]

private def asymBernRV (b : Bool) : ℝ := if b then 1 - asymQ else -asymQ

private lemma asymBernMeas_integral (f : Bool → ℝ) :
    ∫ b, f b ∂asymBernMeas = (1 - asymQ) * f false + asymQ * f true := by
  have hfm1 : IsFiniteMeasure (ENNReal.ofReal (1 - asymQ) • Measure.dirac false) := ⟨by simp⟩
  have hfm2 : IsFiniteMeasure (ENNReal.ofReal asymQ • Measure.dirac true) := ⟨by simp⟩
  rw [asymBernMeas, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have h1q : 0 ≤ 1 - asymQ := by dsimp [asymQ]; norm_num
  have hq : 0 ≤ asymQ := by dsimp [asymQ]; norm_num
  simp [ENNReal.toReal_ofReal h1q, ENNReal.toReal_ofReal hq]

private lemma asymBernRV_integral : ∫ b, asymBernRV b ∂asymBernMeas = 0 := by
  rw [asymBernMeas_integral]
  dsimp [asymBernRV, asymQ]
  ring

private lemma asymBernRV_memSubPhi :
    MemSubPhi (powerOrliczGen 2) asymBernRV asymBernMeas := by
  have hsubG : HasSubgaussianMGF asymBernRV (1 ^ 2) asymBernMeas := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := asymBernMeas) (X := asymBernRV)
      (a := -1) (b := 1) (measurable_of_countable asymBernRV).aemeasurable
      (Filter.Eventually.of_forall fun b ↦ by cases b <;> norm_num [asymBernRV, asymQ])
    have hc : (‖(1 : ℝ) - -1‖₊ / 2) ^ 2 = (1 : ℝ≥0) ^ 2 := by
      ext; norm_num
    rw [hc] at h
    simpa [asymBernRV_integral] using h
  have hmgf : HasSubPhiMGF (powerOrliczGen 2) ⊤ asymBernRV 1 asymBernMeas := by
    refine ⟨fun h0 ↦ absurd h0 (by norm_num), fun _ lam _ ↦ ?_⟩
    refine ⟨Integrable.of_finite, (hsubG.mgf_le lam).trans (Real.exp_le_exp.mpr ?_)⟩
    simp only [powerOrliczGen_apply, NNReal.coe_one, mul_one, one_pow, one_mul]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  exact ⟨asymBernRV_integral,
    lt_of_le_of_lt (subPhiENorm_le_of_hasSubPhiMGF hmgf) ENNReal.coe_lt_top⟩

private lemma asymBern_diff_mgf_eq (lam : ℝ) :
    mgf (fun ω : Bool × Bool ↦ asymBernRV ω.1 - asymBernRV ω.2)
      (asymBernMeas.prod asymBernMeas) lam =
      1 + 2 * asymQ * (1 - asymQ) * (Real.cosh lam - 1) := by
  have hprod :
      (fun ω : Bool × Bool ↦ Real.exp (lam * (asymBernRV ω.1 - asymBernRV ω.2))) =
        fun ω ↦ Real.exp (lam * asymBernRV ω.1) * Real.exp (-lam * asymBernRV ω.2) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  have hmul_int :
      ∫ ω : Bool × Bool, Real.exp (lam * asymBernRV ω.1) * Real.exp (-lam * asymBernRV ω.2)
          ∂(asymBernMeas.prod asymBernMeas) =
        (∫ b1, Real.exp (lam * asymBernRV b1) ∂asymBernMeas) *
          (∫ b2, Real.exp (-lam * asymBernRV b2) ∂asymBernMeas) :=
    integral_prod_mul (fun b1 ↦ Real.exp (lam * asymBernRV b1))
      (fun b2 ↦ Real.exp (-lam * asymBernRV b2))
  rw [mgf, hprod, hmul_int, asymBernMeas_integral, asymBernMeas_integral]
  dsimp [asymBernRV]
  rw [Real.cosh_eq]
  have he1 : Real.exp (lam * (-asymQ)) * Real.exp (-lam * (-asymQ)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have he2 : Real.exp (lam * (1 - asymQ)) * Real.exp (-lam * (1 - asymQ)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have he3 : Real.exp (lam * (-asymQ)) * Real.exp (-lam * (1 - asymQ)) = Real.exp (-lam) := by
    rw [← Real.exp_add]; congr 1; ring
  have he4 : Real.exp (lam * (1 - asymQ)) * Real.exp (-lam * (-asymQ)) = Real.exp lam := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (1 - asymQ) ^ 2 * he1 + asymQ ^ 2 * he2 +
    (1 - asymQ) * asymQ * he3 + asymQ * (1 - asymQ) * he4

private lemma asymBern_diff_mgf_le (lam : ℝ) :
    mgf (fun ω : Bool × Bool ↦ asymBernRV ω.1 - asymBernRV ω.2)
      (asymBernMeas.prod asymBernMeas) lam ≤
      Real.exp (powerOrliczGen 2 (lam * (1 / 4))) := by
  rw [asymBern_diff_mgf_eq]
  have hpow : powerOrliczGen 2 (lam * (1 / 4)) = lam ^ 2 / 32 := by
    simp only [powerOrliczGen_apply]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    ring
  rw [hpow]
  by_cases hlam : |lam| ≤ 1
  · set u : ℝ := lam / 2
    have hu_abs : |u| ≤ 1 / 2 := by
      dsimp [u]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hu_sq : u ^ 2 ≤ 1 / 4 := by
      have : |u| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
      rw [sq_abs] at this; linarith
    have h1mu : (1 / 2 : ℝ) ≤ 1 - u := by linarith [(abs_le.mp hu_abs).2]
    have h1pu : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu_abs).1]
    have hexp_u : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [show Real.exp u = (Real.exp (-u))⁻¹ from by rw [Real.exp_neg, inv_inv]]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-u)])
    have hexp_nu : Real.exp (-u) ≤ (1 + u)⁻¹ := by
      rw [Real.exp_neg (x := u)]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
    have hexp_lam : Real.exp lam ≤ ((1 - u) ^ 2)⁻¹ := by
      rw [show lam = u + u by dsimp [u]; ring, Real.exp_add, ← sq, ← inv_pow]
      exact pow_le_pow_left₀ (Real.exp_pos u).le hexp_u 2
    have hexp_nlam : Real.exp (-lam) ≤ ((1 + u) ^ 2)⁻¹ := by
      rw [show -lam = (-u) + (-u) by dsimp [u]; ring, Real.exp_add, ← sq, ← inv_pow]
      exact pow_le_pow_left₀ (Real.exp_pos (-u)).le hexp_nu 2
    have hinv_sum : ((1 - u) ^ 2)⁻¹ + ((1 + u) ^ 2)⁻¹ = 2 * (1 + u ^ 2) / (1 - u ^ 2) ^ 2 := by
      have h1 : 1 - u ≠ 0 := by linarith
      have h2 : 1 + u ≠ 0 := by linarith
      have h3 : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    have hcosh_le : Real.cosh lam - 1 ≤ 4 / 3 * lam ^ 2 := by
      rw [Real.cosh_eq]
      have h1 : (Real.exp lam + Real.exp (-lam)) / 2 ≤ (1 + u ^ 2) / (1 - u ^ 2) ^ 2 := by
        calc (Real.exp lam + Real.exp (-lam)) / 2
            ≤ (((1 - u) ^ 2)⁻¹ + ((1 + u) ^ 2)⁻¹) / 2 := by linarith
          _ = (1 + u ^ 2) / (1 - u ^ 2) ^ 2 := by rw [hinv_sum]; ring
      have hden : (9 / 16 : ℝ) ≤ (1 - u ^ 2) ^ 2 := by nlinarith
      have hquot : (1 + u ^ 2) / (1 - u ^ 2) ^ 2 - 1 ≤ 16 / 3 * u ^ 2 := by
        rw [div_sub_one (by nlinarith), div_le_iff₀ (by positivity)]
        have hnum : (1 + u ^ 2) - (1 - u ^ 2) ^ 2 = u ^ 2 * (3 - u ^ 2) := by ring
        rw [hnum]
        nlinarith [sq_nonneg u]
      have hu2_eq : 16 / 3 * u ^ 2 = 4 / 3 * lam ^ 2 := by dsimp [u]; ring
      linarith
    have hq_nn : 0 ≤ 2 * asymQ * (1 - asymQ) := by dsimp [asymQ]; norm_num
    have hlin : 1 + 2 * asymQ * (1 - asymQ) * (Real.cosh lam - 1) ≤ 1 + lam ^ 2 / 32 := by
      have hmul := mul_le_mul_of_nonneg_left hcosh_le hq_nn
      have hcoeff : 2 * asymQ * (1 - asymQ) * (4 / 3) ≤ 1 / 32 := by dsimp [asymQ]; norm_num
      nlinarith [sq_nonneg lam]
    exact hlin.trans (by linarith [Real.add_one_le_exp (lam ^ 2 / 32)])
  · push Not at hlam
    have hquad : |lam| ≤ 8 + lam ^ 2 / 32 := by nlinarith [sq_nonneg (|lam| - 16), sq_abs lam]
    have hexp8 : Real.exp 8 ≤ 3000 := by
      have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have hpow : Real.exp 1 ^ 8 ≤ (272 / 100 : ℝ) ^ 8 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he1 8
      linarith [show (272 / 100 : ℝ) ^ 8 ≤ 3000 by norm_num]
    have hexp_abs : Real.exp |lam| ≤ 3000 * Real.exp (lam ^ 2 / 32) := by
      calc Real.exp |lam| ≤ Real.exp (8 + lam ^ 2 / 32) := Real.exp_le_exp.mpr hquad
        _ = Real.exp 8 * Real.exp (lam ^ 2 / 32) := Real.exp_add _ _
        _ ≤ 3000 * Real.exp (lam ^ 2 / 32) :=
          mul_le_mul_of_nonneg_right hexp8 (Real.exp_pos _).le
    have hcosh_le : Real.cosh lam - 1 ≤ Real.exp |lam| / 2 := by
      rw [Real.cosh_eq]
      have hesum : Real.exp lam + Real.exp (-lam) = Real.exp |lam| + Real.exp (-|lam|) := by
        rcases le_total 0 lam with h0 | h0 <;> simp [abs_of_nonneg, abs_of_nonpos, h0, add_comm]
      have hneg_le : Real.exp (-|lam|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg lam])
      linarith
    have h1_le : (1 : ℝ) ≤ 32 / 33 * Real.exp (lam ^ 2 / 32) := by
      have hlam2 : 1 / 32 ≤ lam ^ 2 / 32 := by
        have : 1 ≤ lam ^ 2 := by rw [← sq_abs]; nlinarith
        linarith
      have h33 : (33 / 32 : ℝ) ≤ Real.exp (lam ^ 2 / 32) := by
        linarith [Real.add_one_le_exp (1 / 32 : ℝ), Real.exp_le_exp.mpr hlam2]
      linarith
    have hq_nn : 0 ≤ 2 * asymQ * (1 - asymQ) := by dsimp [asymQ]; norm_num
    have hterm : 2 * asymQ * (1 - asymQ) * (Real.cosh lam - 1) ≤
        3 / 100 * Real.exp (lam ^ 2 / 32) := by
      calc 2 * asymQ * (1 - asymQ) * (Real.cosh lam - 1)
          ≤ 2 * asymQ * (1 - asymQ) * (Real.exp |lam| / 2) :=
            mul_le_mul_of_nonneg_left hcosh_le hq_nn
        _ ≤ 2 * asymQ * (1 - asymQ) * (3000 * Real.exp (lam ^ 2 / 32) / 2) := by
            gcongr
        _ ≤ 3 / 100 * Real.exp (lam ^ 2 / 32) := by
            have hcoef : 2 * asymQ * (1 - asymQ) * (3000 / 2) ≤ 3 / 100 := by
              dsimp [asymQ]; norm_num
            have hexp_nn : 0 ≤ Real.exp (lam ^ 2 / 32) := (Real.exp_pos _).le
            nlinarith
    linarith

private lemma rademacher_memSubPhi_power_three_halves :
    MemSubPhi (powerOrliczGen (3 / 2)) id TauCeti.Probability.rademacherMeasure ∧
      0 < tauPhi (powerOrliczGen (3 / 2)) id TauCeti.Probability.rademacherMeasure := by
  have hsubG : HasSubgaussianMGF id (1 ^ 2) TauCeti.Probability.rademacherMeasure :=
    subPhiENorm_subgaussianGen_le_iff.mp subPhiENorm_id_rademacherMeasure.le
  have hmgf :
      HasSubPhiMGF (powerOrliczGen (3 / 2)) ⊤ id 2 TauCeti.Probability.rademacherMeasure := by
    refine ⟨fun h0 ↦ absurd h0 (by norm_num), fun _ lam _ ↦ ?_⟩
    refine ⟨TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure lam, ?_⟩
    by_cases hlam : |lam| ≤ 1
    · refine (hsubG.mgf_le lam).trans (Real.exp_le_exp.mpr ?_)
      simp only [NNReal.coe_one, one_pow, one_mul, NNReal.coe_ofNat, powerOrliczGen_apply]
      have h2 : |lam * 2| = 2 * |lam| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      rw [h2, Real.mul_rpow zero_le_two (abs_nonneg lam)]
      have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 3 / 2)
      have hlpow : lam ^ 2 ≤ |lam| ^ (3 / 2 : ℝ) := by
        rw [show lam ^ 2 = |lam| ^ (2 : ℝ) by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]]
        rcases eq_or_lt_of_le (abs_nonneg lam) with h0 | hpos
        · rw [← h0]; norm_num
        · exact Real.rpow_le_rpow_of_exponent_ge hpos hlam (by norm_num)
      have hmul : 2 * lam ^ 2 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * |lam| ^ (3 / 2 : ℝ) :=
        mul_le_mul h2pow hlpow (sq_nonneg lam) (by positivity)
      linarith [sq_nonneg lam]
    · push Not at hlam
      have hmgf_le : mgf id TauCeti.Probability.rademacherMeasure lam ≤ Real.exp |lam| := by
        rw [TauCeti.Probability.mgf_id_rademacherMeasure, Real.cosh_eq]
        have h1 : Real.exp lam ≤ Real.exp |lam| := Real.exp_le_exp.mpr (le_abs_self lam)
        have h2 : Real.exp (-lam) ≤ Real.exp |lam| := Real.exp_le_exp.mpr (neg_le_abs lam)
        linarith
      refine hmgf_le.trans (Real.exp_le_exp.mpr ?_)
      simp only [NNReal.coe_ofNat, powerOrliczGen_apply]
      have h2 : |lam * 2| = 2 * |lam| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      rw [h2, Real.mul_rpow zero_le_two (abs_nonneg lam)]
      have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 3 / 2)
      have hlpow : |lam| ≤ |lam| ^ (3 / 2 : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hlam) (by norm_num : (1 : ℝ) ≤ 3 / 2)
      have hmul : 2 * |lam| ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * |lam| ^ (3 / 2 : ℝ) :=
        mul_le_mul h2pow hlpow (abs_nonneg lam) (by positivity)
      linarith
  have hfin : subPhiENorm (powerOrliczGen (3 / 2)) ⊤ id TauCeti.Probability.rademacherMeasure < ⊤ :=
    lt_of_le_of_lt (subPhiENorm_le_of_hasSubPhiMGF hmgf) ENNReal.coe_lt_top
  refine ⟨⟨TauCeti.Probability.integral_id_rademacherMeasure, hfin⟩, ?_⟩
  rw [tauPhi_def]
  refine ENNReal.toReal_pos ?_ hfin.ne
  intro hzero
  have hae : id =ᵐ[TauCeti.Probability.rademacherMeasure] (0 : ℝ → ℝ) :=
    (subPhiENorm_eq_zero_iff (by simp) (by simp [powerOrliczGen_apply])
      (isNOrliczFunction_powerOrliczGen (by norm_num)).1.continuousOn).mp hzero
  have hmgf_eq :
      mgf id TauCeti.Probability.rademacherMeasure 1 =
        mgf (0 : ℝ → ℝ) TauCeti.Probability.rademacherMeasure 1 :=
    mgf_congr hae
  rw [TauCeti.Probability.mgf_id_rademacherMeasure, mgf_zero_fun, probReal_univ, Real.cosh_eq]
    at hmgf_eq
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
  linarith

public section

/-- **Erratum (Theorem 5 signed-vs-absolute coefficient difference)**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 254–274): Section 3 defines
`δ_k(t) = |a_k(t) - \hat{a}_k(t)|` and writes `c_N` in Theorem 5 using
`∑_{k < N} ξ_k δ_k(t) + ∑_{k ≥ N} ξ_k a_k(t)` inside `τ_φ(·)` instead of the signed difference
`∑_{k < N} ξ_k (a_k(t) - \hat{a}_k(t)) + ∑_{k ≥ N} ξ_k a_k(t)` (equivalently `X(t) - X_N(t)`).
On `Bool × Bool` with independent asymmetric centered Bernoullis `ξ₀ = B_q`, `ξ₁ = -B'_q`
(`q = 10⁻⁵`), `φ(t) = t² / 2`, `p = 2`, `T = 1`, `N = 1`, `a₀ = 0`, `\hat{a}₀ = 1` (`δ₀ = 1`),
`a₁ = 1`, `δ = 399 / 100`, and `α = 2 e⁻³¹ ∈ (0, 1)`, the literal Theorem 5 `c_N` satisfies
`c_N ≤ 1 / 16 < δ / (2 ln(2 / α))` and the density bound, yet `X(t) - X_1(t) = -(B_q + B'_q)`
fails `ApproxInLp 1 X (seriesModel ξ aHat 1) 2 α (δ ^ (1 / 2)) P` (verified under standard Lean
axioms). -/
theorem erratum_thm5_abs_delta_in_tauPhi :
    let q : ℝ := 1 / 100000
    let μ : Measure Bool :=
      ENNReal.ofReal (1 - q) • Measure.dirac false + ENNReal.ofReal q • Measure.dirac true
    let rv : Bool → ℝ := fun b ↦ if b then 1 - q else -q
    let P : Measure (Bool × Bool) := μ.prod μ
    let ξ : ℕ → Bool × Bool → ℝ := fun k ω ↦
      match k with
      | 0 => rv ω.1
      | 1 => -rv ω.2
      | _ + 2 => 0
    let a : ℕ → ℝ → ℝ := fun k _ ↦ if k = 1 then 1 else 0
    let aHat : ℕ → ℝ → ℝ := fun k _ ↦ if k = 0 then 1 else 0
    let X : ℝ → Bool × Bool → ℝ := fun t ω ↦ ∑' k : ℕ, ξ k ω * a k t
    let f : ℝ → ℝ := fun t ↦ if 0 < t then t ^ ((2 : ℝ) - 1) else 0
    let δ : ℝ := 399 / 100
    let α : ℝ := 2 * Real.exp (-31)
    let cN_lit : ℝ := ∫ t in (0 : ℝ)..1,
      (tauPhi (powerOrliczGen 2) (fun ω ↦
        ∑ k ∈ Finset.range 1, ξ k ω * |a k t - aHat k t| +
          ∑' k : ℕ, ξ (k + 1) ω * a (k + 1) t) P) ^ (2 : ℝ)
    (0 < α ∧ α < 1) ∧
      IsNOrliczFunction (powerOrliczGen 2) ∧
      HasOrliczDensity (powerOrliczGen 2) f ∧
      iIndepFun ξ P ∧
      (∀ k : ℕ, MemSubPhi (powerOrliczGen 2) (ξ k) P) ∧
      (∀ t ω, Summable (fun k : ℕ ↦ ξ k ω * a k t) ∧ X t ω = ∑' k : ℕ, ξ k ω * a k t) ∧
      (0 < cN_lit ∧ cN_lit ≤ 1 / 16) ∧
      Real.log (2 / α) ≤ youngFenchel (powerOrliczGen 2) ((δ / cN_lit) ^ (1 / (2 : ℝ))) ∧
      cN_lit * (f (cN_lit ^ (1 / (2 : ℝ)) * 2 / δ ^ (1 / (2 : ℝ)))) ^ (2 : ℝ) < δ ∧
      ¬ ApproxInLp 1 X (seriesModel ξ aHat 1) 2 α (δ ^ (1 / (2 : ℝ))) P := by
  intro q μ rv P ξ a aHat X f δ α cN_lit
  have hμ_eq : μ = asymBernMeas := rfl
  have hrv_eq : rv = asymBernRV := rfl
  have hP_eq : P = asymBernMeas.prod asymBernMeas := rfl
  have hP_prob : IsProbabilityMeasure P := by
    rw [hP_eq]; exact inferInstance
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < 1 := by
    dsimp [α]
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp31 : (4 : ℝ) < Real.exp 31 := by
      rw [show (31 : ℝ) = ((31 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have hpow : (2 : ℝ) ^ 31 ≤ Real.exp 1 ^ 31 := pow_le_pow_left₀ (by norm_num) hexp2 31
      linarith [show (4 : ℝ) < (2 : ℝ) ^ 31 by norm_num]
    rw [Real.exp_neg]
    have hexp31_pos : 0 < Real.exp 31 := Real.exp_pos 31
    rw [mul_inv_lt_iff₀ hexp31_pos]
    linarith
  have hφ : IsNOrliczFunction (powerOrliczGen 2) := isNOrliczFunction_powerOrliczGen (by norm_num)
  have hf : HasOrliczDensity (powerOrliczGen 2) f := hasOrliczDensity_powerOrliczGen (by norm_num)
  have hξ_meas : ∀ k : ℕ, Measurable (ξ k) := fun k ↦ measurable_of_countable (ξ k)
  have hξ0 : ∀ ω, ξ 0 ω = asymBernRV ω.1 := fun _ ↦ rfl
  have hξ1 : ∀ ω, ξ 1 ω = -asymBernRV ω.2 := fun _ ↦ rfl
  have hξge : ∀ (k : ℕ) (ω : Bool × Bool), 2 ≤ k → ξ k ω = 0 := fun k ω hk ↦ by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl
  have h_indep : iIndepFun ξ P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hzero : ∃ k ∈ S, 2 ≤ k ∧ (0 : ℝ) ∉ sets k
    · obtain ⟨k0, hk0S, hk0_ge, hk0_not⟩ := hzero
      have hpre0 : ξ k0 ⁻¹' sets k0 = ∅ := by
        ext ω
        simp [hξge k0 ω hk0_ge, hk0_not]
      have hinter : (⋂ i ∈ S, ξ i ⁻¹' sets i) = ∅ :=
        Set.eq_empty_of_subset_empty fun ω hω ↦ by
          have := Set.mem_iInter₂.mp hω k0 hk0S
          rwa [hpre0] at this
      have hprod0 : (∏ i ∈ S, P (ξ i ⁻¹' sets i)) = 0 :=
        Finset.prod_eq_zero hk0S (by rw [hpre0, measure_empty])
      rw [hinter, measure_empty, hprod0]
    · push Not at hzero
      have hrest : ∀ k ∈ S, 2 ≤ k → ξ k ⁻¹' sets k = Set.univ := by
        intro k hkS hk2
        ext ω
        simp [hξge k ω hk2, hzero k hkS hk2]
      let s0 : Finset ℕ := S ∩ ({0, 1} : Finset ℕ)
      have hinter_eq : (⋂ i ∈ S, ξ i ⁻¹' sets i) = ⋂ i ∈ s0, ξ i ⁻¹' sets i := by
        ext ω
        simp only [Set.mem_iInter, s0, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h i hi; exact h i hi.1
        · intro h i hiS
          by_cases hi2 : 2 ≤ i
          · rw [hrest i hiS hi2]; exact Set.mem_univ ω
          · exact h i ⟨hiS, by omega⟩
      have hprod_eq : (∏ i ∈ S, P (ξ i ⁻¹' sets i)) = ∏ i ∈ s0, P (ξ i ⁻¹' sets i) := by
        rw [← Finset.prod_filter_mul_prod_filter_not S (fun k ↦ k ∈ ({0, 1} : Finset ℕ))]
        have h1 : (∏ x ∈ S.filter (fun k ↦ ¬k ∈ ({0, 1} : Finset ℕ)), P (ξ x ⁻¹' sets x)) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            have hk_mem := Finset.mem_filter.mp hk
            have hk2 : 2 ≤ k := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_mem
              omega
            rw [hrest k hk_mem.1 hk2, measure_univ]
        have hs0_eq : S.filter (fun k ↦ k ∈ ({0, 1} : Finset ℕ)) = s0 := by
          ext k; simp [s0]
        rw [h1, mul_one, hs0_eq]
      rw [hinter_eq, hprod_eq]
      by_cases h0 : (0 : ℕ) ∈ s0 <;> by_cases h1 : (1 : ℕ) ∈ s0
      · have hs0 : s0 = ({0, 1} : Finset ℕ) := by
          ext k
          rcases k with _ | _ | k <;> simp [s0, h0, h1]
        rw [hs0]
        have hinter01 :
            (⋂ i ∈ ({0, 1} : Finset ℕ), ξ i ⁻¹' sets i) =
              (asymBernRV ⁻¹' sets 0) ×ˢ ((fun b ↦ -asymBernRV b) ⁻¹' sets 1) := by
          ext ⟨b1, b2⟩
          simp [hξ0, hξ1, Set.mem_prod]
        have hp0 :
            P (ξ 0 ⁻¹' sets 0) = asymBernMeas (asymBernRV ⁻¹' sets 0) := by
          have heq : ξ 0 ⁻¹' sets 0 = (asymBernRV ⁻¹' sets 0) ×ˢ Set.univ := by
            ext ⟨b1, b2⟩; simp [hξ0]
          rw [hP_eq, heq, Measure.prod_prod, measure_univ, mul_one]
        have hp1 :
            P (ξ 1 ⁻¹' sets 1) = asymBernMeas ((fun b ↦ -asymBernRV b) ⁻¹' sets 1) := by
          have heq : ξ 1 ⁻¹' sets 1 = Set.univ ×ˢ ((fun b ↦ -asymBernRV b) ⁻¹' sets 1) := by
            ext ⟨b1, b2⟩; simp [hξ1]
          rw [hP_eq, heq, Measure.prod_prod, measure_univ, one_mul]
        rw [hinter01, Finset.prod_pair (by norm_num), hp0, hp1, hP_eq]
        exact Measure.prod_prod _ _
      · have hs0 : s0 = ({0} : Finset ℕ) := by
          ext k
          rcases k with _ | _ | k <;> simp [s0, h0, h1]
        simp [hs0]
      · have hs0 : s0 = ({1} : Finset ℕ) := by
          ext k
          rcases k with _ | _ | k <;> simp [s0, h0, h1]
        simp [hs0]
      · have hs0 : s0 = ∅ := by
          ext k
          rcases k with _ | _ | k <;> simp [s0, h0, h1]
        simp [hs0]
  have hξ_sub : ∀ k : ℕ, MemSubPhi (powerOrliczGen 2) (ξ k) P := by
    have heven : ∀ x ∈ subPhiDom (⊤ : ℝ≥0∞), powerOrliczGen 2 (-x) = powerOrliczGen 2 x :=
      fun x _ ↦ hφ.even x
    have h0_id : IdentDistrib (ξ 0) asymBernRV P asymBernMeas := by
      refine ⟨(hξ_meas 0).aemeasurable, (measurable_of_countable asymBernRV).aemeasurable, ?_⟩
      have hmp := MeasureTheory.measurePreserving_fst (μ := asymBernMeas) (ν := asymBernMeas)
      have hcomp : ξ 0 = asymBernRV ∘ Prod.fst := funext hξ0
      rw [hcomp, hP_eq, ← Measure.map_map (measurable_of_countable asymBernRV) measurable_fst,
        hmp.map_eq]
    have h1_id : IdentDistrib (fun ω ↦ -ξ 1 ω) asymBernRV P asymBernMeas := by
      have hneg : (fun ω : Bool × Bool ↦ -ξ 1 ω) = asymBernRV ∘ Prod.snd := by
        ext ω; simp [hξ1]
      refine ⟨(hξ_meas 1).neg.aemeasurable, (measurable_of_countable asymBernRV).aemeasurable, ?_⟩
      have hmp := MeasureTheory.measurePreserving_snd (μ := asymBernMeas) (ν := asymBernMeas)
      rw [hneg, hP_eq, ← Measure.map_map (measurable_of_countable asymBernRV) measurable_snd,
        hmp.map_eq]
    intro k
    rcases k with _ | _ | k
    · refine ⟨?_, ?_⟩
      · rw [h0_id.integral_eq]; exact asymBernRV_integral
      · rw [subPhiENorm_congr_identDistrib h0_id]; exact asymBernRV_memSubPhi.2
    · refine ⟨?_, ?_⟩
      · have hneg_fn : (fun ω : Bool × Bool ↦ ξ 1 ω) = fun ω ↦ -(-ξ 1 ω) :=
          funext fun ω ↦ (neg_neg _).symm
        have hneg1 : ∫ ω, ξ 1 ω ∂P = -∫ ω, (-ξ 1 ω) ∂P := by
          conv_lhs => rw [hneg_fn]
          exact integral_neg (fun ω ↦ -ξ 1 ω)
        rw [hneg1, h1_id.integral_eq, asymBernRV_integral, neg_zero]
      · have hnorm_eq : subPhiENorm (powerOrliczGen 2) ⊤ (ξ 1) P =
            subPhiENorm (powerOrliczGen 2) ⊤ (fun ω ↦ -ξ 1 ω) P := by
          rw [← subPhiENorm_neg (X := ξ 1) (μ := P) heven]; rfl
        rw [hnorm_eq, subPhiENorm_congr_identDistrib h1_id]
        exact asymBernRV_memSubPhi.2
    · refine ⟨?_, ?_⟩
      · simp [ξ]
      · have hz : ξ (k + 2) = (0 : Bool × Bool → ℝ) := rfl
        rw [hz, hP_eq, subPhiENorm_zero]; exact ENNReal.zero_lt_top
  have hX_series : ∀ t ω,
      Summable (fun k : ℕ ↦ ξ k ω * a k t) ∧ X t ω = ∑' k : ℕ, ξ k ω * a k t := by
    intro t ω
    refine ⟨summable_of_ne_finset_zero (s := {1}) fun k hk ↦ ?_, rfl⟩
    simp only [Finset.mem_singleton] at hk
    simp [a, hk]
  have hX_eq : ∀ t ω, X t ω = -asymBernRV ω.2 := fun t ω ↦ by
    have hts : (∑' k : ℕ, ξ k ω * a k t) = ∑ k ∈ ({1} : Finset ℕ), ξ k ω * a k t :=
      tsum_eq_sum fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk
        simp [a, hk]
    simp only [X, hts, Finset.sum_singleton, hξ1, a, ↓reduceIte, mul_one]
  have h_errLit_eq : ∀ t : ℝ, (fun ω : Bool × Bool ↦
      ∑ k ∈ Finset.range 1, ξ k ω * |a k t - aHat k t| +
        ∑' k : ℕ, ξ (k + 1) ω * a (k + 1) t) =
      fun ω ↦ asymBernRV ω.1 - asymBernRV ω.2 := fun t ↦ by
    ext ω
    have htail : (∑' k : ℕ, ξ (k + 1) ω * a (k + 1) t) =
        ∑ k ∈ ({0} : Finset ℕ), ξ (k + 1) ω * a (k + 1) t :=
      tsum_eq_sum fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk
        simp [a, hk]
    simp only [Finset.range_one, Finset.sum_singleton, htail, zero_add]
    rw [hξ0, hξ1]
    simp only [a, aHat, zero_ne_one, ↓reduceIte, zero_sub, abs_neg, abs_one, mul_one]
    ring
  have hmgf_diff :
      HasSubPhiMGF (powerOrliczGen 2) ⊤ (fun ω : Bool × Bool ↦ asymBernRV ω.1 - asymBernRV ω.2)
        (1 / 4 : ℝ≥0) P := by
    refine ⟨fun h0 ↦ absurd h0 (by norm_num), fun _ lam _ ↦ ?_⟩
    rw [hP_eq]
    exact ⟨Integrable.of_finite, asymBern_diff_mgf_le lam⟩
  have htau_diff_le :
      tauPhi (powerOrliczGen 2) (fun ω : Bool × Bool ↦ asymBernRV ω.1 - asymBernRV ω.2) P ≤
        1 / 4 := by
    rw [tauPhi_def]
    have h1 := subPhiENorm_le_of_hasSubPhiMGF hmgf_diff
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top h1).trans_eq (by norm_num)
  have htau_diff_pos :
      0 < tauPhi (powerOrliczGen 2) (fun ω : Bool × Bool ↦ asymBernRV ω.1 - asymBernRV ω.2) P := by
    have hfin :
        subPhiENorm (powerOrliczGen 2) ⊤
          (fun ω : Bool × Bool ↦ asymBernRV ω.1 - asymBernRV ω.2) P < ⊤ :=
      lt_of_le_of_lt (subPhiENorm_le_of_hasSubPhiMGF hmgf_diff) ENNReal.coe_lt_top
    rw [tauPhi_def]
    refine ENNReal.toReal_pos ?_ hfin.ne
    intro hzero
    rw [hP_eq] at hzero
    have hae : (fun ω : Bool × Bool ↦ asymBernRV ω.1 - asymBernRV ω.2) =ᵐ[P] 0 := by
      rw [hP_eq]
      exact (subPhiENorm_eq_zero_iff (by simp) (by simp [powerOrliczGen_apply])
        hφ.1.continuousOn).mp hzero
    have hPtf : 0 < P {(true, false)} := by
      have heq : ({(true, false)} : Set (Bool × Bool)) = {true} ×ˢ {false} := by
        ext ⟨b1, b2⟩; simp
      rw [hP_eq, heq, Measure.prod_prod]
      have h1 : asymBernMeas {false} = ENNReal.ofReal (1 - asymQ) := by
        simp [asymBernMeas]
      have h2 : asymBernMeas {true} = ENNReal.ofReal asymQ := by
        simp [asymBernMeas]
      rw [h1, h2]
      positivity [show 0 < asymQ by dsimp [asymQ]; norm_num,
        show 0 < 1 - asymQ by dsimp [asymQ]; norm_num]
    have hmem : (true, false) ∈ {ω : Bool × Bool |
        asymBernRV ω.1 - asymBernRV ω.2 = 0} := by
      by_contra hnot
      have hmeas_zero : P {ω : Bool × Bool | asymBernRV ω.1 - asymBernRV ω.2 ≠ 0} = 0 := hae
      have hle : P {(true, false)} ≤ P {ω : Bool × Bool | asymBernRV ω.1 - asymBernRV ω.2 ≠ 0} :=
        measure_mono fun ω hω ↦ by
          rcases hω with rfl
          exact hnot
      rw [hmeas_zero] at hle
      exact absurd hle (not_le_of_gt hPtf)
    simp only [Set.mem_ofPred_eq, asymBernRV, ↓reduceIte, Bool.false_eq_true] at hmem
    linarith
  have hcN_eq :
      cN_lit =
        (tauPhi (powerOrliczGen 2) (fun ω : Bool × Bool ↦ asymBernRV ω.1 - asymBernRV ω.2) P) ^
          (2 : ℝ) := by
    have hcongr :
        cN_lit =
          ∫ t in (0 : ℝ)..1,
            (tauPhi (powerOrliczGen 2)
              (fun ω : Bool × Bool ↦ asymBernRV ω.1 - asymBernRV ω.2) P) ^ (2 : ℝ) :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [h_errLit_eq t]
    rw [hcongr, intervalIntegral.integral_const]
    norm_num
  have hcN_pos : 0 < cN_lit := by
    rw [hcN_eq]
    exact Real.rpow_pos_of_pos htau_diff_pos 2
  have hcN_le : cN_lit ≤ 1 / 16 := by
    rw [hcN_eq, Real.rpow_two]
    have hsq := pow_le_pow_left₀ (tauPhi_nonneg _ _ _) htau_diff_le 2
    linarith
  have hlog_le :
      Real.log (2 / α) ≤ youngFenchel (powerOrliczGen 2) ((δ / cN_lit) ^ (1 / (2 : ℝ))) := by
    have hyf := youngFenchel_powerOrliczGen (γ := 2) (β := 2)
      (u := (δ / cN_lit) ^ (1 / (2 : ℝ))) (by norm_num) (by norm_num) (by positivity)
    rw [hyf]
    have hsq : ((δ / cN_lit) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = δ / cN_lit := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [hsq]
    have hlog_eq : Real.log (2 / α) = 31 := by
      dsimp [α]
      rw [show 2 / (2 * Real.exp (-31)) = Real.exp 31 by
        rw [Real.exp_neg]; field_simp]
      exact Real.log_exp 31
    rw [hlog_eq, le_div_iff₀ zero_lt_two, le_div_iff₀ hcN_pos]
    calc 31 * 2 * cN_lit ≤ 31 * 2 * (1 / 16) := by nlinarith
      _ ≤ δ := by dsimp [δ]; norm_num
  have hcond : cN_lit * (f (cN_lit ^ (1 / (2 : ℝ)) * 2 / δ ^ (1 / (2 : ℝ)))) ^ (2 : ℝ) < δ := by
    have hpos : 0 < cN_lit ^ (1 / (2 : ℝ)) * 2 / δ ^ (1 / (2 : ℝ)) := by
      dsimp [δ]; positivity
    dsimp [f]
    simp only [hpos, ↓reduceIte, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    have hrpow :
        (cN_lit ^ (1 / (2 : ℝ)) * 2 / δ ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = 4 * cN_lit / δ := by
      rw [Real.rpow_two, div_pow, mul_pow, ← Real.rpow_natCast (cN_lit ^ (1 / (2 : ℝ))) 2,
        ← Real.rpow_natCast (δ ^ (1 / (2 : ℝ))) 2, ← Real.rpow_mul hcN_pos.le,
        ← Real.rpow_mul (by dsimp [δ]; norm_num)]
      norm_num; ring
    rw [hrpow]
    have hnum : cN_lit * (4 * cN_lit / δ) = 4 * cN_lit ^ 2 / δ := by ring
    rw [hnum, div_lt_iff₀ (by dsimp [δ]; norm_num)]
    have hcN_sq : cN_lit ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ hcN_pos.le hcN_le 2
    dsimp [δ]
    linarith
  have hnot_approx : ¬ ApproxInLp 1 X (seriesModel ξ aHat 1) 2 α (δ ^ (1 / (2 : ℝ))) P := by
    rw [approxInLp_def]
    intro hle
    have htrue_in :
        (true, true) ∈ {ω : Bool × Bool |
          δ ^ (1 / (2 : ℝ)) <
            (∫ t in (0 : ℝ)..1, |X t ω - seriesModel ξ aHat 1 t ω| ^ (2 : ℝ)) ^
              (1 / (2 : ℝ))} := by
      simp only [Set.mem_ofPred_eq]
      have hdiff_tt : ∀ t : ℝ, |X t (true, true) - seriesModel ξ aHat 1 t (true, true)| =
          2 - 2 * asymQ := fun t ↦ by
        rw [hX_eq t (true, true)]
        simp only [seriesModel_apply, Finset.range_one, Finset.sum_singleton, hξ0, aHat,
          ↓reduceIte, mul_one, asymBernRV]
        rw [abs_of_neg (by dsimp [asymQ]; norm_num)]
        ring
      have hint_tt :
          (∫ t in (0 : ℝ)..1,
              |X t (true, true) - seriesModel ξ aHat 1 t (true, true)| ^ (2 : ℝ)) ^
              (1 / (2 : ℝ)) = 2 - 2 * asymQ := by
        simp_rw [hdiff_tt, intervalIntegral.integral_const]
        have hpos : 0 ≤ 2 - 2 * asymQ := by dsimp [asymQ]; norm_num
        rw [smul_eq_mul, sub_zero, one_mul, ← Real.rpow_mul hpos]
        norm_num
      rw [hint_tt]
      rw [← Real.rpow_lt_rpow_iff (by dsimp [δ]; positivity) (by dsimp [asymQ]; norm_num)
        (by norm_num : (0 : ℝ) < 2), ← Real.rpow_mul (by dsimp [δ]; norm_num)]
      norm_num [δ, asymQ]
    have hsub : {(true, true)} ⊆ {ω : Bool × Bool |
        δ ^ (1 / (2 : ℝ)) <
          (∫ t in (0 : ℝ)..1, |X t ω - seriesModel ξ aHat 1 t ω| ^ (2 : ℝ)) ^
            (1 / (2 : ℝ))} := fun ω hω ↦ by
      rcases Set.mem_singleton_iff.mp hω with rfl
      exact htrue_in
    have hP_tt :
        P.real {(true, true)} = asymQ ^ 2 := by
      have heq : ({(true, true)} : Set (Bool × Bool)) = {true} ×ˢ {true} := by
        ext ⟨b1, b2⟩; simp
      rw [Measure.real, hP_eq, heq, Measure.prod_prod]
      have h1 : asymBernMeas {true} = ENNReal.ofReal asymQ := by simp [asymBernMeas]
      rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by dsimp [asymQ]; norm_num)]
      ring
    have hmono : P.real {(true, true)} ≤ P.real {ω : Bool × Bool |
        δ ^ (1 / (2 : ℝ)) <
          (∫ t in (0 : ℝ)..1, |X t ω - seriesModel ξ aHat 1 t ω| ^ (2 : ℝ)) ^
            (1 / (2 : ℝ))} :=
      measureReal_mono hsub
    have hq_gt_α : α < asymQ ^ 2 := by
      dsimp [α, asymQ]
      have h83 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have h31 : (8 / 3 : ℝ) ^ 31 ≤ Real.exp 31 := by
        rw [show (31 : ℝ) = ((31 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) h83 31
      have hgt : (2 : ℝ) * 10 ^ 10 < Real.exp 31 := by
        have hpow : (2 : ℝ) * 10 ^ 10 < (8 / 3 : ℝ) ^ 31 := by norm_num
        linarith
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 31)]
      nlinarith [Real.exp_pos 31]
    linarith
  exact ⟨⟨hα_pos, hα_lt⟩, hφ, hf, h_indep, hξ_sub, hX_series, ⟨hcN_pos, hcN_le⟩,
    hlog_le, hcond, hnot_approx⟩

/-- **Erratum 1 (Theorem 9 missing factor of `2`)** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`,
lines 373–376, 396–400): expanding `a_k(t)/√λ_k - \hat{a}_k(t)/√\hat{λ}_k` into two summands and
applying `(u + v)² ≤ u² + v²` omits the factor `2` from `(u + v)² ≤ 2(u² + v²)`. On the canonical
Rademacher space with `N = 1`, `T = 1`, `p = 2`, `γ = 3`, `ξ₀ = id`, `B(t, s) = 1`, `λ₀ = 1`,
`\hat{λ}₀ = 4` (`η₀ = 3`), unit-norm eigenfunction `a₀(t) = 1` (`IsFredholmEigenpair 1 B a₀ λ₀`,
`∫_0^1 a₀² = 1`), and `\hat{a}₀(t) = 1 / 2` (`δ₀(t) = 1 / 2`), the true squared `τ_φ` error is
`(9 / 16) * τ²`, strictly exceeding the Theorem 9 bound `(5 / 16) * τ²` (verified under standard
Lean axioms). -/
theorem erratum_thm9_missing_factor_two :
    0 < tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure ∧
      IsFredholmEigenpair 1 (fun _ _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) 1 ∧
      (∫ _t in (0 : ℝ)..1, (1 : ℝ) * 1) = 1 ∧
      (∀ t : ℝ,
        (tauPhi (piecewisePowerOrliczGen 3)
          (fun ω ↦
            karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 t ω -
              karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1 / 2) (fun _ ↦ 4) 1 t ω)
          TauCeti.Probability.rademacherMeasure) ^ 2 =
        (9 / 16 : ℝ) *
          (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2) ∧
      (∫ _t in (0 : ℝ)..1,
        (∑ _k ∈ Finset.range 1,
          (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 *
            (|(1 : ℝ) - 1 / 2| ^ 2 / (4 - |(1 : ℝ) - 4|) +
              (1 / 2) ^ 2 * (Real.sqrt 4 - Real.sqrt (4 - |(1 : ℝ) - 4|)) ^ 2 /
                (4 * (4 - |(1 : ℝ) - 4|)))) ^ ((2 : ℝ) / 2)) =
        (5 / 16 : ℝ) *
          (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 ∧
      (∫ _t in (0 : ℝ)..1,
        (∑ _k ∈ Finset.range 1,
          (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 *
            (|(1 : ℝ) - 1 / 2| ^ 2 / (4 - |(1 : ℝ) - 4|) +
              (1 / 2) ^ 2 * (Real.sqrt 4 - Real.sqrt (4 - |(1 : ℝ) - 4|)) ^ 2 /
                (4 * (4 - |(1 : ℝ) - 4|)))) ^ ((2 : ℝ) / 2)) <
        ∫ t in (0 : ℝ)..1,
          (tauPhi (piecewisePowerOrliczGen 3)
            (fun ω ↦
              karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 t ω -
                karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1 / 2) (fun _ ↦ 4) 1 t ω)
            TauCeti.Probability.rademacherMeasure) ^ (2 : ℝ) := by
  have hτ : 0 < tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure :=
    tauPhi_piecewisePowerOrliczGen_three_id_pos
  have heig : IsFredholmEigenpair 1 (fun _ _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) 1 :=
    ⟨by norm_num, fun _ _ ↦ by norm_num⟩
  have hnorm : (∫ _t in (0 : ℝ)..1, (1 : ℝ) * 1) = 1 := by norm_num
  have hdiff : ∀ (t ω : ℝ),
      karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 t ω -
        karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1 / 2) (fun _ ↦ 4) 1 t ω =
      (3 / 4 : ℝ) * id ω := by
    intro t ω
    simp only [karhunenLoeveModel_apply, Finset.range_one, Finset.sum_singleton, Real.sqrt_one,
      sqrt_four, id_eq]
    ring
  have htrue : ∀ t : ℝ,
      (tauPhi (piecewisePowerOrliczGen 3)
        (fun ω ↦
          karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 t ω -
            karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1 / 2) (fun _ ↦ 4) 1 t ω)
        TauCeti.Probability.rademacherMeasure) ^ 2 =
      (9 / 16 : ℝ) *
        (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 := by
    intro t
    simp_rw [hdiff t]
    rw [tauPhi_const_mul piecewisePowerOrliczGen_three_even (3 / 4 : ℝ),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    ring
  have hthm9 :
      (∫ t in (0 : ℝ)..1,
        (∑ k ∈ Finset.range 1,
          (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 *
            (|(1 : ℝ) - 1 / 2| ^ 2 / (4 - |(1 : ℝ) - 4|) +
              (1 / 2) ^ 2 * (Real.sqrt 4 - Real.sqrt (4 - |(1 : ℝ) - 4|)) ^ 2 /
                (4 * (4 - |(1 : ℝ) - 4|)))) ^ ((2 : ℝ) / 2)) =
      (5 / 16 : ℝ) *
        (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 := by
    have hinner :
        (∑ k ∈ Finset.range 1,
          (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 *
            (|(1 : ℝ) - 1 / 2| ^ 2 / (4 - |(1 : ℝ) - 4|) +
              (1 / 2) ^ 2 * (Real.sqrt 4 - Real.sqrt (4 - |(1 : ℝ) - 4|)) ^ 2 /
                (4 * (4 - |(1 : ℝ) - 4|)))) ^ ((2 : ℝ) / 2) =
        (5 / 16 : ℝ) *
          (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 := by
      simp only [Finset.range_one, Finset.sum_singleton]
      have habs1 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
      have habs2 : |(1 : ℝ) - 4| = 3 := by norm_num
      rw [habs1, habs2, show (4 : ℝ) - 3 = 1 by norm_num, Real.sqrt_one, sqrt_four,
        show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_const]
    norm_num
  have htrue_int :
      (∫ t in (0 : ℝ)..1,
        (tauPhi (piecewisePowerOrliczGen 3)
          (fun ω ↦
            karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 t ω -
              karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1 / 2) (fun _ ↦ 4) 1 t ω)
          TauCeti.Probability.rademacherMeasure) ^ (2 : ℝ)) =
      (9 / 16 : ℝ) *
        (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 := by
    have hpt : ∀ t : ℝ,
        (tauPhi (piecewisePowerOrliczGen 3)
          (fun ω ↦
            karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 t ω -
              karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1 / 2) (fun _ ↦ 4) 1 t ω)
          TauCeti.Probability.rademacherMeasure) ^ (2 : ℝ) =
        (9 / 16 : ℝ) *
          (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 := by
      intro t
      rw [Real.rpow_two, htrue t]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const]
    norm_num
  refine ⟨hτ, heig, hnorm, htrue, hthm9, ?_⟩
  rw [hthm9, htrue_int]
  have hτsq :
      0 < (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 :=
    sq_pos_of_pos hτ
  linarith

/-- **Erratum 1 (Theorem 10 negative-eigenfunction sign error)**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 410–414, 434–439): besides omitting the factor `2`
from Theorem 9, Theorem 10 assumes
`a_k(t)² / λ_k ≥ (\hat{a}_k(t) - δ_k(t))² / (\hat{λ}_k + η_k)`, which reverses when
`\hat{a}_k(t) < 0`. On the canonical Rademacher space with `N = 1`, `T = 1`, `p = 2`, `γ = 3`,
`ξ₀ = id`, `λ₀ = \hat{λ}₀ = 1` (`η₀ = 0`), unit-norm eigenfunction `a₀(t) = -1`
(`IsFredholmEigenpair 1 B a₀ λ₀`, `∫_0^1 a₀² = 1`), `\hat{a}₀(t) = -2` (`δ₀(t) = 1`), and
`B(t, s) = 1` (`B(t, t) = 1 = a₀(t)² / λ₀`), the unscaled Theorem 10 bracketed integrand is `-7 < 0`
(making the Theorem 10 expression `-7 * τ < 0`), whereas the true squared `τ_φ` error is
`1 * τ² > 0` (verified under standard Lean axioms). -/
theorem erratum_thm10_negative_eigenfunction :
    0 < tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure ∧
      IsFredholmEigenpair 1 (fun _ _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (-1 : ℝ)) 1 ∧
      (∫ _t in (0 : ℝ)..1, (-1 : ℝ) * (-1)) = 1 ∧
      (∀ _t : ℝ, (1 : ℝ) = (-1 : ℝ) ^ 2 / 1) ∧
      (∀ _t : ℝ,
        (((1 : ℝ) -
            ∑ _k ∈ Finset.range 1, (-2 - |(-1 : ℝ) - -2|) ^ 2 / (1 + |(1 : ℝ) - 1|)) +
          ∑ _k ∈ Finset.range 1,
            (|(-1 : ℝ) - -2| ^ 2 / (1 - |(1 : ℝ) - 1|) +
              (-2) ^ 2 * (Real.sqrt 1 - Real.sqrt (1 - |(1 : ℝ) - 1|)) ^ 2 /
                (1 * (1 - |(1 : ℝ) - 1|)))) = -7 ∧
        (((1 : ℝ) -
            ∑ _k ∈ Finset.range 1, (-2 - |(-1 : ℝ) - -2|) ^ 2 / (1 + |(1 : ℝ) - 1|)) +
          ∑ _k ∈ Finset.range 1,
            (|(-1 : ℝ) - -2| ^ 2 / (1 - |(1 : ℝ) - 1|) +
              (-2) ^ 2 * (Real.sqrt 1 - Real.sqrt (1 - |(1 : ℝ) - 1|)) ^ 2 /
                (1 * (1 - |(1 : ℝ) - 1|)))) < 0) ∧
      (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^
          ((2 : ℝ) / 2) *
        (∫ _t in (0 : ℝ)..1,
          (((1 : ℝ) -
              ∑ _k ∈ Finset.range 1, (-2 - |(-1 : ℝ) - -2|) ^ 2 / (1 + |(1 : ℝ) - 1|)) +
            ∑ _k ∈ Finset.range 1,
              (|(-1 : ℝ) - -2| ^ 2 / (1 - |(1 : ℝ) - 1|) +
                (-2) ^ 2 * (Real.sqrt 1 - Real.sqrt (1 - |(1 : ℝ) - 1|)) ^ 2 /
                  (1 * (1 - |(1 : ℝ) - 1|))))) =
        -7 * tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure ∧
      (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^
          ((2 : ℝ) / 2) *
        (∫ _t in (0 : ℝ)..1,
          (((1 : ℝ) -
              ∑ _k ∈ Finset.range 1, (-2 - |(-1 : ℝ) - -2|) ^ 2 / (1 + |(1 : ℝ) - 1|)) +
            ∑ _k ∈ Finset.range 1,
              (|(-1 : ℝ) - -2| ^ 2 / (1 - |(1 : ℝ) - 1|) +
                (-2) ^ 2 * (Real.sqrt 1 - Real.sqrt (1 - |(1 : ℝ) - 1|)) ^ 2 /
                  (1 * (1 - |(1 : ℝ) - 1|))))) < 0 ∧
      (∀ t : ℝ,
        (tauPhi (piecewisePowerOrliczGen 3)
          (fun ω ↦
            karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ -1) (fun _ ↦ 1) 1 t ω -
              karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ -2) (fun _ ↦ 1) 1 t ω)
          TauCeti.Probability.rademacherMeasure) ^ 2 =
          1 *
            (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 ∧
          0 <
            (tauPhi (piecewisePowerOrliczGen 3)
              (fun ω ↦
                karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ -1) (fun _ ↦ 1) 1 t ω -
                  karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ -2) (fun _ ↦ 1) 1 t ω)
              TauCeti.Probability.rademacherMeasure) ^ 2) := by
  have hτ : 0 < tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure :=
    tauPhi_piecewisePowerOrliczGen_three_id_pos
  have heig : IsFredholmEigenpair 1 (fun _ _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (-1 : ℝ)) 1 :=
    ⟨by norm_num, fun _ _ ↦ by norm_num⟩
  have hnorm : (∫ _t in (0 : ℝ)..1, (-1 : ℝ) * (-1)) = 1 := by norm_num
  have hbr : ∀ t : ℝ,
      ((1 : ℝ) -
          ∑ k ∈ Finset.range 1, (-2 - |(-1 : ℝ) - -2|) ^ 2 / (1 + |(1 : ℝ) - 1|)) +
        ∑ k ∈ Finset.range 1,
          (|(-1 : ℝ) - -2| ^ 2 / (1 - |(1 : ℝ) - 1|) +
            (-2) ^ 2 * (Real.sqrt 1 - Real.sqrt (1 - |(1 : ℝ) - 1|)) ^ 2 /
              (1 * (1 - |(1 : ℝ) - 1|))) = -7 := by
    intro t
    simp only [Finset.range_one, Finset.sum_singleton]
    have h1 : |(-1 : ℝ) - -2| = 1 := by norm_num
    have h2 : |(1 : ℝ) - 1| = 0 := by norm_num
    rw [h1, h2]
    norm_num
  have hint :
      (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^
          ((2 : ℝ) / 2) *
        (∫ t in (0 : ℝ)..1,
          (((1 : ℝ) -
              ∑ k ∈ Finset.range 1, (-2 - |(-1 : ℝ) - -2|) ^ 2 / (1 + |(1 : ℝ) - 1|)) +
            ∑ k ∈ Finset.range 1,
              (|(-1 : ℝ) - -2| ^ 2 / (1 - |(1 : ℝ) - 1|) +
                (-2) ^ 2 * (Real.sqrt 1 - Real.sqrt (1 - |(1 : ℝ) - 1|)) ^ 2 /
                  (1 * (1 - |(1 : ℝ) - 1|))))) =
      -7 * tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hbr t,
      intervalIntegral.integral_const, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    norm_num
    ring
  have hdiff : ∀ (t ω : ℝ),
      karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ -1) (fun _ ↦ 1) 1 t ω -
        karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ -2) (fun _ ↦ 1) 1 t ω = id ω := by
    intro t ω
    simp only [karhunenLoeveModel_apply, Finset.range_one, Finset.sum_singleton, Real.sqrt_one,
      id_eq]
    ring
  refine ⟨hτ, heig, hnorm, fun _ ↦ by norm_num, fun t ↦ ⟨hbr t, by rw [hbr t]; norm_num⟩,
    hint, ?_, fun t ↦ ?_⟩
  · rw [hint]
    linarith
  · simp_rw [hdiff t]
    have hsq :
        (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 =
          1 *
            (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 := by
      ring
    exact ⟨hsq, by rw [hsq]; nlinarith [sq_pos_of_pos hτ]⟩

/-- **Erratum 2 (Theorem 11 eigenvalue denominator and exponent errors)**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 448–451): for `φ(t) = |t|^γ / γ` with `1 < γ < 2`,
Theorem 11 writes the eigenvalue denominators as `(λ_k - η_k)^γ`,
`(\hat{λ}_k (\hat{λ}_k - η_k))^γ`, and `λ_k^γ` instead of the half-integer exponents
`(\hat{λ}_k - η_k)^(γ/2)`, `(\hat{λ}_k (\hat{λ}_k - η_k))^(γ/2)`, and `λ_k^(γ/2)` (and omits
the `2^(γ - 1)` convexity factor). For `γ = 3 / 2`, unit-norm eigenfunction `a₀(t) = 1`
(`IsFredholmEigenpair 1 B a₀ 1`, `∫_0^1 a₀² = 1` with `B = 1`), `\hat{a}₀(t) = 1 / 2`,
`λ₀ = 1`, `\hat{λ}₀ = 2` (`η₀ = 1`), the first denominator vanishes (`λ₀ - η₀ = 0`,
`(λ₀ - η₀)^γ = 0`), whereas for `λ₀ = 1`, `\hat{λ}₀ = 4` (`η₀ = 3`), `λ₀ - η₀ = -2 < 0` leaves
the positive domain of real fractional powers while
`(\hat{λ}₀ (\hat{λ}₀ - η₀))^γ = 8 ≠ 4^(3/4) = (\hat{λ}₀ (\hat{λ}₀ - η₀))^(γ/2)`
(verified under standard Lean axioms). -/
theorem erratum_thm11_eigenvalue_exponent :
    ((1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2) ∧
      IsFredholmEigenpair 1 (fun _ _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) 1 ∧
      (∫ _t in (0 : ℝ)..1, (1 : ℝ) * 1) = 1 ∧
      ((1 : ℝ) - |(1 : ℝ) - 2| = 0 ∧ ((1 : ℝ) - |(1 : ℝ) - 2|) ^ (3 / 2 : ℝ) = 0 ∧
        0 < ((2 : ℝ) - |(1 : ℝ) - 2|) ^ ((3 / 2 : ℝ) / 2)) ∧
      ((1 : ℝ) - |(1 : ℝ) - 4| = -2 ∧ (1 : ℝ) - |(1 : ℝ) - 4| < 0) ∧
      (((4 : ℝ) * (4 - |(1 : ℝ) - 4|)) ^ (3 / 2 : ℝ) = 8 ∧
        ((4 : ℝ) * (4 - |(1 : ℝ) - 4|)) ^ (3 / 2 : ℝ) ≠
          ((4 : ℝ) * (4 - |(1 : ℝ) - 4|)) ^ ((3 / 2 : ℝ) / 2)) ∧
      (∀ t ω,
        karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 t ω -
            karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1 / 2) (fun _ ↦ 4) 1 t ω =
          (3 / 4 : ℝ) * id ω) ∧
      (MemSubPhi (powerOrliczGen (3 / 2)) id TauCeti.Probability.rademacherMeasure ∧
        0 < tauPhi (powerOrliczGen (3 / 2)) id TauCeti.Probability.rademacherMeasure) := by
  have heig : IsFredholmEigenpair 1 (fun _ _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) 1 :=
    ⟨by norm_num, fun _ _ ↦ by norm_num⟩
  have hnorm : (∫ _t in (0 : ℝ)..1, (1 : ℝ) * 1) = 1 := by norm_num
  have h1 : (1 : ℝ) - |(1 : ℝ) - 2| = 0 := by norm_num
  have h2 : (1 : ℝ) - |(1 : ℝ) - 4| = -2 := by norm_num
  have hprod : (4 : ℝ) * (4 - |(1 : ℝ) - 4|) = 4 := by norm_num
  have hpow8 : (4 : ℝ) ^ ((3 / 2 : ℝ)) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt : (4 : ℝ) ^ ((3 / 2 : ℝ) / 2) < (4 : ℝ) ^ ((3 / 2 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num, by norm_num⟩, heig, hnorm, ⟨h1, ?_, ?_⟩, ⟨h2, by linarith⟩, ?_, ?_,
    rademacher_memSubPhi_power_three_halves⟩
  · rw [h1, Real.zero_rpow (by norm_num)]
  · norm_num
  · rw [hprod]
    exact ⟨hpow8, ne_of_gt hlt⟩
  · intro t ω
    simp only [karhunenLoeveModel_apply, Finset.range_one, Finset.sum_singleton, Real.sqrt_one,
      sqrt_four, id_eq]
    ring

end

end Papers.arxiv_2505_02302
