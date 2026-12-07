module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Gaussian Inner-Product Anti-Concentration

Formalizes `\label{lem:gausian-inner-prod}` of Section 5 (`\label{sec:lower_bounds}`, L882–889)
of `arXiv:2507.19290v2`:

- `lem_gaussian_inner_prod`: there exists a universal constant `c > 0` (`c = 4000`) such that for
  i.i.d. standard Gaussian vectors `x, y : Ω → Fin n → ℝ` with either `x = y` or `IndepFun x y P`,
  every `ε > 0` with `c / ε ^ 2 < n`, and every shift `t : ℝ`,
  `P.real {ω | |x ω ⬝ᵥ y ω - t| < ε * √n} < ε`.
- `prob_wishart_entry_abs_sub_lt`: specialization to entries `(G * Gᵀ) i j` of a square Wishart
  matrix `G ~ stdGaussianMatrix r r`.

## Source correspondence

- `main.tex` (`arXiv:2507.19290v2`):
  - `\label{lem:gausian-inner-prod}` (L882–889): `lem_gaussian_inner_prod`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2507_19290

section DiagonalChiSquaredBound

private lemma chiSquaredPDFReal_le_of_four_le {n : ℕ} (hn : 4 ≤ n) (x : ℝ) :
    TauCeti.Probability.chiSquaredPDFReal (n : ℝ) x ≤
      (Real.sqrt (4 * Real.pi * ((n : ℝ) - 2)))⁻¹ := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < Real.sqrt (4 * Real.pi * ((n : ℝ) - 2)) := by
    have : 0 < 4 * Real.pi * ((n : ℝ) - 2) := by nlinarith [Real.pi_pos]
    exact Real.sqrt_pos.mpr this
  rcases le_or_gt x 0 with hx | hx
  · rcases lt_or_eq_of_le hx with hlt | rfl
    · rw [TauCeti.Probability.chiSquaredPDFReal_of_neg hlt]
      positivity
    · rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg le_rfl]
      have hα_pos : (n : ℝ) / 2 - 1 ≠ 0 := by linarith
      rw [Real.zero_rpow hα_pos, zero_mul, zero_div]
      positivity
  · rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx.le]
    let α : ℝ := (n : ℝ) / 2 - 1
    have hα_ge : (1 : ℝ) ≤ α := by dsimp [α]; linarith
    have hα_pos : 0 < α := by linarith
    have hhalf : (n : ℝ) / 2 = α + 1 := by dsimp [α]; ring
    have hnum_le : x ^ α * Real.exp (-x / 2) ≤ (2 * α) ^ α * Real.exp (-α) := by
      have hu_pos : 0 < x / (2 * α) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hu_pos
      have hmul : α * Real.log (x / (2 * α)) ≤ x / 2 - α := by
        have h1 := mul_le_mul_of_nonneg_left hlog hα_pos.le
        have h2 : α * (x / (2 * α) - 1) = x / 2 - α := by
          field_simp [hα_pos.ne']
        linarith
      have hexp := Real.exp_le_exp.mpr hmul
      rw [mul_comm α (Real.log (x / (2 * α))), ← Real.rpow_def_of_pos hu_pos,
        Real.div_rpow hx.le (by positivity), div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) α),
        Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at hexp
      have hmul2 := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-x / 2)).le
      refine hmul2.trans_eq ?_
      rw [show -x / 2 = -(x / 2) by ring]
      calc (Real.exp (x / 2) * Real.exp (-α) * (2 * α) ^ α) * Real.exp (-(x / 2))
          = (Real.exp (x / 2) * Real.exp (-(x / 2))) * ((2 * α) ^ α * Real.exp (-α)) := by ring
        _ = (2 * α) ^ α * Real.exp (-α) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hgam_gt : Real.sqrt (2 * Real.pi * α) * α ^ α * Real.exp (-α) <
        Real.Gamma (α + 1) := by
      have hst := Real.sqrt_two_pi_mul_rpow_lt_Gamma hα_pos
      have hmul := mul_lt_mul_of_pos_right hst hα_pos
      rw [mul_comm (Real.Gamma α) α, ← Real.Gamma_add_one hα_pos.ne'] at hmul
      refine hmul.trans_le' (le_of_eq ?_)
      have hrpow_eq : α ^ (α - 1 / 2) * α = α ^ α * Real.sqrt α := by
        calc α ^ (α - 1 / 2) * α
            = α ^ (α - 1 / 2) * α ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = α ^ ((α - 1 / 2) + 1) := (Real.rpow_add hα_pos _ _).symm
          _ = α ^ (α + 1 / 2) := by congr 1; ring
          _ = α ^ α * α ^ (1 / 2 : ℝ) := Real.rpow_add hα_pos _ _
          _ = α ^ α * Real.sqrt α := by rw [Real.sqrt_eq_rpow]
      have hsqrt_eq : Real.sqrt (2 * Real.pi) * Real.sqrt α = Real.sqrt (2 * Real.pi * α) :=
        (Real.sqrt_mul (by positivity) α).symm
      calc Real.sqrt (2 * Real.pi * α) * α ^ α * Real.exp (-α)
          = (Real.sqrt (2 * Real.pi) * Real.sqrt α) * α ^ α * Real.exp (-α) := by rw [hsqrt_eq]
        _ = Real.sqrt (2 * Real.pi) * (α ^ (α - 1 / 2) * α) * Real.exp (-α) := by
            rw [hrpow_eq]; ring
        _ = Real.sqrt (2 * Real.pi) * α ^ (α - 1 / 2) * Real.exp (-α) * α := by ring
    have hgam_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (α + 1) := by positivity
    calc x ^ α * Real.exp (-x / 2) / ((2 : ℝ) ^ (n / 2 : ℝ) * Real.Gamma (n / 2 : ℝ))
        = x ^ α * Real.exp (-x / 2) / ((2 : ℝ) ^ (α + 1) * Real.Gamma (α + 1)) := by
          rw [hhalf]
      _ ≤ (2 * α) ^ α * Real.exp (-α) / ((2 : ℝ) ^ (α + 1) * Real.Gamma (α + 1)) := by
          exact div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (2 * α) ^ α * Real.exp (-α) /
            ((2 : ℝ) ^ (α + 1) * (Real.sqrt (2 * Real.pi * α) * α ^ α * Real.exp (-α))) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hgam_gt.le (by positivity))
      _ = (Real.sqrt (4 * Real.pi * ((n : ℝ) - 2)))⁻¹ := by
          have h2split : (2 : ℝ) ^ (α + 1) = (2 : ℝ) ^ α * 2 := by
            rw [Real.rpow_add zero_lt_two, Real.rpow_one]
          have h2α : (2 * α) ^ α = (2 : ℝ) ^ α * α ^ α :=
            Real.mul_rpow zero_le_two hα_pos.le
          have hsqrt4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
          have h4eq : 2 * Real.sqrt (2 * Real.pi * α) =
              Real.sqrt (4 * Real.pi * ((n : ℝ) - 2)) := by
            calc 2 * Real.sqrt (2 * Real.pi * α)
                = Real.sqrt 4 * Real.sqrt (2 * Real.pi * α) := by rw [hsqrt4]
              _ = Real.sqrt (4 * (2 * Real.pi * α)) := (Real.sqrt_mul (by norm_num) _).symm
              _ = Real.sqrt (4 * Real.pi * ((n : ℝ) - 2)) := by congr 1; dsimp [α]; ring
          rw [h2split, h2α]
          have hne1 : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
          have hne2 : α ^ α ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
          have hne3 : Real.exp (-α) ≠ 0 := (Real.exp_pos _).ne'
          have hne4 : Real.sqrt (2 * Real.pi * α) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          rw [← h4eq]
          field_simp [hne1, hne2, hne3, hne4]

private lemma chiSquaredMeasure_Ioo_lt_of_four_le {n : ℕ} (hn : 4 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (TauCeti.Probability.chiSquaredMeasure (n : ℝ)).real
        (Set.Ioo (t - ε * Real.sqrt (n : ℝ)) (t + ε * Real.sqrt (n : ℝ))) < ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let δ : ℝ := ε * Real.sqrt (n : ℝ)
  have hδ_pos : 0 < δ := by positivity
  let M : ℝ := (Real.sqrt (4 * Real.pi * ((n : ℝ) - 2)))⁻¹
  have hM_nn : 0 ≤ M := by positivity
  have hmeas_le : (TauCeti.Probability.chiSquaredMeasure (n : ℝ))
        (Set.Ioo (t - δ) (t + δ)) ≤
      ENNReal.ofReal M * volume (Set.Ioo (t - δ) (t + δ)) := by
    rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity hn_pos,
      withDensity_apply _ measurableSet_Ioo]
    refine (setLIntegral_mono' measurableSet_Ioo fun x _ ↦ ?_).trans_eq
      (setLIntegral_const (Set.Ioo (t - δ) (t + δ)) (ENNReal.ofReal M))
    rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal (chiSquaredPDFReal_le_of_four_le hn x)
  have hvol : volume (Set.Ioo (t - δ) (t + δ)) = ENNReal.ofReal (2 * δ) := by
    rw [Real.volume_Ioo]
    congr 1; ring
  have hfin : ENNReal.ofReal M * volume (Set.Ioo (t - δ) (t + δ)) ≠ ⊤ := by
    rw [hvol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hreal : (TauCeti.Probability.chiSquaredMeasure (n : ℝ)).real
      (Set.Ioo (t - δ) (t + δ)) ≤ M * (2 * δ) := by
    rw [measureReal_def]
    have hm := ENNReal.toReal_mono hfin hmeas_le
    rwa [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn,
      ENNReal.toReal_ofReal (by positivity)] at hm
  have hM2δ : M * (2 * δ) = ε * Real.sqrt ((n : ℝ) / (Real.pi * ((n : ℝ) - 2))) := by
    dsimp [M, δ]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have h4 : Real.sqrt (4 * Real.pi * ((n : ℝ) - 2)) =
        2 * Real.sqrt (Real.pi * ((n : ℝ) - 2)) := by
      rw [show 4 * Real.pi * ((n : ℝ) - 2) = 4 * (Real.pi * ((n : ℝ) - 2)) by ring,
        Real.sqrt_mul (by norm_num), hsqrt4]
    rw [h4, Real.sqrt_div hn_pos.le]
    have hden_ne : Real.sqrt (Real.pi * ((n : ℝ) - 2)) ≠ 0 := by
      have : 0 < Real.pi * ((n : ℝ) - 2) := by nlinarith [Real.pi_pos]
      exact (Real.sqrt_pos.mpr this).ne'
    field_simp [hden_ne]
  have hratio_lt : Real.sqrt ((n : ℝ) / (Real.pi * ((n : ℝ) - 2))) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by nlinarith [Real.pi_pos])]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  exact hreal.trans_lt (hM2δ ▸ (mul_lt_of_lt_one_right hε hratio_lt))

end DiagonalChiSquaredBound

section OffDiagonalGaussianBound

private lemma gaussian_Ioo_le_seven_eighths {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    (hv : (9 / 10 : ℝ) * (n : ℝ) < ∑ i : Fin n, v i ^ 2)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1).real
        {u | |u ⬝ᵥ v - t| < ε * Real.sqrt (n : ℝ)} ≤ (7 / 8 : ℝ) * ε := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1
  let vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hlaw : HasLaw (fun u : Fin n → ℝ ↦ ∑ j : Fin n, u j * vE j)
      (gaussianReal 0 (‖vE‖₊ ^ 2)) μ :=
    ProbabilityTheory.hasLaw_dotProduct_pi_gaussianReal vE
  have hvar_eq : ((‖vE‖₊ ^ 2 : ℝ≥0) : ℝ) = ∑ i : Fin n, v i ^ 2 := by
    push_cast
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [vE]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hvar_pos : (0 : ℝ) < ((‖vE‖₊ ^ 2 : ℝ≥0) : ℝ) := by linarith
  have hvar_ne : ‖vE‖₊ ^ 2 ≠ 0 := by
    intro h0
    rw [h0, NNReal.coe_zero] at hvar_pos
    exact lt_irrefl 0 hvar_pos
  let δ : ℝ := ε * Real.sqrt (n : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hpre : {u : Fin n → ℝ | |u ⬝ᵥ v - t| < δ} =
      (fun u : Fin n → ℝ ↦ ∑ j : Fin n, u j * vE j) ⁻¹' Set.Ioo (t - δ) (t + δ) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_sub_lt_iff, dotProduct, vE]
    constructor <;> intro h <;> constructor <;> linarith
  have hlaw_real : μ.real {u | |u ⬝ᵥ v - t| < δ} =
      (gaussianReal 0 (‖vE‖₊ ^ 2)).real (Set.Ioo (t - δ) (t + δ)) := by
    rw [hpre, measureReal_def, measureReal_def, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioo]
  rw [hlaw_real]
  let M : ℝ := (Real.sqrt (2 * Real.pi * ((‖vE‖₊ ^ 2 : ℝ≥0) : ℝ)))⁻¹
  have hM_nn : 0 ≤ M := by positivity
  have hmeas_le : gaussianReal 0 (‖vE‖₊ ^ 2) (Set.Ioo (t - δ) (t + δ)) ≤
      ENNReal.ofReal M * volume (Set.Ioo (t - δ) (t + δ)) := by
    rw [gaussianReal_apply 0 hvar_ne (Set.Ioo (t - δ) (t + δ))]
    refine (setLIntegral_mono' measurableSet_Ioo fun z _ ↦ ?_).trans_eq
      (setLIntegral_const (Set.Ioo (t - δ) (t + δ)) (ENNReal.ofReal M))
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    refine mul_le_of_le_one_right hM_nn ?_
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hvol : volume (Set.Ioo (t - δ) (t + δ)) = ENNReal.ofReal (2 * δ) := by
    rw [Real.volume_Ioo]
    congr 1; ring
  have hfin : ENNReal.ofReal M * volume (Set.Ioo (t - δ) (t + δ)) ≠ ⊤ := by
    rw [hvol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hreal : (gaussianReal 0 (‖vE‖₊ ^ 2)).real (Set.Ioo (t - δ) (t + δ)) ≤ M * (2 * δ) := by
    rw [measureReal_def]
    have hm := ENNReal.toReal_mono hfin hmeas_le
    rwa [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn,
      ENNReal.toReal_ofReal (by positivity)] at hm
  refine hreal.trans ?_
  have hsqrt_lb : Real.sqrt (2 * Real.pi * ((9 / 10 : ℝ) * (n : ℝ))) ≤
      Real.sqrt (2 * Real.pi * ((‖vE‖₊ ^ 2 : ℝ≥0) : ℝ)) := by
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_pos, hvar_eq]
  have hdiv1 : M * (2 * δ) ≤ (2 * δ) / Real.sqrt (2 * Real.pi * ((9 / 10 : ℝ) * (n : ℝ))) := by
    rw [mul_comm M (2 * δ), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (by positivity)) hsqrt_lb
  have hcoef_le : 2 / Real.sqrt (2 * Real.pi * (9 / 10 : ℝ)) ≤ (7 / 8 : ℝ) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    calc (2 : ℝ) = Real.sqrt 4 := hsqrt4.symm
      _ ≤ Real.sqrt ((7 / 8 : ℝ) ^ 2 * (2 * Real.pi * (9 / 10 : ℝ))) := by
          apply Real.sqrt_le_sqrt
          nlinarith [Real.pi_gt_three]
      _ = (7 / 8 : ℝ) * Real.sqrt (2 * Real.pi * (9 / 10 : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hsplit : (2 * δ) / Real.sqrt (2 * Real.pi * ((9 / 10 : ℝ) * (n : ℝ))) =
      (2 / Real.sqrt (2 * Real.pi * (9 / 10 : ℝ))) * ε := by
    dsimp [δ]
    have hsqrt_n : Real.sqrt (2 * Real.pi * ((9 / 10 : ℝ) * (n : ℝ))) =
        Real.sqrt (2 * Real.pi * (9 / 10 : ℝ)) * Real.sqrt (n : ℝ) := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity)]
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsp_ne : Real.sqrt (2 * Real.pi * (9 / 10 : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hsqrt_n]
    field_simp [hsn_ne, hsp_ne]
  exact hdiv1.trans (hsplit ▸ (mul_le_mul_of_nonneg_right hcoef_le hε.le))

private lemma pi_gaussianReal_sum_sq_le_nine_tenths_lt {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hnc : 4000 / ε ^ 2 < (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1).real
        {v | ∑ i : Fin n, v i ^ 2 ≤ (9 / 10 : ℝ) * (n : ℝ)} < (1 / 8 : ℝ) * ε := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1
  have hsum_law : HasLaw (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (n : ℝ)) μ := by
    have hmeas : Measurable (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i ^ 2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
    refine ⟨hmeas.aemeasurable, ?_⟩
    simpa using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin n) (1 : NNReal)
  have hchi := hsum_law.chiSquared_div_le_le_exp_sq (by positivity)
    (show (0 : ℝ) ≤ 1 / 10 by norm_num) (show (1 / 10 : ℝ) < 1 by norm_num)
  have hset : {v : Fin n → ℝ | ∑ i : Fin n, v i ^ 2 ≤ (9 / 10 : ℝ) * (n : ℝ)} =
      {v : Fin n → ℝ | (∑ i : Fin n, v i ^ 2) / (n : ℝ) ≤ 1 - 1 / 10} := by
    ext v
    simp only [Set.mem_ofPred_eq, div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    norm_num
  rw [hset]
  refine hchi.trans_lt ?_
  have hexp_eq : Real.exp (-(n : ℝ) * (1 / 10 : ℝ) ^ 2 / 4) =
      (Real.exp ((n : ℝ) / 400))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1; ring
  rw [hexp_eq]
  have h1 : 8 / ε < (n : ℝ) / 400 := by
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hinv : 1 / ε ≤ 1 / ε ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hε) hε2
    have hdiv : 4000 / ε < (n : ℝ) := by
      calc 4000 / ε = 4000 * (1 / ε) := by ring
        _ ≤ 4000 * (1 / ε ^ 2) := mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = 4000 / ε ^ 2 := by ring
        _ < (n : ℝ) := hnc
    have h810 : 8 / ε < 10 / ε := div_lt_div_of_pos_right (by norm_num) hε
    have h10 : 10 / ε = (4000 / ε) / 400 := by ring
    linarith
  have h2 : 8 / ε < Real.exp ((n : ℝ) / 400) := by
    have hadd := Real.add_one_le_exp ((n : ℝ) / 400)
    linarith
  have hinv := (inv_lt_inv₀ (Real.exp_pos _) (by positivity)).mpr h2
  refine hinv.trans_eq ?_
  field_simp [hε.ne']

end OffDiagonalGaussianBound

section MainLemmas

/-- **Gaussian inner-product anti-concentration**:
there exists a universal constant `c > 0` (`c = 4000`) such that if `x, y : Ω → Fin n → ℝ` each
have i.i.d. `𝒩(0, 1)` entries and either `x = y` or `IndepFun x y P`, then for any `ε > 0` with
`c / ε ^ 2 < n` and any `t : ℝ`, `P.real {ω | |x ω ⬝ᵥ y ω - t| < ε * √n} < ε`. -/
theorem lem_gaussian_inner_prod_explicit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {x y : Ω → Fin n → ℝ}
    (hx : HasLaw x (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) P)
    (hy : HasLaw y (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) P)
    (hxy : x = y ∨ IndepFun x y P) {ε : ℝ} (hε : 0 < ε) (hn : 4000 / ε ^ 2 < (n : ℝ))
    (t : ℝ) :
    P.real {ω | |x ω ⬝ᵥ y ω - t| < ε * Real.sqrt (n : ℝ)} < ε := by
  let _ : IsProbabilityMeasure P := hx.isProbabilityMeasure
  rcases lt_or_ge 1 ε with hε1 | hε1
  · exact (measureReal_mono (Set.subset_univ _)).trans_lt (by simpa using hε1)
  · have hn4000 : (4000 : ℝ) < (n : ℝ) := by
      have hsq : ε ^ 2 ≤ 1 := by nlinarith
      have hge : 4000 ≤ 4000 / ε ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hε)]
        nlinarith
      linarith
    have hn4 : 4 ≤ n := by
      have : (4 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hn_pos : 0 < n := by omega
    rcases hxy with rfl | hind
    · let δ : ℝ := ε * Real.sqrt (n : ℝ)
      have hsum_law : HasLaw (fun ω ↦ ∑ i : Fin n, x ω i ^ 2)
          (TauCeti.Probability.chiSquaredMeasure (n : ℝ)) P := by
        have hsq : Measurable (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i ^ 2) :=
          Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
        have hlaw_sq : HasLaw (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i ^ 2)
            (TauCeti.Probability.chiSquaredMeasure (n : ℝ))
            (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) := by
          refine ⟨hsq.aemeasurable, ?_⟩
          simpa using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin n) (1 : NNReal)
        exact hlaw_sq.comp hx
      have hpre : {ω : Ω | |x ω ⬝ᵥ x ω - t| < δ} =
          (fun ω ↦ ∑ i : Fin n, x ω i ^ 2) ⁻¹' Set.Ioo (t - δ) (t + δ) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_sub_lt_iff, dotProduct,
          sq]
        constructor <;> intro h <;> constructor <;> linarith
      rw [show P.real {ω | |x ω ⬝ᵥ x ω - t| < δ} =
          (TauCeti.Probability.chiSquaredMeasure (n : ℝ)).real (Set.Ioo (t - δ) (t + δ)) by
        rw [hpre, measureReal_def, measureReal_def, ← hsum_law.map_eq,
          Measure.map_apply_of_aemeasurable hsum_law.aemeasurable measurableSet_Ioo]]
      exact chiSquaredMeasure_Ioo_lt_of_four_le hn4 hε t
    · let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1
      let E : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
        {p | |p.1 ⬝ᵥ p.2 - t| < ε * Real.sqrt (n : ℝ)}
      have hE_meas : MeasurableSet E := by
        have hdot : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 ⬝ᵥ p.2) := by
          simp only [dotProduct]
          exact Finset.measurable_sum Finset.univ fun i _ ↦
            ((measurable_pi_apply i).comp measurable_fst).mul
              ((measurable_pi_apply i).comp measurable_snd)
        exact measurableSet_lt (continuous_abs.measurable.comp (hdot.sub measurable_const))
          measurable_const
      have hjoint : P.map (fun ω ↦ (x ω, y ω)) = μ.prod μ := by
        rw [hind.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable, hx.map_eq, hy.map_eq]
      have hpre_eq : P.real {ω | |x ω ⬝ᵥ y ω - t| < ε * Real.sqrt (n : ℝ)} =
          (μ.prod μ).real E := by
        rw [measureReal_def, measureReal_def, ← hjoint,
          Measure.map_apply_of_aemeasurable (hx.aemeasurable.prodMk hy.aemeasurable) hE_meas]
        rfl
      rw [hpre_eq, measureReal_def]
      let good : Set (Fin n → ℝ) := {v | (9 / 10 : ℝ) * (n : ℝ) < ∑ i : Fin n, v i ^ 2}
      have hsum_meas : Measurable (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i ^ 2) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
      have hgood_meas : MeasurableSet good := measurableSet_lt measurable_const hsum_meas
      have hprod_eq : (μ.prod μ) E = ∫⁻ v, μ ((fun u ↦ (u, v)) ⁻¹' E) ∂μ :=
        Measure.prod_apply_symm hE_meas
      have hpt (v : Fin n → ℝ) :
          μ ((fun u ↦ (u, v)) ⁻¹' E) ≤
            (if v ∈ good then ENNReal.ofReal ((7 / 8 : ℝ) * ε) else 1) := by
        by_cases hv : v ∈ good
        · simp only [hv, ↓reduceIte]
          have h78 := gaussian_Ioo_le_seven_eighths hn_pos v hv hε t
          rw [measureReal_def] at h78
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal h78
        · simp only [hv, ↓reduceIte]
          exact prob_le_one
      have hint_le : ∫⁻ v, μ ((fun u ↦ (u, v)) ⁻¹' E) ∂μ ≤
          ENNReal.ofReal ((7 / 8 : ℝ) * ε) + μ goodᶜ := by
        calc ∫⁻ v, μ ((fun u ↦ (u, v)) ⁻¹' E) ∂μ
            ≤ ∫⁻ v, (if v ∈ good then ENNReal.ofReal ((7 / 8 : ℝ) * ε) else 1) ∂μ :=
              lintegral_mono hpt
          _ ≤ ∫⁻ v, (ENNReal.ofReal ((7 / 8 : ℝ) * ε) +
                goodᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) v) ∂μ := by
              refine lintegral_mono fun v ↦ ?_
              by_cases hv : v ∈ good
              · simp [hv]
              · simp [hv, Set.mem_compl_iff]
          _ = ENNReal.ofReal ((7 / 8 : ℝ) * ε) + μ goodᶜ := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                lintegral_indicator hgood_meas.compl, setLIntegral_const, one_mul]
      have hbad_lt : (μ goodᶜ).toReal < (1 / 8 : ℝ) * ε := by
        have hcomp_eq :
            goodᶜ = {v : Fin n → ℝ | ∑ i : Fin n, v i ^ 2 ≤ (9 / 10 : ℝ) * (n : ℝ)} := by
          ext v; simp [good]
        rw [hcomp_eq, ← measureReal_def]
        exact pi_gaussianReal_sum_sq_le_nine_tenths_lt hn_pos hε hε1 hn
      have hfin : ENNReal.ofReal ((7 / 8 : ℝ) * ε) + μ goodᶜ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top μ _⟩
      have hreal_le := ENNReal.toReal_mono hfin (hprod_eq ▸ hint_le)
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top μ _),
        ENNReal.toReal_ofReal (by positivity)] at hreal_le
      linarith

/-- **Gaussian inner-product anti-concentration**:
there exists a universal constant `c > 0` (`c = 4000`) such that if `x, y` have i.i.d. `𝒩(0, 1)`
entries and either `x = y` or `x` and `y` are independent, then
`P.real {ω | |x ω ⬝ᵥ y ω - t| < ε √n} < ε` whenever `n > c / ε ^ 2`. -/
theorem lem_gaussian_inner_prod :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
        {x y : Ω → Fin n → ℝ},
        HasLaw x (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) P →
        HasLaw y (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) P →
        (x = y ∨ IndepFun x y P) →
        ∀ {ε : ℝ}, 0 < ε → c / ε ^ 2 < (n : ℝ) → ∀ t : ℝ,
          P.real {ω | |x ω ⬝ᵥ y ω - t| < ε * Real.sqrt (n : ℝ)} < ε :=
  ⟨4000, by norm_num, fun {Ω} _ {P} {n} {x y} hx hy hxy {ε} hε hn t ↦
    lem_gaussian_inner_prod_explicit hx hy hxy hε hn t⟩

/-- Entrywise anti-concentration for a square standard Wishart matrix `G * Gᵀ` where
`G ~ stdGaussianMatrix r r`: for `4000 / ε ^ 2 < r`, every entry `(G * Gᵀ) i j` falls in any
open interval `(t - ε √r, t + ε √r)` with probability strictly less than `ε`. -/
theorem prob_wishart_entry_abs_sub_lt {r : ℕ} {ε : ℝ} (hε : 0 < ε) (hr : 4000 / ε ^ 2 < (r : ℝ))
    (i j : Fin r) (t : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix r r).real
        {G : Matrix (Fin r) (Fin r) ℝ |
          |(G * Gᵀ) i j - t| < ε * Real.sqrt (r : ℝ)} < ε := by
  let μ_mat : Measure (Fin r × Fin r → ℝ) :=
    Measure.pi fun _ : Fin r × Fin r ↦ gaussianReal (0 : ℝ) 1
  have hmp_entry := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix r r
  let row : Fin r → (Fin r × Fin r → ℝ) → Fin r → ℝ := fun a M k ↦ M (a, k)
  have hrow_meas (a : Fin r) : Measurable (row a) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (a, k)
  have hrow_law (a : Fin r) :
      HasLaw (row a) (Measure.pi fun _ : Fin r ↦ gaussianReal (0 : ℝ) 1) μ_mat := by
    refine ⟨(hrow_meas a).aemeasurable, ?_⟩
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply (hrow_meas a) (MeasurableSet.univ_pi hs)]
    have hpre : row a ⁻¹' Set.univ.pi s =
        Set.univ.pi fun p : Fin r × Fin r ↦ if p.1 = a then s p.2 else Set.univ := by
      ext M
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, row]
      constructor
      · intro h p; split_ifs with hp
        · rw [show p = (a, p.2) from Prod.ext hp rfl]; exact h p.2
        · trivial
      · intro h k; simpa using h (a, k)
    rw [hpre, Measure.pi_pi]
    have hsplit : (∏ p : Fin r × Fin r,
          (gaussianReal (0 : ℝ) 1) (if p.1 = a then s p.2 else Set.univ)) =
        ∏ a' : Fin r, ∏ k : Fin r,
          (gaussianReal (0 : ℝ) 1) (if a' = a then s k else Set.univ) :=
      Fintype.prod_prod_type _
    rw [hsplit, Finset.prod_eq_single a]
    · simp
    · intro a' _ ha'
      simp [ha']
    · intro hm; exact absurd (Finset.mem_univ a) hm
  have hrow_rel : row i = row j ∨ IndepFun (row i) (row j) μ_mat := by
    by_cases hij : i = j
    · left; subst hij; rfl
    · right
      let S : Finset (Fin r × Fin r) := Finset.univ.image (fun k : Fin r ↦ (i, k))
      let T : Finset (Fin r × Fin r) := Finset.univ.image (fun k : Fin r ↦ (j, k))
      have hST : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro p hpS hpT
        rcases Finset.mem_image.mp hpS with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp hpT with ⟨k₂, _, hk⟩
        exact hij (Prod.ext_iff.mp hk).1.symm
      have hind := iIndepFun.indepFun_finset S T hST
        (iIndepFun_pi (μ := fun _ : Fin r × Fin r ↦ gaussianReal (0 : ℝ) 1)
          (X := fun (_ : Fin r × Fin r) ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id))
        (fun p ↦ measurable_pi_apply p)
      let fS : (↥S → ℝ) → Fin r → ℝ :=
        fun g k ↦ g ⟨(i, k), Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
      let fT : (↥T → ℝ) → Fin r → ℝ :=
        fun g k ↦ g ⟨(j, k), Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
      have hfS_meas : Measurable fS := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
      have hfT_meas : Measurable fT := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
      exact hind.comp hfS_meas hfT_meas
  have hlt := lem_gaussian_inner_prod_explicit (hrow_law i) (hrow_law j) hrow_rel hε hr t
  refine lt_of_le_of_lt (le_of_eq ?_) hlt
  let target : Set (Fin r × Fin r → ℝ) :=
    {M : Fin r × Fin r → ℝ | |row i M ⬝ᵥ row j M - t| < ε * Real.sqrt (r : ℝ)}
  have hset_eq :
      {G : Matrix (Fin r) (Fin r) ℝ | |(G * Gᵀ) i j - t| < ε * Real.sqrt (r : ℝ)} =
        (fun G : Matrix (Fin r) (Fin r) ℝ ↦ fun p : Fin r × Fin r ↦ G p.1 p.2) ⁻¹' target := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, row, target]
  have hmeas_set : MeasurableSet target := by
    have hdot : Measurable (fun M : Fin r × Fin r → ℝ ↦ row i M ⬝ᵥ row j M) := by
      simp only [dotProduct, row]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_pi_apply (i, k)).mul (measurable_pi_apply (j, k))
    exact measurableSet_lt (continuous_abs.measurable.comp (hdot.sub measurable_const))
      measurable_const
  rw [hset_eq, measureReal_def, measureReal_def]
  congr 1
  exact hmp_entry.measure_preimage hmeas_set.nullMeasurableSet

end MainLemmas

end Papers.arxiv_2507_19290

end
