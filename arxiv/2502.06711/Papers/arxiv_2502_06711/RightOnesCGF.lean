module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, "Operator
   $\ell^\infty \to \ell^\infty$ norm of products of random matrices", arXiv:2502.06711v2,
   https://arxiv.org/abs/2502.06711v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2502_06711.RightOnesTruncation

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2502_06711.ProductSplitting

/-!
# Cumulant Generating Function Expansion and Row MGF Approximation

This module establishes the bounded moment and variance properties of the centered truncated
entries `barB`, the quadratic Taylor expansion `psiB_approx` of the cumulant generating function
`psiB`, product-expectation factorization for bounded independent families, and the uniform
log-MGF approximation `exists_N_row_mgf_cgf_approx` for weighted row sums used in Steps 2--4 of
`\label{p.A1}`.

All results are proved in Lean under standard Lean axioms.

## Main declarations

* `barB_props`: integrability, uniform bound `|barB| ≤ 2 * n^{1/4}`, zero mean, variance
  proximity to `1`, and third absolute moment bound for centered truncated entries `barB`.
* `psiB`, `psiB_def`: truncated cumulant generating function
  `log (∫ ω, exp (θ * barB μ B n 0 0 ω) ∂μ)`.
* `psiB_approx`: quadratic expansion `|psiB μ B n θ - θ^2 / 2| ≤ ...`.
* `integral_prod_of_iIndepFun_bdd`: expectation factorization for finite products of bounded
  nonnegative mutually independent random variables.
* `exists_N_row_mgf_cgf_approx`: uniform row-sum exponential integrability, CGF factorization, and
  quadratic approximation along `m ≤ C * n`.

## Source correspondence

Formalizes Step 2 (and exponential factorization in Steps 3--4) of `\label{p.A1}` in
`\label{s.P1}` of Jean-Christophe Mourrat, *Operator $\ell^\infty \to \ell^\infty$ norm of
products of random matrices* (`arXiv:2502.06711`), `matrix_norms.tex`
lines 1542--1595.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2502_06711

/-! ### 1. Truncated Entry Properties and CGF Expansion -/

section TruncationCGF

/-- Moment, integrability, centering, and variance bounds for the centered truncated entry
`barB μ B n 0 0`. -/
lemma barB_props {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℕ → ℕ → Ω → ℝ}
    (hmean : ∫ ω, B 0 0 ω ∂μ = 0)
    (hvar : ∫ ω, (B 0 0 ω) ^ 2 ∂μ = 1) (hmom4 : MemLp (B 0 0) 4 μ)
    {n : ℕ} (hn : 1 ≤ n) :
    let Y := barB μ B n 0 0
    let M₄ := ∫ ω, (B 0 0 ω) ^ 4 ∂μ
    AEMeasurable Y μ ∧
      (∀ ω, |Y ω| ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4)) ∧
      (∀ θ : ℝ, Integrable (fun ω ↦ Real.exp (θ * Y ω)) μ) ∧
      Integrable Y μ ∧
      Integrable (fun ω ↦ (Y ω) ^ 2) μ ∧
      Integrable (fun ω ↦ |Y ω| ^ 3) μ ∧
      ∫ ω, Y ω ∂μ = 0 ∧
      0 ≤ 1 - ∫ ω, (Y ω) ^ 2 ∂μ ∧
      1 - ∫ ω, (Y ω) ^ 2 ∂μ ≤ 2 * M₄ / (n : ℝ) ^ ((1 : ℝ) / 2) ∧
      ∫ ω, |Y ω| ^ 3 ∂μ ≤ 8 * (1 + M₄) := by
  intro Y M₄
  obtain ⟨hB1, hB2, _, hB4⟩ := integrable_pow_of_memLp_four hmom4
  set c : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hn_pos _
  have hc_sq : c ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 2) := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have htr_ae : AEMeasurable (truncB B n 0 0) μ := by
    have heq : truncB B n 0 0 = fun ω ↦ truncFn c (B 0 0 ω) :=
      funext fun ω ↦ truncB_def B n 0 0 ω
    rw [heq]
    exact (measurable_truncFn c).comp_aemeasurable hmom4.aemeasurable
  have hY_ae : AEMeasurable Y μ := by
    have heq : Y = fun ω ↦ truncB B n 0 0 ω - ∫ ω', truncB B n 0 0 ω' ∂μ :=
      funext fun ω ↦ barB_def μ B n 0 0 ω
    rw [heq]
    exact htr_ae.sub aemeasurable_const
  have htr_bdd : ∀ ω, |truncB B n 0 0 ω| ≤ c := fun ω ↦ by
    rw [truncB_def]
    exact abs_truncFn_le hc_pos.le _
  have htr_int : Integrable (truncB B n 0 0) μ :=
    Integrable.of_mem_Icc (-c) c htr_ae (ae_of_all _ fun ω ↦ abs_le.mp (htr_bdd ω))
  have hY_bdd : ∀ ω, |Y ω| ≤ 2 * c := abs_barB_le hmom4.aemeasurable n 0 0
  have hY_exp_int : ∀ θ : ℝ, Integrable (fun ω ↦ Real.exp (θ * Y ω)) μ := fun θ ↦
    integrable_exp_mul_of_mem_Icc hY_ae (ae_of_all _ fun ω ↦ abs_le.mp (hY_bdd ω))
  have hY1_int : Integrable Y μ :=
    Integrable.of_mem_Icc (-(2 * c)) (2 * c) hY_ae (ae_of_all _ fun ω ↦ abs_le.mp (hY_bdd ω))
  have hY2_int : Integrable (fun ω ↦ (Y ω) ^ 2) μ :=
    Integrable.of_mem_Icc 0 ((2 * c) ^ 2) (hY_ae.pow_const 2) (ae_of_all _ fun ω ↦
      ⟨sq_nonneg _, by
        calc (Y ω) ^ 2 = |Y ω| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * c) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hY_bdd ω) 2⟩)
  have hY3_int : Integrable (fun ω ↦ |Y ω| ^ 3) μ :=
    Integrable.of_mem_Icc 0 ((2 * c) ^ 3) (hY_ae.norm.pow_const 3) (ae_of_all _ fun ω ↦
      ⟨by positivity, pow_le_pow_left₀ (abs_nonneg _) (hY_bdd ω) 3⟩)
  have hY_mean : ∫ ω, Y ω ∂μ = 0 := by
    have heq : Y = fun ω ↦ truncB B n 0 0 ω - ∫ ω', truncB B n 0 0 ω' ∂μ :=
      funext fun ω ↦ barB_def μ B n 0 0 ω
    rw [heq, integral_sub htr_int (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have htr2_int : Integrable (fun ω ↦ (truncB B n 0 0 ω) ^ 2) μ :=
    Integrable.of_mem_Icc 0 (c ^ 2) (htr_ae.pow_const 2) (ae_of_all _ fun ω ↦
      ⟨sq_nonneg _, by
        calc (truncB B n 0 0 ω) ^ 2 = |truncB B n 0 0 ω| ^ 2 := (sq_abs _).symm
          _ ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (htr_bdd ω) 2⟩)
  have htl2_int : Integrable (fun ω ↦ (tailB B n 0 0 ω) ^ 2) μ := by
    have heq : (fun ω ↦ (tailB B n 0 0 ω) ^ 2) =
        fun ω ↦ (B 0 0 ω) ^ 2 - (truncB B n 0 0 ω) ^ 2 := by
      ext ω
      rw [truncB_def, tailB_def]
      linarith [sq_eq_sq_truncFn_add_sq_tailFn c (B 0 0 ω)]
    exact heq ▸ hB2.sub htr2_int
  have htl1_int : Integrable (tailB B n 0 0) μ := by
    have heq : tailB B n 0 0 = fun ω ↦ B 0 0 ω - truncB B n 0 0 ω :=
      funext fun ω ↦ by rw [tailB_def, truncB_def, tailFn_def]
    exact heq ▸ hB1.sub htr_int
  have hsum_sq : ∫ ω, (truncB B n 0 0 ω) ^ 2 ∂μ + ∫ ω, (tailB B n 0 0 ω) ^ 2 ∂μ = 1 := by
    rw [← integral_add htr2_int htl2_int]
    have heq : (fun ω ↦ (truncB B n 0 0 ω) ^ 2 + (tailB B n 0 0 ω) ^ 2) =
        fun ω ↦ (B 0 0 ω) ^ 2 := funext fun ω ↦ by
      rw [truncB_def, tailB_def]
      exact (sq_eq_sq_truncFn_add_sq_tailFn c (B 0 0 ω)).symm
    rw [heq, hvar]
  have hY2_eq : ∫ ω, (Y ω) ^ 2 ∂μ =
      ∫ ω, (truncB B n 0 0 ω) ^ 2 ∂μ - (∫ ω, truncB B n 0 0 ω ∂μ) ^ 2 := by
    set μ₀ := ∫ ω', truncB B n 0 0 ω' ∂μ
    have hexp : (fun ω ↦ (Y ω) ^ 2) =
        fun ω ↦ ((truncB B n 0 0 ω) ^ 2 - (2 * μ₀) * truncB B n 0 0 ω) + μ₀ ^ 2 := by
      ext ω; dsimp only [Y]; rw [barB_def]; dsimp only [μ₀]; ring
    have htr_mul_int : Integrable (fun ω ↦ (2 * μ₀) * truncB B n 0 0 ω) μ :=
      htr_int.const_mul (2 * μ₀)
    have htr_sub_int : Integrable
        (fun ω ↦ (truncB B n 0 0 ω) ^ 2 - (2 * μ₀) * truncB B n 0 0 ω) μ :=
      htr2_int.sub htr_mul_int
    rw [hexp, integral_add htr_sub_int (integrable_const _),
      integral_sub htr2_int htr_mul_int, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  have h1_sub_eq : 1 - ∫ ω, (Y ω) ^ 2 ∂μ =
      ∫ ω, (tailB B n 0 0 ω) ^ 2 ∂μ + (∫ ω, truncB B n 0 0 ω ∂μ) ^ 2 := by
    linarith
  have h1_sub_nn : 0 ≤ 1 - ∫ ω, (Y ω) ^ 2 ∂μ := by
    rw [h1_sub_eq]
    exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  have htl2_le : ∫ ω, (tailB B n 0 0 ω) ^ 2 ∂μ ≤ M₄ / (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 := integral_mono htl2_int (hB4.div_const (c ^ 2)) fun ω ↦ by
      rw [tailB_def]; exact tailFn_sq_le_div hc_pos (B 0 0 ω)
    rwa [integral_div, hc_sq] at h1
  have htr_mean_sq : (∫ ω, truncB B n 0 0 ω ∂μ) ^ 2 ≤ M₄ / (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hmean_B : ∫ ω, B 0 0 ω ∂μ =
        ∫ ω, truncB B n 0 0 ω ∂μ + ∫ ω, tailB B n 0 0 ω ∂μ := by
      rw [← integral_add htr_int htl1_int]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ (truncB_add_tailB B n 0 0 ω).symm)
    have hneg : ∫ ω, truncB B n 0 0 ω ∂μ = -∫ ω, tailB B n 0 0 ω ∂μ := by linarith
    have habs : |∫ ω, tailB B n 0 0 ω ∂μ| ≤ ∫ ω, |tailB B n 0 0 ω| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (tailB B n 0 0)
    have hjen := rpow_integral_le_integral_rpow (μ := μ) (p := 2) (by norm_num)
      (ae_of_all _ fun ω ↦ abs_nonneg (tailB B n 0 0 ω)) htl1_int.abs
      (htl2_int.congr (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.rpow_two, sq_abs]))
    calc (∫ ω, truncB B n 0 0 ω ∂μ) ^ 2
        = |∫ ω, tailB B n 0 0 ω ∂μ| ^ 2 := by rw [hneg, neg_sq, sq_abs]
      _ ≤ (∫ ω, |tailB B n 0 0 ω| ∂μ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (∫ ω, |tailB B n 0 0 ω| ∂μ) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ ≤ ∫ ω, |tailB B n 0 0 ω| ^ (2 : ℝ) ∂μ := hjen
      _ = ∫ ω, (tailB B n 0 0 ω) ^ 2 ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
      _ ≤ M₄ / (n : ℝ) ^ ((1 : ℝ) / 2) := htl2_le
  have h1_sub_le : 1 - ∫ ω, (Y ω) ^ 2 ∂μ ≤ 2 * M₄ / (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hdiv : M₄ / (n : ℝ) ^ ((1 : ℝ) / 2) + M₄ / (n : ℝ) ^ ((1 : ℝ) / 2) =
        2 * M₄ / (n : ℝ) ^ ((1 : ℝ) / 2) := by ring
    linarith
  have htr3_int : Integrable (fun ω ↦ |truncB B n 0 0 ω| ^ 3) μ :=
    Integrable.of_mem_Icc 0 (c ^ 3) (htr_ae.norm.pow_const 3) (ae_of_all _ fun ω ↦
      ⟨by positivity, pow_le_pow_left₀ (abs_nonneg _) (htr_bdd ω) 3⟩)
  have htr3_le : ∫ ω, |truncB B n 0 0 ω| ^ 3 ∂μ ≤ 1 + M₄ := by
    have hdom : Integrable (fun ω ↦ 1 + (B 0 0 ω) ^ 4) μ := (integrable_const 1).add hB4
    have h1 := integral_mono htr3_int hdom fun ω ↦ by
      rw [truncB_def]
      calc |truncFn c (B 0 0 ω)| ^ 3
          ≤ |B 0 0 ω| ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_truncFn_le_abs c (B 0 0 ω)) 3
        _ ≤ 1 + (B 0 0 ω) ^ 4 := abs_cube_le_one_add_fourth (B 0 0 ω)
    rw [integral_add (integrable_const 1) hB4, integral_const, probReal_univ, one_smul] at h1
    exact h1
  have hY3_le : ∫ ω, |Y ω| ^ 3 ∂μ ≤ 8 * (1 + M₄) := by
    set μ₀ := ∫ ω', truncB B n 0 0 ω' ∂μ
    have hdom : Integrable (fun ω ↦ 4 * (|truncB B n 0 0 ω| ^ 3 + |μ₀| ^ 3)) μ :=
      (htr3_int.add (integrable_const _)).const_mul 4
    have h1 := integral_mono hY3_int hdom fun ω ↦ by
      have habs : |Y ω| ≤ |truncB B n 0 0 ω| + |μ₀| := by
        dsimp only [Y]; rw [barB_def]; exact abs_sub _ _
      have hcube : (|truncB B n 0 0 ω| + |μ₀|) ^ 3 ≤
          4 * (|truncB B n 0 0 ω| ^ 3 + |μ₀| ^ 3) := by
        have hu : 0 ≤ |truncB B n 0 0 ω| := abs_nonneg _
        have hv : 0 ≤ |μ₀| := abs_nonneg _
        nlinarith [mul_nonneg (add_nonneg hu hv) (sq_nonneg (|truncB B n 0 0 ω| - |μ₀|))]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 3).trans hcube
    rw [integral_const_mul, integral_add htr3_int (integrable_const _), integral_const,
      probReal_univ, one_smul] at h1
    have hμ0_cube_le : |μ₀| ^ 3 ≤ ∫ ω, |truncB B n 0 0 ω| ^ 3 ∂μ := by
      have habs : |μ₀| ≤ ∫ ω, |truncB B n 0 0 ω| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (truncB B n 0 0)
      have hjen := rpow_integral_le_integral_rpow (μ := μ) (p := 3) (by norm_num)
        (ae_of_all _ fun ω ↦ abs_nonneg (truncB B n 0 0 ω)) htr_int.abs
        (htr3_int.congr (ae_of_all _ fun ω ↦ by
          dsimp only
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]))
      calc |μ₀| ^ 3
          ≤ (∫ ω, |truncB B n 0 0 ω| ∂μ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) habs 3
        _ = (∫ ω, |truncB B n 0 0 ω| ∂μ) ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ ∫ ω, |truncB B n 0 0 ω| ^ (3 : ℝ) ∂μ := hjen
        _ = ∫ ω, |truncB B n 0 0 ω| ^ 3 ∂μ :=
            integral_congr_ae (ae_of_all _ fun ω ↦ by
              dsimp only
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
    linarith
  exact ⟨hY_ae, hY_bdd, hY_exp_int, hY1_int, hY2_int, hY3_int, hY_mean,
    h1_sub_nn, h1_sub_le, hY3_le⟩

/-- Truncated cumulant generating function `log (∫ ω, exp (θ * barB μ B n 0 0 ω) ∂μ)`. -/
def psiB {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℕ → ℕ → Ω → ℝ)
    (n : ℕ) (θ : ℝ) : ℝ :=
  Real.log (∫ ω, Real.exp (θ * barB μ B n 0 0 ω) ∂μ)

theorem psiB_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℕ → ℕ → Ω → ℝ)
    (n : ℕ) (θ : ℝ) :
    psiB μ B n θ = Real.log (∫ ω, Real.exp (θ * barB μ B n 0 0 ω) ∂μ) := by
  rfl

/-- Quantitative quadratic approximation for the truncated cumulant generating function `psiB`. -/
lemma psiB_approx {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℕ → ℕ → Ω → ℝ}
    (hmean : ∫ ω, B 0 0 ω ∂μ = 0)
    (hvar : ∫ ω, (B 0 0 ω) ^ 2 ∂μ = 1) (hmom4 : MemLp (B 0 0) 4 μ)
    {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ₁ : |θ| * (2 * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤ 1)
    (hθ₂ : 16 * (1 + ∫ ω, (B 0 0 ω) ^ 4 ∂μ) * |θ| ≤ 1) :
    let M₄ := ∫ ω, (B 0 0 ω) ^ 4 ∂μ
    ∫ ω, Real.exp (θ * barB μ B n 0 0 ω) ∂μ = Real.exp (psiB μ B n θ) ∧
      |psiB μ B n θ - θ ^ 2 / 2| ≤
        M₄ * θ ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 2) + (9 + 8 * M₄) * |θ| ^ 3 := by
  intro M₄
  obtain ⟨_, hY_bdd, hY_exp_int, hY1_int, hY2_int, hY3_int, hY_mean,
    h1_sub_nn, h1_sub_le, hY3_le⟩ := barB_props hmean hvar hmom4 hn
  set Y := barB μ B n 0 0
  set σ2 : ℝ := ∫ ω, (Y ω) ^ 2 ∂μ
  have hσ2_nn : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hc_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have h2θ_le : 2 * |θ| ≤ 1 := by
    calc 2 * |θ| = |θ| * (2 * 1) := by ring
      _ ≤ |θ| * (2 * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg θ)
      _ ≤ 1 := hθ₁
  let Q : Ω → ℝ := fun ω ↦ (1 + θ * Y ω) + (θ ^ 2 / 2) * (Y ω) ^ 2
  have hY1_mul : Integrable (fun ω ↦ θ * Y ω) μ := hY1_int.const_mul θ
  have h1_add_int : Integrable (fun ω ↦ 1 + θ * Y ω) μ := (integrable_const 1).add hY1_mul
  have hY2_mul : Integrable (fun ω ↦ (θ ^ 2 / 2) * (Y ω) ^ 2) μ := hY2_int.const_mul (θ ^ 2 / 2)
  have hQ_int : Integrable Q μ := h1_add_int.add hY2_mul
  have hQ_mean : ∫ ω, Q ω ∂μ = 1 + θ ^ 2 * σ2 / 2 := by
    dsimp only [Q]
    rw [integral_add h1_add_int hY2_mul, integral_add (integrable_const 1) hY1_mul,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hY_mean]
    dsimp only [σ2]
    ring
  let u : ℝ := (∫ ω, Real.exp (θ * Y ω) ∂μ) - 1
  let R : ℝ := ∫ ω, (Real.exp (θ * Y ω) - Q ω) ∂μ
  have hu_eq : u = θ ^ 2 * σ2 / 2 + R := by
    have hR_eq : R = (∫ ω, Real.exp (θ * Y ω) ∂μ) - ∫ ω, Q ω ∂μ :=
      integral_sub (hY_exp_int θ) hQ_int
    rw [hQ_mean] at hR_eq
    dsimp only [u]
    linarith
  have hR_le : |R| ≤ 8 * (1 + M₄) * |θ| ^ 3 := by
    have hpt : ∀ ω, |Real.exp (θ * Y ω) - Q ω| ≤ |θ| ^ 3 * |Y ω| ^ 3 := fun ω ↦ by
      have hx : |θ * Y ω| ≤ 1 := by
        calc |θ * Y ω| = |θ| * |Y ω| := abs_mul θ (Y ω)
          _ ≤ |θ| * (2 * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left (hY_bdd ω) (abs_nonneg θ)
          _ ≤ 1 := hθ₁
      have hb := abs_exp_sub_quad_le hx
      have hQ_eq : 1 + θ * Y ω + (θ * Y ω) ^ 2 / 2 = Q ω := by dsimp only [Q]; ring
      have hpow : |θ * Y ω| ^ 3 = |θ| ^ 3 * |Y ω| ^ 3 := by rw [abs_mul, mul_pow]
      rwa [hQ_eq, hpow] at hb
    calc |R|
        ≤ ∫ ω, ‖Real.exp (θ * Y ω) - Q ω‖ ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ Real.exp (θ * Y ω) - Q ω)
      _ ≤ ∫ ω, |θ| ^ 3 * |Y ω| ^ 3 ∂μ :=
          integral_mono ((hY_exp_int θ).sub hQ_int).norm (hY3_int.const_mul _) fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hpt ω
      _ = |θ| ^ 3 * ∫ ω, |Y ω| ^ 3 ∂μ := integral_const_mul _ _
      _ ≤ |θ| ^ 3 * (8 * (1 + M₄)) :=
          mul_le_mul_of_nonneg_left hY3_le (pow_nonneg (abs_nonneg θ) 3)
      _ = 8 * (1 + M₄) * |θ| ^ 3 := by ring
  have hR_le_half_sq : 8 * (1 + M₄) * |θ| ^ 3 ≤ θ ^ 2 / 2 := by
    have h1 : 8 * (1 + M₄) * |θ| ≤ 1 / 2 := by linarith
    calc 8 * (1 + M₄) * |θ| ^ 3
        = (8 * (1 + M₄) * |θ|) * |θ| ^ 2 := by ring
      _ = (8 * (1 + M₄) * |θ|) * θ ^ 2 := by rw [sq_abs]
      _ ≤ (1 / 2) * θ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg θ)
      _ = θ ^ 2 / 2 := by ring
  have hu_abs : |u| ≤ θ ^ 2 := by
    rw [hu_eq]
    have h1 : |θ ^ 2 * σ2 / 2| ≤ θ ^ 2 / 2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg θ]
    calc |θ ^ 2 * σ2 / 2 + R| ≤ |θ ^ 2 * σ2 / 2| + |R| := abs_add_le _ _
      _ ≤ θ ^ 2 / 2 + 8 * (1 + M₄) * |θ| ^ 3 := add_le_add h1 hR_le
      _ ≤ θ ^ 2 / 2 + θ ^ 2 / 2 := add_le_add le_rfl hR_le_half_sq
      _ = θ ^ 2 := by ring
  have hθ2_le_quarter : θ ^ 2 ≤ 1 / 4 := by
    calc θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg θ) (by linarith) 2
      _ = 1 / 4 := by norm_num
  have hu_ge : -(1 / 2 : ℝ) ≤ u := by
    have := neg_abs_le u
    linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have h1u_eq : 1 + u = ∫ ω, Real.exp (θ * Y ω) ∂μ := by dsimp only [u]; ring
  constructor
  · rw [psiB_def, ← h1u_eq, Real.exp_log h1u_pos]
  · have hlog_u : |Real.log (1 + u) - u| ≤ |θ| ^ 3 := by
      have h1 := abs_log_one_add_sub_le hu_ge
      have hu2 : u ^ 2 ≤ θ ^ 4 := by
        calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
          _ ≤ (θ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
          _ = θ ^ 4 := by ring
      have h2θ4 : 2 * θ ^ 4 ≤ |θ| ^ 3 := by
        have hθ4_abs : θ ^ 4 = |θ| ^ 4 := by
          calc θ ^ 4 = (θ ^ 2) ^ 2 := by ring
            _ = (|θ| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |θ| ^ 4 := by ring
        calc 2 * θ ^ 4 = (2 * |θ|) * |θ| ^ 3 := by rw [hθ4_abs]; ring
          _ ≤ 1 * |θ| ^ 3 := mul_le_mul_of_nonneg_right h2θ_le (pow_nonneg (abs_nonneg θ) 3)
          _ = |θ| ^ 3 := one_mul _
      linarith
    have hu_diff : |u - θ ^ 2 / 2| ≤
        8 * (1 + M₄) * |θ| ^ 3 + M₄ * θ ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have heq : u - θ ^ 2 / 2 = R - (θ ^ 2 / 2) * (1 - σ2) := by rw [hu_eq]; ring
      have hvar_term : |(θ ^ 2 / 2) * (1 - σ2)| ≤ M₄ * θ ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) h1_sub_nn)]
        calc (θ ^ 2 / 2) * (1 - σ2)
            ≤ (θ ^ 2 / 2) * (2 * M₄ / (n : ℝ) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left h1_sub_le (by positivity)
          _ = M₄ * θ ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 2) := by ring
      rw [heq]
      exact (abs_sub _ _).trans (add_le_add hR_le hvar_term)
    rw [psiB_def, ← h1u_eq]
    calc |Real.log (1 + u) - θ ^ 2 / 2|
        = |(Real.log (1 + u) - u) + (u - θ ^ 2 / 2)| := by ring_nf
      _ ≤ |Real.log (1 + u) - u| + |u - θ ^ 2 / 2| := abs_add_le _ _
      _ ≤ |θ| ^ 3 + (8 * (1 + M₄) * |θ| ^ 3 + M₄ * θ ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 2)) :=
          add_le_add hlog_u hu_diff
      _ = M₄ * θ ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 2) + (9 + 8 * M₄) * |θ| ^ 3 := by ring

/-- Expectation factorization for finite products of nonnegative uniformly bounded mutually
independent random variables. -/
lemma integral_prod_of_iIndepFun_bdd {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z μ) (hmeas : ∀ j, AEMeasurable (Z j) μ)
    (hnn : ∀ j ω, 0 ≤ Z j ω) (hbdd : ∀ j, ∃ K : ℝ, ∀ ω, Z j ω ≤ K) (s : Finset ι) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ ω, (∏ j ∈ s, Z j ω) ≤ K) ∧
      Integrable (fun ω ↦ ∏ j ∈ s, Z j ω) μ ∧
      ∫ ω, (∏ j ∈ s, Z j ω) ∂μ = ∏ j ∈ s, ∫ ω, Z j ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨1, zero_le_one, fun _ ↦ by simp⟩, integrable_const 1, by simp⟩
  | insert j₀ t hj₀ ih =>
    obtain ⟨⟨Kt, hKt_nn, hKt⟩, ht_int, ht_eq⟩ := ih
    obtain ⟨K0, hK0⟩ := hbdd j₀
    let K0' : ℝ := max K0 0
    have hK0'_nn : 0 ≤ K0' := le_max_right K0 0
    have hZ0_le : ∀ ω, Z j₀ ω ≤ K0' := fun ω ↦ (hK0 ω).trans (le_max_left K0 0)
    have hZ0_int : Integrable (Z j₀) μ :=
      Integrable.of_mem_Icc 0 K0' (hmeas j₀) (ae_of_all _ fun ω ↦ ⟨hnn j₀ ω, hZ0_le ω⟩)
    have hprod_le : ∀ ω, (∏ j ∈ insert j₀ t, Z j ω) ≤ K0' * Kt := fun ω ↦ by
      rw [Finset.prod_insert hj₀]
      exact mul_le_mul (hZ0_le ω) (hKt ω) (Finset.prod_nonneg fun j _ ↦ hnn j ω) hK0'_nn
    have hprod_ae : AEMeasurable (fun ω ↦ ∏ j ∈ insert j₀ t, Z j ω) μ :=
      Finset.aemeasurable_fun_prod (insert j₀ t) fun j _ ↦ hmeas j
    have hprod_int : Integrable (fun ω ↦ ∏ j ∈ insert j₀ t, Z j ω) μ :=
      Integrable.of_mem_Icc 0 (K0' * Kt) hprod_ae (ae_of_all _ fun ω ↦
        ⟨Finset.prod_nonneg fun j _ ↦ hnn j ω, hprod_le ω⟩)
    have hbase := hindep.indepFun_finset₀ ({j₀} : Finset ι) t
      (Finset.disjoint_singleton_left.mpr hj₀) hmeas
    have hΦ : Measurable (fun x : ({j₀} : Finset ι) → ℝ ↦
        x ⟨j₀, Finset.mem_singleton_self j₀⟩) :=
      measurable_pi_apply _
    have hΨ : Measurable (fun y : t → ℝ ↦ ∏ k : t, y k) :=
      Finset.measurable_prod Finset.univ fun k _ ↦ measurable_pi_apply k
    have hind_comp := hbase.comp hΦ hΨ
    have hΨ_eq : ((fun y : t → ℝ ↦ ∏ k : t, y k) ∘ fun ω (k : t) ↦ Z k.1 ω) =
        fun ω ↦ ∏ k ∈ t, Z k ω := by
      ext ω
      exact Finset.prod_coe_sort t fun k ↦ Z k ω
    rw [hΨ_eq] at hind_comp
    have hmul_eq : ∫ ω, (∏ j ∈ insert j₀ t, Z j ω) ∂μ =
        (∫ ω, Z j₀ ω ∂μ) * ∫ ω, (∏ j ∈ t, Z j ω) ∂μ := by
      have heq : (fun ω ↦ ∏ j ∈ insert j₀ t, Z j ω) =
          fun ω ↦ Z j₀ ω * ∏ j ∈ t, Z j ω :=
        funext fun ω ↦ Finset.prod_insert hj₀
      rw [heq]
      exact hind_comp.integral_mul_eq_mul_integral hZ0_int.aestronglyMeasurable
        ht_int.aestronglyMeasurable
    refine ⟨⟨K0' * Kt, mul_nonneg hK0'_nn hKt_nn, hprod_le⟩, hprod_int, ?_⟩
    rw [hmul_eq, ht_eq, Finset.prod_insert hj₀]

private lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : α * Real.log x ≤ x ^ α := by
    rw [← Real.log_rpow hx α]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)]
  rwa [le_div_iff₀ hα, mul_comm]

/-- Uniform exponential integrability, product-CGF factorization, and quadratic CGF approximation
for weighted row sums `∑ j, a j * barB μ B n i j ω` when `m ≤ C * n`, `∑ j, (a j)^2 = n`, and
`|a j| ≤ n^{1/20}`. -/
lemma exists_N_row_mgf_cgf_approx {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (Function.uncurry B) μ)
    (hiid : ∀ i j, IdentDistrib (B i j) (B 0 0) μ μ)
    (hmean : ∫ ω, B 0 0 ω ∂μ = 0)
    (hvar : ∫ ω, (B 0 0 ω) ^ 2 ∂μ = 1) (hmom4 : MemLp (B 0 0) 4 μ)
    {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ ⦃m n : ℕ⦄, N ≤ m → N ≤ n → (m : ℝ) ≤ C * (n : ℝ) →
      ∀ (a : Fin n → ℝ), ∑ j : Fin n, (a j) ^ 2 = (n : ℝ) →
        (∀ j : Fin n, |a j| ≤ (n : ℝ) ^ ((1 : ℝ) / 20)) →
        ∀ (i : ℕ) (l : ℝ), |l| ≤ 2 * √(2 * Real.log (m : ℝ) / (n : ℝ)) →
          Integrable (fun ω ↦ Real.exp (l * ∑ j : Fin n, a j * barB μ B n i j.1 ω)) μ ∧
            ∫ ω, Real.exp (l * ∑ j : Fin n, a j * barB μ B n i j.1 ω) ∂μ =
              Real.exp (∑ j : Fin n, psiB μ B n (a j * l)) ∧
            |∑ j : Fin n, psiB μ B n (a j * l) - (n : ℝ) * l ^ 2 / 2| ≤
              τ * Real.log (m : ℝ) := by
  set M₄ : ℝ := ∫ ω, (B 0 0 ω) ^ 4 ∂μ
  have hM₄_nn : 0 ≤ M₄ := integral_nonneg fun _ ↦ by positivity
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let K_cond : ℝ := max 2 (16 * (1 + M₄)) * 4 * √(10 * C' ^ ((1 : ℝ) / 10))
  let K_err : ℝ := 8 * M₄ + (9 + 8 * M₄) * 32 * √(10 * C' ^ ((1 : ℝ) / 10))
  have ht1 : Tendsto (fun n : ℕ ↦ K_cond * (n : ℝ) ^ (-(3 / 20 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 20)).comp
        tendsto_natCast_atTop_atTop).const_mul K_cond
  have ht2 : Tendsto (fun n : ℕ ↦ K_err * (n : ℝ) ^ (-(2 / 5 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul K_err
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp ht1).2 1 zero_lt_one)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp ht2).2 τ hτ)
  refine ⟨max 3 (max N₁ N₂), le_max_left _ _, fun m n hm hn hmn a ha_sq ha_bdd i l hl ↦ ?_⟩
  have hm3 : 3 ≤ m := (le_max_left 3 _).trans hm
  have hn3 : 3 ≤ n := (le_max_left 3 _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlogm_le : Real.log (m : ℝ) ≤ 10 * C' ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have hm_le_C'n : (m : ℝ) ≤ C' * (n : ℝ) :=
      hmn.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hn_pos.le)
    calc Real.log (m : ℝ)
        ≤ (m : ℝ) ^ ((1 : ℝ) / 10) / ((1 : ℝ) / 10) := log_le_rpow_div hm_pos (by norm_num)
      _ = 10 * (m : ℝ) ^ ((1 : ℝ) / 10) := by ring
      _ ≤ 10 * (C' * (n : ℝ)) ^ ((1 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hm_pos.le hm_le_C'n (by norm_num)) (by norm_num)
      _ = 10 * C' ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) := by
          rw [Real.mul_rpow hC'_pos.le hn_pos.le]; ring
  have hsqrt_logm : √(Real.log (m : ℝ)) ≤
      √(10 * C' ^ ((1 : ℝ) / 10)) * (n : ℝ) ^ ((1 : ℝ) / 20) := by
    calc √(Real.log (m : ℝ))
        ≤ √(10 * C' ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10)) := Real.sqrt_le_sqrt hlogm_le
      _ = √(10 * C' ^ ((1 : ℝ) / 10)) * √((n : ℝ) ^ ((1 : ℝ) / 10)) :=
          Real.sqrt_mul (by positivity) _
      _ = √(10 * C' ^ ((1 : ℝ) / 10)) * (n : ℝ) ^ ((1 : ℝ) / 20) := by
          rw [Real.sqrt_eq_rpow ((n : ℝ) ^ ((1 : ℝ) / 10)), ← Real.rpow_mul hn_pos.le]
          norm_num
  have hl_bound : |l| ≤ 4 * √(Real.log (m : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsqrt2 : √2 ≤ (2 : ℝ) := by
      rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
    have h1 : √(2 * Real.log (m : ℝ) / (n : ℝ)) =
        √2 * √(Real.log (m : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, div_eq_mul_inv,
        Real.sqrt_eq_rpow (n : ℝ), Real.rpow_neg hn_pos.le]
    rw [h1] at hl
    calc |l| ≤ 2 * (√2 * √(Real.log (m : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := hl
      _ ≤ 2 * (2 * √(Real.log (m : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          gcongr
      _ = 4 * √(Real.log (m : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  have hcond_le : max 2 (16 * (1 + M₄)) * (n : ℝ) ^ ((3 : ℝ) / 10) * |l| ≤ 1 := by
    have hn_N1 : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_right 3 _)).trans hn
    have hlt1 := (hN₁ n hn_N1).le
    have hexp : (n : ℝ) ^ ((3 : ℝ) / 10) * ((n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ (-(1 / 2 : ℝ))) =
        (n : ℝ) ^ (-(3 / 20 : ℝ)) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1; norm_num
    calc max 2 (16 * (1 + M₄)) * (n : ℝ) ^ ((3 : ℝ) / 10) * |l|
        ≤ max 2 (16 * (1 + M₄)) * (n : ℝ) ^ ((3 : ℝ) / 10) *
            (4 * √(Real.log (m : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hl_bound (by positivity)
      _ ≤ max 2 (16 * (1 + M₄)) * (n : ℝ) ^ ((3 : ℝ) / 10) *
            (4 * (√(10 * C' ^ ((1 : ℝ) / 10)) * (n : ℝ) ^ ((1 : ℝ) / 20)) *
              (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          gcongr
      _ = K_cond *
            ((n : ℝ) ^ ((3 : ℝ) / 10) * ((n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
          dsimp only [K_cond]; ring
      _ = K_cond * (n : ℝ) ^ (-(3 / 20 : ℝ)) := by rw [hexp]
      _ ≤ 1 := hlt1
  have hψ_each : ∀ j : Fin n,
      ∫ ω, Real.exp ((a j * l) * barB μ B n 0 0 ω) ∂μ = Real.exp (psiB μ B n (a j * l)) ∧
        |psiB μ B n (a j * l) - (a j * l) ^ 2 / 2| ≤
          M₄ * (a j * l) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 2) + (9 + 8 * M₄) * |a j * l| ^ 3 := by
    intro j
    have haj_l : |a j * l| ≤ (n : ℝ) ^ ((1 : ℝ) / 20) * |l| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ha_bdd j) (abs_nonneg l)
    have hpow_mul : (n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 4) =
        (n : ℝ) ^ ((3 : ℝ) / 10) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    refine psiB_approx hmean hvar hmom4 hn1 ?_ ?_
    · calc |a j * l| * (2 * (n : ℝ) ^ ((1 : ℝ) / 4))
          ≤ ((n : ℝ) ^ ((1 : ℝ) / 20) * |l|) * (2 * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right haj_l (by positivity)
        _ = 2 * ((n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 4)) * |l| := by ring
        _ = 2 * (n : ℝ) ^ ((3 : ℝ) / 10) * |l| := by rw [hpow_mul]
        _ ≤ max 2 (16 * (1 + M₄)) * (n : ℝ) ^ ((3 : ℝ) / 10) * |l| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (abs_nonneg l)
        _ ≤ 1 := hcond_le
    · have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / 20) ≤ (n : ℝ) ^ ((3 : ℝ) / 10) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      calc 16 * (1 + M₄) * |a j * l|
          ≤ 16 * (1 + M₄) * ((n : ℝ) ^ ((1 : ℝ) / 20) * |l|) :=
            mul_le_mul_of_nonneg_left haj_l (by positivity)
        _ ≤ 16 * (1 + M₄) * ((n : ℝ) ^ ((3 : ℝ) / 10) * |l|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hrpow_le (abs_nonneg l)) (by positivity)
        _ = (16 * (1 + M₄)) * (n : ℝ) ^ ((3 : ℝ) / 10) * |l| := by ring
        _ ≤ max 2 (16 * (1 + M₄)) * (n : ℝ) ^ ((3 : ℝ) / 10) * |l| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (abs_nonneg l)
        _ ≤ 1 := hcond_le
  set c : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  let μ₀ : ℝ := ∫ ω', truncB B n 0 0 ω' ∂μ
  let g : ℝ → ℝ := fun x ↦ truncFn c x - μ₀
  have hg_meas : Measurable g := (measurable_truncFn c).sub measurable_const
  have hrow_indep : iIndepFun (fun j : Fin n ↦ B i j.1) μ :=
    hindep.precomp (g := fun j : Fin n ↦ (i, j.1)) fun j₁ j₂ h ↦
      Fin.ext (Prod.mk.inj h).2
  let Z : Fin n → Ω → ℝ := fun j ω ↦ Real.exp ((a j * l) * barB μ B n i j.1 ω)
  have hZ_eq : ∀ j : Fin n, Z j = fun ω ↦ Real.exp ((a j * l) * g (B i j.1 ω)) := fun j ↦ by
    ext ω
    dsimp only [Z, g]
    rw [barB_def, truncB_def]
  have hZ_indep : iIndepFun Z μ := by
    have heq : Z = fun j ω ↦ Real.exp ((a j * l) * g (B i j.1 ω)) := funext hZ_eq
    rw [heq]
    exact hrow_indep.comp (fun j x ↦ Real.exp ((a j * l) * g x)) fun j ↦
      Real.continuous_exp.measurable.comp (measurable_const.mul hg_meas)
  have hZ_meas : ∀ j : Fin n, AEMeasurable (Z j) μ := fun j ↦ by
    rw [hZ_eq j]
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul hg_meas)).comp_aemeasurable
      (hiid i j.1).aemeasurable_fst
  have hbar_bdd : ∀ (j : Fin n) ω, |barB μ B n i j.1 ω| ≤ 2 * c :=
    fun j ω ↦ abs_barB_le hmom4.aemeasurable n i j.1 ω
  have hZ_bdd : ∀ j : Fin n, ∃ K : ℝ, ∀ ω, Z j ω ≤ K := fun j ↦
    ⟨Real.exp (|a j * l| * (2 * c)), fun ω ↦ Real.exp_le_exp.mpr <|
      (le_abs_self _).trans <| by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hbar_bdd j ω) (abs_nonneg _)⟩
  obtain ⟨_, hprod_int, hprod_eq⟩ := integral_prod_of_iIndepFun_bdd hZ_indep hZ_meas
    (fun _ _ ↦ Real.exp_nonneg _) hZ_bdd Finset.univ
  have hexp_sum_eq : (fun ω ↦ Real.exp (l * ∑ j : Fin n, a j * barB μ B n i j.1 ω)) =
      fun ω ↦ ∏ j : Fin n, Z j ω := by
    ext ω
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by dsimp only [Z]; ring_nf
  have hZ_mean : ∀ j : Fin n, ∫ ω, Z j ω ∂μ = Real.exp (psiB μ B n (a j * l)) := fun j ↦ by
    have hlhs : Z j = fun ω ↦ Real.exp ((a j * l) * g (B i j.1 ω)) := hZ_eq j
    have hrhs : (fun ω ↦ Real.exp ((a j * l) * barB μ B n 0 0 ω)) =
        fun ω ↦ Real.exp ((a j * l) * g (B 0 0 ω)) := by
      ext ω; dsimp only [g]; rw [barB_def, truncB_def]
    have hid : IdentDistrib (Z j) (fun ω ↦ Real.exp ((a j * l) * barB μ B n 0 0 ω)) μ μ := by
      rw [hlhs, hrhs]
      exact (hiid i j.1).comp (Real.continuous_exp.measurable.comp (measurable_const.mul hg_meas))
    exact hid.integral_eq.trans (hψ_each j).1
  rw [hexp_sum_eq]
  refine ⟨hprod_int, ?_, ?_⟩
  · have hprod_mean : (∏ j : Fin n, ∫ ω, Z j ω ∂μ) =
        ∏ j : Fin n, Real.exp (psiB μ B n (a j * l)) :=
      Finset.prod_congr rfl fun j _ ↦ hZ_mean j
    rw [hprod_eq, hprod_mean, ← Real.exp_sum]
  · have hquad_sum : (∑ j : Fin n, (a j * l) ^ 2 / 2) = (n : ℝ) * l ^ 2 / 2 := by
      have h1 : ∀ j : Fin n, (a j * l) ^ 2 / 2 = (a j) ^ 2 * (l ^ 2 / 2) := fun j ↦ by ring
      simp_rw [h1, ← Finset.sum_mul, ha_sq]
      ring
    have hsum_diff : |∑ j : Fin n, psiB μ B n (a j * l) - (n : ℝ) * l ^ 2 / 2| ≤
        M₄ * (n : ℝ) ^ ((1 : ℝ) / 2) * l ^ 2 +
          (9 + 8 * M₄) * (n : ℝ) ^ ((21 : ℝ) / 20) * |l| ^ 3 := by
      rw [← hquad_sum, ← Finset.sum_sub_distrib]
      have htri := Finset.abs_sum_le_sum_abs
        (fun j : Fin n ↦ psiB μ B n (a j * l) - (a j * l) ^ 2 / 2) Finset.univ
      have hle_sum := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin n) _ ↦ (hψ_each j).2
      rw [Finset.sum_add_distrib] at hle_sum
      have hterm1 : (∑ j : Fin n, M₄ * (a j * l) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 2)) =
          M₄ * (n : ℝ) ^ ((1 : ℝ) / 2) * l ^ 2 := by
        have h1 : ∀ j : Fin n, M₄ * (a j * l) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 2) =
            (a j) ^ 2 * (M₄ * l ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 2)) := fun j ↦ by ring
        simp_rw [h1, ← Finset.sum_mul, ha_sq]
        have hnhalf : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
          have hsq : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (n : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          have hne : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          rw [div_eq_iff hne, ← sq, hsq]
        calc (n : ℝ) * (M₄ * l ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 2))
            = M₄ * ((n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)) * l ^ 2 := by ring
          _ = M₄ * (n : ℝ) ^ ((1 : ℝ) / 2) * l ^ 2 := by rw [hnhalf]
      have hterm2 : (∑ j : Fin n, (9 + 8 * M₄) * |a j * l| ^ 3) ≤
          (9 + 8 * M₄) * (n : ℝ) ^ ((21 : ℝ) / 20) * |l| ^ 3 := by
        have h1 : ∀ j : Fin n, |a j * l| ^ 3 ≤
            (n : ℝ) ^ ((1 : ℝ) / 20) * (a j) ^ 2 * |l| ^ 3 := fun j ↦ by
          calc |a j * l| ^ 3 = |a j| * |a j| ^ 2 * |l| ^ 3 := by rw [abs_mul]; ring
            _ = |a j| * (a j) ^ 2 * |l| ^ 3 := by rw [sq_abs]
            _ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) * (a j) ^ 2 * |l| ^ 3 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (ha_bdd j) (sq_nonneg _))
                  (pow_nonneg (abs_nonneg l) 3)
        have hsum_le : ∑ j : Fin n, (9 + 8 * M₄) * |a j * l| ^ 3 ≤
            ∑ j : Fin n, (9 + 8 * M₄) * ((n : ℝ) ^ ((1 : ℝ) / 20) * (a j) ^ 2 * |l| ^ 3) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h1 j) (by positivity)
        have hpow21 : (n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) = (n : ℝ) ^ ((21 : ℝ) / 20) := by
          rw [← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
        refine hsum_le.trans_eq ?_
        have h2 : ∀ j : Fin n,
            (9 + 8 * M₄) * ((n : ℝ) ^ ((1 : ℝ) / 20) * (a j) ^ 2 * |l| ^ 3) =
              (a j) ^ 2 * ((9 + 8 * M₄) * (n : ℝ) ^ ((1 : ℝ) / 20) * |l| ^ 3) := fun j ↦ by ring
        simp_rw [h2, ← Finset.sum_mul, ha_sq]
        calc (n : ℝ) * ((9 + 8 * M₄) * (n : ℝ) ^ ((1 : ℝ) / 20) * |l| ^ 3)
            = (9 + 8 * M₄) * ((n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ)) * |l| ^ 3 := by ring
          _ = (9 + 8 * M₄) * (n : ℝ) ^ ((21 : ℝ) / 20) * |l| ^ 3 := by rw [hpow21]
      exact htri.trans (hle_sum.trans (by rw [hterm1]; linarith))
    have hl2_le : l ^ 2 ≤ 8 * Real.log (m : ℝ) / (n : ℝ) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg l) hl 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hsq
      calc l ^ 2 ≤ 2 ^ 2 * (2 * Real.log (m : ℝ) / (n : ℝ)) := hsq
        _ = 8 * Real.log (m : ℝ) / (n : ℝ) := by ring
    have hl3_le : |l| ^ 3 ≤
        32 * √(Real.log (m : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * Real.log (m : ℝ) := by
      have hn_inv : ((n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one (n : ℝ)).symm
      have hexp : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 : ℝ)) =
          (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      calc |l| ^ 3 = |l| * l ^ 2 := by rw [← sq_abs]; ring
        _ ≤ (4 * √(Real.log (m : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
              (8 * Real.log (m : ℝ) / (n : ℝ)) :=
            mul_le_mul hl_bound hl2_le (sq_nonneg l) (by positivity)
        _ = 32 * √(Real.log (m : ℝ)) *
              ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ))⁻¹) * Real.log (m : ℝ) := by
            rw [div_eq_mul_inv]; ring
        _ = 32 * √(Real.log (m : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * Real.log (m : ℝ) := by
            rw [hn_inv, hexp]
    have herr1 : M₄ * (n : ℝ) ^ ((1 : ℝ) / 2) * l ^ 2 ≤
        8 * M₄ * (n : ℝ) ^ (-(2 / 5 : ℝ)) * Real.log (m : ℝ) := by
      have hexp1 : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ)) =
          (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      have hrpow_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      calc M₄ * (n : ℝ) ^ ((1 : ℝ) / 2) * l ^ 2
          ≤ M₄ * (n : ℝ) ^ ((1 : ℝ) / 2) * (8 * Real.log (m : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hl2_le (by positivity)
        _ = 8 * M₄ * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ))) * Real.log (m : ℝ) := by
            rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
        _ = 8 * M₄ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (m : ℝ) := by rw [hexp1]
        _ ≤ 8 * M₄ * (n : ℝ) ^ (-(2 / 5 : ℝ)) * Real.log (m : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) hlogm_pos.le
    have herr2 : (9 + 8 * M₄) * (n : ℝ) ^ ((21 : ℝ) / 20) * |l| ^ 3 ≤
        (9 + 8 * M₄) * 32 * √(10 * C' ^ ((1 : ℝ) / 10)) *
          (n : ℝ) ^ (-(2 / 5 : ℝ)) * Real.log (m : ℝ) := by
      have hexp2 : (n : ℝ) ^ ((21 : ℝ) / 20) *
          ((n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ (-(3 / 2 : ℝ))) =
          (n : ℝ) ^ (-(2 / 5 : ℝ)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; norm_num
      calc (9 + 8 * M₄) * (n : ℝ) ^ ((21 : ℝ) / 20) * |l| ^ 3
          ≤ (9 + 8 * M₄) * (n : ℝ) ^ ((21 : ℝ) / 20) *
              (32 * √(Real.log (m : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * Real.log (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hl3_le (by positivity)
        _ ≤ (9 + 8 * M₄) * (n : ℝ) ^ ((21 : ℝ) / 20) *
              (32 * (√(10 * C' ^ ((1 : ℝ) / 10)) * (n : ℝ) ^ ((1 : ℝ) / 20)) *
                (n : ℝ) ^ (-(3 / 2 : ℝ)) * Real.log (m : ℝ)) := by
            gcongr
        _ = (9 + 8 * M₄) * 32 * √(10 * C' ^ ((1 : ℝ) / 10)) *
              ((n : ℝ) ^ ((21 : ℝ) / 20) *
                ((n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ (-(3 / 2 : ℝ)))) *
              Real.log (m : ℝ) := by ring
        _ = (9 + 8 * M₄) * 32 * √(10 * C' ^ ((1 : ℝ) / 10)) *
              (n : ℝ) ^ (-(2 / 5 : ℝ)) * Real.log (m : ℝ) := by rw [hexp2]
    have hn_N2 : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_right 3 _)).trans hn
    have hlt2 := (hN₂ n hn_N2).le
    calc |∑ j : Fin n, psiB μ B n (a j * l) - (n : ℝ) * l ^ 2 / 2|
        ≤ M₄ * (n : ℝ) ^ ((1 : ℝ) / 2) * l ^ 2 +
            (9 + 8 * M₄) * (n : ℝ) ^ ((21 : ℝ) / 20) * |l| ^ 3 := hsum_diff
      _ ≤ (K_err * (n : ℝ) ^ (-(2 / 5 : ℝ))) * Real.log (m : ℝ) := by
          dsimp only [K_err]; linarith
      _ ≤ τ * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_right hlt2 hlogm_pos.le

end TruncationCGF

end Papers.arxiv_2502_06711
