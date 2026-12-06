module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Ye, Josef Dick, Xiaoqun Wang, "A
   median QMC method for unbounded integrands over $$\mathbb {R}^{s}$$ in weighted unanchored
   Sobolev spaces", arXiv:2503.05334, https://arxiv.org/abs/2503.05334, DOI:
   https://doi.org/10.1007/s00211-026-01548-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05334.MedianConvergence

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Example 1: Product Weights, Parameter Optimization, `N ∈ {257, 2053}`, and Kernel Erratum

This module formalizes Section 4.1 (`Example 1`) and the Section 2.2 three-integral kernel erratum
(`Eq. (2.6)`) for the Example 1 Gaussian--exponential weighted Sobolev space:

* Product-weight kernel representation of the shift-averaged worst-case error
  (`shiftAvgWorstCaseErrorSq_prodWeights`, `shiftAvgWorstCaseError_prodWeights`).
* Example 1 weights (`ex1Weight`, `ex1GammaCoord`, `ex1Gamma`), Fourier decay (`r_j = 1 - η`,
  `C_j = gaussianExpFourierConst 1 (1 / 16) η`), strict monotonicity of `cor1Eps` in `δ`, and
  exact `sInf` simplification over `δ ∈ (0, 1)` (`sInf_logb_cor1Eps_ex1_eq`).
* Explicit primality (`prime_257`, `prime_2053`), `s = 30`, `k = 11` median QMC and `Corollary 3.3`
  instantiations (`prob_shiftAvgWorstCaseError_le_cor1Eps_ex1`,
  `prob_abs_medianQMC_sub_gt_cor2_prime_ex1_s30_k11_257`,
  `prob_abs_medianQMC_sub_gt_cor2_prime_ex1_s30_k11_2053`, `mae_medianQMC_sub_ex1_s30_k11_257`,
  `mae_medianQMC_sub_ex1_s30_k11_2053`), and dimension-independent Remark 1 / Remark 2
  summability verification (`summable_finset_prod_of_summable`, `summable_ex1_cor2_prime`,
  `summable_ex1_cor2_general`, `summable_ex1_sobolevL2`, and `*_ex1_dimIndep`).
* Erratum 3 counterexample (`integrable_ex1_thetaKernel_integrand`,
  `not_integrableOn_ex1_thetaKernel_term1`, `not_integrableOn_ex1_thetaKernel_term2`,
  `not_integrableOn_ex1_thetaKernel_term3`): the regularized `thetaKernel` integrand is integrable
  on `ℝ`, whereas all three improper integrals in `Eq. (2.6)` diverge on Example 1.

## Source correspondence & errata

Corresponds to Section 4.1 (`Eq. (4.1)`, lines 514--560) and Erratum 3
on `Eq. (2.6)` (line 213) of `median_main.tex`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2503_05334

/-! ### Part 1: Product-Weight Kernel Formula (`line 522`) -/

section ProductWeights

/-- Product weights with strictly positive coordinate factors satisfy `IsPositiveWeights`. -/
lemma isPositiveWeights_prod {s : ℕ} {γCoord : Fin s → ℝ} (hγ : ∀ j, 0 < γCoord j) :
    IsPositiveWeights (fun u : Finset (Fin s) ↦ ∏ j ∈ u, γCoord j) :=
  ⟨fun _ ↦ Finset.prod_pos fun j _ ↦ hγ j⟩

/-- Product-weight formula for the squared shift-averaged worst-case error: for `N ≠ 0` and
positive product weights `γ_u = ∏ j ∈ u, γCoord j`,
`[e^{sh}_{s,N}(z)]^2 = -1 + N⁻¹ ∑_{k=0}^{N-1} ∏_{j=1}^s [1 + γCoord j * θ_j({k z_j / N})]`. -/
theorem shiftAvgWorstCaseErrorSq_prodWeights {s N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (γCoord : Fin s → ℝ) [IsPositiveWeights (fun u : Finset (Fin s) ↦ ∏ j ∈ u, γCoord j)]
    (z : Fin s → ℕ) :
    shiftAvgWorstCaseErrorSq N φ ψ (fun u ↦ ∏ j ∈ u, γCoord j) z =
      -1 + (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∏ j : Fin s,
        (1 + γCoord j * thetaKernel φ (ψ j) (Int.fract ((k : ℝ) * (z j : ℝ) / (N : ℝ)))) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let a : ℕ → Fin s → ℝ := fun k j ↦
    γCoord j * thetaKernel φ (ψ j) (Int.fract ((k : ℝ) * (z j : ℝ) / (N : ℝ)))
  rw [shiftAvgWorstCaseErrorSq_eq_sum_thetaKernel N φ ψ (fun u ↦ ∏ j ∈ u, γCoord j) z]
  have hterm : ∀ u : Finset (Fin s),
      ((∏ j ∈ u, γCoord j) / (N : ℝ)) * ∑ k ∈ Finset.range N,
        ∏ j ∈ u, thetaKernel φ (ψ j) (Int.fract ((k : ℝ) * (z j : ℝ) / (N : ℝ))) =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∏ j ∈ u, a k j := fun u ↦ by
    rw [div_eq_inv_mul, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  have hpow : ∀ k : ℕ,
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅, ∏ j ∈ u, a k j =
        -1 + ∏ j : Fin s, (1 + a k j) := fun k ↦ by
    have hsplit := Finset.add_sum_erase Finset.univ (fun u : Finset (Fin s) ↦ ∏ j ∈ u, a k j)
      (Finset.mem_univ ∅)
    have hprod := (Finset.prod_one_add (f := a k) Finset.univ).symm
    rw [Finset.powerset_univ] at hprod
    rw [Finset.prod_empty, hprod] at hsplit
    linarith
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hpow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_neg_one, mul_add, mul_neg, inv_mul_cancel₀ hN]
  dsimp only [a]

/-- Product-weight formula for the shift-averaged worst-case error (`line 522`). -/
theorem shiftAvgWorstCaseError_prodWeights {s N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (γCoord : Fin s → ℝ) [IsPositiveWeights (fun u : Finset (Fin s) ↦ ∏ j ∈ u, γCoord j)]
    (z : Fin s → ℕ) :
    shiftAvgWorstCaseError N φ ψ (fun u ↦ ∏ j ∈ u, γCoord j) z =
      Real.sqrt (-1 + (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∏ j : Fin s,
        (1 + γCoord j * thetaKernel φ (ψ j) (Int.fract ((k : ℝ) * (z j : ℝ) / (N : ℝ))))) := by
  rw [shiftAvgWorstCaseError_def, shiftAvgWorstCaseErrorSq_prodWeights γCoord z]

end ProductWeights

/-! ### Part 2: Example 1 Weights, Fourier Decay, and `sInf` Simplification -/

section Example1Setup

/-- Example 1 coordinate weight function `ψ_j(x) = exp(-|x| / 16)` (`Eq. (4.1)`). -/
@[nolint defsWithUnderscore]
def ex1Weight (s : ℕ) (_ : Fin s) (x : ℝ) : ℝ := expWeight 1 (1 / 16) x

/-- Definitional equation for `ex1Weight`. -/
lemma ex1Weight_def (s : ℕ) (j : Fin s) (x : ℝ) :
    ex1Weight s j x = expWeight 1 (1 / 16) x := by rfl

/-- Pointwise evaluation of `ex1Weight`. -/
@[simp]
lemma ex1Weight_apply (s : ℕ) (j : Fin s) (x : ℝ) :
    ex1Weight s j x = Real.exp (-(16⁻¹ * |x|)) := by
  rw [ex1Weight_def, expWeight_apply, one_mul, one_div, neg_mul]

/-- Example 1 product weight factors `γ_j = (j + 1)^{-2}` (1-indexed `j^{-2}`,
`Eq. (4.1)`). -/
@[nolint defsWithUnderscore]
def ex1GammaCoord (j : ℕ) : ℝ := ((j : ℝ) + 1) ^ (-2 : ℤ)

/-- Definitional equation for `ex1GammaCoord`. -/
lemma ex1GammaCoord_def (j : ℕ) : ex1GammaCoord j = ((j : ℝ) + 1) ^ (-2 : ℤ) := by rfl

/-- Pointwise evaluation of `ex1GammaCoord`. -/
@[simp]
lemma ex1GammaCoord_apply (j : ℕ) : ex1GammaCoord j = (((j : ℝ) + 1) ^ 2)⁻¹ := by
  rw [ex1GammaCoord_def, zpow_neg, zpow_two, ← sq]

/-- `ex1GammaCoord j` is strictly positive for every `j`. -/
lemma ex1GammaCoord_pos (j : ℕ) : 0 < ex1GammaCoord j := by
  rw [ex1GammaCoord_apply]
  positivity

/-- At `j = 0` (1-based `j = 1`), `ex1GammaCoord 0 = 1`. -/
lemma ex1GammaCoord_zero : ex1GammaCoord 0 = 1 := by
  simp

/-- Example 1 subset weights `γ_u = ∏ j ∈ u, γ_j` (`Eq. (4.1)`). -/
@[nolint defsWithUnderscore]
def ex1Gamma (s : ℕ) (u : Finset (Fin s)) : ℝ := ∏ j ∈ u, ex1GammaCoord j.1

/-- Definitional equation for `ex1Gamma`. -/
lemma ex1Gamma_def (s : ℕ) (u : Finset (Fin s)) :
    ex1Gamma s u = ∏ j ∈ u, ex1GammaCoord j.1 := by rfl

/-- `ex1Gamma s` is strictly positive on every subset `u`. -/
lemma ex1Gamma_pos (s : ℕ) (u : Finset (Fin s)) : 0 < ex1Gamma s u := by
  rw [ex1Gamma_def]
  exact Finset.prod_pos fun j _ ↦ ex1GammaCoord_pos j.1

/-- `ex1Gamma s` evaluates to `1` on singletons containing coordinate `0`. -/
lemma ex1Gamma_singleton_zero {s : ℕ} (hs : 1 ≤ s) : ex1Gamma s {⟨0, hs⟩} = 1 := by
  rw [ex1Gamma_def, Finset.prod_singleton, ex1GammaCoord_zero]

/-- Example 1 coordinate weights satisfy `IsPositiveWeight`. -/
instance isPositiveWeight_ex1Weight (s : ℕ) : IsPositiveWeight (ex1Weight s) where
  pos j x := by rw [ex1Weight_def]; exact expWeight_pos one_pos _ x
  measurable j := by
    have hfun : ex1Weight s j = expWeight 1 (1 / 16) := funext (ex1Weight_def s j)
    rw [hfun]; exact measurable_expWeight 1 (1 / 16)

/-- Example 1 subset weights satisfy `IsPositiveWeights`. -/
instance isPositiveWeights_ex1Gamma (s : ℕ) : IsPositiveWeights (ex1Gamma s) where
  pos u := ex1Gamma_pos s u

/-- Example 1 weights satisfy `StrongerCondition` with respect to `stdGaussianDensity`. -/
instance strongerCondition_ex1Weight (s : ℕ) :
    StrongerCondition stdGaussianDensity (ex1Weight s) := by
  have hfun : ex1Weight s = fun (_ : Fin s) t ↦ expWeight 1 (1 / 16) t :=
    funext fun j ↦ funext (ex1Weight_def s j)
  rw [hfun]
  exact strongerCondition_stdGaussian_exp (fun _ ↦ one_ne_zero)

/-- Closed-form expression for the Example 1 Fourier decay constant (`line 529`). -/
theorem gaussianExpFourierConst_ex1_eq (η : ℝ) :
    gaussianExpFourierConst 1 (1 / 16) η =
      √(2 * Real.pi) * Real.exp (1 / (256 * η)) /
        (Real.pi ^ (2 - 2 * η) * (1 - η) * η) := by
  rw [gaussianExpFourierConst_def, show (1 / 16 : ℝ) ^ 2 / η = 1 / (256 * η) by ring,
    one_pow, one_mul]

/-- Positivity of the Example 1 Fourier decay constant for `η ∈ (0, 1 / 2)`. -/
lemma gaussianExpFourierConst_ex1_pos {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < gaussianExpFourierConst 1 (1 / 16) η := by
  rw [gaussianExpFourierConst_ex1_eq]
  have hη1 : 0 < 1 - η := by linarith [hη.2]
  have hpi : 0 < Real.pi ^ (2 - 2 * η) := Real.rpow_pos_of_pos Real.pi_pos _
  have hη0 : 0 < η := hη.1
  positivity

/-- Example 1 Fourier coefficient decay bound (`line 529`, Kuo--Sloan--Wasilkowski--Waterhouse
2010 Example 5): for any `η ∈ (0, 1 / 2)`, `r_j = 1 - η`, and
`C_j = gaussianExpFourierConst 1 (1 / 16) η`. -/
theorem thetaFourierCoeff_ex1Weight_le {s : ℕ} {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    (j : Fin s) {h : ℤ} (hh : h ≠ 0) :
    thetaFourierCoeff stdGaussianDensity (ex1Weight s j) h ≤
      gaussianExpFourierConst 1 (1 / 16) η / |(h : ℝ)| ^ (2 * (1 - η)) := by
  have hfun : ex1Weight s j = expWeight 1 (1 / 16) := funext (ex1Weight_def s j)
  rw [hfun]
  exact thetaFourierCoeff_stdGaussian_exp_le one_pos (by norm_num) hη.1 hη.2 hh

private lemma shiftAvgWorstCaseErrorSq_congr_gamma {s N : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ₁ γ₂ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ₁] [IsPositiveWeights γ₂] [StrongerCondition φ ψ]
    (hγ : γ₁ = γ₂) (z : Fin s → ℕ) :
    shiftAvgWorstCaseErrorSq N φ ψ γ₁ z = shiftAvgWorstCaseErrorSq N φ ψ γ₂ z := by
  subst hγ; rfl

/-- Product-weight expression for the shift-averaged squared worst-case error in Example 1. -/
theorem shiftAvgWorstCaseErrorSq_ex1 {s N : ℕ} [NeZero N] (z : Fin s → ℕ) :
    shiftAvgWorstCaseErrorSq N stdGaussianDensity (ex1Weight s) (ex1Gamma s) z =
      -1 + (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∏ j : Fin s,
        (1 + ex1GammaCoord j.1 *
          thetaKernel stdGaussianDensity (ex1Weight s j)
            (Int.fract ((k : ℝ) * (z j : ℝ) / (N : ℝ)))) := by
  have _ : IsPositiveWeights (fun u : Finset (Fin s) ↦ ∏ j ∈ u, ex1GammaCoord j.1) :=
    isPositiveWeights_prod fun j ↦ ex1GammaCoord_pos j.1
  rw [shiftAvgWorstCaseErrorSq_congr_gamma (funext (ex1Gamma_def s)) z]
  exact shiftAvgWorstCaseErrorSq_prodWeights (s := s) (N := N) (φ := stdGaussianDensity)
    (ψ := ex1Weight s) (fun j : Fin s ↦ ex1GammaCoord j.1) z

end Example1Setup

section SInfSimplification

private lemma sum_momentTerms_pos {s : ℕ} (hs : 1 ≤ s) {γ : Finset (Fin s) → ℝ}
    {C rVec : Fin s → ℝ} {lam : ℝ} (hγ : ∀ u, 0 < γ u) (hC : ∀ j, 0 < C j)
    (hr : ∀ j, 1 < 2 * rVec j * lam) :
    0 < ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) := by
  have hM := momentUpperBound_pos (N := 1) hs hγ hC hr
  rw [momentUpperBound_def, Nat.totient_one, Nat.cast_one, inv_one, one_mul] at hM
  exact hM

/-- `cor1Eps` is strictly decreasing in the confidence parameter `δ ∈ (0, ∞)` when `1 ≤ s` and
`N ≠ 0`. -/
theorem cor1Eps_strictAntiOn_delta {s N : ℕ} (hs : 1 ≤ s) [NeZero N]
    (γ : Finset (Fin s) → ℝ) (C rVec : Fin s → ℝ) (hγ : ∀ u, 0 < γ u) (hC : ∀ j, 0 < C j)
    {lam : ℝ} (hlam : 0 < lam) (hr : ∀ j, 1 < 2 * rVec j * lam) :
    StrictAntiOn (fun δ : ℝ ↦ cor1Eps s N γ C rVec δ lam) (Ioi 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  dsimp only
  have hS : 0 < ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) :=
    sum_momentTerms_pos hs hγ hC hr
  have htot : (0 : ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hinv : (δ₂ * (N.totient : ℝ))⁻¹ < (δ₁ * (N.totient : ℝ))⁻¹ :=
    inv_strictAnti₀ (mul_pos (mem_Ioi.mp hδ₁) htot) (mul_lt_mul_of_pos_right hlt htot)
  have hbase : (δ₂ * (N.totient : ℝ))⁻¹ * ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) <
      (δ₁ * (N.totient : ℝ))⁻¹ * ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) :=
    mul_lt_mul_of_pos_right hinv hS
  rw [cor1Eps_def, cor1Eps_def]
  exact Real.rpow_lt_rpow (mul_nonneg (inv_nonneg.mpr (mul_pos hδ₂ htot).le) hS.le) hbase
    (by positivity)

/-- `log_2 (cor1Eps)` is strictly decreasing in `δ ∈ (0, ∞)` when `1 ≤ s` and `N ≠ 0`. -/
theorem logb_cor1Eps_strictAntiOn_delta {s N : ℕ} (hs : 1 ≤ s) [NeZero N]
    (γ : Finset (Fin s) → ℝ) (C rVec : Fin s → ℝ) (hγ : ∀ u, 0 < γ u) (hC : ∀ j, 0 < C j)
    {lam : ℝ} (hlam : 0 < lam) (hr : ∀ j, 1 < 2 * rVec j * lam) :
    StrictAntiOn (fun δ : ℝ ↦ Real.logb 2 (cor1Eps s N γ C rVec δ lam)) (Ioi 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have hpos₂ : 0 < cor1Eps s N γ C rVec δ₂ lam :=
    cor1Eps_pos hs (mem_Ioi.mp hδ₂) hγ hC hr
  have hpos₁ : 0 < cor1Eps s N γ C rVec δ₁ lam :=
    cor1Eps_pos hs (mem_Ioi.mp hδ₁) hγ hC hr
  exact (Real.logb_lt_logb_iff (by norm_num) hpos₂ hpos₁).mpr
    (cor1Eps_strictAntiOn_delta hs γ C rVec hγ hC hlam hr hδ₁ hδ₂ hlt)

/-- One-variable infimum over `δ ∈ (0, 1)` of `log_2 (cor1Eps)` equals the boundary value at
`δ = 1`. -/
theorem sInf_logb_cor1Eps_delta_eq_one {s N : ℕ} (hs : 1 ≤ s) [NeZero N]
    (γ : Finset (Fin s) → ℝ) (C rVec : Fin s → ℝ) (hγ : ∀ u, 0 < γ u) (hC : ∀ j, 0 < C j)
    {lam : ℝ} (hlam : 0 < lam) (hr : ∀ j, 1 < 2 * rVec j * lam) :
    sInf {v : ℝ | ∃ δ ∈ Ioo (0 : ℝ) 1, v = Real.logb 2 (cor1Eps s N γ C rVec δ lam)} =
      Real.logb 2 (cor1Eps s N γ C rVec 1 lam) := by
  let S : Set ℝ := {v : ℝ | ∃ δ ∈ Ioo (0 : ℝ) 1, v = Real.logb 2 (cor1Eps s N γ C rVec δ lam)}
  let L : ℝ := Real.logb 2 (cor1Eps s N γ C rVec 1 lam)
  have hS_ne : S.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hL_lb : ∀ v ∈ S, L ≤ v := by
    rintro _ ⟨δ, hδ, rfl⟩
    exact (logb_cor1Eps_strictAntiOn_delta hs γ C rVec hγ hC hlam hr hδ.1 one_pos hδ.2).le
  have hδ_tend : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hcont : ContinuousAt (fun δ : ℝ ↦ Real.logb 2 (cor1Eps s N γ C rVec δ lam)) 1 := by
    let M : ℝ := momentUpperBound s N γ C rVec lam
    have hM_pos : 0 < M := momentUpperBound_pos hs hγ hC hr
    have hbase_eq : (fun δ : ℝ ↦ cor1Eps s N γ C rVec δ lam) =
        fun δ : ℝ ↦ (δ⁻¹ * M) ^ (1 / (2 * lam)) := funext fun δ ↦ by
      rw [cor1Eps_def]; dsimp [M]; rw [momentUpperBound_def, mul_inv, mul_assoc]
    have hcont_base : ContinuousAt (fun δ : ℝ ↦ δ⁻¹ * M) 1 :=
      (continuousAt_id.inv₀ one_ne_zero).mul continuousAt_const
    have hcont_pow : ContinuousAt (fun δ : ℝ ↦ cor1Eps s N γ C rVec δ lam) 1 := by
      rw [hbase_eq]
      exact hcont_base.rpow continuousAt_const (Or.inl (by simp [hM_pos.ne']))
    exact ContinuousAt.comp (f := fun δ : ℝ ↦ cor1Eps s N γ C rVec δ lam) (g := Real.logb 2)
      (Real.continuousAt_logb (cor1Eps_pos hs one_pos hγ hC hr).ne') hcont_pow
  have hv_tend : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 (cor1Eps s N γ C rVec (1 - 1 / ((n : ℝ) + 2)) lam))
      Filter.atTop (𝓝 L) := hcont.tendsto.comp hδ_tend
  have hS_le : sInf S ≤ L := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hv_tend
      (Filter.Eventually.of_forall fun n ↦ csInf_le ⟨L, hL_lb⟩ ?_)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hinv1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact ⟨1 - 1 / ((n : ℝ) + 2), ⟨by linarith, by linarith⟩, rfl⟩
  exact le_antisymm hS_le (le_csInf hS_ne hL_lb)

private lemma ex1FourierConst_ge_sqrt_two_pi_div_pi_sq {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) :
    √(2 * Real.pi) / Real.pi ^ 2 ≤ gaussianExpFourierConst 1 (1 / 16) η := by
  rw [gaussianExpFourierConst_ex1_eq]
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hexp : 1 ≤ Real.exp (1 / (256 * η)) := Real.one_le_exp (by have := hη.1; positivity)
  have hnum : √(2 * Real.pi) ≤ √(2 * Real.pi) * Real.exp (1 / (256 * η)) :=
    le_mul_of_one_le_right (Real.sqrt_nonneg _) hexp
  have hpi_pow : Real.pi ^ (2 - 2 * η) ≤ Real.pi ^ 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hpi1 (show 2 - 2 * η ≤ 2 by linarith [hη.1])
    simpa only [Real.rpow_two] using h1
  have hden_pos : 0 < Real.pi ^ (2 - 2 * η) * (1 - η) * η :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (by linarith [hη.2])) hη.1
  have hden_le : Real.pi ^ (2 - 2 * η) * (1 - η) * η ≤ Real.pi ^ 2 := by
    have h1 : (1 - η) * η ≤ 1 :=
      (mul_le_mul (by linarith [hη.1]) (by linarith [hη.2]) hη.1.le zero_le_one).trans_eq
        (one_mul 1)
    calc Real.pi ^ (2 - 2 * η) * (1 - η) * η
        = Real.pi ^ (2 - 2 * η) * ((1 - η) * η) := by ring
      _ ≤ Real.pi ^ 2 * 1 := mul_le_mul hpi_pow h1
          (mul_nonneg (by linarith [hη.2]) hη.1.le) (sq_nonneg Real.pi)
      _ = Real.pi ^ 2 := mul_one _
  exact div_le_div₀ (by positivity) hnum hden_pos hden_le

private lemma one_le_riemannZeta_re {p : ℝ} (hp : 1 < p) : 1 ≤ (riemannZeta p).re := by
  have hs := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hp
  have h0 := hs.summable.le_tsum 0 fun n _ ↦ Real.rpow_nonneg (by positivity) (-p)
  rw [hs.tsum_eq] at h0
  simpa using h0

private lemma min_le_rpow_of_pos_of_le_one {x p : ℝ} (hx : 0 < x) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    min x 1 ≤ x ^ p := by
  rcases le_or_gt 1 x with hx1 | hx1
  · simp [hx1, Real.one_le_rpow hx1 hp0.le]
  · simp only [min_eq_left hx1.le]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx1.le hp1

/-- Multi-variable `sInf` simplification for Example 1 (`line 533`): minimizing
`log_2 (cor1Eps)` over `(δ, r, λ)` reduces to `(η = 1 - r, λ)` with `δ = 1`. -/
theorem sInf_logb_cor1Eps_ex1_eq (s N : ℕ) [NeZero N] :
    sInf {v : ℝ | ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ r ∈ Ioo (1 / 2 : ℝ) 1, ∃ lam ∈ Ioc (1 / (2 * r)) 1,
        v = Real.logb 2 (cor1Eps s N (ex1Gamma s)
          (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) (1 - r)) (fun _ ↦ r) δ lam)} =
      sInf {v : ℝ | ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ lam ∈ Ioc (1 / (2 * (1 - η))) 1,
        v = Real.logb 2 (cor1Eps s N (ex1Gamma s)
          (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η) (fun _ ↦ 1 - η) 1 lam)} := by
  let LHS : Set ℝ := {v : ℝ | ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ r ∈ Ioo (1 / 2 : ℝ) 1,
    ∃ lam ∈ Ioc (1 / (2 * r)) 1, v = Real.logb 2 (cor1Eps s N (ex1Gamma s)
      (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) (1 - r)) (fun _ ↦ r) δ lam)}
  let RHS : Set ℝ := {v : ℝ | ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ lam ∈ Ioc (1 / (2 * (1 - η))) 1,
    v = Real.logb 2 (cor1Eps s N (ex1Gamma s)
      (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η) (fun _ ↦ 1 - η) 1 lam)}
  change sInf LHS = sInf RHS
  have hLHS_ne : LHS.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, 3 / 4,
    ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hRHS_ne : RHS.Nonempty := ⟨_, 1 / 4, ⟨by norm_num, by norm_num⟩, 1,
    ⟨by norm_num, by norm_num⟩, rfl⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hLHS0 : ∀ v ∈ LHS, v = 0 := by
      rintro _ ⟨δ, _, r, hr, lam, hlam, rfl⟩
      have hlam_pos : 0 < lam := lt_trans (one_div_pos.mpr (by linarith [hr.1])) hlam.1
      rw [cor1Eps_zero N _ _ _ δ hlam_pos, Real.logb_zero]
    have hRHS0 : ∀ v ∈ RHS, v = 0 := by
      rintro _ ⟨η, hη, lam, hlam, rfl⟩
      have hlam_pos : 0 < lam := lt_trans (one_div_pos.mpr (by linarith [hη.2])) hlam.1
      rw [cor1Eps_zero N _ _ _ 1 hlam_pos, Real.logb_zero]
    have hL : sInf LHS = 0 := le_antisymm (csInf_le ⟨0, fun v hv ↦ (hLHS0 v hv).ge⟩
      (let ⟨v, hv⟩ := hLHS_ne; hLHS0 v hv ▸ hv))
      (le_csInf hLHS_ne fun v hv ↦ (hLHS0 v hv).symm.le)
    have hR : sInf RHS = 0 := le_antisymm (csInf_le ⟨0, fun v hv ↦ (hRHS0 v hv).ge⟩
      (let ⟨v, hv⟩ := hRHS_ne; hRHS0 v hv ▸ hv))
      (le_csInf hRHS_ne fun v hv ↦ (hRHS0 v hv).symm.le)
    exact hL.trans hR.symm
  · let c₀ : ℝ := √(2 * Real.pi) / Real.pi ^ 2
    have hc₀_pos : 0 < c₀ := by positivity
    have hc₀_le : c₀ ≤ 1 := by
      have h1 : 2 * Real.pi ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have h2 : Real.pi ^ 2 ≤ (Real.pi ^ 2) ^ 2 := by nlinarith [Real.pi_gt_three]
      exact (div_le_one (by positivity)).mpr
        (Real.sqrt_le_iff.mpr ⟨by positivity, h1.trans h2⟩)
    let m₀ : ℝ := (N.totient : ℝ)⁻¹ * (2 * c₀)
    have htot : (0 : ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
    have hm₀_pos : 0 < m₀ := mul_pos (inv_pos.mpr htot) (by positivity)
    let B₀ : ℝ := Real.logb 2 (min m₀ 1)
    have hRHS_lb : ∀ v ∈ RHS, B₀ ≤ v := by
      rintro _ ⟨η, hη, lam, hlam, rfl⟩
      have h1_lt : 1 < 2 * (1 - η) * lam := (div_lt_iff₀' (by linarith [hη.2])).mp hlam.1
      have hlam_gt_half : (1 / 2 : ℝ) < lam := by
        have hlt : 1 / 2 < 1 / (2 * (1 - η)) := by
          rw [div_lt_div_iff₀ (by norm_num) (by linarith [hη.2])]
          linarith [hη.1]
        exact hlt.trans hlam.1
      have hlam_pos : 0 < lam := by linarith
      have hp_pos : 0 < 1 / (2 * lam) := by positivity
      have hp_le : 1 / (2 * lam) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hc_pow : c₀ ≤ (gaussianExpFourierConst 1 (1 / 16) η) ^ lam := by
        have h1 : c₀ ≤ c₀ ^ lam := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hc₀_pos hc₀_le hlam.2
        exact h1.trans (Real.rpow_le_rpow hc₀_pos.le
          (ex1FourierConst_ge_sqrt_two_pi_div_pi_sq hη) hlam_pos.le)
      have hζ_ge : 1 ≤ (riemannZeta (2 * ((1 - η : ℝ) : ℂ) * (lam : ℂ))).re := by
        simpa using one_le_riemannZeta_re h1_lt
      let u₀ : Finset (Fin s) := {⟨0, hs⟩}
      have hu₀ : u₀ ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅ :=
        Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty _, Finset.mem_univ _⟩
      have hterm_nn : ∀ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          0 ≤ (ex1Gamma s u) ^ lam * ∏ _j ∈ u,
            (2 * (gaussianExpFourierConst 1 (1 / 16) η) ^ lam *
              (riemannZeta (2 * ((1 - η : ℝ) : ℂ) * (lam : ℂ))).re) :=
        fun u _ ↦ mul_nonneg (Real.rpow_nonneg (ex1Gamma_pos s u).le _) (Finset.prod_nonneg
          fun _ _ ↦ mul_nonneg (mul_nonneg zero_le_two
            (Real.rpow_nonneg (gaussianExpFourierConst_ex1_pos hη).le _)) (by linarith))
      have hsum_ge : 2 * c₀ ≤ ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          (ex1Gamma s u) ^ lam * ∏ _j ∈ u, (2 * (gaussianExpFourierConst 1 (1 / 16) η) ^ lam *
            (riemannZeta (2 * ((1 - η : ℝ) : ℂ) * (lam : ℂ))).re) := by
        have hsingle := Finset.single_le_sum hterm_nn hu₀
        rw [Finset.prod_singleton, ex1Gamma_singleton_zero hs, Real.one_rpow, one_mul] at hsingle
        have h2c_nn : 0 ≤ 2 * (gaussianExpFourierConst 1 (1 / 16) η) ^ lam :=
          mul_nonneg zero_le_two (Real.rpow_nonneg (gaussianExpFourierConst_ex1_pos hη).le _)
        have h2c : 2 * c₀ ≤ 2 * (gaussianExpFourierConst 1 (1 / 16) η) ^ lam *
            (riemannZeta (2 * ((1 - η : ℝ) : ℂ) * (lam : ℂ))).re := by
          calc 2 * c₀ = (2 * c₀) * 1 := by ring
            _ ≤ (2 * (gaussianExpFourierConst 1 (1 / 16) η) ^ lam) *
                (riemannZeta (2 * ((1 - η : ℝ) : ℂ) * (lam : ℂ))).re :=
                mul_le_mul (mul_le_mul_of_nonneg_left hc_pow zero_le_two) hζ_ge zero_le_one h2c_nn
        exact h2c.trans hsingle
      have hbase_ge : m₀ ≤ (1 * (N.totient : ℝ))⁻¹ *
          ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
            (ex1Gamma s u) ^ lam * ∏ _j ∈ u, (2 * (gaussianExpFourierConst 1 (1 / 16) η) ^ lam *
              (riemannZeta (2 * ((1 - η : ℝ) : ℂ) * (lam : ℂ))).re) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr htot.le)
      have hcor_ge : min m₀ 1 ≤ cor1Eps s N (ex1Gamma s)
          (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η) (fun _ ↦ 1 - η) 1 lam := by
        rw [cor1Eps_def]
        exact (min_le_rpow_of_pos_of_le_one hm₀_pos hp_pos hp_le).trans
          (Real.rpow_le_rpow hm₀_pos.le hbase_ge hp_pos.le)
      exact (Real.logb_le_logb (by norm_num) (by positivity)
        (cor1Eps_pos hs one_pos (ex1Gamma_pos s) (fun _ ↦ gaussianExpFourierConst_ex1_pos hη)
          fun _ ↦ h1_lt)).mpr hcor_ge
    have hLHS_ge_RHS : ∀ v ∈ LHS, ∃ w ∈ RHS, w ≤ v := by
      rintro _ ⟨δ, hδ, r, hr, lam, hlam, rfl⟩
      have hη : 1 - r ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h1η : 1 - (1 - r) = r := by ring
      have hlam_pos : 0 < lam := lt_trans (one_div_pos.mpr (by linarith [hr.1])) hlam.1
      have hrj : ∀ _j : Fin s, 1 < 2 * r * lam :=
        fun _ ↦ (div_lt_iff₀' (by linarith [hr.1])).mp hlam.1
      refine ⟨Real.logb 2 (cor1Eps s N (ex1Gamma s)
          (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) (1 - r)) (fun _ ↦ r) 1 lam),
        ⟨1 - r, hη, lam, by simpa [h1η] using hlam, by simp_rw [h1η]⟩, ?_⟩
      exact (logb_cor1Eps_strictAntiOn_delta hs (ex1Gamma s)
        (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) (1 - r)) (fun _ ↦ r)
        (ex1Gamma_pos s) (fun _ ↦ gaussianExpFourierConst_ex1_pos hη) hlam_pos hrj
        hδ.1 one_pos hδ.2).le
    have hLHS_bdd : BddBelow LHS := ⟨B₀, fun v hv ↦ by
      obtain ⟨w, hwR, hwv⟩ := hLHS_ge_RHS v hv
      exact (hRHS_lb w hwR).trans hwv⟩
    have hRHS_le_LHS : sInf RHS ≤ sInf LHS := le_csInf hLHS_ne fun v hv ↦ by
      obtain ⟨w, hwR, hwv⟩ := hLHS_ge_RHS v hv
      exact (csInf_le ⟨B₀, hRHS_lb⟩ hwR).trans hwv
    have hLHS_le_RHS : sInf LHS ≤ sInf RHS := le_csInf hRHS_ne fun w hw ↦ by
      rcases hw with ⟨η, hη, lam, hlam, rfl⟩
      have hr : 1 - η ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hη.2], by linarith [hη.1]⟩
      have h1r : 1 - (1 - η) = η := by ring
      have hlam_pos : 0 < lam := lt_trans (one_div_pos.mpr (by linarith [hη.2])) hlam.1
      have hrj : ∀ _j : Fin s, 1 < 2 * (1 - η) * lam :=
        fun _ ↦ (div_lt_iff₀' (by linarith [hη.2])).mp hlam.1
      let S₁ : Set ℝ := {v : ℝ | ∃ δ ∈ Ioo (0 : ℝ) 1, v = Real.logb 2 (cor1Eps s N (ex1Gamma s)
        (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η) (fun _ ↦ 1 - η) δ lam)}
      have hS₁_ne : S₁.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hS₁_sub : S₁ ⊆ LHS := by
        rintro _ ⟨δ, hδ, rfl⟩
        exact ⟨δ, hδ, 1 - η, hr, lam, hlam, by simp_rw [h1r]⟩
      have hsInf_eq := sInf_logb_cor1Eps_delta_eq_one (N := N) hs (ex1Gamma s)
        (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η) (fun _ ↦ 1 - η)
        (ex1Gamma_pos s) (fun _ ↦ gaussianExpFourierConst_ex1_pos hη) hlam_pos hrj
      exact (csInf_le_csInf hLHS_bdd hS₁_ne hS₁_sub).trans hsInf_eq.le
    exact le_antisymm hLHS_le_RHS hRHS_le_LHS

end SInfSimplification

/-! ### Part 3: Primes `257` & `2053`, `s = 30`, `k = 11`, and Dimension-Independent Bounds -/

section PrimesAndDimIndep

/-- `257` is prime (`Section 4.1`, line 525). -/
theorem prime_257 : Nat.Prime 257 := by norm_num

/-- `2053` is prime (`Section 4.1`, line 525). -/
theorem prime_2053 : Nat.Prime 2053 := by norm_num

/-- `k = 11` is odd (`Section 4`, lines 510 & 548). -/
theorem odd_eleven : Odd 11 := ⟨5, rfl⟩

/-- `Corollary 3.3` instantiated on the Example 1 space for any `s` and `N ≠ 0`. -/
theorem prob_shiftAvgWorstCaseError_le_cor1Eps_ex1 (s N : ℕ) [NeZero N] {η δ lam : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Ioc (1 / (2 * (1 - η))) 1) :
    1 - δ ≤ (coprimeVectorMeasure s N).real
      {z | shiftAvgWorstCaseError N stdGaussianDensity (ex1Weight s) (ex1Gamma s) z ≤
        cor1Eps s N (ex1Gamma s) (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η)
          (fun _ ↦ 1 - η) δ lam} :=
  prob_shiftAvgWorstCaseError_le_cor1Eps (s := s) (N := N) (φ := stdGaussianDensity)
    (ψ := ex1Weight s) (γ := ex1Gamma s) (r := 1 - η) (by linarith [hη.2])
    (fun _ ↦ gaussianExpFourierConst_ex1_pos hη) (fun _ ↦ le_rfl)
    (fun j {h} hh ↦ thetaFourierCoeff_ex1Weight_le hη j hh) hδ hlam

/-- Example 1 median QMC probabilistic error bound (`Corollary 3.6`) for
`s = 30`, `k = 11`, and prime `N`. -/
theorem prob_abs_medianQMC_sub_gt_cor2_prime_ex1_s30_k11 {N : ℕ} (hN : Nat.Prime N)
    {η eps ρ : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    (heps : eps ∈ Ioc (0 : ℝ) ((1 - η) - 1 / 2)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin 11 → Ω → Fin 30 → ℕ} {Δ : Fin 11 → Ω → Fin 30 → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure 30 N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin 30 → ℝ)).restrict (QMC.unitCube 30)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    {f : WeightedSobolevSpace stdGaussianDensity (ex1Weight 30) (ex1Gamma 30)} (hf : ‖f‖ ≤ 1) :
    P.real {ω | cor2PrimeConst 30 (ex1Gamma 30)
          (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η) (fun _ ↦ 1 - η) (1 - η) eps /
          ρ ^ ((1 / 2 : ℝ) + (1 - η) - eps) * (N : ℝ) ^ (-(1 - η) + eps) <
        |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
          sobolevIntegralCLM stdGaussianDensity (ex1Weight 30) (ex1Gamma 30) f|} ≤
      ρ ^ 6 / 4 := by
  have h := prob_abs_medianQMC_sub_gt_cor2_prime_le (s := 30) (N := N) (k := 11) hN odd_eleven
    (φ := stdGaussianDensity) (ψ := ex1Weight 30) (γ := ex1Gamma 30) (r := 1 - η)
    (by linarith [hη.2]) heps hρ (fun _ ↦ gaussianExpFourierConst_ex1_pos hη) (fun _ ↦ le_rfl)
    (fun j {h} hh ↦ thetaFourierCoeff_ex1Weight_le hη j hh) hZ hΔ hIndPairs hIndEach hf
  simpa only [show (11 + 1) / 2 = 6 by norm_num] using h

/-- Example 1 median QMC probabilistic error bound at `s = 30`, `k = 11`, `N = 257`. -/
theorem prob_abs_medianQMC_sub_gt_cor2_prime_ex1_s30_k11_257 {η eps ρ : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (heps : eps ∈ Ioc (0 : ℝ) ((1 - η) - 1 / 2))
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin 11 → Ω → Fin 30 → ℕ} {Δ : Fin 11 → Ω → Fin 30 → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure 30 257) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin 30 → ℝ)).restrict (QMC.unitCube 30)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    {f : WeightedSobolevSpace stdGaussianDensity (ex1Weight 30) (ex1Gamma 30)} (hf : ‖f‖ ≤ 1) :
    P.real {ω | cor2PrimeConst 30 (ex1Gamma 30)
          (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η) (fun _ ↦ 1 - η) (1 - η) eps /
          ρ ^ ((1 / 2 : ℝ) + (1 - η) - eps) * (257 : ℝ) ^ (-(1 - η) + eps) <
        |medianQMC 257 stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
          sobolevIntegralCLM stdGaussianDensity (ex1Weight 30) (ex1Gamma 30) f|} ≤
      ρ ^ 6 / 4 :=
  prob_abs_medianQMC_sub_gt_cor2_prime_ex1_s30_k11 prime_257 hη heps hρ hZ hΔ hIndPairs
    hIndEach hf

/-- Example 1 median QMC probabilistic error bound at `s = 30`, `k = 11`, `N = 2053`. -/
theorem prob_abs_medianQMC_sub_gt_cor2_prime_ex1_s30_k11_2053 {η eps ρ : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (heps : eps ∈ Ioc (0 : ℝ) ((1 - η) - 1 / 2))
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin 11 → Ω → Fin 30 → ℕ} {Δ : Fin 11 → Ω → Fin 30 → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure 30 2053) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin 30 → ℝ)).restrict (QMC.unitCube 30)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    {f : WeightedSobolevSpace stdGaussianDensity (ex1Weight 30) (ex1Gamma 30)} (hf : ‖f‖ ≤ 1) :
    P.real {ω | cor2PrimeConst 30 (ex1Gamma 30)
          (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η) (fun _ ↦ 1 - η) (1 - η) eps /
          ρ ^ ((1 / 2 : ℝ) + (1 - η) - eps) * (2053 : ℝ) ^ (-(1 - η) + eps) <
        |medianQMC 2053 stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
          sobolevIntegralCLM stdGaussianDensity (ex1Weight 30) (ex1Gamma 30) f|} ≤
      ρ ^ 6 / 4 :=
  prob_abs_medianQMC_sub_gt_cor2_prime_ex1_s30_k11 prime_2053 hη heps hρ hZ hΔ hIndPairs
    hIndEach hf

/-- Example 1 $L^1$ MAE bound (`Theorem 3.7`) for `s = 30`, `k = 11`, and prime
`N`. -/
theorem mae_medianQMC_sub_ex1_s30_k11 {N : ℕ} (hN : Nat.Prime N) {η eps ρ : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (heps : eps ∈ Ioc (0 : ℝ) ((1 - η) - 1 / 2))
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin 11 → Ω → Fin 30 → ℕ} {Δ : Fin 11 → Ω → Fin 30 → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure 30 N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin 30 → ℝ)).restrict (QMC.unitCube 30)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    {f : WeightedSobolevSpace stdGaussianDensity (ex1Weight 30) (ex1Gamma 30)} (hf : ‖f‖ ≤ 1) :
    ∫ ω, |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
        sobolevIntegralCLM stdGaussianDensity (ex1Weight 30) (ex1Gamma 30) f| ∂P ≤
      cor2PrimeConst 30 (ex1Gamma 30) (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η)
          (fun _ ↦ 1 - η) (1 - η) eps / ρ ^ ((1 / 2 : ℝ) + (1 - η) - eps) *
          (N : ℝ) ^ (-(1 - η) + eps) +
        (ρ ^ (3 : ℝ) / 2) * Real.sqrt 11 *
          Real.sqrt (sobolevL2EmbeddingConst stdGaussianDensity (ex1Weight 30)
            (ex1Gamma 30)) := by
  have h := mae_medianQMC_sub_le_prime (s := 30) (N := N) (k := 11) hN odd_eleven
    (φ := stdGaussianDensity) (ψ := ex1Weight 30) (γ := ex1Gamma 30) (r := 1 - η)
    (by linarith [hη.2]) heps hρ (fun _ ↦ gaussianExpFourierConst_ex1_pos hη) (fun _ ↦ le_rfl)
    (fun j {h} hh ↦ thetaFourierCoeff_ex1Weight_le hη j hh) hZ hΔ hIndPairs hIndEach hf
  simpa only [Nat.cast_ofNat, show (((11 : ℝ) + 1) / 4 : ℝ) = 3 by norm_num] using h

/-- Example 1 $L^1$ MAE bound at `s = 30`, `k = 11`, `N = 257`. -/
theorem mae_medianQMC_sub_ex1_s30_k11_257 {η eps ρ : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (heps : eps ∈ Ioc (0 : ℝ) ((1 - η) - 1 / 2))
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin 11 → Ω → Fin 30 → ℕ} {Δ : Fin 11 → Ω → Fin 30 → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure 30 257) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin 30 → ℝ)).restrict (QMC.unitCube 30)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    {f : WeightedSobolevSpace stdGaussianDensity (ex1Weight 30) (ex1Gamma 30)} (hf : ‖f‖ ≤ 1) :
    ∫ ω, |medianQMC 257 stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
        sobolevIntegralCLM stdGaussianDensity (ex1Weight 30) (ex1Gamma 30) f| ∂P ≤
      cor2PrimeConst 30 (ex1Gamma 30) (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η)
          (fun _ ↦ 1 - η) (1 - η) eps / ρ ^ ((1 / 2 : ℝ) + (1 - η) - eps) *
          (257 : ℝ) ^ (-(1 - η) + eps) +
        (ρ ^ (3 : ℝ) / 2) * Real.sqrt 11 *
          Real.sqrt (sobolevL2EmbeddingConst stdGaussianDensity (ex1Weight 30) (ex1Gamma 30)) :=
  mae_medianQMC_sub_ex1_s30_k11 prime_257 hη heps hρ hZ hΔ hIndPairs hIndEach hf

/-- Example 1 $L^1$ MAE bound at `s = 30`, `k = 11`, `N = 2053`. -/
theorem mae_medianQMC_sub_ex1_s30_k11_2053 {η eps ρ : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (heps : eps ∈ Ioc (0 : ℝ) ((1 - η) - 1 / 2))
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin 11 → Ω → Fin 30 → ℕ} {Δ : Fin 11 → Ω → Fin 30 → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure 30 2053) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin 30 → ℝ)).restrict (QMC.unitCube 30)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    {f : WeightedSobolevSpace stdGaussianDensity (ex1Weight 30) (ex1Gamma 30)} (hf : ‖f‖ ≤ 1) :
    ∫ ω, |medianQMC 2053 stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
        sobolevIntegralCLM stdGaussianDensity (ex1Weight 30) (ex1Gamma 30) f| ∂P ≤
      cor2PrimeConst 30 (ex1Gamma 30) (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η)
          (fun _ ↦ 1 - η) (1 - η) eps / ρ ^ ((1 / 2 : ℝ) + (1 - η) - eps) *
          (2053 : ℝ) ^ (-(1 - η) + eps) +
        (ρ ^ (3 : ℝ) / 2) * Real.sqrt 11 *
          Real.sqrt (sobolevL2EmbeddingConst stdGaussianDensity (ex1Weight 30) (ex1Gamma 30)) :=
  mae_medianQMC_sub_ex1_s30_k11 prime_2053 hη heps hρ hZ hΔ hIndPairs hIndEach hf

/-- Any summable nonnegative sequence `f : ℕ → ℝ` induces a summable product family over
`Finset ℕ`, bounded by `exp (∑' j, f j)`. -/
theorem summable_finset_prod_of_summable {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    (hf_sum : Summable f) : Summable fun u : Finset ℕ ↦ ∏ j ∈ u, f j := by
  refine summable_of_sum_le (c := Real.exp (∑' j : ℕ, f j))
    (fun u ↦ Finset.prod_nonneg fun j _ ↦ hf_nn j) (fun F ↦ ?_)
  let S : Finset ℕ := F.biUnion id
  have hsub : F ⊆ S.powerset := fun u hu ↦
    Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem id hu)
  calc ∑ u ∈ F, ∏ j ∈ u, f j
      ≤ ∑ u ∈ S.powerset, ∏ j ∈ u, f j := Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun u _ _ ↦ Finset.prod_nonneg fun j _ ↦ hf_nn j
    _ = ∏ j ∈ S, (1 + f j) := (Finset.prod_one_add S).symm
    _ ≤ Real.exp (∑ j ∈ S, f j) := Real.prod_one_add_le_exp_sum S hf_nn
    _ ≤ Real.exp (∑' j : ℕ, f j) :=
        Real.exp_le_exp.mpr (hf_sum.sum_le_tsum S fun j _ ↦ hf_nn j)

/-- Countable coordinate weight sequence for Example 1. -/
@[nolint defsWithUnderscore]
def ex1WeightSeq (_ : ℕ) (x : ℝ) : ℝ := expWeight 1 (1 / 16) x

/-- Definitional equation for `ex1WeightSeq`. -/
lemma ex1WeightSeq_def (j : ℕ) (x : ℝ) : ex1WeightSeq j x = expWeight 1 (1 / 16) x := by rfl

/-- Pointwise evaluation of `ex1WeightSeq`. -/
@[simp]
lemma ex1WeightSeq_apply (j : ℕ) (x : ℝ) :
    ex1WeightSeq j x = Real.exp (-(16⁻¹ * |x|)) := by
  rw [ex1WeightSeq_def, expWeight_apply, one_mul, one_div, neg_mul]

/-- Countable product-weight sequence for Example 1 over `Finset ℕ`. -/
@[nolint defsWithUnderscore]
def ex1GammaSeq (u : Finset ℕ) : ℝ := ∏ j ∈ u, ex1GammaCoord j

/-- Definitional equation for `ex1GammaSeq`. -/
lemma ex1GammaSeq_def (u : Finset ℕ) : ex1GammaSeq u = ∏ j ∈ u, ex1GammaCoord j := by rfl

private lemma prod_rpow_of_nonneg {ι : Type*} (u : Finset ι) (f : ι → ℝ)
    (hf : ∀ j ∈ u, 0 ≤ f j) (p : ℝ) : (∏ j ∈ u, f j) ^ p = ∏ j ∈ u, (f j) ^ p := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert j u hj ih =>
    have hnn_j := hf j (Finset.mem_insert_self j u)
    have hnn_u := Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Real.mul_rpow hnn_j hnn_u,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.prod_insert hj]

private lemma summable_ex1GammaSeq_rpow_mul_const {lam A : ℝ} (hlam : 1 / 2 < lam) (hA : 0 ≤ A) :
    Summable fun u : Finset ℕ ↦ (ex1GammaSeq u) ^ lam * ∏ _j ∈ u, A := by
  have h2lam : 1 < 2 * lam := by linarith
  have hsum_j : Summable fun j : ℕ ↦ (ex1GammaCoord j) ^ lam * A := by
    have hbase := (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re h2lam).summable.mul_right A
    refine hbase.congr fun j ↦ ?_
    rw [ex1GammaCoord_def, ← Real.rpow_intCast, ← Real.rpow_mul (by positivity)]
    congr 2; push_cast; ring
  refine (summable_finset_prod_of_summable (fun j ↦ mul_nonneg (Real.rpow_nonneg
    (ex1GammaCoord_pos j).le _) hA) hsum_j).congr fun u ↦ ?_
  rw [ex1GammaSeq_def, prod_rpow_of_nonneg u ex1GammaCoord (fun j _ ↦ (ex1GammaCoord_pos j).le),
    Finset.prod_mul_distrib]

/-- Verification of the Remark 1 prime-`N` summability condition on
Example 1 for every `η ∈ (0, 1 / 2)` and `ε ∈ (0, (1 - η) - 1 / 2]`. -/
theorem summable_ex1_cor2_prime {η eps : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    (heps : eps ∈ Ioc (0 : ℝ) ((1 - η) - 1 / 2)) :
    Summable fun u : Finset ℕ ↦
      (ex1GammaSeq u) ^ (1 / (2 * ((1 - η) - eps))) * ∏ _j ∈ u,
        (2 * (gaussianExpFourierConst 1 (1 / 16) η) ^ (1 / (2 * ((1 - η) - eps))) *
          (riemannZeta (2 * ((1 - η : ℝ) : ℂ) *
            (1 / (2 * (((1 - η : ℝ) : ℂ) - (eps : ℂ)))))).re) := by
  have hr_eps : 0 < (1 - η) - eps := by linarith [heps.2]
  have hlam : 1 / 2 < 1 / (2 * ((1 - η) - eps)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith [hη.1, heps.1]
  have h1_lt : 1 < 2 * (1 - η) * (1 / (2 * ((1 - η) - eps))) := by
    rw [mul_one_div, lt_div_iff₀ (by linarith)]
    linarith [heps.1]
  have hζ : 0 < (riemannZeta (2 * ((1 - η : ℝ) : ℂ) *
      (1 / (2 * (((1 - η : ℝ) : ℂ) - (eps : ℂ)))))).re := by
    simpa using riemannZeta_re_pos_of_one_lt h1_lt
  exact summable_ex1GammaSeq_rpow_mul_const hlam (mul_nonneg (mul_nonneg zero_le_two
    (Real.rpow_nonneg (gaussianExpFourierConst_ex1_pos hη).le _)) hζ.le)

/-- Verification of the Remark 1 general-`N` summability condition on
Example 1 for every `η ∈ (0, 1 / 2)` and `ε ∈ (0, (1 - η) - 1 / 2]`. -/
theorem summable_ex1_cor2_general {η eps : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    (heps : eps ∈ Ioc (0 : ℝ) ((1 - η) - 1 / 2)) :
    Summable fun u : Finset ℕ ↦
      (ex1GammaSeq u) ^ (1 / (2 * ((1 - η) - eps / 2))) * ∏ _j ∈ u,
        (2 * (gaussianExpFourierConst 1 (1 / 16) η) ^ (1 / (2 * ((1 - η) - eps / 2))) *
          (riemannZeta (2 * ((1 - η : ℝ) : ℂ) *
            (1 / (2 * (((1 - η : ℝ) : ℂ) - (eps : ℂ) / 2))))).re) := by
  have hr_eps : 0 < (1 - η) - eps / 2 := by linarith [heps.1, heps.2]
  have hlam : 1 / 2 < 1 / (2 * ((1 - η) - eps / 2)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith [hη.1, heps.1]
  have h1_lt : 1 < 2 * (1 - η) * (1 / (2 * ((1 - η) - eps / 2))) := by
    rw [mul_one_div, lt_div_iff₀ (by linarith)]
    linarith [heps.1]
  have hζ : 0 < (riemannZeta (2 * ((1 - η : ℝ) : ℂ) *
      (1 / (2 * (((1 - η : ℝ) : ℂ) - (eps : ℂ) / 2))))).re := by
    simpa using riemannZeta_re_pos_of_one_lt h1_lt
  exact summable_ex1GammaSeq_rpow_mul_const hlam (mul_nonneg (mul_nonneg zero_le_two
    (Real.rpow_nonneg (gaussianExpFourierConst_ex1_pos hη).le _)) hζ.le)

/-- Verification of the Remark 2 $L^2$-embedding summability condition on Example 1. -/
theorem summable_ex1_sobolevL2 :
    Summable fun u : Finset ℕ ↦
      ex1GammaSeq u * ∏ j ∈ u, sobolevL2Const stdGaussianDensity (ex1WeightSeq j) := by
  have hconst : ∀ j : ℕ, sobolevL2Const stdGaussianDensity (ex1WeightSeq j) =
      sobolevL2Const stdGaussianDensity (expWeight 1 (1 / 16)) := fun j ↦ by
    rw [show ex1WeightSeq j = expWeight 1 (1 / 16) from funext (ex1WeightSeq_def j)]
  simp_rw [hconst]
  have h := summable_ex1GammaSeq_rpow_mul_const (lam := 1) (by norm_num)
    (sobolevL2Const_nonneg stdGaussianDensity (expWeight 1 (1 / 16)))
  simpa only [Real.rpow_one] using h

private lemma ex1WeightSeq_pos (j : ℕ) (x : ℝ) : 0 < ex1WeightSeq j x := by
  rw [ex1WeightSeq_def]; exact expWeight_pos one_pos _ x

private lemma ex1WeightSeq_measurable (j : ℕ) : Measurable (ex1WeightSeq j) := by
  have hfun : ex1WeightSeq j = expWeight 1 (1 / 16) := funext (ex1WeightSeq_def j)
  rw [hfun]; exact measurable_expWeight 1 (1 / 16)

private lemma ex1GammaSeq_pos (u : Finset ℕ) : 0 < ex1GammaSeq u := by
  rw [ex1GammaSeq_def]; exact Finset.prod_pos fun j _ ↦ ex1GammaCoord_pos j

private lemma ex1WeightSeq_strongerCondition (s : ℕ) :
    StrongerCondition stdGaussianDensity (fun j : Fin s ↦ ex1WeightSeq j.1) := by
  have h : (fun j : Fin s ↦ ex1WeightSeq j.1) = ex1Weight s :=
    funext fun j ↦ funext fun x ↦ (ex1WeightSeq_def j.1 x).trans (ex1Weight_def s j x).symm
  rw [h]; exact strongerCondition_ex1Weight s

private lemma ex1WeightSeq_decay {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (j : ℕ) {h : ℤ}
    (hh : h ≠ 0) :
    thetaFourierCoeff stdGaussianDensity (ex1WeightSeq j) h ≤
      gaussianExpFourierConst 1 (1 / 16) η / |(h : ℝ)| ^ (2 * (1 - η)) := by
  have hfun : ex1WeightSeq j = ex1Weight 1 0 :=
    funext fun x ↦ (ex1WeightSeq_def j x).trans (ex1Weight_def 1 0 x).symm
  rw [hfun]; exact thetaFourierCoeff_ex1Weight_le hη 0 hh

private lemma ex1GammaSeq_map_eq (s : ℕ) :
    (fun u : Finset (Fin s) ↦ ex1GammaSeq (u.map Fin.valEmbedding)) = ex1Gamma s := by
  ext u; simp [ex1GammaSeq_def, ex1Gamma_def, Finset.prod_map]

private lemma ex1WeightSeq_fin_eq (s : ℕ) :
    (fun j : Fin s ↦ ex1WeightSeq j.1) = ex1Weight s :=
  funext fun j ↦ funext fun x ↦ (ex1WeightSeq_def j.1 x).trans (ex1Weight_def s j x).symm

private lemma subst_prob_dimIndep {s N k : ℕ} {φ : ℝ → ℝ} [IsProbDensity φ]
    {ψ₁ ψ₂ : Fin s → ℝ → ℝ} {γ₁ γ₂ : Finset (Fin s) → ℝ}
    [IsPositiveWeight ψ₁] [IsPositiveWeight ψ₂]
    [IsPositiveWeights γ₁] [IsPositiveWeights γ₂]
    [StrongerCondition φ ψ₁] [StrongerCondition φ ψ₂]
    (hψ : ψ₁ = ψ₂) (hγ : γ₁ = γ₂)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ} {T rhs : ℝ}
    (H : ∀ {f : WeightedSobolevSpace φ ψ₁ γ₁}, ‖f‖ ≤ 1 →
      P.real {ω | T < |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
        sobolevIntegralCLM φ ψ₁ γ₁ f|} ≤ rhs)
    {f : WeightedSobolevSpace φ ψ₂ γ₂} (hf : ‖f‖ ≤ 1) :
    P.real {ω | T < |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
      sobolevIntegralCLM φ ψ₂ γ₂ f|} ≤ rhs := by
  subst hψ; subst hγ; exact H hf

private lemma subst_mae_dimIndep {s N k : ℕ} {φ : ℝ → ℝ} [IsProbDensity φ]
    {ψ₁ ψ₂ : Fin s → ℝ → ℝ} {γ₁ γ₂ : Finset (Fin s) → ℝ}
    [IsPositiveWeight ψ₁] [IsPositiveWeight ψ₂]
    [IsPositiveWeights γ₁] [IsPositiveWeights γ₂]
    [StrongerCondition φ ψ₁] [StrongerCondition φ ψ₂]
    (hψ : ψ₁ = ψ₂) (hγ : γ₁ = γ₂)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ} {rhs : ℝ}
    (H : ∀ {f : WeightedSobolevSpace φ ψ₁ γ₁}, ‖f‖ ≤ 1 →
      ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
        sobolevIntegralCLM φ ψ₁ γ₁ f| ∂P ≤ rhs)
    {f : WeightedSobolevSpace φ ψ₂ γ₂} (hf : ‖f‖ ≤ 1) :
    ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
      sobolevIntegralCLM φ ψ₂ γ₂ f| ∂P ≤ rhs := by
  subst hψ; subst hγ; exact H hf

/-- Dimension-independent prime-`N` median QMC probabilistic bound on Example 1. -/
theorem prob_abs_medianQMC_sub_gt_cor2_prime_ex1_dimIndep {η eps : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (heps : eps ∈ Ioc (0 : ℝ) ((1 - η) - 1 / 2)) :
    ∃ c > 0, (∀ s : ℕ, cor2PrimeConst s (ex1Gamma s)
          (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η) (fun _ ↦ 1 - η) (1 - η) eps ≤ c) ∧
      ∀ (s N k : ℕ), Nat.Prime N → Odd k → ∀ {ρ : ℝ}, ρ ∈ Ioo (0 : ℝ) 1 →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
          {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ},
          (∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P) →
          (∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P) →
          iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P → (∀ l, IndepFun (Z l) (Δ l) P) →
          ∀ {f : WeightedSobolevSpace stdGaussianDensity (ex1Weight s) (ex1Gamma s)},
            ‖f‖ ≤ 1 →
            P.real {ω | c / ρ ^ ((1 / 2 : ℝ) + (1 - η) - eps) * (N : ℝ) ^ (-(1 - η) + eps) <
              |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
                sobolevIntegralCLM stdGaussianDensity (ex1Weight s) (ex1Gamma s) f|} ≤
              ρ ^ ((k + 1) / 2) / 4 := by
  obtain ⟨c, hc, hc_le, hprob⟩ := prob_abs_medianQMC_sub_gt_cor2_prime_le_dimIndep
    (φ := stdGaussianDensity) ex1WeightSeq ex1WeightSeq_pos ex1WeightSeq_measurable
    ex1WeightSeq_strongerCondition ex1GammaSeq ex1GammaSeq_pos (by linarith [hη.2]) heps
    (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η) (fun _ ↦ 1 - η)
    (fun _ ↦ gaussianExpFourierConst_ex1_pos hη) (fun _ ↦ le_rfl)
    (ex1WeightSeq_decay hη) (summable_ex1_cor2_prime hη heps)
  refine ⟨c, hc, fun s ↦ ?_, fun s N k hN hk ρ hρ Ω _ P Z Δ hZ hΔ hIndPairs hIndEach f hf ↦ ?_⟩
  · simpa [ex1GammaSeq_map_eq s] using hc_le s
  · let _ := isPositiveWeight_restrict ex1WeightSeq_pos ex1WeightSeq_measurable s
    let _ := isPositiveWeights_restrict ex1GammaSeq_pos s
    let _ := ex1WeightSeq_strongerCondition s
    exact subst_prob_dimIndep (ex1WeightSeq_fin_eq s) (ex1GammaSeq_map_eq s)
      (fun {g} hg ↦ hprob s N k hN hk hρ hZ hΔ hIndPairs hIndEach hg) hf

/-- Dimension-independent $O(N^{-(1-\eta) + \varepsilon})$ $L^1$ convergence on Example 1 for
prime `N`. -/
theorem mae_medianQMC_sub_rate_ex1_prime_dimIndep {η eps : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (heps : eps ∈ Ioc (0 : ℝ) ((1 - η) - 1 / 2)) :
    ∃ c > 0, ∀ (s N k : ℕ), Nat.Prime N → Odd k →
      (4 : ℝ) * ⌈(1 - η) * Real.logb 2 N⌉ - 1 ≤ (k : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ},
        (∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P) →
        (∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P) →
        iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P → (∀ l, IndepFun (Z l) (Δ l) P) →
        ∀ {f : WeightedSobolevSpace stdGaussianDensity (ex1Weight s) (ex1Gamma s)}, ‖f‖ ≤ 1 →
          ∫ ω, |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
            sobolevIntegralCLM stdGaussianDensity (ex1Weight s) (ex1Gamma s) f| ∂P ≤
            c * (N : ℝ) ^ (-(1 - η) + eps) := by
  obtain ⟨c, hc, hrate⟩ := mae_medianQMC_sub_rate_le_prime_dimIndep
    (φ := stdGaussianDensity) ex1WeightSeq ex1WeightSeq_pos ex1WeightSeq_measurable
    ex1WeightSeq_strongerCondition ex1GammaSeq ex1GammaSeq_pos (by linarith [hη.2]) heps
    (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η) (fun _ ↦ 1 - η)
    (fun _ ↦ gaussianExpFourierConst_ex1_pos hη) (fun _ ↦ le_rfl)
    (ex1WeightSeq_decay hη) (summable_ex1_cor2_prime hη heps) summable_ex1_sobolevL2
  refine ⟨c, hc, fun s N k hN hk hk_log Ω _ P Z Δ hZ hΔ hIndPairs hIndEach f hf ↦ ?_⟩
  let _ := isPositiveWeight_restrict ex1WeightSeq_pos ex1WeightSeq_measurable s
  let _ := isPositiveWeights_restrict ex1GammaSeq_pos s
  let _ := ex1WeightSeq_strongerCondition s
  exact subst_mae_dimIndep (ex1WeightSeq_fin_eq s) (ex1GammaSeq_map_eq s)
    (fun {g} hg ↦ hrate s N k hN hk hk_log hZ hΔ hIndPairs hIndEach hg) hf

/-- Dimension-independent $O(N^{-(1-\eta) + \varepsilon})$ $L^1$ convergence on Example 1 for all
`N ≥ 1`. -/
theorem mae_medianQMC_sub_rate_ex1_dimIndep {η eps : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (heps : eps ∈ Ioc (0 : ℝ) ((1 - η) - 1 / 2)) :
    ∃ c > 0, ∀ (s N k : ℕ), 1 ≤ N → Odd k →
      (4 : ℝ) * ⌈(1 - η) * Real.logb 2 N⌉ - 1 ≤ (k : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ},
        (∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P) →
        (∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P) →
        iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P → (∀ l, IndepFun (Z l) (Δ l) P) →
        ∀ {f : WeightedSobolevSpace stdGaussianDensity (ex1Weight s) (ex1Gamma s)}, ‖f‖ ≤ 1 →
          ∫ ω, |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
            sobolevIntegralCLM stdGaussianDensity (ex1Weight s) (ex1Gamma s) f| ∂P ≤
            c * (N : ℝ) ^ (-(1 - η) + eps) := by
  obtain ⟨c, hc, hrate⟩ := mae_medianQMC_sub_rate_le_dimIndep
    (φ := stdGaussianDensity) ex1WeightSeq ex1WeightSeq_pos ex1WeightSeq_measurable
    ex1WeightSeq_strongerCondition ex1GammaSeq ex1GammaSeq_pos (by linarith [hη.2]) heps
    (fun _ ↦ gaussianExpFourierConst 1 (1 / 16) η) (fun _ ↦ 1 - η)
    (fun _ ↦ gaussianExpFourierConst_ex1_pos hη) (fun _ ↦ le_rfl)
    (ex1WeightSeq_decay hη) (summable_ex1_cor2_general hη heps) summable_ex1_sobolevL2
  refine ⟨c, hc, fun s N k hN hk hk_log Ω _ P Z Δ hZ hΔ hIndPairs hIndEach f hf ↦ ?_⟩
  let _ := isPositiveWeight_restrict ex1WeightSeq_pos ex1WeightSeq_measurable s
  let _ := isPositiveWeights_restrict ex1GammaSeq_pos s
  let _ := ex1WeightSeq_strongerCondition s
  exact subst_mae_dimIndep (ex1WeightSeq_fin_eq s) (ex1GammaSeq_map_eq s)
    (fun {g} hg ↦ hrate s N k hN hk hk_log hZ hΔ hIndPairs hIndEach hg) hf

end PrimesAndDimIndep

/-! ### Part 4: Erratum 3 on `Eq. (2.6)` (`line 213`) for Example 1 -/

section Erratum3

private lemma not_integrableOn_Ici_of_eventually_ge {f : ℝ → ℝ} {a b c : ℝ} (hc : 0 < c)
    (hge : ∀ t, b ≤ t → c ≤ f t) : ¬ IntegrableOn f (Ici a) volume := by
  intro hf
  have hf' : IntegrableOn f (Ici (max a b)) volume :=
    hf.mono_set (Ici_subset_Ici.mpr (le_max_left a b))
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Ici (max a b)) volume := by
    refine hf'.mono' aestronglyMeasurable_const ((ae_restrict_iff' measurableSet_Ici).mpr ?_)
    refine ae_of_all _ fun t ht ↦ ?_
    have hft : c ≤ f t := hge t ((le_max_right a b).trans (mem_Ici.mp ht))
    rw [Real.norm_of_nonneg hc.le]
    exact hft
  rcases (integrableOn_const_iff).mp hc_int with h0 | hfin
  · simp only [eNorm_eq_zero] at h0; exact hc.ne' h0
  · exact hfin.ne Real.volume_Ici

private lemma sq_expWeight_ex1_le_one {t : ℝ} (ht : 0 ≤ t) :
    (expWeight 1 (1 / 16) t) ^ 2 ≤ 1 := by
  rw [expWeight_apply, one_mul, abs_of_nonneg ht, ← Real.exp_nat_mul]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

private lemma div_sq_expWeight_ex1_ge {num t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c)
    (hnum : c ≤ num) : c ≤ num / (expWeight 1 (1 / 16) t) ^ 2 := by
  have hsq_pos : 0 < (expWeight 1 (1 / 16) t) ^ 2 := sq_pos_of_pos (expWeight_pos one_pos _ t)
  exact (le_div_iff₀ hsq_pos).mpr ((mul_le_of_le_one_right hc.le
    (sq_expWeight_ex1_le_one ht)).trans hnum)

/-- Under `StrongerCondition`, the regularized integrand of `thetaKernel` for Example 1 is
integrable on `ℝ` for every `u ∈ [0, 1]`. -/
theorem integrable_ex1_thetaKernel_integrand (s : ℕ) (j : Fin s) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    Integrable (fun t ↦
      shiftWindow (cdf (densityMeasure stdGaussianDensity) t) u / (ex1Weight s j t) ^ 2) :=
  integrable_thetaKernel_integrand (φ := stdGaussianDensity) (ψ := ex1Weight s) j hu

/-- First improper integral in `Eq. (2.6)` diverges on Example 1 for every `u ∈ (0, 1)`. -/
theorem not_integrableOn_ex1_thetaKernel_term1 {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ¬ IntegrableOn (fun t ↦
        (cdf (densityMeasure stdGaussianDensity) t - u) / (expWeight 1 (1 / 16) t) ^ 2)
      (Ici ((densityMeasure stdGaussianDensity).quantile u)) volume := by
  let c : ℝ := (1 - u) / 2
  have hc : 0 < c := by dsimp [c]; linarith [hu.2]
  have ha : 1 - c < 1 := by linarith
  obtain ⟨b₁, hb₁⟩ := Filter.eventually_atTop.mp
    ((ProbabilityTheory.tendsto_cdf_atTop (gaussianReal 0 1)).eventually (Ici_mem_nhds ha))
  refine not_integrableOn_Ici_of_eventually_ge (b := max b₁ 0) hc fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (le_max_right b₁ 0).trans ht
  have hcdf : 1 - c ≤ cdf (densityMeasure stdGaussianDensity) t := by
    rw [densityMeasure_stdGaussianDensity]
    exact hb₁ t ((le_max_left b₁ 0).trans ht)
  exact div_sq_expWeight_ex1_ge ht0 hc (by dsimp [c] at hcdf ⊢; linarith)

/-- Second improper integral in `Eq. (2.6)` diverges on Example 1 for every `u ∈ (0, 1)`. -/
theorem not_integrableOn_ex1_thetaKernel_term2 {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ¬ IntegrableOn (fun t ↦
        (cdf (densityMeasure stdGaussianDensity) t - 1 + u) / (expWeight 1 (1 / 16) t) ^ 2)
      (Ici ((densityMeasure stdGaussianDensity).quantile (1 - u))) volume := by
  let c : ℝ := u / 2
  have hc : 0 < c := by dsimp [c]; linarith [hu.1]
  have ha : 1 - c < 1 := by linarith
  obtain ⟨b₁, hb₁⟩ := Filter.eventually_atTop.mp
    ((ProbabilityTheory.tendsto_cdf_atTop (gaussianReal 0 1)).eventually (Ici_mem_nhds ha))
  refine not_integrableOn_Ici_of_eventually_ge (b := max b₁ 0) hc fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (le_max_right b₁ 0).trans ht
  have hcdf : 1 - c ≤ cdf (densityMeasure stdGaussianDensity) t := by
    rw [densityMeasure_stdGaussianDensity]
    exact hb₁ t ((le_max_left b₁ 0).trans ht)
  exact div_sq_expWeight_ex1_ge ht0 hc (by dsimp [c] at hcdf ⊢; linarith)

/-- Third improper integral in `Eq. (2.6)` diverges on Example 1. -/
theorem not_integrableOn_ex1_thetaKernel_term3 :
    ¬ Integrable (fun t : ℝ ↦
      (cdf (densityMeasure stdGaussianDensity) t) ^ 2 / (expWeight 1 (1 / 16) t) ^ 2) volume := by
  intro hint
  obtain ⟨b₁, hb₁⟩ := Filter.eventually_atTop.mp
    ((ProbabilityTheory.tendsto_cdf_atTop (gaussianReal 0 1)).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  refine not_integrableOn_Ici_of_eventually_ge (a := 0) (b := max b₁ 0)
    (by norm_num : (0 : ℝ) < 1 / 4) (fun t ht ↦ ?_) hint.integrableOn
  have ht0 : 0 ≤ t := (le_max_right b₁ 0).trans ht
  have hcdf : (1 / 2 : ℝ) ≤ cdf (densityMeasure stdGaussianDensity) t := by
    rw [densityMeasure_stdGaussianDensity]
    exact hb₁ t ((le_max_left b₁ 0).trans ht)
  exact div_sq_expWeight_ex1_ge ht0 (by norm_num) (by nlinarith)

end Erratum3

end Papers.arxiv_2503_05334
