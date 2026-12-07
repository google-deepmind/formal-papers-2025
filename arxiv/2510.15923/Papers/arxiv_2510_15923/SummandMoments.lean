module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_15923.GeneratingFunctions
public import Papers.arxiv_2510_15923.SpectralBinet

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Cast.Field
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Asymptotic Mean and Variance of Summand Counts in $k$-bonacci Vector Representations

This module establishes the Lekkerkerker asymptotic mean expansion
$\mu_n = C_{\mathrm{Lek}} n + d + o(\gamma_1^n)$ and the linear variance expansion
$\sigma_n^2 = C_{\mathrm{var}} n + d_v + o(\gamma_1^n)$ with $C_{\mathrm{var}} > 0$ for the
summand-count random variable $K_n$ on $D_n \setminus D_{n-1}$ (equivalently $X_n$ on $W_{n,k}$),
proved directly from the bivariate generating functions of `GeneratingFunctions` and the
generalized Binet expansion of `SpectralBinet` under standard Lean axioms.

## Main declarations

- **Constants and moment sequences**: `kbonacciVarConst`, `kbonacciVarConst_pos`, `summandMean`,
  `summandVar`, `summandMean_eq_integral`, `summandVar_eq_variance`, `invDeltaCoeff`,
  `subdomModulus`, `subdomModulus_mem_Ioo`.
- **Reduced bivariate identity**: `fixedFirstGF_mul_deltaBivar`.
- **Asymptotic expansions**: `coeff_seriesAk_asymptotic`, `summandMean_expansion`,
  `summandVar_expansion`, `tendsto_summandMean_div_nat`, `summandMean_linear_bound`,
  `tendsto_summandVar_div_nat`, `summandVar_linear_bound`, `eventually_summandVar_pos`.

## Source correspondence

Corresponds to the mean and variance parts of Theorem 1.23 of
`main.tex`, derived via the exact generating-function expressions of
Theorem 3.12.

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_15923

open Filter Asymptotics

/-! ### 1. Variance Constant and Moment Sequences -/

/-- Limiting linear variance constant `C_{\mathrm{var}}(k) = a_1 \sum_{j = 0}^{k - 1}
\lambda_1^{-(j + 1)} (j - (j + 1) C_{\mathrm{Lek}})^2` for `k`-bonacci summand counts. -/
def kbonacciVarConst (k : ℕ) : ℝ :=
  kbonacciBinetCoeff k * ∑ j ∈ Finset.range k,
    ((kbonacciDomRoot k)⁻¹) ^ (j + 1) *
      ((j : ℝ) - ((j : ℝ) + 1) * kbonacciLekkerkerkerConst k) ^ 2

theorem kbonacciVarConst_def (k : ℕ) :
    kbonacciVarConst k =
      kbonacciBinetCoeff k * ∑ j ∈ Finset.range k,
        ((kbonacciDomRoot k)⁻¹) ^ (j + 1) *
          ((j : ℝ) - ((j : ℝ) + 1) * kbonacciLekkerkerkerConst k) ^ 2 := by rfl

/-- Strict positivity `0 < kbonacciVarConst k` for every `k ≥ 2`. -/
theorem kbonacciVarConst_pos {k : ℕ} (hk : 2 ≤ k) : 0 < kbonacciVarConst k := by
  rw [kbonacciVarConst_def]
  have ha1 : 0 < kbonacciBinetCoeff k := (kbonacciBinetCoeff_mem_Ioo hk).1
  have hlek : 0 < kbonacciLekkerkerkerConst k := (kbonacciLekkerkerkerConst_mem_Ioo hk).1
  have hlam : 0 < kbonacciDomRoot k := kbonacciDomRoot_pos hk
  refine mul_pos ha1 <| lt_of_lt_of_le (show 0 < ((kbonacciDomRoot k)⁻¹) ^ (0 + 1) *
      (((0 : ℕ) : ℝ) - (((0 : ℕ) : ℝ) + 1) * kbonacciLekkerkerkerConst k) ^ 2 by
    simp only [Nat.cast_zero, zero_add, one_mul, zero_sub, neg_sq, pow_one]
    exact mul_pos (inv_pos.mpr hlam) (sq_pos_of_pos hlek)) <|
    Finset.single_le_sum
      (f := fun j : ℕ ↦ ((kbonacciDomRoot k)⁻¹) ^ (j + 1) *
        ((j : ℝ) - ((j : ℝ) + 1) * kbonacciLekkerkerkerConst k) ^ 2)
      (fun _ _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) _) (sq_nonneg _))
      (Finset.mem_range.mpr (by omega))

/-- Sequence of means `\mu_n = \mathbb{E}[K_n]` indexed by `n : ℕ` (`0` at `n = 0`). -/
def summandMean (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then ∫ v, shellSummandRV k hk n v ∂(shellProbMeasure k hk n hn) else 0

theorem summandMean_def (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    summandMean k hk n =
      if hn : 1 ≤ n then ∫ v, shellSummandRV k hk n v ∂(shellProbMeasure k hk n hn) else 0 := by
  rfl

/-- Sequence of variances `\sigma_n^2 = \mathrm{Var}(K_n)` indexed by `n : ℕ` (`0` at `n = 0`). -/
def summandVar (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then
    ProbabilityTheory.variance (shellSummandRV k hk n) (shellProbMeasure k hk n hn)
  else 0

theorem summandVar_def (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    summandVar k hk n = if hn : 1 ≤ n then
      ProbabilityTheory.variance (shellSummandRV k hk n) (shellProbMeasure k hk n hn) else 0 := by
  rfl

theorem summandMean_eq_integral {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    summandMean k hk n = ∫ v, shellSummandRV k hk n v ∂(shellProbMeasure k hk n hn) := by
  rw [summandMean_def, dite_eq_left hn]

theorem summandMean_eq_wordIntegral {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    summandMean k hk n = ∫ w, wordOnesRV n k w ∂(wordProbMeasure k hk n hn) := by
  rw [summandMean_eq_integral hk hn, integral_wordOnesRV_eq_shellSummandRV hk hn]

theorem summandVar_eq_variance {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    summandVar k hk n =
      ProbabilityTheory.variance (shellSummandRV k hk n) (shellProbMeasure k hk n hn) := by
  rw [summandVar_def, dite_eq_left hn]

theorem summandVar_eq_wordVariance {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    summandVar k hk n =
      ProbabilityTheory.variance (wordOnesRV n k) (wordProbMeasure k hk n hn) := by
  rw [summandVar_eq_variance hk hn, variance_wordOnesRV_eq_shellSummandRV hk hn]

theorem summandMean_eq_coeff_div {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    summandMean k hk n = PowerSeries.coeff n (seriesBk k) / PowerSeries.coeff n (seriesAk k) := by
  rw [summandMean_eq_integral hk hn, integral_shellSummandRV_eq_coeff_div hk hn]

theorem summandVar_eq_coeff_div {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    summandVar k hk n =
      PowerSeries.coeff n (seriesCk k) / PowerSeries.coeff n (seriesAk k) -
        (PowerSeries.coeff n (seriesBk k) / PowerSeries.coeff n (seriesAk k)) ^ 2 := by
  rw [summandVar_eq_variance hk hn, variance_shellSummandRV_eq_coeff_div hk hn]

/-! ### 2. Reduced Bivariate Identity and Moment Polynomial Numerators -/

private lemma geom_sum_Icc_one {R : Type*} [CommRing R] (u : R) (m : ℕ) :
    (1 - u) * ∑ j ∈ Finset.Icc 1 m, u ^ j = u * (1 - u ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), mul_add, ih, pow_succ]; ring

/-- Reduced bivariate functional equation `F_k^{\mathrm{fix}}(x, y) \Delta_k(x, y) =
\sum_{j = 1}^{k - 1} (x y)^j` in `(Polynomial ℝ)⟦X⟧` (`1 ≤ k`). -/
theorem fixedFirstGF_mul_deltaBivar {k : ℕ} (hk : 1 ≤ k) :
    fixedFirstGF k * DeltaBivar k = ∑ j ∈ Finset.Icc 1 (k - 1), (bivarX * bivarY) ^ j := by
  set U : PowerSeries (Polynomial ℝ) := 1 - bivarX * bivarY
  have hinv : PowerSeries.invOfUnit U 1 * U = 1 := by
    rw [mul_comm]
    exact PowerSeries.mul_invOfUnit U 1 (by simp [U, bivarX_def, bivarY_def])
  have hEq : U * (fixedFirstGF k * DeltaBivar k) =
      U * ∑ j ∈ Finset.Icc 1 (k - 1), (bivarX * bivarY) ^ j := by
    rw [geom_sum_Icc_one (bivarX * bivarY) (k - 1), ← fixedFirstGF_mul_denom_eq hk]; ring
  simpa only [← mul_assoc, hinv, one_mul] using congrArg (PowerSeries.invOfUnit U 1 * ·) hEq

private def polyP0 (k : ℕ) : Polynomial ℝ := ∑ j ∈ Finset.Icc 1 (k - 1), Polynomial.X ^ j
private def polyP1 (k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc 1 (k - 1), Polynomial.C (j : ℝ) * Polynomial.X ^ j
private def polyP2 (k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc 2 (k - 1), Polynomial.C ((j : ℝ) * ((j : ℝ) - 1)) * Polynomial.X ^ j
private def polyD1 (k : ℕ) : Polynomial ℝ :=
  -∑ j ∈ Finset.Icc 1 (k - 1), Polynomial.C (j : ℝ) * Polynomial.X ^ (j + 1)
private def polyD2 (k : ℕ) : Polynomial ℝ :=
  -∑ j ∈ Finset.Icc 2 (k - 1), Polynomial.C ((j : ℝ) * ((j : ℝ) - 1)) * Polynomial.X ^ (j + 1)

private lemma coe_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    ((∑ i ∈ s, f i : Polynomial ℝ) : PowerSeries ℝ) = ∑ i ∈ s, (f i : PowerSeries ℝ) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

private lemma coe_C_nat (j : ℕ) : ((Polynomial.C (j : ℝ) : Polynomial ℝ) : PowerSeries ℝ) = j := by
  rw [Polynomial.coe_C, map_natCast]

private lemma coe_C_nat_mul_pred (j : ℕ) :
    ((Polynomial.C ((j : ℝ) * ((j : ℝ) - 1)) : Polynomial ℝ) : PowerSeries ℝ) =
      (j : PowerSeries ℝ) * ((j : PowerSeries ℝ) - 1) := by
  rw [Polynomial.coe_C, map_mul, map_sub, map_one, map_natCast]

private lemma sum_Icc_pred_eq {M : Type*} [AddCommMonoid M] {a : ℕ} (ha : 1 ≤ a) (b : ℕ)
    (f : ℕ → M) : ∑ j ∈ Finset.Icc (a + 1) b, f (j - 1) = ∑ j ∈ Finset.Icc a (b - 1), f j :=
  Finset.sum_nbij' (· - 1) (· + 1)
    (fun j hj ↦ by have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun j hj ↦ by have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega) (fun _ _ ↦ by omega) fun _ _ ↦ rfl

private lemma sum_Icc_one_eq_range {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 k, f j = ∑ j ∈ Finset.range k, f (j + 1) :=
  Finset.sum_nbij' (· - 1) (· + 1)
    (fun j hj ↦ by have := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega))
    (fun j hj ↦ by have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega) (fun _ _ ↦ by omega) fun j hj ↦ by
      have := (Finset.mem_Icc.mp hj).1; rw [show j - 1 + 1 = j by omega]

private lemma evalYOne_derivY_monomial (a b : ℕ) :
    evalYOne (derivY (bivarX ^ a * bivarY ^ b)) = (b : PowerSeries ℝ) * PowerSeries.X ^ a := by
  rw [derivY_mul, derivY_bivarX_pow, zero_mul, zero_add, derivY_bivarY_pow]
  simp only [map_mul, map_pow, map_natCast, evalYOne_bivarX, evalYOne_bivarY, one_pow, mul_one]
  ring

private lemma evalYOne_derivY2_monomial (a b : ℕ) :
    evalYOne (derivY (derivY (bivarX ^ a * bivarY ^ b))) =
      (b : PowerSeries ℝ) * ((b : PowerSeries ℝ) - 1) * PowerSeries.X ^ a := by
  by_cases hb : b ≤ 1
  · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp [derivY_mul]
  · rw [derivY_mul, derivY_bivarX_pow, zero_mul, zero_add, derivY_bivarY_pow,
      show bivarX ^ a * ((b : PowerSeries (Polynomial ℝ)) * bivarY ^ (b - 1)) =
        ((b : PowerSeries (Polynomial ℝ)) * bivarX ^ a) * bivarY ^ (b - 1) by ring,
      derivY_mul, derivY_mul, derivY_natCast, zero_mul, derivY_bivarX_pow, mul_zero, add_zero,
      zero_mul, zero_add, derivY_bivarY_pow]
    simp only [map_mul, map_pow, map_natCast, evalYOne_bivarX, evalYOne_bivarY, one_pow, mul_one]
    rw [show ((b - 1 : ℕ) : PowerSeries ℝ) = (b : PowerSeries ℝ) - 1 by
      conv_rhs => rw [show b = (b - 1) + 1 by omega]
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]]; ring

private lemma evalYOne_derivs_runSum_and_delta (k : ℕ) :
    let P := ∑ j ∈ Finset.Icc 1 (k - 1), (bivarX * bivarY) ^ j
    evalYOne P = (polyP0 k : PowerSeries ℝ) ∧ evalYOne (derivY P) = (polyP1 k : PowerSeries ℝ) ∧
    evalYOne (derivY (derivY P)) = (polyP2 k : PowerSeries ℝ) ∧
    evalYOne (derivY (DeltaBivar k)) = (polyD1 k : PowerSeries ℝ) ∧
    evalYOne (derivY (derivY (DeltaBivar k))) = (polyD2 k : PowerSeries ℝ) := by
  intro P; refine ⟨by rw [polyP0, coe_sum_poly]; simp [P], ?_, ?_, ?_, ?_⟩
  · rw [polyP1, coe_sum_poly]; simp only [P, map_sum, mul_pow, evalYOne_derivY_monomial]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, coe_C_nat]
  · rw [polyP2, coe_sum_poly]; simp only [P, map_sum, mul_pow, evalYOne_derivY2_monomial]
    rw [← Finset.sum_subset (s₁ := Finset.Icc 2 (k - 1)) (fun j hj ↦ by
      have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩)]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, coe_C_nat_mul_pred]
    · intro j hj hnot; have := Finset.mem_Icc.mp hj; rw [Finset.mem_Icc] at hnot
      rw [show j = 1 by omega]; simp
  · rw [DeltaBivar_def, polyD1, Polynomial.coe_neg, coe_sum_poly, map_sub, derivY_one, zero_sub,
      map_neg, map_sum, map_sum]; congr 1
    simp only [evalYOne_derivY_monomial, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      coe_C_nat]
    rw [← Finset.sum_subset (s₁ := Finset.Icc 2 k) (fun j hj ↦ by
      have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩)]
    · exact (Finset.sum_congr rfl fun j hj ↦ by
        have := (Finset.mem_Icc.mp hj).1; rw [show PowerSeries.X ^ j =
          PowerSeries.X ^ (j - 1 + 1) by congr 1; omega]).trans
        (sum_Icc_pred_eq le_rfl k fun j : ℕ ↦ (j : PowerSeries ℝ) * PowerSeries.X ^ (j + 1))
    · intro j hj hnot; have := Finset.mem_Icc.mp hj; rw [Finset.mem_Icc] at hnot
      rw [show j = 1 by omega]; simp
  · rw [DeltaBivar_def, polyD2, Polynomial.coe_neg, coe_sum_poly, map_sub, derivY_one, zero_sub,
      map_neg, map_neg, map_sum, map_sum, map_sum]; congr 1
    simp only [evalYOne_derivY2_monomial, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      coe_C_nat_mul_pred]
    rw [← Finset.sum_subset (s₁ := Finset.Icc 3 k) (fun j hj ↦ by
      have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩)]
    · exact (Finset.sum_congr rfl fun j hj ↦ by
        have := (Finset.mem_Icc.mp hj).1; rw [show PowerSeries.X ^ j =
          PowerSeries.X ^ (j - 1 + 1) by congr 1; omega]).trans
        (sum_Icc_pred_eq (by omega) k fun j : ℕ ↦
          (j : PowerSeries ℝ) * ((j : PowerSeries ℝ) - 1) * PowerSeries.X ^ (j + 1))
    · intro j hj hnot; have := Finset.mem_Icc.mp hj; rw [Finset.mem_Icc] at hnot
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> simp

private lemma deltaPoly_mul_inv (k : ℕ) : DeltaPoly k * (DeltaPoly k)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel (DeltaPoly k) (by simp)

private lemma seriesABC_eq_poly_mul_inv {k : ℕ} (hk : 1 ≤ k) :
    seriesAk k = (polyP0 k : PowerSeries ℝ) * (DeltaPoly k)⁻¹ ∧
    seriesBk k =
      ((-(polyP0 k * polyD1 k) : Polynomial ℝ) : PowerSeries ℝ) * (DeltaPoly k)⁻¹ ^ 2 +
        (polyP1 k : PowerSeries ℝ) * (DeltaPoly k)⁻¹ ∧
    seriesCk k =
      ((Polynomial.C 2 * polyP0 k * polyD1 k ^ 2 : Polynomial ℝ) : PowerSeries ℝ) *
          (DeltaPoly k)⁻¹ ^ 3 +
        ((-(polyP0 k * polyD1 k) - polyP0 k * polyD2 k -
          Polynomial.C 2 * polyP1 k * polyD1 k : Polynomial ℝ) : PowerSeries ℝ) *
          (DeltaPoly k)⁻¹ ^ 2 +
        ((polyP1 k + polyP2 k : Polynomial ℝ) : PowerSeries ℝ) * (DeltaPoly k)⁻¹ := by
  set F := fixedFirstGF k; set V := DeltaBivar k; set u := (DeltaPoly k)⁻¹
  have hFV := fixedFirstGF_mul_deltaBivar hk; have hdu := deltaPoly_mul_inv k
  have hdu2 : DeltaPoly k ^ 2 * u ^ 2 = 1 := by rw [← mul_pow, hdu, one_pow]
  have hdu3 : DeltaPoly k ^ 3 * u ^ 3 = 1 := by rw [← mul_pow, hdu, one_pow]
  obtain ⟨hP0, hP1, hP2, hD1, hD2⟩ := evalYOne_derivs_runSum_and_delta k
  have hA : seriesAk k = (polyP0 k : PowerSeries ℝ) * u := by
    have h0 := congrArg evalYOne hFV
    rw [map_mul, ← seriesAk_def, evalYOne_deltaBivar, hP0] at h0
    linear_combination u * h0 - seriesAk k * hdu
  have hd1 : derivY F * V ^ 2 =
      derivY (∑ j ∈ Finset.Icc 1 (k - 1), (bivarX * bivarY) ^ j) * V -
        (∑ j ∈ Finset.Icc 1 (k - 1), (bivarX * bivarY) ^ j) * derivY V := by
    have hl := congrArg derivY hFV; rw [derivY_mul] at hl
    linear_combination hl * V - hFV * derivY V
  have hB : seriesBk k =
      ((-(polyP0 k * polyD1 k) : Polynomial ℝ) : PowerSeries ℝ) * u ^ 2 +
        (polyP1 k : PowerSeries ℝ) * u := by
    have he := congrArg evalYOne hd1; simp only [map_mul, map_pow, map_sub] at he
    rw [← seriesBk_def, evalYOne_deltaBivar, hP1, hP0, hD1] at he
    simp only [Polynomial.coe_neg, Polynomial.coe_mul]
    linear_combination u ^ 2 * he - seriesBk k * hdu2 + (polyP1 k : PowerSeries ℝ) * u * hdu
  have hd2 : derivY (derivY F) * V ^ 3 =
      derivY (derivY (∑ j ∈ Finset.Icc 1 (k - 1), (bivarX * bivarY) ^ j)) * V ^ 2 -
        (∑ j ∈ Finset.Icc 1 (k - 1), (bivarX * bivarY) ^ j) * derivY (derivY V) * V -
        2 * derivY (∑ j ∈ Finset.Icc 1 (k - 1), (bivarX * bivarY) ^ j) * V * derivY V +
        2 * (∑ j ∈ Finset.Icc 1 (k - 1), (bivarX * bivarY) ^ j) * (derivY V) ^ 2 := by
    have hl2 := congrArg derivY hd1
    rw [derivY_mul, show derivY (V ^ 2) = 2 * V * derivY V by rw [sq, derivY_mul]; ring,
      map_sub, derivY_mul, derivY_mul] at hl2
    linear_combination hl2 * V - 2 * hd1 * derivY V
  refine ⟨hA, hB, ?_⟩
  have he := congrArg evalYOne hd2
  simp only [map_add, map_sub, map_mul, map_pow,
    show evalYOne 2 = 2 from map_ofNat evalYOne 2] at he
  rw [evalYOne_deltaBivar, hP2, hP1, hP0, hD2, hD1] at he
  have hc2 : ((Polynomial.C (2 : ℝ) : Polynomial ℝ) : PowerSeries ℝ) = 2 := by
    simpa using coe_C_nat 2
  rw [seriesCk_def, map_add, ← seriesBk_def, hB]
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_neg, Polynomial.coe_mul,
    Polynomial.coe_pow, hc2]
  linear_combination u ^ 3 * he - evalYOne (derivY (derivY F)) * hdu3 +
    (polyP2 k : PowerSeries ℝ) * u * hdu2 -
    ((polyP0 k : PowerSeries ℝ) * (polyD2 k : PowerSeries ℝ) +
      2 * (polyP1 k : PowerSeries ℝ) * (polyD1 k : PowerSeries ℝ)) * u ^ 2 * hdu

/-! ### 3. Binet Expansion and Cauchy Convolutions of `\Delta_k^{-1}` -/

/-- Power series coefficients `u_n = [x^n] \Delta_k(x)^{-1}` in `ℝ`. -/
def invDeltaCoeff (k n : ℕ) : ℝ := PowerSeries.coeff n (DeltaPoly k)⁻¹
theorem invDeltaCoeff_def (k n : ℕ) :
    invDeltaCoeff k n = PowerSeries.coeff n (DeltaPoly k)⁻¹ := by rfl

/-- Subdominant root modulus `\rho(k) = \|\lambda_2(k)\| \in (0, 1)` for `2 ≤ k`. -/
def subdomModulus {k : ℕ} (hk : 2 ≤ k) : ℝ := ‖kbonacciOrderedRoots hk ⟨1, hk⟩‖
theorem subdomModulus_def {k : ℕ} (hk : 2 ≤ k) :
    subdomModulus hk = ‖kbonacciOrderedRoots hk ⟨1, hk⟩‖ := by rfl

theorem subdomModulus_mem_Ioo {k : ℕ} (hk : 2 ≤ k) :
    0 < subdomModulus hk ∧ subdomModulus hk < 1 := by
  obtain ⟨hinj, hroots, hord⟩ := kbonacciOrderedRoots_spec hk
  obtain ⟨_, hpos, hlt⟩ := orderedRoots_dom_and_subdom hk hinj hroots hord; exact ⟨hpos, hlt⟩

private lemma invDeltaCoeff_rec_general (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    invDeltaCoeff k n =
      ∑ j ∈ Finset.Icc 1 k, if j ≤ n then invDeltaCoeff k (n - j) else 0 := by
  have hmul := congrArg (PowerSeries.coeff n) (deltaPoly_mul_inv k)
  conv_lhs at hmul => enter [2, 1]; rw [DeltaPoly_def]
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega : n ≠ 0),
    Finset.sum_mul, map_sum] at hmul
  rw [invDeltaCoeff_def, sub_eq_zero.mp hmul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [PowerSeries.coeff_X_pow_mul']; rfl

private lemma invDeltaCoeff_binet_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ C > 0, ∀ n : ℕ,
      |invDeltaCoeff k n - kbonacciBinetCoeff k * (kbonacciDomRoot k) ^ n| ≤
        C * (subdomModulus hk) ^ n := by
  obtain ⟨hinj, hroots, hord⟩ := kbonacciOrderedRoots_spec hk
  refine generalized_binet_bound hk hinj hroots hord (by
    rw [invDeltaCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv,
      constantCoeff_deltaPoly, inv_one]) ?_ ?_
  · intro n hn1 hnk
    rw [invDeltaCoeff_rec_general k hn1, ← Finset.sum_subset (s₁ := Finset.Icc 1 n) (fun j hj ↦ by
      have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩)]
    · exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_Icc.mp hj).2
    · intro j hj hnot
      have := Finset.mem_Icc.mp hj; rw [Finset.mem_Icc] at hnot; exact ite_eq_right (by omega)
  · intro n
    rw [invDeltaCoeff_rec_general k (by omega),
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left (by have := (Finset.mem_Icc.mp hj).2; omega)]
    refine Finset.sum_nbij' (fun j ↦ k - j) (fun r ↦ k - r)
      (fun j hj ↦ by have := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega))
      (fun r hr ↦ by have := Finset.mem_range.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega)
      (fun r hr ↦ by have := Finset.mem_range.mp hr; omega) fun j hj ↦ by
        have := Finset.mem_Icc.mp hj; congr 1; omega

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma abs_tsum_tail_le {f g : ℕ → ℝ} (hg : Summable g) (hfg : ∀ n, |f n| ≤ g n) :
    Summable f ∧ ∀ n : ℕ, |∑' m, f m - ∑ m ∈ Finset.range (n + 1), f m| ≤
      ∑' j, g (j + (n + 1)) := by
  have hf : Summable f :=
    Summable.of_norm_bounded hg fun m ↦ by simpa [Real.norm_eq_abs] using hfg m
  refine ⟨hf, fun n ↦ ?_⟩
  rw [show ∑' m, f m - ∑ m ∈ Finset.range (n + 1), f m = ∑' j, f (j + (n + 1)) by
    rw [← hf.sum_add_tsum_nat_add (n + 1)]; ring]
  have hsf : Summable (fun j ↦ f (j + (n + 1))) := hf.comp_injective (add_left_injective (n + 1))
  have hle : |∑' j, f (j + (n + 1))| ≤ ∑' j, |f (j + (n + 1))| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsf.norm
  exact hle.trans (Summable.tsum_le_tsum (fun j ↦ hfg _) hsf.abs
    (hg.comp_injective (add_left_injective _)))

private lemma summable_geom_tail_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {f : ℕ → ℝ}
    {C : ℝ} (hf : ∀ n, |f n| ≤ C * r ^ n) :
    Summable f ∧ ∀ n : ℕ, |∑' m, f m - ∑ m ∈ Finset.range (n + 1), f m| ≤
      (C * r / (1 - r)) * r ^ n := by
  obtain ⟨hs, htail⟩ := abs_tsum_tail_le ((summable_geometric_of_lt_one hr0 hr1).mul_left C) hf
  refine ⟨hs, fun n ↦ (htail n).trans_eq ?_⟩
  rw [show (fun j : ℕ ↦ C * r ^ (j + (n + 1))) = fun j : ℕ ↦ (C * r ^ (n + 1)) * r ^ j by
    ext j; rw [pow_add]; ring, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, pow_succ]; ring

private lemma summable_linear_geom_tail_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {f : ℕ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, |f n| ≤ C * ((n : ℝ) + 1) * r ^ n) :
    Summable f ∧ ∃ D > 0, ∀ n : ℕ, |∑' m, f m - ∑ m ∈ Finset.range (n + 1), f m| ≤
      D * ((n : ℝ) + 1) * r ^ n := by
  have hgeom := summable_geometric_of_lt_one hr0 hr1
  have hlin : Summable (fun m : ℕ ↦ (m : ℝ) * r ^ m) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have hA_sum : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) * r ^ j) := by
    simpa only [add_mul, one_mul] using hlin.add hgeom
  obtain ⟨hs, htail⟩ := abs_tsum_tail_le (by simpa [mul_assoc] using hA_sum.mul_left C) hf
  set A : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) * r ^ j
  have hA_nn : 0 ≤ A := tsum_nonneg fun j ↦ by positivity
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  let D : ℝ := C * r * ((1 - r)⁻¹ + A) + 1
  refine ⟨hs, D, by positivity, fun n ↦ (htail n).trans ?_⟩
  have hsplit : (fun j : ℕ ↦ C * (((j + (n + 1) : ℕ) : ℝ) + 1) * r ^ (j + (n + 1))) =
      fun j : ℕ ↦ (C * r ^ (n + 1) * ((n : ℝ) + 1)) * r ^ j +
        (C * r ^ (n + 1)) * (((j : ℝ) + 1) * r ^ j) := by ext j; push_cast; rw [pow_add]; ring
  rw [hsplit, Summable.tsum_add (hgeom.mul_left _) (hA_sum.mul_left _), tsum_mul_left,
    tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos : 0 ≤ ((n : ℝ) + 1) * r ^ n := by positivity
  have hpow : C * r ^ (n + 1) = C * r * r ^ n := by rw [pow_succ]; ring
  have hA_le : C * r ^ (n + 1) * A ≤ C * r ^ (n + 1) * (((n : ℝ) + 1) * A) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [hpow] at hA_le ⊢; dsimp [A, D] at hA_le ⊢; nlinarith [pow_nonneg hr0 n]

private lemma sum_Icc_rev_range {M : Type*} [AddCommMonoid M] {j N : ℕ}
    (hjN : j ≤ N) (f : ℕ → M) :
    ∑ m ∈ Finset.Icc (N + 1 - j) N, f m = ∑ t ∈ Finset.range j, f (N - t) :=
  Finset.sum_nbij' (fun m ↦ N - m) (fun t ↦ N - t)
    (fun m hm ↦ by have := Finset.mem_Icc.mp hm; exact Finset.mem_range.mpr (by omega))
    (fun t ht ↦ by have := Finset.mem_range.mp ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega)
    (fun t ht ↦ by have := Finset.mem_range.mp ht; omega) fun m hm ↦ by
      have := Finset.mem_Icc.mp hm; rw [show N - (N - m) = m by omega]

private lemma sum_j_inv_pow_domRoot (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * ((kbonacciDomRoot k)⁻¹) ^ j = (kbonacciBinetCoeff k)⁻¹ := by
  rw [kbonacciBinetCoeff_def, one_div, inv_inv]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [zpow_neg, zpow_natCast, inv_pow]

/-- Telescoping evaluation of `S₁(k) = ∑' m, (u_m - a₁ λ₁^m) λ₁^{-m}`. -/
private lemma tsum_binetError_eq {k : ℕ} (hk : 2 ≤ k) :
    (∑' m : ℕ, (invDeltaCoeff k m - kbonacciBinetCoeff k * (kbonacciDomRoot k) ^ m) *
        ((kbonacciDomRoot k)⁻¹) ^ m) =
      (kbonacciBinetCoeff k ^ 2 / 2) *
        ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * ((j : ℝ) - 1) * ((kbonacciDomRoot k)⁻¹) ^ j := by
  set lam := kbonacciDomRoot k; set z := lam⁻¹; set a₁ := kbonacciBinetCoeff k
  set ρ := subdomModulus hk; set r := ρ / lam
  have hlam1 := one_lt_kbonacciDomRoot hk; have hlam_pos := kbonacciDomRoot_pos hk
  have hz_pos : 0 < z := inv_pos.mpr hlam_pos; have ha₁_pos := (kbonacciBinetCoeff_mem_Ioo hk).1
  obtain ⟨hρ_pos, hρ_lt1⟩ := subdomModulus_mem_Ioo hk
  have hr_pos : 0 < r := div_pos hρ_pos hlam_pos
  have hr_lt1 : r < 1 := (div_lt_one hlam_pos).mpr (hρ_lt1.trans hlam1)
  obtain ⟨Ce, _, hCe⟩ := invDeltaCoeff_binet_bound hk
  set e : ℕ → ℝ := fun m ↦ invDeltaCoeff k m - a₁ * lam ^ m
  have he_z : ∀ m : ℕ, |e m * z ^ m| ≤ Ce * r ^ m := fun m ↦ by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hz_pos.le m),
      show r ^ m = ρ ^ m * z ^ m by rw [← mul_pow]; rfl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hCe m) (pow_nonneg hz_pos.le m)
  have hsum_ez := (summable_geom_tail_bound hr_pos.le hr_lt1 he_z).1
  set S₁ := ∑' m : ℕ, e m * z ^ m
  have hsum_z : ∑ j ∈ Finset.Icc 1 k, z ^ j = 1 := by
    rw [sum_Icc_one_eq_range, sum_inv_pow_kbonacciDomRoot hk]
  have hu_decomp : ∀ m : ℕ, invDeltaCoeff k m * z ^ m = a₁ + e m * z ^ m := fun m ↦ by
    have hlamz : lam ^ m * z ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hlam_pos.ne', one_pow]
    dsimp [e]; linear_combination a₁ * hlamz
  have hlim_seq : ∀ N : ℕ, k ≤ N →
      (a₁ / 2) * (∑ j ∈ Finset.Icc 1 k, (j : ℝ) * ((j : ℝ) - 1) * z ^ j) +
      (∑ j ∈ Finset.Icc 1 k, z ^ j * ∑ m ∈ Finset.Icc (N + 1 - j) N, (m : ℝ) * (e m * z ^ m)) -
      (∑ j ∈ Finset.Icc 1 k, (j : ℝ) * z ^ j *
        ∑ m ∈ Finset.range (N + 1 - j), (e m * z ^ m)) = 0 := fun N hNk ↦ by
    have hzero : ∑ n ∈ Finset.range (N + 1), (n : ℝ) * z ^ n * (invDeltaCoeff k n -
        ∑ j ∈ Finset.Icc 1 k, if j ≤ n then invDeltaCoeff k (n - j) else 0) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · rw [invDeltaCoeff_rec_general k (Nat.one_le_iff_ne_zero.mpr hn0), sub_self, mul_zero]
    have h1 : ∑ n ∈ Finset.range (N + 1), (n : ℝ) * z ^ n * invDeltaCoeff k n =
        ∑ j ∈ Finset.Icc 1 k, z ^ j *
          ∑ n ∈ Finset.range (N + 1), (n : ℝ) * (invDeltaCoeff k n * z ^ n) := by
      rw [← Finset.sum_mul, hsum_z, one_mul]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have h2 : ∑ n ∈ Finset.range (N + 1), (n : ℝ) * z ^ n *
          (∑ j ∈ Finset.Icc 1 k, if j ≤ n then invDeltaCoeff k (n - j) else 0) =
        ∑ j ∈ Finset.Icc 1 k, z ^ j * ∑ m ∈ Finset.range (N + 1 - j),
            (((m : ℝ) + (j : ℝ)) * (invDeltaCoeff k m * z ^ m)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ N := le_trans (Finset.mem_Icc.mp hj).2 hNk
      trans ∑ n ∈ Finset.Icc j N, (n : ℝ) * z ^ n * invDeltaCoeff k (n - j)
      · rw [← Finset.sum_subset (s₁ := Finset.Icc j N) (fun n hn ↦ by
          have := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega))]
        · exact Finset.sum_congr rfl fun n hn ↦ by rw [ite_eq_left (Finset.mem_Icc.mp hn).1]
        · intro n hn hnot; have := Finset.mem_range.mp hn; rw [Finset.mem_Icc] at hnot
          rw [ite_eq_right (by omega), mul_zero]
      · refine Finset.sum_nbij' (· - j) (· + j)
          (fun n hn ↦ by have := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega))
          (fun m hm ↦ by
            have := Finset.mem_range.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun n hn ↦ by have := Finset.mem_Icc.mp hn; omega) (fun _ _ ↦ by omega) fun n hn ↦ ?_
        have := Finset.mem_Icc.mp hn
        rw [show (n : ℝ) = ((n - j : ℕ) : ℝ) + (j : ℝ) by exact_mod_cast (by omega : n = n - j + j),
          show z ^ n = z ^ j * z ^ (n - j) by rw [← pow_add, show j + (n - j) = n by omega]]; ring
    simp_rw [mul_sub] at hzero
    rw [Finset.sum_sub_distrib, h1, h2, ← Finset.sum_sub_distrib] at hzero
    have hsplit : ∀ j ∈ Finset.Icc 1 k,
        z ^ j * (∑ n ∈ Finset.range (N + 1), (n : ℝ) * (invDeltaCoeff k n * z ^ n)) -
          z ^ j * (∑ m ∈ Finset.range (N + 1 - j),
            ((m : ℝ) + (j : ℝ)) * (invDeltaCoeff k m * z ^ m)) =
        (a₁ / 2) * ((j : ℝ) * ((j : ℝ) - 1) * z ^ j) +
          z ^ j * ∑ m ∈ Finset.Icc (N + 1 - j) N, (m : ℝ) * (e m * z ^ m) -
          (j : ℝ) * z ^ j * ∑ m ∈ Finset.range (N + 1 - j), e m * z ^ m := fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj; have hj_le : j ≤ N := le_trans hj'.2 hNk
      have hsr : Finset.range (N + 1) = Finset.range (N + 1 - j) ∪ Finset.Icc (N + 1 - j) N := by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (N + 1 - j)) (Finset.Icc (N + 1 - j) N) :=
        Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          have := Finset.mem_range.mp h1; have := Finset.mem_Icc.mp h2; omega
      have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        have : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast (by omega : j - 1 + 1 = j)
        linarith
      have hIcc_sum : ∑ m ∈ Finset.Icc (N + 1 - j) N, (m : ℝ) =
          (j : ℝ) * (N : ℝ) - (j : ℝ) * ((j : ℝ) - 1) / 2 := by
        rw [sum_Icc_rev_range hj_le (fun m ↦ (m : ℝ)),
          Finset.sum_congr rfl fun t ht ↦ show ((N - t : ℕ) : ℝ) = (N : ℝ) - (t : ℝ) by
            have := Finset.mem_range.mp ht
            have : ((N - t : ℕ) : ℝ) + (t : ℝ) = (N : ℝ) := by
              exact_mod_cast (by omega : N - t + t = N)
            linarith,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hR : ((∑ t ∈ Finset.range j, t : ℕ) : ℝ) * 2 = ((j * (j - 1) : ℕ) : ℝ) := by
          exact_mod_cast Finset.sum_range_id_mul_two j
        rw [Nat.cast_sum, Nat.cast_mul, hj1] at hR; linarith
      have h1' : ∑ m ∈ Finset.Icc (N + 1 - j) N, (m : ℝ) * (invDeltaCoeff k m * z ^ m) =
          a₁ * ((j : ℝ) * (N : ℝ) - (j : ℝ) * ((j : ℝ) - 1) / 2) +
            ∑ m ∈ Finset.Icc (N + 1 - j) N, (m : ℝ) * (e m * z ^ m) := by
        simp_rw [hu_decomp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hIcc_sum]; ring
      have h2' : ∑ m ∈ Finset.range (N + 1 - j), (invDeltaCoeff k m * z ^ m) =
          a₁ * ((N : ℝ) - ((j : ℝ) - 1)) + ∑ m ∈ Finset.range (N + 1 - j), e m * z ^ m := by
        simp_rw [hu_decomp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        have hR : ((N + 1 - j : ℕ) : ℝ) + ((j - 1 : ℕ) : ℝ) = (N : ℝ) := by
          exact_mod_cast (by omega : (N + 1 - j) + (j - 1) = N)
        linear_combination a₁ * (hR - hj1)
      rw [hsr, Finset.sum_union hdisj, show ∑ m ∈ Finset.range (N + 1 - j),
          ((m : ℝ) + (j : ℝ)) * (invDeltaCoeff k m * z ^ m) =
          (∑ m ∈ Finset.range (N + 1 - j), (m : ℝ) * (invDeltaCoeff k m * z ^ m)) +
            (j : ℝ) * ∑ m ∈ Finset.range (N + 1 - j), (invDeltaCoeff k m * z ^ m) by
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum], h1', h2']; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hzero; exact hzero
  have hmez : Tendsto (fun m : ℕ ↦ (m : ℝ) * (e m * z ^ m)) atTop (nhds 0) := by
    have hlin : Summable (fun m : ℕ ↦ (m : ℝ) * r ^ m) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_eq_abs, abs_of_nonneg hr_pos.le]; exact hr_lt1)
    refine squeeze_zero_norm (fun m ↦ ?_) (by simpa using hlin.tendsto_atTop_zero.const_mul Ce)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    linarith [mul_le_mul_of_nonneg_left (he_z m) (Nat.cast_nonneg (α := ℝ) m)]
  have htend1 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 k, z ^ j *
      ∑ m ∈ Finset.Icc (N + 1 - j) N, (m : ℝ) * (e m * z ^ m)) atTop (nhds 0) := by
    simpa using tendsto_finset_sum_real (Finset.Icc 1 k) _ (fun _ ↦ 0) fun j _ ↦ by
      suffices h : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (N + 1 - j) N, (m : ℝ) * (e m * z ^ m))
          atTop (nhds 0) by simpa using h.const_mul (z ^ j)
      rw [tendsto_congr' ((eventually_ge_atTop j).mono fun N hNj ↦
        sum_Icc_rev_range hNj fun m ↦ (m : ℝ) * (e m * z ^ m))]
      simpa using tendsto_finset_sum_real (Finset.range j)
        (fun t N ↦ ((N - t : ℕ) : ℝ) * (e (N - t) * z ^ (N - t))) (fun _ ↦ 0) fun t _ ↦
        hmez.comp (tendsto_sub_atTop_nat t)
  have htend2 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * z ^ j *
      ∑ m ∈ Finset.range (N + 1 - j), (e m * z ^ m)) atTop (nhds (a₁⁻¹ * S₁)) := by
    have hsum_jz : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * z ^ j = a₁⁻¹ := sum_j_inv_pow_domRoot k
    simpa [← Finset.sum_mul, hsum_jz] using tendsto_finset_sum_real (Finset.Icc 1 k) _
      (fun j ↦ (j : ℝ) * z ^ j * S₁) fun j _ ↦
        (hsum_ez.hasSum.tendsto_sum_nat.comp
          ((tendsto_sub_atTop_nat j).comp (tendsto_add_atTop_nat 1))).const_mul _
  have hzero_lim :
      (a₁ / 2) * (∑ j ∈ Finset.Icc 1 k, (j : ℝ) * ((j : ℝ) - 1) * z ^ j) + 0 - a₁⁻¹ * S₁ = 0 :=
    tendsto_nhds_unique ((tendsto_const_nhds.add htend1).sub htend2)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun N hNk ↦ (hlim_seq N hNk).symm))
  have haS : a₁ * (a₁⁻¹ * S₁) = S₁ := by rw [← mul_assoc, mul_inv_cancel₀ ha₁_pos.ne', one_mul]
  rw [← haS, show a₁⁻¹ * S₁ = (a₁ / 2) * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * ((j : ℝ) - 1) * z ^ j by
    linarith]; ring

/-- Unified Cauchy convolution transfer for multiplying a simple-pole series `u` with a
linear-times-geometric series `v`. -/
private lemma cauchy_conv_asymptotic {u v : PowerSeries ℝ} {lam ρ a b₁ b₀ Ce Cf : ℝ}
    (hlam_pos : 0 < lam) (hρ_pos : 0 < ρ) (hρ_lt : ρ < lam) (hCe : 0 ≤ Ce) (hCf : 0 ≤ Cf)
    (hu : ∀ n : ℕ, |PowerSeries.coeff n u - a * lam ^ n| ≤ Ce * ρ ^ n)
    (hv : ∀ n : ℕ, |PowerSeries.coeff n v - (b₁ * (n : ℝ) + b₀) * lam ^ n| ≤
      Cf * ((n : ℝ) + 1) * ρ ^ n)
    (m : ℕ) (hvm : ∀ n : ℕ, |PowerSeries.coeff n v - (b₁ * (n : ℝ) + b₀) * lam ^ n| ≤
      Cf * ((n : ℝ) + 1) ^ m * ρ ^ n) :
    let e : ℕ → ℝ := fun i ↦ PowerSeries.coeff i u - a * lam ^ i
    let f : ℕ → ℝ := fun j ↦ PowerSeries.coeff j v - (b₁ * (j : ℝ) + b₀) * lam ^ j
    let Se := ∑' i : ℕ, e i * (lam⁻¹) ^ i
    let Se' := ∑' i : ℕ, (i : ℝ) * (e i * (lam⁻¹) ^ i)
    let Sf := ∑' j : ℕ, f j * (lam⁻¹) ^ j
    ∃ C > 0, ∀ n : ℕ,
      |PowerSeries.coeff n (u * v) -
        ((a * b₁ / 2) * (n : ℝ) ^ 2 + (a * (b₁ / 2 + b₀) + b₁ * Se) * (n : ℝ) +
          (a * b₀ + b₀ * Se - b₁ * Se' + a * Sf)) * lam ^ n| ≤
        C * ((n : ℝ) + 1) ^ (m + 1) * ρ ^ n := by
  intro e f Se Se' Sf; set r := ρ / lam
  have hr_pos : 0 < r := div_pos hρ_pos hlam_pos
  have hr_lt1 : r < 1 := (div_lt_one hlam_pos).mpr hρ_lt
  have he_z : ∀ i : ℕ, |e i * (lam⁻¹) ^ i| ≤ Ce * r ^ i := fun i ↦ by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hlam_pos.le) i),
      show r ^ i = ρ ^ i * (lam⁻¹) ^ i by rw [← mul_pow]; rfl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hu i) (pow_nonneg (inv_nonneg.mpr hlam_pos.le) i)
  have hme_z : ∀ i : ℕ, |(i : ℝ) * (e i * (lam⁻¹) ^ i)| ≤ Ce * ((i : ℝ) + 1) * r ^ i := fun i ↦ by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have : 0 ≤ Ce * r ^ i := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (he_z i) (Nat.cast_nonneg (α := ℝ) i)]
  have hf_z : ∀ j : ℕ, |f j * (lam⁻¹) ^ j| ≤ Cf * ((j : ℝ) + 1) * r ^ j := fun j ↦ by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hlam_pos.le) j),
      show r ^ j = ρ ^ j * (lam⁻¹) ^ j by rw [← mul_pow]; rfl]
    linarith [mul_le_mul_of_nonneg_right (hv j) (pow_nonneg (inv_nonneg.mpr hlam_pos.le) j)]
  obtain ⟨_, htail_e⟩ := summable_geom_tail_bound hr_pos.le hr_lt1 he_z
  obtain ⟨_, D_me, hD_me_pos, htail_me⟩ :=
    summable_linear_geom_tail_bound hr_pos.le hr_lt1 hCe hme_z
  obtain ⟨_, D_f, hD_f_pos, htail_f⟩ := summable_linear_geom_tail_bound hr_pos.le hr_lt1 hCf hf_z
  let M_e : ℝ := Ce * r / (1 - r)
  have hMe : 0 ≤ M_e := by have : 0 < 1 - r := sub_pos.mpr hr_lt1; positivity
  let C : ℝ := (|b₁| + |b₀|) * M_e + |b₁| * D_me + |a| * D_f + Ce * Cf + 1
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i u * PowerSeries.coeff j v)]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i u * PowerSeries.coeff (n - i) v =
        (a * (b₁ * ((n : ℝ) - (i : ℝ)) + b₀)) * lam ^ n +
        lam ^ n * ((b₁ * (n : ℝ) + b₀) * (e i * (lam⁻¹) ^ i) -
          b₁ * ((i : ℝ) * (e i * (lam⁻¹) ^ i))) +
        a * lam ^ n * (f (n - i) * (lam⁻¹) ^ (n - i)) + e i * f (n - i) := fun i hi ↦ by
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := by
      have : ((n - i : ℕ) : ℝ) + (i : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hi_le
      linarith
    have hp1 : lam ^ i * lam ^ (n - i) = lam ^ n := by rw [← pow_add, Nat.add_sub_of_le hi_le]
    have hp2 : lam ^ n * (lam⁻¹) ^ i = lam ^ (n - i) := by
      rw [← hp1, mul_assoc, mul_comm (lam ^ (n - i)), ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hlam_pos.ne', one_pow, one_mul]
    have hp3 : lam ^ n * (lam⁻¹) ^ (n - i) = lam ^ i := by
      rw [← hp1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam_pos.ne', one_pow, mul_one]
    rw [show PowerSeries.coeff i u = a * lam ^ i + e i by dsimp [e]; ring,
      show PowerSeries.coeff (n - i) v = (b₁ * ((n : ℝ) - (i : ℝ)) + b₀) * lam ^ (n - i) +
        f (n - i) by dsimp [f]; rw [hsub]; ring]
    linear_combination a * (b₁ * ((n : ℝ) - (i : ℝ)) + b₀) * hp1 -
      (b₁ * ((n : ℝ) - (i : ℝ)) + b₀) * e i * hp2 - a * f (n - i) * hp3
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hmain : ∑ i ∈ Finset.range (n + 1), a * (b₁ * ((n : ℝ) - (i : ℝ)) + b₀) * lam ^ n =
      ((a * b₁ / 2) * (n : ℝ) ^ 2 + a * (b₁ / 2 + b₀) * (n : ℝ) + a * b₀) * lam ^ n := by
    have htri : ∑ i ∈ Finset.range (n + 1), (i : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      have hR : ((∑ i ∈ Finset.range (n + 1), i : ℕ) : ℝ) * 2 = (((n + 1) * n : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_range_id_mul_two (n + 1)
      rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hR; linarith
    rw [show (∑ i ∈ Finset.range (n + 1), a * (b₁ * ((n : ℝ) - (i : ℝ)) + b₀) * lam ^ n) =
        a * lam ^ n * (∑ _i ∈ Finset.range (n + 1), (b₁ * (n : ℝ) + b₀) -
          b₁ * ∑ i ∈ Finset.range (n + 1), (i : ℝ)) by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, htri]; push_cast; ring
  have hrev3 : ∑ i ∈ Finset.range (n + 1), a * lam ^ n * (f (n - i) * (lam⁻¹) ^ (n - i)) =
      a * lam ^ n * ∑ j ∈ Finset.range (n + 1), f j * (lam⁻¹) ^ j := by
    rw [← Finset.mul_sum, ← Finset.sum_range_reflect (fun j ↦ f j * (lam⁻¹) ^ j) (n + 1)]
    exact congrArg (a * lam ^ n * ·) (Finset.sum_congr rfl fun i _ ↦ by simp)
  have hsplit2 : ∑ i ∈ Finset.range (n + 1),
        lam ^ n * ((b₁ * (n : ℝ) + b₀) * (e i * (lam⁻¹) ^ i) -
          b₁ * ((i : ℝ) * (e i * (lam⁻¹) ^ i))) =
      lam ^ n * ((b₁ * (n : ℝ) + b₀) * ∑ i ∈ Finset.range (n + 1), e i * (lam⁻¹) ^ i -
        b₁ * ∑ i ∈ Finset.range (n + 1), (i : ℝ) * (e i * (lam⁻¹) ^ i)) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmain, hsplit2, hrev3]
  set E₁ := Se - ∑ i ∈ Finset.range (n + 1), e i * (lam⁻¹) ^ i
  set E₁' := Se' - ∑ i ∈ Finset.range (n + 1), (i : ℝ) * (e i * (lam⁻¹) ^ i)
  set Ef := Sf - ∑ j ∈ Finset.range (n + 1), f j * (lam⁻¹) ^ j
  rw [show (((a * b₁ / 2) * (n : ℝ) ^ 2 + a * (b₁ / 2 + b₀) * (n : ℝ) + a * b₀) * lam ^ n +
        lam ^ n * ((b₁ * (n : ℝ) + b₀) * ∑ i ∈ Finset.range (n + 1), e i * (lam⁻¹) ^ i -
          b₁ * ∑ i ∈ Finset.range (n + 1), (i : ℝ) * (e i * (lam⁻¹) ^ i)) +
        a * lam ^ n * ∑ j ∈ Finset.range (n + 1), f j * (lam⁻¹) ^ j +
        ∑ i ∈ Finset.range (n + 1), e i * f (n - i)) -
      ((a * b₁ / 2) * (n : ℝ) ^ 2 + (a * (b₁ / 2 + b₀) + b₁ * Se) * (n : ℝ) +
        (a * b₀ + b₀ * Se - b₁ * Se' + a * Sf)) * lam ^ n =
      -(lam ^ n * (b₁ * (n : ℝ) + b₀) * E₁) + lam ^ n * b₁ * E₁' -
        a * lam ^ n * Ef + ∑ i ∈ Finset.range (n + 1), e i * f (n - i) by dsimp [E₁, E₁', Ef]; ring]
  have hlr : lam ^ n * r ^ n = ρ ^ n := by
    rw [← mul_pow, show lam * r = ρ from mul_div_cancel₀ ρ hlam_pos.ne']
  have hn1_pow : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ (m + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1) (by omega : 1 ≤ m + 1)
  have hscale : ∀ (K x : ℝ), 0 ≤ K → x ≤ K * ((n : ℝ) + 1) * r ^ n →
      lam ^ n * x ≤ K * ((n : ℝ) + 1) ^ (m + 1) * ρ ^ n := fun K x hK hx ↦
    calc lam ^ n * x ≤ lam ^ n * (K * ((n : ℝ) + 1) * r ^ n) := by gcongr
      _ = K * ((n : ℝ) + 1) * ρ ^ n := by linear_combination K * ((n : ℝ) + 1) * hlr
      _ ≤ K * ((n : ℝ) + 1) ^ (m + 1) * ρ ^ n := by gcongr
  have hb1 : |-(lam ^ n * (b₁ * (n : ℝ) + b₀) * E₁)| ≤
      (|b₁| + |b₀|) * M_e * ((n : ℝ) + 1) ^ (m + 1) * ρ ^ n := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hlam_pos.le n), mul_assoc]
    refine hscale _ _ (by positivity) ?_
    have hc : |b₁ * (n : ℝ) + b₀| ≤ (|b₁| + |b₀|) * ((n : ℝ) + 1) := by
      have := abs_add_le (b₁ * (n : ℝ)) b₀
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at this
      nlinarith [abs_nonneg b₁, abs_nonneg b₀]
    calc |b₁ * (n : ℝ) + b₀| * |E₁| ≤ ((|b₁| + |b₀|) * ((n : ℝ) + 1)) * (M_e * r ^ n) := by
          gcongr; exact htail_e n
      _ = (|b₁| + |b₀|) * M_e * ((n : ℝ) + 1) * r ^ n := by ring
  have hb2 : |lam ^ n * b₁ * E₁'| ≤ |b₁| * D_me * ((n : ℝ) + 1) ^ (m + 1) * ρ ^ n := by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hlam_pos.le n), mul_assoc]
    refine hscale _ _ (by positivity) ?_
    calc |b₁| * |E₁'| ≤ |b₁| * (D_me * ((n : ℝ) + 1) * r ^ n) := by gcongr; exact htail_me n
      _ = |b₁| * D_me * ((n : ℝ) + 1) * r ^ n := by ring
  have hb3 : |a * lam ^ n * Ef| ≤ |a| * D_f * ((n : ℝ) + 1) ^ (m + 1) * ρ ^ n := by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hlam_pos.le n),
      show |a| * lam ^ n * |Ef| = lam ^ n * (|a| * |Ef|) by ring]
    refine hscale _ _ (by positivity) ?_
    calc |a| * |Ef| ≤ |a| * (D_f * ((n : ℝ) + 1) * r ^ n) := by gcongr; exact htail_f n
      _ = |a| * D_f * ((n : ℝ) + 1) * r ^ n := by ring
  have hb4 : |∑ i ∈ Finset.range (n + 1), e i * f (n - i)| ≤
      Ce * Cf * ((n : ℝ) + 1) ^ (m + 1) * ρ ^ n := by
    calc |∑ i ∈ Finset.range (n + 1), e i * f (n - i)|
        ≤ ∑ i ∈ Finset.range (n + 1), |e i * f (n - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (n + 1), Ce * Cf * ((n : ℝ) + 1) ^ m * ρ ^ n :=
          Finset.sum_le_sum fun i hi ↦ by
            have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hni : ((n - i : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
              have : ((n - i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i
              linarith
            have hρp : ρ ^ i * ρ ^ (n - i) = ρ ^ n := by rw [← pow_add, Nat.add_sub_of_le hi_le]
            rw [abs_mul]
            calc |e i| * |f (n - i)|
                ≤ (Ce * ρ ^ i) * (Cf * (((n - i : ℕ) : ℝ) + 1) ^ m * ρ ^ (n - i)) :=
                  mul_le_mul (hu i) (hvm (n - i)) (abs_nonneg _) (by positivity)
              _ ≤ (Ce * ρ ^ i) * (Cf * ((n : ℝ) + 1) ^ m * ρ ^ (n - i)) := by gcongr
              _ = Ce * Cf * ((n : ℝ) + 1) ^ m * ρ ^ n := by
                  linear_combination Ce * Cf * ((n : ℝ) + 1) ^ m * hρp
      _ = Ce * Cf * ((n : ℝ) + 1) ^ (m + 1) * ρ ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']; push_cast; ring
  have h1 := abs_add_le
    (-(lam ^ n * (b₁ * (n : ℝ) + b₀) * E₁) + lam ^ n * b₁ * E₁' - a * lam ^ n * Ef)
    (∑ i ∈ Finset.range (n + 1), e i * f (n - i))
  have h2 := abs_sub (-(lam ^ n * (b₁ * (n : ℝ) + b₀) * E₁) + lam ^ n * b₁ * E₁')
    (a * lam ^ n * Ef)
  have h3 := abs_add_le (-(lam ^ n * (b₁ * (n : ℝ) + b₀) * E₁)) (lam ^ n * b₁ * E₁')
  have hpos : 0 ≤ ((n : ℝ) + 1) ^ (m + 1) * ρ ^ n := by positivity
  dsimp [C]; nlinarith

/-! ### 4. Polynomial-Multiplication Transfer and Euler Derivatives -/

private lemma exists_bound_of_eventually_bound {f b : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (hC : 0 < C) (hb : ∀ n, 0 < b n) (hf : ∀ n, N ≤ n → |f n| ≤ C * b n) :
    ∃ C' > 0, ∀ n, |f n| ≤ C' * b n := by
  let C₂ : ℝ := ∑ i ∈ Finset.range N, |f i| / b i
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (hb i).le
  refine ⟨C + C₂, by linarith, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · nlinarith [hf n hn, hb n]
  · have hmul := (div_le_iff₀ (hb n)).mp <| Finset.single_le_sum (f := fun i ↦ |f i| / b i)
      (fun i _ ↦ div_nonneg (abs_nonneg _) (hb i).le) (Finset.mem_range.mpr (by omega : n < N))
    nlinarith [hb n]

private lemma abs_add2_sub_le {a b x y z A B : ℝ} (h1 : |a - x| ≤ A) (h2 : |b - y| ≤ B)
    (hxy : x + y = z) : |a + b - z| ≤ A + B := by
  rw [show a + b - z = (a - x) + (b - y) by linarith]; linarith [abs_add_le (a - x) (b - y)]

private lemma abs_add3_sub_le {a b c x y w z A B C : ℝ} (h1 : |a - x| ≤ A) (h2 : |b - y| ≤ B)
    (h3 : |c - w| ≤ C) (hxyw : x + y + w = z) : |a + b + c - z| ≤ A + B + C := by
  have h12 := abs_add2_sub_le h1 h2 rfl
  exact abs_add2_sub_le h12 h3 hxyw

private def eulerDeriv (R : Polynomial ℝ) : Polynomial ℝ := Polynomial.X * Polynomial.derivative R

private lemma eval_eulerDeriv_eq_sum (R : Polynomial ℝ) (z : ℝ) :
    (eulerDeriv R).eval z =
      ∑ j ∈ Finset.range (R.natDegree + 1), (j : ℝ) * R.coeff j * z ^ j := by
  rw [eulerDeriv, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.derivative_eval,
    Polynomial.sum_over_range' _ _ (R.natDegree + 1) (Nat.lt_succ_self _), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases j with | zero => simp | succ j => rw [Nat.add_sub_cancel, pow_succ']; ring
  · intro m; simp

private lemma eval_eulerDeriv_sq_eq_sum (R : Polynomial ℝ) (z : ℝ) :
    (eulerDeriv (eulerDeriv R)).eval z =
      ∑ j ∈ Finset.range (R.natDegree + 1), (j : ℝ) ^ 2 * R.coeff j * z ^ j := by
  have hdeg : (eulerDeriv R).natDegree ≤ R.natDegree := by
    rw [eulerDeriv]; by_cases h0 : Polynomial.derivative R = 0
    · simp [h0]
    · rw [Polynomial.natDegree_X_mul h0]; have hd := Polynomial.natDegree_derivative_le R
      cases hR : R.natDegree with
      | zero =>
        rw [Polynomial.eq_C_of_natDegree_eq_zero hR, Polynomial.derivative_C] at h0; cases h0 rfl
      | succ _ => omega
  have hcoeff : ∀ j, (eulerDeriv R).coeff j = (j : ℝ) * R.coeff j := fun j ↦ by
    cases j with
    | zero => simp [eulerDeriv]
    | succ j =>
      rw [eulerDeriv, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
  rw [eval_eulerDeriv_eq_sum (eulerDeriv R) z,
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg))]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j]; ring
  · intro j _ hnot
    rw [(eulerDeriv R).coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hnot; omega),
      mul_zero, zero_mul]

private lemma coeff_poly_mul_asymptotic {f : PowerSeries ℝ} {lam ρ : ℝ}
    (hlam_pos : 0 < lam) (hρ_pos : 0 < ρ) {m : ℕ} {α₂ α₁ α₀ C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n : ℕ, |PowerSeries.coeff n f - (α₂ * (n : ℝ) ^ 2 + α₁ * (n : ℝ) + α₀) * lam ^ n| ≤
      C * ((n : ℝ) + 1) ^ m * ρ ^ n)
    (R : Polynomial ℝ) :
    let z := lam⁻¹
    let β₂ := α₂ * R.eval z
    let β₁ := α₁ * R.eval z - 2 * α₂ * (eulerDeriv R).eval z
    let β₀ := α₀ * R.eval z - α₁ * (eulerDeriv R).eval z + α₂ * (eulerDeriv (eulerDeriv R)).eval z
    ∃ C' > 0, ∀ n : ℕ,
      |PowerSeries.coeff n ((R : PowerSeries ℝ) * f) -
        (β₂ * (n : ℝ) ^ 2 + β₁ * (n : ℝ) + β₀) * lam ^ n| ≤
        C' * ((n : ℝ) + 1) ^ m * ρ ^ n := by
  intro z β₂ β₁ β₀; set d := R.natDegree
  set P : ℕ → ℝ := fun n ↦ (α₂ * (n : ℝ) ^ 2 + α₁ * (n : ℝ) + α₀) * lam ^ n
  let C₁ : ℝ := C * (∑ j ∈ Finset.range (d + 1), |R.coeff j| * (ρ⁻¹) ^ j) + 1
  simpa only [mul_assoc] using exists_bound_of_eventually_bound
    (b := fun n ↦ ((n : ℝ) + 1) ^ m * ρ ^ n) (N := d) (by positivity : 0 < C₁)
    (fun n ↦ by positivity) fun n hn ↦ by
      have hcoeff_mul : PowerSeries.coeff n ((R : PowerSeries ℝ) * f) =
          ∑ j ∈ Finset.range (d + 1), R.coeff j * PowerSeries.coeff (n - j) f := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i (R : PowerSeries ℝ) * PowerSeries.coeff j f),
          ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))]
        · exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_coe]
        · intro j _ hnot
          rw [Polynomial.coeff_coe,
            R.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hnot; omega), zero_mul]
      have hmain_eq : (β₂ * (n : ℝ) ^ 2 + β₁ * (n : ℝ) + β₀) * lam ^ n =
          ∑ j ∈ Finset.range (d + 1), R.coeff j * P (n - j) := by
        have hterm : ∀ j ∈ Finset.range (d + 1), R.coeff j * P (n - j) =
            (α₂ * (n : ℝ) ^ 2 + α₁ * (n : ℝ) + α₀) * lam ^ n * (R.coeff j * z ^ j) +
            (-2 * α₂ * (n : ℝ) - α₁) * lam ^ n * ((j : ℝ) * R.coeff j * z ^ j) +
            α₂ * lam ^ n * ((j : ℝ) ^ 2 * R.coeff j * z ^ j) := fun j hj ↦ by
          have hj_le : j ≤ n := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hn
          have hsub : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
            have : ((n - j : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel hj_le
            linarith
          have hpow : lam ^ n * z ^ j = lam ^ (n - j) := by
            have h1 : lam ^ (n - j) * lam ^ j = lam ^ n := by
              rw [← pow_add, Nat.sub_add_cancel hj_le]
            rw [← h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam_pos.ne', one_pow, mul_one]
          dsimp [P]; rw [hsub, ← hpow]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Polynomial.eval_eq_sum_range (p := R) z, ← eval_eulerDeriv_eq_sum R z,
          ← eval_eulerDeriv_sq_eq_sum R z]
        dsimp [β₂, β₁, β₀]; ring
      rw [hcoeff_mul, hmain_eq, ← Finset.sum_sub_distrib]
      calc |∑ j ∈ Finset.range (d + 1), (R.coeff j * PowerSeries.coeff (n - j) f -
              R.coeff j * P (n - j))|
          ≤ ∑ j ∈ Finset.range (d + 1), |R.coeff j * PowerSeries.coeff (n - j) f -
              R.coeff j * P (n - j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (d + 1),
              |R.coeff j| * (C * ((n : ℝ) + 1) ^ m * ((ρ⁻¹) ^ j * ρ ^ n)) :=
            Finset.sum_le_sum fun j hj ↦ by
              have hj_le : j ≤ n := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hn
              have hnj : ((n - j : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
                have : ((n - j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n j
                linarith
              have hpow_ρ : ρ ^ (n - j) = (ρ⁻¹) ^ j * ρ ^ n := by
                have h1 : ρ ^ j * ρ ^ (n - j) = ρ ^ n := by rw [← pow_add, Nat.add_sub_of_le hj_le]
                rw [← h1, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ_pos.ne', one_pow, one_mul]
              rw [← mul_sub, abs_mul]
              calc |R.coeff j| * |PowerSeries.coeff (n - j) f - P (n - j)|
                  ≤ |R.coeff j| * (C * (((n - j : ℕ) : ℝ) + 1) ^ m * ρ ^ (n - j)) :=
                    mul_le_mul_of_nonneg_left (hf (n - j)) (abs_nonneg _)
                _ ≤ |R.coeff j| * (C * ((n : ℝ) + 1) ^ m * ρ ^ (n - j)) := by gcongr
                _ = |R.coeff j| * (C * ((n : ℝ) + 1) ^ m * ((ρ⁻¹) ^ j * ρ ^ n)) := by rw [hpow_ρ]
        _ = (C * ∑ j ∈ Finset.range (d + 1), |R.coeff j| * (ρ⁻¹) ^ j) *
              (((n : ℝ) + 1) ^ m * ρ ^ n) := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ C₁ * (((n : ℝ) + 1) ^ m * ρ ^ n) := by
            have : 0 ≤ ((n : ℝ) + 1) ^ m * ρ ^ n := by positivity
            dsimp [C₁]; nlinarith

/-! ### 5. Evaluation of Moment Polynomials and Abstract Algebraic Identities -/

private lemma eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (z : ℝ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := map_sum (Polynomial.evalRingHom z) f s

private lemma eval_polyP0_inv_domRoot {k : ℕ} (hk : 2 ≤ k) :
    (polyP0 k).eval (kbonacciDomRoot k)⁻¹ = kbonacciDomRoot k - 1 := by
  set lam := kbonacciDomRoot k; set z := lam⁻¹; have hlam_pos := kbonacciDomRoot_pos hk
  have hsum := sum_inv_pow_kbonacciDomRoot hk
  have hP0 : (polyP0 k).eval z = ∑ j ∈ Finset.range (k - 1), z ^ (j + 1) := by
    rw [polyP0, eval_sum_poly]; simp only [Polynomial.eval_pow, Polynomial.eval_X]
    exact sum_Icc_one_eq_range (k - 1) (fun j ↦ z ^ j)
  have hsplit : ∑ j ∈ Finset.range k, z ^ (j + 1) =
      (∑ j ∈ Finset.range (k - 1), z ^ (j + 1)) + z ^ k := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ,
      show k - 1 + 1 = k by omega]
  have hzk : z ^ k = 2 - lam := by
    have hf := sub_one_mul_aeval_kbonacciCharPoly k lam
    rw [aeval_kbonacciDomRoot hk, mul_zero] at hf
    have hp1 : z ^ k * lam ^ (k + 1) = lam := by
      rw [pow_succ', ← mul_assoc, mul_comm (z ^ k), mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hlam_pos.ne', one_pow, mul_one]
    have hp2 : z ^ k * lam ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hlam_pos.ne', one_pow]
    have hmul : z ^ k * (lam ^ (k + 1) - 2 * lam ^ k + 1) = lam - 2 + z ^ k := by
      linear_combination hp1 - 2 * hp2
    linarith [show lam - 2 + z ^ k = 0 by rw [← hmul, ← hf, mul_zero]]
  rw [hP0]; linarith

private lemma sum_j1_range_domRoot (k : ℕ) :
    ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * ((kbonacciDomRoot k)⁻¹) ^ (j + 1) =
      (kbonacciBinetCoeff k)⁻¹ := by
  rw [← sum_j_inv_pow_domRoot k, sum_Icc_one_eq_range]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.cast_add, Nat.cast_one]

private lemma sum_Icc_eq_range_of_zero {a k : ℕ} {f : ℕ → ℝ} (ha1 : 1 ≤ a)
    (ha : ∀ j < a, f j = 0) : ∑ j ∈ Finset.Icc a (k - 1), f j = ∑ j ∈ Finset.range k, f j :=
  Finset.sum_subset
    (fun j hj ↦ by have := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega))
    fun j hj hnot ↦ ha j (by have := Finset.mem_range.mp hj; rw [Finset.mem_Icc] at hnot; omega)

private lemma eval_polyD1_inv_domRoot {k : ℕ} (hk : 2 ≤ k) :
    (polyD1 k).eval (kbonacciDomRoot k)⁻¹ = 1 - (kbonacciBinetCoeff k)⁻¹ := by
  set z := (kbonacciDomRoot k)⁻¹
  have hsum1 := sum_inv_pow_kbonacciDomRoot hk; have hsum_jz := sum_j1_range_domRoot k
  have hD1 : (polyD1 k).eval z = -∑ j ∈ Finset.range k, (j : ℝ) * z ^ (j + 1) := by
    rw [polyD1, Polynomial.eval_neg, eval_sum_poly]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact congrArg Neg.neg
      (sum_Icc_eq_range_of_zero le_rfl fun j hj ↦ by rw [show j = 0 by omega]; simp)
  have hrel : ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * z ^ (j + 1) =
      (∑ j ∈ Finset.range k, (j : ℝ) * z ^ (j + 1)) + ∑ j ∈ Finset.range k, z ^ (j + 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hD1]; linarith

private lemma eulerDeriv_polyP0 (k : ℕ) : eulerDeriv (polyP0 k) = polyP1 k := by
  simp only [eulerDeriv, polyP0, polyP1, map_sum, Polynomial.derivative_X_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 := (Finset.mem_Icc.mp hj).1
  rw [← mul_assoc, mul_comm Polynomial.X (Polynomial.C (j : ℝ)), mul_assoc, ← pow_succ',
    show j - 1 + 1 = j by omega]

private lemma eval_eulerDeriv_polyD1 (k : ℕ) (z : ℝ) :
    (eulerDeriv (polyD1 k)).eval z =
      -∑ j ∈ Finset.range k, (j : ℝ) * ((j : ℝ) + 1) * z ^ (j + 1) := by
  have hed : eulerDeriv (polyD1 k) = -∑ j ∈ Finset.Icc 1 (k - 1),
      Polynomial.C ((j : ℝ) * ((j : ℝ) + 1)) * Polynomial.X ^ (j + 1) := by
    simp only [eulerDeriv, polyD1, Polynomial.derivative_neg, map_sum, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow, mul_neg,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Polynomial.C_mul, Polynomial.C_add,
      Polynomial.C_1, pow_succ']; ring
  rw [hed, Polynomial.eval_neg, eval_sum_poly]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact congrArg Neg.neg
    (sum_Icc_eq_range_of_zero le_rfl fun j hj ↦ by rw [show j = 0 by omega]; simp)

private lemma eval_polyD2 (k : ℕ) (z : ℝ) :
    (polyD2 k).eval z = -∑ j ∈ Finset.range k, (j : ℝ) * ((j : ℝ) - 1) * z ^ (j + 1) := by
  rw [polyD2, Polynomial.eval_neg, eval_sum_poly]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact congrArg Neg.neg (sum_Icc_eq_range_of_zero (by omega) fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp)

private def binetErrorSum (k : ℕ) : ℝ :=
  (kbonacciBinetCoeff k ^ 2 / 2) *
    ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * ((j : ℝ) - 1) * ((kbonacciDomRoot k)⁻¹) ^ j

private def lekConstOffset (k : ℕ) : ℝ :=
  let a₁ := kbonacciBinetCoeff k; let z := (kbonacciDomRoot k)⁻¹
  (1 + 2 * a₁⁻¹ * binetErrorSum k) * kbonacciLekkerkerkerConst k +
    a₁ * (eulerDeriv (polyD1 k)).eval z + a₁ * ((polyP1 k).eval z / (kbonacciDomRoot k - 1))

private lemma varConst_algebraic_identity {k : ℕ} (hk : 2 ≤ k) :
    let a₁ := kbonacciBinetCoeff k; let z := (kbonacciDomRoot k)⁻¹
    let C_Lek := kbonacciLekkerkerkerConst k
    (1 + 2 * a₁⁻¹ * binetErrorSum k) * C_Lek ^ 2 +
      2 * a₁ * C_Lek * (eulerDeriv (polyD1 k)).eval z +
      C_Lek - a₁ * (polyD2 k).eval z = kbonacciVarConst k := by
  intro a₁ z C_Lek
  have ha₁_pos := (kbonacciBinetCoeff_mem_Ioo hk).1
  have hsum_j1 := sum_j1_range_domRoot k
  have hsum_j : ∑ j ∈ Finset.range k, (j : ℝ) * z ^ (j + 1) = a₁⁻¹ * C_Lek := by
    have h1 := sum_inv_pow_kbonacciDomRoot hk
    have hrel : ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * z ^ (j + 1) =
        (∑ j ∈ Finset.range k, (j : ℝ) * z ^ (j + 1)) + ∑ j ∈ Finset.range k, z ^ (j + 1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [show C_Lek = 1 - a₁ from kbonacciLekkerkerkerConst_def k, mul_sub, mul_one,
      inv_mul_cancel₀ ha₁_pos.ne']; linarith
  have hS₁_range : 2 * a₁⁻¹ * binetErrorSum k =
      a₁ * ∑ j ∈ Finset.range k, (j : ℝ) * ((j : ℝ) + 1) * z ^ (j + 1) := by
    have hbij : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * ((j : ℝ) - 1) * z ^ j =
        ∑ j ∈ Finset.range k, (j : ℝ) * ((j : ℝ) + 1) * z ^ (j + 1) := by
      rw [sum_Icc_one_eq_range]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    rw [binetErrorSum, hbij]; dsimp [a₁]; field_simp [ha₁_pos.ne']
  have h1_plus_S : 1 + 2 * a₁⁻¹ * binetErrorSum k =
      a₁ * ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ 2 * z ^ (j + 1) := by
    have h1 : (1 : ℝ) = a₁ * ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * z ^ (j + 1) := by
      rw [hsum_j1, mul_inv_cancel₀ ha₁_pos.ne']
    rw [hS₁_range]; conv_lhs => enter [1]; rw [h1]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hC_sub_D2 : C_Lek - a₁ * (polyD2 k).eval z =
      a₁ * ∑ j ∈ Finset.range k, (j : ℝ) ^ 2 * z ^ (j + 1) := by
    have hC : C_Lek = a₁ * ∑ j ∈ Finset.range k, (j : ℝ) * z ^ (j + 1) := by
      rw [hsum_j, ← mul_assoc, mul_inv_cancel₀ ha₁_pos.ne', one_mul]
    rw [eval_polyD2, mul_neg, sub_neg_eq_add, hC, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1_plus_S, eval_eulerDeriv_polyD1, kbonacciVarConst_def]
  have hlin : ∀ j : ℕ, z ^ (j + 1) * ((j : ℝ) - ((j : ℝ) + 1) * C_Lek) ^ 2 =
      ((j : ℝ) + 1) ^ 2 * z ^ (j + 1) * C_Lek ^ 2 -
        2 * C_Lek * ((j : ℝ) * ((j : ℝ) + 1) * z ^ (j + 1)) + (j : ℝ) ^ 2 * z ^ (j + 1) :=
    fun j ↦ by ring
  have hrhs : a₁ * ∑ j ∈ Finset.range k, z ^ (j + 1) * ((j : ℝ) - ((j : ℝ) + 1) * C_Lek) ^ 2 =
      a₁ * (∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ 2 * z ^ (j + 1)) * C_Lek ^ 2 +
        2 * a₁ * C_Lek * (-∑ j ∈ Finset.range k, (j : ℝ) * ((j : ℝ) + 1) * z ^ (j + 1)) +
        a₁ * ∑ j ∈ Finset.range k, (j : ℝ) ^ 2 * z ^ (j + 1) := by
    simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]; ring
  rw [hrhs, ← hC_sub_D2]; ring

private lemma seriesBk_coeff_algebra {a₁ lam C_Lek S₁ P1 D1 dD1 : ℝ}
    (ha₁ : a₁ ≠ 0) (hlam : lam - 1 ≠ 0) (hD1 : a₁ * D1 = -C_Lek) (hC : C_Lek = 1 - a₁) :
    let d := (1 + 2 * a₁⁻¹ * S₁) * C_Lek + a₁ * dD1 + a₁ * (P1 / (lam - 1))
    (a₁ ^ 2 * (-((lam - 1) * D1)) = a₁ * (lam - 1) * C_Lek) ∧
    ((a₁ ^ 2 + 2 * a₁ * S₁) * (-((lam - 1) * D1)) -
        a₁ ^ 2 * (-(P1 * D1 + (lam - 1) * dD1)) + a₁ * P1 = a₁ * (lam - 1) * d) := by
  intro d; have hD1_eq : D1 = -C_Lek / a₁ := by rw [eq_div_iff ha₁, mul_comm, hD1]
  refine ⟨by rw [hD1_eq]; field_simp [ha₁], ?_⟩
  dsimp [d]; rw [hD1_eq, hC]; field_simp [ha₁, hlam]; ring

private lemma seriesCk_coeff_algebra {a₁ lam C_Lek S₁ P1 D1 D2 dD1 C_var : ℝ}
    (ha₁ : a₁ ≠ 0) (hlam : lam - 1 ≠ 0) (hD1 : a₁ * D1 = -C_Lek) (hC : C_Lek = 1 - a₁)
    (hvar : (1 + 2 * a₁⁻¹ * S₁) * C_Lek ^ 2 + 2 * a₁ * C_Lek * dD1 + C_Lek - a₁ * D2 = C_var) :
    let d := (1 + 2 * a₁⁻¹ * S₁) * C_Lek + a₁ * dD1 + a₁ * (P1 / (lam - 1))
    let q2 := a₁ ^ 3 / 2; let q1 := (3 / 2) * a₁ ^ 3 + 3 * a₁ ^ 2 * S₁
    let R3 := 2 * (lam - 1) * D1 ^ 2
    let dR3 := 2 * P1 * D1 ^ 2 + 4 * (lam - 1) * D1 * dD1
    let R2 := -(lam - 1) * D1 - (lam - 1) * D2 - 2 * P1 * D1
    (q2 * R3 = a₁ * (lam - 1) * C_Lek ^ 2) ∧
    (q1 * R3 - 2 * q2 * dR3 + a₁ ^ 2 * R2 = a₁ * (lam - 1) * (2 * C_Lek * d + C_var)) := by
  intro d q2 q1 R3 dR3 R2
  have hD1_eq : D1 = -C_Lek / a₁ := by rw [eq_div_iff ha₁, mul_comm, hD1]
  refine ⟨by dsimp [q2, R3]; rw [hD1_eq]; field_simp [ha₁], ?_⟩
  rw [← hvar]; dsimp [d, q1, q2, R3, dR3, R2]; rw [hD1_eq, hC]; field_simp [ha₁, hlam]; ring

/-! ### 6. Asymptotic Expansions for `A_k`, `B_k`, `C_k`, Mean `\mu_n`, and Variance `\sigma_n^2` -/

/-- Exact leading asymptotic `[x^n] A_k(x) = a_1 (\lambda_1 - 1) \lambda_1^n + O(\rho^n)`. -/
theorem coeff_seriesAk_asymptotic {k : ℕ} (hk : 2 ≤ k) :
    ∃ C > 0, ∀ n : ℕ,
      |PowerSeries.coeff n (seriesAk k) -
        kbonacciBinetCoeff k * (kbonacciDomRoot k - 1) * (kbonacciDomRoot k) ^ n| ≤
        C * (subdomModulus hk) ^ n := by
  obtain ⟨Ce, hCe_pos, hCe⟩ := invDeltaCoeff_binet_bound hk
  obtain ⟨C', hC'_pos, hC'⟩ := coeff_poly_mul_asymptotic (kbonacciDomRoot_pos hk)
    (subdomModulus_mem_Ioo hk).1 hCe_pos.le
    (fun n ↦ by simpa [invDeltaCoeff_def] using hCe n : ∀ n,
      |PowerSeries.coeff n (DeltaPoly k)⁻¹ -
        (0 * (n : ℝ) ^ 2 + 0 * (n : ℝ) + kbonacciBinetCoeff k) * (kbonacciDomRoot k) ^ n| ≤
        Ce * ((n : ℝ) + 1) ^ 0 * (subdomModulus hk) ^ n) (polyP0 k)
  refine ⟨C', hC'_pos, fun n ↦ ?_⟩
  rw [(seriesABC_eq_poly_mul_inv (by omega)).1]; simpa [eval_polyP0_inv_domRoot hk] using hC' n

private lemma invDelta_pow_asymptotics {k : ℕ} (hk : 2 ≤ k) :
    let a₁ := kbonacciBinetCoeff k; let lam := kbonacciDomRoot k
    let ρ := subdomModulus hk; let S₁ := binetErrorSum k
    ∃ C₁ C₂ C₃ K₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      (∀ n : ℕ, |PowerSeries.coeff n (DeltaPoly k)⁻¹ -
        (0 * (n : ℝ) ^ 2 + 0 * (n : ℝ) + a₁) * lam ^ n| ≤ C₁ * ((n : ℝ) + 1) ^ 0 * ρ ^ n) ∧
      (∀ n : ℕ, |PowerSeries.coeff n ((DeltaPoly k)⁻¹ ^ 2) -
        (0 * (n : ℝ) ^ 2 + a₁ ^ 2 * (n : ℝ) + (a₁ ^ 2 + 2 * a₁ * S₁)) * lam ^ n| ≤
        C₂ * ((n : ℝ) + 1) ^ 1 * ρ ^ n) ∧
      (∀ n : ℕ, |PowerSeries.coeff n ((DeltaPoly k)⁻¹ ^ 3) -
        ((a₁ ^ 3 / 2) * (n : ℝ) ^ 2 + ((3 / 2) * a₁ ^ 3 + 3 * a₁ ^ 2 * S₁) * (n : ℝ) + K₀) *
          lam ^ n| ≤ C₃ * ((n : ℝ) + 1) ^ 2 * ρ ^ n) := by
  intro a₁ lam ρ S₁
  have hlam1 := one_lt_kbonacciDomRoot hk; have hlam_pos := kbonacciDomRoot_pos hk
  obtain ⟨hρ_pos, hρ_lt1⟩ := subdomModulus_mem_Ioo hk
  obtain ⟨Ce, hCe_pos, hu_raw⟩ := invDeltaCoeff_binet_bound hk
  have hu : ∀ n : ℕ, |PowerSeries.coeff n (DeltaPoly k)⁻¹ - a₁ * lam ^ n| ≤ Ce * ρ ^ n :=
    fun n ↦ by simpa [invDeltaCoeff_def] using hu_raw n
  have hu1 : ∀ n : ℕ, |PowerSeries.coeff n (DeltaPoly k)⁻¹ - (0 * (n : ℝ) + a₁) * lam ^ n| ≤
      Ce * ((n : ℝ) + 1) * ρ ^ n := fun n ↦ by
    rw [zero_mul, zero_add]
    have : 0 ≤ Ce * ρ ^ n := by positivity
    nlinarith [hu n, (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)]
  obtain ⟨C₂, hC₂_pos, hC₂_raw⟩ := cauchy_conv_asymptotic hlam_pos hρ_pos (hρ_lt1.trans hlam1)
    hCe_pos.le hCe_pos.le hu hu1 0 (fun n ↦ by simpa using hu n)
  have hS₁ : ∑' i : ℕ, (PowerSeries.coeff i (DeltaPoly k)⁻¹ - a₁ * lam ^ i) * (lam⁻¹) ^ i = S₁ :=
    tsum_binetError_eq hk
  have hv2 : ∀ n : ℕ, |PowerSeries.coeff n ((DeltaPoly k)⁻¹ ^ 2) -
      (a₁ ^ 2 * (n : ℝ) + (a₁ ^ 2 + 2 * a₁ * S₁)) * lam ^ n| ≤ C₂ * ((n : ℝ) + 1) * ρ ^ n := by
    intro n; have h := hC₂_raw n
    have hSe : (∑' i : ℕ, (PowerSeries.coeff i (DeltaPoly k)⁻¹ - (0 * (i : ℝ) + a₁) * lam ^ i) *
        (lam⁻¹) ^ i) = S₁ := by simpa only [zero_mul, zero_add] using hS₁
    rw [← sq, hS₁, hSe, pow_one] at h; convert h using 2; ring
  obtain ⟨C₃, hC₃_pos, hC₃_raw⟩ := cauchy_conv_asymptotic hlam_pos hρ_pos (hρ_lt1.trans hlam1)
    hCe_pos.le hC₂_pos.le hu hv2 1 (fun n ↦ by simpa using hv2 n)
  let K₀ := a₁ * (a₁ ^ 2 + 2 * a₁ * S₁) + (a₁ ^ 2 + 2 * a₁ * S₁) * S₁ -
    a₁ ^ 2 * (∑' i : ℕ, (i : ℝ) * ((PowerSeries.coeff i (DeltaPoly k)⁻¹ - a₁ * lam ^ i) *
      (lam⁻¹) ^ i)) +
    a₁ * (∑' j : ℕ, (PowerSeries.coeff j ((DeltaPoly k)⁻¹ ^ 2) -
      (a₁ ^ 2 * (j : ℝ) + (a₁ ^ 2 + 2 * a₁ * S₁)) * lam ^ j) * (lam⁻¹) ^ j)
  refine ⟨Ce, C₂, C₃, K₀, hCe_pos, hC₂_pos, hC₃_pos,
    fun n ↦ by simpa using hu n, fun n ↦ by simpa using hv2 n, fun n ↦ ?_⟩
  have h := hC₃_raw n
  rw [show (DeltaPoly k)⁻¹ * (DeltaPoly k)⁻¹ ^ 2 = (DeltaPoly k)⁻¹ ^ 3 by ring, hS₁] at h
  convert h using 2; dsimp [K₀]; ring

private lemma ha1_mul_eval_polyD1 {k : ℕ} (hk : 2 ≤ k) :
    kbonacciBinetCoeff k * (polyD1 k).eval (kbonacciDomRoot k)⁻¹ =
      -kbonacciLekkerkerkerConst k := by
  rw [eval_polyD1_inv_domRoot hk, kbonacciLekkerkerkerConst_def k, mul_sub, mul_one,
    mul_inv_cancel₀ (kbonacciBinetCoeff_mem_Ioo hk).1.ne']; ring

private lemma coeff_seriesBk_asymptotic {k : ℕ} (hk : 2 ≤ k) :
    let A₀ := kbonacciBinetCoeff k * (kbonacciDomRoot k - 1)
    ∃ CB > 0, ∀ n : ℕ, |PowerSeries.coeff n (seriesBk k) -
      (A₀ * (kbonacciLekkerkerkerConst k * (n : ℝ) + lekConstOffset k)) *
        (kbonacciDomRoot k) ^ n| ≤ CB * ((n : ℝ) + 1) * (subdomModulus hk) ^ n := by
  intro A₀; set a₁ := kbonacciBinetCoeff k; set lam := kbonacciDomRoot k; set z := lam⁻¹
  set ρ := subdomModulus hk; set C_Lek := kbonacciLekkerkerkerConst k; set S₁ := binetErrorSum k
  have hlam1 := one_lt_kbonacciDomRoot hk; have hlam_pos := kbonacciDomRoot_pos hk
  have ha₁_pos := (kbonacciBinetCoeff_mem_Ioo hk).1; obtain ⟨hρ_pos, _⟩ := subdomModulus_mem_Ioo hk
  obtain ⟨C₁, C₂, _, _, hC₁_pos, hC₂_pos, _, hf1, hf2, _⟩ := invDelta_pow_asymptotics hk
  set RB := -(polyP0 k * polyD1 k)
  obtain ⟨KB1, hKB1_pos, hKB1⟩ :=
    coeff_poly_mul_asymptotic hlam_pos hρ_pos hC₁_pos.le hf1 (polyP1 k)
  obtain ⟨KB2, hKB2_pos, hKB2⟩ := coeff_poly_mul_asymptotic hlam_pos hρ_pos hC₂_pos.le hf2 RB
  have hP0z : (polyP0 k).eval z = lam - 1 := eval_polyP0_inv_domRoot hk
  have hRBz : RB.eval z = -((lam - 1) * (polyD1 k).eval z) := by simp [RB, hP0z]
  have hedRBz : (eulerDeriv RB).eval z =
      -((polyP1 k).eval z * (polyD1 k).eval z + (lam - 1) * (eulerDeriv (polyD1 k)).eval z) := by
    have hm : eulerDeriv RB = -(eulerDeriv (polyP0 k) * polyD1 k + polyP0 k * eulerDeriv (polyD1 k))
        := by simp only [RB, eulerDeriv, Polynomial.derivative_neg, Polynomial.derivative_mul]; ring
    rw [hm, eulerDeriv_polyP0]; simp [hP0z]
  obtain ⟨hB1, hB0⟩ := seriesBk_coeff_algebra ha₁_pos.ne' (by linarith : lam - 1 ≠ 0)
    (ha1_mul_eval_polyD1 hk) (kbonacciLekkerkerkerConst_def k) (S₁ := S₁)
    (P1 := (polyP1 k).eval z) (dD1 := (eulerDeriv (polyD1 k)).eval z)
  refine ⟨KB2 + KB1, by positivity, fun n ↦ ?_⟩
  rw [(seriesABC_eq_poly_mul_inv (by omega)).2.1, map_add]
  have h1 := hKB1 n; have h2 := hKB2 n
  simp only [zero_mul, mul_zero, zero_add, sub_zero, add_zero, pow_zero, pow_one, mul_one] at h1 h2
  have h1' : |PowerSeries.coeff n ((polyP1 k : PowerSeries ℝ) * (DeltaPoly k)⁻¹) -
      (a₁ * (polyP1 k).eval z) * lam ^ n| ≤ KB1 * ((n : ℝ) + 1) * ρ ^ n := by
    have : 0 ≤ KB1 * ρ ^ n := by positivity
    nlinarith [h1, (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)]
  rw [show (KB2 + KB1) * ((n : ℝ) + 1) * ρ ^ n =
      KB2 * ((n : ℝ) + 1) * ρ ^ n + KB1 * ((n : ℝ) + 1) * ρ ^ n by ring]
  exact abs_add2_sub_le h2 h1' (by
    rw [hRBz, hedRBz]; dsimp [A₀, lekConstOffset]
    linear_combination (n : ℝ) * lam ^ n * hB1 + lam ^ n * hB0)

private lemma coeff_seriesCk_asymptotic {k : ℕ} (hk : 2 ≤ k) :
    let A₀ := kbonacciBinetCoeff k * (kbonacciDomRoot k - 1)
    ∃ c₀ CC : ℝ, 0 < CC ∧ ∀ n : ℕ,
      |PowerSeries.coeff n (seriesCk k) -
        (A₀ * (kbonacciLekkerkerkerConst k ^ 2 * (n : ℝ) ^ 2 +
          (2 * kbonacciLekkerkerkerConst k * lekConstOffset k + kbonacciVarConst k) * (n : ℝ) +
          c₀)) * (kbonacciDomRoot k) ^ n| ≤ CC * ((n : ℝ) + 1) ^ 2 * (subdomModulus hk) ^ n := by
  intro A₀
  set a₁ := kbonacciBinetCoeff k; set lam := kbonacciDomRoot k; set z := lam⁻¹
  set ρ := subdomModulus hk; set C_Lek := kbonacciLekkerkerkerConst k; set S₁ := binetErrorSum k
  have hlam1 := one_lt_kbonacciDomRoot hk; have hlam_pos := kbonacciDomRoot_pos hk
  have ha₁_pos := (kbonacciBinetCoeff_mem_Ioo hk).1
  have hA₀_pos : 0 < A₀ := mul_pos ha₁_pos (by linarith)
  obtain ⟨hρ_pos, _⟩ := subdomModulus_mem_Ioo hk
  obtain ⟨C₁, C₂, C₃, K₀, hC₁_pos, hC₂_pos, hC₃_pos, hf1, hf2, hf3⟩ := invDelta_pow_asymptotics hk
  set R3 := Polynomial.C 2 * polyP0 k * polyD1 k ^ 2
  set R2 := -(polyP0 k * polyD1 k) - polyP0 k * polyD2 k - Polynomial.C 2 * polyP1 k * polyD1 k
  set R1 := polyP1 k + polyP2 k
  obtain ⟨KC1, hKC1_pos, hKC1⟩ := coeff_poly_mul_asymptotic hlam_pos hρ_pos hC₁_pos.le hf1 R1
  obtain ⟨KC2, hKC2_pos, hKC2⟩ := coeff_poly_mul_asymptotic hlam_pos hρ_pos hC₂_pos.le hf2 R2
  obtain ⟨KC3, hKC3_pos, hKC3⟩ := coeff_poly_mul_asymptotic hlam_pos hρ_pos hC₃_pos.le hf3 R3
  have hP0z : (polyP0 k).eval z = lam - 1 := eval_polyP0_inv_domRoot hk
  have hR3z : R3.eval z = 2 * (lam - 1) * (polyD1 k).eval z ^ 2 := by simp [R3, hP0z]
  have hedR3z : (eulerDeriv R3).eval z =
      2 * (polyP1 k).eval z * (polyD1 k).eval z ^ 2 +
        4 * (lam - 1) * (polyD1 k).eval z * (eulerDeriv (polyD1 k)).eval z := by
    have hm : eulerDeriv R3 = Polynomial.C 2 * (eulerDeriv (polyP0 k) * polyD1 k ^ 2 +
        Polynomial.C 2 * polyP0 k * polyD1 k * eulerDeriv (polyD1 k)) := by
      simp only [R3, eulerDeriv, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_pow, Nat.cast_ofNat, zero_mul, zero_add]; ring
    rw [hm, eulerDeriv_polyP0]; simp [hP0z]; ring
  have hR2z : R2.eval z = -(lam - 1) * (polyD1 k).eval z - (lam - 1) * (polyD2 k).eval z -
      2 * (polyP1 k).eval z * (polyD1 k).eval z := by simp [R2, hP0z]; ring
  obtain ⟨hC2_id, hC1_id⟩ := seriesCk_coeff_algebra ha₁_pos.ne' (by linarith : lam - 1 ≠ 0)
    (ha1_mul_eval_polyD1 hk) (kbonacciLekkerkerkerConst_def k) (varConst_algebraic_identity hk)
    (P1 := (polyP1 k).eval z)
  let q2 := a₁ ^ 3 / 2; let q1 := (3 / 2) * a₁ ^ 3 + 3 * a₁ ^ 2 * S₁
  let b0_tot :=
    (K₀ * R3.eval z - q1 * (eulerDeriv R3).eval z + q2 * (eulerDeriv (eulerDeriv R3)).eval z) +
    ((a₁ ^ 2 + 2 * a₁ * S₁) * R2.eval z - a₁ ^ 2 * (eulerDeriv R2).eval z) + a₁ * R1.eval z
  refine ⟨b0_tot / A₀, KC3 + KC2 + KC1, by positivity, fun n ↦ ?_⟩
  rw [(seriesABC_eq_poly_mul_inv (by omega)).2.2, map_add, map_add]
  have h1 := hKC1 n; have h2 := hKC2 n; have h3 := hKC3 n
  simp only [zero_mul, mul_zero, zero_add, sub_zero, add_zero, pow_zero, pow_one, mul_one] at h1 h2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1' : |PowerSeries.coeff n ((R1 : PowerSeries ℝ) * (DeltaPoly k)⁻¹) -
      (a₁ * R1.eval z) * lam ^ n| ≤ KC1 * ((n : ℝ) + 1) ^ 2 * ρ ^ n := by
    have : 0 ≤ KC1 * ρ ^ n := by positivity
    nlinarith [h1, show (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 by nlinarith only [hn1]]
  have h2' : |PowerSeries.coeff n ((R2 : PowerSeries ℝ) * (DeltaPoly k)⁻¹ ^ 2) -
      (a₁ ^ 2 * R2.eval z * (n : ℝ) + ((a₁ ^ 2 + 2 * a₁ * S₁) * R2.eval z -
        a₁ ^ 2 * (eulerDeriv R2).eval z)) * lam ^ n| ≤ KC2 * ((n : ℝ) + 1) ^ 2 * ρ ^ n := by
    have : 0 ≤ KC2 * ρ ^ n := by positivity
    nlinarith [h2, show (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 by nlinarith only [hn1]]
  rw [show (KC3 + KC2 + KC1) * ((n : ℝ) + 1) ^ 2 * ρ ^ n =
      KC3 * ((n : ℝ) + 1) ^ 2 * ρ ^ n + KC2 * ((n : ℝ) + 1) ^ 2 * ρ ^ n +
        KC1 * ((n : ℝ) + 1) ^ 2 * ρ ^ n by ring]
  refine abs_add3_sub_le h3 h2' h1' ?_
  have hA0c : A₀ * (b0_tot / A₀) = b0_tot := mul_div_cancel₀ b0_tot hA₀_pos.ne'
  have hC2' : q2 * R3.eval z = A₀ * C_Lek ^ 2 := by rw [hR3z]; exact hC2_id
  have hC1' : q1 * R3.eval z - 2 * q2 * (eulerDeriv R3).eval z + a₁ ^ 2 * R2.eval z =
      A₀ * (2 * C_Lek * lekConstOffset k + kbonacciVarConst k) := by
    rw [hR3z, hedR3z, hR2z]; exact hC1_id
  dsimp [b0_tot, q1, q2] at hA0c hC2' hC1' ⊢
  linear_combination (n : ℝ) ^ 2 * lam ^ n * hC2' + (n : ℝ) * lam ^ n * hC1' - lam ^ n * hA0c

private lemma isLittleO_poly_mul_pow_of_lt {r γ : ℝ} (hr0 : 0 ≤ r) (hrγ : r < γ) (hγ : 0 < γ)
    (m : ℕ) : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ m * r ^ n) =o[atTop] (fun n : ℕ ↦ γ ^ n) := by
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards with n hn; exact absurd hn (pow_ne_zero n hγ.ne'))]
  rw [show (fun n : ℕ ↦ ((n : ℝ) + 1) ^ m * r ^ n / γ ^ n) =
      fun n : ℕ ↦ ((n : ℝ) + 1) ^ m * (r / γ) ^ n by ext n; rw [div_pow]; ring]
  rcases eq_or_ne r 0 with rfl | hr_ne
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn; simp [zero_div, zero_pow (by omega : n ≠ 0)]
  · have hsum := summable_pow_mul_geometric_of_norm_lt_one m (by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr0 hγ.le)]; exact (div_lt_one hγ).mpr hrγ)
    have hdiv := (hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).div_const (r / γ)
    rw [zero_div] at hdiv; refine hdiv.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
    rw [pow_succ, Nat.cast_add, Nat.cast_one, ← mul_assoc,
      mul_div_cancel_right₀ _ (div_ne_zero hr_ne hγ.ne')]

private lemma ratio_asymptotic_bound {α β Q : ℕ → ℝ} {r cA cB cQ : ℝ} {m : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hcA : 0 < cA) (hcB : 0 < cB) (hcQ : 0 ≤ cQ)
    (hα : ∀ n, |α n - 1| ≤ cA * r ^ n) (hβ : ∀ n, |β n - Q n| ≤ cB * ((n : ℝ) + 1) ^ m * r ^ n)
    (hQ : ∀ n, |Q n| ≤ cQ * ((n : ℝ) + 1) ^ m) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |β n / α n - Q n| ≤ C * ((n : ℝ) + 1) ^ m * r ^ n := by
  have ht0 : Tendsto (fun n : ℕ ↦ cA * r ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul cA
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp ht0).2 (1 / 2) (by norm_num))
  obtain ⟨C', hC'_pos, hC'⟩ := exists_bound_of_eventually_bound
    (f := fun n ↦ β n / α n - Q n) (b := fun n ↦ ((n : ℝ) + 1) ^ m * r ^ n) (N := max N₀ 1)
    (C := 2 * (cB + cQ * cA) + 1) (by positivity) (fun n ↦ by positivity) fun n hn ↦ by
      have hα_ge : (1 / 2 : ℝ) ≤ α n := by
        linarith [(abs_sub_le_iff.mp (hα n)).2, hN₀ n (le_trans (le_max_left _ _) hn)]
      have hα_pos : 0 < α n := by linarith
      rw [show β n / α n - Q n = ((β n - Q n) - Q n * (α n - 1)) / α n by
        field_simp [hα_pos.ne']; ring, abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos]
      have hnum : |(β n - Q n) - Q n * (α n - 1)| ≤
          (cB + cQ * cA) * (((n : ℝ) + 1) ^ m * r ^ n) := by
        calc |(β n - Q n) - Q n * (α n - 1)| ≤ |β n - Q n| + |Q n| * |α n - 1| := by
              rw [← abs_mul]; exact abs_sub _ _
          _ ≤ cB * ((n : ℝ) + 1) ^ m * r ^ n + (cQ * ((n : ℝ) + 1) ^ m) * (cA * r ^ n) :=
              add_le_add (hβ n) (mul_le_mul (hQ n) (hα n) (abs_nonneg _) (by positivity))
          _ = (cB + cQ * cA) * (((n : ℝ) + 1) ^ m * r ^ n) := by ring
      have : 0 ≤ (cB + cQ * cA) * (((n : ℝ) + 1) ^ m * r ^ n) := by positivity
      have : 0 ≤ ((n : ℝ) + 1) ^ m * r ^ n := by positivity
      nlinarith
  exact ⟨C', hC'_pos, fun n _ ↦ by simpa [mul_assoc] using hC' n⟩

private lemma norm_div_geom_bound {s : PowerSeries ℝ} {Q : ℕ → ℝ} {A₀ lam ρ C : ℝ} {m : ℕ}
    (hA₀ : 0 < A₀) (hlam : 0 < lam)
    (hs : ∀ n, |PowerSeries.coeff n s - (A₀ * Q n) * lam ^ n| ≤ C * ((n : ℝ) + 1) ^ m * ρ ^ n) :
    ∀ n, |PowerSeries.coeff n s / (A₀ * lam ^ n) - Q n| ≤
      (C / A₀) * ((n : ℝ) + 1) ^ m * (ρ / lam) ^ n := fun n ↦ by
  have hd : 0 < A₀ * lam ^ n := by positivity
  have hlr : (ρ / lam) ^ n * lam ^ n = ρ ^ n := by rw [← mul_pow, div_mul_cancel₀ ρ hlam.ne']
  rw [show PowerSeries.coeff n s / (A₀ * lam ^ n) - Q n =
    (PowerSeries.coeff n s - (A₀ * Q n) * lam ^ n) / (A₀ * lam ^ n) by field_simp [hd.ne'],
    abs_div, abs_of_pos hd, div_le_iff₀ hd]
  calc |PowerSeries.coeff n s - (A₀ * Q n) * lam ^ n| ≤ C * ((n : ℝ) + 1) ^ m * ρ ^ n := hs n
    _ = C / A₀ * ((n : ℝ) + 1) ^ m * (ρ / lam) ^ n * (A₀ * lam ^ n) := by
        rw [← hlr]; field_simp [hA₀.ne']

private lemma subdom_div_domRoot_mem_Ioo {k : ℕ} (hk : 2 ≤ k) :
    0 < subdomModulus hk / kbonacciDomRoot k ∧ subdomModulus hk / kbonacciDomRoot k < 1 :=
  ⟨div_pos (subdomModulus_mem_Ioo hk).1 (kbonacciDomRoot_pos hk),
   (div_lt_one (kbonacciDomRoot_pos hk)).mpr
     ((subdomModulus_mem_Ioo hk).2.trans (one_lt_kbonacciDomRoot hk))⟩

private lemma summandMean_and_var_quantitative {k : ℕ} (hk : 2 ≤ k) :
    ∃ d d_v C_m C_v : ℝ, 0 < C_m ∧ 0 < C_v ∧
      (∀ n : ℕ, 1 ≤ n →
        |summandMean k hk n - (kbonacciLekkerkerkerConst k * (n : ℝ) + d)| ≤
          C_m * ((n : ℝ) + 1) ^ 1 * (subdomModulus hk / kbonacciDomRoot k) ^ n) ∧
      (∀ n : ℕ, 1 ≤ n →
        |summandVar k hk n - (kbonacciVarConst k * (n : ℝ) + d_v)| ≤
          C_v * ((n : ℝ) + 1) ^ 2 * (subdomModulus hk / kbonacciDomRoot k) ^ n) := by
  set a₁ := kbonacciBinetCoeff k; set lam := kbonacciDomRoot k; set r := subdomModulus hk / lam
  set C_Lek := kbonacciLekkerkerkerConst k; set C_var := kbonacciVarConst k
  set A₀ := a₁ * (lam - 1); set d := lekConstOffset k
  have hlam_pos := kbonacciDomRoot_pos hk
  have hA₀_pos : 0 < A₀ :=
    mul_pos (kbonacciBinetCoeff_mem_Ioo hk).1 (by linarith [one_lt_kbonacciDomRoot hk])
  have hC_Lek_pos := (kbonacciLekkerkerkerConst_mem_Ioo hk).1
  obtain ⟨hr_pos, hr_lt1⟩ := subdom_div_domRoot_mem_Ioo hk
  obtain ⟨CA, hCA_pos, hCA⟩ := coeff_seriesAk_asymptotic hk
  obtain ⟨CB, hCB_pos, hCB⟩ := coeff_seriesBk_asymptotic hk
  obtain ⟨c₀, CC, hCC_pos, hCC⟩ := coeff_seriesCk_asymptotic hk
  set α : ℕ → ℝ := fun n ↦ PowerSeries.coeff n (seriesAk k) / (A₀ * lam ^ n)
  set β : ℕ → ℝ := fun n ↦ PowerSeries.coeff n (seriesBk k) / (A₀ * lam ^ n)
  set γ : ℕ → ℝ := fun n ↦ PowerSeries.coeff n (seriesCk k) / (A₀ * lam ^ n)
  set Q₂ : ℕ → ℝ := fun n ↦ C_Lek ^ 2 * (n : ℝ) ^ 2 + (2 * C_Lek * d + C_var) * (n : ℝ) + c₀
  have hα : ∀ n, |α n - 1| ≤ (CA / A₀) * r ^ n := fun n ↦ by
    simpa using norm_div_geom_bound (Q := fun _ ↦ 1) (m := 0) hA₀_pos hlam_pos
      (fun m ↦ by simpa [A₀] using hCA m) n
  have hβ : ∀ n, |β n - (C_Lek * (n : ℝ) + d)| ≤ (CB / A₀) * ((n : ℝ) + 1) ^ 1 * r ^ n :=
    norm_div_geom_bound (m := 1) hA₀_pos hlam_pos (fun m ↦ by simpa using hCB m)
  have hγ : ∀ n, |γ n - Q₂ n| ≤ (CC / A₀) * ((n : ℝ) + 1) ^ 2 * r ^ n :=
    norm_div_geom_bound (m := 2) hA₀_pos hlam_pos hCC
  have hQ₁ : ∀ n : ℕ, |C_Lek * (n : ℝ) + d| ≤ (C_Lek + |d|) * ((n : ℝ) + 1) ^ 1 := fun n ↦ by
    have h1 := abs_add_le (C_Lek * (n : ℝ)) d
    rw [abs_of_nonneg (by positivity : 0 ≤ C_Lek * (n : ℝ))] at h1; rw [pow_one]
    nlinarith [abs_nonneg d, Nat.cast_nonneg (α := ℝ) n]
  have hQ₂ : ∀ n : ℕ, |Q₂ n| ≤
      (C_Lek ^ 2 + |2 * C_Lek * d + C_var| + |c₀|) * ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : |(2 * C_Lek * d + C_var) * (n : ℝ)| ≤
        |2 * C_Lek * d + C_var| * ((n : ℝ) + 1) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hnn]; exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    dsimp [Q₂]
    linarith [abs_add_le (C_Lek ^ 2 * (n : ℝ) ^ 2 + (2 * C_Lek * d + C_var) * (n : ℝ)) c₀,
      abs_add_le (C_Lek ^ 2 * (n : ℝ) ^ 2) ((2 * C_Lek * d + C_var) * (n : ℝ)), h2,
      show |C_Lek ^ 2 * (n : ℝ) ^ 2| ≤ C_Lek ^ 2 * ((n : ℝ) + 1) ^ 2 by
        rw [abs_of_nonneg (by positivity)]; nlinarith,
      show |c₀| ≤ |c₀| * ((n : ℝ) + 1) ^ 2 by
        exact le_mul_of_one_le_right (abs_nonneg c₀) (by nlinarith [hnn])]
  obtain ⟨C_m, hC_m_pos, hCm⟩ := ratio_asymptotic_bound hr_pos hr_lt1 (div_pos hCA_pos hA₀_pos)
    (div_pos hCB_pos hA₀_pos) (by positivity) hα hβ hQ₁
  obtain ⟨C_2, hC_2_pos, hC2⟩ := ratio_asymptotic_bound hr_pos hr_lt1 (div_pos hCA_pos hA₀_pos)
    (div_pos hCC_pos hA₀_pos) (by positivity) hα hγ hQ₂
  have hmean : ∀ n, 1 ≤ n → |summandMean k hk n - (C_Lek * (n : ℝ) + d)| ≤
      C_m * ((n : ℝ) + 1) ^ 1 * r ^ n := fun n hn1 ↦ by
    rw [summandMean_eq_coeff_div hk hn1,
      show PowerSeries.coeff n (seriesBk k) / PowerSeries.coeff n (seriesAk k) = β n / α n by
        dsimp [α, β]; rw [div_div_div_cancel_right₀ (by positivity : A₀ * lam ^ n ≠ 0)]]
    exact hCm n hn1
  refine ⟨d, c₀ - d ^ 2, C_m, C_2 + 2 * (C_Lek + |d|) * C_m + C_m ^ 2, hC_m_pos,
    by positivity, hmean, fun n hn1 ↦ ?_⟩
  rw [summandVar_eq_coeff_div hk hn1, ← summandMean_eq_coeff_div hk hn1,
    show PowerSeries.coeff n (seriesCk k) / PowerSeries.coeff n (seriesAk k) = γ n / α n by
      dsimp [α, γ]; rw [div_div_div_cancel_right₀ (by positivity : A₀ * lam ^ n ≠ 0)]]
  set δ := summandMean k hk n - (C_Lek * (n : ℝ) + d)
  have hδ : |δ| ≤ C_m * ((n : ℝ) + 1) * r ^ n := by simpa [pow_one] using hmean n hn1
  have hr2 : (r ^ n) ^ 2 ≤ r ^ n := by
    have := pow_le_one₀ (n := n) hr_pos.le hr_lt1.le; have := pow_nonneg hr_pos.le n; nlinarith
  have hsq : |summandMean k hk n ^ 2 - (C_Lek * (n : ℝ) + d) ^ 2| ≤
      (2 * (C_Lek + |d|) * C_m + C_m ^ 2) * ((n : ℝ) + 1) ^ 2 * r ^ n := by
    rw [show summandMean k hk n ^ 2 - (C_Lek * (n : ℝ) + d) ^ 2 =
      2 * (C_Lek * (n : ℝ) + d) * δ + δ ^ 2 by dsimp [δ]; ring]
    have hq1 : |C_Lek * (n : ℝ) + d| ≤ (C_Lek + |d|) * ((n : ℝ) + 1) := by
      simpa [pow_one] using hQ₁ n
    have hterm1 : |2 * (C_Lek * (n : ℝ) + d) * δ| ≤
        2 * (C_Lek + |d|) * C_m * ((n : ℝ) + 1) ^ 2 * r ^ n := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [mul_le_mul hq1 hδ (abs_nonneg _) (by positivity)]
    have hterm2 : |δ ^ 2| ≤ C_m ^ 2 * ((n : ℝ) + 1) ^ 2 * r ^ n := by
      rw [abs_pow]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) hδ 2, mul_le_mul_of_nonneg_left hr2
        (by positivity : 0 ≤ C_m ^ 2 * ((n : ℝ) + 1) ^ 2)]
    linarith [abs_add_le (2 * (C_Lek * (n : ℝ) + d) * δ) (δ ^ 2), hterm1, hterm2]
  rw [show γ n / α n - summandMean k hk n ^ 2 - (C_var * (n : ℝ) + (c₀ - d ^ 2)) =
    (γ n / α n - Q₂ n) - (summandMean k hk n ^ 2 - (C_Lek * (n : ℝ) + d) ^ 2) by dsimp [Q₂]; ring]
  linarith [abs_sub (γ n / α n - Q₂ n) (summandMean k hk n ^ 2 - (C_Lek * (n : ℝ) + d) ^ 2),
    hC2 n hn1, hsq]

/-! ### 7. Main Asymptotic Mean and Variance Theorems -/

private lemma expansion_and_bound_of_quant {f : ℕ → ℝ} {c d C r : ℝ} {m : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hC : 0 < C)
    (hf : ∀ n : ℕ, 1 ≤ n → |f n - (c * (n : ℝ) + d)| ≤ C * ((n : ℝ) + 1) ^ m * r ^ n) :
    (∃ γ₁ ∈ Set.Ioo (0 : ℝ) 1,
      (fun n : ℕ ↦ f n - (c * (n : ℝ) + d)) =o[atTop] (fun n : ℕ ↦ γ₁ ^ n)) ∧
    (∃ M > 0, ∀ n : ℕ, 1 ≤ n → |f n - c * (n : ℝ)| ≤ M) := by
  refine ⟨⟨(1 + r) / 2, ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
  · refine (Asymptotics.isBigO_iff.mpr ⟨C, (eventually_ge_atTop 1).mono fun n hn ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) ^ m * r ^ n), ← mul_assoc]
        exact hf n hn⟩).trans_isLittleO
      (isLittleO_poly_mul_pow_of_lt hr0.le (by linarith) (by linarith) m)
  · have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ m * r ^ n) atTop (nhds 0) := by
      simpa using (isLittleO_poly_mul_pow_of_lt hr0.le hr1 zero_lt_one m).tendsto_div_nhds_zero
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht0).2 1 zero_lt_one)
    obtain ⟨B, hB_pos, hB⟩ := exists_bound_of_eventually_bound
      (f := fun n ↦ ((n : ℝ) + 1) ^ m * r ^ n) (b := fun _ ↦ (1 : ℝ)) (C := 1) (N := N)
      zero_lt_one (fun _ ↦ zero_lt_one) fun n hn ↦ by
        rw [mul_one, abs_of_nonneg (by positivity)]; exact (hN n hn).le
    refine ⟨C * B + |d| + 1, by positivity, fun n hn ↦ ?_⟩
    have htri : |f n - c * (n : ℝ)| ≤ |f n - (c * (n : ℝ) + d)| + |d| := by
      rw [show f n - c * (n : ℝ) = (f n - (c * (n : ℝ) + d)) + d by ring]; exact abs_add_le _ _
    have hBn : ((n : ℝ) + 1) ^ m * r ^ n ≤ B := by
      simpa [abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) ^ m * r ^ n)] using hB n
    nlinarith [hf n hn]

private lemma tendsto_div_nat_of_linear_bound {f : ℕ → ℝ} {c M : ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → |f n - c * (n : ℝ)| ≤ M) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (nhds c) := by
  have h0 : Tendsto (fun n : ℕ ↦ f n / (n : ℝ) - c) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat M)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, show f n / (n : ℝ) - c = (f n - c * (n : ℝ)) / (n : ℝ) by
      field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (hf n hn) hn_pos.le
  simpa using h0.add_const c

/-- Lekkerkerker asymptotic mean expansion: for every `k ≥ 2`, there exist `d : ℝ` and
`\gamma_1 ∈ (0, 1)` depending only on `k` such that
`\mu_n = C_{\mathrm{Lek}} n + d + o(\gamma_1^n)`. -/
theorem summandMean_expansion {k : ℕ} (hk : 2 ≤ k) :
    ∃ d : ℝ, ∃ γ₁ ∈ Set.Ioo (0 : ℝ) 1,
      (fun n : ℕ ↦ summandMean k hk n - (kbonacciLekkerkerkerConst k * (n : ℝ) + d))
        =o[atTop] (fun n : ℕ ↦ γ₁ ^ n) :=
  let ⟨d, _, _, _, hC_m, _, hmean, _⟩ := summandMean_and_var_quantitative hk
  let ⟨hr0, hr1⟩ := subdom_div_domRoot_mem_Ioo hk
  ⟨d, (expansion_and_bound_of_quant hr0 hr1 hC_m hmean).1⟩

/-- Linear asymptotic variance expansion: for every `k ≥ 2`, there exist `d_v : ℝ` and
`\gamma_1 ∈ (0, 1)` such that `\sigma_n^2 = C_{\mathrm{var}} n + d_v + o(\gamma_1^n)`. -/
theorem summandVar_expansion {k : ℕ} (hk : 2 ≤ k) :
    ∃ d_v : ℝ, ∃ γ₁ ∈ Set.Ioo (0 : ℝ) 1,
      (fun n : ℕ ↦ summandVar k hk n - (kbonacciVarConst k * (n : ℝ) + d_v))
        =o[atTop] (fun n : ℕ ↦ γ₁ ^ n) :=
  let ⟨_, d_v, _, _, _, hC_v, _, hvar⟩ := summandMean_and_var_quantitative hk
  let ⟨hr0, hr1⟩ := subdom_div_domRoot_mem_Ioo hk
  ⟨d_v, (expansion_and_bound_of_quant hr0 hr1 hC_v hvar).1⟩

/-- Bounded deviation `|\mu_n - C_{\mathrm{Lek}} n| ≤ M` for all `n ≥ 1`. -/
theorem summandMean_linear_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ M > 0, ∀ n : ℕ, 1 ≤ n →
      |summandMean k hk n - kbonacciLekkerkerkerConst k * (n : ℝ)| ≤ M :=
  let ⟨_, _, _, _, hC_m, _, hmean, _⟩ := summandMean_and_var_quantitative hk
  let ⟨hr0, hr1⟩ := subdom_div_domRoot_mem_Ioo hk
  (expansion_and_bound_of_quant hr0 hr1 hC_m hmean).2

/-- Linear mean growth `\mu_n / n → C_{\mathrm{Lek}} > 0` as `n → ∞`. -/
theorem tendsto_summandMean_div_nat {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ summandMean k hk n / (n : ℝ)) atTop
      (nhds (kbonacciLekkerkerkerConst k)) :=
  let ⟨_, _, hM⟩ := summandMean_linear_bound hk; tendsto_div_nat_of_linear_bound hM

/-- Bounded deviation `|\sigma_n^2 - C_{\mathrm{var}} n| ≤ M` for all `n ≥ 1`. -/
theorem summandVar_linear_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ M > 0, ∀ n : ℕ, 1 ≤ n → |summandVar k hk n - kbonacciVarConst k * (n : ℝ)| ≤ M :=
  let ⟨_, _, _, _, _, hC_v, _, hvar⟩ := summandMean_and_var_quantitative hk
  let ⟨hr0, hr1⟩ := subdom_div_domRoot_mem_Ioo hk
  (expansion_and_bound_of_quant hr0 hr1 hC_v hvar).2

/-- Linear variance growth `\sigma_n^2 / n → C_{\mathrm{var}} > 0` as `n → ∞`. -/
theorem tendsto_summandVar_div_nat {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ summandVar k hk n / (n : ℝ)) atTop (nhds (kbonacciVarConst k)) :=
  let ⟨_, _, hM⟩ := summandVar_linear_bound hk; tendsto_div_nat_of_linear_bound hM

/-- Eventually strictly positive variance `0 < \sigma_n^2` for all sufficiently large `n`. -/
theorem eventually_summandVar_pos {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ n in atTop, 0 < summandVar k hk n := by
  have hev : ∀ᶠ n in atTop, 0 < summandVar k hk n / (n : ℝ) :=
    (tendsto_order.mp (tendsto_summandVar_div_nat hk)).1 0 (kbonacciVarConst_pos hk)
  filter_upwards [hev, eventually_ge_atTop 1] with n hdiv hn
  exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (by omega))).mp hdiv

end Papers.arxiv_2510_15923
end
