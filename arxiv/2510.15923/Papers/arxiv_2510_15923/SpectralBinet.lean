module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923 (arXiv:2510.15923v2), https://arxiv.org/abs/2510.15923.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Spectral Theory and Generalized Binet Formula for `k`-bonacci Sequences

This module develops under standard Lean axioms the spectral theory of the `k`-bonacci
characteristic polynomial, the generalized Binet expansion and its Pisot root dominance, the
leading Binet and Lekkerkerker constants, and the closed-form complex root expansion of the
negative-index `3`-bonacci recurrence.

## Main declarations

* Big-`O` notation: `IsBigOReal`, `isBigOReal_def`, `isBigOReal_iff`.
* Characteristic polynomial and Pisot root: `kbonacciCharPoly`, `X_sub_one_mul_kbonacciCharPoly`,
  `kbonacciDomRoot`, `one_lt_kbonacciDomRoot`, `kbonacciDomRoot_lt_two`, `aeval_kbonacciDomRoot`,
  `eq_kbonacciDomRoot_of_pos_of_aeval_eq_zero`, `kbonacciDomRoot_two`,
  `nodup_aroots_kbonacciCharPoly`, `norm_lt_one_of_aeval_kbonacciCharPoly_eq_zero`,
  `isPisot_kbonacciDomRoot`.
* Generalized Binet and Lekkerkerker constant: `kbonacciBinetCoeff`, `kbonacciBinetCoeff_eq_div`,
  `kbonacciLekkerkerkerConst`, `kbonacciOrderedRoots`, `generalized_binet_exact_int`,
  `generalized_binet_exact_nat`, `generalized_binet_bound`, `generalized_binet_isBigO`.
* Negative-index `3`-bonacci complex expansion: `tribonacciNegComplex`, `tribonacciRecipPoly`,
  `tribonacciEps`, `tribonacciRad`, `tribonacciAngle`, `tribonacciCoeffA`, `tribonacciCoeffB`,
  `tribonacciCoeffC`, `tribonacciNegComplex_eq`, `tribonacciNegComplex_eq_exp_mul`,
  `tribonacciEps_bounds`, `tribonacciRad_bounds`, `tribonacciAngle_bounds`,
  `tribonacciCoeff_norm_bounds`, `tribonacciNorm_bounds`, `tribonacciAngle_error_lt`.

## Source correspondence

Corresponds to `main.tex`: Definition 1.10 (`IsBigOReal`),
Lemma 1.24 and constants in Theorems 1.23 and 1.25 (`kbonacciDomRoot`,
`isPisot_kbonacciDomRoot`, `kbonacciBinetCoeff`, `kbonacciLekkerkerkerConst`,
`generalized_binet_exact_int`, `generalized_binet_exact_nat`, `generalized_binet_isBigO`), and
Section 2.3 proof of Theorem 1.18 (`tribonacciNegComplex_eq`, `tribonacciEps_bounds`,
`tribonacciRad_bounds`, `tribonacciAngle_bounds`, `tribonacciCoeff_norm_bounds`,
`tribonacciNorm_bounds`, `tribonacciAngle_error_lt`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_15923

open Polynomial Filter Asymptotics Metric
open scoped Real

/-! ### 1. Big-`O` notation for real-valued functions -/

/-- Asymptotic upper bound for real-valued functions on `ℝ`: `|f x| ≤ c * |g x|` for some `c > 0`
and all `x` beyond a threshold `x₀`. -/
def IsBigOReal (f g : ℝ → ℝ) : Prop := ∃ c > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, |f x| ≤ c * |g x|

/-- Unfolding characterization of `IsBigOReal`. -/
theorem isBigOReal_def (f g : ℝ → ℝ) :
    IsBigOReal f g ↔ ∃ c > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, |f x| ≤ c * |g x| := by rfl

/-- `IsBigOReal f g` is equivalent to Mathlib's `f =O[Filter.atTop] g`. -/
@[simp, grind =]
theorem isBigOReal_iff {f g : ℝ → ℝ} : IsBigOReal f g ↔ f =O[Filter.atTop] g := by
  rw [isBigOReal_def, Asymptotics.isBigO_iff]
  refine ⟨fun ⟨c, _, x₀, hx₀⟩ ↦ ⟨c, Filter.eventually_atTop.mpr ⟨x₀, fun x hx ↦ ?_⟩⟩,
    fun ⟨c, hc⟩ ↦ ?_⟩
  · simpa only [Real.norm_eq_abs] using hx₀ x hx
  · obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hc
    refine ⟨max c 1, by positivity, x₀, fun x hx ↦ ?_⟩
    exact (by simpa only [Real.norm_eq_abs] using hx₀ x hx : |f x| ≤ c * |g x|).trans
      (mul_le_mul_of_nonneg_right (le_max_left c 1) (abs_nonneg (g x)))

/-! ### 2. The `k`-bonacci characteristic polynomial and algebraic identities -/

/-- Characteristic polynomial `X ^ k - ∑_{j = 0}^{k - 1} X ^ j` of the `k`-bonacci recurrence. -/
noncomputable def kbonacciCharPoly (k : ℕ) : ℤ[X] := X ^ k - ∑ j ∈ Finset.range k, X ^ j

/-- Unfolding equation for `kbonacciCharPoly`. -/
theorem kbonacciCharPoly_def (k : ℕ) :
    kbonacciCharPoly k = X ^ k - ∑ j ∈ Finset.range k, X ^ j := by rfl

@[simp, grind =]
theorem kbonacciCharPoly_zero : kbonacciCharPoly 0 = 1 := by simp [kbonacciCharPoly]
@[simp, grind =]
theorem kbonacciCharPoly_one : kbonacciCharPoly 1 = X - 1 := by simp [kbonacciCharPoly]

theorem kbonacciCharPoly_two : kbonacciCharPoly 2 = X ^ 2 - X - 1 := by
  rw [kbonacciCharPoly_def, Finset.sum_range_succ, Finset.sum_range_one]; ring

theorem kbonacciCharPoly_three : kbonacciCharPoly 3 = X ^ 3 - X ^ 2 - X - 1 := by
  rw [kbonacciCharPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Evaluation of `kbonacciCharPoly k` in any commutative ring. -/
@[simp, grind =]
theorem aeval_kbonacciCharPoly {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    aeval x (kbonacciCharPoly k) = x ^ k - ∑ j ∈ Finset.range k, x ^ j := by simp [kbonacciCharPoly]

/-- Fundamental factorization `(X - 1) * kbonacciCharPoly k = X ^ (k + 1) - 2 * X ^ k + 1`. -/
theorem X_sub_one_mul_kbonacciCharPoly (k : ℕ) :
    (X - 1) * kbonacciCharPoly k = X ^ (k + 1) - 2 * X ^ k + 1 := by
  rw [kbonacciCharPoly_def, mul_sub, mul_comm (X - 1) (∑ j ∈ Finset.range k, X ^ j), geom_sum_mul]
  ring

/-- Pointwise form of `(x - 1) * p_k(x) = x ^ (k + 1) - 2 * x ^ k + 1`. -/
theorem sub_one_mul_aeval_kbonacciCharPoly {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    (x - 1) * aeval x (kbonacciCharPoly k) = x ^ (k + 1) - 2 * x ^ k + 1 := by
  simpa [map_mul, map_sub, map_add, map_pow, map_ofNat] using
    congrArg (aeval x) (X_sub_one_mul_kbonacciCharPoly k)

private lemma degree_sum_range_X_pow_lt {R : Type*} [Semiring R] [Nontrivial R] {k : ℕ}
    (_hk : 1 ≤ k) : (∑ j ∈ Finset.range k, (X : R[X]) ^ j).degree < (k : WithBot ℕ) :=
  (degree_sum_le (Finset.range k) (fun j ↦ (X : R[X]) ^ j)).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j hj ↦ by
      rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))

/-- `kbonacciCharPoly k` is monic for every `k : ℕ`. -/
theorem monic_kbonacciCharPoly (k : ℕ) : (kbonacciCharPoly k).Monic := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact Monic.sub_of_left (monic_X_pow k)
      (by simpa [degree_X_pow] using degree_sum_range_X_pow_lt (Nat.one_le_iff_ne_zero.mpr hk))

/-- `kbonacciCharPoly k` has degree `k` for every `k : ℕ`. -/
@[simp, grind =]
theorem natDegree_kbonacciCharPoly (k : ℕ) : (kbonacciCharPoly k).natDegree = k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hlt : (∑ j ∈ Finset.range k, (X : ℤ[X]) ^ j).degree < ((X : ℤ[X]) ^ k).degree := by
      simpa [degree_X_pow] using degree_sum_range_X_pow_lt (Nat.one_le_iff_ne_zero.mpr hk)
    rw [kbonacciCharPoly_def, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt),
      natDegree_X_pow]

/-- At `0`, `kbonacciCharPoly k` evaluates to `-1` whenever `1 ≤ k`. -/
theorem aeval_zero_kbonacciCharPoly {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    aeval (0 : R) (kbonacciCharPoly k) = -1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [aeval_kbonacciCharPoly, zero_pow (by omega), Finset.sum_range_succ']; simp [zero_pow]

/-- Constant term of `kbonacciCharPoly k` for `1 ≤ k`. -/
@[simp, grind =]
theorem coeff_zero_kbonacciCharPoly {k : ℕ} (hk : 1 ≤ k) : (kbonacciCharPoly k).coeff 0 = -1 := by
  rw [coeff_zero_eq_eval_zero]; exact aeval_zero_kbonacciCharPoly (R := ℤ) hk

/-- At `1`, `kbonacciCharPoly k` evaluates to `1 - k`. -/
theorem aeval_one_kbonacciCharPoly {R : Type*} [CommRing R] (k : ℕ) :
    aeval (1 : R) (kbonacciCharPoly k) = 1 - (k : R) := by simp [aeval_kbonacciCharPoly]

/-- Polynomial derivative identity `(X - 1) p_k'(X) + p_k(X) = (k + 1) X^k - 2 k X^{k - 1}` for
`1 ≤ k`. -/
theorem X_sub_one_mul_derivative_kbonacciCharPoly {k : ℕ} (hk : 1 ≤ k) :
    (X - 1) * derivative (kbonacciCharPoly k) + kbonacciCharPoly k =
      C ((k : ℤ) + 1) * X ^ k - C (2 * (k : ℤ)) * X ^ (k - 1) := by
  have h := congrArg derivative (X_sub_one_mul_kbonacciCharPoly k)
  rw [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul,
    add_comm] at h
  rw [h]; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [derivative_sub, derivative_one, add_zero, derivative_X_pow, derivative_mul,
    derivative_ofNat, zero_mul, Nat.add_sub_cancel, map_add, map_mul, map_one, map_natCast,
    map_ofNat]; push_cast; ring

/-- Derivative formula at any root `z` of `kbonacciCharPoly k` (`1 ≤ k`):
`(z - 1) * p_k'(z) = z ^ (k - 1) * ((k + 1) * z - 2 * k)`. -/
theorem sub_one_mul_aeval_derivative_of_root {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {z : R} (hz : aeval z (kbonacciCharPoly k) = 0) :
    (z - 1) * aeval z (derivative (kbonacciCharPoly k)) =
      z ^ (k - 1) * (((k : R) + 1) * z - 2 * (k : R)) := by
  have h := congrArg (aeval z) (X_sub_one_mul_derivative_kbonacciCharPoly hk)
  simp only [map_add, map_mul, map_sub, map_pow, aeval_X, map_one, map_natCast, map_ofNat, hz,
    add_zero] at h
  rw [h]; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, pow_succ']; push_cast; ring

/-! ### 3. Unique positive real root `λ₁(k) ∈ (1, 2)`, separability, and Pisot property -/

private noncomputable def recipGeomSum (k : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range k, (x⁻¹) ^ (j + 1)

private lemma pow_mul_one_sub_recipGeomSum (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x ^ k * (1 - recipGeomSum k x) = aeval x (kbonacciCharPoly k) := by
  induction k with
  | zero => simp [recipGeomSum]
  | succ k ih =>
    rw [show recipGeomSum (k + 1) x = recipGeomSum k x + (x⁻¹) ^ (k + 1) by
      rw [recipGeomSum, Finset.sum_range_succ, recipGeomSum],
      show x ^ (k + 1) * (1 - (recipGeomSum k x + (x⁻¹) ^ (k + 1))) =
        x * (x ^ k * (1 - recipGeomSum k x)) - x ^ (k + 1) * (x⁻¹) ^ (k + 1) by ring,
      ih, ← mul_pow, mul_inv_cancel₀ hx, one_pow, aeval_kbonacciCharPoly, aeval_kbonacciCharPoly,
      Finset.sum_range_succ' _ k]
    simp [mul_sub, Finset.mul_sum, pow_succ']; ring

private lemma recipGeomSum_strictAntiOn {k : ℕ} (hk : 1 ≤ k) :
    StrictAntiOn (recipGeomSum k) (Set.Ioi 0) := fun x hx y hy hxy ↦
  Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun _ _ ↦
    pow_lt_pow_left₀ (inv_strictAnti₀ (Set.mem_Ioi.mp hx) hxy)
      (inv_nonneg.mpr (Set.mem_Ioi.mp hy).le) (by omega)

private lemma existsUnique_pos_root_kbonacciCharPoly {k : ℕ} (hk : 2 ≤ k) :
    ∃! r : ℝ, 0 < r ∧ aeval r (kbonacciCharPoly k) = 0 := by
  have hcont : Continuous (fun x : ℝ ↦ aeval x (kbonacciCharPoly k)) := by
    simp only [aeval_kbonacciCharPoly]; fun_prop
  have h1 : aeval (1 : ℝ) (kbonacciCharPoly k) < 0 := by
    rw [aeval_one_kbonacciCharPoly]; linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  have h2 : 0 < aeval (2 : ℝ) (kbonacciCharPoly k) := by
    have hf := sub_one_mul_aeval_kbonacciCharPoly k (2 : ℝ)
    linarith [show (2 : ℝ) ^ (k + 1) - 2 * (2 : ℝ) ^ k + 1 = 1 by ring]
  obtain ⟨r, hrIoo, hr0⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn
    ⟨h1, h2⟩
  dsimp only at hr0
  have hr_pos : 0 < r := by linarith [hrIoo.1]
  refine ⟨r, ⟨hr_pos, hr0⟩, fun y ⟨hy_pos, hy0⟩ ↦ ?_⟩
  have hS : ∀ z : ℝ, 0 < z → aeval z (kbonacciCharPoly k) = 0 → recipGeomSum k z = 1 :=
    fun z hz hz0 ↦ (sub_eq_zero.mp ((mul_eq_zero.mp
      ((pow_mul_one_sub_recipGeomSum k hz.ne').trans hz0)).resolve_left
        (pow_ne_zero k hz.ne'))).symm
  exact (recipGeomSum_strictAntiOn (by omega : 1 ≤ k)).injOn hy_pos hr_pos
    ((hS y hy_pos hy0).trans (hS r hr_pos hr0).symm)

/-- The unique positive real root `λ₁(k)` of `kbonacciCharPoly k` for `k ≥ 2` (`1` for `k < 2`). -/
noncomputable def kbonacciDomRoot (k : ℕ) : ℝ :=
  if hk : 2 ≤ k then Classical.choose (existsUnique_pos_root_kbonacciCharPoly hk).exists else 1

/-- `kbonacciDomRoot k` is a root of `kbonacciCharPoly k` for `2 ≤ k`. -/
@[grind =]
theorem aeval_kbonacciDomRoot {k : ℕ} (hk : 2 ≤ k) :
    aeval (kbonacciDomRoot k) (kbonacciCharPoly k) = 0 := by
  simpa [kbonacciDomRoot, dite_eq_left hk] using
    (Classical.choose_spec (existsUnique_pos_root_kbonacciCharPoly hk).exists).2

/-- `kbonacciDomRoot k` is strictly positive for `2 ≤ k`. -/
theorem kbonacciDomRoot_pos {k : ℕ} (hk : 2 ≤ k) : 0 < kbonacciDomRoot k := by
  simpa [kbonacciDomRoot, dite_eq_left hk] using
    (Classical.choose_spec (existsUnique_pos_root_kbonacciCharPoly hk).exists).1

/-- Uniqueness of `kbonacciDomRoot k` among all positive real roots of `kbonacciCharPoly k`. -/
theorem eq_kbonacciDomRoot_of_pos_of_aeval_eq_zero {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x)
    (hroot : aeval x (kbonacciCharPoly k) = 0) : x = kbonacciDomRoot k :=
  (existsUnique_pos_root_kbonacciCharPoly hk).unique ⟨hx, hroot⟩
    ⟨kbonacciDomRoot_pos hk, aeval_kbonacciDomRoot hk⟩

/-- Reciprocal geometric sum characterization `∑_{j = 1}^k λ₁(k)^{-j} = 1` for `2 ≤ k`. -/
theorem sum_inv_pow_kbonacciDomRoot {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.range k, ((kbonacciDomRoot k)⁻¹) ^ (j + 1) = 1 := by
  have hpos := kbonacciDomRoot_pos hk
  have h := pow_mul_one_sub_recipGeomSum k hpos.ne'
  rw [aeval_kbonacciDomRoot hk, mul_eq_zero] at h
  change recipGeomSum k (kbonacciDomRoot k) = 1; linarith [h.resolve_left (pow_ne_zero k hpos.ne')]

/-- For every `2 ≤ k`, `1 < kbonacciDomRoot k`. -/
theorem one_lt_kbonacciDomRoot {k : ℕ} (hk : 2 ≤ k) : 1 < kbonacciDomRoot k := by
  by_contra hle; push Not at hle
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rcases hle.eq_or_lt with heq | hlt
  · have h0 := aeval_kbonacciDomRoot hk; rw [heq, aeval_one_kbonacciCharPoly] at h0; linarith
  · have hSr : recipGeomSum k (kbonacciDomRoot k) = 1 := sum_inv_pow_kbonacciDomRoot hk
    have hS1 : recipGeomSum k 1 = (k : ℝ) := by simp [recipGeomSum]
    linarith [recipGeomSum_strictAntiOn (by omega : 1 ≤ k) (kbonacciDomRoot_pos hk)
      (by norm_num : (0 : ℝ) < 1) hlt]

/-- For every `2 ≤ k`, `kbonacciDomRoot k < 2`. -/
theorem kbonacciDomRoot_lt_two {k : ℕ} (hk : 2 ≤ k) : kbonacciDomRoot k < 2 := by
  by_contra hge; push Not at hge
  have hrhs : (2 : ℝ) ^ (k + 1) - 2 * (2 : ℝ) ^ k + 1 = 1 := by ring
  rcases hge.eq_or_lt with heq | hgt
  · have hf := sub_one_mul_aeval_kbonacciCharPoly k (kbonacciDomRoot k)
    rw [aeval_kbonacciDomRoot hk, mul_zero, ← heq] at hf; linarith
  · have hanti := recipGeomSum_strictAntiOn (by omega : 1 ≤ k) (by norm_num : (0 : ℝ) < 2)
      (kbonacciDomRoot_pos hk) hgt
    have hSr : recipGeomSum k (kbonacciDomRoot k) = 1 := sum_inv_pow_kbonacciDomRoot hk
    have hp := pow_mul_one_sub_recipGeomSum k (by norm_num : (2 : ℝ) ≠ 0)
    have hf := sub_one_mul_aeval_kbonacciCharPoly k (2 : ℝ)
    rw [show aeval (2 : ℝ) (kbonacciCharPoly k) = 1 by linarith] at hp
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hS2 : recipGeomSum k 2 < 1 := by nlinarith
    linarith

/-- At `k = 2`, the `k`-bonacci dominant root is `Real.goldenRatio`. -/
@[simp, grind =]
theorem kbonacciDomRoot_two : kbonacciDomRoot 2 = Real.goldenRatio := by
  refine (eq_kbonacciDomRoot_of_pos_of_aeval_eq_zero (by norm_num) Real.goldenRatio_pos ?_).symm
  rw [kbonacciCharPoly_two]; simp only [map_sub, map_pow, aeval_X, map_one]
  linarith [Real.goldenRatio_sq]

/-- Strict monotonicity `kbonacciDomRoot k < kbonacciDomRoot (k + 1)` for `2 ≤ k`. -/
theorem kbonacciDomRoot_lt_succ {k : ℕ} (hk : 2 ≤ k) :
    kbonacciDomRoot k < kbonacciDomRoot (k + 1) := by
  have hk1 : 2 ≤ k + 1 := by omega
  have hSk : recipGeomSum k (kbonacciDomRoot k) = 1 := sum_inv_pow_kbonacciDomRoot hk
  have hSk1 : recipGeomSum (k + 1) (kbonacciDomRoot (k + 1)) = 1 := sum_inv_pow_kbonacciDomRoot hk1
  have hS_succ : recipGeomSum (k + 1) (kbonacciDomRoot (k + 1)) <
      recipGeomSum (k + 1) (kbonacciDomRoot k) := by
    rw [show recipGeomSum (k + 1) (kbonacciDomRoot k) =
      recipGeomSum k (kbonacciDomRoot k) + ((kbonacciDomRoot k)⁻¹) ^ (k + 1) by
        rw [recipGeomSum, Finset.sum_range_succ, recipGeomSum], hSk, hSk1]
    linarith [pow_pos (inv_pos.mpr (kbonacciDomRoot_pos hk)) (k + 1)]
  by_contra hle; push Not at hle
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq] at hS_succ; exact lt_irrefl _ hS_succ
  · linarith [recipGeomSum_strictAntiOn (by omega : 1 ≤ k + 1) (kbonacciDomRoot_pos hk1)
      (kbonacciDomRoot_pos hk) hlt]

/-- No root of `kbonacciCharPoly k` vanishes (`1 ≤ k`). -/
theorem ne_zero_of_aeval_kbonacciCharPoly_eq_zero {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (hk : 1 ≤ k) {z : R} (hz : aeval z (kbonacciCharPoly k) = 0) : z ≠ 0 := fun h0 ↦
  neg_ne_zero.mpr one_ne_zero (by rwa [h0, aeval_zero_kbonacciCharPoly hk] at hz)

/-- Every complex root of `kbonacciCharPoly k` (`2 ≤ k`) is simple (`p_k'(z) ≠ 0`). -/
theorem aeval_derivative_kbonacciCharPoly_ne_zero {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : aeval z (kbonacciCharPoly k) = 0) :
    aeval z (derivative (kbonacciCharPoly k)) ≠ 0 := by
  intro hderiv
  have hz0 := ne_zero_of_aeval_kbonacciCharPoly_eq_zero (by omega) hz
  have hprod := sub_one_mul_aeval_derivative_of_root (by omega : 1 ≤ k) hz
  rw [hderiv, mul_zero] at hprod
  have hlin : ((k : ℂ) + 1) * z - 2 * (k : ℂ) = 0 :=
    (mul_eq_zero.mp hprod.symm).resolve_left (pow_ne_zero (k - 1) hz0)
  have hk1_ne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
  let r : ℝ := 2 * (k : ℝ) / ((k : ℝ) + 1)
  have hz_eq : z = (r : ℂ) := mul_left_cancel₀ hk1_ne <| by
    dsimp [r]; push_cast
    linear_combination hlin - mul_div_cancel₀ (2 * (k : ℂ)) hk1_ne
  have hr_root : aeval r (kbonacciCharPoly k) = 0 := Complex.ofReal_eq_zero.mp <| by
    simpa [aeval_kbonacciCharPoly] using (hz_eq ▸ hz : aeval (r : ℂ) (kbonacciCharPoly k) = 0)
  have hfact := sub_one_mul_aeval_kbonacciCharPoly k r
  rw [hr_root, mul_zero] at hfact
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2_sub_r : 2 - r = 2 / ((k : ℝ) + 1) := by dsimp [r]; field_simp; ring
  have heq1 : r ^ k * (2 - r) = 1 := by
    linarith [show r ^ (k + 1) - 2 * r ^ k + 1 = 1 - r ^ k * (2 - r) by ring]
  have hbern : 1 + (k : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) ≤ r ^ k := by
    rw [show r = 1 + ((k : ℝ) - 1) / ((k : ℝ) + 1) by dsimp [r]; field_simp; ring]
    have hx : -2 ≤ ((k : ℝ) - 1) / ((k : ℝ) + 1) := by
      linarith [div_nonneg (by linarith : (0 : ℝ) ≤ k - 1) hk1_pos.le]
    simpa using one_add_mul_le_pow hx k
  have hgt : ((k : ℝ) + 1) / 2 < 1 + (k : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) := by
    have hdiff : 1 + (k : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) - ((k : ℝ) + 1) / 2 =
        ((k : ℝ) - 1) ^ 2 / (2 * ((k : ℝ) + 1)) := by field_simp; ring
    linarith [div_pos (sq_pos_of_pos (by linarith : (0 : ℝ) < k - 1)) (mul_pos zero_lt_two hk1_pos)]
  have hprod_gt : 1 < r ^ k * (2 - r) :=
    calc (1 : ℝ) = (((k : ℝ) + 1) / 2) * (2 / ((k : ℝ) + 1)) := by field_simp
      _ < r ^ k * (2 - r) := by
          rw [h2_sub_r]
          exact mul_lt_mul_of_pos_right (hgt.trans_le hbern) (div_pos zero_lt_two hk1_pos)
  linarith

private lemma nodup_roots_of_eval_derivative_ne_zero {P : ℂ[X]}
    (hd : ∀ z : ℂ, P.eval z = 0 → (derivative P).eval z ≠ 0) : P.roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]; intro z; rw [count_roots]
  by_cases hz : P.eval z = 0
  · refine Nat.le_of_not_lt fun h2 ↦ hd z hz ?_
    obtain ⟨Q, hQ⟩ := dvd_trans (pow_dvd_pow (X - C z) h2) (P.pow_rootMultiplicity_dvd z)
    rw [hQ, sq, mul_assoc, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul]; simp
  · rw [rootMultiplicity_eq_zero hz]; exact Nat.zero_le 1

/-- For `2 ≤ k`, the complex roots multiset `(kbonacciCharPoly k).aroots ℂ` is duplicate-free. -/
theorem nodup_aroots_kbonacciCharPoly {k : ℕ} (hk : 2 ≤ k) :
    ((kbonacciCharPoly k).aroots ℂ).Nodup := by
  rw [aroots_def]
  refine nodup_roots_of_eval_derivative_ne_zero fun z hz ↦ ?_
  rw [eval_map, ← aeval_def] at hz
  rw [Polynomial.derivative_map, eval_map, ← aeval_def]
  exact aeval_derivative_kbonacciCharPoly_ne_zero hk hz

/-- No complex root of `kbonacciCharPoly k` (`2 ≤ k`) lies on the unit circle `‖z‖ = 1`. -/
theorem norm_ne_one_of_aeval_kbonacciCharPoly_eq_zero {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : aeval z (kbonacciCharPoly k) = 0) : ‖z‖ ≠ 1 := by
  intro hnorm
  have hfact := sub_one_mul_aeval_kbonacciCharPoly k z
  rw [hz, mul_zero] at hfact
  have heq : z ^ (k + 1) + 1 = 2 * z ^ k := by linear_combination -hfact
  let w : ℂ := z ^ (k + 1)
  have hw_norm : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, show ‖w‖ = 1 by simp [w, hnorm], one_pow]
  have hw1_norm : Complex.normSq (w + 1) = 4 := by
    rw [Complex.normSq_eq_norm_sq, show ‖w + 1‖ = 2 by
      change ‖z ^ (k + 1) + 1‖ = 2; rw [heq, norm_mul, norm_pow, hnorm, one_pow, mul_one]; norm_num]
    norm_num
  have hpara : Complex.normSq (w + 1) + Complex.normSq (w - 1) = 2 * Complex.normSq w + 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, Complex.sub_re, Complex.sub_im]; ring
  have hw_eq : z ^ (k + 1) = 1 :=
    sub_eq_zero.mp (Complex.normSq_eq_zero.mp (by linarith : Complex.normSq (w - 1) = 0))
  have hzk : z ^ k = 1 :=
    mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination -heq + hw_eq)
  have hz1 : z = 1 := by calc z = z * z ^ k := by rw [hzk, mul_one]
    _ = 1 := by rw [← pow_succ', hw_eq]
  rw [hz1, aeval_one_kbonacciCharPoly] at hz
  have : (k : ℕ) = 1 := by exact_mod_cast (sub_eq_zero.mp hz).symm
  omega

/-- Every complex root `z ≠ kbonacciDomRoot k` of `kbonacciCharPoly k` (`2 ≤ k`) satisfies
`‖z‖ < 1`. -/
theorem norm_lt_one_of_aeval_kbonacciCharPoly_eq_zero {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : aeval z (kbonacciCharPoly k) = 0) (hne : z ≠ (kbonacciDomRoot k : ℂ)) :
    ‖z‖ < 1 := by
  by_contra hge; push Not at hge
  have hgt : 1 < ‖z‖ :=
    lt_of_le_of_ne hge (norm_ne_one_of_aeval_kbonacciCharPoly_eq_zero hk hz).symm
  have hz0 := ne_zero_of_aeval_kbonacciCharPoly_eq_zero (by omega) hz
  have hdom_gt := one_lt_kbonacciDomRoot hk
  have hdom_pos := kbonacciDomRoot_pos hk
  let w₁ : ℂ := ((kbonacciDomRoot k : ℂ))⁻¹
  let w₂ : ℂ := z⁻¹
  have hw₁_norm : ‖w₁‖ = (kbonacciDomRoot k)⁻¹ := by
    simp [w₁, Complex.norm_real, abs_of_pos hdom_pos]
  have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (inv_injective h).symm
  let R : ℝ := (max ‖w₁‖ ‖w₂‖ + 1) / 2
  have hmax_lt : max ‖w₁‖ ‖w₂‖ < 1 :=
    max_lt (hw₁_norm ▸ inv_lt_one_of_one_lt₀ hdom_gt)
      ((norm_inv z).symm ▸ inv_lt_one_of_one_lt₀ hgt)
  have hR_gt_max : max ‖w₁‖ ‖w₂‖ < R := by dsimp [R]; linarith
  have hR_lt_one : R < 1 := by dsimp [R]; linarith
  have hR_gt_w₁ : (kbonacciDomRoot k)⁻¹ < R := hw₁_norm ▸ (le_max_left _ _).trans_lt hR_gt_max
  have hR_pos : 0 < R := lt_trans (inv_pos.mpr hdom_pos) hR_gt_w₁
  have hR_ineq : R ^ (k + 1) + 1 < 2 * R := by
    have hRinv_gt_one : 1 < R⁻¹ := (one_lt_inv₀ hR_pos).mpr hR_lt_one
    have hS_gt : 1 < recipGeomSum k R⁻¹ := by
      rw [← sum_inv_pow_kbonacciDomRoot hk]
      exact recipGeomSum_strictAntiOn (by omega : 1 ≤ k) (Set.mem_Ioi.mpr (inv_pos.mpr hR_pos))
        hdom_pos ((inv_lt_comm₀ hdom_pos hR_pos).mp hR_gt_w₁)
    have haeval_neg : aeval R⁻¹ (kbonacciCharPoly k) < 0 := by
      rw [← pow_mul_one_sub_recipGeomSum k (inv_ne_zero hR_pos.ne')]
      exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr hR_pos) k) (by linarith)
    have hmul_neg : (R⁻¹) ^ (k + 1) - 2 * (R⁻¹) ^ k + 1 < 0 := by
      rw [← sub_one_mul_aeval_kbonacciCharPoly k R⁻¹]
      exact mul_neg_of_pos_of_neg (by linarith) haeval_neg
    have h1 : R ^ (k + 1) * (R⁻¹) ^ (k + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hR_pos.ne', one_pow]
    have h2 : R ^ (k + 1) * (R⁻¹) ^ k = R := by
      rw [pow_succ, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hR_pos.ne', one_pow, one_mul]
    have hscale : R ^ (k + 1) * ((R⁻¹) ^ (k + 1) - 2 * (R⁻¹) ^ k + 1) = 1 - 2 * R + R ^ (k + 1) :=
      by linear_combination h1 - 2 * h2
    linarith [mul_neg_of_pos_of_neg (pow_pos hR_pos (k + 1)) hmul_neg]
  let f : ℂ → ℂ := fun w ↦ -2 * w
  let g : ℂ → ℂ := fun w ↦ w ^ (k + 1) + 1
  let F : ℂ → ℂ := fun w ↦ f w + g w
  have hf_an : AnalyticOnNhd ℂ f (closedBall 0 R) := fun _ _ ↦ by fun_prop
  have hg_an : AnalyticOnNhd ℂ g (closedBall 0 R) := fun _ _ ↦ by fun_prop
  have hF_an : AnalyticOnNhd ℂ F (closedBall 0 R) := hf_an.add hg_an
  have hsphere : ∀ w ∈ sphere (0 : ℂ) R, ‖g w‖ < ‖f w‖ := fun w hw ↦ by
    have hwn : ‖w‖ = R := by simpa using hw
    linarith [show ‖g w‖ ≤ R ^ (k + 1) + 1 by simpa [hwn] using norm_add_le (w ^ (k + 1)) (1 : ℂ),
      show ‖f w‖ = 2 * R by simp [f, hwn]]
  have hrouche := TauCeti.rouche_add hf_an hg_an hsphere
  have hf_ord0 : analyticOrderNatAt f 0 = 1 := by
    have ha0 : AnalyticAt ℂ f 0 := by fun_prop
    have hord : analyticOrderAt f 0 = (1 : ℕ) :=
      ha0.analyticOrderAt_eq_natCast.mpr ⟨fun _ ↦ (-2 : ℂ), analyticAt_const, by norm_num,
        Filter.Eventually.of_forall fun w ↦ by simp [f, mul_comm]⟩
    simp [analyticOrderNatAt, hord]
  have hlhs : (∑ᶠ w ∈ ball (0 : ℂ) R, analyticOrderNatAt f w) = 1 := by
    rw [finsum_mem_eq_sum_of_subset _ (t := ({0} : Finset ℂ)) (fun w hw ↦ ?_) (fun w hw ↦ ?_),
      Finset.sum_singleton, hf_ord0]
    · by_contra hw0
      rw [Finset.mem_coe, Finset.mem_singleton] at hw0
      have hfw : f w ≠ 0 := mul_ne_zero (by norm_num) hw0
      exact hw.2 (by simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr hfw)])
    · rw [Finset.mem_coe, Finset.mem_singleton] at hw; exact hw ▸ mem_ball_self hR_pos
  have hF_inv : ∀ ζ : ℂ, ζ ≠ 0 → aeval ζ (kbonacciCharPoly k) = 0 → F ζ⁻¹ = 0 := by
    intro ζ hζ0 hζ
    have h0 := sub_one_mul_aeval_kbonacciCharPoly k ζ
    rw [hζ, mul_zero] at h0; dsimp [F, f, g]
    have hp1 : (ζ⁻¹) ^ (k + 1) * ζ ^ (k + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
    have hp2 : (ζ⁻¹) ^ (k + 1) * ζ ^ k = ζ⁻¹ := by
      rw [pow_succ' (ζ⁻¹) k, mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ0, one_pow, mul_one]
    have h1 : (ζ⁻¹) ^ (k + 1) * (ζ ^ (k + 1) - 2 * ζ ^ k + 1) =
        -2 * ζ⁻¹ + ((ζ⁻¹) ^ (k + 1) + 1) := by linear_combination hp1 - 2 * hp2
    rw [← h1, ← h0, mul_zero]
  have hw₁_ball : w₁ ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr ((le_max_left _ _).trans_lt hR_gt_max)
  have hw₂_ball : w₂ ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr ((le_max_right _ _).trans_lt hR_gt_max)
  have hFw₁ : F w₁ = 0 := hF_inv _ (by exact_mod_cast hdom_pos.ne') <| by
    simpa [aeval_kbonacciCharPoly] using congrArg Complex.ofReal (aeval_kbonacciDomRoot hk)
  have hFw₂ : F w₂ = 0 := hF_inv z hz0 hz
  have hR_mem_sph : (R : ℂ) ∈ sphere (0 : ℂ) R := by simp [Complex.norm_real, abs_of_pos hR_pos]
  have hFR_ne : F (R : ℂ) ≠ 0 := fun h0 ↦ by
    have hlt := hsphere (R : ℂ) hR_mem_sph
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg] at hlt; exact lt_irrefl _ hlt
  obtain ⟨S, hS_mem, hS_sum⟩ := hF_an.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    (sphere_subset_closedBall hR_mem_sph) hFR_ne
  have hpos_ord : ∀ w : ℂ, w ∈ ball (0 : ℂ) R → F w = 0 → 1 ≤ analyticOrderNatAt F w := by
    intro w hw hFw
    have htop : analyticOrderAt F w ≠ ⊤ :=
      hF_an.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 R).isPreconnected
        (sphere_subset_closedBall hR_mem_sph) (ball_subset_closedBall hw)
        (by simp [(hF_an _ (sphere_subset_closedBall hR_mem_sph)).analyticOrderAt_eq_zero.mpr
          hFR_ne])
    have hne0 : analyticOrderAt F w ≠ 0 := fun h0 ↦
      ((hF_an w (ball_subset_closedBall hw)).analyticOrderAt_eq_zero.mp h0) hFw
    cases hord : analyticOrderAt F w with
    | top => exact absurd hord htop
    | coe n =>
      rcases eq_or_ne n 0 with rfl | hn
      · exact absurd hord hne0
      · simp [analyticOrderNatAt, hord]; omega
  have hsub : ({w₁, w₂} : Finset ℂ) ⊆ S := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw2
    · exact (hS_mem w₁).mpr ⟨hw₁_ball, hFw₁⟩
    · rw [Finset.mem_singleton.mp hw2]; exact (hS_mem w₂).mpr ⟨hw₂_ball, hFw₂⟩
  have hle := Finset.sum_le_sum_of_subset (f := analyticOrderNatAt F) hsub
  rw [Finset.sum_pair hw_ne] at hle
  have h1 := hpos_ord w₁ hw₁_ball hFw₁
  have h2 := hpos_ord w₂ hw₂_ball hFw₂
  change (∑ᶠ w ∈ ball (0 : ℂ) R, analyticOrderNatAt f w) =
    ∑ᶠ w ∈ ball (0 : ℂ) R, analyticOrderNatAt F w at hrouche
  rw [hlhs, hS_sum] at hrouche
  omega

/-- For every `2 ≤ k`, `kbonacciDomRoot k` is a Pisot number (`TauCeti.IsPisot`). -/
theorem isPisot_kbonacciDomRoot {k : ℕ} (hk : 2 ≤ k) : TauCeti.IsPisot (kbonacciDomRoot k) :=
  TauCeti.IsPisot.of_monic (monic_kbonacciCharPoly k) (aeval_kbonacciDomRoot hk)
    (one_lt_kbonacciDomRoot hk) fun _ hz hne ↦
      norm_lt_one_of_aeval_kbonacciCharPoly_eq_zero hk (mem_aroots.mp hz).2 hne

/-! ### 4. Generalized Binet formula and Lekkerkerker constant -/

/-- Exact leading coefficient `a₁(k) = 1 / ∑_{j = 1}^k j λ₁(k)^{-j}` in the generalized Binet
expansion of the `k`-bonacci sequence. -/
noncomputable def kbonacciBinetCoeff (k : ℕ) : ℝ :=
  1 / ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * (kbonacciDomRoot k) ^ (-(j : ℤ))

/-- Unfolding equation for `kbonacciBinetCoeff`. -/
theorem kbonacciBinetCoeff_def (k : ℕ) : kbonacciBinetCoeff k =
    1 / ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * (kbonacciDomRoot k) ^ (-(j : ℤ)) := by rfl

/-- Generalized Lekkerkerker constant `C_Lek(k) = 1 - a₁(k)`. -/
noncomputable def kbonacciLekkerkerkerConst (k : ℕ) : ℝ := 1 - kbonacciBinetCoeff k

/-- Unfolding equation for `kbonacciLekkerkerkerConst`. -/
theorem kbonacciLekkerkerkerConst_def (k : ℕ) :
    kbonacciLekkerkerkerConst k = 1 - kbonacciBinetCoeff k := by rfl

private lemma sub_one_mul_weighted_zpow_sum (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (x - 1) * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * x ^ (-(j : ℤ)) =
      (∑ i ∈ Finset.range k, x ^ (-(i : ℤ))) - (k : ℝ) * x ^ (-(k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), mul_add, ih, Finset.sum_range_succ,
      show (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) - 1 by omega]
    have hpow : x * x ^ (-(k : ℤ) - 1) = x ^ (-(k : ℤ)) := by
      rw [zpow_sub_one₀ hx, mul_comm, inv_mul_cancel_right₀ hx]
    push_cast; linear_combination ((k : ℝ) + 1) * hpow

/-- Rational closed form `kbonacciBinetCoeff k = (λ₁ - 1) / ((k + 1) λ₁ - 2 k)` for `2 ≤ k`. -/
theorem kbonacciBinetCoeff_eq_div {k : ℕ} (hk : 2 ≤ k) : kbonacciBinetCoeff k =
    (kbonacciDomRoot k - 1) / (((k : ℝ) + 1) * kbonacciDomRoot k - 2 * (k : ℝ)) := by
  set r := kbonacciDomRoot k
  have hr_gt1 : 1 < r := one_lt_kbonacciDomRoot hk
  have hr_pos : 0 < r := kbonacciDomRoot_pos hk
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hsum_pos : 0 < ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * r ^ (-(j : ℤ)) :=
    Finset.sum_pos (fun j hj ↦ mul_pos (by exact_mod_cast (Finset.mem_Icc.mp hj).1)
      (zpow_pos hr_pos _)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hgeom : ∑ i ∈ Finset.range k, r ^ (-(i : ℤ)) = 2 - r ^ (-(k : ℤ)) := by
    have hS : ∑ j ∈ Finset.range k, (r⁻¹) ^ (j + 1) = 1 := sum_inv_pow_kbonacciDomRoot hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    rw [Finset.sum_range_succ' _ m]; rw [Finset.sum_range_succ _ m] at hS
    simp_rw [show ∀ j : ℕ, r ^ (-((j + 1 : ℕ) : ℤ)) = (r⁻¹) ^ (j + 1) from fun j ↦ by
      rw [zpow_neg, zpow_natCast, inv_pow]]
    rw [show r ^ (-(0 : ℕ) : ℤ) = 1 by simp]; linarith
  have hr_zpow : r ^ (-(k : ℤ)) = 2 - r := by
    have hf := sub_one_mul_aeval_kbonacciCharPoly k r
    rw [aeval_kbonacciDomRoot hk, mul_zero] at hf
    have hp1 : r ^ (-(k : ℤ)) * r ^ (k + 1) = r := by
      rw [pow_succ, ← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k hr_ne),
        one_mul]
    have hp2 : r ^ (-(k : ℤ)) * r ^ k = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k hr_ne)]
    have hmul : r ^ (-(k : ℤ)) * (r ^ (k + 1) - 2 * r ^ k + 1) = r - 2 + r ^ (-(k : ℤ)) := by
      linear_combination hp1 - 2 * hp2
    linarith [show r - 2 + r ^ (-(k : ℤ)) = 0 by rw [← hmul, ← hf, mul_zero]]
  have hprod : (r - 1) * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * r ^ (-(j : ℤ)) =
      ((k : ℝ) + 1) * r - 2 * (k : ℝ) := by
    rw [sub_one_mul_weighted_zpow_sum k hr_ne, hgeom, hr_zpow]; ring
  have hden_pos : 0 < ((k : ℝ) + 1) * r - 2 * (k : ℝ) := hprod ▸ mul_pos (by linarith) hsum_pos
  rw [kbonacciBinetCoeff_def, div_eq_div_iff hsum_pos.ne' hden_pos.ne']; linarith

/-- For every `2 ≤ k`, `0 < kbonacciBinetCoeff k` and `kbonacciBinetCoeff k < 1`. -/
theorem kbonacciBinetCoeff_mem_Ioo {k : ℕ} (hk : 2 ≤ k) :
    0 < kbonacciBinetCoeff k ∧ kbonacciBinetCoeff k < 1 := by
  set r := kbonacciDomRoot k
  have hr_pos : 0 < r := kbonacciDomRoot_pos hk
  have h1 : ∑ j ∈ Finset.Icc 1 k, r ^ (-(j : ℤ)) = 1 := by
    rw [← sum_inv_pow_kbonacciDomRoot hk]
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun i hi j hj _ ↦ by have := Finset.mem_Icc.mp hi; have := Finset.mem_Icc.mp hj; omega)
      (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega,
        by have := Finset.mem_range.mp hi; omega⟩, by omega⟩) (fun j hj ↦ ?_)
    rw [show j - 1 + 1 = j by have := Finset.mem_Icc.mp hj; omega, zpow_neg, zpow_natCast, inv_pow]
  have hgt1 : 1 < ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * r ^ (-(j : ℤ)) := by
    rw [← h1]
    refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨2, Finset.mem_Icc.mpr ⟨by omega, hk⟩, ?_⟩
    · simpa using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ j by exact_mod_cast (Finset.mem_Icc.mp hj).1)
        (zpow_pos hr_pos (-(j : ℤ))).le
    · have hp : 0 < r ^ (-(2 : ℤ)) := zpow_pos hr_pos _; push_cast; linarith
  rw [kbonacciBinetCoeff_def]; exact ⟨by positivity, (div_lt_one (by linarith)).mpr hgt1⟩

/-- For every `2 ≤ k`, `0 < kbonacciLekkerkerkerConst k` and `kbonacciLekkerkerkerConst k < 1`. -/
theorem kbonacciLekkerkerkerConst_mem_Ioo {k : ℕ} (hk : 2 ≤ k) :
    0 < kbonacciLekkerkerkerConst k ∧ kbonacciLekkerkerkerConst k < 1 := by
  obtain ⟨hpos, hlt⟩ := kbonacciBinetCoeff_mem_Ioo hk
  rw [kbonacciLekkerkerkerConst_def]; exact ⟨by linarith, by linarith⟩

private lemma sum_eval_div_derivative_nodal_eq_coeff {s : Finset ℂ} {f : ℂ[X]}
    (hf : f.degree < s.card) :
    (∑ z ∈ s, f.eval z / (derivative (Lagrange.nodal s id)).eval z) = f.coeff (s.card - 1) := by
  have hinj : Set.InjOn (id : ℂ → ℂ) s := Function.injective_id.injOn
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (s.card - 1)) (Lagrange.eq_interpolate hinj hf)
  rw [Lagrange.interpolate_apply, finsetSum_coeff] at hcoeff; rw [hcoeff]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [coeff_C_mul, show (Lagrange.basis s id z).coeff (s.card - 1) =
    (Lagrange.basis s id z).leadingCoeff by rw [leadingCoeff, Lagrange.natDegree_basis hinj hz],
    Lagrange.leadingCoeff_basis hinj hz]
  dsimp only [id_eq]
  rw [show (∏ w ∈ s.erase z, (z - w))⁻¹ = Lagrange.nodalWeight s id z by
      simp [Lagrange.nodalWeight, Finset.prod_inv_distrib],
    Lagrange.nodalWeight_eq_eval_derivative_nodal hz, div_eq_mul_inv]; rfl

private lemma eq_nodal_of_monic_of_nodup_roots {P : ℂ[X]} (hmon : P.Monic)
    (hnodup : P.roots.Nodup) : P = Lagrange.nodal P.roots.toFinset id := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hmon]
  rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]; rfl

/-- For `2 ≤ k`, `kbonacciCharPoly k` has `k` distinct complex roots. -/
theorem card_aroots_toFinset_kbonacciCharPoly {k : ℕ} (hk : 2 ≤ k) :
    ((kbonacciCharPoly k).aroots ℂ).toFinset.card = k := by
  have hsplit : ((kbonacciCharPoly k).map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  rw [Multiset.toFinset_card_of_nodup (nodup_aroots_kbonacciCharPoly hk), aroots_def,
    ← hsplit.natDegree_eq_card_roots, (monic_kbonacciCharPoly k).natDegree_map,
    natDegree_kbonacciCharPoly]

private noncomputable def binetRootWeight (k : ℕ) (z : ℂ) : ℂ :=
  (z - 1) / (((k : ℂ) + 1) * z - 2 * (k : ℂ))

private lemma binetRootWeight_eq_pow_div_deriv {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : aeval z (kbonacciCharPoly k) = 0) :
    binetRootWeight k z = z ^ (k - 1) / aeval z (derivative (kbonacciCharPoly k)) := by
  have hd_ne := aeval_derivative_kbonacciCharPoly_ne_zero hk hz
  have hz_ne1 : z - 1 ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0, aeval_one_kbonacciCharPoly] at hz
    have : (k : ℕ) = 1 := by exact_mod_cast (sub_eq_zero.mp hz).symm
    omega
  have hrel := sub_one_mul_aeval_derivative_of_root (by omega : 1 ≤ k) hz
  have hden_ne : ((k : ℂ) + 1) * z - 2 * (k : ℂ) ≠ 0 := fun h0 ↦
    mul_ne_zero hz_ne1 hd_ne (by rw [h0, mul_zero] at hrel; exact hrel)
  rw [binetRootWeight, div_eq_div_iff hden_ne hd_ne]; linear_combination hrel

private noncomputable def binetComplexSeq (k : ℕ) (m : ℤ) : ℂ :=
  ∑ z ∈ ((kbonacciCharPoly k).aroots ℂ).toFinset, binetRootWeight k z * z ^ (m - 1)

private lemma binetComplexSeq_rec {k : ℕ} (hk : 2 ≤ k) (m : ℤ) :
    binetComplexSeq k m = ∑ j ∈ Finset.Icc 1 k, binetComplexSeq k (m - j) := by
  simp only [binetComplexSeq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [← Finset.mul_sum]; congr 1; rw [Multiset.mem_toFinset, mem_aroots] at hz
  have hz0 := ne_zero_of_aeval_kbonacciCharPoly_eq_zero (by omega) hz.2
  have hp := sub_eq_zero.mp (aeval_kbonacciCharPoly k z ▸ hz.2)
  have hbij : (∑ j ∈ Finset.Icc 1 k, z ^ (m - (j : ℤ) - 1)) =
      z ^ (m - 1 - (k : ℤ)) * ∑ i ∈ Finset.range k, z ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ k - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun a ha b hb _ ↦ by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun i hi ↦ ⟨k - i, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hi; omega, by omega⟩,
        by have := Finset.mem_range.mp hi; omega⟩) (fun j hj ↦ ?_)
    have := Finset.mem_Icc.mp hj
    rw [← zpow_natCast z (k - j), ← zpow_add₀ hz0]; congr 1; omega
  rw [hbij, ← hp, ← zpow_natCast z k, ← zpow_add₀ hz0]; congr 1; omega

private lemma binetComplexSeq_init {k : ℕ} (hk : 2 ≤ k) {m : ℤ}
    (hlo : -(k : ℤ) + 2 ≤ m) (hhi : m ≤ 1) : binetComplexSeq k m = if m = 1 then 1 else 0 := by
  set s := ((kbonacciCharPoly k).aroots ℂ).toFinset
  have hcard : s.card = k := card_aroots_toFinset_kbonacciCharPoly hk
  let P : ℂ[X] := (kbonacciCharPoly k).map (algebraMap ℤ ℂ)
  have hP_nodal : P = Lagrange.nodal s id := by
    have hnd : P.roots.Nodup := by simpa [P, aroots_def] using nodup_aroots_kbonacciCharPoly hk
    simpa [s, P, aroots_def] using eq_nodal_of_monic_of_nodup_roots
      ((monic_kbonacciCharPoly k).map _) hnd
  let r : ℕ := (m + (k : ℤ) - 2).toNat
  have hr_lt : r < k := by omega
  have hsum : binetComplexSeq k m = ∑ z ∈ s, (X ^ r : ℂ[X]).eval z / (derivative P).eval z :=
    Finset.sum_congr rfl fun z hz ↦ by
      have hz_root := (mem_aroots.mp (Multiset.mem_toFinset.mp hz)).2
      have hz0 := ne_zero_of_aeval_kbonacciCharPoly_eq_zero (by omega) hz_root
      rw [binetRootWeight_eq_pow_div_deriv hk hz_root,
        show m - 1 = (r : ℤ) - ((k - 1 : ℕ) : ℤ) by omega, eval_pow, eval_X,
        show aeval z (derivative (kbonacciCharPoly k)) = (derivative P).eval z by
          rw [aeval_def, ← eval_map, Polynomial.derivative_map],
        div_mul_eq_mul_div, ← zpow_natCast z (k - 1), ← zpow_add₀ hz0,
        show ((k - 1 : ℕ) : ℤ) + ((r : ℤ) - ((k - 1 : ℕ) : ℤ)) = (r : ℤ) by ring, zpow_natCast]
  rw [hsum, hP_nodal, sum_eval_div_derivative_nodal_eq_coeff]
  · rw [hcard, coeff_X_pow]; split_ifs <;> first | rfl | omega
  · rw [hcard]; simpa [degree_X_pow] using hr_lt

/-- Existence of a real sequence on `ℤ` satisfying the `k`-bonacci initial conditions and linear
recurrence (`2 ≤ k`). -/
theorem exists_kbonacciIntSeq {k : ℕ} (hk : 2 ≤ k) :
    ∃ x : ℤ → ℝ, (∀ m : ℤ, -(k : ℤ) + 2 ≤ m → m ≤ 0 → x m = 0) ∧ x 1 = 1 ∧
      ∀ m : ℤ, x m = ∑ j ∈ Finset.Icc 1 k, x (m - j) :=
  ⟨fun m ↦ (binetComplexSeq k m).re,
    fun m hlo hhi ↦ by dsimp only; rw [binetComplexSeq_init hk hlo (by omega),
      ite_eq_right_iff.mpr (by omega), Complex.zero_re],
    by dsimp only; rw [binetComplexSeq_init hk (by omega) le_rfl,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Complex.one_re],
    fun m ↦ by dsimp only; rw [binetComplexSeq_rec hk m, Complex.re_sum]⟩

/-- Exact generalized Binet expansion for any integer-indexed sequence `x : ℤ → ℝ` satisfying the
`k`-bonacci initial conditions (`x_m = 0` for `-k + 2 ≤ m ≤ 0`, `x_1 = 1`) and recurrence
(`x_m = ∑_{j = 1}^k x_{m - j}` for all `m ∈ ℤ`). -/
theorem generalized_binet_exact_int {k : ℕ} (hk : 2 ≤ k) {x : ℤ → ℝ}
    (hx_zero : ∀ m : ℤ, -(k : ℤ) + 2 ≤ m → m ≤ 0 → x m = 0) (hx_one : x 1 = 1)
    (hx_rec : ∀ m : ℤ, x m = ∑ j ∈ Finset.Icc 1 k, x (m - j)) (m : ℤ) :
    (x m : ℂ) = ∑ z ∈ ((kbonacciCharPoly k).aroots ℂ).toFinset,
      ((z - 1) / (((k : ℂ) + 1) * z - 2 * (k : ℂ))) * z ^ (m - 1) := by
  change (x m : ℂ) = binetComplexSeq k m
  have hup : ∀ n : ℤ, -(k : ℤ) + 2 ≤ n → (x n : ℂ) = binetComplexSeq k n := fun n hn ↦ by
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = -(k : ℤ) + 2 + (d : ℤ) := ⟨(n - (-(k : ℤ) + 2)).toNat, by omega⟩
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hd : d ≤ k - 1
      · rw [binetComplexSeq_init hk (by omega) (by omega)]; split_ifs with hm1
        · rw [hm1, hx_one, Complex.ofReal_one]
        · rw [hx_zero _ (by omega) (by omega), Complex.ofReal_zero]
      · rw [hx_rec, Complex.ofReal_sum, binetComplexSeq_rec hk]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have := Finset.mem_Icc.mp hj
        rw [show -(k : ℤ) + 2 + (d : ℤ) - (j : ℤ) = -(k : ℤ) + 2 + ((d - j : ℕ) : ℤ) by omega]
        exact ih (d - j) (by omega) (by omega)
  by_cases hge : -(k : ℤ) + 2 ≤ m
  · exact hup m hge
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = -(k : ℤ) + 1 - (d : ℤ) :=
      ⟨((-(k : ℤ) + 1) - m).toNat, by omega⟩
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      have helper : ∀ t : ℤ, -(k : ℤ) + 2 - (d : ℤ) ≤ t → (x t : ℂ) = binetComplexSeq k t :=
        fun t ht ↦ if ht_ge : -(k : ℤ) + 2 ≤ t then hup t ht_ge else by
          obtain ⟨d', rfl⟩ : ∃ d' : ℕ, t = -(k : ℤ) + 1 - (d' : ℤ) :=
            ⟨((-(k : ℤ) + 1) - t).toNat, by omega⟩
          exact ih d' (by omega) (by omega)
      let m' : ℤ := 1 - (d : ℤ)
      have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotMem : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
      have hsplit_x : (x m' : ℂ) = (∑ j ∈ Finset.Icc 1 (k - 1), (x (m' - j) : ℂ)) +
          (x (m' - k) : ℂ) := by
        rw [hx_rec m', hIcc, Finset.sum_insert hnotMem, Complex.ofReal_add, Complex.ofReal_sum,
          add_comm]
      have hsplit_b : binetComplexSeq k m' =
          (∑ j ∈ Finset.Icc 1 (k - 1), binetComplexSeq k (m' - j)) +
            binetComplexSeq k (m' - k) := by
        rw [binetComplexSeq_rec hk m', hIcc, Finset.sum_insert hnotMem, add_comm]
      have heq_m' := helper m' (by dsimp [m']; omega)
      have heq_sum : (∑ j ∈ Finset.Icc 1 (k - 1), (x (m' - j) : ℂ)) =
          ∑ j ∈ Finset.Icc 1 (k - 1), binetComplexSeq k (m' - j) :=
        Finset.sum_congr rfl fun j hj ↦
          helper (m' - j) (by have := Finset.mem_Icc.mp hj; dsimp [m']; omega)
      rw [← show m' - (k : ℤ) = -(k : ℤ) + 1 - (d : ℤ) by dsimp [m']; omega]
      linear_combination -hsplit_x + heq_m' + hsplit_b - heq_sum

/-- Exact generalized Binet expansion on `ℕ` (`u n = x_{n + 1}`) for any sequence `u : ℕ → ℝ`
with `u 0 = 1`, `u n = ∑_{j = 1}^n u (n - j)` for `1 ≤ n < k`, and
`u (n + k) = ∑_{j = 0}^{k - 1} u (n + j)` for all `n : ℕ`. -/
theorem generalized_binet_exact_nat {k : ℕ} (hk : 2 ≤ k) {u : ℕ → ℝ} (hu_zero : u 0 = 1)
    (hu_init : ∀ n : ℕ, 1 ≤ n → n < k → u n = ∑ j ∈ Finset.Icc 1 n, u (n - j))
    (hu_rec : ∀ n : ℕ, u (n + k) = ∑ j ∈ Finset.range k, u (n + j)) (n : ℕ) :
    (u n : ℂ) = ∑ z ∈ ((kbonacciCharPoly k).aroots ℂ).toFinset,
      ((z - 1) / (((k : ℂ) + 1) * z - 2 * (k : ℂ))) * z ^ n := by
  have hmain : ∀ q : ℕ, (u q : ℂ) = binetComplexSeq k ((q : ℤ) + 1) := fun q ↦ by
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      rcases eq_or_ne q 0 with rfl | hq0
      · rw [hu_zero, Complex.ofReal_one]
        simpa using (binetComplexSeq_init hk (by omega) le_rfl).symm
      · by_cases hqk : q < k
        · rw [hu_init q (Nat.one_le_iff_ne_zero.mpr hq0) hqk, Complex.ofReal_sum,
            binetComplexSeq_rec hk ((q : ℤ) + 1)]
          have hdisj : Disjoint (Finset.Icc 1 q) (Finset.Icc (q + 1) k) :=
            Finset.disjoint_left.mpr fun j h1 h2 ↦ by
              have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
          rw [show Finset.Icc 1 k = Finset.Icc 1 q ∪ Finset.Icc (q + 1) k by
            ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega, Finset.sum_union hdisj,
            Finset.sum_eq_zero (s := Finset.Icc (q + 1) k) (fun j hj ↦ by
              have := Finset.mem_Icc.mp hj
              rw [binetComplexSeq_init hk (by omega) (by omega), ite_eq_right_iff.mpr (by omega)]),
            add_zero]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have := Finset.mem_Icc.mp hj
          rw [show (q : ℤ) + 1 - (j : ℤ) = ((q - j : ℕ) : ℤ) + 1 by omega]
          exact ih (q - j) (by omega)
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = m + k := ⟨q - k, by omega⟩
          rw [hu_rec m, Complex.ofReal_sum, binetComplexSeq_rec hk (((m + k : ℕ) : ℤ) + 1)]
          refine Finset.sum_bij (fun j _ ↦ k - j)
            (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩)
            (fun a ha b hb _ ↦ by
              have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
            (fun i hi ↦ ⟨k - i, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
              by have := Finset.mem_Icc.mp hi; omega⟩) (fun j hj ↦ ?_)
          have := Finset.mem_range.mp hj
          rw [show ((m + k : ℕ) : ℤ) + 1 - ((k - j : ℕ) : ℤ) = ((m + j : ℕ) : ℤ) + 1 by omega]
          exact ih (m + j) (by omega)
  rw [hmain n]; simp [binetComplexSeq, binetRootWeight]

/-- Canonical tuple `Fin k → ℂ` enumerating the `k` distinct complex roots of `kbonacciCharPoly k`
in non-increasing order of modulus `‖λ₀‖ ≥ ‖λ₁‖ ≥ … ≥ ‖λ_{k - 1}‖` (`2 ≤ k`). -/
noncomputable def kbonacciOrderedRoots {k : ℕ} (hk : 2 ≤ k) : Fin k → ℂ := by
  classical
  let l := (((kbonacciCharPoly k).aroots ℂ).toFinset.toList).mergeSort
    (fun z w : ℂ ↦ decide (‖w‖ ≤ ‖z‖))
  have hlen : l.length = k := by
    dsimp [l]
    rw [List.length_mergeSort, Finset.length_toList, card_aroots_toFinset_kbonacciCharPoly hk]
  exact fun i ↦ l[i.val]'(by omega)

/-- `kbonacciOrderedRoots hk` is injective, consists of roots of `kbonacciCharPoly k`, and is
ordered in non-increasing modulus. -/
theorem kbonacciOrderedRoots_spec {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (kbonacciOrderedRoots hk) ∧
      (∀ i : Fin k, aeval (kbonacciOrderedRoots hk i) (kbonacciCharPoly k) = 0) ∧
        ∀ i j : Fin k, i ≤ j → ‖kbonacciOrderedRoots hk j‖ ≤ ‖kbonacciOrderedRoots hk i‖ := by
  classical
  let s := ((kbonacciCharPoly k).aroots ℂ).toFinset
  let le : ℂ → ℂ → Bool := fun z w ↦ decide (‖w‖ ≤ ‖z‖)
  let l := s.toList.mergeSort le
  have hperm : List.Perm l s.toList := List.mergeSort_perm s.toList le
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList s)
  have hlen : l.length = k := by
    rw [hperm.length_eq, Finset.length_toList, card_aroots_toFinset_kbonacciCharPoly hk]
  have hpair : l.Pairwise (fun z w ↦ le z w = true) := List.pairwise_mergeSort (le := le)
    (fun _ _ _ hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
    (fun a b ↦ Bool.or_eq_true _ _ |>.mpr ((le_total ‖b‖ ‖a‖).imp decide_eq_true decide_eq_true))
    s.toList
  have heq : ∀ i : Fin k, kbonacciOrderedRoots hk i = l[i.val]'(by omega) := fun _ ↦ rfl
  refine ⟨fun i j hij ↦ Fin.ext (hnodup.getElem_inj_iff.mp (by rwa [heq i, heq j] at hij)),
    fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [heq i]; exact (mem_aroots.mp (Multiset.mem_toFinset.mp
      (Finset.mem_toList.mp (hperm.subset (List.getElem_mem _))))).2
  · rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · rw [heq i, heq j]; exact of_decide_eq_true
        (List.pairwise_iff_getElem.mp hpair i.val j.val (by omega) (by omega) hlt)

private lemma image_eq_aroots_toFinset {k : ℕ} (hk : 2 ≤ k) {lam : Fin k → ℂ}
    (hinj : Function.Injective lam)
    (hroots : ∀ i : Fin k, aeval (lam i) (kbonacciCharPoly k) = 0) : by
      classical exact Finset.univ.image lam = ((kbonacciCharPoly k).aroots ℂ).toFinset := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨(monic_kbonacciCharPoly k).ne_zero, hroots i⟩)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin,
      card_aroots_toFinset_kbonacciCharPoly hk]

/-- Any injective enumeration `lam : Fin k → ℂ` of the roots of `kbonacciCharPoly k` (`2 ≤ k`)
ordered by non-increasing modulus starts at `kbonacciDomRoot k` with `0 < ‖lam 1‖ < 1`. -/
theorem orderedRoots_dom_and_subdom {k : ℕ} (hk : 2 ≤ k) {lam : Fin k → ℂ}
    (hinj : Function.Injective lam) (hroots : ∀ i : Fin k, aeval (lam i) (kbonacciCharPoly k) = 0)
    (hord : ∀ i j : Fin k, i ≤ j → ‖lam j‖ ≤ ‖lam i‖) :
    lam ⟨0, by omega⟩ = (kbonacciDomRoot k : ℂ) ∧ 0 < ‖lam ⟨1, hk⟩‖ ∧ ‖lam ⟨1, hk⟩‖ < 1 := by
  classical
  have hdom_mem : (kbonacciDomRoot k : ℂ) ∈ Finset.univ.image lam := by
    rw [image_eq_aroots_toFinset hk hinj hroots, Multiset.mem_toFinset, mem_aroots]
    exact ⟨(monic_kbonacciCharPoly k).ne_zero,
      by simpa [aeval_kbonacciCharPoly] using congrArg Complex.ofReal (aeval_kbonacciDomRoot hk)⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hdom_mem
  have hle := hord ⟨0, by omega⟩ i₀ (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  rw [hi₀, Complex.norm_real, Real.norm_of_nonneg (kbonacciDomRoot_pos hk).le] at hle
  have hlam0 : lam ⟨0, by omega⟩ = (kbonacciDomRoot k : ℂ) := by
    by_contra hne
    linarith [one_lt_kbonacciDomRoot hk,
      norm_lt_one_of_aeval_kbonacciCharPoly_eq_zero hk (hroots ⟨0, by omega⟩) hne]
  exact ⟨hlam0, norm_pos_iff.mpr (ne_zero_of_aeval_kbonacciCharPoly_eq_zero (by omega)
    (hroots ⟨1, hk⟩)), norm_lt_one_of_aeval_kbonacciCharPoly_eq_zero hk (hroots ⟨1, hk⟩)
      (hlam0 ▸ fun h ↦ absurd (hinj h) (by simp))⟩

/-- Quantitative subdominant root error bound `|u n - a₁(k) λ₁(k)^n| ≤ C ‖λ₂‖^n`. -/
theorem generalized_binet_bound {k : ℕ} (hk : 2 ≤ k) {lam : Fin k → ℂ}
    (hinj : Function.Injective lam) (hroots : ∀ i : Fin k, aeval (lam i) (kbonacciCharPoly k) = 0)
    (hord : ∀ i j : Fin k, i ≤ j → ‖lam j‖ ≤ ‖lam i‖) {u : ℕ → ℝ} (hu_zero : u 0 = 1)
    (hu_init : ∀ n : ℕ, 1 ≤ n → n < k → u n = ∑ j ∈ Finset.Icc 1 n, u (n - j))
    (hu_rec : ∀ n : ℕ, u (n + k) = ∑ j ∈ Finset.range k, u (n + j)) :
    ∃ C > 0, ∀ n : ℕ,
      |u n - kbonacciBinetCoeff k * (kbonacciDomRoot k) ^ n| ≤ C * ‖lam ⟨1, hk⟩‖ ^ n := by
  classical
  obtain ⟨hlam0, _, _⟩ := orderedRoots_dom_and_subdom hk hinj hroots hord
  let i0 : Fin k := ⟨0, by omega⟩
  let rest : Finset (Fin k) := Finset.univ.erase i0
  let C : ℝ := 1 + ∑ i ∈ rest, ‖binetRootWeight k (lam i)‖
  refine ⟨C, by linarith [Finset.sum_nonneg (s := rest) (fun i _ ↦
    norm_nonneg (binetRootWeight k (lam i)))], fun n ↦ ?_⟩
  have hexact := generalized_binet_exact_nat hk hu_zero hu_init hu_rec n
  change (u n : ℂ) = ∑ z ∈ ((kbonacciCharPoly k).aroots ℂ).toFinset, binetRootWeight k z * z ^ n
    at hexact
  rw [← image_eq_aroots_toFinset hk hinj hroots, Finset.sum_image (fun _ _ _ _ hab ↦ hinj hab),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hexact
  have hhead : binetRootWeight k (lam i0) * (lam i0) ^ n =
      (kbonacciBinetCoeff k : ℂ) * (kbonacciDomRoot k : ℂ) ^ n := by
    rw [hlam0, kbonacciBinetCoeff_eq_div hk, binetRootWeight]; push_cast; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, show
    ((u n - kbonacciBinetCoeff k * (kbonacciDomRoot k) ^ n : ℝ) : ℂ) =
      ∑ i ∈ rest, binetRootWeight k (lam i) * (lam i) ^ n by push_cast; rw [hexact, hhead]; ring]
  calc ‖∑ i ∈ rest, binetRootWeight k (lam i) * (lam i) ^ n‖
      ≤ ∑ i ∈ rest, ‖binetRootWeight k (lam i)‖ * ‖lam i‖ ^ n :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, norm_pow])
    _ ≤ ∑ i ∈ rest, ‖binetRootWeight k (lam i)‖ * ‖lam ⟨1, hk⟩‖ ^ n :=
        Finset.sum_le_sum fun i hi ↦ by
          have hi_ge : (⟨1, hk⟩ : Fin k) ≤ i := Fin.le_iff_val_le_val.mpr
            (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0))
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hord _ _ hi_ge) n)
            (norm_nonneg _)
    _ ≤ C * ‖lam ⟨1, hk⟩‖ ^ n := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (pow_nonneg (norm_nonneg _) n)

/-- Generalized Binet asymptotic formula `x_{n + 1} = a₁ λ₁^n + O(n^{k - 2} λ₂^n)` as `n → ∞`. -/
theorem generalized_binet_isBigO {k : ℕ} (hk : 2 ≤ k) {lam : Fin k → ℂ}
    (hinj : Function.Injective lam) (hroots : ∀ i : Fin k, aeval (lam i) (kbonacciCharPoly k) = 0)
    (hord : ∀ i j : Fin k, i ≤ j → ‖lam j‖ ≤ ‖lam i‖) {u : ℕ → ℝ} (hu_zero : u 0 = 1)
    (hu_init : ∀ n : ℕ, 1 ≤ n → n < k → u n = ∑ j ∈ Finset.Icc 1 n, u (n - j))
    (hu_rec : ∀ n : ℕ, u (n + k) = ∑ j ∈ Finset.range k, u (n + j)) :
    (fun n : ℕ ↦ u n - kbonacciBinetCoeff k * (kbonacciDomRoot k) ^ n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ (k - 2) * (lam ⟨1, hk⟩) ^ n) := by
  obtain ⟨C, hC_pos, hC⟩ := generalized_binet_bound hk hinj hroots hord hu_zero hu_init hu_rec
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, norm_mul, norm_pow, Complex.norm_natCast, norm_pow]
  exact (hC n).trans (by simpa using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (one_le_pow₀ (by exact_mod_cast hn)) (pow_nonneg (norm_nonneg _) n)) hC_pos.le)

/-! ### 5. Negative-index `3`-bonacci complex recurrence and rational root/coefficient bounds -/

/-- Complex encoding `Z_{-n} = X_{-n, 1} + i X_{-n, 2}` of the negative-index `3`-bonacci vectors,
with `Z_0 = 0`, `Z_{-1} = 1`, `Z_{-2} = i`, `Z_{-(n + 3)} = Z_{-n} - Z_{-(n + 1)} - Z_{-(n + 2)}`.
-/
def tribonacciNegComplex : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | 2 => Complex.I
  | n + 3 => tribonacciNegComplex n - tribonacciNegComplex (n + 1) - tribonacciNegComplex (n + 2)

@[simp, grind =] theorem tribonacciNegComplex_zero : tribonacciNegComplex 0 = 0 := by rfl
@[simp, grind =] theorem tribonacciNegComplex_one : tribonacciNegComplex 1 = 1 := by rfl
@[simp, grind =] theorem tribonacciNegComplex_two : tribonacciNegComplex 2 = Complex.I := by rfl

@[simp, grind =]
theorem tribonacciNegComplex_add_three (n : ℕ) :
    tribonacciNegComplex (n + 3) =
      tribonacciNegComplex n - tribonacciNegComplex (n + 1) - tribonacciNegComplex (n + 2) := by rfl

/-- Reciprocal `3`-bonacci characteristic polynomial `X ^ 3 + X ^ 2 + X - 1`. -/
noncomputable def tribonacciRecipPoly : ℤ[X] := X ^ 3 + X ^ 2 + X - 1

/-- Unfolding equation for `tribonacciRecipPoly`. -/
theorem tribonacciRecipPoly_def : tribonacciRecipPoly = X ^ 3 + X ^ 2 + X - 1 := by rfl

/-- Unique real root `ε = 1 / λ₁(3) ∈ (0.543689, 0.543690)` of `tribonacciRecipPoly`. -/
noncomputable def tribonacciEps : ℝ := (kbonacciDomRoot 3)⁻¹

/-- Unfolding equation for `tribonacciEps`. -/
theorem tribonacciEps_def : tribonacciEps = (kbonacciDomRoot 3)⁻¹ := by rfl

/-- `tribonacciEps` satisfies `ε ^ 3 + ε ^ 2 + ε - 1 = 0`. -/
theorem tribonacciEps_cubic : tribonacciEps ^ 3 + tribonacciEps ^ 2 + tribonacciEps - 1 = 0 := by
  have hroot := aeval_kbonacciDomRoot (by norm_num : 2 ≤ 3)
  rw [kbonacciCharPoly_three] at hroot; simp only [map_sub, map_pow, aeval_X, map_one] at hroot
  have hne : kbonacciDomRoot 3 ≠ 0 := (kbonacciDomRoot_pos (by norm_num)).ne'
  rw [tribonacciEps_def]; field_simp; linarith

/-- `tribonacciEps` is the unique real root of `X ^ 3 + X ^ 2 + X - 1`. -/
theorem eq_tribonacciEps_of_cubic {x : ℝ} (hx : x ^ 3 + x ^ 2 + x - 1 = 0) :
    x = tribonacciEps := by
  refine StrictMono.injective (f := fun t : ℝ ↦ t ^ 3 + t ^ 2 + t - 1) (fun a b hab ↦ ?_)
    (hx.trans tribonacciEps_cubic.symm)
  dsimp only
  linarith [show (b ^ 3 + b ^ 2 + b - 1) - (a ^ 3 + a ^ 2 + a - 1) =
      (b - a) * ((a + b / 2 + 1 / 2) ^ 2 + 3 / 4 * (b + 1 / 3) ^ 2 + 2 / 3) by ring,
    mul_pos (sub_pos.mpr hab)
      (by positivity : 0 < (a + b / 2 + 1 / 2) ^ 2 + 3 / 4 * (b + 1 / 3) ^ 2 + 2 / 3)]

private lemma tribonacciEps_tight_bounds :
    (5436890 / 10000000 : ℝ) < tribonacciEps ∧ tribonacciEps < (5436891 / 10000000 : ℝ) := by
  have hcub := tribonacciEps_cubic
  have hpos : 0 < tribonacciEps := inv_pos.mpr (kbonacciDomRoot_pos (by norm_num))
  refine ⟨by by_contra hle; push Not at hle
             have h1 : 0 ≤ (5436890 / 10000000 - tribonacciEps) * (tribonacciEps ^ 2 +
                 (5436890 / 10000000 + 1) * tribonacciEps +
                   ((5436890 / 10000000) ^ 2 + 5436890 / 10000000 + 1)) :=
               mul_nonneg (by linarith) (by positivity)
             linarith [show (5436890 / 10000000 : ℝ) ^ 3 + (5436890 / 10000000 : ℝ) ^ 2 +
               5436890 / 10000000 - 1 < 0 by norm_num],
          by by_contra hge; push Not at hge
             have h1 : 0 ≤ (tribonacciEps - 5436891 / 10000000) * (tribonacciEps ^ 2 +
                 (5436891 / 10000000 + 1) * tribonacciEps +
                   ((5436891 / 10000000) ^ 2 + 5436891 / 10000000 + 1)) :=
               mul_nonneg (by linarith) (by positivity)
             linarith [show 0 < (5436891 / 10000000 : ℝ) ^ 3 + (5436891 / 10000000 : ℝ) ^ 2 +
               5436891 / 10000000 - 1 by norm_num]⟩

/-- Rational interval bounds `0.54368 < tribonacciEps < 0.54370`. -/
theorem tribonacciEps_bounds : (0.54368 : ℝ) < tribonacciEps ∧ tribonacciEps < (0.54370 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tribonacciEps_tight_bounds; exact ⟨by linarith, by linarith⟩

private lemma mem_Ioo_of_sq_mul {x a b d num : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < d) (h : x ^ 2 * d = num) (hlo : a ^ 2 * d < num) (hhi : num < b ^ 2 * d) :
    a < x ∧ x < b :=
  ⟨by have : a ^ 2 < x ^ 2 := by nlinarith
      nlinarith,
   by have : x ^ 2 < b ^ 2 := by nlinarith
      nlinarith⟩

/-- Modulus `r = 1 / √ε` of the complex conjugate roots of `tribonacciRecipPoly`. -/
noncomputable def tribonacciRad : ℝ := 1 / √tribonacciEps

/-- Unfolding equation for `tribonacciRad`. -/
theorem tribonacciRad_def : tribonacciRad = 1 / √tribonacciEps := by rfl

/-- `tribonacciRad` is positive and satisfies `tribonacciRad ^ 2 * tribonacciEps = 1`. -/
theorem tribonacciRad_sq_mul_eps : 0 < tribonacciRad ∧ tribonacciRad ^ 2 * tribonacciEps = 1 := by
  have heps_pos : 0 < tribonacciEps := by linarith [tribonacciEps_bounds.1]
  refine ⟨by rw [tribonacciRad_def]; positivity, ?_⟩
  rw [tribonacciRad_def, div_pow, one_pow, Real.sq_sqrt heps_pos.le, div_mul_cancel₀ _ heps_pos.ne']

/-- Rational interval bounds `1.35620 < tribonacciRad < 1.35621`. -/
theorem tribonacciRad_bounds : (1.35620 : ℝ) < tribonacciRad ∧ tribonacciRad < (1.35621 : ℝ) := by
  obtain ⟨heps_lo, heps_hi⟩ := tribonacciEps_tight_bounds
  obtain ⟨hrad_pos, hsq⟩ := tribonacciRad_sq_mul_eps
  exact mem_Ioo_of_sq_mul hrad_pos.le (by norm_num) (by norm_num) (by linarith) hsq
    (by nlinarith) (by nlinarith)

/-- Argument `θ = arccos (-(1 + ε) / (2 r)) ∈ (0, π)` of the upper-half-plane root of
`tribonacciRecipPoly`. -/
noncomputable def tribonacciAngle : ℝ :=
  Real.arccos (-(1 + tribonacciEps) / (2 * tribonacciRad))

/-- Unfolding equation for `tribonacciAngle`. -/
theorem tribonacciAngle_def :
    tribonacciAngle = Real.arccos (-(1 + tribonacciEps) / (2 * tribonacciRad)) := by rfl

private lemma cos_arg_sq_eq :
    (-(1 + tribonacciEps) / (2 * tribonacciRad)) ^ 2 = (1 + tribonacciEps ^ 2) / 4 := by
  obtain ⟨hrad_pos, hsq⟩ := tribonacciRad_sq_mul_eps
  have hrad_ne : tribonacciRad ≠ 0 := hrad_pos.ne'
  have h1 : (-(1 + tribonacciEps) / (2 * tribonacciRad)) ^ 2 * 4 *
      (tribonacciRad ^ 2 * tribonacciEps) = (1 + tribonacciEps) ^ 2 * tribonacciEps := by
    field_simp; ring
  rw [hsq, mul_one] at h1
  linear_combination (1 / 4) * h1 + (1 / 4) * tribonacciEps_cubic

/-- Trigonometric identities for `tribonacciAngle`: `cos θ = -(1 + ε) / (2 r)`,
`cos θ ^ 2 = (1 + ε ^ 2) / 4`, and `sin θ = √((3 - ε ^ 2) / 4) > 0`. -/
theorem cos_and_sin_tribonacciAngle :
    Real.cos tribonacciAngle = -(1 + tribonacciEps) / (2 * tribonacciRad) ∧
      Real.cos tribonacciAngle ^ 2 = (1 + tribonacciEps ^ 2) / 4 ∧
        Real.sin tribonacciAngle = √((3 - tribonacciEps ^ 2) / 4) ∧
          0 < Real.sin tribonacciAngle := by
  obtain ⟨heps_lo, heps_hi⟩ := tribonacciEps_bounds
  have hsq := cos_arg_sq_eq
  have hlt1 : (-(1 + tribonacciEps) / (2 * tribonacciRad)) ^ 2 < 1 := by rw [hsq]; nlinarith
  have hcos : Real.cos tribonacciAngle = -(1 + tribonacciEps) / (2 * tribonacciRad) :=
    Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin : Real.sin tribonacciAngle = √((3 - tribonacciEps ^ 2) / 4) := by
    rw [tribonacciAngle_def, Real.sin_arccos, hsq]; congr 1; ring
  exact ⟨hcos, hcos ▸ hsq, hsin, hsin ▸ Real.sqrt_pos.mpr (by nlinarith)⟩

private lemma neg_cos_shift_bounds {t a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (hlo : a < t - 2 * π / 3) (hhi : t - 2 * π / 3 < b) :
    1 / 2 * (1 - b ^ 2 / 2 - b ^ 4 * (5 / 96)) +
        (1732050 / 1000000) / 2 * (a - b ^ 3 / 6 - b ^ 5 / 100) ≤ -Real.cos t ∧
      -Real.cos t ≤ 1 / 2 * (1 - a ^ 2 / 2 + b ^ 4 * (5 / 96)) +
        (1732051 / 1000000) / 2 * (b - a ^ 3 / 6 + b ^ 5 / 100) := by
  set x : ℝ := t - 2 * π / 3
  have hx_pos : 0 < x := ha.trans hlo
  have hx_le1 : |x| ≤ 1 := by rw [abs_of_pos hx_pos]; exact hhi.le.trans hb
  have hcb := abs_sub_le_iff.mp (Real.cos_bound hx_le1)
  have hsb := abs_sub_le_iff.mp (Real.sin_bound hx_le1)
  rw [abs_of_pos hx_pos] at hcb hsb
  have hsqrt3_lo : (1732050 / 1000000 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt3_hi : √3 < (1732051 / 1000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [show -Real.cos t = 1 / 2 * Real.cos x + √3 / 2 * Real.sin x by
    rw [show t = (π - π / 3) + x by dsimp [x]; ring, Real.cos_add, Real.cos_pi_sub,
      Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring]
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith [Real.pi_gt_three])
  have hsin_lo : a - b ^ 3 / 6 - b ^ 5 / 100 ≤ Real.sin x := by
    linarith [hsb.2, pow_le_pow_left₀ hx_pos.le hhi.le 3, pow_le_pow_left₀ hx_pos.le hhi.le 5]
  have hsin_hi : Real.sin x ≤ b - a ^ 3 / 6 + b ^ 5 / 100 := by
    linarith [hsb.1, pow_le_pow_left₀ ha.le hlo.le 3, pow_le_pow_left₀ hx_pos.le hhi.le 5]
  have hcos_lo : 1 - b ^ 2 / 2 - b ^ 4 * (5 / 96) ≤ Real.cos x := by
    linarith [hcb.2, pow_le_pow_left₀ hx_pos.le hhi.le 2, pow_le_pow_left₀ hx_pos.le hhi.le 4]
  have hcos_hi : Real.cos x ≤ 1 - a ^ 2 / 2 + b ^ 4 * (5 / 96) := by
    linarith [hcb.1, pow_le_pow_left₀ ha.le hlo.le 2, pow_le_pow_left₀ hx_pos.le hhi.le 4]
  refine ⟨?_, by nlinarith⟩
  by_cases hslo : 0 ≤ a - b ^ 3 / 6 - b ^ 5 / 100
  · nlinarith
  · linarith [mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ (1732050 / 1000000) / 2)
      (by linarith : a - b ^ 3 / 6 - b ^ 5 / 100 ≤ 0),
      mul_nonneg (by positivity : (0 : ℝ) ≤ √3 / 2) hsin_nn]

/-- Rational interval bounds `2.17623 < tribonacciAngle < 2.17624`. -/
theorem tribonacciAngle_bounds :
    (2.17623 : ℝ) < tribonacciAngle ∧ tribonacciAngle < (2.17624 : ℝ) := by
  obtain ⟨heps_lo, heps_hi⟩ := tribonacciEps_tight_bounds
  obtain ⟨hcos, hcos_sq, _, _⟩ := cos_and_sin_tribonacciAngle
  have hcos_neg : Real.cos tribonacciAngle < 0 :=
    hcos ▸ div_neg_of_neg_of_pos (by linarith) (mul_pos (by norm_num) tribonacciRad_sq_mul_eps.1)
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hth_Icc : tribonacciAngle ∈ Set.Icc 0 π :=
    ⟨tribonacciAngle_def ▸ Real.arccos_nonneg _, tribonacciAngle_def ▸ Real.arccos_le_pi _⟩
  constructor
  · obtain ⟨h_lo1, h_hi1⟩ := neg_cos_shift_bounds (t := 2.17623) (a := 2.17623 - 2 * 3.141593 / 3)
      (b := 2.17623 - 2 * 3.141592 / 3) (by norm_num) (by norm_num) (by linarith) (by linarith)
    have hnc_nn : 0 ≤ -Real.cos 2.17623 := by linarith
    have hnc_hi : -Real.cos 2.17623 < 569120 / 1000000 := by linarith
    have hsq_lt : (-Real.cos 2.17623) ^ 2 < (-Real.cos tribonacciAngle) ^ 2 := by
      rw [neg_sq, neg_sq, hcos_sq]; nlinarith
    have hcos_lt : Real.cos tribonacciAngle < Real.cos 2.17623 := by nlinarith
    by_contra hle; push Not at hle
    linarith [Real.strictAntiOn_cos.antitoneOn hth_Icc ⟨by norm_num, by linarith⟩ hle]
  · obtain ⟨h_lo2, _⟩ := neg_cos_shift_bounds (t := 2.17624) (a := 2.17624 - 2 * 3.141593 / 3)
      (b := 2.17624 - 2 * 3.141592 / 3) (by norm_num) (by norm_num) (by linarith) (by linarith)
    have hnc_lo : 569124 / 1000000 < -Real.cos 2.17624 := by linarith
    have hsq_gt : (-Real.cos tribonacciAngle) ^ 2 < (-Real.cos 2.17624) ^ 2 := by
      rw [neg_sq, neg_sq, hcos_sq]; nlinarith
    have hcos_gt : Real.cos 2.17624 < Real.cos tribonacciAngle := by nlinarith
    by_contra hge; push Not at hge
    linarith [Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩ hth_Icc hge]

private noncomputable def tribonacciRootPos : ℂ :=
  (tribonacciRad : ℂ) * Complex.exp (Complex.I * (tribonacciAngle : ℂ))
private noncomputable def tribonacciRootNeg : ℂ :=
  (tribonacciRad : ℂ) * Complex.exp (-Complex.I * (tribonacciAngle : ℂ))
/-- Exact complex coefficient `A` on `(r e^{i θ})^n` in `tribonacciNegComplex`. -/
noncomputable def tribonacciCoeffA : ℂ :=
  (tribonacciRootPos + 1 + Complex.I) / (3 * tribonacciRootPos ^ 2 + 2 * tribonacciRootPos + 1)
/-- Exact complex coefficient `B` on `(r e^{-i θ})^n` in `tribonacciNegComplex`. -/
noncomputable def tribonacciCoeffB : ℂ :=
  (tribonacciRootNeg + 1 + Complex.I) / (3 * tribonacciRootNeg ^ 2 + 2 * tribonacciRootNeg + 1)
/-- Exact complex coefficient `C` on `ε^n` in `tribonacciNegComplex`. -/
noncomputable def tribonacciCoeffC : ℂ :=
  ((tribonacciEps : ℂ) + 1 + Complex.I) /
    (3 * (tribonacciEps : ℂ) ^ 2 + 2 * (tribonacciEps : ℂ) + 1)

private lemma tribonacciRoots_vieta :
    tribonacciRootPos + tribonacciRootNeg = -(1 + (tribonacciEps : ℂ)) ∧
      tribonacciRootPos * tribonacciRootNeg * (tribonacciEps : ℂ) = 1 ∧
        tribonacciRootPos.re = -(1 + tribonacciEps) / 2 ∧
          tribonacciRootPos.im = tribonacciRad * Real.sin tribonacciAngle ∧
            tribonacciRootNeg.re = -(1 + tribonacciEps) / 2 ∧
              tribonacciRootNeg.im = -(tribonacciRad * Real.sin tribonacciAngle) := by
  obtain ⟨hcos, _, _, _⟩ := cos_and_sin_tribonacciAngle
  obtain ⟨hrad_pos, hsq⟩ := tribonacciRad_sq_mul_eps
  have hexp_pos : Complex.exp (Complex.I * (tribonacciAngle : ℂ)) =
      (Real.cos tribonacciAngle : ℂ) + (Real.sin tribonacciAngle : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-Complex.I * (tribonacciAngle : ℂ)) =
      (Real.cos tribonacciAngle : ℂ) - (Real.sin tribonacciAngle : ℂ) * Complex.I := by
    rw [show -Complex.I * (tribonacciAngle : ℂ) = ((-tribonacciAngle : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hrad_ne : (tribonacciRad : ℂ) ≠ 0 := by exact_mod_cast hrad_pos.ne'
  have hw_pos : tribonacciRootPos = ((-(1 + tribonacciEps) / 2 : ℝ) : ℂ) +
      ((tribonacciRad * Real.sin tribonacciAngle : ℝ) : ℂ) * Complex.I := by
    rw [tribonacciRootPos, hexp_pos, hcos]; push_cast; field_simp
  have hw_neg : tribonacciRootNeg = ((-(1 + tribonacciEps) / 2 : ℝ) : ℂ) -
      ((tribonacciRad * Real.sin tribonacciAngle : ℝ) : ℂ) * Complex.I := by
    rw [tribonacciRootNeg, hexp_neg, hcos]; push_cast; field_simp
  refine ⟨by rw [hw_pos, hw_neg]; push_cast; ring, ?_,
    by simp only [hw_pos, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring,
    by simp only [hw_pos, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add],
    by simp only [hw_neg, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring,
    by simp only [hw_neg, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_sub]⟩
  rw [tribonacciRootPos, tribonacciRootNeg]
  have hexp_mul : Complex.exp (Complex.I * (tribonacciAngle : ℂ)) *
      Complex.exp (-Complex.I * (tribonacciAngle : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (tribonacciAngle : ℂ) +
      -Complex.I * (tribonacciAngle : ℂ) = 0 by ring, Complex.exp_zero]
  rw [show (tribonacciRad : ℂ) * Complex.exp (Complex.I * (tribonacciAngle : ℂ)) *
      ((tribonacciRad : ℂ) * Complex.exp (-Complex.I * (tribonacciAngle : ℂ))) *
        (tribonacciEps : ℂ) = ((tribonacciRad ^ 2 * tribonacciEps : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (tribonacciAngle : ℂ)) *
            Complex.exp (-Complex.I * (tribonacciAngle : ℂ))) by push_cast; ring, hsq, hexp_mul]
  simp

private lemma tribonacciRoots_cubic :
    tribonacciRootPos ^ 3 + tribonacciRootPos ^ 2 + tribonacciRootPos - 1 = 0 ∧
      tribonacciRootNeg ^ 3 + tribonacciRootNeg ^ 2 + tribonacciRootNeg - 1 = 0 ∧
        (tribonacciEps : ℂ) ^ 3 + (tribonacciEps : ℂ) ^ 2 + (tribonacciEps : ℂ) - 1 = 0 := by
  obtain ⟨hsum, hprod, _, _, _, _⟩ := tribonacciRoots_vieta
  have heps_ne : (tribonacciEps : ℂ) ≠ 0 :=
    by exact_mod_cast (by linarith [tribonacciEps_bounds.1] : tribonacciEps ≠ 0)
  have hcub : (tribonacciEps : ℂ) ^ 3 + (tribonacciEps : ℂ) ^ 2 + (tribonacciEps : ℂ) - 1 = 0 := by
    exact_mod_cast tribonacciEps_cubic
  have hfact : ∀ w : ℂ,
      (w - tribonacciRootPos) * (w - tribonacciRootNeg) * (w - (tribonacciEps : ℂ)) *
        (tribonacciEps : ℂ) = (w ^ 3 + w ^ 2 + w - 1) * (tribonacciEps : ℂ) := fun w ↦ by
    linear_combination (w - (tribonacciEps : ℂ)) * (-(tribonacciEps : ℂ) * w * hsum + hprod) -
      w * hcub
  exact ⟨mul_right_cancel₀ heps_ne (by simpa using (hfact tribonacciRootPos).symm),
    mul_right_cancel₀ heps_ne (by simpa using (hfact tribonacciRootNeg).symm), hcub⟩

private lemma tribonacciRoots_pairwise_ne :
    tribonacciRootPos ≠ tribonacciRootNeg ∧
      tribonacciRootPos ≠ (tribonacciEps : ℂ) ∧ tribonacciRootNeg ≠ (tribonacciEps : ℂ) := by
  obtain ⟨_, _, _, him_pos, _, him_neg⟩ := tribonacciRoots_vieta
  have hv_pos := mul_pos tribonacciRad_sq_mul_eps.1 cos_and_sin_tribonacciAngle.2.2.2
  refine ⟨fun h ↦ by have := congrArg Complex.im h; linarith [him_pos, him_neg],
    fun h ↦ by have := congrArg Complex.im h; simp only [Complex.ofReal_im] at this; linarith,
    fun h ↦ by have := congrArg Complex.im h; simp only [Complex.ofReal_im] at this; linarith⟩

/-- Exact closed form `Z_{-n} = A (r e^{i θ})^n + B (r e^{-i θ})^n + C ε^n` for all `n : ℕ`. -/
theorem tribonacciNegComplex_eq (n : ℕ) :
    tribonacciNegComplex n =
      tribonacciCoeffA * ((tribonacciRad : ℂ) * Complex.exp (Complex.I * tribonacciAngle)) ^ n +
        tribonacciCoeffB *
          ((tribonacciRad : ℂ) * Complex.exp (-Complex.I * tribonacciAngle)) ^ n +
        tribonacciCoeffC * (tribonacciEps : ℂ) ^ n := by
  change tribonacciNegComplex n =
    tribonacciCoeffA * tribonacciRootPos ^ n + tribonacciCoeffB * tribonacciRootNeg ^ n +
      tribonacciCoeffC * (tribonacciEps : ℂ) ^ n
  obtain ⟨hne12, hne13, hne23⟩ := tribonacciRoots_pairwise_ne
  obtain ⟨hc1, hc2, hc3⟩ := tribonacciRoots_cubic
  let s : Finset ℂ := {tribonacciRootPos, tribonacciRootNeg, (tribonacciEps : ℂ)}
  have hcard : s.card = 3 := by
    dsimp [s]; rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
  have hnodal : Lagrange.nodal s id = X ^ 3 + X ^ 2 + X - 1 := by
    have hdeg_rhs : (X ^ 3 + X ^ 2 + X - 1 : ℂ[X]).degree = (3 : WithBot ℕ) := by compute_degree!
    have hmon_rhs : (X ^ 3 + X ^ 2 + X - 1 : ℂ[X]).Monic := by monicity!
    apply Polynomial.eq_of_degree_le_of_eval_index_eq s Function.injective_id.injOn
    · exact Lagrange.degree_nodal.le
    · rw [Lagrange.degree_nodal, hcard, hdeg_rhs]; rfl
    · rw [Lagrange.nodal_monic, hmon_rhs]
    · intro z hz; rw [Lagrange.eval_nodal_at_node hz]
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · simpa using hc1.symm
      · rcases Finset.mem_insert.mp hz2 with rfl | hz3
        · simpa using hc2.symm
        · rw [Finset.mem_singleton.mp hz3]; simpa using hc3.symm
  have hderiv : derivative (Lagrange.nodal s id) = 3 * X ^ 2 + 2 * X + 1 := by
    rw [hnodal]; simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_X,
      derivative_one, Nat.cast_ofNat, map_ofNat]; ring
  have hsum_eq : ∀ f : ℂ[X], f.degree < (3 : WithBot ℕ) →
      f.eval tribonacciRootPos / (3 * tribonacciRootPos ^ 2 + 2 * tribonacciRootPos + 1) +
        f.eval tribonacciRootNeg / (3 * tribonacciRootNeg ^ 2 + 2 * tribonacciRootNeg + 1) +
          f.eval (tribonacciEps : ℂ) /
            (3 * (tribonacciEps : ℂ) ^ 2 + 2 * (tribonacciEps : ℂ) + 1) = f.coeff 2 := fun f hf ↦ by
    have hl := sum_eval_div_derivative_nodal_eq_coeff (s := s) (f := f) (by rw [hcard]; exact hf)
    rw [hcard, hderiv] at hl; dsimp [s] at hl
    rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
      Finset.sum_singleton] at hl; simpa [add_assoc] using hl
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      have h0 := hsum_eq (X + C (1 + Complex.I)) (by compute_degree!)
      rw [show (X + C (1 + Complex.I) : ℂ[X]).coeff 2 = 0 by rw [coeff_add, coeff_X, coeff_C]; simp]
        at h0
      simpa [tribonacciCoeffA, tribonacciCoeffB, tribonacciCoeffC, add_assoc] using h0.symm
    | 1 =>
      have h1 := hsum_eq (X ^ 2 + C (1 + Complex.I) * X) (by compute_degree!)
      rw [show (X ^ 2 + C (1 + Complex.I) * X : ℂ[X]).coeff 2 = 1 by
        rw [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X]; simp] at h1
      rw [tribonacciNegComplex_one, ← h1]
      simp only [tribonacciCoeffA, tribonacciCoeffB, tribonacciCoeffC, pow_one, div_mul_eq_mul_div,
        show ∀ w : ℂ, (w + 1 + Complex.I) * w = (X ^ 2 + C (1 + Complex.I) * X : ℂ[X]).eval w
          from fun w ↦ by simp; ring]
    | 2 =>
      have h2 := hsum_eq (C Complex.I * X ^ 2 - X + 1) (by compute_degree!)
      rw [show (C Complex.I * X ^ 2 - X + 1 : ℂ[X]).coeff 2 = Complex.I by
        rw [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; simp] at h2
      have hw : ∀ w : ℂ, w ^ 3 + w ^ 2 + w - 1 = 0 →
          (w + 1 + Complex.I) * w ^ 2 = (C Complex.I * X ^ 2 - X + 1 : ℂ[X]).eval w := fun w hwc ↦
        by simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
           linear_combination hwc
      rw [tribonacciNegComplex_two, ← h2]
      simp only [tribonacciCoeffA, tribonacciCoeffB, tribonacciCoeffC, div_mul_eq_mul_div,
        hw _ hc1, hw _ hc2, hw _ hc3]
    | m + 3 =>
      rw [tribonacciNegComplex_add_three, ih m (by omega), ih (m + 1) (by omega),
        ih (m + 2) (by omega)]
      have hp : ∀ w : ℂ, w ^ 3 + w ^ 2 + w - 1 = 0 →
          w ^ (m + 3) = w ^ m - w ^ (m + 1) - w ^ (m + 2) := fun w hwc ↦ by
        linear_combination w ^ m * hwc
      rw [hp _ hc1, hp _ hc2, hp _ hc3]; ring

/-- Polar exponential form `Z_{-n} = A r^n e^{i n θ} + B r^n e^{-i n θ} + C ε^n` for all `n : ℕ`.
-/
theorem tribonacciNegComplex_eq_exp_mul (n : ℕ) :
    tribonacciNegComplex n =
      tribonacciCoeffA * (tribonacciRad : ℂ) ^ n *
          Complex.exp (Complex.I * (n : ℂ) * tribonacciAngle) +
        tribonacciCoeffB * (tribonacciRad : ℂ) ^ n *
          Complex.exp (-Complex.I * (n : ℂ) * tribonacciAngle) +
        tribonacciCoeffC * (tribonacciEps : ℂ) ^ n := by
  rw [tribonacciNegComplex_eq n, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    show (n : ℂ) * (Complex.I * (tribonacciAngle : ℂ)) =
      Complex.I * (n : ℂ) * (tribonacciAngle : ℂ) by ring,
    show (n : ℂ) * (-Complex.I * (tribonacciAngle : ℂ)) =
      -Complex.I * (n : ℂ) * (tribonacciAngle : ℂ) by ring]; ring

/-- Sum of Binet coefficients `A + B + C = 0` (at `n = 0`). -/
theorem tribonacciCoeff_sum_eq_zero :
    tribonacciCoeffA + tribonacciCoeffB + tribonacciCoeffC = 0 := by
  simpa using (tribonacciNegComplex_eq 0).symm

/-- Rational interval bounds on `‖tribonacciCoeffA‖`, `‖tribonacciCoeffB‖`, and
`‖tribonacciCoeffC‖`. -/
theorem tribonacciCoeff_norm_bounds :
    (0.55310 : ℝ) < ‖tribonacciCoeffA‖ ∧ ‖tribonacciCoeffA‖ < (0.55311 : ℝ) ∧
      (0.06644 : ℝ) < ‖tribonacciCoeffB‖ ∧ ‖tribonacciCoeffB‖ < (0.06645 : ℝ) ∧
        (0.61841 : ℝ) < ‖tribonacciCoeffC‖ ∧ ‖tribonacciCoeffC‖ < (0.61843 : ℝ) := by
  obtain ⟨heps_lo, heps_hi⟩ := tribonacciEps_tight_bounds
  obtain ⟨_, _, hre_pos, him_pos, hre_neg, him_neg⟩ := tribonacciRoots_vieta
  obtain ⟨hrad_pos, hrad_sq⟩ := tribonacciRad_sq_mul_eps
  obtain ⟨_, _, hsin_eq, hsin_pos⟩ := cos_and_sin_tribonacciAngle
  have hcub := tribonacciEps_cubic
  have heps_pos : 0 < tribonacciEps := by linarith
  let v : ℝ := tribonacciRad * Real.sin tribonacciAngle
  have hv_sq : v ^ 2 * (4 * tribonacciEps) = 3 - tribonacciEps ^ 2 := by
    rw [show v ^ 2 * (4 * tribonacciEps) = 4 * (tribonacciRad ^ 2 * tribonacciEps) *
      Real.sin tribonacciAngle ^ 2 by dsimp [v]; ring, hrad_sq, hsin_eq,
      Real.sq_sqrt (by nlinarith)]; ring
  obtain ⟨hv_lo, hv_hi⟩ := mem_Ioo_of_sq_mul (mul_pos hrad_pos hsin_pos).le
    (by norm_num : (0 : ℝ) ≤ 1115140 / 1000000) (by norm_num : (0 : ℝ) ≤ 1115143 / 1000000)
    (by positivity) hv_sq (by nlinarith) (by nlinarith)
  let D_pos : ℂ := 3 * tribonacciRootPos ^ 2 + 2 * tribonacciRootPos + 1
  let D_neg : ℂ := 3 * tribonacciRootNeg ^ 2 + 2 * tribonacciRootNeg + 1
  have hD_re : 4 * tribonacciEps * D_pos.re = 2 * tribonacciEps ^ 2 - 6 := by
    rw [show D_pos.re = 3 * ((-(1 + tribonacciEps) / 2) ^ 2 - v ^ 2) +
      2 * (-(1 + tribonacciEps) / 2) + 1 by dsimp [D_pos, v]; simp [sq, Complex.mul_re, hre_pos,
        him_pos]]; linear_combination 3 * hcub - 3 * hv_sq
  have hD_im : D_pos.im = -(1 + 3 * tribonacciEps) * v := by
    dsimp [D_pos, v]; simp [sq, Complex.mul_im, hre_pos, him_pos]; ring
  have hD_normSq : ‖D_pos‖ ^ 2 * tribonacciEps =
      4 + 2 * tribonacciEps + 10 * tribonacciEps ^ 2 := by
    have h16 : 16 * tribonacciEps ^ 2 * ‖D_pos‖ ^ 2 =
        16 * tribonacciEps * (4 + 2 * tribonacciEps + 10 * tribonacciEps ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        show 16 * tribonacciEps ^ 2 * (D_pos.re * D_pos.re + D_pos.im * D_pos.im) =
          (4 * tribonacciEps * D_pos.re) ^ 2 + (4 * tribonacciEps * D_pos.im) ^ 2 by ring,
        hD_re, hD_im]
      linear_combination 4 * tribonacciEps * (1 + 3 * tribonacciEps) ^ 2 * hv_sq +
        (-36 * tribonacciEps ^ 2 + 16 * tribonacciEps - 36) * hcub
    nlinarith
  have hD_neg_sq : ‖D_neg‖ ^ 2 = ‖D_pos‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]; dsimp [D_pos, D_neg]
    simp [sq, Complex.mul_re, Complex.mul_im, hre_pos, him_pos, hre_neg, him_neg]; ring
  have hD_pos_sq_pos : 0 < ‖D_pos‖ ^ 2 := by
    have : 0 < ‖D_pos‖ ^ 2 * tribonacciEps := by rw [hD_normSq]; positivity
    nlinarith
  have hnum_eq : ∀ (w : ℂ) (s : ℝ), w.re = -(1 + tribonacciEps) / 2 → w.im = s → s ^ 2 = v ^ 2 →
      ‖w + 1 + Complex.I‖ ^ 2 * tribonacciEps =
        1 + tribonacciEps - tribonacciEps ^ 2 + 2 * tribonacciEps * s := fun w s hwr hwi hs ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.I_re, Complex.add_im, Complex.one_im,
      Complex.I_im, hwr, hwi]
    linear_combination tribonacciEps * hs + (1 / 4) * hv_sq + (1 / 4) * hcub
  have hA_sq : ‖tribonacciCoeffA‖ ^ 2 * (4 + 2 * tribonacciEps + 10 * tribonacciEps ^ 2) =
      1 + tribonacciEps - tribonacciEps ^ 2 + 2 * tribonacciEps * v := by
    rw [tribonacciCoeffA, norm_div, div_pow, ← hD_normSq, ← hnum_eq _ v hre_pos him_pos rfl]
    change ‖tribonacciRootPos + 1 + Complex.I‖ ^ 2 / ‖D_pos‖ ^ 2 *
      (‖D_pos‖ ^ 2 * tribonacciEps) = _; rw [← mul_assoc, div_mul_cancel₀ _ hD_pos_sq_pos.ne']
  have hB_sq : ‖tribonacciCoeffB‖ ^ 2 * (4 + 2 * tribonacciEps + 10 * tribonacciEps ^ 2) =
      1 + tribonacciEps - tribonacciEps ^ 2 - 2 * tribonacciEps * v := by
    have hn := hnum_eq _ (-v) hre_neg him_neg (neg_sq v)
    rw [tribonacciCoeffB, norm_div, div_pow, ← hD_normSq]
    change ‖tribonacciRootNeg + 1 + Complex.I‖ ^ 2 / ‖D_neg‖ ^ 2 *
      (‖D_pos‖ ^ 2 * tribonacciEps) = _
    rw [hD_neg_sq, ← mul_assoc, div_mul_cancel₀ _ hD_pos_sq_pos.ne', hn]; ring
  let dC : ℝ := 3 * tribonacciEps ^ 2 + 2 * tribonacciEps + 1
  have hdC_lo : (2.97417 : ℝ) < dC := by dsimp [dC]; clear * - heps_lo heps_hi; nlinarith
  have hdC_hi : dC < (2.97418 : ℝ) := by dsimp [dC]; clear * - heps_lo heps_hi; nlinarith
  have hC_sq : ‖tribonacciCoeffC‖ ^ 2 * dC ^ 2 = (tribonacciEps + 1) ^ 2 + 1 := by
    rw [tribonacciCoeffC, norm_div, div_pow,
      show ‖(tribonacciEps : ℂ) + 1 + Complex.I‖ ^ 2 = (tribonacciEps + 1) ^ 2 + 1 by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq],
      show ‖3 * (tribonacciEps : ℂ) ^ 2 + 2 * (tribonacciEps : ℂ) + 1‖ ^ 2 = dC ^ 2 by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [dC]; simp [sq],
      div_mul_cancel₀ _ (by positivity)]
  have hA : (0.55310 : ℝ) < ‖tribonacciCoeffA‖ ∧ ‖tribonacciCoeffA‖ < (0.55311 : ℝ) :=
    mem_Ioo_of_sq_mul (norm_nonneg _) (by norm_num) (by norm_num) (by positivity) hA_sq
      (by clear * - heps_lo heps_hi hv_lo; nlinarith)
      (by clear * - heps_lo heps_hi hv_hi; nlinarith)
  have hB : (0.06644 : ℝ) < ‖tribonacciCoeffB‖ ∧ ‖tribonacciCoeffB‖ < (0.06645 : ℝ) :=
    mem_Ioo_of_sq_mul (norm_nonneg _) (by norm_num) (by norm_num) (by positivity) hB_sq
      (by clear * - heps_lo heps_hi hv_hi; nlinarith)
      (by clear * - heps_lo heps_hi hv_lo; nlinarith)
  have hC : (0.61841 : ℝ) < ‖tribonacciCoeffC‖ ∧ ‖tribonacciCoeffC‖ < (0.61843 : ℝ) :=
    mem_Ioo_of_sq_mul (norm_nonneg _) (by norm_num) (by norm_num) (by positivity) hC_sq
      (by clear * - heps_lo heps_hi hdC_lo hdC_hi; nlinarith)
      (by clear * - heps_lo heps_hi hdC_lo hdC_hi; nlinarith)
  exact ⟨hA.1, hA.2, hB.1, hB.2, hC.1, hC.2⟩

/-- Triangle-inequality norm bounds on `tribonacciNegComplex n`:
`(‖A‖ - ‖B‖) r^n - ‖C‖ ε^n ≤ ‖Z_{-n}‖ ≤ (‖A‖ + ‖B‖) r^n + ‖C‖ ε^n`. -/
theorem tribonacciNorm_bounds (n : ℕ) :
    ‖tribonacciCoeffA‖ * tribonacciRad ^ n - ‖tribonacciCoeffB‖ * tribonacciRad ^ n -
        ‖tribonacciCoeffC‖ * tribonacciEps ^ n ≤ ‖tribonacciNegComplex n‖ ∧
      ‖tribonacciNegComplex n‖ ≤
        ‖tribonacciCoeffA‖ * tribonacciRad ^ n + ‖tribonacciCoeffB‖ * tribonacciRad ^ n +
          ‖tribonacciCoeffC‖ * tribonacciEps ^ n := by
  have hrad_pos := tribonacciRad_sq_mul_eps.1
  have heps_pos : 0 < tribonacciEps := by linarith [tribonacciEps_bounds.1]
  let tA := tribonacciCoeffA * ((tribonacciRad : ℂ) * Complex.exp (Complex.I * tribonacciAngle)) ^ n
  let tB :=
    tribonacciCoeffB * ((tribonacciRad : ℂ) * Complex.exp (-Complex.I * tribonacciAngle)) ^ n
  let tC := tribonacciCoeffC * (tribonacciEps : ℂ) ^ n
  have hn_exp1 : ‖Complex.exp (Complex.I * (tribonacciAngle : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hn_exp2 : ‖Complex.exp (-Complex.I * (tribonacciAngle : ℂ))‖ = 1 := by
    rw [show -Complex.I * (tribonacciAngle : ℂ) = ((-tribonacciAngle : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hnA : ‖tA‖ = ‖tribonacciCoeffA‖ * tribonacciRad ^ n := by
    dsimp [tA]; rw [norm_mul, norm_pow, norm_mul, hn_exp1, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hrad_pos.le]
  have hnB : ‖tB‖ = ‖tribonacciCoeffB‖ * tribonacciRad ^ n := by
    dsimp [tB]; rw [norm_mul, norm_pow, norm_mul, hn_exp2, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hrad_pos.le]
  have hnC : ‖tC‖ = ‖tribonacciCoeffC‖ * tribonacciEps ^ n := by
    dsimp [tC]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg heps_pos.le]
  rw [show tribonacciNegComplex n = tA + tB + tC from tribonacciNegComplex_eq n]
  refine ⟨?_, by linarith [norm_add_le (tA + tB) tC, norm_add_le tA tB]⟩
  have h1 := norm_sub_norm_le tA (-(tB + tC))
  rw [norm_neg, sub_neg_eq_add, ← add_assoc] at h1; linarith [norm_add_le tB tC]

/-- For `n ≥ 9`, `(‖B‖ + ‖C‖ (ε / r)^n) / ‖A‖ < sin 0.121` and its `arcsin` is `< 0.121`. -/
theorem tribonacciAngle_error_lt {n : ℕ} (hn : 9 ≤ n) :
    (‖tribonacciCoeffB‖ + ‖tribonacciCoeffC‖ * (tribonacciEps / tribonacciRad) ^ n) /
        ‖tribonacciCoeffA‖ < Real.sin 0.121 ∧
      Real.arcsin ((‖tribonacciCoeffB‖ + ‖tribonacciCoeffC‖ * (tribonacciEps / tribonacciRad) ^ n) /
        ‖tribonacciCoeffA‖) < 0.121 := by
  obtain ⟨hA_lo, _, _, hB_hi, _, hC_hi⟩ := tribonacciCoeff_norm_bounds
  obtain ⟨heps_lo, heps_hi⟩ := tribonacciEps_bounds
  obtain ⟨hrad_lo, _⟩ := tribonacciRad_bounds; have hrad_pos : 0 < tribonacciRad := by linarith
  have hrat_pos : 0 ≤ tribonacciEps / tribonacciRad := div_nonneg (by linarith) hrad_pos.le
  have hrat_hi : tribonacciEps / tribonacciRad < 0.54370 / 1.35620 :=
    (div_lt_div_iff₀ hrad_pos (by norm_num)).mpr (by nlinarith)
  have hpow_le : (tribonacciEps / tribonacciRad) ^ n ≤ (0.54370 / 1.35620 : ℝ) ^ 9 :=
    (pow_le_pow_of_le_one hrat_pos (by linarith) hn).trans
      (pow_lt_pow_left₀ hrat_hi hrat_pos (by norm_num)).le
  have hsin_lo := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.121)
  have hlt_sin :
      (‖tribonacciCoeffB‖ + ‖tribonacciCoeffC‖ * (tribonacciEps / tribonacciRad) ^ n) /
          ‖tribonacciCoeffA‖ < Real.sin 0.121 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [mul_le_mul hC_hi.le hpow_le (pow_nonneg hrat_pos n) (by norm_num)]
  refine ⟨hlt_sin, ?_⟩
  rw [← Real.arcsin_sin (x := 0.121) (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_gt_three])]
  have hnn : 0 ≤ (‖tribonacciCoeffB‖ + ‖tribonacciCoeffC‖ * (tribonacciEps / tribonacciRad) ^ n) /
      ‖tribonacciCoeffA‖ := div_nonneg (add_nonneg (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (pow_nonneg hrat_pos n))) (by linarith)
  exact Real.arcsin_lt_arcsin (by linarith) hlt_sin (Real.sin_le_one 0.121)

end Papers.arxiv_2510_15923
