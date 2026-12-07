module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "On Approximate
   Representation of Fractional Brownian Motion", arXiv:2503.04575,
   https://arxiv.org/abs/2503.04575, DOI: https://doi.org/10.1007/s11009-025-10219-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import TauCeti.MeasureTheory.Function.Lp.Product
public import TauCeti.Probability.Process.TimeMeasure

import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# `[0, T]` Orthonormal Legendre Basis and 1D/2D `L²` Hilbert Bases

Formalization under standard Lean axioms of the `[0, T]` orthonormal Legendre polynomial basis
and 1D/2D `L²` Hilbert bases from Konstantin A. Rybakov, *On Approximate Representation of
Fractional Brownian Motion* (`arXiv:2503.04575v3`,
`Rybakov_arXiv_v3.tex`).

## Main declarations

- **Factorials**: `fallingFactorial`, `risingFactorial`, `fallingFactorial_eq_descPochhammer`,
  `risingFactorial_eq_ascPochhammer`, `fallingFactorial_add_nat_mul_risingFactorial`.
- **Legendre coefficients & `[0, T]` polynomials**: `hatLegendreCoeff`,
  `hatLegendreCoeff_eq_choose_sub`, `hatLegendreCoeff_eq_prod`,
  `hatLegendreCoeff_eq_shiftedLegendre`, `hatLegendrePoly`,
  `hatLegendrePoly_eq_aeval_shiftedLegendre`, `hatLegendrePoly_eq_aeval_legendre`,
  `hatLegendrePoly_eval_zero`, `hatLegendrePoly_eval_self`, `hatLegendrePoly_sub`,
  `hatLegendrePoly_mul_scale`, `integral_Ioo_hatLegendrePoly_zero`,
  `integral_Ioo_hatLegendrePoly_succ`.
- **1D, time-measure, & 2D `L²` Hilbert bases**: `memLp_hatLegendrePoly`,
  `integral_Icc_hatLegendrePoly_mul`, `hatLegendreHilbertBasis`,
  `coeFn_hatLegendreHilbertBasis`, `hatLegendreTimeIso`, `hatLegendreTimeHilbertBasis`,
  `coeFn_hatLegendreTimeHilbertBasis`, `hatLegendreProdHilbertBasis`,
  `coeFn_hatLegendreProdHilbertBasis`.

## Source correspondence

Read against `Rybakov_arXiv_v3.tex` (`arXiv:2503.04575v3`):
Section 2 (Eq. (2), Eq. (3), lines 114–122); Section 3 (falling and
rising factorials, lines 202–205).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04575

open Filter Finset MeasureTheory PaperLib.Polynomial Polynomial Set
open scoped BigOperators ENNReal Nat NNReal Topology

/-! ### 1. Real Falling and Rising Factorials -/

section Factorials

/-- Falling factorial `α^{\underline{i}} = ∏ m ∈ range i, (α - m)`. -/
def fallingFactorial (α : ℝ) (i : ℕ) : ℝ := ∏ m ∈ Finset.range i, (α - (m : ℝ))

/-- Definitional formula for `fallingFactorial`. -/
theorem fallingFactorial_def (α : ℝ) (i : ℕ) :
    fallingFactorial α i = ∏ m ∈ Finset.range i, (α - (m : ℝ)) := by rfl

@[simp, grind =] theorem fallingFactorial_zero (α : ℝ) : fallingFactorial α 0 = 1 := by
  simp [fallingFactorial_def]

@[simp, grind =] theorem fallingFactorial_succ (α : ℝ) (i : ℕ) :
    fallingFactorial α (i + 1) = fallingFactorial α i * (α - (i : ℝ)) := by
  simp [fallingFactorial_def, Finset.prod_range_succ]

/-- At `i = 1`, `fallingFactorial α 1 = α`. -/
theorem fallingFactorial_one (α : ℝ) : fallingFactorial α 1 = α := by simp

/-- Bridge between `fallingFactorial` and `_root_.descPochhammer`. -/
theorem fallingFactorial_eq_descPochhammer (α : ℝ) (i : ℕ) :
    fallingFactorial α i = (_root_.descPochhammer ℝ i).eval α := by
  rw [fallingFactorial_def, _root_.descPochhammer_eval_eq_prod_range]

/-- Bridge rewriting `(_root_.descPochhammer ℝ i).eval α` to `fallingFactorial α i`. -/
@[simp] theorem descPochhammer_eval_eq_fallingFactorial (α : ℝ) (i : ℕ) :
    (_root_.descPochhammer ℝ i).eval α = fallingFactorial α i :=
  (fallingFactorial_eq_descPochhammer α i).symm

/-- Nonvanishing characterization for `fallingFactorial`. -/
theorem fallingFactorial_ne_zero_iff {α : ℝ} {i : ℕ} :
    fallingFactorial α i ≠ 0 ↔ ∀ m < i, α - (m : ℝ) ≠ 0 := by
  rw [fallingFactorial_def, Finset.prod_ne_zero_iff]; simp only [Finset.mem_range]

/-- For non-natural `α`, `fallingFactorial α i` never vanishes. -/
theorem fallingFactorial_ne_zero_of_not_nat {α : ℝ} (hα : ∀ n : ℕ, α ≠ (n : ℝ)) (i : ℕ) :
    fallingFactorial α i ≠ 0 :=
  fallingFactorial_ne_zero_iff.mpr fun m _ hm ↦ hα m (sub_eq_zero.mp hm)

/-- For a natural number `n < i`, `fallingFactorial (n : ℝ) i = 0`. -/
theorem fallingFactorial_eq_zero_of_nat_lt {n i : ℕ} (h : n < i) :
    fallingFactorial (n : ℝ) i = 0 := Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self _)

/-- Rising factorial `α^{\overline{i}} = ∏ m ∈ range i, (α + m)`. -/
def risingFactorial (α : ℝ) (i : ℕ) : ℝ := ∏ m ∈ Finset.range i, (α + (m : ℝ))

/-- Definitional formula for `risingFactorial`. -/
theorem risingFactorial_def (α : ℝ) (i : ℕ) :
    risingFactorial α i = ∏ m ∈ Finset.range i, (α + (m : ℝ)) := by rfl

@[simp, grind =] theorem risingFactorial_zero (α : ℝ) : risingFactorial α 0 = 1 := by
  simp [risingFactorial_def]

@[simp, grind =] theorem risingFactorial_succ (α : ℝ) (i : ℕ) :
    risingFactorial α (i + 1) = risingFactorial α i * (α + (i : ℝ)) := by
  simp [risingFactorial_def, Finset.prod_range_succ]

/-- At `i = 1`, `risingFactorial α 1 = α`. -/
theorem risingFactorial_one (α : ℝ) : risingFactorial α 1 = α := by simp

/-- Bridge between `risingFactorial` and `_root_.ascPochhammer`. -/
theorem risingFactorial_eq_ascPochhammer (α : ℝ) (i : ℕ) :
    risingFactorial α i = (_root_.ascPochhammer ℝ i).eval α := by
  rw [risingFactorial_def]; induction i with
  | zero => simp | succ i ih => rw [_root_.ascPochhammer_succ_eval, ← ih, Finset.prod_range_succ]

/-- Bridge rewriting `(_root_.ascPochhammer ℝ i).eval α` to `risingFactorial α i`. -/
@[simp] theorem ascPochhammer_eval_eq_risingFactorial (α : ℝ) (i : ℕ) :
    (_root_.ascPochhammer ℝ i).eval α = risingFactorial α i :=
  (risingFactorial_eq_ascPochhammer α i).symm

/-- Strict positivity of `risingFactorial α i` when `0 < α`. -/
theorem risingFactorial_pos {α : ℝ} (hα : 0 < α) (i : ℕ) : 0 < risingFactorial α i :=
  Finset.prod_pos fun _ _ ↦ by positivity

/-- Nonvanishing of `risingFactorial α i` when `0 < α`. -/
theorem risingFactorial_ne_zero_of_pos {α : ℝ} (hα : 0 < α) (i : ℕ) : risingFactorial α i ≠ 0 :=
  (risingFactorial_pos hα i).ne'

/-- Nonvanishing characterization for `risingFactorial`. -/
theorem risingFactorial_ne_zero_iff {α : ℝ} {i : ℕ} :
    risingFactorial α i ≠ 0 ↔ ∀ m < i, α + (m : ℝ) ≠ 0 := by
  rw [risingFactorial_def, Finset.prod_ne_zero_iff]; simp only [Finset.mem_range]

/-- Additive splitting `α^{\overline{i + j}} = α^{\overline{i}} * (α + i)^{\overline{j}}`. -/
theorem risingFactorial_add (α : ℝ) (i j : ℕ) :
    risingFactorial α (i + j) = risingFactorial α i * risingFactorial (α + i) j := by
  induction j with
  | zero => simp | succ j ih =>
    rw [← add_assoc, risingFactorial_succ, ih, risingFactorial_succ, Nat.cast_add]; ring

/-- Shift identity:
`(α + k)^{\underline{i}} * (α - i + 1)^{\overline{k}} = α^{\underline{i}} * (α + 1)^{\overline{k}}`.
-/
theorem fallingFactorial_add_nat_mul_risingFactorial (α : ℝ) (i k : ℕ) :
    fallingFactorial (α + (k : ℝ)) i * risingFactorial (α - (i : ℝ) + 1) k =
      fallingFactorial α i * risingFactorial (α + 1) k := by
  have h1 (x : ℝ) (j : ℕ) :
      fallingFactorial (x + 1) j * (x - (j : ℝ) + 1) = (x + 1) * fallingFactorial x j := by
    have hs (y : ℝ) (m : ℕ) :
        fallingFactorial (y + 1) (m + 1) = (y + 1) * fallingFactorial y m := by
      induction m with | zero => simp | succ m ihm =>
        rw [fallingFactorial_succ, ihm, fallingFactorial_succ, Nat.cast_succ]; ring
    cases j with | zero => simp | succ r => rw [hs x r, fallingFactorial_succ]; push_cast; ring
  induction k with
  | zero => simp | succ k ih =>
    rw [risingFactorial_succ, risingFactorial_succ, Nat.cast_add, Nat.cast_one, ← add_assoc]
    calc fallingFactorial (α + (k : ℝ) + 1) i *
          (risingFactorial (α - (i : ℝ) + 1) k * (α - (i : ℝ) + 1 + (k : ℝ)))
        = (fallingFactorial (α + (k : ℝ) + 1) i * (α + (k : ℝ) - (i : ℝ) + 1)) *
            risingFactorial (α - (i : ℝ) + 1) k := by ring
      _ = (α + 1 + (k : ℝ)) * (fallingFactorial (α + (k : ℝ)) i *
            risingFactorial (α - (i : ℝ) + 1) k) := by rw [h1 (α + (k : ℝ)) i]; ring
      _ = _ := by rw [ih]; ring

end Factorials

/-! ### 2. Legendre Coefficients and `[0, T]` Orthonormal Legendre Polynomials -/

section LegendreBasisDefs

/-- Explicit Legendre polynomial coefficient `l_{ik} = (-1)^{i-k} C(i + k, i) C(i, k)`. -/
def hatLegendreCoeff (i k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (i - k) * ((i + k).choose i : ℝ) * (i.choose k : ℝ)

/-- Definitional formula for `hatLegendreCoeff`. -/
theorem hatLegendreCoeff_def (i k : ℕ) :
    hatLegendreCoeff i k = (-1 : ℝ) ^ (i - k) * ((i + k).choose i : ℝ) * (i.choose k : ℝ) := by
  rfl

@[simp, grind =] theorem hatLegendreCoeff_of_lt {i k : ℕ} (hik : i < k) :
    hatLegendreCoeff i k = 0 := by simp [hatLegendreCoeff_def, Nat.choose_eq_zero_of_lt hik]

@[simp, grind =] theorem hatLegendreCoeff_zero_right (i : ℕ) :
    hatLegendreCoeff i 0 = (-1 : ℝ) ^ i := by simp [hatLegendreCoeff_def]

/-- Leading Legendre coefficient `hatLegendreCoeff i i = C(2i, i)`. -/
theorem hatLegendreCoeff_self (i : ℕ) : hatLegendreCoeff i i = ((2 * i).choose i : ℝ) := by
  simp [hatLegendreCoeff_def, two_mul]

/-- Alternative binomial formula `l_{ik} = (-1)^{i-k} C(i+k, i) C(i, i-k)` for `k ≤ i`. -/
theorem hatLegendreCoeff_eq_choose_sub {i k : ℕ} (hki : k ≤ i) :
    hatLegendreCoeff i k =
      (-1 : ℝ) ^ (i - k) * ((i + k).choose i : ℝ) * (i.choose (i - k) : ℝ) := by
  rw [hatLegendreCoeff_def, Nat.choose_symm hki]

/-- Multiplicative product representation `l_{ik} = (-1)^{i-k} ∏_{m=1}^k (i-m+1)(i+m)/m²`. -/
theorem hatLegendreCoeff_eq_prod {i k : ℕ} (hki : k ≤ i) :
    hatLegendreCoeff i k = (-1 : ℝ) ^ (i - k) * ∏ m ∈ Finset.Icc 1 k,
        (((i : ℝ) - (m : ℝ) + 1) * ((i : ℝ) + (m : ℝ)) / ((m : ℝ) ^ 2)) := by
  induction k with
  | zero => simp [hatLegendreCoeff_def]
  | succ k ih =>
    have hki' : k ≤ i := Nat.le_of_succ_le hki
    have h1 : ((k + 1 : ℕ) : ℝ) * (i.choose (k + 1) : ℝ) =
        ((i - k : ℕ) : ℝ) * (i.choose k : ℝ) := by
      exact_mod_cast (by have h := Nat.choose_succ_right_eq i k
                         rw [mul_comm _ (k + 1), mul_comm (i.choose k)] at h; exact h)
    have h2 : ((k + 1 : ℕ) : ℝ) * ((i + (k + 1)).choose i : ℝ) =
        ((i + (k + 1) : ℕ) : ℝ) * ((i + k).choose i : ℝ) := by
      exact_mod_cast (by
        have hs1 : (i + (k + 1)).choose i = (i + k + 1).choose (k + 1) := by
          rw [← Nat.choose_symm (by omega : i ≤ i + (k + 1))]; congr 1; omega
        have hs2 : (i + k).choose i = (i + k).choose k := by
          rw [← Nat.choose_symm (by omega : i ≤ i + k)]; congr 1; omega
        rw [hs1, hs2, mul_comm (k + 1)]; exact (Nat.add_one_mul_choose_eq (i + k) k).symm)
    have hsq : (-1 : ℝ) ^ (i - k) * (-1 : ℝ) ^ (i - k) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hval : ∏ m ∈ Finset.Icc 1 k,
          (((i : ℝ) - (m : ℝ) + 1) * ((i : ℝ) + (m : ℝ)) / ((m : ℝ) ^ 2)) =
        (-1 : ℝ) ^ (i - k) * hatLegendreCoeff i k := by rw [ih hki', ← mul_assoc, hsq, one_mul]
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), hval,
      show (i : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 = ((i - k : ℕ) : ℝ) by
        rw [Nat.cast_sub hki']; push_cast; ring,
      show (i : ℝ) + ((k + 1 : ℕ) : ℝ) = ((i + (k + 1) : ℕ) : ℝ) by push_cast; rfl,
      ← mul_assoc, mul_div_assoc', eq_div_iff (pow_ne_zero 2 (by positivity))]
    calc hatLegendreCoeff i (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2
        = (-1 : ℝ) ^ (i - (k + 1)) * (((k + 1 : ℕ) : ℝ) * ((i + (k + 1)).choose i : ℝ)) *
            (((k + 1 : ℕ) : ℝ) * (i.choose (k + 1) : ℝ)) := by rw [hatLegendreCoeff_def]; ring
      _ = (-1 : ℝ) ^ (i - (k + 1)) * (((i + (k + 1) : ℕ) : ℝ) * ((i + k).choose i : ℝ)) *
            (((i - k : ℕ) : ℝ) * (i.choose k : ℝ)) := by rw [h2, h1]
      _ = (-1 : ℝ) ^ (i - (k + 1)) * ((-1 : ℝ) ^ (i - k) * (-1 : ℝ) ^ (i - k)) *
            (((i + (k + 1) : ℕ) : ℝ) * ((i + k).choose i : ℝ)) *
            (((i - k : ℕ) : ℝ) * (i.choose k : ℝ)) := by rw [hsq, mul_one]
      _ = _ := by rw [hatLegendreCoeff_def]; ring

/-- Bridge between `hatLegendreCoeff` and Mathlib's `Polynomial.shiftedLegendre`. -/
theorem hatLegendreCoeff_eq_shiftedLegendre (i k : ℕ) :
    hatLegendreCoeff i k = (-1 : ℝ) ^ i * ((shiftedLegendre i).coeff k : ℝ) := by
  rw [hatLegendreCoeff_def, coeff_shiftedLegendre]
  by_cases hki : k ≤ i
  · have hpow : (-1 : ℝ) ^ i * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (i - k) := by
      rw [← pow_add, show i + k = (i - k) + 2 * k by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, mul_one]
    push_cast; linear_combination ((i.choose k : ℝ) * ((i + k).choose i : ℝ)) * hpow.symm
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hki)]

/-- The `i`-th `[0, T]` orthonormal Legendre polynomial. -/
def hatLegendrePoly (T : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt ((2 * (i : ℝ) + 1) / T) *
    ∑ k ∈ Finset.range (i + 1), hatLegendreCoeff i k * (t ^ k / T ^ k)

/-- Definitional formula for `hatLegendrePoly`. -/
theorem hatLegendrePoly_def (T : ℝ) (i : ℕ) (t : ℝ) :
    hatLegendrePoly T i t = Real.sqrt ((2 * (i : ℝ) + 1) / T) *
      ∑ k ∈ Finset.range (i + 1), hatLegendreCoeff i k * (t ^ k / T ^ k) := by rfl

@[simp, grind =] theorem hatLegendrePoly_zero (T t : ℝ) :
    hatLegendrePoly T 0 t = Real.sqrt (1 / T) := by simp [hatLegendrePoly_def]

/-- Bridge between `hatLegendrePoly` and `Polynomial.shiftedLegendre`. -/
theorem hatLegendrePoly_eq_aeval_shiftedLegendre (T : ℝ) (i : ℕ) (t : ℝ) :
    hatLegendrePoly T i t =
      (-1 : ℝ) ^ i * Real.sqrt ((2 * (i : ℝ) + 1) / T) * aeval (t / T) (shiftedLegendre i) := by
  rw [hatLegendrePoly_def, aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_shiftedLegendre i).le),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hatLegendreCoeff_eq_shiftedLegendre i k, zsmul_eq_mul, div_pow]; ring

/-- Bridge between `hatLegendrePoly` and `Polynomial.legendre`. -/
theorem hatLegendrePoly_eq_aeval_legendre (T : ℝ) (i : ℕ) (t : ℝ) :
    hatLegendrePoly T i t =
      Real.sqrt ((2 * (i : ℝ) + 1) / T) * aeval (2 * t / T - 1) (legendre i) := by
  rw [hatLegendrePoly_eq_aeval_shiftedLegendre T i t, aeval_shiftedLegendre_eq_legendre,
    show 1 - 2 * (t / T) = -(2 * t / T - 1) by ring, aeval_neg_legendre]
  have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (Real.sqrt ((2 * (i : ℝ) + 1) / T) * aeval (2 * t / T - 1) (legendre i)) *
    hsign

/-- Left-endpoint evaluation `P̂(i, 0) = (-1)^i √((2i + 1) / T)`. -/
theorem hatLegendrePoly_eval_zero (T : ℝ) (i : ℕ) :
    hatLegendrePoly T i 0 = (-1 : ℝ) ^ i * Real.sqrt ((2 * (i : ℝ) + 1) / T) := by
  rw [hatLegendrePoly_eq_aeval_legendre]; norm_num; ring

/-- Right-endpoint evaluation `P̂(i, T) = √((2i + 1) / T)` for `0 < T`. -/
theorem hatLegendrePoly_eval_self {T : ℝ} (hT : 0 < T) (i : ℕ) :
    hatLegendrePoly T i T = Real.sqrt ((2 * (i : ℝ) + 1) / T) := by
  rw [hatLegendrePoly_eq_aeval_legendre,
    show 2 * T / T - 1 = 1 by field_simp [hT.ne']; ring, aeval_one_legendre, mul_one]

/-- Reflection symmetry `P̂(i, T - t) = (-1)^i P̂(i, t)` for `0 < T`. -/
theorem hatLegendrePoly_sub {T : ℝ} (hT : 0 < T) (i : ℕ) (t : ℝ) :
    hatLegendrePoly T i (T - t) = (-1 : ℝ) ^ i * hatLegendrePoly T i t := by
  rw [hatLegendrePoly_eq_aeval_legendre, hatLegendrePoly_eq_aeval_legendre,
    show 2 * (T - t) / T - 1 = -(2 * t / T - 1) by field_simp [hT.ne']; ring, aeval_neg_legendre]
  ring

/-- Time-scaling identity `P̂_T(i, T u) = (1 / √T) P̂_1(i, u)` for `0 < T`. -/
theorem hatLegendrePoly_mul_scale {T : ℝ} (hT : 0 < T) (i : ℕ) (u : ℝ) :
    hatLegendrePoly T i (T * u) = (1 / Real.sqrt T) * hatLegendrePoly 1 i u := by
  rw [hatLegendrePoly_def, hatLegendrePoly_def, div_one, Real.sqrt_div (by positivity), one_div,
    div_eq_mul_inv, mul_comm _ (Real.sqrt T)⁻¹, mul_assoc]
  congr 1; refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero k hT.ne'), one_pow, div_one]

/-- Continuity of `hatLegendrePoly T i` on `ℝ`. -/
theorem continuous_hatLegendrePoly (T : ℝ) (i : ℕ) : Continuous (hatLegendrePoly T i) := by
  have hfun : hatLegendrePoly T i = fun t ↦ Real.sqrt ((2 * (i : ℝ) + 1) / T) *
      ∑ k ∈ Finset.range (i + 1), hatLegendreCoeff i k * (t ^ k / T ^ k) := by
    ext t; exact hatLegendrePoly_def T i t
  rw [hfun]; fun_prop

/-- Measurability of `hatLegendrePoly T i`. -/
theorem measurable_hatLegendrePoly (T : ℝ) (i : ℕ) : Measurable (hatLegendrePoly T i) :=
  (continuous_hatLegendrePoly T i).measurable

/-- Exact antiderivative of `P̂(0, ·)` on `(0, t)` for `0 < T` and `0 ≤ t`. -/
theorem integral_Ioo_hatLegendrePoly_zero {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in Set.Ioo 0 t, hatLegendrePoly T 0 τ =
      (T / 2) * hatLegendrePoly T 0 t + (T / (2 * Real.sqrt 3)) * hatLegendrePoly T 1 t := by
  have hcon : ∫ τ in Set.Ioo 0 t, hatLegendrePoly T 0 τ = t * Real.sqrt (1 / T) := by
    simp_rw [hatLegendrePoly_zero]
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ht, smul_eq_mul]
  rw [hcon, hatLegendrePoly_zero, hatLegendrePoly_eq_aeval_legendre T 1 t, legendre_one, aeval_X,
    show 2 * ((1 : ℕ) : ℝ) + 1 = 3 by norm_num, show Real.sqrt (3 / T) = Real.sqrt 3 *
      Real.sqrt (1 / T) by rw [show (3 : ℝ) / T = 3 * (1 / T) by ring, Real.sqrt_mul (by norm_num)]]
  field_simp [hT.ne', (by positivity : Real.sqrt 3 ≠ 0)]; ring

/-- Exact antiderivative of `P̂(m + 1, ·)` on `(0, t)` for `0 < T` and `0 ≤ t`. -/
theorem integral_Ioo_hatLegendrePoly_succ {T : ℝ} (hT : 0 < T) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in Set.Ioo 0 t, hatLegendrePoly T (m + 1) τ =
      (T / (2 * Real.sqrt (4 * ((m + 2 : ℕ) : ℝ) ^ 2 - 1))) * hatLegendrePoly T (m + 2) t -
        (T / (2 * Real.sqrt (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))) * hatLegendrePoly T m t := by
  let Q : ℝ[X] := (legendre (m + 2) - legendre m).map (algebraMap ℚ ℝ)
  let F : ℝ → ℝ := fun τ ↦ (T / (2 * (2 * (m : ℝ) + 3))) * Q.eval (2 * τ / T - 1)
  have hQd : Q.derivative = C (2 * (m : ℝ) + 3) * (legendre (m + 1)).map (algebraMap ℚ ℝ) := by
    simpa [Q, derivative_map] using congrArg (Polynomial.map (algebraMap ℚ ℝ))
      (derivative_legendre_add_two_sub_derivative_legendre m)
  have hFd : ∀ τ ∈ Set.uIcc 0 t,
      HasDerivAt F (aeval (2 * τ / T - 1) (legendre (m + 1))) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s / T - 1) (2 / T) τ := by
      simpa using (((hasDerivAt_id τ).const_mul 2).div_const T).sub_const 1
    refine ((Q.hasDerivAt (2 * τ / T - 1)).comp τ hlin).const_mul _ |>.congr_deriv ?_
    rw [hQd, eval_mul, eval_C, eval_map]; simp only [← aeval_def]
    field_simp [hT.ne', (by positivity : 2 * (m : ℝ) + 3 ≠ 0)]
  have hc : Continuous fun τ : ℝ ↦
      ((legendre (m + 1)).map (algebraMap ℚ ℝ)).eval (2 * τ / T - 1) :=
    ((legendre (m + 1)).map (algebraMap ℚ ℝ)).continuous.comp
      (((continuous_const.mul continuous_id).div_const T).sub continuous_const)
  have hint : IntervalIntegrable (fun τ : ℝ ↦ aeval (2 * τ / T - 1) (legendre (m + 1)))
      volume 0 t := (hc.congr fun τ ↦ by rw [eval_map, ← aeval_def]).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hint
  have hF0 : F 0 = 0 := by
    simp only [F, Q, mul_zero, zero_div, zero_sub, eval_map, ← aeval_def, map_sub,
      aeval_neg_one_legendre]
    rw [pow_add, neg_one_sq, mul_one, sub_self, mul_zero]
  rw [hF0, sub_zero] at hftc
  have hInt : ∫ τ in Set.Ioo 0 t, hatLegendrePoly T (m + 1) τ =
      Real.sqrt ((2 * ((m + 1 : ℕ) : ℝ) + 1) / T) * F t := by
    have hrew : (fun τ ↦ hatLegendrePoly T (m + 1) τ) = fun τ ↦ Real.sqrt
        ((2 * ((m + 1 : ℕ) : ℝ) + 1) / T) * aeval (2 * τ / T - 1) (legendre (m + 1)) := by
      ext τ; exact hatLegendrePoly_eq_aeval_legendre T (m + 1) τ
    rw [hrew, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_const_mul, hftc]
  rw [hInt, hatLegendrePoly_eq_aeval_legendre T (m + 2) t, hatLegendrePoly_eq_aeval_legendre T m t]
  dsimp only [F, Q]; rw [eval_map, ← aeval_def, map_sub]
  have h2m1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have h2m3 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
  have h2m5 : (0 : ℝ) < 2 * (m : ℝ) + 5 := by positivity
  rw [show 4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1 = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) by
        push_cast; ring,
    show 4 * ((m + 2 : ℕ) : ℝ) ^ 2 - 1 = (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 5) by
        push_cast; ring,
    show 2 * ((m + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 3 by push_cast; ring,
    show 2 * ((m + 2 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 5 by push_cast; ring,
    Real.sqrt_mul h2m1.le, Real.sqrt_mul h2m3.le, Real.sqrt_div h2m1.le, Real.sqrt_div h2m3.le,
    Real.sqrt_div h2m5.le]
  field_simp [hT.ne', h2m3.ne', (by positivity : Real.sqrt (2 * (m : ℝ) + 1) ≠ 0),
    (by positivity : Real.sqrt (2 * (m : ℝ) + 3) ≠ 0),
    (by positivity : Real.sqrt (2 * (m : ℝ) + 5) ≠ 0), (by positivity : Real.sqrt T ≠ 0)]
  rw [Real.sq_sqrt h2m3.le]

end LegendreBasisDefs

/-! ### 3. Complete `L²([0, T])`, `L²(timeMeasure T)`, and `L²([0, T]²)` Hilbert Bases -/

section HilbertBases

/-- Every `hatLegendrePoly T i` belongs to `L²([0, T])`. -/
theorem memLp_hatLegendrePoly (T : ℝ) (i : ℕ) :
    MemLp (hatLegendrePoly T i) 2 (volume.restrict (Set.Icc 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_hatLegendrePoly T i).continuousOn
  exact MemLp.of_bound (continuous_hatLegendrePoly T i).aestronglyMeasurable C
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hC t ht)

/-- Orthonormality of `hatLegendrePoly T` on `[0, T]` for `0 < T`. -/
theorem integral_Icc_hatLegendrePoly_mul {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * hatLegendrePoly T j t =
      if i = j then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
  have hrew : (fun t : ℝ ↦ hatLegendrePoly T i t * hatLegendrePoly T j t) =
      fun t ↦ (Real.sqrt ((2 * (i : ℝ) + 1) / T) * Real.sqrt ((2 * (j : ℝ) + 1) / T)) *
        (aeval ((2 / T) * t - 1) (legendre i) * aeval ((2 / T) * t - 1) (legendre j)) := by
    ext t; rw [hatLegendrePoly_eq_aeval_legendre T i t, hatLegendrePoly_eq_aeval_legendre T j t]
    simp only [show (2 : ℝ) * t / T - 1 = (2 / T) * t - 1 by ring]; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (f := fun u : ℝ ↦ aeval u (legendre i) * aeval u (legendre j))
    (a := 0) (b := T) (c := 2 / T) (d := 1) (by positivity)
  rw [mul_zero, zero_sub, show (2 / T) * T - 1 = 1 by field_simp [hT.ne']; ring, smul_eq_mul,
    integral_aeval_legendre_mul] at hsub
  rw [hsub]; split_ifs with hij
  · subst hij; have h2i : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
    rw [Real.mul_self_sqrt (div_nonneg h2i.le hT.le)]; field_simp [hT.ne', h2i.ne']
  · simp

private lemma jacobiMeasure_zero_zero_eq :
    jacobiMeasure 0 0 = volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  rw [jacobiMeasure_def]
  have hw : (fun x : ℝ ↦ ENNReal.ofReal (jacobiWeight 0 0 x)) = 1 := by
    ext x; simp [jacobiWeight_def]
  rw [hw, withDensity_one]; exact Measure.restrict_congr_set Ioc_ae_eq_Icc

private lemma map_restrict_Icc_affine (a b u v : ℝ) (ha : 0 < a) :
    (volume.restrict (Set.Icc u v)).map (fun x : ℝ ↦ a * x + b) =
      ENNReal.ofReal a⁻¹ • volume.restrict (Set.Icc (a * u + b) (a * v + b)) := by
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ a ha.ne').trans (Homeomorph.addRight b)
  have hvol : volume.map (fun x : ℝ ↦ a * x + b) = ENNReal.ofReal a⁻¹ • volume := by
    rw [show (fun x : ℝ ↦ a * x + b) = (· + b) ∘ (a * ·) from rfl,
      ← Measure.map_map (measurable_add_const b) (measurable_const_mul a),
      Real.map_volume_mul_left ha.ne', Measure.map_smul _ (measurable_add_const b).aemeasurable,
      map_add_right_eq_self, abs_of_pos (inv_pos.2 ha)]
  have hpre : (fun x : ℝ ↦ a * x + b) ⁻¹' Set.Icc (a * u + b) (a * v + b) = Set.Icc u v := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  have hrm := (e.measurableEmbedding).restrict_map (volume : Measure ℝ)
    (Set.Icc (a * u + b) (a * v + b))
  rw [show ⇑e = fun x : ℝ ↦ a * x + b from rfl, hpre] at hrm
  rw [← hrm, hvol, Measure.restrict_smul]

private lemma map_Icc_affine_fwd {T : ℝ} (hT : 0 < T) :
    (volume.restrict (Set.Icc 0 T)).map (fun t : ℝ ↦ 2 * t / T - 1) =
      ENNReal.ofReal (T / 2) • volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  simpa [show (fun x : ℝ ↦ (2 / T) * x + (-1)) = fun t : ℝ ↦ 2 * t / T - 1 by ext t; ring,
    show (2 / T) * T + (-1) = 1 by field_simp [hT.ne']; ring] using
    map_restrict_Icc_affine (2 / T) (-1) 0 T (by positivity)

private lemma map_Icc_affine_bwd {T : ℝ} (hT : 0 < T) :
    (volume.restrict (Set.Icc (-1 : ℝ) 1)).map (fun u : ℝ ↦ (T / 2) * (u + 1)) =
      ENNReal.ofReal (2 / T) • volume.restrict (Set.Icc 0 T) := by
  simpa [show (fun x : ℝ ↦ (T / 2) * x + T / 2) = fun u : ℝ ↦ (T / 2) * (u + 1) by ext u; ring]
    using map_restrict_Icc_affine (T / 2) (T / 2) (-1) 1 (half_pos hT)

private def hatLegendreL2Equiv (T : ℝ) (hT : 0 < T) :
    Lp ℝ 2 (jacobiMeasure 0 0) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Set.Icc 0 T)) :=
  let μ₁ := volume.restrict (Set.Icc 0 T)
  let μ₂ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  let fwd : ℝ → ℝ := fun t ↦ 2 * t / T - 1
  let bwd : ℝ → ℝ := fun u ↦ (T / 2) * (u + 1)
  let P : Lp ℝ 2 μ₂ ≃L[ℝ] Lp ℝ 2 μ₁ :=
    Lp.compEquivOfMapLeSmul ℝ (((measurable_const_mul 2).div_const T).sub_const 1)
      ENNReal.ofReal_ne_top (map_Icc_affine_fwd hT).le
      ((measurable_id.add_const 1).const_mul (T / 2)) ENNReal.ofReal_ne_top
      (map_Icc_affine_bwd hT).le (fun t ↦ by dsimp [fwd, bwd]; field_simp [hT.ne']; ring)
      (fun u ↦ by dsimp [fwd, bwd]; field_simp [hT.ne']; ring)
  let efwd : ℝ ≃ₜ ℝ :=
    (Homeomorph.mulLeft₀ (2 / T) (by positivity)).trans (Homeomorph.addRight (-1))
  have hefwd : ⇑efwd = fwd := by ext t; change (2 / T) * t + (-1) = 2 * t / T - 1; ring
  have hc_pos : 0 < Real.sqrt (2 / T) := by positivity
  let e₂ : Lp ℝ 2 μ₂ ≃ₗᵢ[ℝ] Lp ℝ 2 μ₁ :=
    { (P.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ _ _ hc_pos.ne')) with
      norm_map' g := by
        have hae : (P g : ℝ → ℝ) =ᵐ[μ₁] ⇑g ∘ ⇑efwd := by
          rw [Lp.compEquivOfMapLeSmul_apply, hefwd]; exact Lp.coeFn_compOfMapLeSmul _ _ _ g
        have hPg : ‖P g‖ = Real.sqrt (T / 2) * ‖g‖ := by
          rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae,
            ← (efwd.measurableEmbedding).eLpNorm_map_measure, hefwd, map_Icc_affine_fwd hT,
            eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.2 (half_pos hT)).ne', smul_eq_mul,
            ENNReal.toReal_mul, show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by simp,
            ENNReal.ofReal_rpow_of_pos (half_pos hT), ENNReal.toReal_ofReal (by positivity),
            Real.sqrt_eq_rpow]
        simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
          LinearEquiv.smulOfNeZero_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hPg,
          ← mul_assoc]
        rw [← Real.sqrt_mul (div_nonneg zero_le_two hT.le),
          show (2 / T) * (T / 2) = 1 by field_simp [hT.ne'], Real.sqrt_one, one_mul] }
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) jacobiMeasure_zero_zero_eq).trans e₂

private theorem coeFn_hatLegendreL2Equiv (T : ℝ) (hT : 0 < T) (g : Lp ℝ 2 (jacobiMeasure 0 0)) :
    ⇑(hatLegendreL2Equiv T hT g) =ᵐ[volume.restrict (Set.Icc 0 T)]
      fun t ↦ Real.sqrt (2 / T) * g (2 * t / T - 1) := by
  let hf_meas : Measurable (fun t : ℝ ↦ 2 * t / T - 1) :=
    ((measurable_const_mul 2).div_const T).sub_const 1
  let hmap : (volume.restrict (Set.Icc 0 T)).map (fun t : ℝ ↦ 2 * t / T - 1) ≤
      ENNReal.ofReal (T / 2) • volume.restrict (Set.Icc (-1 : ℝ) 1) := (map_Icc_affine_fwd hT).le
  let g' : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    TauCeti.castLpₗᵢ (𝕜 := ℝ) jacobiMeasure_zero_zero_eq g
  have h_eq : hatLegendreL2Equiv T hT g =
      Real.sqrt (2 / T) • Lp.compOfMapLeSmul ℝ hf_meas ENNReal.ofReal_ne_top hmap g' := by
    unfold hatLegendreL2Equiv
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.smulOfNeZero_apply,
      Lp.compEquivOfMapLeSmul_apply]
    rfl
  rw [h_eq]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (2 / T))
      (Lp.compOfMapLeSmul ℝ hf_meas ENNReal.ofReal_ne_top hmap g'),
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hf_meas ENNReal.ofReal_ne_top hmap g'] with t ht1 ht2
  rw [ht1, Pi.smul_apply, smul_eq_mul, ht2, Function.comp_apply, TauCeti.coeFn_castLpₗᵢ]

/-- **Complete orthonormal Legendre Hilbert basis of `L²([0, T])`** for `0 < T`. -/
def hatLegendreHilbertBasis (T : ℝ) (hT : 0 < T) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Icc 0 T))) :=
  (jacobiHilbertBasis ℝ (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0)).mapₗᵢ
    (hatLegendreL2Equiv T hT)

/-- Almost-everywhere representative of the `i`-th basis vector of `hatLegendreHilbertBasis`. -/
theorem coeFn_hatLegendreHilbertBasis (T : ℝ) (hT : 0 < T) (i : ℕ) :
    ⇑(hatLegendreHilbertBasis T hT i) =ᵐ[volume.restrict (Set.Icc 0 T)] hatLegendrePoly T i := by
  have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ 2 * t / T - 1)
      (volume.restrict (Set.Icc 0 T)) (jacobiMeasure 0 0) :=
    jacobiMeasure_zero_zero_eq ▸ QuasiMeasurePreserving.of_map_le_smul
      (((measurable_const_mul 2).div_const T).sub_const 1) (map_Icc_affine_fwd hT).le
  have hjac := hqmp.ae_eq_comp
    (coeFn_jacobiHilbertBasis ℝ (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0) i)
  rw [hatLegendreHilbertBasis, HilbertBasis.mapₗᵢ_apply]
  filter_upwards [coeFn_hatLegendreL2Equiv T hT _, hjac] with t ht hjt
  dsimp only [Function.comp_apply] at hjt
  rw [ht, hjt, Algebra.algebraMap_self, RingHom.id_apply, orthonormalJacobiPoly_def, eval_mul,
    eval_C, jacobiNormSq_zero_zero, ← aeval_legendre_eq_eval_jacobiPoly,
    hatLegendrePoly_eq_aeval_legendre]
  have hsqrt : Real.sqrt (2 / T) * (Real.sqrt (2 / (2 * (i : ℝ) + 1)))⁻¹ =
      Real.sqrt ((2 * (i : ℝ) + 1) / T) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_div zero_le_two, Real.sqrt_div (by positivity)]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hT).ne']
  rw [← mul_assoc, hsqrt]

/-- Inner-product coordinate representation in `hatLegendreHilbertBasis` on `[0, T]`. -/
theorem hatLegendreHilbertBasis_repr_eq_integral {T : ℝ} (hT : 0 < T)
    (f : Lp ℝ 2 (volume.restrict (Set.Icc 0 T))) (i : ℕ) :
    (hatLegendreHilbertBasis T hT).repr f i = ∫ t in Set.Icc 0 T, f t * hatLegendrePoly T i t := by
  rw [HilbertBasis.repr_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [coeFn_hatLegendreHilbertBasis T hT i] with t ht
  rw [RCLike.inner_apply, conj_trivial, ht, mul_comm]

private lemma map_coe_timeMeasure_eq (T : ℝ≥0) :
    Measure.map ((↑) : ℝ≥0 → ℝ) (TauCeti.Probability.timeMeasure T) =
      volume.restrict (Set.Ioc 0 (T : ℝ)) := by
  ext s hs
  rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
    TauCeti.Probability.timeMeasure_apply T (hs.preimage NNReal.continuous_coe.measurable),
    Measure.restrict_apply hs]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
  exact ⟨fun ⟨y, ⟨hy1, hy2⟩, hy3⟩ ↦ hy3 ▸ ⟨hy1, hy2⟩,
    fun ⟨hx1, hx2, hx3⟩ ↦ ⟨⟨x, hx2.le⟩, ⟨hx1, hx2, hx3⟩, rfl⟩⟩

private lemma mp_coe_timeMeasure (T : ℝ≥0) :
    MeasurePreserving ((↑) : ℝ≥0 → ℝ) (TauCeti.Probability.timeMeasure T)
      (volume.restrict (Set.Ioc 0 (T : ℝ))) :=
  ⟨NNReal.continuous_coe.measurable, map_coe_timeMeasure_eq T⟩

private lemma mp_toNNReal_timeMeasure (T : ℝ≥0) :
    MeasurePreserving Real.toNNReal (volume.restrict (Set.Ioc 0 (T : ℝ)))
      (TauCeti.Probability.timeMeasure T) :=
  ⟨continuous_real_toNNReal.measurable, by
    rw [← map_coe_timeMeasure_eq T,
      Measure.map_map continuous_real_toNNReal.measurable NNReal.continuous_coe.measurable,
      show Real.toNNReal ∘ ((↑) : ℝ≥0 → ℝ) = id from by ext x; simp, Measure.map_id]⟩

private lemma coe_comp_toNNReal_ae_eq (T : ℝ≥0) :
    ((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal =ᵐ[volume.restrict (Set.Ioc 0 (T : ℝ))] id := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact Real.coe_toNNReal t ht.1.le

/-- Isometric equivalence `L²([0, T]) ≃ₗᵢ[ℝ] L²(timeMeasure T)` for every `T : ℝ≥0`. -/
def hatLegendreTimeIso (T : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) T)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (TauCeti.Probability.timeMeasure T) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_congr_set Ioc_ae_eq_Icc.symm)).trans
    (Lp.compMeasurePreservingₗᵢEquiv ℝ (mp_coe_timeMeasure T) (mp_toNNReal_timeMeasure T)
      (coe_comp_toNNReal_ae_eq T))

/-- Almost-everywhere action of `hatLegendreTimeIso T`: precomposition with `(↑) : ℝ≥0 → ℝ`. -/
theorem coeFn_hatLegendreTimeIso (T : ℝ≥0) (f : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) T))) :
    ⇑(hatLegendreTimeIso T f) =ᵐ[TauCeti.Probability.timeMeasure T] fun t : ℝ≥0 ↦ f (t : ℝ) := by
  let f' := TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_congr_set Ioc_ae_eq_Icc.symm) f
  have hc := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (mp_coe_timeMeasure T)
    (mp_toNNReal_timeMeasure T) (coe_comp_toNNReal_ae_eq T) f'
  change ⇑(Lp.compMeasurePreservingₗᵢEquiv ℝ _ _ _ f') =ᵐ[_] _
  filter_upwards [hc] with t ht; rw [ht, Function.comp_apply, TauCeti.coeFn_castLpₗᵢ]

/-- Almost-everywhere action of `(hatLegendreTimeIso T).symm`: precomposition with
`Real.toNNReal`. -/
theorem coeFn_hatLegendreTimeIso_symm (T : ℝ≥0)
    (g : Lp ℝ 2 (TauCeti.Probability.timeMeasure T)) :
    ⇑((hatLegendreTimeIso T).symm g) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) T)]
      fun t : ℝ ↦ g t.toNNReal := by
  have hc : ⇑((hatLegendreTimeIso T).symm g) =ᵐ[volume.restrict (Set.Ioc 0 (T : ℝ))]
      ⇑g ∘ Real.toNNReal := by
    filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℝ (mp_coe_timeMeasure T)
      (mp_toNNReal_timeMeasure T) (coe_comp_toNNReal_ae_eq T) g] with t ht
    have heq : (hatLegendreTimeIso T).symm g =
        (TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_congr_set Ioc_ae_eq_Icc.symm)).symm
          ((Lp.compMeasurePreservingₗᵢEquiv ℝ (mp_coe_timeMeasure T) (mp_toNNReal_timeMeasure T)
            (coe_comp_toNNReal_ae_eq T)).symm g) := rfl
    rw [heq, TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ, ht]
  exact hc.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm.absolutelyContinuous)

/-- **Complete orthonormal Legendre Hilbert basis of `L²(TauCeti.Probability.timeMeasure T)`**. -/
def hatLegendreTimeHilbertBasis (T : ℝ≥0) (hT : 0 < T) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (TauCeti.Probability.timeMeasure T)) :=
  (hatLegendreHilbertBasis T (NNReal.coe_pos.mpr hT)).mapₗᵢ (hatLegendreTimeIso T)

/-- Almost-everywhere representative of `hatLegendreTimeHilbertBasis`. -/
theorem coeFn_hatLegendreTimeHilbertBasis (T : ℝ≥0) (hT : 0 < T) (i : ℕ) :
    ⇑(hatLegendreTimeHilbertBasis T hT i) =ᵐ[TauCeti.Probability.timeMeasure T]
      fun t : ℝ≥0 ↦ hatLegendrePoly T i t := by
  have hbase : ⇑(hatLegendreHilbertBasis T (NNReal.coe_pos.mpr hT) i) =ᵐ[
      volume.restrict (Set.Ioc 0 (T : ℝ))] hatLegendrePoly T i := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact coeFn_hatLegendreHilbertBasis T (NNReal.coe_pos.mpr hT) i
  rw [hatLegendreTimeHilbertBasis, HilbertBasis.mapₗᵢ_apply]
  filter_upwards [coeFn_hatLegendreTimeIso T _,
    (mp_coe_timeMeasure T).quasiMeasurePreserving.ae_eq_comp hbase] with t ht1 ht2
  exact ht1.trans ht2

/-- **Complete 2D tensor-product Legendre Hilbert basis of `L²([0, T]²)`** for `0 < T`. -/
def hatLegendreProdHilbertBasis (T : ℝ) (hT : 0 < T) :
    HilbertBasis (ℕ × ℕ) ℝ
      (Lp ℝ 2 ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T)))) :=
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  (hatLegendreHilbertBasis T hT).prod (hatLegendreHilbertBasis T hT)

@[simp] theorem hatLegendreProdHilbertBasis_apply (T : ℝ) (hT : 0 < T) (ij : ℕ × ℕ) :
    hatLegendreProdHilbertBasis T hT ij =
      Lp.prodMul (hatLegendreHilbertBasis T hT ij.1) (hatLegendreHilbertBasis T hT ij.2) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  exact HilbertBasis.prod_apply (hatLegendreHilbertBasis T hT) (hatLegendreHilbertBasis T hT) ij

/-- Almost-everywhere representative of `hatLegendreProdHilbertBasis`. -/
theorem coeFn_hatLegendreProdHilbertBasis (T : ℝ) (hT : 0 < T) (ij : ℕ × ℕ) :
    ⇑(hatLegendreProdHilbertBasis T hT ij) =ᵐ[
        (volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T))]
      fun p : ℝ × ℝ ↦ hatLegendrePoly T ij.1 p.1 * hatLegendrePoly T ij.2 p.2 := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Icc 0 T))
    (ν := volume.restrict (Set.Icc 0 T))).ae_eq_comp (coeFn_hatLegendreHilbertBasis T hT ij.1)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Icc 0 T))
    (ν := volume.restrict (Set.Icc 0 T))).ae_eq_comp (coeFn_hatLegendreHilbertBasis T hT ij.2)
  change ⇑((hatLegendreHilbertBasis T hT).prod (hatLegendreHilbertBasis T hT) ij) =ᵐ[_] _
  filter_upwards [HilbertBasis.coeFn_prod (hatLegendreHilbertBasis T hT)
    (hatLegendreHilbertBasis T hT) ij, h1, h2] with p hp hp1 hp2
  dsimp only [Function.comp_apply] at hp1 hp2; rw [hp, hp1, hp2]

end HilbertBases

end Papers.arxiv_2503_04575
