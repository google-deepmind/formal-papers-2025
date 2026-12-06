module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pawan Singh Mehta and Biswajyoti Saha, "Multiple polylogarithms, a regularisation process and an
admissible open domain of convergence", arXiv:2511.00889 (v1), https://arxiv.org/abs/2511.00889.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Generalised Euler–Boole Summation Formula

Formalization of Appendix A of `arXiv:2511.00889v1`: generalised Euler
polynomials $E_{k,n}(X)$ and their exponential generating series, periodic generalised Euler
polynomials $\widetilde{E}_{k,n}(x)$, the Strodt operator $S_g$ and step kernel $V$, the
all-orders repaired Generalised Euler–Boole summation formula, its verbatim $m = 1$ and classical
$(k = 2, \zeta = -1)$ specializations, and an explicit counterexample to the literal statement of
`MFormula` for $k \ge 3, m \ge 2$.

## Main declarations

- `genEulerPoly`, `genEulerPowerSeries`, `sum_rescale_exp_mul_genEulerPowerSeries`,
  `genEulerPoly_two_eq_euler`, `genEulerPoly_strodt`, `derivative_genEulerPoly_succ`,
  `sum_eval_range_genEulerPoly`, `genEulerComplex`: generalised Euler polynomials $E_{k,n}(X)$
- `periodicGenEuler`, `periodicGenEuler_k_sub_eq_of_mem_Ioo`, `norm_periodicGenEuler_le`:
  periodic generalised Euler polynomials $\widetilde{E}_{k,n}(x)$
- `genEulerVecV`, `genEulerVecW`, `inner_genEulerVecW_genEulerVecV`, `strodtOp`, `strodtKernel`,
  `eq_strodtOp_add_integral_strodtKernel`: finite inner-product weights and Strodt representation
- `genEulerBooleBoundary`, `literalMFormulaRHS`, `generalisedEulerBoole_repaired`,
  `generalisedEulerBoole_first_order`, `eulerBoole_classical`,
  `generalisedEulerBoole_literal_counterexample`: repaired all-orders summation formula, exact
  $m = 1$ and classical $(k = 2, \zeta = -1)$ specializations, and literal counterexample

## Source correspondence

All references are to `MP-Domain.tex` (`arXiv:2511.00889v1`):
- Appendix A (`\label{GEBS}`, lines 1037–1090): `genEulerPoly`, `genEulerPowerSeries`,
  `periodicGenEuler`, `genEulerVecV`, `genEulerVecW`, `inner_genEulerVecW_genEulerVecV`.
- Theorem and equation (`\eqref{MFormula}`, lines 1092–1307): `strodtOp`,
  `strodtKernel`, `eq_strodtOp_add_integral_strodtKernel`, `genEulerBooleBoundary`,
  `literalMFormulaRHS`, `generalisedEulerBoole_repaired`, `generalisedEulerBoole_first_order`,
  `eulerBoole_classical`, `generalisedEulerBoole_literal_counterexample`.

## Formalization Notes

Two statement discrepancies affect Theorem `\label{Mthm}` (`\eqref{MFormula}`) in
`arXiv:2511.00889v1` (`MP-Domain.tex`, lines 1092–1307):
1. For $k \ge 3$ and $m \ge 2$, $\widetilde{E}_{k,j}$ ($1 \le j \le m - 1$) generally has jump
   discontinuities at integers ($\widetilde{E}_{k,j}(1^-) = E_{k,j}(1)$ vs
   $\widetilde{E}_{k,j}(1^+) = \zeta^{-1} E_{k,j}(0)$). Unit-interval integration by parts yields
   $E_{k,j}(1) f^{(j)}(k - 1) - \zeta^n E_{k,j}(0) f^{(j)}(n) +
   (\zeta E_{k,j}(1) - E_{k,j}(0)) \sum_{i=k}^{n-1} \zeta^i f^{(j)}(i)$
   rather than $\zeta^{k-1} E_{k,j}(0) f^{(j)}(k - 1) - \zeta^n E_{k,j}(0) f^{(j)}(n)$ (disproved
   for $k = 3, m = 2, n = 4, f(x) = x^2$ by `generalisedEulerBoole_literal_counterexample`). When
   $k = 2, \zeta = -1$, $E_j(1) = -E_j(0)$ cancels all interior jumps and matches the left term.
2. For $k \ge 3$, `MFormula` evaluates $f(n + t)$ for $0 \le t \le k - 2$ and integrates $f'$ up to
   $n + k - 2$, requiring differentiability/integrability on $[1, n + k - 2]$ rather than $[1, n]$.
-/

@[expose] public section

namespace Papers.arxiv_2511_00889

open MeasureTheory Set intervalIntegral

private lemma nat_uIcc_subset {a b c d : ℕ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    Set.uIcc (c : ℝ) d ⊆ Set.uIcc (a : ℝ) b := by
  rw [Set.uIcc_of_le (by exact_mod_cast hcd),
    Set.uIcc_of_le (by exact_mod_cast hac.trans (hcd.trans hdb))]
  exact Set.Icc_subset_Icc (by exact_mod_cast hac) (by exact_mod_cast hdb)

private lemma add_nat_uIcc_subset (a : ℝ) {i j b : ℕ} (hij : i ≤ j) (hjb : j ≤ b) :
    Set.uIcc (a + i) (a + j) ⊆ Set.uIcc a (a + b) := by
  rw [Set.uIcc_of_le (add_le_add le_rfl (Nat.cast_le.mpr hij)),
    Set.uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg b))]
  exact Set.Icc_subset_Icc (le_add_of_nonneg_right (Nat.cast_nonneg i))
    (add_le_add le_rfl (Nat.cast_le.mpr hjb))

/-! ### 1. Generalised Euler Polynomials and Exponential Generating Series -/

/-- The $n$-th generalised Euler polynomial $E_{k,n}(X) \in \mathbb{Q}[X]$ for $k \ge 1$
(totalized to $0$ when $k = 0$). -/
noncomputable def genEulerPoly (k : ℕ) : ℕ → Polynomial ℚ
  | n =>
    if k = 0 then 0
    else Polynomial.X ^ n - Polynomial.C (1 / (k : ℚ)) *
      ∑ r ∈ Finset.range n,
        if _ : r < n then
          Polynomial.C ((n.choose r : ℚ) * ∑ j ∈ Finset.range k, (j : ℚ) ^ (n - r)) *
            genEulerPoly k r
        else 0

/-- Definitional recurrence of `genEulerPoly k n` for $k \ge 1$. -/
theorem genEulerPoly_def {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    genEulerPoly k n = Polynomial.X ^ n - Polynomial.C (1 / (k : ℚ)) *
      ∑ r ∈ Finset.range n,
        Polynomial.C ((n.choose r : ℚ) * ∑ j ∈ Finset.range k, (j : ℚ) ^ (n - r)) *
          genEulerPoly k r := by
  conv_lhs => rw [genEulerPoly.eq_1]
  rw [ite_eq_right (by omega)]
  congr 2; exact Finset.sum_congr rfl fun r hr ↦ dite_eq_left (Finset.mem_range.mp hr)

@[simp, grind =]
theorem genEulerPoly_zero {k : ℕ} (hk : 1 ≤ k) : genEulerPoly k 0 = 1 := by
  rw [genEulerPoly_def hk 0, pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero]

/-- Explicit linear formula $E_{k,1}(X) = X - \frac{k - 1}{2}$ for $k \ge 1$. -/
theorem genEulerPoly_one {k : ℕ} (hk : 1 ≤ k) :
    genEulerPoly k 1 = Polynomial.X - Polynomial.C (((k : ℚ) - 1) / 2) := by
  have hq : ((∑ j ∈ Finset.range k, j) * 2 : ℚ) = ((k * (k - 1) : ℕ) : ℚ) := by
    exact_mod_cast Finset.sum_range_id_mul_two k
  push_cast [Nat.cast_sub hk] at hq
  have hsum : (∑ j ∈ Finset.range k, (j : ℚ)) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by linarith
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  rw [genEulerPoly_def hk 1, pow_one, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.sub_zero, pow_one, Nat.cast_one, one_mul,
    genEulerPoly_zero hk, mul_one, hsum, ← Polynomial.C_mul]
  congr 2; field_simp [hk0]

private lemma genEulerPoly_sum_choose {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose r : ℚ) * ∑ j ∈ Finset.range k, (j : ℚ) ^ (n - r)) *
          genEulerPoly k r = Polynomial.C (k : ℚ) * Polynomial.X ^ n := by
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hdef := congrArg (Polynomial.C (k : ℚ) * ·) (genEulerPoly_def hk n)
  rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, mul_one_div_cancel hk0, Polynomial.C_1,
    one_mul] at hdef
  have hlast : Polynomial.C ((n.choose n : ℚ) * ∑ j ∈ Finset.range k, (j : ℚ) ^ (n - n)) *
      genEulerPoly k n = Polynomial.C (k : ℚ) * genEulerPoly k n := by simp
  rw [Finset.sum_range_succ, hlast, hdef]; abel

/-- Exponential generating power series $\sum_{n=0}^\infty E_{k,n}(x) \frac{T^n}{n!}$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def genEulerPowerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (x : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (genEulerPoly k n)

/-- Definitional formula for `genEulerPowerSeries`. -/
theorem genEulerPowerSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (x : R) :
    genEulerPowerSeries k x =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (genEulerPoly k n) := rfl

@[simp, grind =]
theorem coeff_genEulerPowerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (x : R) (n : ℕ) :
    PowerSeries.coeff n (genEulerPowerSeries k x) =
      (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (genEulerPoly k n) :=
  PowerSeries.coeff_mk n _

/-- Generating series identity $(\sum_{j=0}^{k-1} e^{jT}) \sum_{n \ge 0} E_{k,n}(x) \frac{T^n}{n!}
= k e^{xT}$ in $R\llbracket T \rrbracket$. -/
theorem sum_rescale_exp_mul_genEulerPowerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (x : R) :
    (∑ j ∈ Finset.range k, PowerSeries.rescale (j : R) (PowerSeries.exp R)) *
        genEulerPowerSeries k x = (k : R) • PowerSeries.rescale x (PowerSeries.exp R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · ext n
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    have hsum := congrArg (Polynomial.aeval x) (genEulerPoly_sum_choose hk n)
    simp only [map_sum, map_mul, map_natCast, map_pow] at hsum
    have hterm : ∀ r ∈ Finset.range (n + 1),
        PowerSeries.coeff r (genEulerPowerSeries k x) * PowerSeries.coeff (n - r)
            (∑ j ∈ Finset.range k, PowerSeries.rescale (j : R) (PowerSeries.exp R)) =
          algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
            (((n.choose r : R) * ∑ j ∈ Finset.range k, (j : R) ^ (n - r)) *
              Polynomial.aeval x (genEulerPoly k r)) := fun r hr ↦ by
      have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hch : (n.choose r : ℚ) * (r.factorial : ℚ) * ((n - r).factorial : ℚ) =
          (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrle
      have hrat : (r.factorial : ℚ)⁻¹ * (1 / ((n - r).factorial : ℚ)) =
          (n.factorial : ℚ)⁻¹ * (n.choose r : ℚ) := by
        have : (r.factorial : ℚ) ≠ 0 := by positivity
        have : ((n - r).factorial : ℚ) ≠ 0 := by positivity
        have : (n.factorial : ℚ) ≠ 0 := by positivity
        have : (n.choose r : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrle).ne'
        rw [← hch]; field_simp
      simp only [coeff_genEulerPowerSeries, map_sum, PowerSeries.coeff_rescale,
        PowerSeries.coeff_exp, Algebra.smul_def]
      calc algebraMap ℚ R (r.factorial : ℚ)⁻¹ * Polynomial.aeval x (genEulerPoly k r) *
            ∑ j ∈ Finset.range k, (j : R) ^ (n - r) *
              algebraMap ℚ R (1 / ((n - r).factorial : ℚ))
        _ = algebraMap ℚ R ((r.factorial : ℚ)⁻¹ * (1 / ((n - r).factorial : ℚ))) *
              ((∑ j ∈ Finset.range k, (j : R) ^ (n - r)) *
                Polynomial.aeval x (genEulerPoly k r)) := by
            rw [← Finset.sum_mul, map_mul]; ring
        _ = _ := by rw [hrat, map_mul, map_natCast]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum]
    simp only [Polynomial.aeval_X, smul_eq_mul, one_div]; ring

private lemma isUnit_sum_rescale_exp {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (hk : 1 ≤ k) :
    IsUnit (∑ j ∈ Finset.range k, PowerSeries.rescale (j : R) (PowerSeries.exp R)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sum]
  have hc : (∑ j ∈ Finset.range k,
      PowerSeries.constantCoeff (PowerSeries.rescale (j : R) (PowerSeries.exp R))) =
      algebraMap ℚ R k := by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hc]; exact (isUnit_iff_ne_zero.mpr (by positivity : (k : ℚ) ≠ 0)).map (algebraMap ℚ R)

/-- Addition factorization $\mathcal{E}_k(x + y, T) = \mathcal{E}_k(x, T) e^{yT}$ in
$R\llbracket T \rrbracket$. -/
theorem genEulerPowerSeries_add {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ} (hk : 1 ≤ k)
    (x y : R) :
    genEulerPowerSeries k (x + y) =
      genEulerPowerSeries k x * PowerSeries.rescale y (PowerSeries.exp R) := by
  refine (isUnit_sum_rescale_exp hk).mul_right_injective ?_; dsimp only
  rw [sum_rescale_exp_mul_genEulerPowerSeries, ← mul_assoc,
    sum_rescale_exp_mul_genEulerPowerSeries, Algebra.smul_def, Algebra.smul_def,
    PowerSeries.algebraMap_apply, ← PowerSeries.exp_mul_exp_eq_exp_add]
  ring

/-- At $k = 2$, `genEulerPoly 2 n` coincides with the classical Euler polynomial
`Polynomial.euler n`. -/
theorem genEulerPoly_two_eq_euler (n : ℕ) : genEulerPoly 2 n = Polynomial.euler n := by
  refine Polynomial.funext fun x ↦ ?_
  have hunit : IsUnit (PowerSeries.exp ℚ + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_exp, map_one]
    norm_num
  have hsum : (∑ j ∈ Finset.range 2, PowerSeries.rescale (j : ℚ) (PowerSeries.exp ℚ)) =
      PowerSeries.exp ℚ + 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [PowerSeries.rescale_one, add_comm]
  have h2 := sum_rescale_exp_mul_genEulerPowerSeries 2 x
  rw [hsum, Nat.cast_two, two_smul, ← two_mul] at h2
  have hc := congrArg (PowerSeries.coeff n)
    (hunit.mul_right_injective (h2.trans (PowerSeries.exp_add_one_mul_eulerPoly x).symm))
  simp only [coeff_genEulerPowerSeries, PowerSeries.coeff_eulerPoly, Polynomial.aeval_def,
    Algebra.algebraMap_self, Polynomial.eval₂_id, smul_eq_mul] at hc
  exact mul_left_cancel₀ (inv_ne_zero (by positivity)) hc

/-- Strodt polynomial identity $\frac{1}{k}\sum_{j=0}^{k-1} E_{k,n}(X + j) = X^n$ in
$\mathbb{Q}[X]$ for $k \ge 1$. -/
theorem genEulerPoly_strodt {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Polynomial.C (1 / (k : ℚ)) *
        ∑ j ∈ Finset.range k, (genEulerPoly k n).comp (Polynomial.X + Polynomial.C (j : ℚ)) =
      Polynomial.X ^ n := by
  refine Polynomial.funext fun x ↦ ?_
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hn0 : (n.factorial : ℚ) ≠ 0 := by positivity
  have hps : (∑ j ∈ Finset.range k, genEulerPowerSeries k (x + j)) =
      (k : ℚ) • PowerSeries.rescale x (PowerSeries.exp ℚ) := by
    have hsum : (∑ j ∈ Finset.range k, genEulerPowerSeries k (x + j)) =
        genEulerPowerSeries k x *
          ∑ j ∈ Finset.range k, PowerSeries.rescale (j : ℚ) (PowerSeries.exp ℚ) := by
      simp_rw [genEulerPowerSeries_add hk x _, Finset.mul_sum]
    rw [hsum, mul_comm, sum_rescale_exp_mul_genEulerPowerSeries]
  have hc := congrArg (PowerSeries.coeff n) hps
  simp only [map_sum, coeff_genEulerPowerSeries, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    smul_eq_mul, one_div, ← Finset.mul_sum, RingHom.id_apply] at hc
  have hsum_eval : ∑ j ∈ Finset.range k, (genEulerPoly k n).eval (x + j) = (k : ℚ) * x ^ n := by
    field_simp [hn0] at hc ⊢; linarith
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow, one_div]
  rw [hsum_eval]; field_simp [hk0]

/-- Formal derivative identity $\frac{d}{dX} E_{k,n+1}(X) = (n + 1) E_{k,n}(X)$ for $k \ge 1$. -/
theorem derivative_genEulerPoly_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (genEulerPoly k (n + 1)).derivative = ((n + 1 : ℕ) : Polynomial ℚ) * genEulerPoly k n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hdef := congrArg Polynomial.derivative (genEulerPoly_def hk (n + 1))
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul,
      Polynomial.derivative_sum, Finset.sum_range_succ'] at hdef
    have h0 : Polynomial.derivative
        (Polynomial.C (((n + 1).choose 0 : ℚ) *
          ∑ j ∈ Finset.range k, (j : ℚ) ^ (n + 1 - 0)) * genEulerPoly k 0) = 0 := by
      rw [genEulerPoly_zero hk, mul_one, Polynomial.derivative_C]
    have hterm : ∀ r ∈ Finset.range n,
        Polynomial.derivative
          (Polynomial.C (((n + 1).choose (r + 1) : ℚ) *
            ∑ j ∈ Finset.range k, (j : ℚ) ^ (n + 1 - (r + 1))) * genEulerPoly k (r + 1)) =
          ((n + 1 : ℕ) : Polynomial ℚ) *
            (Polynomial.C ((n.choose r : ℚ) *
              ∑ j ∈ Finset.range k, (j : ℚ) ^ (n - r)) * genEulerPoly k r) := fun r hr ↦ by
      rw [Polynomial.derivative_C_mul, ih r (Finset.mem_range.mp hr), Nat.succ_sub_succ_eq_sub,
        ← mul_assoc]
      have hch : ((n + 1).choose (r + 1) : ℚ) * (r + 1 : ℚ) = (n + 1 : ℚ) * (n.choose r : ℚ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq n r).symm
      rw [show ((r + 1 : ℕ) : Polynomial ℚ) = Polynomial.C ((r + 1 : ℕ) : ℚ) by simp,
        show ((n + 1 : ℕ) : Polynomial ℚ) = Polynomial.C ((n + 1 : ℕ) : ℚ) by simp,
        ← Polynomial.C_mul, ← mul_assoc (Polynomial.C ((n + 1 : ℕ) : ℚ)), ← Polynomial.C_mul]
      congr 1; apply congrArg Polynomial.C
      rw [Nat.cast_add, Nat.cast_one]
      push_cast at hch ⊢
      linear_combination (∑ j ∈ Finset.range k, (j : ℚ) ^ (n - r)) * hch
    rw [h0, add_zero, Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hdef
    rw [hdef, genEulerPoly_def hk n]
    simp only [Nat.add_sub_cancel, Polynomial.C_eq_natCast]; ring

/-- Evaluation sum at $0, 1, \dots, k - 1$: $\sum_{j=0}^{k-1} E_{k,n}(j) = k$ if $n = 0$ else $0$.
-/
theorem sum_eval_range_genEulerPoly {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ j ∈ Finset.range k, (genEulerPoly k n).eval (j : ℚ) = if n = 0 then (k : ℚ) else 0 := by
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have h := congrArg (Polynomial.eval (0 : ℚ)) (genEulerPoly_strodt hk n)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, zero_add,
    Polynomial.eval_pow, one_div] at h
  have heq : ∑ j ∈ Finset.range k, (genEulerPoly k n).eval (j : ℚ) = (k : ℚ) * (0 : ℚ) ^ n := by
    field_simp [hk0] at h ⊢; exact h
  rw [heq]; cases n with | zero => simp | succ m => simp [zero_pow (Nat.succ_ne_zero m)]

/-- Complex evaluation $x \mapsto E_{k,n}(x) : \mathbb{C} \to \mathbb{C}$ of the $n$-th
generalised Euler polynomial. -/
noncomputable def genEulerComplex (k n : ℕ) (x : ℂ) : ℂ :=
  Polynomial.aeval x (genEulerPoly k n)

/-- Definitional formula for `genEulerComplex`. -/
theorem genEulerComplex_def (k n : ℕ) (x : ℂ) :
    genEulerComplex k n x = Polynomial.aeval x (genEulerPoly k n) := rfl

@[simp, grind =]
theorem genEulerComplex_zero {k : ℕ} (hk : 1 ≤ k) (x : ℂ) : genEulerComplex k 0 x = 1 := by
  rw [genEulerComplex_def, genEulerPoly_zero hk, map_one]

/-- Complex evaluation of $E_{k,1}(x)$ equals $x - \frac{k - 1}{2}$ for $k \ge 1$. -/
theorem genEulerComplex_one {k : ℕ} (hk : 1 ≤ k) (x : ℂ) :
    genEulerComplex k 1 x = x - ((k : ℂ) - 1) / 2 := by
  rw [genEulerComplex_def, genEulerPoly_one hk]; simp [Polynomial.aeval_C]

/-- Complex evaluation $E_{2,n}(x)$ agrees with `Polynomial.aeval x (Polynomial.euler n)`. -/
theorem genEulerComplex_two_eq_aeval_euler (n : ℕ) (x : ℂ) :
    genEulerComplex 2 n x = Polynomial.aeval x (Polynomial.euler n) := by
  rw [genEulerComplex_def, genEulerPoly_two_eq_euler]

private lemma genEulerComplex_eq_eval_map (k n : ℕ) :
    genEulerComplex k n = ((genEulerPoly k n).map (algebraMap ℚ ℂ)).eval := by
  ext y; rw [genEulerComplex_def, Polynomial.aeval_def, Polynomial.eval_map]

/-- Complex derivative of `genEulerComplex k (n + 1)` at every $x \in \mathbb{C}$ for $k \ge 1$. -/
theorem hasDerivAt_genEulerComplex_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (x : ℂ) :
    HasDerivAt (genEulerComplex k (n + 1)) ((n + 1 : ℂ) * genEulerComplex k n x) x := by
  have hd := ((genEulerPoly k (n + 1)).map (algebraMap ℚ ℂ)).hasDerivAt x
  rw [Polynomial.derivative_map, derivative_genEulerPoly_succ hk n, Polynomial.map_mul,
    Polynomial.map_natCast, Polynomial.eval_mul, Polynomial.eval_natCast,
    ← genEulerComplex_eq_eval_map,
    congrFun (genEulerComplex_eq_eval_map k n).symm x] at hd
  simpa only [Nat.cast_add, Nat.cast_one] using hd

/-- Continuity of `genEulerComplex k n` on $\mathbb{C}$. -/
theorem continuous_genEulerComplex (k n : ℕ) : Continuous (genEulerComplex k n) := by
  rw [genEulerComplex_eq_eval_map]; exact ((genEulerPoly k n).map (algebraMap ℚ ℂ)).continuous

/-! ### 2. Periodic Generalised Euler Polynomials -/

/-- Periodic generalised Euler polynomial $\widetilde{E}_{k,n}(x) :=
\zeta^{-\lfloor x \rfloor} E_{k,n}(\{x\})$. -/
noncomputable def periodicGenEuler (k : ℕ) (ζ : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ζ ^ (-⌊x⌋) * genEulerComplex k n ((Int.fract x : ℝ) : ℂ)

/-- Definitional formula for `periodicGenEuler`. -/
theorem periodicGenEuler_def (k : ℕ) (ζ : ℂ) (n : ℕ) (x : ℝ) :
    periodicGenEuler k ζ n x = ζ ^ (-⌊x⌋) * genEulerComplex k n ((Int.fract x : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem periodicGenEuler_zero {k : ℕ} (hk : 1 ≤ k) (ζ : ℂ) (x : ℝ) :
    periodicGenEuler k ζ 0 x = ζ ^ (-⌊x⌋) := by
  rw [periodicGenEuler_def, genEulerComplex_zero hk, mul_one]

/-- On $[0, 1)$, $\widetilde{E}_{k,n}(x) = E_{k,n}(x)$. -/
theorem periodicGenEuler_eq_of_mem_Ico (k : ℕ) (ζ : ℂ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    periodicGenEuler k ζ n x = genEulerComplex k n x := by
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx.1, by simpa using hx.2⟩
  rw [periodicGenEuler_def, hfl, neg_zero, zpow_zero, one_mul, Int.fract_eq_self.mpr hx]

/-- Quasi-periodicity $\widetilde{E}_{k,n}(x + m) = \zeta^{-m} \widetilde{E}_{k,n}(x)$ for
$m \in \mathbb{Z}$ and $\zeta \ne 0$. -/
theorem periodicGenEuler_add_intCast (k : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) (n : ℕ) (x : ℝ) (m : ℤ) :
    periodicGenEuler k ζ n (x + m) = ζ ^ (-m) * periodicGenEuler k ζ n x := by
  rw [periodicGenEuler_def, periodicGenEuler_def, Int.floor_add_intCast, Int.fract_add_intCast,
    neg_add, zpow_add₀ hζ]
  ring

/-- Subinterval identity on $(i, i + 1)$ ($i \in \mathbb{Z}$): if $\zeta^k = 1$ and $\zeta \ne 0$,
then $\widetilde{E}_{k,n}(k - x) = \zeta^{i + 1} E_{k,n}(i + 1 - x)$. -/
theorem periodicGenEuler_k_sub_eq_of_mem_Ioo (k : ℕ) {ζ : ℂ} (hkζ : ζ ^ k = 1) (hζ : ζ ≠ 0)
    (n : ℕ) {i : ℤ} {x : ℝ} (hx : x ∈ Set.Ioo (i : ℝ) (i + 1)) :
    periodicGenEuler k ζ n (k - x) = ζ ^ (i + 1) * genEulerComplex k n ((i + 1 - x : ℝ) : ℂ) := by
  have hfl : ⌊(k : ℝ) - x⌋ = (k : ℤ) - i - 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hx.1, hx.2]
  have hfr : Int.fract ((k : ℝ) - x) = (i : ℝ) + 1 - x := by
    rw [Int.fract, hfl]; push_cast; ring
  have hpow : ζ ^ (-((k : ℤ) - i - 1)) = ζ ^ (i + 1) := by
    rw [show -((k : ℤ) - i - 1) = (i + 1) + -(k : ℤ) by ring, zpow_add₀ hζ, zpow_neg,
      zpow_natCast, hkζ, inv_one, mul_one]
  rw [periodicGenEuler_def, hfl, hfr, hpow]

/-- Uniform bound on `‖periodicGenEuler k ζ n x‖` over all $x \in \mathbb{R}$ when
`‖ζ‖ = 1`. -/
theorem norm_periodicGenEuler_le (k n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (x : ℝ) :
    ‖periodicGenEuler k ζ n x‖ ≤
      ∑ d ∈ (genEulerPoly k n).support, |((genEulerPoly k n).coeff d : ℝ)| := by
  rw [periodicGenEuler_def, norm_mul, norm_zpow, hζ, one_zpow, one_mul, genEulerComplex_def,
    Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  simp only [eq_ratCast, norm_mul, Complex.norm_ratCast, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (pow_le_one₀ (Int.fract_nonneg x) (Int.fract_lt_one x).le)

/-- Uniform bound on `‖periodicGenEuler k ζ n x‖` when $\zeta^k = 1$ ($k \ge 1$). -/
theorem norm_periodicGenEuler_le_of_pow_eq_one {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {ζ : ℂ}
    (hζ : ζ ^ k = 1) (x : ℝ) :
    ‖periodicGenEuler k ζ n x‖ ≤
      ∑ d ∈ (genEulerPoly k n).support, |((genEulerPoly k n).coeff d : ℝ)| := by
  refine norm_periodicGenEuler_le k n ?_ x
  have h := congrArg norm hζ
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega)).mp h

/-! ### 3. Weight Vectors `v_{i,j}`, `w_{i,j}`, and the Strodt Operator -/

/-- The vector $\mathbf{v}_{i,j} = (\zeta^j, \zeta^{j-1}, \dots, \zeta^i)$ in
`EuclideanSpace ℂ (Fin (j + 1 - i))`. -/
noncomputable def genEulerVecV (ζ : ℂ) (i j : ℕ) : EuclideanSpace ℂ (Fin (j + 1 - i)) :=
  WithLp.toLp 2 fun t : Fin (j + 1 - i) ↦ ζ ^ (j - t.1)

/-- Definitional formula for `genEulerVecV`. -/
theorem genEulerVecV_def (ζ : ℂ) (i j : ℕ) :
    genEulerVecV ζ i j = WithLp.toLp 2 fun t : Fin (j + 1 - i) ↦ ζ ^ (j - t.1) := rfl

@[simp, grind =]
theorem genEulerVecV_apply (ζ : ℂ) (i j : ℕ) (t : Fin (j + 1 - i)) :
    genEulerVecV ζ i j t = ζ ^ (j - t.1) := rfl

/-- The real weight vector $\mathbf{w}_{i,j} = (\frac{i}{k} - 1, \frac{i+1}{k} - 1, \dots,
\frac{j}{k} - 1)$ in `EuclideanSpace ℂ (Fin (j + 1 - i))`. -/
noncomputable def genEulerVecW (k i j : ℕ) : EuclideanSpace ℂ (Fin (j + 1 - i)) :=
  WithLp.toLp 2 fun t : Fin (j + 1 - i) ↦ (((i + t.1 : ℕ) : ℂ) / k - 1)

/-- Definitional formula for `genEulerVecW`. -/
theorem genEulerVecW_def (k i j : ℕ) :
    genEulerVecW k i j =
      WithLp.toLp 2 fun t : Fin (j + 1 - i) ↦ (((i + t.1 : ℕ) : ℂ) / k - 1) := rfl

@[simp, grind =]
theorem genEulerVecW_apply (k i j : ℕ) (t : Fin (j + 1 - i)) :
    genEulerVecW k i j t = (((i + t.1 : ℕ) : ℂ) / k - 1) := rfl

/-- Evaluation of the inner product $\langle \mathbf{w}_{i,j}, \mathbf{v}_{i,j} \rangle$ (which
agrees with $\sum_{t} \zeta^{j - t}(\frac{i + t}{k} - 1)$ since $\mathbf{w}_{i,j}$ is real). -/
theorem inner_genEulerVecW_genEulerVecV (k : ℕ) (ζ : ℂ) (i j : ℕ) :
    inner ℂ (genEulerVecW k i j) (genEulerVecV ζ i j) =
      ∑ t : Fin (j + 1 - i), ζ ^ (j - t.1) * (((i + t.1 : ℕ) : ℂ) / k - 1) := by
  rw [genEulerVecW_def, genEulerVecV_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [RCLike.inner_apply, Complex.conj_eq_iff_re.mpr (by simp), mul_comm]

/-- Discrete Strodt averaging operator $S_g(f)(x) = \frac{1}{k} \sum_{i=0}^{k-1} f(x + i)$. -/
noncomputable def strodtOp (k : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (k : ℂ)⁻¹ * ∑ i ∈ Finset.range k, f (x + i)

/-- Definitional formula for `strodtOp`. -/
theorem strodtOp_def (k : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    strodtOp k f x = (k : ℂ)⁻¹ * ∑ i ∈ Finset.range k, f (x + i) := rfl

/-- Piecewise-constant Strodt kernel $V(s)$, equal to $\frac{i + 1}{k} - 1$ for
$i \le s < i + 1$ ($0 \le i \le k - 2$) and $0$ otherwise. -/
noncomputable def strodtKernel (k : ℕ) (s : ℝ) : ℂ :=
  if 0 ≤ s ∧ s < ((k - 1 : ℕ) : ℝ) then ((⌊s⌋ + 1 : ℤ) : ℂ) / k - 1 else 0

/-- Definitional formula for `strodtKernel`. -/
theorem strodtKernel_def (k : ℕ) (s : ℝ) :
    strodtKernel k s =
      if 0 ≤ s ∧ s < ((k - 1 : ℕ) : ℝ) then ((⌊s⌋ + 1 : ℤ) : ℂ) / k - 1 else 0 := rfl

/-- On $[i, i + 1)$ with $i + 1 < k$, $V(s) = \frac{i + 1}{k} - 1$. -/
theorem strodtKernel_eq_of_mem_Ico {k i : ℕ} (hi : i + 1 < k) {s : ℝ}
    (hs : s ∈ Set.Ico (i : ℝ) (i + 1)) :
    strodtKernel k s = ((i + 1 : ℕ) : ℂ) / k - 1 := by
  have h0 : 0 ≤ s := le_trans (Nat.cast_nonneg i) hs.1
  have hlt : s < ((k - 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hs.2 (by exact_mod_cast Nat.le_sub_one_of_lt hi)
  have hfl : ⌊s⌋ = (i : ℤ) := Int.floor_eq_iff.mpr ⟨by simpa using hs.1, by simpa using hs.2⟩
  rw [strodtKernel_def, ite_eq_left ⟨h0, hlt⟩, hfl]; push_cast; rfl

/-- On $(i, i + 1)$ with $i < k - 1$, $V(s) = \frac{i + 1}{k} - 1$. -/
theorem strodtKernel_eq_of_mem_Ioo {k i : ℕ} (hi : i < k - 1) {s : ℝ}
    (hs : s ∈ Set.Ioo (i : ℝ) (i + 1)) :
    strodtKernel k s = ((i + 1 : ℕ) : ℂ) / k - 1 :=
  strodtKernel_eq_of_mem_Ico (by omega) ⟨hs.1.le, hs.2⟩

/-- Outside $[0, k - 1)$, the Strodt kernel `strodtKernel k s` vanishes. -/
theorem strodtKernel_eq_zero_of_not_mem_Ico (k : ℕ) {s : ℝ}
    (hs : s ∉ Set.Ico (0 : ℝ) ((k - 1 : ℕ) : ℝ)) :
    strodtKernel k s = 0 := by
  rw [strodtKernel_def, ite_eq_right]; simpa [Set.mem_Ico] using hs

private lemma integral_strodtKernel_eq_sum {k : ℕ} {f f' : ℝ → ℂ} {a : ℝ}
    (hf : ∀ x ∈ Set.Icc a (a + ((k - 1 : ℕ) : ℝ)), HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' MeasureTheory.volume a (a + ((k - 1 : ℕ) : ℝ))) :
    ∫ x in a..(a + ((k - 1 : ℕ) : ℝ)), strodtKernel k (x - a) * f' x =
      ∑ i ∈ Finset.range (k - 1),
        (((i + 1 : ℕ) : ℂ) / k - 1) * (f (a + ((i + 1 : ℕ) : ℝ)) - f (a + i)) := by
  have hint : ∀ i < k - 1, IntervalIntegrable (fun x ↦ strodtKernel k (x - a) * f' x)
      MeasureTheory.volume (a + i) (a + ((i + 1 : ℕ) : ℝ)) := fun i hi ↦ by
    have hle : a + (i : ℝ) ≤ a + ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
    refine ((hf'.mono_set (add_nat_uIcc_subset a (Nat.le_succ i) hi)).const_mul
      (((i + 1 : ℕ) : ℂ) / k - 1)).congr_ae ?_
    rw [Set.uIoc_of_le hle, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with x hx
    push_cast at hx
    rw [strodtKernel_eq_of_mem_Ioo hi ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ ↦ a + (i : ℝ)) (n := k - 1)
    (f := fun x ↦ strodtKernel k (x - a) * f' x) (μ := MeasureTheory.volume)
    (fun i hi ↦ by simpa only [Nat.cast_add, Nat.cast_one] using hint i hi)
  simp only [Nat.cast_zero, add_zero] at hadj
  rw [← hadj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k - 1 := Finset.mem_range.mp hi
  have hle : a + (i : ℝ) ≤ a + ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hsub := add_nat_uIcc_subset a (Nat.le_succ i) hik
  have hsub' : Set.uIcc (a + (i : ℝ)) (a + ((i + 1 : ℕ) : ℝ)) ⊆
      Set.Icc a (a + ((k - 1 : ℕ) : ℝ)) :=
    Set.uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) (k - 1))) ▸ hsub
  rw [intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ by
      push_cast at hx
      exact congrArg (· * f' x) (strodtKernel_eq_of_mem_Ioo hik ⟨by linarith [hx.1],
        by linarith [hx.2]⟩),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hf x (hsub' hx))
      (hf'.mono_set hsub)]

/-- Strodt's integral identity $f(a) = S_g(f)(a) + \int_a^{a + k - 1} V(x - a) f'(x)\,dx$ for
$k \ge 1$. -/
theorem eq_strodtOp_add_integral_strodtKernel {k : ℕ} (hk : 1 ≤ k) {f f' : ℝ → ℂ} {a : ℝ}
    (hf : ∀ x ∈ Set.Icc a (a + ((k - 1 : ℕ) : ℝ)), HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' MeasureTheory.volume a (a + ((k - 1 : ℕ) : ℝ))) :
    f a = strodtOp k f a +
      ∫ x in a..(a + ((k - 1 : ℕ) : ℝ)), strodtKernel k (x - a) * f' x := by
  rw [integral_strodtKernel_eq_sum hf hf']
  have hsplit : ∀ i ∈ Finset.range (k - 1),
      (((i + 1 : ℕ) : ℂ) / k - 1) * (f (a + ((i + 1 : ℕ) : ℝ)) - f (a + i)) =
        (k : ℂ)⁻¹ * (((i + 1 : ℕ) : ℂ) * f (a + ((i + 1 : ℕ) : ℝ)) -
          (i : ℂ) * f (a + i) - f (a + i)) - (f (a + ((i + 1 : ℕ) : ℝ)) - f (a + i)) := by
    intro i _; push_cast; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
  have htel1 : (∑ i ∈ Finset.range (k - 1),
      (f (a + ((i + 1 : ℕ) : ℝ)) - f (a + i))) = f (a + ((k - 1 : ℕ) : ℝ)) - f a := by
    simpa [Nat.cast_add, Nat.cast_one] using
      Finset.sum_range_sub (fun i : ℕ ↦ f (a + (i : ℝ))) (k - 1)
  have htel2 : (∑ i ∈ Finset.range (k - 1),
      (k : ℂ)⁻¹ * (((i + 1 : ℕ) : ℂ) * f (a + ((i + 1 : ℕ) : ℝ)) -
        (i : ℂ) * f (a + i) - f (a + i))) =
      (k : ℂ)⁻¹ * (((k - 1 : ℕ) : ℂ) * f (a + ((k - 1 : ℕ) : ℝ)) -
        ∑ i ∈ Finset.range (k - 1), f (a + i)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have h0 := Finset.sum_range_sub (fun i : ℕ ↦ (i : ℂ) * f (a + (i : ℝ))) (k - 1)
    simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero] at h0
    rw [h0]
  have hrange : (∑ i ∈ Finset.range k, f (a + i)) =
      (∑ i ∈ Finset.range (k - 1), f (a + i)) + f (a + ((k - 1 : ℕ) : ℝ)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Finset.sum_range_succ]
  rw [htel1, htel2, strodtOp_def, hrange, mul_add]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 by rw [Nat.cast_sub hk, Nat.cast_one]]
  field_simp [hk0]; ring

/-! ### 4. Generalised Euler–Boole Summation Formula and Literal Counterexample -/

/-- Boundary and finite-difference terms in the Generalised Euler–Boole summation formula. -/
noncomputable def genEulerBooleBoundary (k n : ℕ) (ζ : ℂ) (f : ℝ → ℂ) : ℂ :=
  (1 / (k : ℂ)) *
      (∑ t ∈ Finset.Ico 1 k, f t * ∑ a ∈ Finset.Icc 1 t, ζ ^ a +
        ζ ^ n * ∑ t ∈ Finset.range (k - 1),
          f ((n + t : ℕ) : ℝ) * ∑ a ∈ Finset.Ico (t + 1) k, ζ ^ a) +
    ∑ i ∈ Finset.Ico 1 (k - 1),
      inner ℂ (genEulerVecW k 1 i) (genEulerVecV ζ 1 i) * (f ((i + 1 : ℕ) : ℝ) - f i) +
    ζ ^ n * ∑ i ∈ Finset.Ico 2 k,
      inner ℂ (genEulerVecW k i (k - 1)) (genEulerVecV ζ i (k - 1)) *
        (f ((i + n - 1 : ℕ) : ℝ) - f ((i + n - 2 : ℕ) : ℝ))

/-- Definitional unfolding of `genEulerBooleBoundary`. -/
theorem genEulerBooleBoundary_def (k n : ℕ) (ζ : ℂ) (f : ℝ → ℂ) :
    genEulerBooleBoundary k n ζ f =
      (1 / (k : ℂ)) *
          (∑ t ∈ Finset.Ico 1 k, f t * ∑ a ∈ Finset.Icc 1 t, ζ ^ a +
            ζ ^ n * ∑ t ∈ Finset.range (k - 1),
              f ((n + t : ℕ) : ℝ) * ∑ a ∈ Finset.Ico (t + 1) k, ζ ^ a) +
        ∑ i ∈ Finset.Ico 1 (k - 1),
          inner ℂ (genEulerVecW k 1 i) (genEulerVecV ζ 1 i) * (f ((i + 1 : ℕ) : ℝ) - f i) +
        ζ ^ n * ∑ i ∈ Finset.Ico 2 k,
          inner ℂ (genEulerVecW k i (k - 1)) (genEulerVecV ζ i (k - 1)) *
            (f ((i + n - 1 : ℕ) : ℝ) - f ((i + n - 2 : ℕ) : ℝ)) := rfl

/-- Unadjusted literal right-hand side of the higher-order Generalised Euler–Boole formula
without the left-endpoint correction or interior jump terms for $k \ge 3, m \ge 2$. -/
noncomputable def literalMFormulaRHS (k : ℕ) (ζ : ℂ) (m n : ℕ) (D : ℕ → ℝ → ℂ) : ℂ :=
  genEulerBooleBoundary k n ζ (D 0) +
    inner ℂ (genEulerVecW k 1 (k - 1)) (genEulerVecV ζ 1 (k - 1)) *
      ∑ j ∈ Finset.Ico 1 m, (genEulerComplex k j 0 / (j.factorial : ℂ)) *
        (ζ ^ (k - 1) * D j ((k - 1 : ℕ) : ℝ) - ζ ^ n * D j n) +
    inner ℂ (genEulerVecW k 1 (k - 1)) (genEulerVecV ζ 1 (k - 1)) *
      (1 / ((m - 1).factorial : ℂ)) *
        ∫ x in ((k - 1 : ℕ) : ℝ)..n, periodicGenEuler k ζ (m - 1) (k - x) * D m x

/-- Definitional unfolding of `literalMFormulaRHS`. -/
theorem literalMFormulaRHS_def (k : ℕ) (ζ : ℂ) (m n : ℕ) (D : ℕ → ℝ → ℂ) :
    literalMFormulaRHS k ζ m n D =
      genEulerBooleBoundary k n ζ (D 0) +
        inner ℂ (genEulerVecW k 1 (k - 1)) (genEulerVecV ζ 1 (k - 1)) *
          ∑ j ∈ Finset.Ico 1 m, (genEulerComplex k j 0 / (j.factorial : ℂ)) *
            (ζ ^ (k - 1) * D j ((k - 1 : ℕ) : ℝ) - ζ ^ n * D j n) +
        inner ℂ (genEulerVecW k 1 (k - 1)) (genEulerVecV ζ 1 (k - 1)) *
          (1 / ((m - 1).factorial : ℂ)) *
            ∫ x in ((k - 1 : ℕ) : ℝ)..n, periodicGenEuler k ζ (m - 1) (k - x) * D m x := rfl

private lemma sum_Ico_sum_range_eq {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (F : ℕ → ℕ → ℂ) :
    (∑ a ∈ Finset.Ico 1 n, ∑ i ∈ Finset.range d, F a (a + i)) =
      (∑ t ∈ Finset.Ico 1 d, ∑ a ∈ Finset.Ico 1 (t + 1), F a t) +
      (∑ t ∈ Finset.Ico d n, ∑ a ∈ Finset.Ico (t + 1 - d) (t + 1), F a t) +
      (∑ t ∈ Finset.Ico n (n + d - 1), ∑ a ∈ Finset.Ico (t + 1 - d) n, F a t) := by
  have hemb : ∀ a ∈ Finset.Ico 1 n,
      (∑ i ∈ Finset.range d, F a (a + i)) =
        ∑ t ∈ Finset.Ico 1 (n + d - 1), if a ≤ t ∧ t < a + d then F a t else 0 := fun a ha ↦ by
    have ham := Finset.mem_Ico.mp ha
    rw [← Finset.sum_filter, show (Finset.Ico 1 (n + d - 1)).filter (fun t ↦ a ≤ t ∧ t < a + d) =
      Finset.Ico a (a + d) from by ext t; simp only [Finset.mem_filter, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl hemb, Finset.sum_comm,
    ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ n) (by omega : n ≤ n + d - 1),
    ← Finset.sum_Ico_consecutive _ hd1 hdn]
  congr 1
  · congr 1 <;> refine Finset.sum_congr rfl fun t ht ↦ ?_ <;>
      (have := Finset.mem_Ico.mp ht; rw [← Finset.sum_filter]; congr 1; ext a;
        simp only [Finset.mem_filter, Finset.mem_Ico]; omega)
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have := Finset.mem_Ico.mp ht; rw [← Finset.sum_filter]; congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_Ico]; omega

private lemma sum_Ico_pow_eq_zero {k : ℕ} {ζ : ℂ} (hkζ : ζ ^ k = 1) (hζ1 : ζ ≠ 1) (m : ℕ) :
    ∑ a ∈ Finset.Ico m (m + k), ζ ^ a = 0 := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp_rw [pow_add, ← Finset.mul_sum]
  have hgeom : (∑ i ∈ Finset.range k, ζ ^ i) * (ζ - 1) = ζ ^ k - 1 := by
    rw [Finset.sum_mul]; simp_rw [mul_sub, mul_one, ← pow_succ]
    exact Finset.sum_range_sub (fun i ↦ ζ ^ i) k
  rw [hkζ, sub_self] at hgeom
  rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ1), mul_zero]

private lemma sum_Ico_pow_add_eq {k n : ℕ} {ζ : ℂ} (hkζ : ζ ^ k = 1) (hζ1 : ζ ≠ 1)
    (hk : 2 ≤ k) (hn : k ≤ n) (f : ℝ → ℂ) :
    (k : ℂ)⁻¹ * (∑ a ∈ Finset.Ico 1 n, ∑ i ∈ Finset.range k, ζ ^ a * f ((a + i : ℕ) : ℝ)) =
      (1 / (k : ℂ)) *
        (∑ t ∈ Finset.Ico 1 k, f t * ∑ a ∈ Finset.Icc 1 t, ζ ^ a +
          ζ ^ n * ∑ t ∈ Finset.range (k - 1),
            f ((n + t : ℕ) : ℝ) * ∑ a ∈ Finset.Ico (t + 1) k, ζ ^ a) := by
  rw [sum_Ico_sum_range_eq (by omega : 1 ≤ k) hn (fun a t ↦ ζ ^ a * f (t : ℝ))]
  have hmid : (∑ t ∈ Finset.Ico k n, ∑ a ∈ Finset.Ico (t + 1 - k) (t + 1), ζ ^ a * f (t : ℝ)) =
      0 := Finset.sum_eq_zero fun t ht ↦ by
    have := (Finset.mem_Ico.mp ht).1
    rw [← Finset.sum_mul, show Finset.Ico (t + 1 - k) (t + 1) = Finset.Ico (t + 1 - k)
      ((t + 1 - k) + k) by congr 1; omega, sum_Ico_pow_eq_zero hkζ hζ1 _, zero_mul]
  have hleft : (∑ t ∈ Finset.Ico 1 k, ∑ a ∈ Finset.Ico 1 (t + 1), ζ ^ a * f (t : ℝ)) =
      ∑ t ∈ Finset.Ico 1 k, f t * ∑ a ∈ Finset.Icc 1 t, ζ ^ a :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [← Finset.sum_mul, mul_comm, show Finset.Ico 1 (t + 1) = Finset.Icc 1 t by
        ext; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  have hright : (∑ t ∈ Finset.Ico n (n + k - 1),
        ∑ a ∈ Finset.Ico (t + 1 - k) n, ζ ^ a * f (t : ℝ)) =
      ζ ^ n * ∑ t ∈ Finset.range (k - 1),
        f ((n + t : ℕ) : ℝ) * ∑ a ∈ Finset.Ico (t + 1) k, ζ ^ a := by
    rw [Finset.sum_Ico_eq_sum_range, show n + k - 1 - n = k - 1 by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htm := Finset.mem_range.mp ht
    rw [← Finset.sum_mul, mul_comm _ (f ((n + t : ℕ) : ℝ)), mul_left_comm (ζ ^ n)]
    refine congrArg (f ((n + t : ℕ) : ℝ) * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ ↦ a + k - n)
      (fun a ha ↦ by simp only [Finset.mem_Ico] at ha ⊢; omega)
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        simp only [Finset.mem_Ico] at ha₁ ha₂; omega)
      (fun b hb ↦ by
        simp only [Finset.mem_Ico] at hb
        exact ⟨b + n - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun a ha ↦ by
        simp only [Finset.mem_Ico] at ha
        rw [← pow_add, show n + (a + k - n) = a + k by omega, pow_add, hkζ, mul_one])
  rw [hmid, add_zero, hleft, hright, one_div]

private lemma sum_Ico_eq_zeta_mul_inner {k i p q : ℕ} {ζ : ℂ} (hkζ : ζ ^ k = 1)
    (hi : 1 ≤ i) (hik : i ≤ k) (hpq : p ≤ q) (hqp : q - p = k - i) :
    ∑ a ∈ Finset.Ico p q, ζ ^ a * (((i + (q - 1 - a) : ℕ) : ℂ) / k - 1) =
      ζ ^ q * inner ℂ (genEulerVecW k i (k - 1)) (genEulerVecV ζ i (k - 1)) := by
  rw [inner_genEulerVecW_genEulerVecV, Finset.mul_sum, show (k - 1) + 1 - i = k - i by omega]
  refine Finset.sum_bij (fun a ha ↦ ⟨q - 1 - a, by have := Finset.mem_Ico.mp ha; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ ha₁ a₂ ha₂ h ↦ by
      have := Finset.mem_Ico.mp ha₁; have := Finset.mem_Ico.mp ha₂
      simp only [Fin.mk.injEq] at h; omega)
    (fun s _ ↦ by
      have hs : s.1 < k - i := s.2
      exact ⟨q - 1 - s.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp; omega)⟩)
    (fun a ha ↦ by
      have := Finset.mem_Ico.mp ha
      dsimp; rw [mul_left_comm, ← mul_assoc, ← pow_add,
        show (k - 1 - (q - 1 - a)) + q = a + k by omega, pow_add, hkζ, mul_one])

private lemma sum_Ico_kernel_diff_eq {k n : ℕ} {ζ : ℂ} (hkζ : ζ ^ k = 1)
    (hk : 2 ≤ k) (hn : k ≤ n) (f : ℝ → ℂ) :
    (∑ a ∈ Finset.Ico 1 n, ∑ i ∈ Finset.range (k - 1),
        ζ ^ a * (((i + 1 : ℕ) : ℂ) / k - 1) *
          (f ((a + i + 1 : ℕ) : ℝ) - f ((a + i : ℕ) : ℝ))) =
      (∑ i ∈ Finset.Ico 1 (k - 1),
        inner ℂ (genEulerVecW k 1 i) (genEulerVecV ζ 1 i) * (f ((i + 1 : ℕ) : ℝ) - f i)) +
      inner ℂ (genEulerVecW k 1 (k - 1)) (genEulerVecV ζ 1 (k - 1)) *
        (∑ i ∈ Finset.Ico (k - 1) n, ζ ^ (i + 1) * (f ((i + 1 : ℕ) : ℝ) - f i)) +
      ζ ^ n * ∑ i ∈ Finset.Ico 2 k,
        inner ℂ (genEulerVecW k i (k - 1)) (genEulerVecV ζ i (k - 1)) *
          (f ((i + n - 1 : ℕ) : ℝ) - f ((i + n - 2 : ℕ) : ℝ)) := by
  have hrew : (∑ a ∈ Finset.Ico 1 n, ∑ i ∈ Finset.range (k - 1),
      ζ ^ a * (((i + 1 : ℕ) : ℂ) / k - 1) *
        (f ((a + i + 1 : ℕ) : ℝ) - f ((a + i : ℕ) : ℝ))) =
      ∑ a ∈ Finset.Ico 1 n, ∑ i ∈ Finset.range (k - 1),
        (ζ ^ a * (((a + i - a + 1 : ℕ) : ℂ) / k - 1)) *
          (f ((a + i + 1 : ℕ) : ℝ) - f ((a + i : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.add_sub_cancel_left]
  rw [hrew, sum_Ico_sum_range_eq (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n)
    (fun a t ↦ (ζ ^ a * (((t - a + 1 : ℕ) : ℂ) / k - 1)) * (f ((t + 1 : ℕ) : ℝ) - f t))]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htm := Finset.mem_Ico.mp ht
      rw [← Finset.sum_mul, inner_genEulerVecW_genEulerVecV, show t + 1 - 1 = t by omega]
      refine congrArg (· * (f ((t + 1 : ℕ) : ℝ) - f t)) ?_
      refine Finset.sum_bij (fun a ha ↦ ⟨t - a, by have := Finset.mem_Ico.mp ha; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ ha₁ _ ha₂ h ↦ by simp only [Fin.mk.injEq, Finset.mem_Ico] at h ha₁ ha₂; omega)
        (fun s _ ↦ ⟨t - s.1, Finset.mem_Ico.mpr ⟨by omega, by have := s.2; omega⟩,
          Fin.ext (by dsimp; have := s.2; omega)⟩)
        (fun a ha ↦ by
          have := Finset.mem_Ico.mp ha; dsimp
          rw [show t - (t - a) = a by omega, show 1 + (t - a) = t - a + 1 by omega])
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htm := Finset.mem_Ico.mp ht
      rw [← Finset.sum_mul, ← mul_assoc, mul_comm (inner _ _ _),
        ← sum_Ico_eq_zeta_mul_inner (p := t + 1 - (k - 1)) hkζ
          le_rfl (by omega) (by omega) (by omega)]
      simp_rw [show ∀ a, 1 + (t + 1 - 1 - a) = t - a + 1 by intro; omega]
  · rw [show n + (k - 1) - 1 = n + k - 2 by omega, Finset.sum_Ico_eq_sum_range,
      show n + k - 2 - n = k - 2 by omega, Finset.mul_sum]
    have hshift : (∑ i ∈ Finset.Ico 2 k, ζ ^ n *
        (inner ℂ (genEulerVecW k i (k - 1)) (genEulerVecV ζ i (k - 1)) *
          (f ((i + n - 1 : ℕ) : ℝ) - f ((i + n - 2 : ℕ) : ℝ)))) =
        ∑ r ∈ Finset.range (k - 2),
          (ζ ^ n * inner ℂ (genEulerVecW k (r + 2) (k - 1)) (genEulerVecV ζ (r + 2) (k - 1))) *
            (f ((n + r + 1 : ℕ) : ℝ) - f ((n + r : ℕ) : ℝ)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have := Finset.mem_range.mp hr
      rw [add_comm 2 r, show r + 2 + n - 1 = n + r + 1 by omega,
        show r + 2 + n - 2 = n + r by omega, mul_assoc]
    rw [hshift]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm := Finset.mem_range.mp hr
    rw [← Finset.sum_mul, ← sum_Ico_eq_zeta_mul_inner (k := k) (i := r + 2)
      (p := n + r + 1 - (k - 1)) (q := n) hkζ (by omega) (by omega) (by omega) (by omega)]
    congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
    have := Finset.mem_Ico.mp ha
    rw [show r + 2 + (n - 1 - a) = n + r - a + 1 by omega]

private lemma sum_Ico_integral_unit_intervals {g : ℝ → ℂ} {p q : ℕ} (hpq : p ≤ q)
    (hunit : ∀ i ∈ Finset.Ico p q,
      IntervalIntegrable g MeasureTheory.volume (i : ℝ) ((i + 1 : ℕ) : ℝ)) :
    (∑ i ∈ Finset.Ico p q, ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), g x) =
      ∫ x in (p : ℝ)..(q : ℝ), g x := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun r : ℕ ↦ (p : ℝ) + r) (n := q - p) (f := g) (μ := MeasureTheory.volume)
    fun r hr ↦ by
      have hmem : p + r ∈ Finset.Ico p q := Finset.mem_Ico.mpr ⟨Nat.le_add_right p r, by omega⟩
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hunit (p + r) hmem
  have hpq' : (p : ℝ) + ((q - p : ℕ) : ℝ) = q := by exact_mod_cast Nat.add_sub_cancel' hpq
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, Nat.cast_zero, add_zero, hpq'] using h

private lemma intervalIntegrable_periodicGenEuler_mul {k : ℕ} {ζ : ℂ} (hkζ : ζ ^ k = 1)
    (hζ : ζ ≠ 0) (r : ℕ) {p q : ℕ} (hpq : p ≤ q) {h : ℝ → ℂ}
    (hh : IntervalIntegrable h MeasureTheory.volume (p : ℝ) (q : ℝ)) :
    IntervalIntegrable (fun x ↦ periodicGenEuler k ζ r (k - x) * h x)
      MeasureTheory.volume (p : ℝ) (q : ℝ) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hpq; clear hpq
  induction N with
  | zero => simp
  | succ m ih =>
    have hle : ((p + m : ℕ) : ℝ) ≤ ((p + (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p + m ≤ p + (m + 1))
    have hsub_l := nat_uIcc_subset le_rfl (Nat.le_add_right p m)
      (Nat.add_le_add_left (by omega : m ≤ m + 1) p)
    have hsub_r := nat_uIcc_subset (Nat.le_add_right p m) (by omega : p + m ≤ p + (m + 1)) le_rfl
    let g : ℝ → ℂ := fun x ↦
      ζ ^ (((p + m : ℕ) : ℤ) + 1) * genEulerComplex k r ((((p + m : ℕ) : ℝ) + 1 - x : ℝ) : ℂ)
    have hcont : ContinuousOn g (Set.uIcc ((p + m : ℕ) : ℝ) ((p + (m + 1) : ℕ) : ℝ)) :=
      (continuous_const.mul ((continuous_genEulerComplex k r).comp
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).continuousOn
    refine (ih (hh.mono_set hsub_l)).trans
      (((hh.mono_set hsub_r).continuousOn_mul hcont).congr_ae ?_)
    rw [Set.uIoc_of_le hle, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with x hx
    have hx' : x ∈ Set.Ioo (((p + m : ℕ) : ℤ) : ℝ) ((((p + m : ℕ) : ℤ) : ℝ) + 1) := by
      push_cast at hx ⊢; exact ⟨hx.1, by linarith [hx.2]⟩
    dsimp only [g]; rw [periodicGenEuler_k_sub_eq_of_mem_Ioo k hkζ hζ r hx']; push_cast; rfl

private lemma unit_ibp_periodicGenEuler {k : ℕ} (hk : 2 ≤ k) {ζ : ℂ} (hkζ : ζ ^ k = 1)
    (hζ : ζ ≠ 0) (j : ℕ) (hj : 1 ≤ j) (i : ℕ) {v v' : ℝ → ℂ}
    (hv : ∀ x ∈ Set.Icc (i : ℝ) ((i + 1 : ℕ) : ℝ), HasDerivAt v (v' x) x)
    (hv' : IntervalIntegrable v' MeasureTheory.volume (i : ℝ) ((i + 1 : ℕ) : ℝ)) :
    (1 / ((j - 1).factorial : ℂ)) *
        ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), periodicGenEuler k ζ (j - 1) (k - x) * v x =
      (1 / (j.factorial : ℂ)) *
          (ζ ^ (i + 1) * genEulerComplex k j 1 * v i -
            ζ ^ (i + 1) * genEulerComplex k j 0 * v ((i + 1 : ℕ) : ℝ)) +
        (1 / (j.factorial : ℂ)) *
          ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), periodicGenEuler k ζ j (k - x) * v' x := by
  have hle : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
  let u : ℝ → ℂ := fun x ↦
    -(1 / (j : ℂ)) * ζ ^ (i + 1) * genEulerComplex k j ((((i : ℝ) + 1 - x : ℝ) : ℂ))
  let u' : ℝ → ℂ := fun x ↦
    ζ ^ (i + 1) * genEulerComplex k (j - 1) ((((i : ℝ) + 1 - x : ℝ) : ℂ))
  have hu_cont : ContinuousOn u (Set.uIcc (i : ℝ) ((i + 1 : ℕ) : ℝ)) :=
    (continuous_const.mul ((continuous_genEulerComplex k j).comp
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).continuousOn
  have hv_cont : ContinuousOn v (Set.uIcc (i : ℝ) ((i + 1 : ℕ) : ℝ)) :=
    Set.uIcc_of_le hle ▸ fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hu'_cont : Continuous u' := continuous_const.mul ((continuous_genEulerComplex k (j - 1)).comp
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))
  have hu_deriv : ∀ x ∈ Set.Ioo (min (i : ℝ) ((i + 1 : ℕ) : ℝ))
      (max (i : ℝ) ((i + 1 : ℕ) : ℝ)), HasDerivAt u (u' x) x := fun x _ ↦ by
    have hpoly := hasDerivAt_genEulerComplex_succ (by omega : 1 ≤ k) (j - 1)
      (((i : ℝ) + 1 - x : ℝ) : ℂ)
    rw [Nat.sub_add_cancel hj] at hpoly
    have hcomp := (hpoly.comp_ofReal.scomp x
      ((hasDerivAt_const x ((i : ℝ) + 1)).sub (hasDerivAt_id x))).const_mul
      (-(1 / (j : ℂ)) * ζ ^ (i + 1))
    convert hcomp using 1
    · rfl
    · have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((j - 1 : ℕ) : ℂ) + 1 = (j : ℂ) := by exact_mod_cast Nat.sub_add_cancel hj
      rw [hcast]; simp only [zero_sub, neg_smul, one_smul, neg_mul]
      field_simp [hj0]; ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu_cont hv_cont
    hu_deriv
    (fun x hx ↦ hv x (Set.mem_Icc_of_Ioo (by rwa [min_eq_left hle, max_eq_right hle] at hx)))
    (hu'_cont.intervalIntegrable _ _) hv'
  have hlhs : ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), periodicGenEuler k ζ (j - 1) (k - x) * v x =
      ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), u' x * v x :=
    intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ by
      have hx' : x ∈ Set.Ioo ((i : ℤ) : ℝ) (((i : ℤ) : ℝ) + 1) := by push_cast at hx ⊢; exact hx
      rw [periodicGenEuler_k_sub_eq_of_mem_Ioo k hkζ hζ (j - 1) hx']
      dsimp only [u']; push_cast; rfl
  have hrhs : ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), u x * v' x = -(1 / (j : ℂ)) *
      ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), periodicGenEuler k ζ j (k - x) * v' x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ ?_
    have hx' : x ∈ Set.Ioo ((i : ℤ) : ℝ) (((i : ℤ) : ℝ) + 1) := by push_cast at hx ⊢; exact hx
    rw [periodicGenEuler_k_sub_eq_of_mem_Ioo k hkζ hζ j hx']; dsimp only [u]
    rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      show ((i : ℤ) + 1 - x : ℝ) = (i : ℝ) + 1 - x by push_cast; ring]
    ring
  have heq : ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), u' x * v x =
      u ((i + 1 : ℕ) : ℝ) * v ((i + 1 : ℕ) : ℝ) - u i * v i -
        ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), u x * v' x := by linear_combination hibp
  have hjfac : (1 / ((j - 1).factorial : ℂ)) * (1 / (j : ℂ)) = 1 / (j.factorial : ℂ) := by
    conv_rhs => rw [← Nat.sub_add_cancel hj, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    rw [show ((j - 1 : ℕ) : ℂ) + 1 = (j : ℂ) by exact_mod_cast Nat.sub_add_cancel hj]; ring
  rw [hlhs, heq, hrhs]; dsimp only [u]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, sub_self, Complex.ofReal_zero,
    Complex.ofReal_one]
  calc (1 / ((j - 1).factorial : ℂ)) * ((-(1 / (j : ℂ)) * ζ ^ (i + 1) * genEulerComplex k j 0 *
          v ((i : ℝ) + 1)) - (-(1 / (j : ℂ)) * ζ ^ (i + 1) * genEulerComplex k j 1 * v i) -
          -(1 / (j : ℂ)) * ∫ x in (i : ℝ)..((i : ℝ) + 1), periodicGenEuler k ζ j (k - x) * v' x)
    _ = ((1 / ((j - 1).factorial : ℂ)) * (1 / (j : ℂ))) *
          (ζ ^ (i + 1) * genEulerComplex k j 1 * v i -
            ζ ^ (i + 1) * genEulerComplex k j 0 * v ((i : ℝ) + 1) +
            ∫ x in (i : ℝ)..((i : ℝ) + 1), periodicGenEuler k ζ j (k - x) * v' x) := by ring
    _ = _ := by rw [hjfac]; ring

private lemma ibp_periodicGenEuler {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) {ζ : ℂ} (hkζ : ζ ^ k = 1)
    (j : ℕ) (hj : 1 ≤ j) {v v' : ℝ → ℂ}
    (hv : ∀ x ∈ Set.Icc ((k - 1 : ℕ) : ℝ) n, HasDerivAt v (v' x) x)
    (hv' : IntervalIntegrable v' MeasureTheory.volume ((k - 1 : ℕ) : ℝ) n) :
    (1 / ((j - 1).factorial : ℂ)) *
        ∫ x in ((k - 1 : ℕ) : ℝ)..n, periodicGenEuler k ζ (j - 1) (k - x) * v x =
      (1 / (j.factorial : ℂ)) *
          (genEulerComplex k j 1 * v ((k - 1 : ℕ) : ℝ) -
            ζ ^ n * genEulerComplex k j 0 * v n +
            (ζ * genEulerComplex k j 1 - genEulerComplex k j 0) *
              ∑ i ∈ Finset.Ico k n, ζ ^ i * v i) +
        (1 / (j.factorial : ℂ)) *
          ∫ x in ((k - 1 : ℕ) : ℝ)..n, periodicGenEuler k ζ j (k - x) * v' x := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h, zero_pow (by omega)] at hkζ; exact zero_ne_one hkζ
  have hv_int : IntervalIntegrable v MeasureTheory.volume ((k - 1 : ℕ) : ℝ) n :=
    ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast (by omega : k - 1 ≤ n))
      fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hsub_uIcc : ∀ i ∈ Finset.Ico (k - 1) n,
      Set.uIcc (i : ℝ) ((i + 1 : ℕ) : ℝ) ⊆ Set.uIcc ((k - 1 : ℕ) : ℝ) n := fun i hi ↦
    nat_uIcc_subset (Finset.mem_Ico.mp hi).1 (Nat.le_succ i) (Finset.mem_Ico.mp hi).2
  have hL : (∫ x in ((k - 1 : ℕ) : ℝ)..n, periodicGenEuler k ζ (j - 1) (k - x) * v x) =
      ∑ i ∈ Finset.Ico (k - 1) n,
        ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), periodicGenEuler k ζ (j - 1) (k - x) * v x :=
    (sum_Ico_integral_unit_intervals (by omega : k - 1 ≤ n) fun i hi ↦
      intervalIntegrable_periodicGenEuler_mul hkζ hζ0 (j - 1) (Nat.le_succ i)
        (hv_int.mono_set (hsub_uIcc i hi))).symm
  have hR : (∫ x in ((k - 1 : ℕ) : ℝ)..n, periodicGenEuler k ζ j (k - x) * v' x) =
      ∑ i ∈ Finset.Ico (k - 1) n,
        ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), periodicGenEuler k ζ j (k - x) * v' x :=
    (sum_Ico_integral_unit_intervals (by omega : k - 1 ≤ n) fun i hi ↦
      intervalIntegrable_periodicGenEuler_mul hkζ hζ0 j (Nat.le_succ i)
        (hv'.mono_set (hsub_uIcc i hi))).symm
  rw [hL, Finset.mul_sum]
  have hunit : ∀ i ∈ Finset.Ico (k - 1) n,
      (1 / ((j - 1).factorial : ℂ)) *
          ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), periodicGenEuler k ζ (j - 1) (k - x) * v x =
        (1 / (j.factorial : ℂ)) *
            (ζ ^ (i + 1) * genEulerComplex k j 1 * v i -
              ζ ^ (i + 1) * genEulerComplex k j 0 * v ((i + 1 : ℕ) : ℝ)) +
          (1 / (j.factorial : ℂ)) * ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ),
            periodicGenEuler k ζ j (k - x) * v' x := fun i hi ↦ by
    have hsub := hsub_uIcc i hi
    rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ i),
      Set.uIcc_of_le (by exact_mod_cast (by omega : k - 1 ≤ n))] at hsub
    exact unit_ibp_periodicGenEuler hk hkζ hζ0 j hj i (fun x hx ↦ hv x (hsub hx))
      (hv'.mono_set (hsub_uIcc i hi))
  rw [Finset.sum_congr rfl hunit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hR]
  congr 1; congr 1; rw [Finset.sum_sub_distrib]
  have hsplit1 : Finset.Ico (k - 1) n = insert (k - 1) (Finset.Ico k n) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h1 : (∑ i ∈ Finset.Ico (k - 1) n, ζ ^ (i + 1) * genEulerComplex k j 1 * v i) =
      genEulerComplex k j 1 * v ((k - 1 : ℕ) : ℝ) +
        (ζ * genEulerComplex k j 1) * ∑ i ∈ Finset.Ico k n, ζ ^ i * v i := by
    rw [hsplit1, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
      show k - 1 + 1 = k by omega, hkζ, one_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
  have h2 : (∑ i ∈ Finset.Ico (k - 1) n,
        ζ ^ (i + 1) * genEulerComplex k j 0 * v ((i + 1 : ℕ) : ℝ)) =
      ζ ^ n * genEulerComplex k j 0 * v n +
        genEulerComplex k j 0 * ∑ i ∈ Finset.Ico k n, ζ ^ i * v i := by
    have hsub := Finset.sum_Ico_add'
      (fun s : ℕ ↦ ζ ^ s * genEulerComplex k j 0 * v (s : ℝ)) (k - 1) n (c := 1)
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hsub
    rw [hsub, Finset.sum_Ico_succ_top hn, Finset.mul_sum, add_comm]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]; ring

/-- Repaired all-orders Generalised Euler–Boole summation formula with explicit interior integer
jump corrections: for $k \ge 2$, $\zeta^k = 1$, $\zeta \ne 1$, $m \ge 1$, $n \ge k$, and a
derivative chain $D : \mathbb{N} \to \mathbb{R} \to \mathbb{C}$ with $D_0' = D_1$ on
$[1, n + k - 2]$, $D_1$ integrable on $[1, n + k - 2]$, $D_r' = D_{r+1}$ on $[k - 1, n]$ for
$1 \le r < m$, and $D_m$ integrable on $[k - 1, n]$. -/
theorem generalisedEulerBoole_repaired {k m n : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : k ≤ n)
    {ζ : ℂ} (hζk : ζ ^ k = 1) (hζ1 : ζ ≠ 1) {D : ℕ → ℝ → ℂ}
    (hD0 : ∀ x ∈ Set.Icc (1 : ℝ) ((n + k - 2 : ℕ) : ℝ), HasDerivAt (D 0) (D 1 x) x)
    (hD1 : IntervalIntegrable (D 1) MeasureTheory.volume 1 ((n + k - 2 : ℕ) : ℝ))
    (hDr : ∀ r, 1 ≤ r → r < m →
      ∀ x ∈ Set.Icc ((k - 1 : ℕ) : ℝ) n, HasDerivAt (D r) (D (r + 1) x) x)
    (hDm : IntervalIntegrable (D m) MeasureTheory.volume ((k - 1 : ℕ) : ℝ) n) :
    ∑ a ∈ Finset.Ico 1 n, ζ ^ a * D 0 a =
      genEulerBooleBoundary k n ζ (D 0) +
        inner ℂ (genEulerVecW k 1 (k - 1)) (genEulerVecV ζ 1 (k - 1)) *
          (∑ j ∈ Finset.Ico 1 m, (1 / (j.factorial : ℂ)) *
            (genEulerComplex k j 1 * D j ((k - 1 : ℕ) : ℝ) -
              ζ ^ n * genEulerComplex k j 0 * D j n +
              (ζ * genEulerComplex k j 1 - genEulerComplex k j 0) *
                ∑ i ∈ Finset.Ico k n, ζ ^ i * D j i)) +
        inner ℂ (genEulerVecW k 1 (k - 1)) (genEulerVecV ζ 1 (k - 1)) *
          (1 / ((m - 1).factorial : ℂ)) *
          ∫ x in ((k - 1 : ℕ) : ℝ)..n, periodicGenEuler k ζ (m - 1) (k - x) * D m x := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h, zero_pow (by omega)] at hζk; exact zero_ne_one hζk
  have hbase : ∑ a ∈ Finset.Ico 1 n, ζ ^ a * D 0 a =
      genEulerBooleBoundary k n ζ (D 0) +
        inner ℂ (genEulerVecW k 1 (k - 1)) (genEulerVecV ζ 1 (k - 1)) *
          ∫ x in ((k - 1 : ℕ) : ℝ)..n, periodicGenEuler k ζ 0 (k - x) * D 1 x := by
    have hstrodt : ∀ a ∈ Finset.Ico 1 n,
        ζ ^ a * D 0 a =
          (k : ℂ)⁻¹ * (∑ i ∈ Finset.range k, ζ ^ a * D 0 ((a + i : ℕ) : ℝ)) +
          ∑ i ∈ Finset.range (k - 1),
            ζ ^ a * (((i + 1 : ℕ) : ℂ) / k - 1) *
              (D 0 ((a + i + 1 : ℕ) : ℝ) - D 0 ((a + i : ℕ) : ℝ)) := fun a ha ↦ by
      have ham := Finset.mem_Ico.mp ha
      have hsub : Set.Icc (a : ℝ) ((a : ℝ) + ((k - 1 : ℕ) : ℝ)) ⊆
          Set.Icc (1 : ℝ) ((n + k - 2 : ℕ) : ℝ) :=
        Set.Icc_subset_Icc (by exact_mod_cast ham.1)
          (by exact_mod_cast (by omega : a + (k - 1) ≤ n + k - 2))
      have hsub_u : Set.uIcc (a : ℝ) ((a : ℝ) + ((k - 1 : ℕ) : ℝ)) ⊆
          Set.uIcc (1 : ℝ) ((n + k - 2 : ℕ) : ℝ) := by
        rw [Set.uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) (k - 1))),
          Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ n + k - 2))]
        exact hsub
      have hs := eq_strodtOp_add_integral_strodtKernel (by omega : 1 ≤ k)
        (fun x hx ↦ hD0 x (hsub hx)) (hD1.mono_set hsub_u)
      rw [integral_strodtKernel_eq_sum (fun x hx ↦ hD0 x (hsub hx)) (hD1.mono_set hsub_u),
        strodtOp_def] at hs
      have hs' := congrArg (ζ ^ a * ·) hs
      rw [mul_add, Finset.mul_sum (a := ζ ^ a), mul_left_comm (ζ ^ a) (k : ℂ)⁻¹,
        Finset.mul_sum (a := ζ ^ a)] at hs'
      simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, add_assoc] using hs'
    have hD1' : IntervalIntegrable (D 1) MeasureTheory.volume ((1 : ℕ) : ℝ)
        ((n + k - 2 : ℕ) : ℝ) := by simpa only [Nat.cast_one] using hD1
    have hD1_kn : IntervalIntegrable (D 1) MeasureTheory.volume ((k - 1 : ℕ) : ℝ) n :=
      hD1'.mono_set
        (nat_uIcc_subset (a := 1) (b := n + k - 2) (c := k - 1) (d := n)
          (by omega) (by omega) (by omega))
    have hint_mid : (∑ i ∈ Finset.Ico (k - 1) n,
          ζ ^ (i + 1) * (D 0 ((i + 1 : ℕ) : ℝ) - D 0 i)) =
        ∫ x in ((k - 1 : ℕ) : ℝ)..n, periodicGenEuler k ζ 0 (k - x) * D 1 x := by
      have hterm : ∀ i ∈ Finset.Ico (k - 1) n,
          ζ ^ (i + 1) * (D 0 ((i + 1 : ℕ) : ℝ) - D 0 i) = ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ),
            periodicGenEuler k ζ 0 (k - x) * D 1 x := fun i hi ↦ by
        have him := Finset.mem_Ico.mp hi
        have hle : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
        have hsub_u := nat_uIcc_subset (a := 1) (b := n + k - 2) (c := i) (d := i + 1)
          (by omega) (Nat.le_succ i) (by omega)
        have hsub : Set.Icc (i : ℝ) ((i + 1 : ℕ) : ℝ) ⊆ Set.Icc (1 : ℝ) ((n + k - 2 : ℕ) : ℝ) :=
          Set.Icc_subset_Icc (by exact_mod_cast (by omega : 1 ≤ i))
            (by exact_mod_cast (by omega : i + 1 ≤ n + k - 2))
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx ↦ hD0 x (hsub (Set.uIcc_of_le hle ▸ hx)))
          (hD1'.mono_set hsub_u),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ ?_
        have hx' : x ∈ Set.Ioo ((i : ℤ) : ℝ) (((i : ℤ) : ℝ) + 1) := by push_cast at hx ⊢; exact hx
        rw [periodicGenEuler_k_sub_eq_of_mem_Ioo k hζk hζ0 0 hx',
          genEulerComplex_zero (by omega), mul_one]; rfl
      rw [Finset.sum_congr rfl hterm]
      exact sum_Ico_integral_unit_intervals (by omega : k - 1 ≤ n) fun i hi ↦
        intervalIntegrable_periodicGenEuler_mul hζk hζ0 0 (Nat.le_succ i)
          (hD1_kn.mono_set (nat_uIcc_subset (Finset.mem_Ico.mp hi).1 (Nat.le_succ i)
            (Finset.mem_Ico.mp hi).2))
    rw [Finset.sum_congr rfl hstrodt, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Ico_pow_add_eq hζk hζ1 hk hn (D 0), sum_Ico_kernel_diff_eq hζk hk hn (D 0),
      genEulerBooleBoundary_def, hint_mid]
    ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction d with
  | zero => simpa [Nat.zero_add] using hbase
  | succ r ih =>
    have hprev := ih (Nat.le_add_left 1 r)
      (fun s hs1 hsr x hx ↦ hDr s hs1 (by omega) x hx)
      (ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast (by omega : k - 1 ≤ n))
        fun x hx ↦ (hDr (r + 1) (by omega) (by omega) x hx).continuousAt.continuousWithinAt)
    have hibp := ibp_periodicGenEuler hk hn hζk (r + 1) (by omega)
      (hDr (r + 1) (by omega) (by omega)) hDm
    have hIco : Finset.Ico 1 (r + 1 + 1) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hprev, hIco, Finset.sum_insert (by simp), show r + 1 + 1 - 1 = r + 1 by omega]
    rw [show r + 1 - 1 = r by omega] at hibp ⊢
    linear_combination inner ℂ (genEulerVecW k 1 (k - 1)) (genEulerVecV ζ 1 (k - 1)) * hibp

/-- First-order ($m = 1$) Generalised Euler–Boole summation formula for $k \ge 2$, $\zeta^k = 1$,
$\zeta \ne 1$, and $n \ge k$. -/
theorem generalisedEulerBoole_first_order {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    {ζ : ℂ} (hζk : ζ ^ k = 1) (hζ1 : ζ ≠ 1) {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Icc (1 : ℝ) ((n + k - 2 : ℕ) : ℝ), HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc (1 : ℝ) ((n + k - 2 : ℕ) : ℝ))) :
    ∑ a ∈ Finset.Ico 1 n, ζ ^ a * f a =
      genEulerBooleBoundary k n ζ f +
        inner ℂ (genEulerVecW k 1 (k - 1)) (genEulerVecV ζ 1 (k - 1)) *
          ∫ x in ((k - 1 : ℕ) : ℝ)..n, periodicGenEuler k ζ 0 (k - x) * f' x := by
  have h1 : (1 : ℝ) ≤ ((n + k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + k - 2)
  have hkn : ((k - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : k - 1 ≤ n)
  have hsub : Set.Icc ((k - 1 : ℕ) : ℝ) n ⊆ Set.Icc (1 : ℝ) ((n + k - 2 : ℕ) : ℝ) :=
    Set.Icc_subset_Icc (by exact_mod_cast (by omega : 1 ≤ k - 1))
      (by exact_mod_cast (by omega : n ≤ n + k - 2))
  simpa using generalisedEulerBoole_repaired hk le_rfl hn hζk hζ1
    (D := fun r ↦ if r = 0 then f else f') hf (hf'.intervalIntegrable_of_Icc h1)
    (fun r hr1 hrm ↦ by omega) ((hf'.mono hsub).intervalIntegrable_of_Icc hkn)

/-- Classical Euler–Boole summation formula ($k = 2$, $\zeta = -1$) for any $m \ge 1$, $n \ge 2$.
-/
theorem eulerBoole_classical {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) {D : ℕ → ℝ → ℂ}
    (hD : ∀ r < m, ∀ x ∈ Set.Icc (1 : ℝ) n, HasDerivAt (D r) (D (r + 1) x) x)
    (hDm : IntervalIntegrable (D m) MeasureTheory.volume 1 n) :
    ∑ i ∈ Finset.Ico 1 n, (-1 : ℂ) ^ i * D 0 i =
      (1 / 2 : ℂ) * ∑ j ∈ Finset.range m,
        (Polynomial.aeval (0 : ℂ) (Polynomial.euler j) / (j.factorial : ℂ)) *
          (-D j 1 - (-1 : ℂ) ^ n * D j n) +
      (1 / (2 * ((m - 1).factorial : ℂ))) *
        ∫ t in (1 : ℝ)..n, D m t * periodicGenEuler 2 (-1) (m - 1) (-t) := by
  have hD1 : IntervalIntegrable (D 1) MeasureTheory.volume 1 ((n + 2 - 2 : ℕ) : ℝ) := by
    rw [show n + 2 - 2 = n by omega]
    by_cases hm1 : m = 1
    · subst hm1; exact hDm
    · exact ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast (by omega : 1 ≤ n))
        fun x hx ↦ (hD 1 (by omega) x hx).continuousAt.continuousWithinAt
  have h := generalisedEulerBoole_repaired (k := 2) (m := m) (n := n) (ζ := (-1 : ℂ)) le_rfl hm hn
    (by norm_num) (by norm_num) (by simpa [show n + 2 - 2 = n by omega] using hD 0 hm)
    hD1 (fun r _ hr ↦ by simpa using hD r hr) (by simpa using hDm)
  have hinner : inner ℂ (genEulerVecW 2 1 (2 - 1)) (genEulerVecV (-1) 1 (2 - 1)) = (1 / 2 : ℂ) := by
    rw [inner_genEulerVecW_genEulerVecV, Fin.sum_univ_one]
    simp only [Nat.reduceSub, Fin.val_zero, tsub_zero, pow_one, add_zero, Nat.cast_one,
      Nat.cast_ofNat]
    norm_num
  have hbound : genEulerBooleBoundary 2 n (-1) (D 0) =
      (1 / 2 : ℂ) *
        ((Polynomial.aeval (0 : ℂ) (Polynomial.euler 0) / ((0 : ℕ).factorial : ℂ)) *
          (-D 0 1 - (-1 : ℂ) ^ n * D 0 n)) := by
    rw [genEulerBooleBoundary_def]
    simp only [Nat.reduceSub, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero,
      Finset.range_one, Finset.sum_singleton, Nat.cast_ofNat, Polynomial.euler_zero,
      map_one, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      show Finset.Ico 1 2 = {1} by decide, show Finset.Icc 1 1 = {1} by decide]
    ring
  have hsum : (∑ j ∈ Finset.Ico 1 m, (1 / (j.factorial : ℂ)) *
        (genEulerComplex 2 j 1 * D j ((2 - 1 : ℕ) : ℝ) -
          (-1 : ℂ) ^ n * genEulerComplex 2 j 0 * D j n +
          ((-1 : ℂ) * genEulerComplex 2 j 1 - genEulerComplex 2 j 0) *
            ∑ i ∈ Finset.Ico 2 n, (-1 : ℂ) ^ i * D j i)) =
      ∑ j ∈ Finset.Ico 1 m,
        (Polynomial.aeval (0 : ℂ) (Polynomial.euler j) / (j.factorial : ℂ)) *
          (-D j 1 - (-1 : ℂ) ^ n * D j n) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hdiff := Polynomial.aeval_euler_add_one_add j (0 : ℂ)
    rw [zero_add, zero_pow (by omega), mul_zero] at hdiff
    rw [genEulerComplex_two_eq_aeval_euler, genEulerComplex_two_eq_aeval_euler,
      eq_neg_of_add_eq_zero_left hdiff]
    simp only [Nat.reduceSub, Nat.cast_one, mul_neg]; ring
  have hint : ∫ x in ((2 - 1 : ℕ) : ℝ)..n,
        periodicGenEuler 2 (-1) (m - 1) ((2 : ℕ) - x) * D m x =
      ∫ t in (1 : ℝ)..n, D m t * periodicGenEuler 2 (-1) (m - 1) (-t) := by
    rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hper := periodicGenEuler_add_intCast 2 (by norm_num : (-1 : ℂ) ≠ 0) (m - 1) (-x) 2
    rw [show (-x + ((2 : ℤ) : ℝ)) = ((2 : ℕ) : ℝ) - x by push_cast; ring,
      show (-1 : ℂ) ^ (-(2 : ℤ)) = 1 by norm_num, one_mul] at hper
    rw [hper, mul_comm]
  rw [h, hinner, hbound, hsum, hint, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  ring

/-- Explicit counterexample showing that the unadjusted higher-order Euler–Boole formula
`literalMFormulaRHS` fails for $k = 3$, $\zeta = e^{2\pi i / 3}$, $m = 2$, $n = 4$, and
$f(x) = x^2$. -/
theorem generalisedEulerBoole_literal_counterexample :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let f : ℝ → ℂ := fun x ↦ (x : ℂ) ^ 2
    IsPrimitiveRoot ζ 3 ∧ ContDiff ℝ 2 f ∧
      ∑ a ∈ Finset.Ico (1 : ℕ) 4, ζ ^ a * f a ≠
        literalMFormulaRHS 3 ζ 2 4 (fun j ↦ iteratedDeriv j f) := by
  intro ζ f
  have hprim : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hcont : ContDiff ℝ 2 f := Complex.ofRealCLM.contDiff.pow 2
  refine ⟨hprim, hcont, ?_⟩
  have hζ3 : ζ ^ 3 = 1 := hprim.pow_eq_one
  have hζ1 : ζ ≠ 1 := hprim.ne_one (by decide)
  have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h, zero_pow (by decide)] at hζ3; exact zero_ne_one hζ3
  have hd0 : ∀ x : ℝ, HasDerivAt f (2 * (x : ℂ)) x := fun x ↦ by
    have h := ((hasDerivAt_id x).pow 2).ofReal_comp
    convert h using 1
    · ext y; simp [f]
    · simp [mul_comm]
  have hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 2 * (y : ℂ)) 2 x := fun x ↦ by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 : ℂ)
  have hid0 : iteratedDeriv 0 f = f := by ext x; simp
  have hid1 : iteratedDeriv 1 f = fun x : ℝ ↦ 2 * (x : ℂ) := by
    ext x; rw [iteratedDeriv_one, (hd0 x).deriv]
  have hid2 : iteratedDeriv 2 f = fun _ : ℝ ↦ (2 : ℂ) := by
    ext x; rw [iteratedDeriv_succ, hid1, (hd1 x).deriv]
  have hrep := generalisedEulerBoole_repaired (k := 3) (m := 2) (n := 4)
    (by decide) (by decide) (by decide) hζ3 hζ1 (D := fun j ↦ iteratedDeriv j f)
    (fun x _ ↦ by rw [hid0, hid1]; exact hd0 x)
    (by rw [hid1]; exact (continuous_const.mul Complex.continuous_ofReal).intervalIntegrable _ _)
    (fun r hr1 hr2 x _ ↦ by
      obtain rfl : r = 1 := (by omega)
      rw [hid1, hid2]; exact hd1 x)
    (by rw [hid2]; exact intervalIntegrable_const)
  rw [hid0] at hrep
  intro heq
  have hdiff := congrArg (· - (genEulerBooleBoundary 3 4 ζ f +
    inner ℂ (genEulerVecW 3 1 (3 - 1)) (genEulerVecV ζ 1 (3 - 1)) *
      (1 / ((2 - 1).factorial : ℂ)) *
      ∫ x in ((3 - 1 : ℕ) : ℝ)..4, periodicGenEuler 3 ζ (2 - 1) (3 - x) *
        iteratedDeriv 2 f x)) (hrep.symm.trans heq)
  rw [literalMFormulaRHS_def, hid0] at hdiff
  have hcancel :
      inner ℂ (genEulerVecW 3 1 2) (genEulerVecV ζ 1 2) *
          (genEulerComplex 3 1 1 * iteratedDeriv 1 f 2 -
            ζ ^ 4 * genEulerComplex 3 1 0 * iteratedDeriv 1 f 4 +
            (ζ * genEulerComplex 3 1 1 - genEulerComplex 3 1 0) * (ζ ^ 3 * iteratedDeriv 1 f 3)) =
        inner ℂ (genEulerVecW 3 1 2) (genEulerVecV ζ 1 2) *
          (genEulerComplex 3 1 0 *
            (ζ ^ 2 * iteratedDeriv 1 f 2 - ζ ^ 4 * iteratedDeriv 1 f 4)) := by
    simp only [Nat.reduceSub, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
      Nat.factorial_one, Nat.cast_one, div_one, one_mul, Nat.cast_ofNat,
      show Finset.Ico 3 4 = {3} by decide] at hdiff
    linear_combination hdiff
  rw [genEulerComplex_one (by decide), genEulerComplex_one (by decide), hid1] at hcancel
  have hinner : inner ℂ (genEulerVecW 3 1 2) (genEulerVecV ζ 1 2) =
      -((2 * ζ ^ 2 + ζ) / 3) := by
    rw [inner_genEulerVecW_genEulerVecV, Fin.sum_univ_two]
    simp only [Fin.val_zero, tsub_zero, add_zero, Nat.cast_one, Nat.cast_ofNat, Fin.val_one,
      Nat.reduceSub, pow_one]
    ring
  rw [hinner] at hcancel
  have hprod : (2 * ζ ^ 2 + ζ) * (6 * ζ ^ 3 + 4 * ζ ^ 2) = 0 := by
    simp only [Nat.cast_ofNat, Complex.ofReal_ofNat] at hcancel
    linear_combination -3 * hcancel
  rcases mul_eq_zero.mp hprod with hA | hB
  · have h21 : 2 * ζ = -1 := by
      have hz : ζ * (2 * ζ + 1) = 0 := by linear_combination hA
      linear_combination (mul_eq_zero.mp hz).resolve_left hζ0
    have hpow : (2 * ζ) ^ 3 = -1 := by rw [h21]; norm_num
    have h8 : (2 * ζ) ^ 3 = 8 := by rw [mul_pow, hζ3, mul_one]; norm_num
    rw [h8] at hpow; norm_num at hpow
  · have h2z : 2 * ζ ^ 2 = -3 := by linear_combination 1 / 2 * hB - 3 * hζ3
    have hpow : (2 * ζ ^ 2) ^ 3 = -27 := by rw [h2z]; norm_num
    have h8 : (2 * ζ ^ 2) ^ 3 = 8 := by
      rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hζ3]; norm_num
    rw [h8] at hpow; norm_num at hpow

end Papers.arxiv_2511_00889
