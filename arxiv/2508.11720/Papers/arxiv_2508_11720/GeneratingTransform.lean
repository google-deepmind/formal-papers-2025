module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen Oussi, "New type degenerate Simsek
   numbers and related aspects", arXiv:2508.11720 (v2), https://arxiv.org/abs/2508.11720v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolPolynomial
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2508_11720.Generating
public import Papers.arxiv_2508_11720.Numbers

import PaperLib.Combinatorics.Enumerative.BoyadzhievTransform
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral Formulas, Higher-Order Derivatives, and Boyadzhiev Transformations

This module continues `Papers.arxiv_2508_11720.Generating` and formalizes the integral
formulas, higher-order derivative formulas, Boyadzhiev transformations, source discrepancy repairs,
and counterexamples in Section 2 of Lahcen Oussi, *"New type degenerate Simsek numbers and
related aspects"* (`arXiv:2508.11720v2`), under standard Lean axioms.

## Main declarations

- `integral_realDegSimsekPolyFun_linear_relation`, `integral_realDegSimsekPolyFun`,
  `integral_tsum_degSimsek_mul_pow_real`, `not_forall_integral_tsum_degSimsek_unrepaired`:
  repaired Apostol--Euler integral formula and counterexample to the un-repaired formula.
- `one_add_C_mul_X_pow_mul_iterate_derivative_degExp`,
  `one_add_C_mul_X_pow_mul_iterate_derivative_degSimsekPolySeries`,
  `iteratedDeriv_degenerateExp_right`, `iteratedDeriv_realDegSimsekPolyFun`,
  `not_forall_iteratedDeriv_degenerateExp_unrepaired`: $k$-th derivative identities and
  counterexample to the falling-factorial denominator typo.
- `degSimsekPolySeries_boyadzhievTransform`, `degSimsekPolySeries_boyadzhievTransform_field`,
  `hasSum_degSimsek_mul_poly_pow_real`, `tsum_degSimsek_mul_poly_pow_real`,
  `hasSum_degSimsek_mul_fun_pow_real`, `tsum_degSimsek_mul_fun_pow_real`,
  `hasSum_degSimsek_mul_fun_pow_real_sum`: formal and real-analytic Boyadzhiev transformations.
- `exists_degSimsek_generating_witness`: non-vacuity and full-series Boyadzhiev witness on
  $\mathbb{Q}\llbracket X \rrbracket$ and $\mathbb{R}$.

## Source correspondence

- `arXiv:2508.11720v2`, Section 2:
  - Integral formula (repaired statement and counterexample):
    `integral_realDegSimsekPolyFun_linear_relation`, `integral_realDegSimsekPolyFun`,
    `integral_tsum_degSimsek_mul_pow_real`, `not_forall_integral_tsum_degSimsek_unrepaired`.
  - Higher-order derivative formula and Boyadzhiev transformation:
    `one_add_C_mul_X_pow_mul_iterate_derivative_degExp`,
    `one_add_C_mul_X_pow_mul_iterate_derivative_degSimsekPolySeries`,
    `iteratedDeriv_degenerateExp_right`, `iteratedDeriv_realDegSimsekPolyFun`,
    `not_forall_iteratedDeriv_degenerateExp_unrepaired`, `degSimsekPolySeries_boyadzhievTransform`,
    `degSimsekPolySeries_boyadzhievTransform_field`, `hasSum_degSimsek_mul_poly_pow_real`,
    `tsum_degSimsek_mul_poly_pow_real`, `hasSum_degSimsek_mul_fun_pow_real`,
    `tsum_degSimsek_mul_fun_pow_real`, `hasSum_degSimsek_mul_fun_pow_real_sum`.

## Formalization Notes

- In `arXiv:2508.11720v2` (Section 2, integral formula for $\phi_n^*$), integrating
  $e_\alpha^{\lambda e^t + 1}(y) = (1 + \alpha y)^{(\lambda e^t + 1)/\alpha}$ with respect to $y$
  increases the exponent by $1$, yielding
  $\frac{1}{\lambda e^t + 1 + \alpha}\bigl((1 + \alpha x)e_\alpha^{\lambda e^t + 1}(x) - 1\bigr)$
  rather than
  $\frac{1}{\lambda e^t + 1}\bigl((1 + \alpha x)e_\alpha^{\lambda e^t + 1}(x) - 1\bigr)$.
  Consequently, the Apostol--Euler parameter is $\lambda / (1 + \alpha)$ rather than $\lambda$, and
  both prefactors carry $(1 + \alpha)^{-1}$ (for $1 + \alpha \neq 0$ and
  $\lambda + 1 + \alpha \neq 0$). `not_forall_integral_tsum_degSimsek_unrepaired` refutes the
  un-repaired identity at $(n, \alpha, \lambda, x) = (1, 1, 1, 1/2)$, while
  `integral_realDegSimsekPolyFun` and `integral_tsum_degSimsek_mul_pow_real` establish the repaired
  identity for all $n \in \mathbb{N}$.
- In `arXiv:2508.11720v2` (Section 2, proof of the Boyadzhiev transformation), the intermediate
  higher-derivative formula writes $(1 + \alpha x)_{k, \alpha}$ in the denominator of
  $\left(\frac{d}{dx}\right)^k e_\alpha^{\lambda e^t + 1}(x)$ instead of $(1 + \alpha x)^k$
  (whereas the subsequent display and theorem statement use $(1 + \alpha x)^k$).
  `not_forall_iteratedDeriv_degenerateExp_unrepaired` refutes the $(1 + \alpha x)_{k, \alpha}$
  denominator at $(k, \alpha, c, x) = (2, 1, 2, 1)$, while `iteratedDeriv_degenerateExp_right`
  and `iteratedDeriv_realDegSimsekPolyFun` prove the true $(1 + \alpha x)^k$ identities.
-/

@[expose] public section

namespace Papers.arxiv_2508_11720

open Finset
open scoped PowerSeries Topology

private lemma inv_rat_algebraMap_mul_natCast_tr {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ) :
    algebraMap ℚ R (1 / ((m : ℚ) + 1)) * ((m : R) + 1) = 1 := by
  have hcast : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
  rw [hcast, ← map_mul, one_div_mul_cancel (by positivity : ((m : ℚ) + 1) ≠ 0), map_one]

private lemma apostolEulerNumber_binomial_recurrence_tr
    {K : Type*} [Field K] [CharZero K] {lam : K} (hlam : lam ≠ -1) (k : ℕ) :
    lam * ∑ r ∈ Finset.range (k + 1), (k.choose r : K) * apostolEulerNumber lam r +
      apostolEulerNumber lam k = if k = 0 then 2 else 0 := by
  have h := Polynomial.eval_apostolEuler_add_one_add hlam k (0 : K)
  rw [zero_add, Polynomial.eval_apostolEuler, Polynomial.eval_apostolEuler_zero] at h
  simp only [one_pow, mul_one] at h
  cases k with
  | zero => simpa using h
  | succ k => simpa [zero_pow (Nat.succ_ne_zero k)] using h

private lemma sum_choose_smul_double_triangle {A M : Type*} [CommRing A] [AddCommMonoid M]
    [Module A M] (n : ℕ) (u : ℕ → A) (g : ℕ → M) :
    ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : A) * u j) •
          ∑ r ∈ Finset.range (n - j + 1), ((n - j).choose r : A) • g r =
      ∑ m ∈ Finset.range (n + 1),
        ((n.choose m : A) * ∑ j ∈ Finset.range (m + 1), (m.choose j : A) * u j) •
          g (n - m) := by
  have hrefl :
      ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : A) * u j) •
            ∑ r ∈ Finset.range (n - j + 1), ((n - j).choose r : A) • g r =
        ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - j + 1),
          ((n.choose j : A) * ((n - j).choose l : A) * u j) • g (n - (j + l)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.smul_sum, ← Finset.sum_range_reflect
      (fun r ↦ ((n.choose j : A) * u j) • ((n - j).choose r : A) • g r) (n - j + 1)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlnj : l ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Nat.add_sub_cancel, Nat.choose_symm hlnj, show n - j - l = n - (j + l) by omega, smul_smul]
    congr 1; ring
  have hsq :
      ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - j + 1),
          ((n.choose j : A) * ((n - j).choose l : A) * u j) • g (n - (j + l)) =
        ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          (if j ≤ m then ((n.choose m : A) * (m.choose j : A) * u j) • g (n - m) else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfilt : (Finset.range (n + 1)).filter (fun m ↦ j ≤ m) = Finset.Ico j (n + 1) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← Finset.sum_filter, hfilt, Finset.sum_Ico_eq_sum_range,
      show n + 1 - j = n - j + 1 by omega]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlnj : l ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hnat : n.choose j * (n - j).choose l = n.choose (j + l) * (j + l).choose j := by
      simpa [Nat.add_sub_cancel_left] using
        (@Nat.choose_mul n (j + l) j (Nat.le_add_right j l)).symm
    have hch : (n.choose j : A) * ((n - j).choose l : A) =
        (n.choose (j + l) : A) * ((j + l).choose j : A) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → A) hnat
    rw [hch]
  rw [hrefl, hsq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hsub : (Finset.range (n + 1)).filter (fun j ↦ j ≤ m) = Finset.range (m + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← Finset.sum_filter, hsub, ← Finset.sum_smul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma sum_choose_smul_binomial_rec_tr {A M : Type*} [CommRing A] [AddCommMonoid M]
    [Module A M] (n : ℕ) (c : A) (g : ℕ → A) (f : ℕ → M) :
    ∑ m ∈ Finset.range (n + 1),
        ((n.choose m : A) * g (n - m)) •
          (c • ∑ l ∈ Finset.range (m + 1), (m.choose l : A) • f l + f m) =
      ∑ l ∈ Finset.range (n + 1),
        ((n.choose l : A) *
          (c * ∑ r ∈ Finset.range (n - l + 1), ((n - l).choose r : A) * g r + g (n - l))) •
          f l := by
  simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  have hrect :
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
          ((n.choose m : A) * g (n - m)) • (c • (m.choose l : A) • f l) =
        ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          ((n.choose m : A) * (m.choose l : A) * g (n - m) * c) • f l := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun l _ hl ↦ by
      rw [Finset.mem_range, not_lt] at hl
      simp [Nat.choose_eq_zero_of_lt hl]).trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [smul_smul, smul_smul]; congr 1; ring
  rw [hrect, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hzero :
      ∑ m ∈ Finset.range l, ((n.choose m : A) * (m.choose l : A) * g (n - m) * c) • f l = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hm)]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hln), hzero, zero_add,
    Finset.sum_Ico_eq_sum_range, ← Finset.sum_smul]
  have hrefl :
      ∑ r ∈ Finset.range (n + 1 - l),
          (n.choose (l + r) : A) * ((l + r).choose l : A) * g (n - (l + r)) * c =
        (n.choose l : A) *
          (c * ∑ r ∈ Finset.range (n - l + 1), ((n - l).choose r : A) * g r) := by
    rw [show n + 1 - l = (n - l) + 1 by omega]
    have hterm :
        ∑ r ∈ Finset.range ((n - l) + 1),
            (n.choose (l + r) : A) * ((l + r).choose l : A) * g (n - (l + r)) * c =
          (n.choose l : A) *
            (c * ∑ r ∈ Finset.range ((n - l) + 1), ((n - l).choose r : A) * g ((n - l) - r)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrnl : r ≤ n - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hch : (n.choose (l + r) : A) * ((l + r).choose l : A) =
          (n.choose l : A) * ((n - l).choose r : A) := by
        have hnat : n.choose (l + r) * (l + r).choose l = n.choose l * (n - l).choose r := by
          simpa [Nat.add_sub_cancel_left] using @Nat.choose_mul n (l + r) l (Nat.le_add_right l r)
        simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → A) hnat
      rw [hch, show n - (l + r) = (n - l) - r by omega]; ring
    rw [hterm]
    congr 2
    rw [← Finset.sum_range_reflect (fun r ↦ ((n - l).choose r : A) * g ((n - l) - r))
      (n - l + 1)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrnl : r ≤ n - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Nat.add_sub_cancel, Nat.choose_symm hrnl, show n - l - (n - l - r) = r by omega]
  rw [hrefl, ← add_smul]; congr 1; ring

/-! ### 1. Integral formula, repaired Apostol-Euler integral identity, and counterexample -/

section IntegralFormula

private lemma intervalIntegrable_realDegSimsekPolyFun
    (n : ℕ) (α lam x : ℝ) (hx : ∀ y ∈ Set.uIcc 0 x, 0 < 1 + α * y) :
    IntervalIntegrable (realDegSimsekPolyFun n α lam) MeasureTheory.volume 0 x :=
  (HasDerivAt.continuousOn fun y hy ↦
    hasDerivAt_realDegSimsekPolyFun n α lam (hx y hy)).intervalIntegrable

/-- Denominator-free integral recurrence for `realDegSimsekPolyFun` on $0 < 1 + \alpha y$:
$(1 + \alpha) \int_{0}^{x} \phi_n^*(y \mid \alpha, \lambda)\, dy +
\lambda \sum_{\ell=0}^{n} \binom{n}{\ell} \int_{0}^{x} \phi_\ell^*(y \mid \alpha, \lambda)\, dy =
(1 + \alpha x) \phi_n^*(x \mid \alpha, \lambda) - \delta_{n, 0}$. -/
theorem integral_realDegSimsekPolyFun_linear_relation
    (n : ℕ) (α lam x : ℝ) (hx : ∀ y ∈ Set.uIcc 0 x, 0 < 1 + α * y) :
    (1 + α) * (∫ y in (0 : ℝ)..x, realDegSimsekPolyFun n α lam y) +
        lam * ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * (∫ y in (0 : ℝ)..x, realDegSimsekPolyFun l α lam y) =
      (1 + α * x) * realDegSimsekPolyFun n α lam x - (if n = 0 then 1 else 0) := by
  let F : ℝ → ℝ := fun y ↦ (1 + α * y) * realDegSimsekPolyFun n α lam y
  let f' : ℝ → ℝ := fun y ↦ (1 + α) * realDegSimsekPolyFun n α lam y +
    lam * ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * realDegSimsekPolyFun l α lam y
  have hderiv : ∀ y ∈ Set.uIcc 0 x, HasDerivAt F (f' y) y := fun y hy ↦ by
    have hpos : 0 < 1 + α * y := hx y hy
    have hlin : HasDerivAt (fun z : ℝ ↦ 1 + α * z) α y := by
      simpa using ((hasDerivAt_id y).const_mul α).const_add 1
    refine (hlin.mul (hasDerivAt_realDegSimsekPolyFun n α lam hpos)).congr_deriv ?_
    dsimp [f']; field_simp [hpos.ne']; ring
  have h1 : IntervalIntegrable (fun y : ℝ ↦ (1 + α) * realDegSimsekPolyFun n α lam y)
      MeasureTheory.volume 0 x :=
    (intervalIntegrable_realDegSimsekPolyFun n α lam x hx).const_mul (1 + α)
  have h2 : IntervalIntegrable (fun y : ℝ ↦ lam * ∑ l ∈ Finset.range (n + 1),
      (n.choose l : ℝ) * realDegSimsekPolyFun l α lam y) MeasureTheory.volume 0 x := by
    refine IntervalIntegrable.const_mul ?_ lam
    rw [show (fun y : ℝ ↦ ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * realDegSimsekPolyFun l α lam y) =
      ∑ l ∈ Finset.range (n + 1), fun y : ℝ ↦ (n.choose l : ℝ) * realDegSimsekPolyFun l α lam y
      from by ext y; simp]
    exact IntervalIntegrable.sum (Finset.range (n + 1)) fun l _ ↦
      (intervalIntegrable_realDegSimsekPolyFun l α lam x hx).const_mul _
  have hint_eq : ∫ y in (0 : ℝ)..x, f' y =
      (1 + α) * (∫ y in (0 : ℝ)..x, realDegSimsekPolyFun n α lam y) +
        lam * ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * (∫ y in (0 : ℝ)..x, realDegSimsekPolyFun l α lam y) := by
    dsimp [f']
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun l _ ↦
        (intervalIntegrable_realDegSimsekPolyFun l α lam x hx).const_mul _]
    congr 2; exact Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _
  rw [← hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (h1.add h2)]; simp [F]

/-- Repaired Apostol--Euler integral formula for `realDegSimsekPolyFun` (for all $n \in \mathbb{N}$,
$1 + \alpha \neq 0$, $\lambda + 1 + \alpha \neq 0$, and $0 < 1 + \alpha y$ on $0..x$):
$\int_{0}^{x} \phi_n^*(y \mid \alpha, \lambda)\, dy =
\frac{1 + \alpha x}{2(1 + \alpha)} \sum_{\ell=0}^{n} \binom{n}{\ell}
\mathfrak{E}_{n - \ell}\!\left(\frac{\lambda}{1 + \alpha}\right)
\phi_\ell^*(x \mid \alpha, \lambda) -
\frac{1}{2(1 + \alpha)} \mathfrak{E}_n\!\left(\frac{\lambda}{1 + \alpha}\right)$. -/
theorem integral_realDegSimsekPolyFun
    (n : ℕ) {α : ℝ} (h1α : 1 + α ≠ 0) {lam : ℝ} (hdenom : lam + 1 + α ≠ 0)
    {x : ℝ} (hx : ∀ y ∈ Set.uIcc 0 x, 0 < 1 + α * y) :
    ∫ y in (0 : ℝ)..x, realDegSimsekPolyFun n α lam y =
      ((1 + α * x) / (2 * (1 + α))) *
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℝ) * apostolEulerNumber (lam / (1 + α)) (n - l) *
              realDegSimsekPolyFun l α lam x -
        (1 / (2 * (1 + α))) * apostolEulerNumber (lam / (1 + α)) n := by
  let mu : ℝ := lam / (1 + α)
  have hmu : mu ≠ -1 := by
    intro h
    have hadd : lam / (1 + α) + 1 = 0 := by linarith [h]
    have hmul : (lam / (1 + α) + 1) * (1 + α) = 0 := by rw [hadd, zero_mul]
    have hnum : lam + 1 + α = 0 := by
      have hid : (lam / (1 + α) + 1) * (1 + α) = lam + 1 + α := by field_simp [h1α]; ring
      linarith
    exact hdenom hnum
  let I : ℕ → ℝ := fun m ↦ ∫ y in (0 : ℝ)..x, realDegSimsekPolyFun m α lam y
  have hcomb :
      ∑ m ∈ Finset.range (n + 1),
          ((n.choose m : ℝ) * apostolEulerNumber mu (n - m)) •
            (mu • ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) • I l + I m) =
        ∑ m ∈ Finset.range (n + 1),
          ((n.choose m : ℝ) * apostolEulerNumber mu (n - m)) *
            (((1 + α * x) * realDegSimsekPolyFun m α lam x -
              (if m = 0 then 1 else 0)) / (1 + α)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_eq_mul]; congr 1
    have hlin := integral_realDegSimsekPolyFun_linear_relation m α lam x hx
    have hrel :
        mu • ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) • I l + I m =
          ((1 + α) * I m + lam * ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) * I l) /
            (1 + α) := by
      simp_rw [smul_eq_mul]; dsimp [mu, I]; field_simp [h1α]; ring
    rw [hrel, hlin]
  rw [sum_choose_smul_binomial_rec_tr] at hcomb
  have hlhs :
      ∑ l ∈ Finset.range (n + 1),
          ((n.choose l : ℝ) *
            (mu * ∑ r ∈ Finset.range (n - l + 1),
                ((n - l).choose r : ℝ) * apostolEulerNumber mu r +
              apostolEulerNumber mu (n - l))) • I l =
        2 * I n := by
    have hsingle :
        ∑ l ∈ Finset.range (n + 1),
            ((n.choose l : ℝ) *
              (mu * ∑ r ∈ Finset.range (n - l + 1),
                  ((n - l).choose r : ℝ) * apostolEulerNumber mu r +
                apostolEulerNumber mu (n - l))) • I l =
          ((n.choose n : ℝ) *
            (mu * ∑ r ∈ Finset.range (n - n + 1),
                ((n - n).choose r : ℝ) * apostolEulerNumber mu r +
              apostolEulerNumber mu (n - n))) • I n := by
      refine Finset.sum_eq_single n (fun l hl hln ↦ ?_) (fun hmem ↦ ?_)
      · have hlt : l < n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl) |>.lt_of_ne hln
        rw [apostolEulerNumber_binomial_recurrence_tr hmu (n - l),
          ite_eq_right_iff.mpr (by omega), mul_zero, zero_smul]
      · exact absurd (Finset.self_mem_range_succ n) hmem
    rw [hsingle, Nat.sub_self, apostolEulerNumber_binomial_recurrence_tr hmu 0]
    simp [smul_eq_mul]
  have hrhs :
      ∑ m ∈ Finset.range (n + 1),
          ((n.choose m : ℝ) * apostolEulerNumber mu (n - m)) *
            (((1 + α * x) * realDegSimsekPolyFun m α lam x -
              (if m = 0 then 1 else 0)) / (1 + α)) =
        ((1 + α * x) / (1 + α)) *
            ∑ l ∈ Finset.range (n + 1),
              (n.choose l : ℝ) * apostolEulerNumber mu (n - l) * realDegSimsekPolyFun l α lam x -
          (1 / (1 + α)) * apostolEulerNumber mu n := by
    have hsplit :
        ∑ m ∈ Finset.range (n + 1),
            ((n.choose m : ℝ) * apostolEulerNumber mu (n - m)) *
              (((1 + α * x) * realDegSimsekPolyFun m α lam x -
                (if m = 0 then 1 else 0)) / (1 + α)) =
          (∑ m ∈ Finset.range (n + 1),
              ((1 + α * x) / (1 + α)) *
                ((n.choose m : ℝ) * apostolEulerNumber mu (n - m) *
                  realDegSimsekPolyFun m α lam x)) -
            ∑ m ∈ Finset.range (n + 1),
              if m = 0 then (1 / (1 + α)) * apostolEulerNumber mu n else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hm
      · subst hm; simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]; ring
      · ring
    rw [hsplit, ← Finset.mul_sum, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h]
  have h2I :
      2 * I n =
        ((1 + α * x) / (1 + α)) *
            ∑ l ∈ Finset.range (n + 1),
              (n.choose l : ℝ) * apostolEulerNumber mu (n - l) * realDegSimsekPolyFun l α lam x -
          (1 / (1 + α)) * apostolEulerNumber mu n := by
    rw [← hlhs, hcomb, hrhs]
  change I n = _
  have hdiv2 : I n = (2 * I n) / 2 := by ring
  rw [hdiv2, h2I]
  dsimp [mu]
  field_simp [h1α]

/-- Repaired Apostol--Euler integral formula on the convergent power series
$\int_{0}^{x} \left(\sum_{k=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) y^k\right) dy$
for all $n \in \mathbb{N}$, $1 + \alpha \neq 0$, $\lambda + 1 + \alpha \neq 0$, and
$\lvert \alpha y \rvert < 1$ on $0..x$. -/
theorem integral_tsum_degSimsek_mul_pow_real
    (n : ℕ) {α : ℝ} (h1α : 1 + α ≠ 0) {lam : ℝ} (hdenom : lam + 1 + α ≠ 0)
    {x : ℝ} (hx : ∀ y ∈ Set.uIcc 0 x, |α * y| < 1) :
    ∫ y in (0 : ℝ)..x, (∑' k : ℕ, degSimsek n k α lam * y ^ k) =
      ((1 + α * x) / (2 * (1 + α))) *
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℝ) * apostolEulerNumber (lam / (1 + α)) (n - l) *
              (∑' k : ℕ, degSimsek l k α lam * x ^ k) -
        (1 / (2 * (1 + α))) * apostolEulerNumber (lam / (1 + α)) n := by
  have hx_pos : ∀ y ∈ Set.uIcc 0 x, 0 < 1 + α * y := fun y hy ↦ by
    linarith [(abs_lt.mp (hx y hy)).1]
  have hint_eq :
      ∫ y in (0 : ℝ)..x, (∑' k : ℕ, degSimsek n k α lam * y ^ k) =
        ∫ y in (0 : ℝ)..x, realDegSimsekPolyFun n α lam y :=
    intervalIntegral.integral_congr fun y hy ↦ tsum_degSimsek_mul_pow_real n α lam (hx y hy)
  rw [hint_eq, integral_realDegSimsekPolyFun n h1α hdenom hx_pos]
  have hsum :
      ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * apostolEulerNumber (lam / (1 + α)) (n - l) *
            realDegSimsekPolyFun l α lam x =
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * apostolEulerNumber (lam / (1 + α)) (n - l) *
            (∑' k : ℕ, degSimsek l k α lam * x ^ k) :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [tsum_degSimsek_mul_pow_real l α lam (hx x Set.right_mem_uIcc)]
  rw [hsum]

private lemma apostolEulerNumber_one_real_tr :
    apostolEulerNumber (1 : ℝ) 1 = -1 / 2 := by
  have h := apostolEulerNumber_binomial_recurrence_tr (by norm_num : (1 : ℝ) ≠ -1) 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self,
    apostolEulerNumber_zero (by norm_num : (1 : ℝ) ≠ -1), one_ne_zero, ↓reduceIte] at h
  linarith

private lemma apostolEulerNumber_half_zero_tr :
    apostolEulerNumber (1 / 2 : ℝ) 0 = 4 / 3 := by
  rw [apostolEulerNumber_zero (by norm_num : (1 / 2 : ℝ) ≠ -1)]
  norm_num

private lemma apostolEulerNumber_half_one_tr :
    apostolEulerNumber (1 / 2 : ℝ) 1 = -4 / 9 := by
  have h := apostolEulerNumber_binomial_recurrence_tr (by norm_num : (1 / 2 : ℝ) ≠ -1) 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self,
    apostolEulerNumber_half_zero_tr, one_ne_zero, ↓reduceIte] at h
  linarith

private lemma uIcc_zero_half_abs_lt_one :
    ∀ y ∈ Set.uIcc (0 : ℝ) (1 / 2), |(1 : ℝ) * y| < 1 := by
  intro y hy
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hy
  rw [one_mul, abs_of_nonneg hy.1]
  linarith [hy.2]

private lemma tsum_degSimsek_zero_one_half :
    (∑' k : ℕ, degSimsek 0 k (1 : ℝ) 1 * (1 / 2 : ℝ) ^ k) = 9 / 4 := by
  rw [tsum_degSimsek_mul_pow_real 0 1 1 (uIcc_zero_half_abs_lt_one (1 / 2) Set.right_mem_uIcc),
    realDegSimsekPolyFun_def, Real.degenerateExp_of_ne_zero one_ne_zero, Finset.sum_range_one]
  simp
  norm_num

private lemma tsum_degSimsek_one_one_half :
    (∑' k : ℕ, degSimsek 1 k (1 : ℝ) 1 * (1 / 2 : ℝ) ^ k) = (9 / 4 : ℝ) * Real.log (3 / 2) := by
  rw [tsum_degSimsek_mul_pow_real 1 1 1 (uIcc_zero_half_abs_lt_one (1 / 2) Set.right_mem_uIcc),
    realDegSimsekPolyFun_def, Real.degenerateExp_of_ne_zero one_ne_zero,
    realDegSimsekLog_of_ne_zero one_ne_zero, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.stirlingSecond_self]
  norm_num

/-- Counterexample refuting the un-repaired integral formula at
$(n, \alpha, \lambda, x) = (1, 1, 1, 1/2)$ on the convergent series
$\sum_{k=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) y^k$: the left-hand side equals
$\frac{9}{8}\log(3/2) - \frac{19}{72}$, whereas the un-repaired right-hand side equals
$\frac{27}{16}\log(3/2) - \frac{19}{32}$. -/
theorem not_forall_integral_tsum_degSimsek_unrepaired :
    ¬ (∀ (n : ℕ) (α lam x : ℝ), 1 ≤ n → lam ≠ -1 →
      (∀ y ∈ Set.uIcc 0 x, |α * y| < 1) →
      ∫ y in (0 : ℝ)..x, (∑' k : ℕ, degSimsek n k α lam * y ^ k) =
        ((1 + α * x) / 2) *
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℝ) * apostolEulerNumber lam (n - l) *
              (∑' k : ℕ, degSimsek l k α lam * x ^ k) -
          (1 / 2) * apostolEulerNumber lam n) := by
  intro h
  have h11 := h 1 1 1 (1 / 2) le_rfl (by norm_num) uIcc_zero_half_abs_lt_one
  have hrep := integral_tsum_degSimsek_mul_pow_real 1 (α := 1) (by norm_num) (lam := 1)
    (by norm_num) uIcc_zero_half_abs_lt_one
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hrep h11
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_self,
    Nat.sub_self, tsum_degSimsek_zero_one_half, tsum_degSimsek_one_one_half] at hrep h11
  have hdiv : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  rw [hdiv, apostolEulerNumber_half_zero_tr, apostolEulerNumber_half_one_tr] at hrep
  rw [apostolEulerNumber_zero (by norm_num : (1 : ℝ) ≠ -1),
    apostolEulerNumber_one_real_tr] at h11
  have hlog_eq : Real.log (3 / 2) = 95 / 162 := by linarith
  have hlog_le : Real.log (3 / 2) ≤ 3 / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  linarith

end IntegralFormula

/-! ### 2. Higher-order derivatives, counterexample, and Boyadzhiev transformations -/

section HigherDerivativesAndBoyadzhiev

private lemma derivative_C_mul_tr {R : Type*} [CommRing R] (a : R) (f : R⟦X⟧) :
    d⁄dX (PowerSeries.C a * f) = PowerSeries.C a * d⁄dX f := by
  rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]

private lemma one_add_C_mul_X_pow_mul_derivative_eq {R : Type*} [CommRing R]
    (α : R) (k : ℕ) (f : R⟦X⟧) :
    (1 + PowerSeries.C α * PowerSeries.X) ^ (k + 1) * d⁄dX f =
      (1 + PowerSeries.C α * PowerSeries.X) *
          d⁄dX ((1 + PowerSeries.C α * PowerSeries.X) ^ k * f) -
        PowerSeries.C ((k : R) * α) * ((1 + PowerSeries.C α * PowerSeries.X) ^ k * f) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Derivation.leibniz, PowerSeries.derivative_pow]
    simp only [Nat.add_sub_cancel, map_add, map_mul, PowerSeries.derivative_one,
      Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X, mul_one, zero_add,
      smul_eq_mul, Nat.cast_add, Nat.cast_one, map_one, ← map_natCast (PowerSeries.C : R →+* R⟦X⟧)]
    ring

private lemma one_add_C_mul_X_mul_derivative_degExp_tr
    {R : Type*} [CommRing R] [Algebra ℚ R] (α c : R) :
    (1 + PowerSeries.C α * PowerSeries.X) * d⁄dX (PowerSeries.degExp α c) =
      PowerSeries.C c * PowerSeries.degExp α c := by
  have h0 : degSimsekPolySeries R 0 α (c - 1) = PowerSeries.degExp α c := by
    rw [degSimsekPolySeries_eq]
    simp
  have h1 := one_add_C_mul_X_mul_derivative_degSimsekPolySeries (R := R) 0 α (c - 1)
  rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.cast_one,
    one_smul, h0, map_sub, map_one] at h1
  exact h1.trans (by ring)

/-- Formal $k$-th derivative formula for `PowerSeries.degExp`:
$(1 + \alpha X)^k \frac{\mathrm{d}^k}{\mathrm{d}X^k} e_\alpha^c(X) =
(c)_{k, \alpha}\, e_\alpha^c(X)$ in $R\llbracket X \rrbracket$. -/
theorem one_add_C_mul_X_pow_mul_iterate_derivative_degExp
    {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (α c : R) :
    (1 + PowerSeries.C α * PowerSeries.X) ^ k *
        (PowerSeries.derivative (R := R))^[k] (PowerSeries.degExp α c) =
      PowerSeries.C (degenerateDescFactorial α c k) * PowerSeries.degExp α c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', one_add_C_mul_X_pow_mul_derivative_eq, ih,
      derivative_C_mul_tr, mul_left_comm, one_add_C_mul_X_mul_derivative_degExp_tr,
      degenerateDescFactorial_succ]
    simp only [map_mul, map_sub, map_natCast]
    ring

/-- Formal $k$-th derivative formula for `degSimsekPolySeries`:
$(1 + \alpha X)^k \frac{\mathrm{d}^k}{\mathrm{d}X^k} \phi_n^*(X \mid \alpha, \lambda) =
\sum_{j=0}^{n} \binom{n}{j} k!\, y_{1, \alpha}^*(j, k; \lambda)\,
\phi_{n - j}^*(X \mid \alpha, \lambda)$ in $R\llbracket X \rrbracket$. -/
theorem one_add_C_mul_X_pow_mul_iterate_derivative_degSimsekPolySeries
    {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) (α lam : R) :
    (1 + PowerSeries.C α * PowerSeries.X) ^ k *
        (PowerSeries.derivative (R := R))^[k] (degSimsekPolySeries R n α lam) =
      ∑ j ∈ Finset.range (n + 1),
        PowerSeries.C ((n.choose j : R) * (k.factorial : R) * degSimsek j k α lam) *
          degSimsekPolySeries R (n - j) α lam := by
  induction k with
  | zero =>
    have hsingle :
        ∑ j ∈ Finset.range (n + 1),
            PowerSeries.C ((n.choose j : R) * ((0 : ℕ).factorial : R) * degSimsek j 0 α lam) *
              degSimsekPolySeries R (n - j) α lam =
          PowerSeries.C ((n.choose 0 : R) * ((0 : ℕ).factorial : R) * degSimsek 0 0 α lam) *
            degSimsekPolySeries R (n - 0) α lam :=
      Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj])
        (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hmem)
    rw [hsingle]
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', one_add_C_mul_X_pow_mul_derivative_eq, ih, map_sum,
      Finset.mul_sum, Finset.mul_sum]
    have hterm :
        ∑ j ∈ Finset.range (n + 1),
            (1 + PowerSeries.C α * PowerSeries.X) *
              d⁄dX (PowerSeries.C ((n.choose j : R) * (k.factorial : R) * degSimsek j k α lam) *
                degSimsekPolySeries R (n - j) α lam) =
          (∑ j ∈ Finset.range (n + 1),
              ((n.choose j : R) * ((k.factorial : R) * lam * degSimsek j k α lam)) •
                ∑ r ∈ Finset.range (n - j + 1),
                  ((n - j).choose r : R) • degSimsekPolySeries R r α lam) +
            ∑ j ∈ Finset.range (n + 1),
              PowerSeries.C ((n.choose j : R) * (k.factorial : R) * degSimsek j k α lam) *
                degSimsekPolySeries R (n - j) α lam := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [derivative_C_mul_tr, mul_left_comm, one_add_C_mul_X_mul_derivative_degSimsekPolySeries,
        mul_add]
      congr 1
      simp only [PowerSeries.smul_eq_C_mul]
      rw [← mul_assoc _ (PowerSeries.C lam), ← map_mul]
      congr 2; ring
    have htri := sum_choose_smul_double_triangle (A := R) (M := R⟦X⟧) n
      (fun j ↦ (k.factorial : R) * lam * degSimsek j k α lam)
      (fun r ↦ degSimsekPolySeries R r α lam)
    rw [hterm, htri, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.smul_eq_C_mul, degSimsek_succ_right m k α lam, inv_eq_one_div,
      Nat.factorial_succ]
    push_cast
    have hsum :
        (∑ j ∈ Finset.range (m + 1),
            (m.choose j : R) * ((k.factorial : R) * lam * degSimsek j k α lam)) =
          (k.factorial : R) * lam *
            ∑ l ∈ Finset.range (m + 1), (m.choose l : R) * degSimsek l k α lam := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcoeff :
        (n.choose m : R) * ∑ j ∈ Finset.range (m + 1),
              (m.choose j : R) * ((k.factorial : R) * lam * degSimsek j k α lam) +
            (n.choose m : R) * (k.factorial : R) * degSimsek m k α lam -
          (k : R) * α * ((n.choose m : R) * (k.factorial : R) * degSimsek m k α lam) =
        (n.choose m : R) * (((k : R) + 1) * (k.factorial : R)) *
          (algebraMap ℚ R (1 / ((k : ℚ) + 1)) *
            (lam * ∑ l ∈ Finset.range (m + 1), (m.choose l : R) * degSimsek l k α lam +
              (1 - (k : R) * α) * degSimsek m k α lam)) := by
      rw [hsum]
      linear_combination -((n.choose m : R) * (k.factorial : R) *
        (lam * ∑ l ∈ Finset.range (m + 1), (m.choose l : R) * degSimsek l k α lam +
          (1 - (k : R) * α) * degSimsek m k α lam)) * inv_rat_algebraMap_mul_natCast_tr (R := R) k
    rw [← mul_assoc (PowerSeries.C ((k : R) * α)), ← map_mul (PowerSeries.C : R →+* R⟦X⟧),
      ← add_mul, ← sub_mul, ← map_add, ← map_sub, hcoeff]

private lemma hasDerivAt_degenerateExp_real_tr (α c : ℝ) {x : ℝ} (hx : 0 < 1 + α * x) :
    HasDerivAt (Real.degenerateExp α c) ((c / (1 + α * x)) * Real.degenerateExp α c x) x := by
  by_cases hα : α = 0
  · subst hα
    rw [show Real.degenerateExp (0 : ℝ) c = fun y : ℝ ↦ Real.exp (c * y) from
      funext (Real.degenerateExp_zero_left c)]
    simp only [zero_mul, add_zero, div_one]
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).exp
  · have hlin : HasDerivAt (fun y : ℝ ↦ 1 + α * y) α x := by
      simpa using ((hasDerivAt_id x).const_mul α).const_add 1
    have hrpow := hlin.rpow_const (Or.inl hx.ne') (p := c / α)
    rw [show Real.degenerateExp α c = fun y : ℝ ↦ (1 + α * y) ^ (c / α) from
      funext (Real.degenerateExp_of_ne_zero hα c)]
    refine hrpow.congr_deriv ?_
    rw [Real.rpow_sub_one hx.ne' (c / α)]
    field_simp [hα, hx.ne']

private lemma hasDerivAt_inv_pow_linear (α : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < 1 + α * x) :
    HasDerivAt (fun y : ℝ ↦ ((1 + α * y) ^ k)⁻¹)
      (-((k : ℝ) * α) / (1 + α * x) ^ (k + 1)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 + α * y) α x := by
    simpa using ((hasDerivAt_id x).const_mul α).const_add 1
  refine ((hlin.pow k).inv (pow_ne_zero k hx.ne')).congr_deriv ?_
  cases k with
  | zero => simp
  | succ m =>
    have hpow : (1 + α * x) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hx.ne'
    simp only [Pi.pow_apply]
    field_simp [hx.ne', hpow]
    rw [Nat.add_sub_cancel_right]
    ring

/-- Analytic $k$-th derivative of `Real.degenerateExp` on $0 < 1 + \alpha x$:
$\left(\frac{d}{dx}\right)^k e_\alpha^c(x) =
\frac{(c)_{k, \alpha}}{(1 + \alpha x)^k} e_\alpha^c(x)$. -/
theorem iteratedDeriv_degenerateExp_right (k : ℕ) (α c : ℝ) {x : ℝ} (hx : 0 < 1 + α * x) :
    iteratedDeriv k (Real.degenerateExp α c) x =
      (degenerateDescFactorial α c k / (1 + α * x) ^ k) * Real.degenerateExp α c x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hopen : IsOpen {y : ℝ | 0 < 1 + α * y} :=
      isOpen_Ioi.preimage (by fun_prop : Continuous fun y : ℝ ↦ 1 + α * y)
    have hev :
        iteratedDeriv k (Real.degenerateExp α c) =ᶠ[𝓝 x]
          fun y : ℝ ↦ (degenerateDescFactorial α c k * ((1 + α * y) ^ k)⁻¹) *
            Real.degenerateExp α c y := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      rw [ih hy, div_eq_mul_inv]
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have h1 := (hasDerivAt_inv_pow_linear α k hx).const_mul (degenerateDescFactorial α c k)
    have hprod := h1.mul (hasDerivAt_degenerateExp_real_tr α c hx)
    have hderiv_eq :
        deriv (fun y : ℝ ↦ (degenerateDescFactorial α c k * ((1 + α * y) ^ k)⁻¹) *
            Real.degenerateExp α c y) x =
          degenerateDescFactorial α c k * (-((k : ℝ) * α) / (1 + α * x) ^ (k + 1)) *
              Real.degenerateExp α c x +
            (degenerateDescFactorial α c k * ((1 + α * x) ^ k)⁻¹) *
              ((c / (1 + α * x)) * Real.degenerateExp α c x) :=
      hprod.deriv
    rw [hderiv_eq, degenerateDescFactorial_succ]
    field_simp [hx.ne']
    ring

/-- Analytic $k$-th derivative of `realDegSimsekPolyFun` on $0 < 1 + \alpha x$:
$\left(\frac{d}{dx}\right)^k \phi_n^*(x \mid \alpha, \lambda) =
\frac{1}{(1 + \alpha x)^k} \sum_{j=0}^{n} \binom{n}{j} k!\,
y_{1, \alpha}^*(j, k; \lambda)\, \phi_{n - j}^*(x \mid \alpha, \lambda)$. -/
theorem iteratedDeriv_realDegSimsekPolyFun
    (n k : ℕ) (α lam : ℝ) {x : ℝ} (hx : 0 < 1 + α * x) :
    iteratedDeriv k (realDegSimsekPolyFun n α lam) x =
      (1 / (1 + α * x) ^ k) *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (k.factorial : ℝ) * degSimsek j k α lam *
            realDegSimsekPolyFun (n - j) α lam x := by
  induction k generalizing n x with
  | zero =>
    have hsingle :
        ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * ((0 : ℕ).factorial : ℝ) * degSimsek j 0 α lam *
              realDegSimsekPolyFun (n - j) α lam x =
          (n.choose 0 : ℝ) * ((0 : ℕ).factorial : ℝ) * degSimsek 0 0 α lam *
            realDegSimsekPolyFun (n - 0) α lam x :=
      Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj])
        (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hmem)
    rw [hsingle]
    simp
  | succ k ih =>
    have hopen : IsOpen {y : ℝ | 0 < 1 + α * y} :=
      isOpen_Ioi.preimage (by fun_prop : Continuous fun y : ℝ ↦ 1 + α * y)
    have hev :
        iteratedDeriv k (realDegSimsekPolyFun n α lam) =ᶠ[𝓝 x]
          fun y : ℝ ↦ ((1 + α * y) ^ k)⁻¹ *
            ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) * (k.factorial : ℝ) * degSimsek j k α lam *
                realDegSimsekPolyFun (n - j) α lam y := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      rw [ih n hy, one_div]
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hsum_deriv :
        HasDerivAt
          (fun y : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * (k.factorial : ℝ) * degSimsek j k α lam *
              realDegSimsekPolyFun (n - j) α lam y)
          ((1 / (1 + α * x)) *
            ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) * (k.factorial : ℝ) * degSimsek j k α lam *
                (lam * ∑ r ∈ Finset.range (n - j + 1),
                    ((n - j).choose r : ℝ) * realDegSimsekPolyFun r α lam x +
                  realDegSimsekPolyFun (n - j) α lam x)) x := by
      have hterm : ∀ j ∈ Finset.range (n + 1),
          HasDerivAt
            (fun y : ℝ ↦ (n.choose j : ℝ) * (k.factorial : ℝ) * degSimsek j k α lam *
              realDegSimsekPolyFun (n - j) α lam y)
            ((1 / (1 + α * x)) *
              ((n.choose j : ℝ) * (k.factorial : ℝ) * degSimsek j k α lam *
                (lam * ∑ r ∈ Finset.range (n - j + 1),
                    ((n - j).choose r : ℝ) * realDegSimsekPolyFun r α lam x +
                  realDegSimsekPolyFun (n - j) α lam x))) x := by
        intro j _
        refine ((hasDerivAt_realDegSimsekPolyFun (n - j) α lam hx).const_mul _).congr_deriv ?_
        ring
      refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
      rw [Finset.mul_sum]
    rw [((hasDerivAt_inv_pow_linear α k hx).fun_mul hsum_deriv).deriv]
    have htri :
        ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * (k.factorial : ℝ) * degSimsek j k α lam *
              (lam * ∑ r ∈ Finset.range (n - j + 1),
                  ((n - j).choose r : ℝ) * realDegSimsekPolyFun r α lam x) =
          ∑ m ∈ Finset.range (n + 1),
            (n.choose m : ℝ) * (k.factorial : ℝ) *
              (lam * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * degSimsek j k α lam) *
              realDegSimsekPolyFun (n - m) α lam x := by
      have htri' := sum_choose_smul_double_triangle n
        (fun j ↦ (k.factorial : ℝ) * lam * degSimsek j k α lam)
        (fun r ↦ realDegSimsekPolyFun r α lam x)
      simp_rw [smul_eq_mul] at htri'
      have hlhs_eq :
          (∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) * (k.factorial : ℝ) * degSimsek j k α lam *
                (lam * ∑ r ∈ Finset.range (n - j + 1),
                    ((n - j).choose r : ℝ) * realDegSimsekPolyFun r α lam x)) =
            ∑ j ∈ Finset.range (n + 1),
              ((n.choose j : ℝ) * ((k.factorial : ℝ) * lam * degSimsek j k α lam)) *
                ∑ r ∈ Finset.range (n - j + 1),
                  ((n - j).choose r : ℝ) * realDegSimsekPolyFun r α lam x :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hlhs_eq, htri']
      refine Finset.sum_congr rfl fun m _ ↦ congrArg (· * realDegSimsekPolyFun (n - m) α lam x) ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsplit :
        (∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * (k.factorial : ℝ) * degSimsek j k α lam *
              (lam * ∑ r ∈ Finset.range (n - j + 1),
                  ((n - j).choose r : ℝ) * realDegSimsekPolyFun r α lam x +
                realDegSimsekPolyFun (n - j) α lam x)) =
          (∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) * (k.factorial : ℝ) * degSimsek j k α lam *
                (lam * ∑ r ∈ Finset.range (n - j + 1),
                    ((n - j).choose r : ℝ) * realDegSimsekPolyFun r α lam x)) +
            ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) * (k.factorial : ℝ) * degSimsek j k α lam *
                realDegSimsekPolyFun (n - j) α lam x := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, htri]
    have hcomb :
        (-((k : ℝ) * α) / (1 + α * x) ^ (k + 1)) *
              (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (k.factorial : ℝ) *
                degSimsek j k α lam * realDegSimsekPolyFun (n - j) α lam x) +
            ((1 + α * x) ^ k)⁻¹ * ((1 / (1 + α * x)) *
              ((∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (k.factorial : ℝ) *
                  (lam * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * degSimsek j k α lam) *
                  realDegSimsekPolyFun (n - m) α lam x) +
                ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (k.factorial : ℝ) *
                  degSimsek j k α lam * realDegSimsekPolyFun (n - j) α lam x)) =
          (1 / (1 + α * x) ^ (k + 1)) *
            ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (k.factorial : ℝ) *
              (lam * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * degSimsek j k α lam +
                (1 - (k : ℝ) * α) * degSimsek m k α lam) *
              realDegSimsekPolyFun (n - m) α lam x := by
      rw [mul_add, mul_add, ← mul_assoc ((1 + α * x) ^ k)⁻¹, ← mul_assoc ((1 + α * x) ^ k)⁻¹,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_succ _ k]; field_simp [hx.ne']; ring
    rw [hcomb]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [degSimsek_succ_right m k α lam, inv_eq_one_div, Nat.factorial_succ]
    push_cast
    have h1 : algebraMap ℚ ℝ (1 / ((k : ℚ) + 1)) * ((k : ℝ) + 1) = 1 :=
      inv_rat_algebraMap_mul_natCast_tr k
    linear_combination -((n.choose m : ℝ) * (k.factorial : ℝ) *
      (lam * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * degSimsek j k α lam +
        (1 - (k : ℝ) * α) * degSimsek m k α lam) *
      realDegSimsekPolyFun (n - m) α lam x) * h1

/-- Counterexample refuting the falling-factorial denominator $(1 + \alpha x)_{k, \alpha}$ in
the intermediate higher-derivative display at $(k, \alpha, c, x) = (2, 1, 2, 1)$: the true
$2$-nd derivative equals $2$, whereas the falling-factorial denominator gives $4$. -/
theorem not_forall_iteratedDeriv_degenerateExp_unrepaired :
    ¬ (∀ (k : ℕ) (α c x : ℝ), 0 < 1 + α * x →
      iteratedDeriv k (Real.degenerateExp α c) x =
        (degenerateDescFactorial α c k / degenerateDescFactorial α (1 + α * x) k) *
          Real.degenerateExp α c x) := by
  intro h
  have h2121 := h 2 1 2 1 (by norm_num)
  rw [iteratedDeriv_degenerateExp_right 2 1 2 (by norm_num)] at h2121
  have hfac : degenerateDescFactorial (1 : ℝ) 2 2 = 2 := by
    rw [degenerateDescFactorial_two]
    norm_num
  have hexp : Real.degenerateExp (1 : ℝ) 2 1 = 4 := by
    rw [Real.degenerateExp_of_ne_zero one_ne_zero]
    norm_num
  have h11 : (1 : ℝ) + 1 * 1 = 2 := by norm_num
  rw [h11, hfac, hexp] at h2121
  norm_num at h2121

/-- Formal Boyadzhiev polynomial transformation for `degSimsekPolySeries` over any commutative
$\mathbb{Q}$-algebra $R$:
$\sum_{m=0}^{\infty} y_{1, \alpha}^*(n, m; \lambda) P(m) X^m =
\sum_{j=0}^{n} \binom{n}{j} \left(\sum_{m=0}^{\deg P} ([X^m] P) \sum_{k=0}^{m}
S_2(m, k) k!\, y_{1, \alpha}^*(j, k; \lambda)
\left(\frac{X}{1 + \alpha X}\right)^k\right) \phi_{n - j}^*(X \mid \alpha, \lambda)$. -/
theorem degSimsekPolySeries_boyadzhievTransform
    {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (α lam : R) (P : Polynomial R) :
    PowerSeries.mk (fun m : ℕ ↦ degSimsek n m α lam * P.eval (m : R)) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) •
        (∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m •
          ∑ k ∈ Finset.range (m + 1),
            ((m.stirlingSecond k : R) * (k.factorial : R) * degSimsek j k α lam) •
              (PowerSeries.X *
                PowerSeries.invOfUnit (1 + PowerSeries.C α * PowerSeries.X) 1) ^ k) *
        degSimsekPolySeries R (n - j) α lam := by
  have hboy := PowerSeries.boyadzhievTransform (degSimsekPolySeries R n α lam) P
  simp only [coeff_degSimsekPolySeries] at hboy
  rw [hboy]
  let u : R⟦X⟧ := 1 + PowerSeries.C α * PowerSeries.X
  let uinv : R⟦X⟧ := PowerSeries.invOfUnit u 1
  have hu_inv : uinv * u = 1 :=
    PowerSeries.invOfUnit_mul u 1 (by simp [u])
  have hterm :
      ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m •
          ∑ k ∈ Finset.range (m + 1),
            (m.stirlingSecond k : R) •
              (PowerSeries.X ^ k *
                (PowerSeries.derivative (R := R))^[k] (degSimsekPolySeries R n α lam)) =
        ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (P.natDegree + 1),
          P.coeff m • ∑ k ∈ Finset.range (m + 1),
            (n.choose j : R) •
              (((m.stirlingSecond k : R) * (k.factorial : R) * degSimsek j k α lam) •
                (PowerSeries.X * uinv) ^ k) *
              degSimsekPolySeries R (n - j) α lam := by
    have h1 :
        ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m •
            ∑ k ∈ Finset.range (m + 1),
              (m.stirlingSecond k : R) •
                (PowerSeries.X ^ k *
                  (PowerSeries.derivative (R := R))^[k] (degSimsekPolySeries R n α lam)) =
          ∑ m ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (n + 1),
            P.coeff m • ∑ k ∈ Finset.range (m + 1),
              (n.choose j : R) •
                (((m.stirlingSecond k : R) * (k.factorial : R) * degSimsek j k α lam) •
                  (PowerSeries.X * uinv) ^ k) *
                degSimsekPolySeries R (n - j) α lam := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hk_swap :
          ∑ k ∈ Finset.range (m + 1),
              (m.stirlingSecond k : R) •
                (PowerSeries.X ^ k *
                  (PowerSeries.derivative (R := R))^[k] (degSimsekPolySeries R n α lam)) =
            ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
              (n.choose j : R) •
                (((m.stirlingSecond k : R) * (k.factorial : R) * degSimsek j k α lam) •
                  (PowerSeries.X * uinv) ^ k) *
                degSimsekPolySeries R (n - j) α lam := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpow :
            PowerSeries.X ^ k *
                (PowerSeries.derivative (R := R))^[k] (degSimsekPolySeries R n α lam) =
              (PowerSeries.X * uinv) ^ k *
                (u ^ k *
                  (PowerSeries.derivative (R := R))^[k] (degSimsekPolySeries R n α lam)) := by
          calc
            PowerSeries.X ^ k *
                (PowerSeries.derivative (R := R))^[k] (degSimsekPolySeries R n α lam)
              = PowerSeries.X ^ k * (uinv * u) ^ k *
                  (PowerSeries.derivative (R := R))^[k] (degSimsekPolySeries R n α lam) := by
                rw [hu_inv, one_pow, mul_one]
            _ = (PowerSeries.X * uinv) ^ k *
                  (u ^ k *
                    (PowerSeries.derivative (R := R))^[k] (degSimsekPolySeries R n α lam)) := by
                rw [mul_pow, mul_pow]
                ring
        rw [hpow, one_add_C_mul_X_pow_mul_iterate_derivative_degSimsekPolySeries, Finset.mul_sum,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [PowerSeries.smul_eq_C_mul]
        calc
          PowerSeries.C (m.stirlingSecond k : R) * ((PowerSeries.X * uinv) ^ k *
              (PowerSeries.C ((n.choose j : R) * (k.factorial : R) * degSimsek j k α lam) *
                degSimsekPolySeries R (n - j) α lam))
            = PowerSeries.C ((m.stirlingSecond k : R) *
                ((n.choose j : R) * (k.factorial : R) * degSimsek j k α lam)) *
                (PowerSeries.X * uinv) ^ k * degSimsekPolySeries R (n - j) α lam := by
                rw [mul_left_comm ((PowerSeries.X * uinv) ^ k), ← mul_assoc (PowerSeries.C _),
                  ← map_mul]; ring
          _ = PowerSeries.C (n.choose j : R) *
                (PowerSeries.C ((m.stirlingSecond k : R) * (k.factorial : R) *
                  degSimsek j k α lam) *
                  (PowerSeries.X * uinv) ^ k) * degSimsekPolySeries R (n - j) α lam := by
                rw [← mul_assoc (PowerSeries.C (n.choose j : R)), ← map_mul]
                congr 3; ring
      rw [hk_swap, Finset.sum_comm, Finset.smul_sum]
    exact h1.trans Finset.sum_comm
  rw [hterm]
  simp only [PowerSeries.smul_eq_C_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

/-- Field form of the formal Boyadzhiev polynomial transformation for `degSimsekPolySeries`
using `(1 + PowerSeries.C α * PowerSeries.X)⁻¹`. -/
theorem degSimsekPolySeries_boyadzhievTransform_field
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (α lam : K) (P : Polynomial K) :
    PowerSeries.mk (fun m : ℕ ↦ degSimsek n m α lam * P.eval (m : K)) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : K) •
        (∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m •
          ∑ k ∈ Finset.range (m + 1),
            ((m.stirlingSecond k : K) * (k.factorial : K) * degSimsek j k α lam) •
              (PowerSeries.X * (1 + PowerSeries.C α * PowerSeries.X)⁻¹) ^ k) *
        degSimsekPolySeries K (n - j) α lam := by
  rw [← PowerSeries.invOfUnit_eq' (1 + PowerSeries.C α * PowerSeries.X) 1 (by simp)]
  exact degSimsekPolySeries_boyadzhievTransform n α lam P

private lemma boyadzhiev_degSimsek_iteratedDeriv_hyp
    (n : ℕ) (α lam : ℝ) {x : ℝ} (hx : |α * x| < 1) (k : ℕ) :
    HasSum (fun m : ℕ ↦
        degSimsek n (m + k) α lam * ((m + k).choose k : ℝ) * (k.factorial : ℝ) * x ^ m)
      (iteratedDeriv k (realDegSimsekPolyFun n α lam) x) := by
  let r : ℝ := if α = 0 then |x| + 1 else 1 / |α|
  have hrx : |x| < r := by
    by_cases hα : α = 0
    · simp only [r, hα, ↓reduceIte]; linarith
    · simp only [r, hα, ↓reduceIte, lt_div_iff₀' (abs_pos.mpr hα), ← abs_mul]; exact hx
  have hy_bound : ∀ y : ℝ, |y| < r → |α * y| < 1 := by
    intro y hy
    by_cases hα : α = 0
    · simp [hα]
    · simp only [r, hα, ↓reduceIte, lt_div_iff₀' (abs_pos.mpr hα), ← abs_mul] at hy; exact hy
  have hev :
      (fun y : ℝ ↦ ∑' m : ℕ, degSimsek n m α lam * y ^ m) =ᶠ[𝓝 x]
        realDegSimsekPolyFun n α lam := by
    filter_upwards [(isOpen_Iio.preimage (by fun_prop : Continuous fun y : ℝ ↦ |α * y|)).mem_nhds
      hx] with y hy
    exact tsum_degSimsek_mul_pow_real n α lam hy
  exact (hev.iteratedDeriv_eq k) ▸ Real.hasSum_iteratedDeriv_of_hasSum
    (fun y hy ↦ hasSum_degSimsek_mul_pow_real n α lam (hy_bound y hy)) hrx k

private lemma sum_stirlingSecond_iteratedDeriv_degSimsek_eq
    (n m : ℕ) (α lam x : ℝ) (hx : 0 < 1 + α * x) :
    (∑ k ∈ Finset.range (m + 1),
        (m.stirlingSecond k : ℝ) * iteratedDeriv k (realDegSimsekPolyFun n α lam) x * x ^ k) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        (∑ k ∈ Finset.range (m + 1),
          (m.stirlingSecond k : ℝ) * (x / (1 + α * x)) ^ k * (k.factorial : ℝ) *
            degSimsek j k α lam) *
        realDegSimsekPolyFun (n - j) α lam x := by
  have hinner :
      (∑ k ∈ Finset.range (m + 1),
          (m.stirlingSecond k : ℝ) * iteratedDeriv k (realDegSimsekPolyFun n α lam) x * x ^ k) =
        ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) *
            ((m.stirlingSecond k : ℝ) * (x / (1 + α * x)) ^ k * (k.factorial : ℝ) *
              degSimsek j k α lam) *
            realDegSimsekPolyFun (n - j) α lam x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_realDegSimsekPolyFun n k α lam hx, ← mul_assoc (m.stirlingSecond k : ℝ),
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_pow, one_div]; ring
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Real-analytic Boyadzhiev polynomial transformation for `degSimsek` on
$\lvert \alpha x \rvert < 1$:
$\sum_{m=0}^{\infty} y_{1, \alpha}^*(n, m; \lambda) P(m) x^m =
\sum_{j=0}^{n} \binom{n}{j} \left(\sum_{m=0}^{\deg P} ([X^m] P) \sum_{k=0}^{m}
S_2(m, k) \left(\frac{x}{1 + \alpha x}\right)^k k!\, y_{1, \alpha}^*(j, k; \lambda)\right)
\phi_{n - j}^*(x \mid \alpha, \lambda)$ (`HasSum` form). -/
theorem hasSum_degSimsek_mul_poly_pow_real
    (n : ℕ) (α lam : ℝ) {x : ℝ} (hx : |α * x| < 1) (P : Polynomial ℝ) :
    HasSum (fun m : ℕ ↦ degSimsek n m α lam * P.eval (m : ℝ) * x ^ m)
      (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        (∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m *
          ∑ k ∈ Finset.range (m + 1),
            (m.stirlingSecond k : ℝ) * (x / (1 + α * x)) ^ k * (k.factorial : ℝ) *
              degSimsek j k α lam) *
        realDegSimsekPolyFun (n - j) α lam x) := by
  have hboy := Real.hasSum_boyadzhievTransform_poly
    (b := fun m ↦ degSimsek n m α lam) (g := realDegSimsekPolyFun n α lam)
    (boyadzhiev_degSimsek_iteratedDeriv_hyp n α lam hx) P
  have hpos : 0 < 1 + α * x := by linarith [(abs_lt.mp hx).1]
  have hsum_eq :
      (∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m *
          ∑ k ∈ Finset.range (m + 1),
            (m.stirlingSecond k : ℝ) * iteratedDeriv k (realDegSimsekPolyFun n α lam) x * x ^ k) =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          (∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m *
            ∑ k ∈ Finset.range (m + 1),
              (m.stirlingSecond k : ℝ) * (x / (1 + α * x)) ^ k * (k.factorial : ℝ) *
                degSimsek j k α lam) *
          realDegSimsekPolyFun (n - j) α lam x := by
    simp_rw [sum_stirlingSecond_iteratedDeriv_degSimsek_eq n _ α lam x hpos, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← mul_assoc (P.coeff _), Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  rw [hsum_eq] at hboy
  exact hboy

/-- Real-analytic Boyadzhiev polynomial transformation for `degSimsek` on
$\lvert \alpha x \rvert < 1$ (`tsum` form). -/
theorem tsum_degSimsek_mul_poly_pow_real
    (n : ℕ) (α lam : ℝ) {x : ℝ} (hx : |α * x| < 1) (P : Polynomial ℝ) :
    ∑' m : ℕ, degSimsek n m α lam * P.eval (m : ℝ) * x ^ m =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        (∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m *
          ∑ k ∈ Finset.range (m + 1),
            (m.stirlingSecond k : ℝ) * (x / (1 + α * x)) ^ k * (k.factorial : ℝ) *
              degSimsek j k α lam) *
        realDegSimsekPolyFun (n - j) α lam x :=
  (hasSum_degSimsek_mul_poly_pow_real n α lam hx P).tsum_eq

/-- Real-analytic Boyadzhiev transformation for general Taylor-expandable functions
$f : \mathbb{R} \to \mathbb{R}$ on $\lvert \alpha x \rvert < 1$ (`HasSum` form). -/
theorem hasSum_degSimsek_mul_fun_pow_real
    (n : ℕ) (α lam : ℝ) {x : ℝ} (hx : |α * x| < 1) {f : ℝ → ℝ}
    (hf : ∀ m : ℕ,
      HasSum (fun r : ℕ ↦ (iteratedDeriv r f 0 / (r.factorial : ℝ)) * (m : ℝ) ^ r) (f m))
    (hsumm : Summable (fun p : (m : ℕ) × Fin (m + 1) × ℕ ↦
      |iteratedDeriv p.1 f 0 / (p.1.factorial : ℝ)| * (p.1.stirlingSecond p.2.1 : ℝ) *
        |degSimsek n (p.2.2 + p.2.1) α lam| * ((p.2.2 + p.2.1).choose p.2.1 : ℝ) *
        ((p.2.1 : ℕ).factorial : ℝ) * |x| ^ (p.2.2 + p.2.1))) :
    HasSum (fun m : ℕ ↦ degSimsek n m α lam * f m * x ^ m)
      (∑' m : ℕ, (iteratedDeriv m f 0 / (m.factorial : ℝ)) *
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          (∑ k ∈ Finset.range (m + 1),
            (m.stirlingSecond k : ℝ) * (x / (1 + α * x)) ^ k * (k.factorial : ℝ) *
              degSimsek j k α lam) *
          realDegSimsekPolyFun (n - j) α lam x) := by
  have hboy := Real.hasSum_boyadzhievTransform
    (b := fun m ↦ degSimsek n m α lam) (g := realDegSimsekPolyFun n α lam)
    (boyadzhiev_degSimsek_iteratedDeriv_hyp n α lam hx) hf hsumm
  have hpos : 0 < 1 + α * x := by linarith [(abs_lt.mp hx).1]
  have hsum_eq := tsum_congr (L := .unconditional _) fun m ↦
    congrArg ((iteratedDeriv m f 0 / (m.factorial : ℝ)) * ·)
      (sum_stirlingSecond_iteratedDeriv_degSimsek_eq n m α lam x hpos)
  rw [hsum_eq] at hboy
  exact hboy

/-- Real-analytic Boyadzhiev transformation for general Taylor-expandable functions
$f : \mathbb{R} \to \mathbb{R}$ on $\lvert \alpha x \rvert < 1$ (`tsum` form). -/
theorem tsum_degSimsek_mul_fun_pow_real
    (n : ℕ) (α lam : ℝ) {x : ℝ} (hx : |α * x| < 1) {f : ℝ → ℝ}
    (hf : ∀ m : ℕ,
      HasSum (fun r : ℕ ↦ (iteratedDeriv r f 0 / (r.factorial : ℝ)) * (m : ℝ) ^ r) (f m))
    (hsumm : Summable (fun p : (m : ℕ) × Fin (m + 1) × ℕ ↦
      |iteratedDeriv p.1 f 0 / (p.1.factorial : ℝ)| * (p.1.stirlingSecond p.2.1 : ℝ) *
        |degSimsek n (p.2.2 + p.2.1) α lam| * ((p.2.2 + p.2.1).choose p.2.1 : ℝ) *
        ((p.2.1 : ℕ).factorial : ℝ) * |x| ^ (p.2.2 + p.2.1))) :
    ∑' m : ℕ, degSimsek n m α lam * f m * x ^ m =
      ∑' m : ℕ, (iteratedDeriv m f 0 / (m.factorial : ℝ)) *
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          (∑ k ∈ Finset.range (m + 1),
            (m.stirlingSecond k : ℝ) * (x / (1 + α * x)) ^ k * (k.factorial : ℝ) *
              degSimsek j k α lam) *
          realDegSimsekPolyFun (n - j) α lam x :=
  (hasSum_degSimsek_mul_fun_pow_real n α lam hx hf hsumm).tsum_eq

/-- Split-sum form of the real-analytic Boyadzhiev transformation with outer binomial sum over
$j \in \{0, \dots, n\}$ when each $j$-indexed series over $m \in \mathbb{N}$ is summable. -/
theorem hasSum_degSimsek_mul_fun_pow_real_sum
    (n : ℕ) (α lam : ℝ) {x : ℝ} (hx : |α * x| < 1) {f : ℝ → ℝ}
    (hf : ∀ m : ℕ,
      HasSum (fun r : ℕ ↦ (iteratedDeriv r f 0 / (r.factorial : ℝ)) * (m : ℝ) ^ r) (f m))
    (hsumm : Summable (fun p : (m : ℕ) × Fin (m + 1) × ℕ ↦
      |iteratedDeriv p.1 f 0 / (p.1.factorial : ℝ)| * (p.1.stirlingSecond p.2.1 : ℝ) *
        |degSimsek n (p.2.2 + p.2.1) α lam| * ((p.2.2 + p.2.1).choose p.2.1 : ℝ) *
        ((p.2.1 : ℕ).factorial : ℝ) * |x| ^ (p.2.2 + p.2.1)))
    (hsumm_j : ∀ j ∈ Finset.range (n + 1), Summable (fun m : ℕ ↦
      (iteratedDeriv m f 0 / (m.factorial : ℝ)) *
        ∑ k ∈ Finset.range (m + 1),
          (m.stirlingSecond k : ℝ) * (x / (1 + α * x)) ^ k * (k.factorial : ℝ) *
            degSimsek j k α lam)) :
    HasSum (fun m : ℕ ↦ degSimsek n m α lam * f m * x ^ m)
      (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        (∑' m : ℕ, (iteratedDeriv m f 0 / (m.factorial : ℝ)) *
          ∑ k ∈ Finset.range (m + 1),
            (m.stirlingSecond k : ℝ) * (x / (1 + α * x)) ^ k * (k.factorial : ℝ) *
              degSimsek j k α lam) *
        realDegSimsekPolyFun (n - j) α lam x) := by
  refine (hasSum_degSimsek_mul_fun_pow_real n α lam hx hf hsumm).trans_eq ?_
  have hterm :
      (fun m : ℕ ↦ (iteratedDeriv m f 0 / (m.factorial : ℝ)) *
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          (∑ k ∈ Finset.range (m + 1),
            (m.stirlingSecond k : ℝ) * (x / (1 + α * x)) ^ k * (k.factorial : ℝ) *
              degSimsek j k α lam) *
          realDegSimsekPolyFun (n - j) α lam x) =
        fun m : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) *
            ((iteratedDeriv m f 0 / (m.factorial : ℝ)) *
              ∑ k ∈ Finset.range (m + 1),
                (m.stirlingSecond k : ℝ) * (x / (1 + α * x)) ^ k * (k.factorial : ℝ) *
                  degSimsek j k α lam) *
            realDegSimsekPolyFun (n - j) α lam x := by
    ext m; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_eq := (hasSum_sum fun j hj ↦
    ((hsumm_j j hj).hasSum.mul_left (n.choose j : ℝ)).mul_right
      (realDegSimsekPolyFun (n - j) α lam x)).tsum_eq
  rw [hterm, hsum_eq]

end HigherDerivativesAndBoyadzhiev

/-! ### 3. Non-vacuity and full-series Boyadzhiev witness -/

section Witness

private noncomputable def witnessExp : ℝ → ℝ := Real.exp

private lemma witnessExp_eq : witnessExp = Real.exp := rfl

attribute [irreducible] witnessExp

private lemma degenerateDescFactorial_neg_abs_le_factorial
    (r : ℕ) {α : ℝ} (hα : |α| ≤ 1) :
    degenerateDescFactorial (-|α|) 1 r ≤ (r.factorial : ℝ) := by
  induction r with
  | zero => rw [degenerateDescFactorial_zero, Nat.factorial_zero, Nat.cast_one]
  | succ r ih =>
    rw [degenerateDescFactorial_succ, Nat.factorial_succ]
    push_cast
    have h1 : 1 - (r : ℝ) * (-|α|) ≤ (r : ℝ) + 1 := by
      have hk : (r : ℝ) * |α| ≤ (r : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg r)
      linarith
    have hnn : 0 ≤ 1 - (r : ℝ) * (-|α|) := by
      linarith [mul_nonneg (Nat.cast_nonneg r) (abs_nonneg α)]
    calc
      degenerateDescFactorial (-|α|) 1 r * (1 - (r : ℝ) * (-|α|))
        ≤ (r.factorial : ℝ) * ((r : ℝ) + 1) := mul_le_mul ih h1 hnn (by positivity)
      _ = ((r : ℝ) + 1) * (r.factorial : ℝ) := by ring

private lemma abs_degSimsek_le_of_abs_le_one
    (n r : ℕ) {α : ℝ} (hα : |α| ≤ 1) (lam : ℝ) :
    |degSimsek n r α lam| ≤ (r : ℝ) ^ n * (1 + |lam|) ^ r := by
  rw [degSimsek_def, map_inv₀, map_natCast, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg r.factorial))]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg r.factorial))) ?_
  have hinner :
      ∑ l ∈ Finset.range (r + 1),
          |∑ j ∈ Finset.range (l + 1),
            (l.choose j : ℝ) * α ^ (r - l) * (Nat.signedStirlingFirst r l : ℝ) *
              lam ^ j * (j : ℝ) ^ n| ≤
        ∑ l ∈ Finset.range (r + 1),
          (Nat.stirlingFirst r l : ℝ) * |α| ^ (r - l) * ((r : ℝ) ^ n * (1 + |lam|) ^ r) := by
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm :
        ∑ j ∈ Finset.range (l + 1),
            |(l.choose j : ℝ) * α ^ (r - l) * (Nat.signedStirlingFirst r l : ℝ) *
              lam ^ j * (j : ℝ) ^ n| ≤
          ∑ j ∈ Finset.range (l + 1),
            (Nat.stirlingFirst r l : ℝ) * |α| ^ (r - l) *
              ((r : ℝ) ^ n * ((l.choose j : ℝ) * |lam| ^ j * (1 : ℝ) ^ (l - j))) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjr : j ≤ r := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hlr
      have hcf : |(l.choose j : ℝ)| = (l.choose j : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have hjf : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have hst : |(Nat.signedStirlingFirst r l : ℝ)| = (Nat.stirlingFirst r l : ℝ) := by
        rw [Nat.signedStirlingFirst_def]; push_cast
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
      simp only [abs_mul, abs_pow, hcf, hjf, hst, one_pow, mul_one]
      have hpow : (j : ℝ) ^ n ≤ (r : ℝ) ^ n := by gcongr
      calc
        (l.choose j : ℝ) * |α| ^ (r - l) * (Nat.stirlingFirst r l : ℝ) * |lam| ^ j * (j : ℝ) ^ n
          ≤ (l.choose j : ℝ) * |α| ^ (r - l) * (Nat.stirlingFirst r l : ℝ) * |lam| ^ j *
              (r : ℝ) ^ n := by gcongr
        _ = (Nat.stirlingFirst r l : ℝ) * |α| ^ (r - l) *
              ((r : ℝ) ^ n * ((l.choose j : ℝ) * |lam| ^ j)) := by ring
    refine le_trans hterm ?_
    have hbin :
        ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * |lam| ^ j * (1 : ℝ) ^ (l - j) =
          (1 + |lam|) ^ l := by
      rw [add_comm 1 |lam|, add_pow]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← Finset.mul_sum, ← Finset.mul_sum, hbin]
    have hpow : (1 + |lam|) ^ l ≤ (1 + |lam|) ^ r :=
      pow_le_pow_right₀ (by linarith [abs_nonneg lam]) hlr
    gcongr
  refine le_trans (mul_le_mul_of_nonneg_left hinner
    (inv_nonneg.mpr (Nat.cast_nonneg r.factorial))) ?_
  rw [← Finset.sum_mul]
  have hst_sum :
      ∑ l ∈ Finset.range (r + 1), (Nat.stirlingFirst r l : ℝ) * |α| ^ (r - l) =
        degenerateDescFactorial (-|α|) 1 r := by
    rw [degenerateDescFactorial_eq_sum_degenerateStirlingFirst]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
    push_cast; rw [one_pow, mul_one, neg_pow |α|]
    have hsq : (-1 : ℝ) ^ (r - l) * (-1 : ℝ) ^ (r - l) = 1 := by rw [← mul_pow]; simp
    calc
      (Nat.stirlingFirst r l : ℝ) * |α| ^ (r - l)
        = (Nat.stirlingFirst r l : ℝ) * |α| ^ (r - l) *
            ((-1 : ℝ) ^ (r - l) * (-1 : ℝ) ^ (r - l)) := by rw [hsq, mul_one]
      _ = (-1 : ℝ) ^ (r - l) * (Nat.stirlingFirst r l : ℝ) *
            ((-1 : ℝ) ^ (r - l) * |α| ^ (r - l)) := by ring
  rw [hst_sum, ← mul_assoc]
  have hfac1 : (r.factorial : ℝ)⁻¹ * degenerateDescFactorial (-|α|) 1 r ≤ 1 := by
    rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r)), mul_one]
    exact degenerateDescFactorial_neg_abs_le_factorial r hα
  have hnonneg : (0 : ℝ) ≤ (r : ℝ) ^ n * (1 + |lam|) ^ r :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg r) n) (pow_nonneg (by linarith [abs_nonneg lam]) r)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac1 hnonneg

private lemma summable_witness_stirling_pair :
    Summable (fun kd : ℕ × ℕ ↦
      ((kd.2 + kd.1).stirlingSecond kd.1 : ℝ) / ((kd.2 + kd.1).factorial : ℝ) *
        (kd.1.factorial : ℝ) * (1 / 2 : ℝ) ^ kd.1) := by
  have hfull : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ (n.stirlingSecond k : ℝ) / (n.factorial : ℝ))
        ((Real.exp 1 - 1) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    simpa only [one_pow, mul_one] using Real.hasSum_stirlingSecond_div_factorial k 1
  have hrow : ∀ k : ℕ,
      HasSum (fun d : ℕ ↦
          ((d + k).stirlingSecond k : ℝ) / ((d + k).factorial : ℝ) *
            (k.factorial : ℝ) * (1 / 2 : ℝ) ^ k)
        ((((Real.exp 1 - 1) ^ k / (k.factorial : ℝ)) -
          ∑ i ∈ Finset.range k, (i.stirlingSecond k : ℝ) / (i.factorial : ℝ)) *
          (k.factorial : ℝ) * (1 / 2 : ℝ) ^ k) := fun k ↦
    (((hasSum_nat_add_iff' k).mpr (hfull k)).mul_right (k.factorial : ℝ)).mul_right
      ((1 / 2 : ℝ) ^ k)
  have hr_nn : 0 ≤ (Real.exp 1 - 1) / 2 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  have hr_lt : (Real.exp 1 - 1) / 2 < 1 := by
    have := Real.exp_one_lt_three; linarith
  refine (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr
    ⟨fun k ↦ (hrow k).summable, Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one hr_nn hr_lt)⟩
  rw [(hrow k).tsum_eq]
  have hsub :
      (Real.exp 1 - 1) ^ k / (k.factorial : ℝ) -
          ∑ i ∈ Finset.range k, (i.stirlingSecond k : ℝ) / (i.factorial : ℝ) ≤
        (Real.exp 1 - 1) ^ k / (k.factorial : ℝ) :=
    sub_le_self _ (Finset.sum_nonneg fun i _ ↦ by positivity)
  have hmul :
      (((Real.exp 1 - 1) ^ k / (k.factorial : ℝ)) -
          ∑ i ∈ Finset.range k, (i.stirlingSecond k : ℝ) / (i.factorial : ℝ)) *
          (k.factorial : ℝ) * (1 / 2 : ℝ) ^ k ≤
        ((Real.exp 1 - 1) ^ k / (k.factorial : ℝ)) * (k.factorial : ℝ) * (1 / 2 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub (by positivity)) (by positivity)
  refine hmul.trans_eq ?_
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hkf]; rw [← mul_pow]; ring

private lemma summable_witness_boyadzhiev {f : ℝ → ℝ} (hf0 : ∀ m : ℕ, |iteratedDeriv m f 0| ≤ 1)
    (j : ℕ) (hj : j ≤ 1) :
    Summable (fun p : (m : ℕ) × Fin (m + 1) × ℕ ↦
      |iteratedDeriv p.1 f 0 / (p.1.factorial : ℝ)| * (p.1.stirlingSecond p.2.1 : ℝ) *
        |degSimsek j (p.2.2 + p.2.1) (1 : ℝ) 1| * ((p.2.2 + p.2.1).choose p.2.1 : ℝ) *
        ((p.2.1 : ℕ).factorial : ℝ) * |(1 / 16 : ℝ)| ^ (p.2.2 + p.2.1)) := by
  let φ : ((m : ℕ) × Fin (m + 1) × ℕ) → (ℕ × ℕ) × ℕ :=
    fun p ↦ ((p.2.1, p.1 - p.2.1), p.2.2)
  have hφ : Function.Injective φ := by
    rintro ⟨m₁, ⟨k₁, hk₁⟩, d₁⟩ ⟨m₂, ⟨k₂, hk₂⟩, d₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, hd⟩, rfl⟩
    have hm : m₁ = m₂ := by
      have h1 : m₁ - k₁ + k₁ = m₁ := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk₁)
      have h2 : m₂ - k₁ + k₁ = m₂ := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk₂)
      omega
    subst hm; rfl
  have hprod :
      Summable (fun q : (ℕ × ℕ) × ℕ ↦
        (((q.1.2 + q.1.1).stirlingSecond q.1.1 : ℝ) / ((q.1.2 + q.1.1).factorial : ℝ) *
          (q.1.1.factorial : ℝ) * (1 / 2 : ℝ) ^ q.1.1) * (1 / 2 : ℝ) ^ q.2) :=
    summable_witness_stirling_pair.mul_of_nonneg
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine (hprod.comp_injective hφ).of_nonneg_of_le (fun _ ↦ by positivity) ?_
  rintro ⟨m, ⟨k, hk⟩, d⟩
  have hm : m - k + k = m := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)
  have hch : ((d + k).choose k : ℝ) ≤ (2 : ℝ) ^ (d + k) := by
    have hch2 : (d + k).choose k ≤ 2 ^ (d + k) := by
      rw [← Nat.sum_range_choose (d + k)]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_left k d)))
    exact_mod_cast hch2
  have hdeg : |degSimsek j (d + k) (1 : ℝ) 1| ≤ (4 : ℝ) ^ (d + k) := by
    have hle := abs_degSimsek_le_of_abs_le_one j (d + k) (by norm_num : |(1 : ℝ)| ≤ 1) (1 : ℝ)
    have h11 : (1 + |(1 : ℝ)|) ^ (d + k) = (2 : ℝ) ^ (d + k) := by norm_num
    have hrj : ((d + k : ℕ) : ℝ) ^ j ≤ (2 : ℝ) ^ (d + k) := by
      have h2r : ((d + k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d + k) := by
        exact_mod_cast Nat.lt_two_pow_self.le
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · simp [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)]
      · simpa using h2r
    calc
      |degSimsek j (d + k) (1 : ℝ) 1|
        ≤ ((d + k : ℕ) : ℝ) ^ j * (1 + |(1 : ℝ)|) ^ (d + k) := hle
      _ ≤ (2 : ℝ) ^ (d + k) * (2 : ℝ) ^ (d + k) := by rw [h11]; gcongr
      _ = (4 : ℝ) ^ (d + k) := by rw [← mul_pow]; norm_num
  have hpow16 : |(1 / 16 : ℝ)| ^ (d + k) = (1 / 16 : ℝ) ^ (d + k) := by
    rw [abs_of_nonneg (by norm_num)]
  have hpow_le : (4 : ℝ) ^ (d + k) * (2 : ℝ) ^ (d + k) * (1 / 16 : ℝ) ^ (d + k) =
      (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d := by
    rw [← mul_pow, ← mul_pow, show (4 : ℝ) * 2 * (1 / 16) = 1 / 2 by norm_num, add_comm d k,
      pow_add]
  have hm_abs : |(m.factorial : ℝ)| = (m.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  have hder : |iteratedDeriv m f 0 / (m.factorial : ℝ)| ≤ 1 / (m.factorial : ℝ) := by
    rw [abs_div, hm_abs]
    exact div_le_div_of_nonneg_right (hf0 m) (Nat.cast_nonneg m.factorial)
  simp only [Function.comp_apply]
  rw [hpow16]
  have hle1 :
      |iteratedDeriv m f 0 / (m.factorial : ℝ)| * (m.stirlingSecond k : ℝ) *
          |degSimsek j (d + k) (1 : ℝ) 1| * ((d + k).choose k : ℝ) *
          (k.factorial : ℝ) * (1 / 16 : ℝ) ^ (d + k) ≤
        (1 / (m.factorial : ℝ) * (m.stirlingSecond k : ℝ) * (k.factorial : ℝ)) *
          ((4 : ℝ) ^ (d + k) * (2 : ℝ) ^ (d + k) * (1 / 16 : ℝ) ^ (d + k)) := by
    have hrewrite :
        |iteratedDeriv m f 0 / (m.factorial : ℝ)| * (m.stirlingSecond k : ℝ) *
            |degSimsek j (d + k) (1 : ℝ) 1| * ((d + k).choose k : ℝ) *
            (k.factorial : ℝ) * (1 / 16 : ℝ) ^ (d + k) =
          (|iteratedDeriv m f 0 / (m.factorial : ℝ)| * (m.stirlingSecond k : ℝ) *
              (k.factorial : ℝ)) *
            (|degSimsek j (d + k) (1 : ℝ) 1| * ((d + k).choose k : ℝ) *
              (1 / 16 : ℝ) ^ (d + k)) := by ring
    rw [hrewrite]; gcongr
  refine hle1.trans_eq ?_
  rw [hpow_le]; simp only [φ, hm]; ring

/-- Non-vacuity and full-series Boyadzhiev witness on $\mathbb{Q}\llbracket X \rrbracket$ and
$\mathbb{R}$: exhibits nontriviality of $\mathbb{Q}\llbracket X \rrbracket$ and $\mathbb{R}$,
exact formal factorization of $\phi_1^*(X \mid 2, 3)$, repaired integral evaluation at
$(n, \alpha, \lambda, x) = (1, 1, 1, 1/2)$, and joint satisfaction of all hypotheses of both
`hasSum_degSimsek_mul_fun_pow_real` and `hasSum_degSimsek_mul_fun_pow_real_sum` on `Real.exp` at
$(n, \alpha, \lambda, x) = (1, 1, 1, 1/16)$. -/
theorem exists_degSimsek_generating_witness :
    Nontrivial ℚ⟦X⟧ ∧ Nontrivial ℝ ∧
      PowerSeries.coeff 2 (degSimsekPolySeries ℚ 1 2 3) = 9 ∧
      ∫ y in (0 : ℝ)..(1 / 2), (∑' k : ℕ, degSimsek 1 k (1 : ℝ) 1 * y ^ k) =
        (9 / 8 : ℝ) * Real.log (3 / 2) - 19 / 72 ∧
      HasSum (fun m : ℕ ↦ degSimsek 1 m (1 : ℝ) 1 * Real.exp m * (1 / 16 : ℝ) ^ m)
        (∑ j ∈ Finset.range 2, ((1 : ℕ).choose j : ℝ) *
          (∑' m : ℕ, (iteratedDeriv m Real.exp 0 / (m.factorial : ℝ)) *
            ∑ k ∈ Finset.range (m + 1),
              (m.stirlingSecond k : ℝ) * ((1 / 16 : ℝ) / (1 + 1 * (1 / 16))) ^ k *
                (k.factorial : ℝ) * degSimsek j k (1 : ℝ) 1) *
          realDegSimsekPolyFun (1 - j) (1 : ℝ) 1 (1 / 16)) := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [degSimsekPolySeries_eq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.stirlingSecond_succ_zero,
      Nat.cast_zero, zero_mul, map_zero, Nat.stirlingSecond_self, Nat.cast_one, pow_one,
      one_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_degLog_succ, PowerSeries.coeff_degExp,
      degenerateDescFactorial_zero, degenerateDescFactorial_one, Algebra.smul_def]
    norm_num [Nat.factorial]
  · have hrep := integral_tsum_degSimsek_mul_pow_real 1 (α := 1) (by norm_num) (lam := 1)
      (by norm_num) uIcc_zero_half_abs_lt_one
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hrep
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_self,
      Nat.sub_self, tsum_degSimsek_zero_one_half, tsum_degSimsek_one_one_half] at hrep
    have hdiv : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
    rw [hdiv, apostolEulerNumber_half_zero_tr, apostolEulerNumber_half_one_tr] at hrep
    linarith
  · have hexp_deriv : ∀ n : ℕ, iteratedDeriv n witnessExp = witnessExp := fun n ↦ by
      rw [witnessExp_eq, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
    have hf0 : ∀ m : ℕ, |iteratedDeriv m witnessExp 0| ≤ 1 := fun m ↦ by
      rw [hexp_deriv m, witnessExp_eq, Real.exp_zero, abs_one]
    have hf : ∀ m : ℕ,
        HasSum (fun r : ℕ ↦ (iteratedDeriv r witnessExp 0 / (r.factorial : ℝ)) * (m : ℝ) ^ r)
          (witnessExp m) := fun m ↦ by
      have h : HasSum (fun r : ℕ ↦ (m : ℝ) ^ r / (r.factorial : ℝ)) (Real.exp m) := by
        simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (m : ℝ)
      exact witnessExp_eq ▸ h.congr_fun fun r ↦ by
        rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]; ring
    have hsumm := summable_witness_boyadzhiev hf0 1 le_rfl
    have hsumm_j : ∀ j ∈ Finset.range 2, Summable (fun m : ℕ ↦
        (iteratedDeriv m witnessExp 0 / (m.factorial : ℝ)) *
          ∑ k ∈ Finset.range (m + 1),
            (m.stirlingSecond k : ℝ) * ((1 / 16 : ℝ) / (1 + 1 * (1 / 16))) ^ k *
              (k.factorial : ℝ) * degSimsek j k (1 : ℝ) 1) := by
      intro j hj
      have hj1 : j ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsig := summable_witness_boyadzhiev hf0 j hj1
      have hrow : ∀ m : ℕ, Summable (fun q : Fin (m + 1) × ℕ ↦
          |iteratedDeriv m witnessExp 0 / (m.factorial : ℝ)| * (m.stirlingSecond q.1 : ℝ) *
            |degSimsek j (q.2 + q.1) (1 : ℝ) 1| * ((q.2 + q.1).choose q.1 : ℝ) *
            ((q.1 : ℕ).factorial : ℝ) * |(1 / 16 : ℝ)| ^ (q.2 + q.1)) :=
        fun m ↦ hsig.sigma_factor m
      refine Summable.of_norm_bounded hsig.sigma fun m ↦ ?_
      have hbound_m :
          ‖(iteratedDeriv m witnessExp 0 / (m.factorial : ℝ)) *
              ∑ k ∈ Finset.range (m + 1),
                (m.stirlingSecond k : ℝ) * ((1 / 16 : ℝ) / (1 + 1 * (1 / 16))) ^ k *
                  (k.factorial : ℝ) * degSimsek j k (1 : ℝ) 1‖ ≤
            ∑ k : Fin (m + 1),
              |iteratedDeriv m witnessExp 0 / (m.factorial : ℝ)| * (m.stirlingSecond k : ℝ) *
                |degSimsek j (0 + (k : ℕ)) (1 : ℝ) 1| * ((0 + (k : ℕ)).choose (k : ℕ) : ℝ) *
                ((k : ℕ).factorial : ℝ) * |(1 / 16 : ℝ)| ^ (0 + (k : ℕ)) := by
        rw [Real.norm_eq_abs, abs_mul]
        refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _))
          ?_
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hkf : |((k : ℕ).factorial : ℝ)| = ((k : ℕ).factorial : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        have hstf : |(m.stirlingSecond k : ℝ)| = (m.stirlingSecond k : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one, abs_mul, abs_pow, hkf, hstf]
        have hpow_le :
            |(1 / 16 : ℝ) / (1 + 1 * (1 / 16))| ^ (k : ℕ) ≤ |(1 / 16 : ℝ)| ^ (k : ℕ) :=
          pow_le_pow_left₀ (abs_nonneg _) (by norm_num) (k : ℕ)
        have hle_k :
            |iteratedDeriv m witnessExp 0 / (m.factorial : ℝ)| *
                ((m.stirlingSecond k : ℝ) * |(1 / 16 : ℝ) / (1 + 1 * (1 / 16))| ^ (k : ℕ) *
                  ((k : ℕ).factorial : ℝ) * |degSimsek j k (1 : ℝ) 1|) ≤
              |iteratedDeriv m witnessExp 0 / (m.factorial : ℝ)| *
                ((m.stirlingSecond k : ℝ) * |(1 / 16 : ℝ)| ^ (k : ℕ) *
                  ((k : ℕ).factorial : ℝ) * |degSimsek j k (1 : ℝ) 1|) := by gcongr
        exact hle_k.trans_eq (by ring)
      have hcol : ∀ k : Fin (m + 1), Summable (fun d : ℕ ↦
          |iteratedDeriv m witnessExp 0 / (m.factorial : ℝ)| * (m.stirlingSecond k : ℝ) *
            |degSimsek j (d + (k : ℕ)) (1 : ℝ) 1| * ((d + (k : ℕ)).choose (k : ℕ) : ℝ) *
            ((k : ℕ).factorial : ℝ) * |(1 / 16 : ℝ)| ^ (d + (k : ℕ))) := fun k ↦
        (hrow m).comp_injective (i := fun d : ℕ ↦ ((k, d) : Fin (m + 1) × ℕ)) fun d₁ d₂ h ↦ by
          simpa using h
      refine le_trans hbound_m ?_
      rw [(hrow m).tsum_prod' hcol, tsum_fintype (L := .unconditional _)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact le_hasSum (hcol k).hasSum 0 fun d _ ↦ by positivity
    simpa only [witnessExp_eq] using
      hasSum_degSimsek_mul_fun_pow_real_sum (f := witnessExp) 1 1 1 (by norm_num) hf hsumm hsumm_j

end Witness

end Papers.arxiv_2508_11720
