module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Lee, Daniel Appelö, "High-Order
   Hermite Optimization: Fast and Exact Gradient Computation in Open-Loop Quantum Optimal
   Control using a Discrete Adjoint Approach", arXiv:2505.09857,
   https://arxiv.org/abs/2505.09857, DOI: https://doi.org/10.1016/j.jcp.2026.114697. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ExpRationalOrder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Two-Point Obreshkov–Hermite Interpolation, Quadrature, and Remainder Theory

Obreshkov–Hermite coefficients `c_j^{pq} = \binom{p}{j} / \binom{p + q}{j}` and their exact bridge
to `PaperLib.NumericalAnalysis.Approximation.padeExpOmega`, the Darboux–Obreshkov Peano integral
remainder identity, polynomial exactness through degree `p + q`, the Euler Beta integral and sharp
`O(|Δt|^{p+q+1})` local truncation error bound, and explicit two-point generalized Lagrange
(Hermite) basis polynomials `\lagP_{0,j}, \lagP_{1,j}` on `[0, 1]` and `[t₀, t₀ + Δt]` with
uniqueness in `Polynomial.degreeLT ℝ (p + q)` and exact quadrature weights.

## Main declarations
* `hermiteCoeff`, `hermiteCoeff_eq_factorial_div`, `hermiteCoeff_div_factorial_eq_padeExpOmega`:
  Obreshkov–Hermite coefficients and exact identification `c_j^{pq} / j! = padeExpOmega q p j`.
* `hermite_darboux_remainder`, `hermite_step_exact_of_natDegree_le`,
  `integral_pow_mul_one_sub_pow`, `abs_hermite_truncation_error_le`: Darboux–Obreshkov integral
  remainder for the `(p, q)` two-point Hermite step, degree-`p + q` polynomial exactness, Euler Beta
  integral, and sharp `|Δt|^{p+q+1} p! q! / ((p+q)! (p+q+1)!)` local truncation error bound.
* `unitHermiteBasisLeft`, `unitHermiteBasisRight`, `hermiteBasisLeft`, `hermiteBasisRight`,
  `hermite_interpolant_unique`, `integral_hermiteBasisLeft`, `integral_hermiteBasisRight`:
  explicit two-point Hermite basis polynomials on `[0, 1]` and `[t₀, t₀ + Δt]`, Kronecker
  derivative conditions, uniqueness in `Polynomial.degreeLT ℝ (p + q)`, and exact quadrature
  integrals.

## Source correspondence
Corresponds to Section 3.1 (Eq. (12), lines 379–402) of `arXiv:2505.09857`
(`revised_manuscript.tex`):
* `hermiteCoeff`, `hermiteCoeff_pos`, `hermiteCoeff_eq_factorial_div`,
  `hermiteCoeff_div_factorial_eq_padeExpOmega`.
* `hermite_darboux_remainder`, `hermite_step_exact_of_natDegree_le`,
  `integral_pow_mul_one_sub_pow`, `abs_hermite_truncation_error_le`.
* `unitHermiteBasisLeft`, `unitHermiteBasisRight`, `hermiteBasisLeft`, `hermiteBasisRight`,
  `iteratedDeriv_hermiteBasisLeft`, `iteratedDeriv_hermiteBasisRight`,
  `hermite_interpolant_unique`, `integral_hermiteBasisLeft`, `integral_hermiteBasisRight`.
-/

public section
noncomputable section

open scoped Nat Polynomial

namespace Papers.arxiv_2505_09857

section HermiteInterpolation

/-- Obreshkov–Hermite coefficient `c_j^{pq} = \binom{p}{j} / \binom{p + q}{j}`. -/
def hermiteCoeff (p q j : ℕ) : ℝ := (p.choose j : ℝ) / ((p + q).choose j : ℝ)

/-- Definitional expansion of `hermiteCoeff`. -/
theorem hermiteCoeff_def (p q j : ℕ) :
    hermiteCoeff p q j = (p.choose j : ℝ) / ((p + q).choose j : ℝ) := by rfl

@[simp, grind =] theorem hermiteCoeff_zero_right (p q : ℕ) : hermiteCoeff p q 0 = 1 := by
  simp [hermiteCoeff_def]

/-- Vanishing `c_j^{pq} = 0` for `j > p`. -/
theorem hermiteCoeff_of_gt {p q j : ℕ} (hj : p < j) : hermiteCoeff p q j = 0 := by
  rw [hermiteCoeff_def, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_div]

/-- Strict positivity `0 < c_j^{pq}` for `j ≤ p`. -/
theorem hermiteCoeff_pos {p q j : ℕ} (hj : j ≤ p) : 0 < hermiteCoeff p q j := by
  have h1 : (0 : ℝ) < (p.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have h2 : (0 : ℝ) < ((p + q).choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [hermiteCoeff_def]; positivity

/-- Nonnegativity `0 ≤ c_j^{pq}` for all `p, q, j : ℕ`. -/
theorem hermiteCoeff_nonneg (p q j : ℕ) : 0 ≤ hermiteCoeff p q j :=
  if hj : j ≤ p then (hermiteCoeff_pos hj).le else (hermiteCoeff_of_gt (lt_of_not_ge hj)).ge

/-- Closed factorial formula `c_j^{pq} = p! (p + q - j)! / ((p + q)! (p - j)!)` for `j ≤ p`. -/
theorem hermiteCoeff_eq_factorial_div {p q j : ℕ} (hj : j ≤ p) :
    hermiteCoeff p q j = ((p ! * (p + q - j)! : ℕ) : ℝ) / (((p + q)! * (p - j)! : ℕ) : ℝ) := by
  have hp : (p.choose j : ℝ) * (j ! : ℝ) * ((p - j)! : ℝ) = (p ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hpq : ((p + q).choose j : ℝ) * (j ! : ℝ) * ((p + q - j)! : ℝ) = ((p + q)! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ p + q)
  have hch : ((p + q).choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hf1 : ((p + q)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((p - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hermiteCoeff_def]; push_cast; field_simp [hch, hf1, hf2]; rw [← hp, ← hpq]; ring

/-- Exact bridge `c_j^{pq} / j! = PaperLib.NumericalAnalysis.Approximation.padeExpOmega q p j`. -/
theorem hermiteCoeff_div_factorial_eq_padeExpOmega (p q j : ℕ) :
    hermiteCoeff p q j / (j ! : ℝ) =
      (PaperLib.NumericalAnalysis.Approximation.padeExpOmega q p j : ℝ) := by
  rw [PaperLib.NumericalAnalysis.Approximation.padeExpOmega_def]
  split_ifs with hj
  · have hp : (p.choose j : ℝ) * (j ! : ℝ) * ((p - j)! : ℝ) = (p ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    have hf1 : ((p + q)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((p - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hermiteCoeff_eq_factorial_div hj, show q + p = p + q by omega]
    push_cast; field_simp [hf1, hf2, hf3]; rw [← hp]; ring
  · rw [hermiteCoeff_of_gt (lt_of_not_ge hj), zero_div, Rat.cast_zero]

lemma poly_contDiff (P : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t ↦ P.eval t) := by
  have heq : (fun t ↦ P.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i :=
    funext fun t ↦ P.eval_eq_sum_range t
  rw [heq]; exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

lemma iteratedDeriv_eval_poly (P : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun s ↦ P.eval s) x = (Polynomial.derivative^[k] P).eval x := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    have hd : deriv (fun s ↦ P.eval s) = fun s ↦ P.derivative.eval s :=
      funext fun s ↦ (P.hasDerivAt s).deriv
    rw [iteratedDeriv_succ', hd, ih P.derivative, Function.iterate_succ_apply]

lemma iteratedDeriv_eval_poly_zero (P : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun s ↦ P.eval s) 0 = (k ! : ℝ) * P.coeff k := by
  rw [iteratedDeriv_eval_poly, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]

lemma derivative_iterate_C_mul (c : ℝ) (P : ℝ[X]) (k : ℕ) :
    Polynomial.derivative^[k] (Polynomial.C c * P) =
      Polynomial.C c * Polynomial.derivative^[k] P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_C_mul, ih, Function.iterate_succ_apply]

lemma derivative_iterate_sub (P₁ P₂ : ℝ[X]) (k : ℕ) :
    Polynomial.derivative^[k] (P₁ - P₂) =
      Polynomial.derivative^[k] P₁ - Polynomial.derivative^[k] P₂ := by
  induction k generalizing P₁ P₂ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_sub, ih, Function.iterate_succ_apply,
      Function.iterate_succ_apply]

lemma derivative_iterate_comp_linear (P : ℝ[X]) (a b : ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (P.comp (Polynomial.C a + Polynomial.C b * Polynomial.X)) =
      Polynomial.C (b ^ k) *
        (Polynomial.derivative^[k] P).comp (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    have h1 : (P.comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).derivative =
        Polynomial.C b * P.derivative.comp (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
      rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, mul_comm]
    rw [Function.iterate_succ_apply, h1, derivative_iterate_C_mul, ih P.derivative,
      ← mul_assoc, ← Polynomial.C_mul, pow_succ', Function.iterate_succ_apply]

private lemma iteratedDeriv_comp_affine {w : ℝ → ℝ} {N : ℕ} (hw : ContDiff ℝ (N : ℕ) w)
    (t₀ Δt : ℝ) {k : ℕ} (hk : k ≤ N) (s : ℝ) :
    iteratedDeriv k (fun u ↦ w (t₀ + u * Δt)) s = Δt ^ k * iteratedDeriv k w (t₀ + s * Δt) := by
  have hw_k : ContDiff ℝ (k : ℕ) (fun x ↦ w (t₀ + x)) :=
    (hw.of_le (Nat.cast_le.mpr hk)).comp (contDiff_const.add contDiff_id)
  have hfun : (fun u ↦ w (t₀ + u * Δt)) = fun u ↦ (fun x ↦ w (t₀ + x)) (Δt * u) :=
    funext fun u ↦ by ring_nf
  rw [hfun, iteratedDeriv_comp_const_mul hw_k Δt]; dsimp only
  rw [iteratedDeriv_comp_const_add, mul_comm Δt s]

lemma integral_poly_mul_iteratedDeriv {m : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ m)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (m + 1 : ℕ) g) :
    ∫ s in (0 : ℝ)..1, P.eval s * iteratedDeriv (m + 1) g s =
      (∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - j) * (Polynomial.derivative^[m - j] P).eval 1 * iteratedDeriv j g 1) -
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - j) * (Polynomial.derivative^[m - j] P).eval 0 * iteratedDeriv j g 0 := by
  have hP_top : Polynomial.derivative^[m + 1] P = 0 := by
    ext k; rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
  let F : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ (m - j) * (Polynomial.derivative^[m - j] P).eval s * iteratedDeriv j g s
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (P.eval s * iteratedDeriv (m + 1) g s) s := fun s ↦ by
    have hsum := HasDerivAt.fun_sum (u := Finset.range (m + 1)) fun j hj ↦ by
      have hgj : HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g s) s := by
        rw [iteratedDeriv_succ]
        exact (hg.differentiable_iteratedDeriv j
          (Nat.cast_lt.mpr (Finset.mem_range.mp hj))).differentiableAt.hasDerivAt
      have hpj : HasDerivAt (fun u ↦ (Polynomial.derivative^[m - j] P).eval u)
          ((Polynomial.derivative^[m - j + 1] P).eval s) s := by
        rw [Function.iterate_succ_apply']; exact (Polynomial.derivative^[m - j] P).hasDerivAt s
      exact (hpj.const_mul ((-1 : ℝ) ^ (m - j))).mul hgj
    have htele : (∑ j ∈ Finset.range (m + 1),
        (((-1 : ℝ) ^ (m - j) * (Polynomial.derivative^[m - j + 1] P).eval s) * iteratedDeriv j g s +
          ((-1 : ℝ) ^ (m - j) * (Polynomial.derivative^[m - j] P).eval s) *
            iteratedDeriv (j + 1) g s)) = P.eval s * iteratedDeriv (m + 1) g s := by
      rw [Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.sub_zero, hP_top, Polynomial.eval_zero, mul_zero, zero_mul, add_zero,
        Nat.sub_self, pow_zero, one_mul, Function.iterate_zero_apply]
      have hcancel : (∑ i ∈ Finset.range m,
            ((-1 : ℝ) ^ (m - (i + 1)) * (Polynomial.derivative^[m - (i + 1) + 1] P).eval s) *
              iteratedDeriv (i + 1) g s) +
          ∑ i ∈ Finset.range m,
            ((-1 : ℝ) ^ (m - i) * (Polynomial.derivative^[m - i] P).eval s) *
              iteratedDeriv (i + 1) g s = 0 := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i hi ↦ ?_
        have := Finset.mem_range.mp hi
        rw [show m - (i + 1) + 1 = m - i by omega, show m - i = (m - (i + 1)) + 1 by omega,
          pow_succ]; ring
      linarith
    rwa [htele] at hsum
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
    ((P.continuous.mul (hg.continuous_iteratedDeriv' (m + 1))).intervalIntegrable 0 1)

private lemma coeff_X_pow_mul_one_sub_pow (a b r : ℕ) :
    ((Polynomial.X : ℝ[X]) ^ a * (1 - Polynomial.X) ^ b).coeff r =
      if a ≤ r ∧ r ≤ a + b then (-1 : ℝ) ^ (r - a) * (b.choose (r - a) : ℝ) else 0 := by
  have hneg : ∀ n : ℕ, (-Polynomial.X : ℝ[X]) ^ n =
      Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.X ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ihn => rw [pow_succ, pow_succ, ihn, map_mul, map_neg, map_one]; ring
  have hexp : (1 - Polynomial.X : ℝ[X]) ^ b =
      ∑ i ∈ Finset.range (b + 1),
        Polynomial.C ((-1 : ℝ) ^ i * (b.choose i : ℝ)) * Polynomial.X ^ i := by
    rw [sub_eq_neg_add, add_pow]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, hneg i, ← Polynomial.C_eq_natCast, mul_comm _ (Polynomial.C _),
      ← mul_assoc, ← Polynomial.C_mul, mul_comm (b.choose i : ℝ)]
  rw [hexp, Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ i, (Polynomial.X ^ a *
      (Polynomial.C ((-1 : ℝ) ^ i * (b.choose i : ℝ)) * Polynomial.X ^ i)).coeff r =
      if a + i = r then (-1 : ℝ) ^ i * (b.choose i : ℝ) else 0 := fun i ↦ by
    have hmul : Polynomial.X ^ a *
        (Polynomial.C ((-1 : ℝ) ^ i * (b.choose i : ℝ)) * Polynomial.X ^ i) =
        Polynomial.C ((-1 : ℝ) ^ i * (b.choose i : ℝ)) * Polynomial.X ^ (a + i) := by
      rw [pow_add]; ring
    rw [hmul, Polynomial.coeff_C_mul_X_pow]; simp only [eq_comm]
  simp_rw [hterm]
  split_ifs with hr
  · rw [Finset.sum_eq_single (r - a) (fun _ _ hne ↦ ite_eq_right (by omega))
      (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (by omega)))), ite_eq_left (by omega)]
  · exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega)

private lemma one_sub_X_eq_linear :
    (1 - Polynomial.X : ℝ[X]) = Polynomial.C 1 + Polynomial.C (-1 : ℝ) * Polynomial.X := by
  ext k; rcases k with _ | _ | k <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]

lemma darboux_kernel_eval_zero (p q j : ℕ) (hj : j ≤ p + q) :
    (-1 : ℝ) ^ (p + q - j) * (Polynomial.derivative^[p + q - j]
        ((Polynomial.X : ℝ[X]) ^ q * (1 - Polynomial.X) ^ p)).eval 0 / ((p + q)! : ℝ) =
      if j ≤ p then (-1 : ℝ) ^ q * (hermiteCoeff p q j / (j ! : ℝ)) else 0 := by
  rw [← iteratedDeriv_eval_poly, iteratedDeriv_eval_poly_zero, coeff_X_pow_mul_one_sub_pow]
  by_cases hjp : j ≤ p
  · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hjp]
    have hsign : (-1 : ℝ) ^ (p + q - j) * (-1 : ℝ) ^ (p - j) = (-1 : ℝ) ^ q := by
      rw [← pow_add, show p + q - j + (p - j) = 2 * (p - j) + q by omega, pow_add, pow_mul]
      norm_num
    rw [show p + q - j - q = p - j by omega, Nat.choose_symm hjp,
      hermiteCoeff_div_factorial_eq_padeExpOmega,
      PaperLib.NumericalAnalysis.Approximation.padeExpOmega_def, ite_eq_left hjp,
      show q + p = p + q by omega]
    push_cast; rw [← hsign]; ring
  · rw [ite_eq_right (by omega), ite_eq_right hjp]; ring

lemma darboux_kernel_eval_one (p q j : ℕ) (hj : j ≤ p + q) :
    (-1 : ℝ) ^ (p + q - j) * (Polynomial.derivative^[p + q - j]
        ((Polynomial.X : ℝ[X]) ^ q * (1 - Polynomial.X) ^ p)).eval 1 / ((p + q)! : ℝ) =
      if j ≤ q then (-1 : ℝ) ^ q * (-1 : ℝ) ^ j * (hermiteCoeff q p j / (j ! : ℝ)) else 0 := by
  let P : ℝ[X] := Polynomial.X ^ q * (1 - Polynomial.X) ^ p
  let Q : ℝ[X] := Polynomial.X ^ p * (1 - Polynomial.X) ^ q
  have hQP : Q = P.comp (Polynomial.C 1 + Polynomial.C (-1 : ℝ) * Polynomial.X) := by
    dsimp [P, Q]; rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp, ← one_sub_X_eq_linear]
    rw [show (1 : ℝ[X]) - (1 - Polynomial.X) = Polynomial.X by ring]; ring
  have h1_eq : (-1 : ℝ) ^ (p + q - j) * (Polynomial.derivative^[p + q - j] P).eval 1 =
      (Polynomial.derivative^[p + q - j] Q).eval 0 := by
    rw [hQP, derivative_iterate_comp_linear]; simp
  have hswap := darboux_kernel_eval_zero q p j (by omega : j ≤ q + p)
  rw [show q + p = p + q by omega] at hswap
  change (-1 : ℝ) ^ (p + q - j) * (Polynomial.derivative^[p + q - j] Q).eval 0 / ((p + q)! : ℝ) = _
    at hswap
  have hQ_val : (Polynomial.derivative^[p + q - j] Q).eval 0 / ((p + q)! : ℝ) =
      (-1 : ℝ) ^ (p + q - j) *
        (if j ≤ q then (-1 : ℝ) ^ p * (hermiteCoeff q p j / (j ! : ℝ)) else 0) := by
    rw [← hswap, ← mul_div_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  change (-1 : ℝ) ^ (p + q - j) * (Polynomial.derivative^[p + q - j] P).eval 1 / ((p + q)! : ℝ) = _
  rw [h1_eq, hQ_val]
  split_ifs with hjq
  · have hsign : (-1 : ℝ) ^ (p + q - j) * (-1 : ℝ) ^ p = (-1 : ℝ) ^ q * (-1 : ℝ) ^ j := by
      have hsq : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
      calc (-1 : ℝ) ^ (p + q - j) * (-1 : ℝ) ^ p
          = (-1 : ℝ) ^ (2 * p + (q - j)) * (-1 : ℝ) ^ (2 * j) := by
            rw [hsq, mul_one, ← pow_add, show p + q - j + p = 2 * p + (q - j) by omega]
        _ = (-1 : ℝ) ^ (2 * p) * (-1 : ℝ) ^ (q + j) := by
            rw [← pow_add, show 2 * p + (q - j) + 2 * j = 2 * p + (q + j) by omega, pow_add]
        _ = (-1 : ℝ) ^ q * (-1 : ℝ) ^ j := by rw [pow_mul, pow_add]; norm_num
    rw [← mul_assoc, hsign]
  · ring

/-- **Darboux–Obreshkov Integral Remainder Identity**: for any `w : ℝ → ℝ` of class `C^{p+q+1}`,
the local residual of the `(p, q)` two-point Hermite step equals the exact Peano–Darboux integral
against `s^q (1 - s)^p w^{(p+q+1)}(t₀ + s Δt)`. -/
theorem hermite_darboux_remainder (p q : ℕ) (t₀ Δt : ℝ) {w : ℝ → ℝ}
    (hw : ContDiff ℝ (p + q + 1 : ℕ) w) :
    ∑ j ∈ Finset.range (q + 1),
        (-1 : ℝ) ^ j * hermiteCoeff q p j * (Δt ^ j / (j ! : ℝ)) * iteratedDeriv j w (t₀ + Δt) -
      ∑ j ∈ Finset.range (p + 1),
        hermiteCoeff p q j * (Δt ^ j / (j ! : ℝ)) * iteratedDeriv j w t₀ =
      (-1 : ℝ) ^ q * (Δt ^ (p + q + 1) / ((p + q)! : ℝ)) *
        ∫ s in (0 : ℝ)..1, s ^ q * (1 - s) ^ p * iteratedDeriv (p + q + 1) w (t₀ + s * Δt) := by
  let g : ℝ → ℝ := fun s ↦ w (t₀ + s * Δt)
  have hg : ContDiff ℝ ((p + q) + 1 : ℕ) g :=
    hw.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  let P : ℝ[X] := Polynomial.X ^ q * (1 - Polynomial.X) ^ p
  have hP_deg : P.natDegree ≤ p + q := by
    have h1 : (Polynomial.X ^ q : ℝ[X]).natDegree ≤ q := by compute_degree
    have h2 : ((1 - Polynomial.X : ℝ[X]) ^ p).natDegree ≤ p :=
      Polynomial.natDegree_pow_le.trans (mul_le_of_le_one_right (Nat.zero_le p) (by compute_degree))
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hftc := integral_poly_mul_iteratedDeriv hP_deg hg
  have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsum_end (r : ℕ) (hr : r ≤ p + q) (s₀ : ℝ) (c : ℕ → ℝ)
      (hker : ∀ j ≤ p + q, (-1 : ℝ) ^ (p + q - j) *
        (Polynomial.derivative^[p + q - j] P).eval s₀ / ((p + q)! : ℝ) =
        if j ≤ r then (-1 : ℝ) ^ q * c j else 0) :
      (-1 : ℝ) ^ q * ((∑ j ∈ Finset.range (p + q + 1),
        (-1 : ℝ) ^ (p + q - j) * (Polynomial.derivative^[p + q - j] P).eval s₀ *
          iteratedDeriv j g s₀) / ((p + q)! : ℝ)) =
      ∑ j ∈ Finset.range (r + 1), c j * Δt ^ j * iteratedDeriv j w (t₀ + s₀ * Δt) := by
    rw [Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ p + q + 1))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hk := hker j (by omega); rw [ite_eq_left hjr] at hk
      have hgj := iteratedDeriv_comp_affine hw t₀ Δt (by omega : j ≤ p + q + 1) s₀
      calc (-1 : ℝ) ^ q * ((-1 : ℝ) ^ (p + q - j) * (Polynomial.derivative^[p + q - j] P).eval s₀ *
            iteratedDeriv j g s₀ / ((p + q)! : ℝ))
          = (-1 : ℝ) ^ q * ((-1 : ℝ) ^ (p + q - j) *
              (Polynomial.derivative^[p + q - j] P).eval s₀ / ((p + q)! : ℝ)) *
              iteratedDeriv j g s₀ := by ring
        _ = ((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) * c j *
              (Δt ^ j * iteratedDeriv j w (t₀ + s₀ * Δt)) := by rw [hk, hgj]; ring
        _ = c j * Δt ^ j * iteratedDeriv j w (t₀ + s₀ * Δt) := by rw [hsq]; ring
    · intro j hj hnot
      have hjr : ¬ j ≤ r := by simp only [Finset.mem_range] at hnot; omega
      have hk := hker j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)); rw [ite_eq_right hjr] at hk
      rw [show (-1 : ℝ) ^ q * ((-1 : ℝ) ^ (p + q - j) *
            (Polynomial.derivative^[p + q - j] P).eval s₀ * iteratedDeriv j g s₀ / ((p + q)! : ℝ)) =
          (-1 : ℝ) ^ q * ((-1 : ℝ) ^ (p + q - j) *
            (Polynomial.derivative^[p + q - j] P).eval s₀ / ((p + q)! : ℝ)) *
            iteratedDeriv j g s₀ by ring, hk]; ring
  have hF1 := hsum_end q (by omega) 1 (fun j ↦ (-1 : ℝ) ^ j * (hermiteCoeff q p j / (j ! : ℝ)))
    fun j hj ↦ by simpa only [mul_assoc] using darboux_kernel_eval_one p q j hj
  have hF0 := hsum_end p (by omega) 0 (fun j ↦ hermiteCoeff p q j / (j ! : ℝ))
    fun j hj ↦ darboux_kernel_eval_zero p q j hj
  have hint : ∫ s in (0 : ℝ)..1, P.eval s * iteratedDeriv (p + q + 1) g s =
      Δt ^ (p + q + 1) *
        ∫ s in (0 : ℝ)..1, s ^ q * (1 - s) ^ p * iteratedDeriv (p + q + 1) w (t₀ + s * Δt) := by
    have hcongr : (fun s ↦ P.eval s * iteratedDeriv (p + q + 1) g s) =
        fun s ↦ Δt ^ (p + q + 1) *
          (s ^ q * (1 - s) ^ p * iteratedDeriv (p + q + 1) w (t₀ + s * Δt)) := by
      ext s; rw [iteratedDeriv_comp_affine hw t₀ Δt le_rfl s]
      simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hF1' : ∑ j ∈ Finset.range (q + 1),
      (-1 : ℝ) ^ j * hermiteCoeff q p j * (Δt ^ j / (j ! : ℝ)) * iteratedDeriv j w (t₀ + Δt) =
      ∑ j ∈ Finset.range (q + 1),
        ((-1 : ℝ) ^ j * (hermiteCoeff q p j / (j ! : ℝ))) * Δt ^ j *
          iteratedDeriv j w (t₀ + 1 * Δt) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [one_mul]; ring
  have hF0' : ∑ j ∈ Finset.range (p + 1),
      hermiteCoeff p q j * (Δt ^ j / (j ! : ℝ)) * iteratedDeriv j w t₀ =
      ∑ j ∈ Finset.range (p + 1),
        (hermiteCoeff p q j / (j ! : ℝ)) * Δt ^ j * iteratedDeriv j w (t₀ + 0 * Δt) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [zero_mul, add_zero]; ring
  rw [hF1', hF0', ← hF1, ← hF0, ← mul_sub, ← sub_div, ← hftc, hint]; ring

/-- Polynomial exactness of the `(p, q)` Hermite Runge–Kutta step for every `P : ℝ[X]` of degree
at most `p + q`. -/
theorem hermite_step_exact_of_natDegree_le {p q : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ p + q)
    (t₀ Δt : ℝ) :
    ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ j * hermiteCoeff q p j * (Δt ^ j / (j ! : ℝ)) *
        iteratedDeriv j (fun t ↦ P.eval t) (t₀ + Δt) =
      ∑ j ∈ Finset.range (p + 1), hermiteCoeff p q j * (Δt ^ j / (j ! : ℝ)) *
        iteratedDeriv j (fun t ↦ P.eval t) t₀ := by
  have hvan : ∀ t : ℝ, iteratedDeriv (p + q + 1) (fun s ↦ P.eval s) t = 0 := fun t ↦ by
    rw [iteratedDeriv_eval_poly]
    have hzero : Polynomial.derivative^[p + q + 1] P = 0 := by
      ext k; rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
    simp [hzero]
  have hrem := hermite_darboux_remainder p q t₀ Δt (poly_contDiff P _)
  simp only [hvan, mul_zero, intervalIntegral.integral_zero, sub_eq_zero] at hrem
  exact hrem

/-- Euler Beta integral `∫₀¹ s^a (1 - s)^b ds = a! b! / (a + b + 1)!`. -/
theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ s in (0 : ℝ)..1, s ^ a * (1 - s) ^ b =
      ((a ! * b ! : ℕ) : ℝ) / (((a + b + 1)! : ℕ) : ℝ) := by
  induction b generalizing a with
  | zero =>
    have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ s ^ (a + 1) / (a + 1 : ℝ)) (f' := fun s : ℝ ↦ s ^ a * (1 - s) ^ 0)
      (fun s _ ↦ by
        convert ((hasDerivAt_pow (a + 1) s).div_const (a + 1 : ℝ)) using 1
        simp only [Nat.add_sub_cancel, pow_zero, mul_one]; push_cast; field_simp [ha1])
      ((continuous_pow a).mul continuous_const |>.intervalIntegrable 0 1)
    rw [hftc, zero_pow (Nat.succ_ne_zero a), zero_div, sub_zero, one_pow, Nat.add_zero,
      Nat.factorial_zero, mul_one, Nat.factorial_succ]
    push_cast; field_simp [ha1, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)]
  | succ b ih =>
    have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
    let G : ℝ → ℝ := fun s ↦ (s ^ (a + 1) / (a + 1 : ℝ)) * (1 - s) ^ (b + 1)
    have hG_deriv : ∀ s : ℝ, HasDerivAt G
        (s ^ a * (1 - s) ^ (b + 1) -
          ((b + 1 : ℝ) / (a + 1 : ℝ)) * (s ^ (a + 1) * (1 - s) ^ b)) s := fun s ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (a + 1) / (a + 1 : ℝ)) (s ^ a) s := by
        convert ((hasDerivAt_pow (a + 1) s).div_const (a + 1 : ℝ)) using 1
        rw [Nat.add_sub_cancel]; push_cast; field_simp [ha1]
      have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (b + 1)) (-((b + 1 : ℝ) * (1 - s) ^ b)) s := by
        have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
        convert hsub.pow (b + 1) using 1
        rw [Nat.add_sub_cancel]; push_cast; ring
      convert h1.mul h2 using 1; ring
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ s ^ a * (1 - s) ^ (b + 1))
        MeasureTheory.volume 0 1 :=
      ((continuous_pow a).mul
        (((continuous_const (y := (1 : ℝ))).sub continuous_id).pow (b + 1))).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ ((b + 1 : ℝ) / (a + 1 : ℝ)) * (s ^ (a + 1) * (1 - s) ^ b))
        MeasureTheory.volume 0 1 :=
      ((continuous_const (y := (b + 1 : ℝ) / (a + 1 : ℝ))).mul ((continuous_pow (a + 1)).mul
        (((continuous_const (y := (1 : ℝ))).sub continuous_id).pow b))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG_deriv s)
      (hint1.sub hint2)
    have hG01 : G 1 - G 0 = 0 := by
      dsimp [G]; rw [sub_self, zero_pow (Nat.succ_ne_zero b), mul_zero,
        zero_pow (Nat.succ_ne_zero a), zero_div, zero_mul, sub_zero]
    rw [hG01, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      ih (a + 1)] at hftc
    rw [sub_eq_zero.mp hftc, show a + 1 + b + 1 = a + (b + 1) + 1 by omega,
      Nat.factorial_succ a, Nat.factorial_succ b]
    have hf : (((a + (b + 1) + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [ha1, hf]

/-- Sharp local truncation error bound of order `O(|Δt|^{p+q+1})` (global order `p + q`, and order
`2p` when `p = q`) for the `(p, q)` Hermite Runge–Kutta step. -/
theorem abs_hermite_truncation_error_le (p q : ℕ) (t₀ Δt : ℝ) {w : ℝ → ℝ} {M : ℝ}
    (hw : ContDiff ℝ (p + q + 1 : ℕ) w)
    (hM : ∀ t ∈ Set.uIcc t₀ (t₀ + Δt), |iteratedDeriv (p + q + 1) w t| ≤ M) :
    |∑ j ∈ Finset.range (q + 1),
        (-1 : ℝ) ^ j * hermiteCoeff q p j * (Δt ^ j / (j ! : ℝ)) * iteratedDeriv j w (t₀ + Δt) -
      ∑ j ∈ Finset.range (p + 1),
        hermiteCoeff p q j * (Δt ^ j / (j ! : ℝ)) * iteratedDeriv j w t₀| ≤
      |Δt| ^ (p + q + 1) *
        (((p ! * q ! : ℕ) : ℝ) / (((p + q)! * (p + q + 1)! : ℕ) : ℝ)) * M := by
  rw [hermite_darboux_remainder p q t₀ Δt hw, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
    abs_div, abs_pow, abs_of_pos (a := ((p + q)! : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  have hmem_uIcc : ∀ s ∈ Set.Icc (0 : ℝ) 1, t₀ + s * Δt ∈ Set.uIcc t₀ (t₀ + Δt) := by
    intro s ⟨hs0, hs1⟩; rcases le_total 0 Δt with hΔ | hΔ
    · rw [Set.uIcc_of_le (by linarith)]; exact ⟨by nlinarith, by nlinarith⟩
    · rw [Set.uIcc_of_ge (by linarith)]; exact ⟨by nlinarith, by nlinarith⟩
  have hcg : Continuous (fun s ↦ iteratedDeriv (p + q + 1) w (t₀ + s * Δt)) :=
    (hw.continuous_iteratedDeriv' (p + q + 1)).comp
      (continuous_const.add (continuous_id.mul continuous_const))
  have hint_abs : |∫ s in (0 : ℝ)..1,
      s ^ q * (1 - s) ^ p * iteratedDeriv (p + q + 1) w (t₀ + s * Δt)| ≤
      (((p ! * q ! : ℕ) : ℝ) / (((p + q + 1)! : ℕ) : ℝ)) * M := by
    have hker_c := (continuous_pow q).mul
      (((continuous_const (y := (1 : ℝ))).sub continuous_id).pow p)
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ s ^ q * (1 - s) ^ p * iteratedDeriv (p + q + 1) w (t₀ + s * Δt)) zero_le_one
    have h2 : ∫ s in (0 : ℝ)..1,
        |s ^ q * (1 - s) ^ p * iteratedDeriv (p + q + 1) w (t₀ + s * Δt)| ≤
        ∫ s in (0 : ℝ)..1, (s ^ q * (1 - s) ^ p) * M := by
      refine intervalIntegral.integral_mono_on zero_le_one ((hker_c.mul hcg).abs.intervalIntegrable
        0 1) ((hker_c.mul continuous_const).intervalIntegrable 0 1) fun s hs ↦ ?_
      have hker : 0 ≤ s ^ q * (1 - s) ^ p :=
        mul_nonneg (pow_nonneg hs.1 q) (pow_nonneg (by linarith [hs.2]) p)
      rw [abs_mul, abs_of_nonneg hker]
      exact mul_le_mul_of_nonneg_left (hM _ (hmem_uIcc s hs)) hker
    have h3 : ∫ s in (0 : ℝ)..1, (s ^ q * (1 - s) ^ p) * M =
        (((p ! * q ! : ℕ) : ℝ) / (((p + q + 1)! : ℕ) : ℝ)) * M := by
      rw [intervalIntegral.integral_mul_const, integral_pow_mul_one_sub_pow,
        Nat.mul_comm (q !) (p !), show q + p + 1 = p + q + 1 by omega]
    exact h1.trans (h2.trans_eq h3)
  calc (|Δt| ^ (p + q + 1) / ((p + q)! : ℝ)) *
        |∫ s in (0 : ℝ)..1, s ^ q * (1 - s) ^ p * iteratedDeriv (p + q + 1) w (t₀ + s * Δt)|
      ≤ (|Δt| ^ (p + q + 1) / ((p + q)! : ℝ)) *
          ((((p ! * q ! : ℕ) : ℝ) / (((p + q + 1)! : ℕ) : ℝ)) * M) :=
        mul_le_mul_of_nonneg_left hint_abs (by positivity)
    _ = |Δt| ^ (p + q + 1) *
          (((p ! * q ! : ℕ) : ℝ) / (((p + q)! * (p + q + 1)! : ℕ) : ℝ)) * M := by push_cast; ring

/-- Degree-`< r` polynomial truncation helper used in `unitHermiteBasisLeft`. -/
def polyTruncLT (r : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ m ∈ Finset.range r, Polynomial.C (P.coeff m) * Polynomial.X ^ m
private lemma coeff_polyTruncLT (r : ℕ) (P : ℝ[X]) (m : ℕ) :
    (polyTruncLT r P).coeff m = if m < r then P.coeff m else 0 := by
  rw [polyTruncLT, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; split_ifs with h1 h2 <;> simp_all
private lemma X_pow_dvd_sub_polyTruncLT (r : ℕ) (P : ℝ[X]) :
    Polynomial.X ^ r ∣ P - polyTruncLT r P := by
  rw [Polynomial.X_pow_dvd_iff]; intro m hm
  rw [Polynomial.coeff_sub, coeff_polyTruncLT, ite_eq_left hm, sub_self]
private lemma degree_polyTruncLT_lt (r : ℕ) (P : ℝ[X]) : (polyTruncLT r P).degree < r := by
  rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
  rw [coeff_polyTruncLT, ite_eq_right (not_lt_of_ge hm)]
private def polyAntideriv (P : ℝ[X]) : ℝ[X] :=
  ∑ m ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff m / (m + 1 : ℝ)) * Polynomial.X ^ (m + 1)
private lemma polyAntideriv_spec (P : ℝ[X]) :
    (polyAntideriv P).derivative = P ∧ (polyAntideriv P).eval 0 = 0 ∧
      (polyAntideriv P).natDegree ≤ P.natDegree + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext k; rw [polyAntideriv, Polynomial.derivative_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ m,
        (Polynomial.C (P.coeff m / (m + 1 : ℝ)) * Polynomial.X ^ (m + 1)).derivative.coeff k =
        if m = k then P.coeff m else 0 := fun m ↦ by
      have hc : (P.coeff m / (m + 1 : ℝ)) * ((m + 1 : ℕ) : ℝ) = P.coeff m := by
        rw [Nat.cast_add, Nat.cast_one]; exact div_mul_cancel₀ _ (by positivity)
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
        ← mul_assoc, ← Polynomial.C_mul, Nat.add_sub_cancel, hc, Polynomial.coeff_C_mul_X_pow]
      simp only [eq_comm]
    simp_rw [hterm]; rw [Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        (by simp only [Finset.mem_range] at hk; omega)).symm
  · rw [← Polynomial.coeff_zero_eq_eval_zero, polyAntideriv, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun m _ ↦ by simp
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun m hm ↦ ?_⟩
    have := Finset.mem_range.mp hm
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
private lemma comp_affine_mem_degreeLT {P : ℝ[X]} {n : ℕ} (hP : P ∈ Polynomial.degreeLT ℝ n)
    (c a b : ℝ) :
    Polynomial.C c * P.comp (Polynomial.C a + Polynomial.C b * Polynomial.X) ∈
      Polynomial.degreeLT ℝ n := by
  rw [Polynomial.mem_degreeLT] at hP ⊢
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  · rw [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt] at hP
    have hdeg : (Polynomial.C c *
        P.comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).natDegree ≤ P.natDegree := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
      exact mul_le_of_le_one_right (Nat.zero_le _) (by compute_degree)
    rcases eq_or_ne (Polynomial.C c *
        P.comp (Polynomial.C a + Polynomial.C b * Polynomial.X)) 0 with h0 | h0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt]; omega

/-- Left generalized Lagrange (two-point Hermite) basis polynomial `\lagP_{0,j}` on `[0, 1]` of
degree `< p + q`. -/
def unitHermiteBasisLeft (p q j : ℕ) : ℝ[X] :=
  Polynomial.C ((j ! : ℝ)⁻¹) * Polynomial.X ^ j * (1 - Polynomial.X) ^ q *
    polyTruncLT (p - j) ((∑ m ∈ Finset.range (p - j), (Polynomial.X : ℝ[X]) ^ m) ^ q)

/-- Definitional expansion of `unitHermiteBasisLeft`. -/
theorem unitHermiteBasisLeft_def (p q j : ℕ) :
    unitHermiteBasisLeft p q j =
      Polynomial.C ((j ! : ℝ)⁻¹) * Polynomial.X ^ j * (1 - Polynomial.X) ^ q *
        polyTruncLT (p - j) ((∑ k ∈ Finset.range (p - j), (Polynomial.X : ℝ[X]) ^ k) ^ q) := by rfl

/-- Right generalized Lagrange (two-point Hermite) basis polynomial `\lagP_{1,j}` on `[0, 1]` of
degree `< p + q`. -/
def unitHermiteBasisRight (p q j : ℕ) : ℝ[X] :=
  Polynomial.C ((-1 : ℝ) ^ j) * (unitHermiteBasisLeft q p j).comp (1 - Polynomial.X)

/-- Definitional expansion of `unitHermiteBasisRight`. -/
theorem unitHermiteBasisRight_def (p q j : ℕ) :
    unitHermiteBasisRight p q j =
      Polynomial.C ((-1 : ℝ) ^ j) * (unitHermiteBasisLeft q p j).comp (1 - Polynomial.X) := by rfl

/-- `unitHermiteBasisLeft p q j` belongs to `Polynomial.degreeLT ℝ (p + q)`. -/
theorem unitHermiteBasisLeft_mem_degreeLT (p q j : ℕ) :
    unitHermiteBasisLeft p q j ∈ Polynomial.degreeLT ℝ (p + q) := by
  rw [Polynomial.mem_degreeLT]
  by_cases hjp : j < p
  · set T := polyTruncLT (p - j) ((∑ m ∈ Finset.range (p - j), (Polynomial.X : ℝ[X]) ^ m) ^ q)
    have hL_eq : unitHermiteBasisLeft p q j =
        Polynomial.C ((j ! : ℝ)⁻¹) * Polynomial.X ^ j * (1 - Polynomial.X) ^ q * T := by rfl
    rw [hL_eq]
    have hT : T.degree < ((p - j : ℕ) : WithBot ℕ) := degree_polyTruncLT_lt (p - j) _
    have hpref : (Polynomial.C ((j ! : ℝ)⁻¹) * Polynomial.X ^ j *
        (1 - Polynomial.X) ^ q).degree ≤ ((j + q : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have h1 : (Polynomial.C ((j ! : ℝ)⁻¹) * (Polynomial.X : ℝ[X]) ^ j).degree ≤ j :=
        Polynomial.degree_C_mul_X_pow_le j _
      have h2 : ((1 - Polynomial.X : ℝ[X]) ^ q).degree ≤ q :=
        (Polynomial.degree_pow_le _ q).trans
          (by have hd : (1 - Polynomial.X : ℝ[X]).degree ≤ 1 := by compute_degree
              simpa using nsmul_le_nsmul_right hd q)
      exact_mod_cast add_le_add h1 h2
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    rcases eq_or_ne T 0 with hT0 | hT0
    · simp [hT0]
    · rw [Polynomial.degree_eq_natDegree hT0] at hT ⊢
      have hT_nat : T.natDegree < p - j := Nat.cast_lt.mp hT
      exact (add_le_add hpref le_rfl).trans_lt
        (by exact_mod_cast (by omega : j + q + T.natDegree < p + q))
  · rw [unitHermiteBasisLeft, show p - j = 0 by omega, polyTruncLT, Finset.range_zero,
      Finset.sum_empty, mul_zero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe (p + q)

/-- `unitHermiteBasisRight p q j` belongs to `Polynomial.degreeLT ℝ (p + q)`. -/
theorem unitHermiteBasisRight_mem_degreeLT (p q j : ℕ) :
    unitHermiteBasisRight p q j ∈ Polynomial.degreeLT ℝ (p + q) := by
  rw [unitHermiteBasisRight_def, one_sub_X_eq_linear, show p + q = q + p by omega]
  exact comp_affine_mem_degreeLT (unitHermiteBasisLeft_mem_degreeLT q p j) _ _ _

/-- Derivative Kronecker condition `d^k/ds^k \lagP_{0,j}(0) = δ_{kj}` (`j < p`, `k < p`). -/
theorem iteratedDeriv_unitHermiteBasisLeft_zero {p q j k : ℕ} (hj : j < p) (hk : k < p) :
    iteratedDeriv k (fun s ↦ (unitHermiteBasisLeft p q j).eval s) 0 =
      if k = j then 1 else 0 := by
  set r := p - j
  set G : ℝ[X] := ∑ m ∈ Finset.range r, Polynomial.X ^ m
  set T : ℝ[X] := polyTruncLT r (G ^ q)
  have hgeom : (1 - Polynomial.X) * G = 1 - Polynomial.X ^ r := by
    dsimp [G]; induction r with
    | zero => simp
    | succ n ihn => rw [Finset.sum_range_succ, mul_add, ihn, pow_succ]; ring
  have hdvd1 : Polynomial.X ^ r ∣ (1 - Polynomial.X) * G - 1 := ⟨-1, by rw [hgeom]; ring⟩
  have hdvdq : Polynomial.X ^ r ∣ (1 - Polynomial.X) ^ q * G ^ q - 1 := by
    rw [← mul_pow]
    have hpow := sub_dvd_pow_sub_pow ((1 - Polynomial.X) * G) 1 q
    rw [one_pow] at hpow; exact hdvd1.trans hpow
  have hdvdT : Polynomial.X ^ r ∣ (1 - Polynomial.X) ^ q * T - 1 := by
    rw [show (1 - Polynomial.X) ^ q * T - 1 =
      ((1 - Polynomial.X) ^ q * G ^ q - 1) - (1 - Polynomial.X) ^ q * (G ^ q - T) by ring]
    exact dvd_sub hdvdq (dvd_mul_of_dvd_right (X_pow_dvd_sub_polyTruncLT r (G ^ q)) _)
  have hdvdL : Polynomial.X ^ p ∣
      unitHermiteBasisLeft p q j - Polynomial.C ((j ! : ℝ)⁻¹) * Polynomial.X ^ j := by
    have hfac : unitHermiteBasisLeft p q j - Polynomial.C ((j ! : ℝ)⁻¹) * Polynomial.X ^ j =
        Polynomial.C ((j ! : ℝ)⁻¹) * (Polynomial.X ^ j * ((1 - Polynomial.X) ^ q * T - 1)) := by
      change Polynomial.C ((j ! : ℝ)⁻¹) * Polynomial.X ^ j * (1 - Polynomial.X) ^ q * T -
        Polynomial.C ((j ! : ℝ)⁻¹) * Polynomial.X ^ j = _; ring
    rw [hfac, show p = j + r by omega, pow_add]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left (Polynomial.X ^ j) hdvdT) _
  have hcoeff := (Polynomial.X_pow_dvd_iff.mp hdvdL) k hk
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, sub_eq_zero] at hcoeff
  rw [iteratedDeriv_eval_poly_zero, hcoeff]
  split_ifs with hkj
  · subst hkj; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  · simp

/-- Derivative vanishing condition `d^l/ds^l \lagP_{0,j}(1) = 0` (`l < q`). -/
theorem iteratedDeriv_unitHermiteBasisLeft_one {p q j l : ℕ} (hl : l < q) :
    iteratedDeriv l (fun s ↦ (unitHermiteBasisLeft p q j).eval s) 1 = 0 := by
  set L := unitHermiteBasisLeft p q j
  let Q : ℝ[X] := L.comp (Polynomial.C 1 + Polynomial.C 1 * Polynomial.X)
  have heq : iteratedDeriv l (fun s ↦ L.eval s) 1 = iteratedDeriv l (fun s ↦ Q.eval s) 0 := by
    rw [iteratedDeriv_eval_poly, iteratedDeriv_eval_poly]
    dsimp [Q]; rw [derivative_iterate_comp_linear]; simp
  have hdvd : Polynomial.X ^ q ∣ Q := by
    dsimp only [Q, L, unitHermiteBasisLeft]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.X_comp]
    have h1 : (1 : ℝ[X]) - (Polynomial.C 1 + Polynomial.C 1 * Polynomial.X) =
        Polynomial.X * (-1) := by simp
    rw [h1, mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  rw [heq, iteratedDeriv_eval_poly_zero, (Polynomial.X_pow_dvd_iff.mp hdvd) l hl, mul_zero]

/-- Derivative vanishing condition `d^k/ds^k \lagP_{1,j}(0) = 0` (`k < p`). -/
theorem iteratedDeriv_unitHermiteBasisRight_zero {p q j k : ℕ} (hk : k < p) :
    iteratedDeriv k (fun s ↦ (unitHermiteBasisRight p q j).eval s) 0 = 0 := by
  rw [iteratedDeriv_eval_poly, unitHermiteBasisRight_def, derivative_iterate_C_mul,
    one_sub_X_eq_linear, derivative_iterate_comp_linear]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, mul_zero, add_zero]
  rw [← iteratedDeriv_eval_poly, iteratedDeriv_unitHermiteBasisLeft_one hk, mul_zero, mul_zero]

/-- Derivative Kronecker condition `d^l/ds^l \lagP_{1,j}(1) = δ_{lj}` (`j < q`, `l < q`). -/
theorem iteratedDeriv_unitHermiteBasisRight_one {p q j l : ℕ} (hj : j < q) (hl : l < q) :
    iteratedDeriv l (fun s ↦ (unitHermiteBasisRight p q j).eval s) 1 =
      if l = j then 1 else 0 := by
  rw [iteratedDeriv_eval_poly, unitHermiteBasisRight_def, derivative_iterate_C_mul,
    one_sub_X_eq_linear, derivative_iterate_comp_linear]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, mul_one]
  rw [show (1 : ℝ) + -1 = 0 by ring, ← iteratedDeriv_eval_poly,
    iteratedDeriv_unitHermiteBasisLeft_zero hj hl]
  split_ifs with hlj
  · subst hlj; rw [mul_one, ← pow_add, ← two_mul, pow_mul]; norm_num
  · simp

private lemma polyAntideriv_hermite_eq {p q : ℕ} {B : ℝ[X]}
    (hB : B ∈ Polynomial.degreeLT ℝ (p + q)) :
    ∑ r ∈ Finset.range (q + 1), (-1 : ℝ) ^ r * hermiteCoeff q p r * ((r ! : ℝ)⁻¹) *
        iteratedDeriv r (fun t ↦ (polyAntideriv B).eval t) 1 =
      ∑ r ∈ Finset.range (p + 1), hermiteCoeff p q r * ((r ! : ℝ)⁻¹) *
        iteratedDeriv r (fun t ↦ (polyAntideriv B).eval t) 0 ∧
      (polyAntideriv B).eval 1 = ∫ s in (0 : ℝ)..1, B.eval s := by
  set Q := polyAntideriv B
  obtain ⟨hderiv, hev0, hdeg⟩ : Q.derivative = B ∧ Q.eval 0 = 0 ∧ Q.natDegree ≤ B.natDegree + 1 :=
    polyAntideriv_spec B
  have hQ_deg : Q.natDegree ≤ p + q := by
    rcases eq_or_ne B 0 with rfl | hB0
    · simp [Q, polyAntideriv]
    · have hlt := Polynomial.mem_degreeLT.mp hB
      rw [Polynomial.degree_eq_natDegree hB0, Nat.cast_lt] at hlt; omega
  have hexact := hermite_step_exact_of_natDegree_le hQ_deg 0 1
  simp only [zero_add, one_pow, one_div] at hexact
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ Q.eval s) (f' := fun s ↦ B.eval s)
    (fun s _ ↦ by have h := Q.hasDerivAt s; rwa [hderiv] at h)
    (B.continuous.intervalIntegrable 0 1)
  exact ⟨hexact, by rw [hftc, hev0, sub_zero]⟩

/-- Exact quadrature weight `∫₀¹ \lagP_{0,j}(s) ds = c_{j+1}^{pq} / (j + 1)!` for `j < p`. -/
theorem integral_unitHermiteBasisLeft {p q j : ℕ} (hj : j < p) :
    ∫ s in (0 : ℝ)..1, (unitHermiteBasisLeft p q j).eval s =
      hermiteCoeff p q (j + 1) / ((j + 1)! : ℝ) := by
  set L := unitHermiteBasisLeft p q j; set Q := polyAntideriv L
  obtain ⟨hderiv, hev0, _⟩ := polyAntideriv_spec L
  obtain ⟨hexact, hev1⟩ := polyAntideriv_hermite_eq (unitHermiteBasisLeft_mem_degreeLT p q j)
  change ∑ r ∈ Finset.range (q + 1), _ * iteratedDeriv r (fun t ↦ Q.eval t) 1 =
    ∑ r ∈ Finset.range (p + 1), _ * iteratedDeriv r (fun t ↦ Q.eval t) 0 at hexact
  change Q.eval 1 = ∫ s in (0 : ℝ)..1, L.eval s at hev1
  have hiter : ∀ r, iteratedDeriv (r + 1) (fun s ↦ Q.eval s) =
      iteratedDeriv r (fun s ↦ L.eval s) := fun r ↦ by
    ext x
    rw [iteratedDeriv_eval_poly, iteratedDeriv_eval_poly, Function.iterate_succ_apply, hderiv]
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k hk ↦ by
    rw [hiter k, iteratedDeriv_unitHermiteBasisLeft_one (Finset.mem_range.mp hk), mul_zero],
    zero_add, Finset.sum_range_succ'] at hexact
  simp only [pow_zero, one_mul, hermiteCoeff_zero_right, Nat.factorial_zero, Nat.cast_one, inv_one,
    iteratedDeriv_zero] at hexact
  rw [hev0, add_zero, hev1] at hexact
  rw [hexact, Finset.sum_eq_single j
    (fun k hk hkj ↦ by
      rw [hiter k, iteratedDeriv_unitHermiteBasisLeft_zero hj (Finset.mem_range.mp hk),
        ite_eq_right hkj, mul_zero])
    (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr hj))),
    hiter j, iteratedDeriv_unitHermiteBasisLeft_zero hj hj, ite_eq_left rfl, mul_one,
    div_eq_mul_inv]

/-- Exact quadrature weight `∫₀¹ \lagP_{1,j}(s) ds = (-1)^j c_{j+1}^{qp} / (j + 1)!` for `j < q`. -/
theorem integral_unitHermiteBasisRight {p q j : ℕ} (hj : j < q) :
    ∫ s in (0 : ℝ)..1, (unitHermiteBasisRight p q j).eval s =
      (-1 : ℝ) ^ j * hermiteCoeff q p (j + 1) / ((j + 1)! : ℝ) := by
  set R := unitHermiteBasisRight p q j; set Q := polyAntideriv R
  obtain ⟨hderiv, hev0, _⟩ := polyAntideriv_spec R
  obtain ⟨hexact, hev1⟩ := polyAntideriv_hermite_eq (unitHermiteBasisRight_mem_degreeLT p q j)
  change ∑ r ∈ Finset.range (q + 1), _ * iteratedDeriv r (fun t ↦ Q.eval t) 1 =
    ∑ r ∈ Finset.range (p + 1), _ * iteratedDeriv r (fun t ↦ Q.eval t) 0 at hexact
  change Q.eval 1 = ∫ s in (0 : ℝ)..1, R.eval s at hev1
  have hiter : ∀ r, iteratedDeriv (r + 1) (fun s ↦ Q.eval s) =
      iteratedDeriv r (fun s ↦ R.eval s) := fun r ↦ by
    ext x
    rw [iteratedDeriv_eval_poly, iteratedDeriv_eval_poly, Function.iterate_succ_apply, hderiv]
  have hrhs : ∑ r ∈ Finset.range (p + 1), hermiteCoeff p q r * ((r ! : ℝ)⁻¹) *
      iteratedDeriv r (fun t ↦ Q.eval t) 0 = 0 := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k hk ↦ by
      rw [hiter k, iteratedDeriv_unitHermiteBasisRight_zero (Finset.mem_range.mp hk), mul_zero],
      zero_add]
    simp only [iteratedDeriv_zero]
    rw [hev0, mul_zero]
  rw [hrhs, Finset.sum_range_succ', Finset.sum_eq_single j
    (fun l hl hlj ↦ by
      rw [hiter l, iteratedDeriv_unitHermiteBasisRight_one hj (Finset.mem_range.mp hl),
        ite_eq_right hlj, mul_zero])
    (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr hj))),
    hiter j, iteratedDeriv_unitHermiteBasisRight_one hj hj, ite_eq_left rfl, mul_one] at hexact
  simp only [pow_zero, one_mul, hermiteCoeff_zero_right, Nat.factorial_zero, Nat.cast_one, inv_one,
    iteratedDeriv_zero] at hexact
  rw [hev1] at hexact
  have hsol : ∫ s in (0 : ℝ)..1, R.eval s =
      -((-1 : ℝ) ^ (j + 1) * hermiteCoeff q p (j + 1) * ((j + 1)! : ℝ)⁻¹) := by linarith
  rw [hsol, pow_succ, div_eq_mul_inv]; ring

/-- Affine-rescaled left generalized Lagrange polynomial `\lagP_{0,j}` on `[t₀, t₀ + Δt]`. -/
def hermiteBasisLeft (p q j : ℕ) (t₀ Δt : ℝ) : ℝ[X] :=
  Polynomial.C (Δt ^ j) *
    (unitHermiteBasisLeft p q j).comp (Polynomial.C (-t₀ / Δt) + Polynomial.C Δt⁻¹ * Polynomial.X)

/-- Definitional expansion of `hermiteBasisLeft`. -/
theorem hermiteBasisLeft_def (p q j : ℕ) (t₀ Δt : ℝ) :
    hermiteBasisLeft p q j t₀ Δt =
      Polynomial.C (Δt ^ j) * (unitHermiteBasisLeft p q j).comp
        (Polynomial.C (-t₀ / Δt) + Polynomial.C Δt⁻¹ * Polynomial.X) := by rfl

/-- Affine-rescaled right generalized Lagrange polynomial `\lagP_{1,j}` on `[t₀, t₀ + Δt]`. -/
def hermiteBasisRight (p q j : ℕ) (t₀ Δt : ℝ) : ℝ[X] :=
  Polynomial.C (Δt ^ j) *
    (unitHermiteBasisRight p q j).comp (Polynomial.C (-t₀ / Δt) + Polynomial.C Δt⁻¹ * Polynomial.X)

/-- Definitional expansion of `hermiteBasisRight`. -/
theorem hermiteBasisRight_def (p q j : ℕ) (t₀ Δt : ℝ) :
    hermiteBasisRight p q j t₀ Δt =
      Polynomial.C (Δt ^ j) * (unitHermiteBasisRight p q j).comp
        (Polynomial.C (-t₀ / Δt) + Polynomial.C Δt⁻¹ * Polynomial.X) := by rfl

/-- `hermiteBasisLeft p q j t₀ Δt` has degree `< p + q`. -/
theorem hermiteBasisLeft_mem_degreeLT (p q j : ℕ) (t₀ Δt : ℝ) :
    hermiteBasisLeft p q j t₀ Δt ∈ Polynomial.degreeLT ℝ (p + q) :=
  comp_affine_mem_degreeLT (unitHermiteBasisLeft_mem_degreeLT p q j) _ _ _

/-- `hermiteBasisRight p q j t₀ Δt` has degree `< p + q`. -/
theorem hermiteBasisRight_mem_degreeLT (p q j : ℕ) (t₀ Δt : ℝ) :
    hermiteBasisRight p q j t₀ Δt ∈ Polynomial.degreeLT ℝ (p + q) :=
  comp_affine_mem_degreeLT (unitHermiteBasisRight_mem_degreeLT p q j) _ _ _

private lemma iteratedDeriv_rescaled_poly (B : ℝ[X]) (j k : ℕ) (t₀ Δt t : ℝ) :
    iteratedDeriv k
        (fun u ↦ (Polynomial.C (Δt ^ j) *
          B.comp (Polynomial.C (-t₀ / Δt) + Polynomial.C Δt⁻¹ * Polynomial.X)).eval u) t =
      Δt ^ j * (Δt⁻¹ ^ k * iteratedDeriv k (fun s ↦ B.eval s) (-t₀ / Δt + Δt⁻¹ * t)) := by
  rw [iteratedDeriv_eval_poly, derivative_iterate_C_mul, derivative_iterate_comp_linear,
    iteratedDeriv_eval_poly]; simp

/-- Endpoint derivative conditions for `hermiteBasisLeft` on `[t₀, t₀ + Δt]` (`Δt ≠ 0`). -/
theorem iteratedDeriv_hermiteBasisLeft {p q j : ℕ} {t₀ Δt : ℝ} (hΔt : Δt ≠ 0) (hj : j < p) :
    (∀ k < p, iteratedDeriv k (fun t ↦ (hermiteBasisLeft p q j t₀ Δt).eval t) t₀ =
        if k = j then 1 else 0) ∧
      (∀ l < q, iteratedDeriv l (fun t ↦ (hermiteBasisLeft p q j t₀ Δt).eval t) (t₀ + Δt) = 0) := by
  have ha0 : -t₀ / Δt + Δt⁻¹ * t₀ = 0 := by field_simp [hΔt]; ring
  have ha1 : -t₀ / Δt + Δt⁻¹ * (t₀ + Δt) = 1 := by field_simp [hΔt]; ring
  refine ⟨fun k hk ↦ ?_, fun l hl ↦ ?_⟩
  · rw [hermiteBasisLeft_def, iteratedDeriv_rescaled_poly, ha0,
      iteratedDeriv_unitHermiteBasisLeft_zero hj hk]
    split_ifs with hkj
    · subst hkj; rw [mul_one, ← mul_pow, mul_inv_cancel₀ hΔt, one_pow]
    · simp
  · rw [hermiteBasisLeft_def, iteratedDeriv_rescaled_poly, ha1,
      iteratedDeriv_unitHermiteBasisLeft_one hl, mul_zero, mul_zero]

/-- Endpoint derivative conditions for `hermiteBasisRight` on `[t₀, t₀ + Δt]` (`Δt ≠ 0`). -/
theorem iteratedDeriv_hermiteBasisRight {p q j : ℕ} {t₀ Δt : ℝ} (hΔt : Δt ≠ 0) (hj : j < q) :
    (∀ k < p, iteratedDeriv k (fun t ↦ (hermiteBasisRight p q j t₀ Δt).eval t) t₀ = 0) ∧
      (∀ l < q, iteratedDeriv l (fun t ↦ (hermiteBasisRight p q j t₀ Δt).eval t) (t₀ + Δt) =
        if l = j then 1 else 0) := by
  have ha0 : -t₀ / Δt + Δt⁻¹ * t₀ = 0 := by field_simp [hΔt]; ring
  have ha1 : -t₀ / Δt + Δt⁻¹ * (t₀ + Δt) = 1 := by field_simp [hΔt]; ring
  refine ⟨fun k hk ↦ ?_, fun l hl ↦ ?_⟩
  · rw [hermiteBasisRight_def, iteratedDeriv_rescaled_poly, ha0,
      iteratedDeriv_unitHermiteBasisRight_zero hk, mul_zero, mul_zero]
  · rw [hermiteBasisRight_def, iteratedDeriv_rescaled_poly, ha1,
      iteratedDeriv_unitHermiteBasisRight_one hj hl]
    split_ifs with hlj
    · subst hlj; rw [mul_one, ← mul_pow, mul_inv_cancel₀ hΔt, one_pow]
    · simp

/-- Uniqueness of two-point Hermite interpolation in `Polynomial.degreeLT ℝ (p + q)` on
`[t₀, t₀ + Δt]` (`Δt ≠ 0`). -/
theorem hermite_interpolant_unique {p q : ℕ} {t₀ Δt : ℝ} (hΔt : Δt ≠ 0) {P₁ P₂ : ℝ[X]}
    (hP₁ : P₁ ∈ Polynomial.degreeLT ℝ (p + q)) (hP₂ : P₂ ∈ Polynomial.degreeLT ℝ (p + q))
    (h0 : ∀ k < p,
      iteratedDeriv k (fun t ↦ P₁.eval t) t₀ = iteratedDeriv k (fun t ↦ P₂.eval t) t₀)
    (h1 : ∀ l < q, iteratedDeriv l (fun t ↦ P₁.eval t) (t₀ + Δt) =
      iteratedDeriv l (fun t ↦ P₂.eval t) (t₀ + Δt)) : P₁ = P₂ := by
  let D : ℝ[X] := (P₁ - P₂).comp (Polynomial.C t₀ + Polynomial.C Δt * Polynomial.X)
  have hD_mem : D ∈ Polynomial.degreeLT ℝ (p + q) := by
    simpa [D] using comp_affine_mem_degreeLT
      ((Polynomial.degreeLT ℝ (p + q)).sub_mem hP₁ hP₂) 1 t₀ Δt
  have hdvd_of_zero : ∀ (R : ℝ[X]) (r : ℕ),
      (∀ k < r, (Polynomial.derivative^[k] R).eval 0 = 0) → Polynomial.X ^ r ∣ R :=
    fun R r hr ↦ Polynomial.X_pow_dvd_iff.mpr fun k hk ↦ (mul_eq_zero.mp
      ((iteratedDeriv_eval_poly_zero R k).symm.trans
        ((iteratedDeriv_eval_poly R k 0).trans (hr k hk)))).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hD0 : Polynomial.X ^ p ∣ D := hdvd_of_zero D p fun k hk ↦ by
    dsimp [D]; rw [derivative_iterate_comp_linear]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, mul_zero, add_zero]
    rw [derivative_iterate_sub, Polynomial.eval_sub, ← iteratedDeriv_eval_poly,
      ← iteratedDeriv_eval_poly, h0 k hk, sub_self, mul_zero]
  have hD1 : (Polynomial.X - 1) ^ q ∣ D := by
    let E : ℝ[X] := D.comp (Polynomial.C 1 + Polynomial.C 1 * Polynomial.X)
    obtain ⟨Q, hQ⟩ := hdvd_of_zero E q fun l hl ↦ by
      dsimp [E, D]; rw [derivative_iterate_comp_linear, derivative_iterate_comp_linear]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, mul_zero, add_zero, one_pow, one_mul, mul_one]
      rw [derivative_iterate_sub, Polynomial.eval_sub, ← iteratedDeriv_eval_poly,
        ← iteratedDeriv_eval_poly, h1 l hl, sub_self, mul_zero]
    have hrec : E.comp (Polynomial.X - 1) = D := by
      dsimp [E]; rw [Polynomial.comp_assoc]
      have hid : (Polynomial.C (1 : ℝ) + Polynomial.C 1 * Polynomial.X).comp
          (Polynomial.X - 1) = Polynomial.X := by simp
      rw [hid, Polynomial.comp_X]
    rw [← hrec, hQ, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
    exact dvd_mul_right _ _
  have hcop0 : IsCoprime (Polynomial.X : ℝ[X]) (Polynomial.X - 1) := ⟨1, -1, by ring⟩
  have hmul_dvd : Polynomial.X ^ p * (Polynomial.X - 1) ^ q ∣ D := hcop0.pow.mul_dvd hD0 hD1
  have hD_zero : D = 0 := by
    by_contra hD_ne
    have hdeg_lt : D.natDegree < p + q := by
      have h := Polynomial.mem_degreeLT.mp hD_mem
      rwa [Polynomial.degree_eq_natDegree hD_ne, Nat.cast_lt] at h
    have hdeg_prod : (Polynomial.X ^ p * (Polynomial.X - 1) ^ q : ℝ[X]).natDegree = p + q := by
      rw [show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp,
        (Polynomial.monic_X_pow p).natDegree_mul ((Polynomial.monic_X_sub_C (1 : ℝ)).pow q),
        Polynomial.natDegree_X_pow, (Polynomial.monic_X_sub_C (1 : ℝ)).natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one]
    have hle := Polynomial.natDegree_le_of_dvd hmul_dvd hD_ne; omega
  have hinv : D.comp (Polynomial.C (-t₀ / Δt) + Polynomial.C Δt⁻¹ * Polynomial.X) = P₁ - P₂ := by
    dsimp [D]; rw [Polynomial.comp_assoc]
    have : (Polynomial.C t₀ + Polynomial.C Δt * Polynomial.X).comp
        (Polynomial.C (-t₀ / Δt) + Polynomial.C Δt⁻¹ * Polynomial.X) = Polynomial.X := by
      ext m; rcases m with _ | _ | m
      · simp; field_simp [hΔt]; ring
      · simp [Polynomial.coeff_X]; field_simp [hΔt]
      · simp [Polynomial.coeff_X]
    rw [this, Polynomial.comp_X]
  rw [hD_zero, Polynomial.zero_comp] at hinv; exact sub_eq_zero.mp hinv.symm

private lemma integral_rescaled_poly {B : ℝ[X]} {j : ℕ} {t₀ Δt : ℝ} (hΔt : Δt ≠ 0) :
    ∫ t in t₀..(t₀ + Δt),
        (Polynomial.C (Δt ^ j) *
          B.comp (Polynomial.C (-t₀ / Δt) + Polynomial.C Δt⁻¹ * Polynomial.X)).eval t =
      Δt ^ (j + 1) * ∫ s in (0 : ℝ)..1, B.eval s := by
  set Q := polyAntideriv B
  obtain ⟨hderiv, hev0, _⟩ := polyAntideriv_spec B
  let F : ℝ → ℝ := fun t ↦ Δt ^ (j + 1) * Q.eval (-t₀ / Δt + Δt⁻¹ * t)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F
      ((Polynomial.C (Δt ^ j) *
        B.comp (Polynomial.C (-t₀ / Δt) + Polynomial.C Δt⁻¹ * Polynomial.X)).eval t) t := fun t ↦ by
    have h1 := Q.hasDerivAt (-t₀ / Δt + Δt⁻¹ * t); rw [hderiv] at h1
    have h2 : HasDerivAt (fun u ↦ -t₀ / Δt + Δt⁻¹ * u) Δt⁻¹ t := by
      simpa using ((hasDerivAt_id t).const_mul Δt⁻¹).const_add (-t₀ / Δt)
    have h3 : HasDerivAt F (Δt ^ (j + 1) * (B.eval (-t₀ / Δt + Δt⁻¹ * t) * Δt⁻¹)) t :=
      (h1.comp t h2).const_mul (Δt ^ (j + 1))
    convert h3 using 1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, pow_succ]; field_simp [hΔt]
  have hcomp_int : IntervalIntegrable
      (fun t ↦ (Polynomial.C (Δt ^ j) *
        B.comp (Polynomial.C (-t₀ / Δt) + Polynomial.C Δt⁻¹ * Polynomial.X)).eval t)
      MeasureTheory.volume t₀ (t₀ + Δt) :=
    (Polynomial.C (Δt ^ j) * B.comp
      (Polynomial.C (-t₀ / Δt) + Polynomial.C Δt⁻¹ * Polynomial.X)).continuous.intervalIntegrable
      t₀ (t₀ + Δt)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t) hcomp_int
  have ha0 : -t₀ / Δt + Δt⁻¹ * t₀ = 0 := by field_simp [hΔt]; ring
  have ha1 : -t₀ / Δt + Δt⁻¹ * (t₀ + Δt) = 1 := by field_simp [hΔt]; ring
  have hQ1 : Q.eval 1 = ∫ s in (0 : ℝ)..1, B.eval s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Q.eval s)
      (f' := fun s ↦ B.eval s) (fun s _ ↦ by have hd := Q.hasDerivAt s; rwa [hderiv] at hd)
      (B.continuous.intervalIntegrable 0 1)
    rw [h, hev0, sub_zero]
  rw [hftc]; dsimp [F]; rw [ha0, ha1, hev0, mul_zero, sub_zero, hQ1]

/-- Exact quadrature integral of `hermiteBasisLeft` on `[t₀, t₀ + Δt]` (`Δt ≠ 0`). -/
theorem integral_hermiteBasisLeft {p q j : ℕ} {t₀ Δt : ℝ} (hΔt : Δt ≠ 0) (hj : j < p) :
    ∫ t in t₀..(t₀ + Δt), (hermiteBasisLeft p q j t₀ Δt).eval t =
      Δt ^ (j + 1) * (hermiteCoeff p q (j + 1) / ((j + 1)! : ℝ)) := by
  rw [hermiteBasisLeft_def, integral_rescaled_poly hΔt, integral_unitHermiteBasisLeft hj]

/-- Exact quadrature integral of `hermiteBasisRight` on `[t₀, t₀ + Δt]` (`Δt ≠ 0`). -/
theorem integral_hermiteBasisRight {p q j : ℕ} {t₀ Δt : ℝ} (hΔt : Δt ≠ 0) (hj : j < q) :
    ∫ t in t₀..(t₀ + Δt), (hermiteBasisRight p q j t₀ Δt).eval t =
      (-1 : ℝ) ^ j * Δt ^ (j + 1) * (hermiteCoeff q p (j + 1) / ((j + 1)! : ℝ)) := by
  rw [hermiteBasisRight_def, integral_rescaled_poly hΔt, integral_unitHermiteBasisRight hj]; ring

end HermiteInterpolation

end Papers.arxiv_2505_09857
