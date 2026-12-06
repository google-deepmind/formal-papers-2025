module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pawan Singh Mehta and Biswajyoti Saha, "Multiple polylogarithms, a regularisation process and an
admissible open domain of convergence", arXiv:2511.00889 (v1), https://arxiv.org/abs/2511.00889.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Asymptotics.EulerMaclaurin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2511_00889.GeneralisedEulerBoole

/-!
# Polynomial-Logarithmic Power Summation Engine

Self-contained analytic summation engine for sequences of polynomial-logarithmic powers
$P(\log n) n^{-a}$ and root-of-unity twists $z^n P(\log n) n^{-a}$ under standard Lean axioms.

## Main declarations

- `evalLogZpow`, `evalLogZpow_natCast`, `evalLogZpow_natCast_div`, `evalLogZpow_isLittleO_rpow`:
  evaluation of $P(\log x) x^{-a}$ on $\mathbb{R}$, integer bridges, and real-power dominance.
- `derivPolyOp`, `iterDerivPoly`, `antiderivPoly`, `integral_evalLogZpow_one_natCast`:
  operator $P' - a P$, derivative chains, and explicit antiderivatives on $(0, \infty)$.
- `taylor_evalLogZpow_nat_add_isBigO`, `integral_bounded_mul_evalLogZpow_asymptotic`: Taylor shift
  expansions and bounded-kernel tail integrals.
- `sum_isLittleO_rpow_asymptotic`, `sum_isLittleO_zpow_asymptotic`,
  `sum_one_poly_log_zpow_asymptotic`, `sum_rootOfUnity_poly_log_zpow_asymptotic`: partial-sum
  asymptotics via Euler–Maclaurin and repaired Generalised Euler–Boole summation.

## Source correspondence

All references are to `MP-Domain.tex` (`arXiv:2511.00889v1`):
- Section 2, Proposition `\label{partial sum}` (lines 389–417) and Section 4, Lemma `\label{r=1}`,
  Remarks `\label{zn1}` & `\label{Rzeta}`, and Proposition `\label{Extension}` (lines 788–913):
  `evalLogZpow`, `derivPolyOp`, `iterDerivPoly`, `sum_isLittleO_rpow_asymptotic`,
  `sum_isLittleO_zpow_asymptotic`, `sum_one_poly_log_zpow_asymptotic`,
  `sum_rootOfUnity_poly_log_zpow_asymptotic`.

## Formalization Notes

None in this module (oscillatory sums use `generalisedEulerBoole_repaired`).
-/

public section

namespace Papers.arxiv_2511_00889

open Filter Asymptotics MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### 1. Polynomial-Logarithmic Power Function and Dominance Bounds -/

/-- Evaluation of $P(\log x) x^{-a}$ for $P \in \mathbb{C}[X]$, $a \in \mathbb{Z}$, and
$x \in \mathbb{R}$. -/
noncomputable def evalLogZpow (P : Polynomial ℂ) (a : ℤ) (x : ℝ) : ℂ :=
  P.eval (Real.log x : ℂ) * ((x ^ (-a : ℤ) : ℝ) : ℂ)

/-- Definitional formula for `evalLogZpow`. -/
theorem evalLogZpow_def (P : Polynomial ℂ) (a : ℤ) (x : ℝ) :
    evalLogZpow P a x = P.eval (Real.log x : ℂ) * ((x ^ (-a : ℤ) : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem evalLogZpow_zero (a : ℤ) (x : ℝ) : evalLogZpow 0 a x = 0 := by simp [evalLogZpow_def]

/-- Additivity of `evalLogZpow` in the polynomial argument. -/
theorem evalLogZpow_add (P Q : Polynomial ℂ) (a : ℤ) (x : ℝ) :
    evalLogZpow (P + Q) a x = evalLogZpow P a x + evalLogZpow Q a x := by
  simp [evalLogZpow_def, add_mul]

/-- Subtraction linearity of `evalLogZpow` in the polynomial argument. -/
theorem evalLogZpow_sub (P Q : Polynomial ℂ) (a : ℤ) (x : ℝ) :
    evalLogZpow (P - Q) a x = evalLogZpow P a x - evalLogZpow Q a x := by
  simp [evalLogZpow_def, sub_mul]

/-- Negation linearity of `evalLogZpow` in the polynomial argument. -/
theorem evalLogZpow_neg (P : Polynomial ℂ) (a : ℤ) (x : ℝ) :
    evalLogZpow (-P) a x = -evalLogZpow P a x := by simp [evalLogZpow_def]

/-- Constant-polynomial multiplication in `evalLogZpow`. -/
theorem evalLogZpow_C_mul (c : ℂ) (P : Polynomial ℂ) (a : ℤ) (x : ℝ) :
    evalLogZpow (Polynomial.C c * P) a x = c * evalLogZpow P a x := by
  simp [evalLogZpow_def, mul_assoc]

/-- Scalar multiplication in `evalLogZpow`. -/
theorem evalLogZpow_smul (c : ℂ) (P : Polynomial ℂ) (a : ℤ) (x : ℝ) :
    evalLogZpow (c • P) a x = c * evalLogZpow P a x := by
  rw [← Polynomial.C_mul', evalLogZpow_C_mul]

/-- Finite-sum linearity of `evalLogZpow` in the polynomial argument. -/
theorem evalLogZpow_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (a : ℤ) (x : ℝ) :
    evalLogZpow (∑ i ∈ s, f i) a x = ∑ i ∈ s, evalLogZpow (f i) a x := by
  rw [evalLogZpow_def, Polynomial.eval_finsetSum, Finset.sum_mul]; rfl

/-- Multiplication by $X^k$ in `evalLogZpow` pulls out $(\log x)^k$. -/
theorem evalLogZpow_X_pow_mul (k : ℕ) (P : Polynomial ℂ) (a : ℤ) (x : ℝ) :
    evalLogZpow (Polynomial.X ^ k * P) a x = (Real.log x : ℂ) ^ k * evalLogZpow P a x := by
  simp [evalLogZpow_def, mul_assoc]

@[simp, grind =] theorem evalLogZpow_one (P : Polynomial ℂ) (a : ℤ) :
    evalLogZpow P a 1 = P.eval 0 := by simp [evalLogZpow_def]

/-- Natural-number evaluation of `evalLogZpow` in `zpow` multiplication form. -/
theorem evalLogZpow_natCast (P : Polynomial ℂ) (a : ℤ) (n : ℕ) :
    evalLogZpow P a (n : ℝ) = P.eval (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-a) := by
  simp [evalLogZpow_def]

/-- Natural-number evaluation of `evalLogZpow` in `zpow` division form. -/
theorem evalLogZpow_natCast_div (P : Polynomial ℂ) (a : ℤ) (n : ℕ) :
    evalLogZpow P a (n : ℝ) = P.eval (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ a := by
  rw [evalLogZpow_natCast, zpow_neg, div_eq_mul_inv]

/-- Natural-number evaluation of `evalLogZpow` in complex-power `cpow` division form. -/
theorem evalLogZpow_natCast_cpow (P : Polynomial ℂ) (a : ℤ) (n : ℕ) :
    evalLogZpow P a (n : ℝ) = P.eval (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ (a : ℂ) := by
  rw [evalLogZpow_natCast_div, Complex.cpow_intCast]

private noncomputable def polyCoeffNormSum (P : Polynomial ℂ) : ℝ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖

private lemma polyCoeffNormSum_nonneg (P : Polynomial ℂ) : 0 ≤ polyCoeffNormSum P :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma norm_eval_log_le_of_exp_one_le (P : Polynomial ℂ) {x : ℝ} (hx : Real.exp 1 ≤ x) :
    ‖P.eval (Real.log x : ℂ)‖ ≤ polyCoeffNormSum P * (Real.log x) ^ P.natDegree := by
  have hlog1 : 1 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  rw [Polynomial.eval_eq_sum_range, polyCoeffNormSum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hlog1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)

private lemma norm_evalLogZpow_le_of_exp_one_le (P : Polynomial ℂ) (a : ℤ) {x : ℝ}
    (hx : Real.exp 1 ≤ x) :
    ‖evalLogZpow P a x‖ ≤
      polyCoeffNormSum P * ((Real.log x) ^ P.natDegree * x ^ (-a : ℤ)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  rw [evalLogZpow_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zpow_pos hx0 (-a)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_eval_log_le_of_exp_one_le P hx) (zpow_pos hx0 (-a)).le

private lemma log_pow_mul_rpow_isLittleO_rpow (L : ℕ) {α β : ℝ} (hβα : β < α) :
    (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ L * (n : ℝ) ^ (-α)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-β) := by
  have hreal : (fun x : ℝ ↦ (Real.log x) ^ L * x ^ (-α)) =o[atTop] fun x : ℝ ↦ x ^ (-β) := by
    refine ((isLittleO_log_rpow_rpow_atTop (L : ℝ) (sub_pos.mpr hβα)).mul_isBigO
      (isBigO_refl (fun x : ℝ ↦ x ^ (-α)) atTop)).congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _ using by rw [Real.rpow_natCast]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_add hx, show α - β + -α = -β by ring]
  exact hreal.comp_tendsto tendsto_natCast_atTop_atTop

private lemma isLittleO_rpow_of_isBigO_log_pow_zpow {f : ℕ → ℂ} {L : ℕ} {a : ℤ} {β : ℝ}
    (hf : f =O[atTop] fun n : ℕ ↦ (Real.log (n : ℝ)) ^ L * (n : ℝ) ^ (-a : ℤ))
    (hβ : β < (a : ℝ)) : f =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-β) :=
  (hf.congr_right fun n ↦ by rw [← Real.rpow_intCast, Int.cast_neg]).trans_isLittleO
    (log_pow_mul_rpow_isLittleO_rpow L hβ)

private lemma evalLogZpow_isBigO_log_pow_zpow (P : Polynomial ℂ) (a : ℤ) :
    (fun n : ℕ ↦ evalLogZpow P a (n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (Real.log (n : ℝ)) ^ P.natDegree * (n : ℝ) ^ (-a : ℤ) := by
  refine IsBigO.of_bound (polyCoeffNormSum P) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1)] with n hn
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (le_trans (Real.one_lt_exp_iff.mpr zero_lt_one).le hn)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hlog _)
    (zpow_nonneg (lt_of_lt_of_le (Real.exp_pos 1) hn).le _))]
  exact norm_evalLogZpow_le_of_exp_one_le P a hn

/-- Any polynomial-logarithmic power $P(\log n) n^{-a}$ is $o(n^{-\beta})$ as $n \to \infty$
whenever $\beta < a$. -/
theorem evalLogZpow_isLittleO_rpow (P : Polynomial ℂ) (a : ℤ) {β : ℝ} (hβ : β < (a : ℝ)) :
    (fun n : ℕ ↦ evalLogZpow P a (n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-β) :=
  isLittleO_rpow_of_isBigO_log_pow_zpow (evalLogZpow_isBigO_log_pow_zpow P a) hβ

/-! ### 2. Derivative Chain and Explicit Antiderivative on $(0, \infty)$ -/

/-- Polynomial differential operator $P \mapsto P' - a P$ governing
$\frac{d}{dx}[P(\log x) x^{-a}] = (\mathrm{derivPolyOp}\,a\,P)(\log x) x^{-(a + 1)}$. -/
noncomputable def derivPolyOp (a : ℤ) (P : Polynomial ℂ) : Polynomial ℂ :=
  P.derivative - Polynomial.C (a : ℂ) * P

/-- Definitional formula for `derivPolyOp`. -/
theorem derivPolyOp_def (a : ℤ) (P : Polynomial ℂ) :
    derivPolyOp a P = P.derivative - Polynomial.C (a : ℂ) * P := by rfl

@[simp, grind =]
theorem derivPolyOp_zero (a : ℤ) : derivPolyOp a 0 = 0 := by simp [derivPolyOp_def]

/-- Additivity of `derivPolyOp`. -/
theorem derivPolyOp_add (a : ℤ) (P Q : Polynomial ℂ) :
    derivPolyOp a (P + Q) = derivPolyOp a P + derivPolyOp a Q := by
  simp only [derivPolyOp_def, Polynomial.derivative_add]; ring

/-- Subtraction linearity of `derivPolyOp`. -/
theorem derivPolyOp_sub (a : ℤ) (P Q : Polynomial ℂ) :
    derivPolyOp a (P - Q) = derivPolyOp a P - derivPolyOp a Q := by
  simp only [derivPolyOp_def, Polynomial.derivative_sub]; ring

/-- Constant-polynomial linearity of `derivPolyOp`. -/
theorem derivPolyOp_C_mul (a : ℤ) (c : ℂ) (P : Polynomial ℂ) :
    derivPolyOp a (Polynomial.C c * P) = Polynomial.C c * derivPolyOp a P := by
  simp only [derivPolyOp_def, Polynomial.derivative_C_mul]; ring

/-- Finite-sum linearity of `derivPolyOp`. -/
theorem derivPolyOp_finset_sum {ι : Type*} (a : ℤ) (s : Finset ι) (f : ι → Polynomial ℂ) :
    derivPolyOp a (∑ i ∈ s, f i) = ∑ i ∈ s, derivPolyOp a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, derivPolyOp_add, ih, Finset.sum_insert hi]

/-- `derivPolyOp` does not increase `natDegree`. -/
theorem natDegree_derivPolyOp_le (a : ℤ) (P : Polynomial ℂ) :
    (derivPolyOp a P).natDegree ≤ P.natDegree :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _))
    (Polynomial.natDegree_C_mul_le (a : ℂ) P))

/-- Iterated polynomial derivative operator associated with repeated differentiation of
$x \mapsto P(\log x) x^{-a}$. -/
noncomputable def iterDerivPoly (a : ℤ) : ℕ → Polynomial ℂ → Polynomial ℂ
  | 0, P => P
  | r + 1, P => derivPolyOp (a + r) (iterDerivPoly a r P)

@[simp, grind =]
theorem iterDerivPoly_zero (a : ℤ) (P : Polynomial ℂ) : iterDerivPoly a 0 P = P := by rfl

@[simp, grind =]
theorem iterDerivPoly_succ (a : ℤ) (r : ℕ) (P : Polynomial ℂ) :
    iterDerivPoly a (r + 1) P = derivPolyOp (a + r) (iterDerivPoly a r P) := by rfl

/-- Addition law for `iterDerivPoly` across composition of derivative steps. -/
theorem iterDerivPoly_add (a : ℤ) (j k : ℕ) (P : Polynomial ℂ) :
    iterDerivPoly a (j + k) P = iterDerivPoly (a + j) k (iterDerivPoly a j P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, iterDerivPoly_succ, ih, iterDerivPoly_succ]; congr 1; push_cast; ring

private lemma iterDerivPoly_succ_left (a : ℤ) (j : ℕ) (P : Polynomial ℂ) :
    iterDerivPoly a (j + 1) P = iterDerivPoly (a + 1) j (derivPolyOp a P) := by
  rw [Nat.add_comm j 1, iterDerivPoly_add]; simp

/-- `iterDerivPoly` does not increase `natDegree`. -/
theorem natDegree_iterDerivPoly_le (a : ℤ) (r : ℕ) (P : Polynomial ℂ) :
    (iterDerivPoly a r P).natDegree ≤ P.natDegree := by
  induction r with
  | zero => exact le_rfl
  | succ _ ih => exact (natDegree_derivPolyOp_le _ _).trans ih

/-- Derivative of `evalLogZpow P a` on $(0, \infty)$. -/
theorem hasDerivAt_evalLogZpow (P : Polynomial ℂ) (a : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (evalLogZpow P a) (evalLogZpow (derivPolyOp a P) (a + 1) x) x := by
  have hmul := ((P.hasDerivAt (Real.log x : ℂ)).scomp x
    (Real.hasDerivAt_log hx.ne').ofReal_comp).mul
    (hasDerivAt_zpow (-a) x (Or.inl hx.ne')).ofReal_comp
  have hx1 : x⁻¹ * x ^ (-a : ℤ) = x ^ (-(a + 1) : ℤ) := by
    rw [← zpow_neg_one, ← zpow_add₀ hx.ne', show (-1 : ℤ) + -a = -(a + 1) by ring]
  have hderiv_eq :
      (((x⁻¹ : ℝ) : ℂ) • P.derivative.eval (Real.log x : ℂ)) * ((x ^ (-a : ℤ) : ℝ) : ℂ) +
          P.eval (Real.log x : ℂ) * ((((-a : ℤ) : ℝ) * x ^ (-a - 1 : ℤ) : ℝ) : ℂ) =
        evalLogZpow (derivPolyOp a P) (a + 1) x := by
    rw [smul_eq_mul, show (-a - 1 : ℤ) = -(a + 1) by ring, evalLogZpow_def, derivPolyOp_def,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, ← hx1]
    push_cast; ring
  rw [← hderiv_eq]
  exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Arbitrary-order derivative chain for `evalLogZpow` and `iterDerivPoly` on $(0, \infty)$. -/
theorem hasDerivAt_iterDerivPoly_evalLogZpow (P : Polynomial ℂ) (a : ℤ) (r : ℕ) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (evalLogZpow (iterDerivPoly a r P) (a + r))
      (evalLogZpow (iterDerivPoly a (r + 1) P) (a + (r + 1 : ℕ)) x) x := by
  simpa [iterDerivPoly_succ, Nat.cast_add, Nat.cast_one, add_assoc] using
    hasDerivAt_evalLogZpow (iterDerivPoly a r P) (a + r) hx

/-- Continuity of `evalLogZpow P a` on $(0, \infty)$. -/
theorem continuousOn_evalLogZpow (P : Polynomial ℂ) (a : ℤ) :
    ContinuousOn (evalLogZpow P a) (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_evalLogZpow P a hx).continuousAt.continuousWithinAt

private noncomputable def antiderivMonomial (a : ℤ) : ℕ → Polynomial ℂ
  | 0 => Polynomial.C ((1 - (a : ℂ))⁻¹)
  | l + 1 =>
    Polynomial.C ((1 - (a : ℂ))⁻¹) *
      (Polynomial.X ^ (l + 1) - Polynomial.C ((l + 1 : ℕ) : ℂ) * antiderivMonomial a l)

private lemma derivPolyOp_antiderivMonomial {a : ℤ} (ha : a ≠ 1) (l : ℕ) :
    derivPolyOp (a - 1) (antiderivMonomial a l) = Polynomial.X ^ l := by
  have ha0 : (1 - (a : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.symm)
  induction l with
  | zero =>
    rw [antiderivMonomial, derivPolyOp_def, Polynomial.derivative_C, zero_sub, pow_zero,
      ← Polynomial.C_mul, ← Polynomial.C_neg, ← Polynomial.C_1]
    apply congrArg Polynomial.C; push_cast
    rw [show -(((a : ℂ) - 1) * (1 - (a : ℂ))⁻¹) = (1 - (a : ℂ)) * (1 - (a : ℂ))⁻¹ by ring,
      mul_inv_cancel₀ ha0]
  | succ l ih =>
    rw [antiderivMonomial, derivPolyOp_C_mul, derivPolyOp_sub, derivPolyOp_C_mul, ih,
      derivPolyOp_def, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
    have hsub : Polynomial.C ((l + 1 : ℕ) : ℂ) * Polynomial.X ^ l -
        Polynomial.C ((a - 1 : ℤ) : ℂ) * Polynomial.X ^ (l + 1) -
        Polynomial.C ((l + 1 : ℕ) : ℂ) * Polynomial.X ^ l =
        Polynomial.C (1 - (a : ℂ)) * Polynomial.X ^ (l + 1) := by
      push_cast; simp only [Polynomial.C_sub, Polynomial.C_1]; ring
    rw [hsub, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ ha0, Polynomial.C_1, one_mul]

/-- Explicit polynomial antiderivative $R \in \mathbb{C}[X]$ solving
$\frac{d}{dx}[R(\log x) x^{-(a - 1)}] = P(\log x) x^{-a}$ on $(0, \infty)$ for all
$a \in \mathbb{Z}$. -/
noncomputable def antiderivPoly (a : ℤ) (P : Polynomial ℂ) : Polynomial ℂ :=
  if a = 1 then
    ∑ l ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff l / (l + 1 : ℂ)) * Polynomial.X ^ (l + 1)
  else
    ∑ l ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff l) * antiderivMonomial a l

@[simp, grind =]
theorem derivPolyOp_antiderivPoly (a : ℤ) (P : Polynomial ℂ) :
    derivPolyOp (a - 1) (antiderivPoly a P) = P := by
  rw [antiderivPoly]; split_ifs with ha
  · subst ha
    rw [sub_self, derivPolyOp_def, Int.cast_zero, Polynomial.C_0, zero_mul, sub_zero,
      Polynomial.derivative_sum]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl0 : (l + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
      ← mul_assoc, ← Polynomial.C_mul]
    congr 1; apply congrArg Polynomial.C; push_cast; exact div_mul_cancel₀ _ hl0
  · rw [derivPolyOp_finset_sum]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [derivPolyOp_C_mul, derivPolyOp_antiderivMonomial ha l]

/-- Derivative of `evalLogZpow (antiderivPoly a P) (a - 1)` on $(0, \infty)` equals
`evalLogZpow P a`. -/
theorem hasDerivAt_antiderivPoly_evalLogZpow (P : Polynomial ℂ) (a : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (evalLogZpow (antiderivPoly a P) (a - 1)) (evalLogZpow P a x) x := by
  simpa [derivPolyOp_antiderivPoly, sub_add_cancel] using
    hasDerivAt_evalLogZpow (antiderivPoly a P) (a - 1) hx

/-- Fundamental theorem of calculus for `evalLogZpow` on $[u, v] \subseteq (0, \infty)$. -/
theorem integral_evalLogZpow_eq_sub (P : Polynomial ℂ) (a : ℤ) {u v : ℝ} (hu : 0 < u)
    (huv : u ≤ v) :
    ∫ x in u..v, evalLogZpow P a x =
      evalLogZpow (antiderivPoly a P) (a - 1) v -
        evalLogZpow (antiderivPoly a P) (a - 1) u := by
  have hsub : Set.uIcc u v ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le huv]; exact fun _ hx ↦ lt_of_lt_of_le hu hx.1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx ↦ hasDerivAt_antiderivPoly_evalLogZpow P a (hsub hx))
    ((continuousOn_evalLogZpow P a).mono hsub).intervalIntegrable

/-- Explicit evaluation of $\int_1^n P(\log x) x^{-a}\,dx$ for all $a \in \mathbb{Z}$ and
$1 \le n$. -/
theorem integral_evalLogZpow_one_natCast (P : Polynomial ℂ) (a : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (1 : ℝ)..(n : ℝ), evalLogZpow P a x =
      evalLogZpow (antiderivPoly a P) (a - 1) (n : ℝ) -
        evalLogZpow (antiderivPoly a P) (a - 1) 1 :=
  integral_evalLogZpow_eq_sub P a zero_lt_one (by exact_mod_cast hn)

/-! ### 3. Taylor Shift and Bounded-Kernel Tail Integrals -/

private def IsLogZpowBigO (b : ℤ) (f : ℕ → ℂ) : Prop :=
  ∃ L : ℕ, f =O[atTop] fun n : ℕ ↦ (Real.log (n : ℝ)) ^ L * (n : ℝ) ^ (-b : ℤ)

private lemma isLogZpowBigO_zero (b : ℤ) : IsLogZpowBigO b (fun _ ↦ 0) :=
  ⟨0, isBigO_zero _ _⟩

private lemma isBigO_log_pow_mono {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {b : ℤ} {f : ℕ → ℂ}
    (hf : f =O[atTop] fun n : ℕ ↦ (Real.log (n : ℝ)) ^ L₁ * (n : ℝ) ^ (-b : ℤ)) :
    f =O[atTop] fun n : ℕ ↦ (Real.log (n : ℝ)) ^ L₂ * (n : ℝ) ^ (-b : ℤ) := by
  refine hf.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1)] with n hn
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hn
  have hz : 0 ≤ (n : ℝ) ^ (-b : ℤ) := zpow_nonneg (lt_of_lt_of_le (Real.exp_pos 1) hn).le _
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hz),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hz), one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlog1 hL) hz

private lemma IsLogZpowBigO.add {b : ℤ} {f g : ℕ → ℂ} :
    IsLogZpowBigO b f → IsLogZpowBigO b g → IsLogZpowBigO b (fun n ↦ f n + g n)
  | ⟨L₁, hf⟩, ⟨L₂, hg⟩ => ⟨max L₁ L₂, (isBigO_log_pow_mono (le_max_left L₁ L₂) hf).add
      (isBigO_log_pow_mono (le_max_right L₁ L₂) hg)⟩

private lemma IsLogZpowBigO.neg {b : ℤ} {f : ℕ → ℂ} :
    IsLogZpowBigO b f → IsLogZpowBigO b (fun n ↦ -f n)
  | ⟨L, hf⟩ => ⟨L, hf.neg_left⟩

private lemma IsLogZpowBigO.sub {b : ℤ} {f g : ℕ → ℂ} (hf : IsLogZpowBigO b f)
    (hg : IsLogZpowBigO b g) : IsLogZpowBigO b (fun n ↦ f n - g n) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

private lemma IsLogZpowBigO.const_mul (c : ℂ) {b : ℤ} {f : ℕ → ℂ} :
    IsLogZpowBigO b f → IsLogZpowBigO b (fun n ↦ c * f n)
  | ⟨L, hf⟩ => ⟨L, hf.const_mul_left c⟩

private lemma isLogZpowBigO_finset_sum {ι : Type*} (s : Finset ι) {b : ℤ} (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, IsLogZpowBigO b (f i)) : IsLogZpowBigO b (fun n ↦ ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLogZpowBigO_zero b
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma IsLogZpowBigO.congr_eventually {b : ℤ} {f g : ℕ → ℂ} :
    IsLogZpowBigO b f → f =ᶠ[atTop] g → IsLogZpowBigO b g
  | ⟨L, hf⟩, hfg => ⟨L, hf.congr' hfg EventuallyEq.rfl⟩

private lemma IsLogZpowBigO.mono {b₁ b₂ : ℤ} (hb : b₂ ≤ b₁) {f : ℕ → ℂ} :
    IsLogZpowBigO b₁ f → IsLogZpowBigO b₂ f
  | ⟨L, hf⟩ => ⟨L, hf.trans (IsBigO.of_bound 1 (by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1)] with n hn
      have hx1 : 1 ≤ (n : ℝ) := le_trans (Real.one_lt_exp_iff.mpr zero_lt_one).le hn
      have hlog0 : 0 ≤ (Real.log (n : ℝ)) ^ L := pow_nonneg (Real.log_nonneg hx1) _
      rw [Real.norm_of_nonneg (mul_nonneg hlog0 (zpow_nonneg (by linarith) _)),
        Real.norm_of_nonneg (mul_nonneg hlog0 (zpow_nonneg (by linarith) _)), one_mul]
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hx1 (by omega)) hlog0))⟩

private lemma IsLogZpowBigO.mul_bounded {u : ℕ → ℂ} {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) {b : ℤ}
    {f : ℕ → ℂ} : IsLogZpowBigO b f → IsLogZpowBigO b (fun n ↦ u n * f n)
  | ⟨L, hf⟩ => ⟨L, ((IsBigO.of_bound M (Filter.Eventually.of_forall fun n ↦
      by simpa using hu n)).mul hf).congr_right fun _ ↦ one_mul _⟩

private lemma isLogZpowBigO_evalLogZpow (P : Polynomial ℂ) {a b : ℤ} (hba : b ≤ a) :
    IsLogZpowBigO b (fun n ↦ evalLogZpow P a (n : ℝ)) :=
  IsLogZpowBigO.mono hba ⟨P.natDegree, evalLogZpow_isBigO_log_pow_zpow P a⟩

private lemma IsLogZpowBigO.isLittleO_rpow {b : ℤ} {f : ℕ → ℂ} :
    IsLogZpowBigO b f → ∀ {β : ℝ}, β < (b : ℝ) → f =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-β)
  | ⟨_, hf⟩, _, hβ => isLittleO_rpow_of_isBigO_log_pow_zpow hf hβ

private noncomputable def taylorRemEvalLogZpow (P : Polynomial ℂ) (a : ℤ) (d : ℕ) (x δ : ℝ) : ℂ :=
  evalLogZpow P a (x + δ) - ∑ j ∈ Finset.range (d + 1),
    (((δ : ℂ) ^ j / (j.factorial : ℂ)) • evalLogZpow (iterDerivPoly a j P) (a + j) x)

private lemma zpow_add_shift_le {x s T : ℝ} (hx : 1 ≤ x) (hs0 : 0 ≤ s) (hsT : s ≤ T) (m : ℤ) :
    (x + s) ^ m ≤ max 1 ((1 + T) ^ m) * x ^ m := by
  have hT0 : 0 ≤ T := le_trans hs0 hsT
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simp only [zpow_natCast]
    have hk := pow_le_pow_left₀ (by linarith) (by nlinarith : x + s ≤ (1 + T) * x) k
    rw [mul_pow] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) k))
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    rw [show m = -(k : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    refine (inv_anti₀ (pow_pos (by linarith : 0 < x) k)
      (pow_le_pow_left₀ (by linarith : 0 ≤ x) (by linarith : x ≤ x + s) k)).trans ?_
    simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (((1 + T) ^ (-(k : ℤ)))))
      (inv_nonneg.mpr (pow_nonneg (by linarith : 0 ≤ x) k))

private lemma norm_evalLogZpow_shift_le {P : Polynomial ℂ} {a : ℤ} {x s T : ℝ}
    (hx : Real.exp 1 ≤ x) (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    ‖evalLogZpow P a (x + s)‖ ≤
      (polyCoeffNormSum P * (Real.log (1 + T) + 1) ^ P.natDegree * max 1 ((1 + T) ^ (-a : ℤ))) *
        ((Real.log x) ^ P.natDegree * x ^ (-a : ℤ)) := by
  have hT0 : 0 ≤ T := le_trans hs0 hsT
  have hx1 : 1 ≤ x := le_trans (Real.one_lt_exp_iff.mpr zero_lt_one).le hx
  have hlog1 : 1 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hlogT0 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (x + s) ≤ (Real.log (1 + T) + 1) * Real.log x := by
    have h1 := Real.log_le_log (by linarith) (by nlinarith : x + s ≤ (1 + T) * x)
    rw [Real.log_mul (by linarith) (by linarith)] at h1; nlinarith
  have hpow_le : (Real.log (x + s)) ^ P.natDegree ≤
      (Real.log (1 + T) + 1) ^ P.natDegree * (Real.log x) ^ P.natDegree := by
    simpa [mul_pow] using pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le P.natDegree
  have hprod : (Real.log (x + s)) ^ P.natDegree * (x + s) ^ (-a : ℤ) ≤
      ((Real.log (1 + T) + 1) ^ P.natDegree * max 1 ((1 + T) ^ (-a : ℤ))) *
        ((Real.log x) ^ P.natDegree * x ^ (-a : ℤ)) := by
    calc (Real.log (x + s)) ^ P.natDegree * (x + s) ^ (-a : ℤ)
        ≤ ((Real.log (1 + T) + 1) ^ P.natDegree * (Real.log x) ^ P.natDegree) *
            (max 1 ((1 + T) ^ (-a : ℤ)) * x ^ (-a : ℤ)) :=
          mul_le_mul hpow_le (zpow_add_shift_le hx1 hs0 hsT (-a)) (zpow_nonneg (by linarith) _)
            (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
      _ = _ := by ring
  exact (norm_evalLogZpow_le_of_exp_one_le P a (by linarith)).trans (by
    have := mul_le_mul_of_nonneg_left hprod (polyCoeffNormSum_nonneg P); linarith)

private lemma hasDerivAt_taylorRemEvalLogZpow_succ (P : Polynomial ℂ) (a : ℤ) (d : ℕ)
    {x s : ℝ} (hxs : 0 < x + s) :
    HasDerivAt (fun u : ℝ ↦ taylorRemEvalLogZpow P a (d + 1) x u)
      (taylorRemEvalLogZpow (derivPolyOp a P) (a + 1) d x s) s := by
  have hmain := HasDerivAt.comp_const_add x s (hasDerivAt_evalLogZpow P a hxs)
  have hpoly : HasDerivAt
      (fun u : ℝ ↦ ∑ j ∈ Finset.range (d + 1 + 1),
        (((u : ℂ) ^ j / (j.factorial : ℂ)) • evalLogZpow (iterDerivPoly a j P) (a + j) x))
      (∑ j ∈ Finset.range (d + 1),
        (((s : ℂ) ^ j / (j.factorial : ℂ)) •
          evalLogZpow (iterDerivPoly (a + 1) j (derivPolyOp a P)) ((a + 1) + j) x)) s := by
    have hsplit : (fun u : ℝ ↦ ∑ j ∈ Finset.range (d + 1 + 1),
        (((u : ℂ) ^ j / (j.factorial : ℂ)) • evalLogZpow (iterDerivPoly a j P) (a + j) x)) =
        fun u : ℝ ↦ (∑ j ∈ Finset.range (d + 1),
          (((u : ℂ) ^ (j + 1) / ((j + 1).factorial : ℂ)) •
            evalLogZpow (iterDerivPoly a (j + 1) P) (a + (j + 1 : ℕ)) x)) +
          evalLogZpow P a x := by ext u; rw [Finset.sum_range_succ']; simp
    rw [hsplit]
    exact (HasDerivAt.fun_sum fun j _ ↦ by
      have hu : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (j + 1)) (((j + 1 : ℕ) : ℂ) * (s : ℂ) ^ j) s := by
        simpa using ((hasDerivAt_id' s).pow (j + 1)).ofReal_comp
      have hterm := (hu.div_const ((j + 1).factorial : ℂ)).mul_const
        (evalLogZpow (iterDerivPoly a (j + 1) P) (a + (j + 1 : ℕ)) x)
      have hval : (((j + 1 : ℕ) : ℂ) * (s : ℂ) ^ j / ((j + 1).factorial : ℂ)) *
          evalLogZpow (iterDerivPoly a (j + 1) P) (a + (j + 1 : ℕ)) x =
          (((s : ℂ) ^ j / (j.factorial : ℂ)) •
            evalLogZpow (iterDerivPoly (a + 1) j (derivPolyOp a P)) ((a + 1) + j) x) := by
        have hj0 : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
        rw [iterDerivPoly_succ_left,
          show a + ((j + 1 : ℕ) : ℤ) = (a + 1) + (j : ℤ) by push_cast; ring,
          Nat.factorial_succ, Nat.cast_mul, smul_eq_mul]
        field_simp [hj0]
      rw [hval] at hterm
      exact hterm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).add_const _
  exact (hmain.sub hpoly).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma norm_taylorRemEvalLogZpow_le (T : ℝ) (hT : 0 ≤ T) (d : ℕ) :
    ∀ (P : Polynomial ℂ) (a : ℤ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃x δ : ℝ⦄, Real.exp 1 ≤ x → 0 ≤ δ → δ ≤ T →
        ‖taylorRemEvalLogZpow P a d x δ‖ ≤
          C * ((Real.log x) ^ P.natDegree * x ^ (-(a + (d : ℤ) + 1))) := by
  induction d with
  | zero =>
    intro P a; let Q := derivPolyOp a P
    let K : ℝ := polyCoeffNormSum Q * (Real.log (1 + T) + 1) ^ Q.natDegree *
      max 1 ((1 + T) ^ (-(a + 1) : ℤ))
    have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (polyCoeffNormSum_nonneg Q)
      (pow_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + T)]) _))
      (le_trans zero_le_one (le_max_left _ _))
    refine ⟨T * K, mul_nonneg hT hK0, fun x δ hx hδ0 hδT ↦ ?_⟩
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog1 : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hrem : taylorRemEvalLogZpow P a 0 x δ =
        ∫ s in (0 : ℝ)..δ, evalLogZpow Q (a + 1) (x + s) := by
      have hderiv : ∀ s ∈ Set.uIcc 0 δ, HasDerivAt (fun u : ℝ ↦ evalLogZpow P a (x + u))
          (evalLogZpow Q (a + 1) (x + s)) s := fun s hs ↦ by
        rw [Set.uIcc_of_le hδ0] at hs
        exact HasDerivAt.comp_const_add x s (hasDerivAt_evalLogZpow P a (by linarith [hs.1]))
      have hcont : ContinuousOn (fun s : ℝ ↦ evalLogZpow Q (a + 1) (x + s)) (Set.uIcc 0 δ) :=
        (continuousOn_evalLogZpow Q (a + 1)).comp (continuous_const.add continuous_id).continuousOn
          (by rw [Set.uIcc_of_le hδ0]; exact fun s hs ↦ show 0 < x + s by linarith [hs.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
        taylorRemEvalLogZpow, Finset.sum_range_one]; simp
    rw [hrem, show (-(a + (0 : ℕ) + 1) : ℤ) = -(a + 1) by push_cast; ring]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K * ((Real.log x) ^ P.natDegree * x ^ (-(a + 1) : ℤ))) fun s hs ↦ by
        rw [Set.uIoc_of_le hδ0] at hs
        exact (norm_evalLogZpow_shift_le hx hs.1.le (hs.2.trans hδT)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hlog1 (natDegree_derivPolyOp_le a P))
            (zpow_nonneg hx0.le _)) hK0)
    rw [sub_zero, abs_of_nonneg hδ0] at hint
    have hpos : 0 ≤ (Real.log x) ^ P.natDegree * x ^ (-(a + 1) : ℤ) :=
      mul_nonneg (pow_nonneg (by linarith) _) (zpow_nonneg hx0.le _)
    exact hint.trans (by nlinarith [mul_le_mul_of_nonneg_right hδT (mul_nonneg hK0 hpos)])
  | succ d ih =>
    intro P a; obtain ⟨C, hC0, hC⟩ := ih (derivPolyOp a P) (a + 1)
    refine ⟨T * C, mul_nonneg hT hC0, fun x δ hx hδ0 hδT ↦ ?_⟩
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog1 : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hderiv : ∀ s ∈ Set.uIcc 0 δ, HasDerivAt (fun u : ℝ ↦ taylorRemEvalLogZpow P a (d + 1) x u)
        (taylorRemEvalLogZpow (derivPolyOp a P) (a + 1) d x s) s := fun s hs ↦ by
      rw [Set.uIcc_of_le hδ0] at hs
      exact hasDerivAt_taylorRemEvalLogZpow_succ P a d (by linarith [hs.1])
    have hcont : ContinuousOn (fun s : ℝ ↦ taylorRemEvalLogZpow (derivPolyOp a P) (a + 1) d x s)
        (Set.uIcc 0 δ) := by
      rw [Set.uIcc_of_le hδ0]
      exact ((continuousOn_evalLogZpow _ _).comp (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ show 0 < x + s by linarith [hs.1]).sub
        (continuous_finsetSum _ fun j _ ↦
          (((Complex.continuous_ofReal.pow j).div_const _).mul continuous_const)).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have h0 : taylorRemEvalLogZpow P a (d + 1) x 0 = 0 := by
      rw [taylorRemEvalLogZpow, Finset.sum_range_succ']; simp [zero_pow (Nat.succ_ne_zero _)]
    rw [h0, sub_zero] at hftc; rw [← hftc]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C * ((Real.log x) ^ P.natDegree * x ^ (-(a + ((d + 1 : ℕ) : ℤ) + 1)))) fun s hs ↦ by
        rw [Set.uIoc_of_le hδ0] at hs
        have hs' := hC hx hs.1.le (hs.2.trans hδT)
        rw [show -((a + 1) + (d : ℤ) + 1) = -(a + ((d + 1 : ℕ) : ℤ) + 1) by push_cast; ring] at hs'
        exact hs'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hlog1 (natDegree_derivPolyOp_le a P))
          (zpow_nonneg hx0.le _)) hC0)
    rw [sub_zero, abs_of_nonneg hδ0] at hint
    have hpos : 0 ≤ (Real.log x) ^ P.natDegree * x ^ (-(a + ((d + 1 : ℕ) : ℤ) + 1)) :=
      mul_nonneg (pow_nonneg (by linarith) _) (zpow_nonneg hx0.le _)
    exact hint.trans (by nlinarith [mul_le_mul_of_nonneg_right hδT (mul_nonneg hC0 hpos)])

/-- Taylor expansion of `evalLogZpow P a (n + t)` at integer offset $t \in \mathbb{N}$ to order
$d \in \mathbb{N}$ with explicit $O((\log n)^{\deg P} n^{-(a + d + 1)})$ remainder. -/
theorem taylor_evalLogZpow_nat_add_isBigO (P : Polynomial ℂ) (a : ℤ) (t d : ℕ) :
    (fun n : ℕ ↦ evalLogZpow P a ((n + t : ℕ) : ℝ) -
        ∑ j ∈ Finset.range (d + 1),
          (((t : ℂ) ^ j / (j.factorial : ℂ)) •
            evalLogZpow (iterDerivPoly a j P) (a + j) (n : ℝ)))
      =O[atTop] fun n : ℕ ↦ (Real.log (n : ℝ)) ^ P.natDegree * (n : ℝ) ^ (-(a + d + 1 : ℤ)) := by
  obtain ⟨C, _, hC⟩ := norm_taylorRemEvalLogZpow_le (t : ℝ) (Nat.cast_nonneg t) d P a
  refine IsBigO.of_bound C ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1)] with n hn
  have hx1 : 1 ≤ (n : ℝ) := le_trans (Real.one_lt_exp_iff.mpr zero_lt_one).le hn
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg hx1) _)
    (zpow_nonneg (by linarith) _))]
  simpa [taylorRemEvalLogZpow, Nat.cast_add] using hC hn (Nat.cast_nonneg t) le_rfl

/-- Little-$o$ corollary of `taylor_evalLogZpow_nat_add_isBigO` for any $\beta < a + d + 1$. -/
theorem taylor_evalLogZpow_nat_add_isLittleO_rpow (P : Polynomial ℂ) (a : ℤ) (t d : ℕ)
    {β : ℝ} (hβ : β < ((a + d + 1 : ℤ) : ℝ)) :
    (fun n : ℕ ↦ evalLogZpow P a ((n + t : ℕ) : ℝ) -
        ∑ j ∈ Finset.range (d + 1),
          (((t : ℂ) ^ j / (j.factorial : ℂ)) •
            evalLogZpow (iterDerivPoly a j P) (a + j) (n : ℝ)))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-β) :=
  isLittleO_rpow_of_isBigO_log_pow_zpow (taylor_evalLogZpow_nat_add_isBigO P a t d) hβ

private lemma summable_and_tsum_le_of_telescope {w g : ℕ → ℝ} {N₀ : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ m, 0 ≤ w m) (hg : ∀ m, N₀ ≤ m → 0 ≤ g m)
    (htel : ∀ m, N₀ ≤ m → w m ≤ K * (g m - g (m + 1))) :
    Summable w ∧ ∀ n, N₀ ≤ n → (∑' j : ℕ, w (j + n)) ≤ K * g n := by
  have hpart : ∀ n k : ℕ, N₀ ≤ n → ∑ j ∈ Finset.range k, w (j + n) ≤ K * g n := fun n k hn ↦ by
    have h1 : ∑ j ∈ Finset.range k, w (j + n) ≤
        ∑ j ∈ Finset.range k, K * (g (j + n) - g (j + 1 + n)) :=
      Finset.sum_le_sum fun j _ ↦ by
        simpa only [Nat.add_right_comm j 1 n] using htel (j + n) (by omega)
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j ↦ g (j + n)) k, Nat.zero_add] at h1
    linarith [mul_nonneg hK (hg (k + n) (by omega))]
  have hsumm : Summable w := by
    refine summable_of_sum_range_le hw (c := (∑ m ∈ Finset.range N₀, w m) + K * g N₀) fun M ↦ ?_
    by_cases hM : M ≤ N₀
    · linarith [Finset.sum_le_sum_of_subset_of_nonneg (f := w) (Finset.range_mono hM)
        fun i _ _ ↦ hw i, mul_nonneg hK (hg N₀ le_rfl)]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hM)
      rw [Finset.sum_range_add]
      simpa only [Nat.add_comm N₀] using add_le_add le_rfl (hpart N₀ k le_rfl)
  exact ⟨hsumm, fun n hn ↦
    (hsumm.comp_injective (add_left_injective n)).tsum_le_of_sum_range_le fun k ↦ hpart n k hn⟩

private lemma log_pow_zpow_le_telescope (L : ℕ) {a : ℤ} (ha : 2 ≤ a) {m : ℕ}
    (hm : Real.exp (max 1 (2 * (L : ℝ))) ≤ (m : ℝ)) :
    (Real.log (m : ℝ)) ^ L * (m : ℝ) ^ (-a : ℤ) ≤
      (2 * (2 : ℝ) ^ (a : ℤ)) *
        ((Real.log (m : ℝ)) ^ L * (m : ℝ) ^ (-(a - 1) : ℤ) -
          (Real.log ((m + 1 : ℕ) : ℝ)) ^ L * ((m + 1 : ℕ) : ℝ) ^ (-(a - 1) : ℤ)) := by
  have hm1 : 1 ≤ (m : ℝ) := le_trans (Real.one_lt_exp_iff.mpr zero_lt_one).le
    (le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hm)
  let g : ℝ → ℝ := fun x ↦ (Real.log x) ^ L * x ^ (-(a - 1) : ℤ)
  let g' : ℝ → ℝ := fun x ↦
    if L = 0 then -((a - 1 : ℤ) : ℝ) * x ^ (-a : ℤ)
    else (((L : ℝ) - ((a - 1 : ℤ) : ℝ) * Real.log x) * (Real.log x) ^ (L - 1)) * x ^ (-a : ℤ)
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt g (g' x) x := fun x hx ↦ by
    cases L with
    | zero =>
      simp only [g, g', pow_zero, one_mul, ↓reduceIte]
      convert hasDerivAt_zpow (-(a - 1) : ℤ) x (Or.inl hx.ne') using 1
      rw [show (-(a - 1) - 1 : ℤ) = -a by omega]; push_cast; ring
    | succ k =>
      simp only [g, g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hmul := ((Real.hasDerivAt_log hx.ne').pow (k + 1)).mul
        (hasDerivAt_zpow (-(a - 1) : ℤ) x (Or.inl hx.ne'))
      have hx1 : x⁻¹ * x ^ (-(a - 1) : ℤ) = x ^ (-a : ℤ) := by
        rw [← zpow_neg_one, ← zpow_add₀ hx.ne', show (-1 : ℤ) + -(a - 1) = -a by omega]
      have hval : (((k + 1 : ℕ) : ℝ) * (Real.log x) ^ (k + 1 - 1) * x⁻¹) * x ^ (-(a - 1) : ℤ) +
          (Real.log x) ^ (k + 1) * (((-(a - 1) : ℤ) : ℝ) * x ^ (-(a - 1) - 1 : ℤ)) =
          (((k + 1 : ℕ) : ℝ) - ((a - 1 : ℤ) : ℝ) * Real.log x) *
            (Real.log x) ^ k * x ^ (-a : ℤ) := by
        rw [Nat.add_sub_cancel, show (-(a - 1) - 1 : ℤ) = -a by omega,
          show ((k + 1 : ℕ) : ℝ) * (Real.log x) ^ k * x⁻¹ * x ^ (-(a - 1) : ℤ) =
            ((k + 1 : ℕ) : ℝ) * (Real.log x) ^ k * (x⁻¹ * x ^ (-(a - 1) : ℤ)) by ring,
          hx1, pow_succ]; push_cast; ring
      rw [← hval]; exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have hcont : ContinuousOn (fun x ↦ -g' x) (Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    have hne : ∀ x ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ), x ≠ 0 :=
      fun x hx ↦ (by linarith [hx.1] : 0 < x).ne'
    dsimp only [g']; refine ContinuousOn.neg ?_; split_ifs
    · exact continuousOn_const.mul ((continuousOn_zpow₀ (-a)).mono hne)
    · exact ((continuousOn_const.sub (continuousOn_const.mul
        (Real.continuousOn_log.mono hne))).mul ((Real.continuousOn_log.mono hne).pow _)).mul
        ((continuousOn_zpow₀ (-a)).mono hne)
  have hpoint : ∀ x ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
      (Real.log (m : ℝ)) ^ L * (m : ℝ) ^ (-a : ℤ) ≤ (2 * (2 : ℝ) ^ (a : ℤ)) * (-g' x) := by
    intro x hx; have hx0 : 0 < x := by linarith [hx.1]
    have hlog_max : max 1 (2 * (L : ℝ)) ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_trans hm hx.1)
    have hlog_ge : 2 * (L : ℝ) ≤ Real.log x := le_trans (le_max_right _ _) hlog_max
    have hlog1 : 1 ≤ Real.log x := le_trans (le_max_left _ _) hlog_max
    have hg'_bound : (Real.log x) ^ L * x ^ (-a : ℤ) ≤ 2 * (-g' x) := by
      have ha1 : (1 : ℝ) ≤ ((a - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a - 1)
      have hz0 : 0 ≤ x ^ (-a : ℤ) := zpow_nonneg hx0.le _
      cases L with
      | zero => simp only [g', pow_zero, one_mul, ↓reduceIte, neg_mul, neg_neg]; nlinarith
      | succ k =>
        simp only [g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hlin : (1 / 2 : ℝ) * Real.log x ≤
            ((a - 1 : ℤ) : ℝ) * Real.log x - ((k + 1 : ℕ) : ℝ) := by
          push_cast at ha1 hlog_ge ⊢; nlinarith
        have hmul1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlin (pow_nonneg (by linarith : 0 ≤ Real.log x) k)) hz0
        rw [show (Real.log x) ^ (k + 1) * x ^ (-a : ℤ) =
            2 * ((1 / 2 : ℝ) * Real.log x * (Real.log x) ^ k * x ^ (-a : ℤ)) by rw [pow_succ]; ring,
          show 2 * (-((((k + 1 : ℕ) : ℝ) - ((a - 1 : ℤ) : ℝ) * Real.log x) *
            (Real.log x) ^ k * x ^ (-a : ℤ))) =
            2 * ((((a - 1 : ℤ) : ℝ) * Real.log x - ((k + 1 : ℕ) : ℝ)) *
              (Real.log x) ^ k * x ^ (-a : ℤ)) by ring]
        exact mul_le_mul_of_nonneg_left hmul1 (by norm_num)
    have hlog_mono := pow_le_pow_left₀ (Real.log_nonneg hm1) (Real.log_le_log (by linarith) hx.1) L
    have hz_mono : (m : ℝ) ^ (-a : ℤ) ≤ (2 : ℝ) ^ (a : ℤ) * x ^ (-a : ℤ) := by
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
      have hx2m : x ≤ 2 * (m : ℝ) := by push_cast at hx; linarith [hx.2]
      have hpow : x ^ k ≤ (2 : ℝ) ^ k * (m : ℝ) ^ k := by
        simpa [mul_pow] using pow_le_pow_left₀ hx0.le hx2m k
      have hm_pos : 0 < (m : ℝ) ^ k := pow_pos (by linarith) k
      have h20 : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h1 := mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hx0 k) hpow)
        (by positivity : 0 ≤ (2 : ℝ) ^ k)
      have hsimp : ((2 : ℝ) ^ k * (m : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k = ((m : ℝ) ^ k)⁻¹ := by
        field_simp [h20, hm_pos.ne']
      linarith
    calc (Real.log (m : ℝ)) ^ L * (m : ℝ) ^ (-a : ℤ)
        ≤ (Real.log x) ^ L * ((2 : ℝ) ^ (a : ℤ) * x ^ (-a : ℤ)) :=
          mul_le_mul hlog_mono hz_mono (zpow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
      _ = (2 : ℝ) ^ (a : ℤ) * ((Real.log x) ^ L * x ^ (-a : ℤ)) := by ring
      _ ≤ (2 : ℝ) ^ (a : ℤ) * (2 * (-g' x)) :=
          mul_le_mul_of_nonneg_left hg'_bound (zpow_nonneg (by norm_num) _)
      _ = (2 * (2 : ℝ) ^ (a : ℤ)) * (-g' x) := by ring
  have hint_mono := intervalIntegral.integral_mono_on hle
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (hcont.const_mul _).intervalIntegrable hpoint
  have hftc : ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (-g' x) = g (m : ℝ) - g ((m + 1 : ℕ) : ℝ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -g t)
      (by rw [Set.uIcc_of_le hle]; exact fun x hx ↦ (hderiv x (by linarith [hx.1])).neg)
      hcont.intervalIntegrable]; ring
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hftc,
    show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, smul_eq_mul, one_mul] at hint_mono
  exact hint_mono

/-- Tail integral asymptotic for bounded kernels against `evalLogZpow P a` when $a \ge 2$:
$\int_{m_0}^n K(x) P(\log x) x^{-a}\,dx = c_\infty + O((\log n)^{\deg P} n^{-(a - 1)})$. -/
theorem integral_bounded_mul_evalLogZpow_asymptotic {K : ℝ → ℂ} (m₀ : ℕ)
    {B : ℝ} (hB : ∀ x : ℝ, (m₀ : ℝ) ≤ x → ‖K x‖ ≤ B) (P : Polynomial ℂ) {a : ℤ} (ha : 2 ≤ a)
    (hint : ∀ m : ℕ, m₀ ≤ m →
      IntervalIntegrable (fun x ↦ K x * evalLogZpow P a x) MeasureTheory.volume
        (m : ℝ) ((m + 1 : ℕ) : ℝ)) :
    ∃ c : ℂ,
      (fun n : ℕ ↦ (∫ x in (m₀ : ℝ)..(n : ℝ), K x * evalLogZpow P a x) - c)
        =O[atTop] fun n : ℕ ↦
          (Real.log (n : ℝ)) ^ P.natDegree * (n : ℝ) ^ (-(a - 1 : ℤ)) := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB m₀ le_rfl)
  let L := P.natDegree
  let X₀ : ℝ := Real.exp (max 1 (2 * (L : ℝ)))
  let N₀ : ℕ := max m₀ (Nat.ceil X₀)
  let u : ℕ → ℂ := fun m ↦
    if m₀ ≤ m then ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), K x * evalLogZpow P a x else 0
  let C_u : ℝ := B * (polyCoeffNormSum P * (Real.log 2 + 1) ^ L * max 1 ((2 : ℝ) ^ (-a : ℤ)))
  have hN0_one : ∀ m : ℕ, N₀ ≤ m → 1 ≤ (m : ℝ) ∧ X₀ ≤ (m : ℝ) := fun m hm ↦ by
    have hX : X₀ ≤ (m : ℝ) := le_trans (Nat.le_ceil X₀)
      (by exact_mod_cast le_trans (le_max_right _ _) hm)
    exact ⟨le_trans (Real.one_lt_exp_iff.mpr zero_lt_one).le
      (le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX), hX⟩
  have hu_le : ∀ m : ℕ, N₀ ≤ m → ‖u m‖ ≤ C_u * ((Real.log (m : ℝ)) ^ L * (m : ℝ) ^ (-a : ℤ)) := by
    intro m hm
    have hm_m0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm_e : Real.exp 1 ≤ (m : ℝ) :=
      le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) (hN0_one m hm).2
    simp only [u, ite_eq_left_iff.mpr fun h ↦ absurd hm_m0 h]
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x ↦ K x * evalLogZpow P a x)
      (C := C_u * ((Real.log (m : ℝ)) ^ L * (m : ℝ) ^ (-a : ℤ))) fun x hx ↦ by
        rw [Set.uIoc_of_le hle] at hx; rw [norm_mul]
        have hs := norm_evalLogZpow_shift_le (P := P) (a := a) (x := (m : ℝ)) (s := x - m) (T := 1)
          hm_e (by linarith [hx.1]) (by push_cast at hx; linarith [hx.2])
        rw [add_sub_cancel, show (1 + 1 : ℝ) = 2 by norm_num] at hs
        exact (mul_le_mul (hB x (le_trans (by exact_mod_cast hm_m0) hx.1.le)) hs
          (norm_nonneg _) hB0).trans_eq (by dsimp [C_u, L]; ring)
    simpa [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring] using hnorm
  let g : ℕ → ℝ := fun m ↦ (Real.log (m : ℝ)) ^ L * (m : ℝ) ^ (-(a - 1) : ℤ)
  let w : ℕ → ℝ := fun m ↦ if N₀ ≤ m then (Real.log (m : ℝ)) ^ L * (m : ℝ) ^ (-a : ℤ) else 0
  let K_a : ℝ := 2 * (2 : ℝ) ^ (a : ℤ)
  have hg_nonneg : ∀ m, N₀ ≤ m → 0 ≤ g m := fun m hm ↦
    mul_nonneg (pow_nonneg (Real.log_nonneg (hN0_one m hm).1) _)
      (zpow_nonneg (by linarith [(hN0_one m hm).1]) _)
  have hw_nonneg : ∀ m, 0 ≤ w m := fun m ↦ by
    dsimp [w]; split_ifs with hm
    · exact mul_nonneg (pow_nonneg (Real.log_nonneg (hN0_one m hm).1) _)
        (zpow_nonneg (by linarith [(hN0_one m hm).1]) _)
    · exact le_rfl
  obtain ⟨hw_summ, hw_tsum_le⟩ := summable_and_tsum_le_of_telescope (by positivity : 0 ≤ K_a)
    hw_nonneg hg_nonneg fun m hm ↦ by
      dsimp [w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      exact log_pow_zpow_le_telescope L ha (hN0_one m hm).2
  have hu_summ_norm : Summable (fun m ↦ ‖u m‖) := by
    refine Summable.of_norm_bounded_eventually_nat (hw_summ.mul_left C_u) ?_
    filter_upwards [eventually_ge_atTop N₀] with m hm
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    simpa [w, ite_eq_left_iff.mpr fun h ↦ absurd hm h] using hu_le m hm
  refine ⟨∑' m : ℕ, u m, IsBigO.of_bound (C_u * K_a) ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hadj : ∫ x in (m₀ : ℝ)..(n : ℝ), K x * evalLogZpow P a x = ∑ m ∈ Finset.range n, u m := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_left _ _) hn)
    rw [Finset.sum_range_add, Finset.sum_eq_zero fun m hm ↦ by
        simp [u, Nat.not_le.mpr (Finset.mem_range.mp hm)], zero_add]
    have hstep := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ ↦ ((m₀ + j : ℕ) : ℝ)) (n := d)
      (f := fun x ↦ K x * evalLogZpow P a x) (μ := MeasureTheory.volume)
      fun j _ ↦ by simpa [Nat.add_assoc] using hint (m₀ + j) (Nat.le_add_right m₀ j)
    simp only [Nat.add_zero] at hstep; rw [← hstep]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [u, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right m₀ j) h, Nat.add_assoc]
  have htail : (∑ m ∈ Finset.range n, u m) - ∑' m : ℕ, u m = -∑' j : ℕ, u (j + n) := by
    linear_combination hu_summ_norm.of_norm.sum_add_tsum_nat_add n
  rw [hadj, htail, norm_neg, Real.norm_of_nonneg (hg_nonneg n hn)]
  have htsum1 := norm_tsum_le_tsum_norm (hu_summ_norm.comp_injective (add_left_injective n))
  have htsum2 : (∑' j : ℕ, ‖u (j + n)‖) ≤ C_u * ∑' j : ℕ, w (j + n) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (hu_summ_norm.comp_injective (add_left_injective n))
      ((hw_summ.comp_injective (add_left_injective n)).mul_left C_u)
    have hjn : N₀ ≤ j + n := by omega
    simpa [w, ite_eq_left_iff.mpr fun h ↦ absurd hjn h] using hu_le (j + n) hjn
  have hCu0 : 0 ≤ C_u := mul_nonneg hB0 (mul_nonneg (mul_nonneg (polyCoeffNormSum_nonneg P)
    (pow_nonneg (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) L))
    (le_trans zero_le_one (le_max_left _ _)))
  exact htsum1.trans (htsum2.trans (by nlinarith [hw_tsum_le n hn]))

/-! ### 4. Main Asymptotic Summation Theorems -/

private lemma rpow_neg_succ_le_telescope {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ (-(β + 1)) ≤
      ((2 : ℝ) ^ (β + 1) / β) * ((m : ℝ) ^ (-β) - ((m + 1 : ℕ) : ℝ) ^ (-β)) := by
  have hm0 : 0 < (m : ℝ) := by positivity
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have hderiv : ∀ x ∈ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(t ^ (-β))) (β * x ^ (-(β + 1))) x := by
    rw [Set.uIcc_of_le hle]; intro x hx
    convert (Real.hasDerivAt_rpow_const (p := -β) (Or.inl (lt_of_lt_of_le hm0 hx.1).ne')).neg
      using 1
    rw [show -β - 1 = -(β + 1) by ring]; ring
  have hcont : ContinuousOn (fun x : ℝ ↦ β * x ^ (-(β + 1)))
      (Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    exact continuousOn_const.mul
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (lt_of_lt_of_le hm0 hx.1).ne')
  have hftc : ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), β * x ^ (-(β + 1)) =
      (m : ℝ) ^ (-β) - ((m + 1 : ℕ) : ℝ) ^ (-β) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; ring
  have hpt : ∀ x ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
      (m : ℝ) ^ (-(β + 1)) ≤ ((2 : ℝ) ^ (β + 1) / β) * (β * x ^ (-(β + 1))) := fun x hx ↦ by
    have hx0 : 0 < x := lt_of_lt_of_le hm0 hx.1
    have hx2m : x ≤ 2 * (m : ℝ) := by
      have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast at hx; linarith [hx.2]
    have hrpow : (2 * (m : ℝ)) ^ (-(β + 1)) ≤ x ^ (-(β + 1)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hx0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) (Real.rpow_le_rpow hx0.le hx2m (by linarith))
    rw [Real.mul_rpow (by norm_num) hm0.le, Real.rpow_neg (by norm_num)] at hrpow
    have h2pos : 0 < (2 : ℝ) ^ (β + 1) := Real.rpow_pos_of_pos (by norm_num) _
    calc (m : ℝ) ^ (-(β + 1))
        = (2 : ℝ) ^ (β + 1) * (((2 : ℝ) ^ (β + 1))⁻¹ * (m : ℝ) ^ (-(β + 1))) := by
          field_simp [h2pos.ne']
      _ ≤ (2 : ℝ) ^ (β + 1) * x ^ (-(β + 1)) := mul_le_mul_of_nonneg_left hrpow h2pos.le
      _ = ((2 : ℝ) ^ (β + 1) / β) * (β * x ^ (-(β + 1))) := by field_simp [hβ.ne']
  have hint := intervalIntegral.integral_mono_on hle
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (hcont.const_mul _).intervalIntegrable hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hftc,
    show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, smul_eq_mul, one_mul] at hint
  exact hint

/-- **Explicit `tsum` asymptotic for $o(n^{-(\beta + 1)})$ partial sums**: if $\beta > 0$ and
$e(m) = o(m^{-(\beta + 1)})$, then $\sum_m \|e(m)\| < \infty$ and
$\sum_{0 < m < n} e(m) = \sum_{m \ge 1} e(m) + o(n^{-\beta})$. -/
theorem sum_isLittleO_rpow_tsum_asymptotic {β : ℝ} (hβ : 0 < β) {e : ℕ → ℂ}
    (he : e =o[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-(β + 1))) :
    Summable (fun m : ℕ ↦ ‖e m‖) ∧
      (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n, e m) - ∑' m : ℕ, (if m = 0 then 0 else e m))
        =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-β) := by
  let K : ℝ := (2 : ℝ) ^ (β + 1) / β
  have hK : 0 < K := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hβ
  let w : ℕ → ℝ := fun m ↦ if m = 0 then 0 else (m : ℝ) ^ (-(β + 1))
  obtain ⟨hw_summ, hw_tsum_le⟩ := summable_and_tsum_le_of_telescope (w := w)
    (g := fun m : ℕ ↦ (m : ℝ) ^ (-β)) (N₀ := 1) hK.le
    (fun m ↦ by dsimp [w]; split_ifs <;> positivity)
    (fun m _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _) fun m hm ↦ by
      dsimp [w]; rw [ite_eq_right_iff.mpr (by omega)]; exact rpow_neg_succ_le_telescope hβ hm
  have he_summ_norm : Summable (fun m : ℕ ↦ ‖e m‖) := by
    obtain ⟨C, hC⟩ := he.isBigO.bound
    refine Summable.of_norm_bounded_eventually_nat (hw_summ.mul_left (max C 0)) ?_
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC
    filter_upwards [eventually_ge_atTop (max N₁ 1)] with m hm
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hb := hN₁ m (le_trans (le_max_left _ _) hm)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)] at hb
    dsimp [w]; rw [ite_eq_right_iff.mpr (by omega)]
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.rpow_nonneg (Nat.cast_nonneg m) _))
  refine ⟨he_summ_norm, isLittleO_iff.mpr fun ε hε ↦ ?_⟩
  let e' : ℕ → ℂ := fun m ↦ if m = 0 then 0 else e m
  have he'_summ_norm : Summable (fun m ↦ ‖e' m‖) :=
    Summable.of_norm_bounded he_summ_norm fun m ↦ by dsimp [e']; split_ifs <;> simp
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (he.bound (div_pos hε hK))
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hsum_eq : ∑ m ∈ Finset.Ioo 0 n, e m = ∑ m ∈ Finset.range n, e' m := by
    have hsplit : Finset.range n = insert 0 (Finset.Ioo 0 n) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hsplit, Finset.sum_insert (by simp), show e' 0 = 0 by simp [e'], zero_add]
    exact Finset.sum_congr rfl fun m hm ↦ by
      have := (Finset.mem_Ioo.mp hm).1; dsimp [e']; rw [ite_eq_right_iff.mpr (by omega)]
  have htail : (∑ m ∈ Finset.range n, e' m) - ∑' m : ℕ, e' m = -∑' j : ℕ, e' (j + n) := by
    linear_combination he'_summ_norm.of_norm.sum_add_tsum_nat_add n
  rw [hsum_eq, htail, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have h1 := norm_tsum_le_tsum_norm (he'_summ_norm.comp_injective (add_left_injective n))
  have h2 : (∑' j : ℕ, ‖e' (j + n)‖) ≤ (ε / K) * ∑' j : ℕ, w (j + n) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (he'_summ_norm.comp_injective (add_left_injective n))
      ((hw_summ.comp_injective (add_left_injective n)).mul_left (ε / K))
    have hjn0 : j + n ≠ 0 := by omega
    dsimp [e', w]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjn0, ite_eq_right_iff.mpr fun h ↦ absurd h hjn0]
    have hb := hN₀ (j + n) (by omega)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hb
  exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left (hw_tsum_le n hn1)
    (div_nonneg hε.le hK.le)).trans_eq (by field_simp [hK.ne'])))

/-- **Asymptotic expansion for $o(n^{-(\beta + 1)})$ partial sums**: for any $\beta > 0$ and
$e(m) = o(m^{-(\beta + 1)})$, $\sum_m \|e(m)\| < \infty$ and there exists $c_0 \in \mathbb{C}$
with $\sum_{0 < m < n} e(m) = c_0 + o(n^{-\beta})$. -/
theorem sum_isLittleO_rpow_asymptotic {β : ℝ} (hβ : 0 < β) {e : ℕ → ℂ}
    (he : e =o[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-(β + 1))) :
    Summable (fun m : ℕ ↦ ‖e m‖) ∧
      ∃ c₀ : ℂ, (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n, e m) - c₀)
        =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-β) :=
  let ⟨hs, ho⟩ := sum_isLittleO_rpow_tsum_asymptotic hβ he; ⟨hs, _, ho⟩

/-- Integer-exponent specialization of `sum_isLittleO_rpow_asymptotic` for $A \ge 1$. -/
theorem sum_isLittleO_zpow_asymptotic {A : ℤ} (hA : 1 ≤ A) {e : ℕ → ℂ}
    (he : e =o[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-(A + 1 : ℤ))) :
    Summable (fun m : ℕ ↦ ‖e m‖) ∧
      ∃ c₀ : ℂ, (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n, e m) - c₀)
        =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ) := by
  obtain ⟨hs, c₀, ho⟩ := sum_isLittleO_rpow_asymptotic (by exact_mod_cast hA : 0 < (A : ℝ))
    (he.congr_right fun m ↦ by rw [← Real.rpow_intCast]; push_cast; rfl)
  exact ⟨hs, c₀, ho.congr_right fun n ↦ by rw [← Real.rpow_intCast, Int.cast_neg]⟩

private lemma intervalIntegrable_periodicBernoulli_mul_complex (M : ℕ) {u v : ℝ} (huv : u ≤ v)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc u v)) :
    IntervalIntegrable (fun x ↦ (Asymptotics.periodicBernoulli M x : ℂ) * g x)
      MeasureTheory.volume u v :=
  ⟨(hg.intervalIntegrable_of_Icc huv).1.bdd_mul
    (Complex.continuous_ofReal.measurable.comp
      (Asymptotics.measurable_periodicBernoulli M)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound M x),
   by rw [Set.Ioc_eq_empty (not_lt.mpr huv)]; exact MeasureTheory.integrableOn_empty⟩

private lemma sum_Ioo_nat_eq_sum_Ioc_int (f : ℝ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Ioo 0 n, f (m : ℝ) =
      f 1 + (∑ k ∈ Finset.Ioc (1 : ℤ) (n : ℤ), f (k : ℝ)) - f (n : ℝ) := by
  have hcast : ∑ k ∈ Finset.Ioc (1 : ℤ) (n : ℤ), f (k : ℝ) = ∑ m ∈ Finset.Ioc 1 n, f (m : ℝ) := by
    refine (Finset.sum_nbij (Nat.cast : ℕ → ℤ)
      (fun m hm ↦ by simp only [Finset.mem_Ioc] at hm ⊢; exact_mod_cast hm)
      (fun _ _ _ _ h ↦ Nat.cast_injective h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Ioc] at hk ⊢
    exact ⟨k.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  have hins : insert 1 (Finset.Ioc 1 n) = insert n (Finset.Ioo 0 n) := by
    ext m; simp only [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Ioo]; omega
  have hsum := congrArg (fun s : Finset ℕ ↦ ∑ m ∈ s, f (m : ℝ)) hins
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Nat.cast_one, ← hcast] at hsum
  linear_combination -hsum

private lemma sum_Ioc_euler_maclaurin_complex {D : ℕ → ℝ → ℂ} {M : ℕ} (hM : 1 ≤ M) {n : ℕ}
    (hn : 1 ≤ n)
    (hderiv : ∀ r < M, ∀ x ∈ Set.Icc (1 : ℝ) (n : ℝ), HasDerivAt (D r) (D (r + 1) x) x)
    (hcont : ContinuousOn (D M) (Set.Icc (1 : ℝ) (n : ℝ))) :
    ∑ k ∈ Finset.Ioc (1 : ℤ) (n : ℤ), D 0 k =
      (∫ x in (1 : ℝ)..(n : ℝ), D 0 x) + (D 0 n - D 0 1) / 2 +
      (∑ r ∈ Finset.Icc 2 M,
        (((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ) : ℝ) : ℂ) *
          (D (r - 1) n - D (r - 1) 1)) +
      (((-1 : ℝ) ^ (M + 1) / (M.factorial : ℝ) : ℝ) : ℂ) *
        ∫ x in (1 : ℝ)..(n : ℝ), (Asymptotics.periodicBernoulli M x : ℂ) * D M x := by
  have hle : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hleZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hD0_int : IntervalIntegrable (D 0) MeasureTheory.volume 1 n :=
    ContinuousOn.intervalIntegrable_of_Icc hle fun x hx ↦
      (hderiv 0 hM x hx).continuousAt.continuousWithinAt
  have hDM_int := intervalIntegrable_periodicBernoulli_mul_complex M hle hcont
  have hre := Asymptotics.sum_Ioc_euler_maclaurin_derivChain (D := fun r x ↦ (D r x).re) hM hleZ
    (fun r hr x hx ↦
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hderiv r hr x (by simpa using hx)))
    (Complex.continuous_re.comp_continuousOn (by simpa using hcont))
  have him := Asymptotics.sum_Ioc_euler_maclaurin_derivChain (D := fun r x ↦ (D r x).im) hM hleZ
    (fun r hr x hx ↦
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hderiv r hr x (by simpa using hx)))
    (Complex.continuous_im.comp_continuousOn (by simpa using hcont))
  have hre0 : ∫ x in (1 : ℝ)..(n : ℝ), (D 0 x).re = (∫ x in (1 : ℝ)..(n : ℝ), D 0 x).re :=
    Complex.reCLM.intervalIntegral_comp_comm hD0_int
  have him0 : ∫ x in (1 : ℝ)..(n : ℝ), (D 0 x).im = (∫ x in (1 : ℝ)..(n : ℝ), D 0 x).im :=
    Complex.imCLM.intervalIntegral_comp_comm hD0_int
  have hreM : ∫ x in (1 : ℝ)..(n : ℝ), Asymptotics.periodicBernoulli M x * (D M x).re =
      (∫ x in (1 : ℝ)..(n : ℝ), (Asymptotics.periodicBernoulli M x : ℂ) * D M x).re := by
    simpa using Complex.reCLM.intervalIntegral_comp_comm hDM_int
  have himM : ∫ x in (1 : ℝ)..(n : ℝ), Asymptotics.periodicBernoulli M x * (D M x).im =
      (∫ x in (1 : ℝ)..(n : ℝ), (Asymptotics.periodicBernoulli M x : ℂ) * D M x).im := by
    simpa using Complex.imCLM.intervalIntegral_comp_comm hDM_int
  apply Complex.ext
  · simp only [Complex.add_re, Complex.re_sum, Complex.div_ofNat_re, Complex.sub_re,
      Complex.re_ofReal_mul, Int.cast_one, Int.cast_natCast] at hre ⊢
    rw [← hre0, ← hreM]; exact hre
  · simp only [Complex.add_im, Complex.im_sum, Complex.div_ofNat_im, Complex.sub_im,
      Complex.im_ofReal_mul, Int.cast_one, Int.cast_natCast] at him ⊢
    rw [← him0, ← himM]; exact him

/-- **Untwisted polynomial-logarithmic power summation**: for any $a \in \mathbb{Z}$,
$Q \in \mathbb{C}[X]$, and $A \in \mathbb{Z}$ with $a - 1 \le A$, there exist $d \in \mathbb{C}$
and $Q_{\mathrm{coeff}} : \mathbb{N} \to \mathbb{C}[X]$ such that
$\sum_{0 < m < n} Q(\log m) m^{-a} = d + \sum_{j=0}^{A - a + 1} Q_j(\log n) n^{-(a - 1 + j)} +
o(n^{-(A + \varepsilon)})$ for every $0 < \varepsilon < 1$ (and $o(n^{-A})$). -/
theorem sum_one_poly_log_zpow_asymptotic (a : ℤ) (Q : Polynomial ℂ) {A : ℤ} (hA : a - 1 ≤ A) :
    ∃ (d : ℂ) (Q_coeff : ℕ → Polynomial ℂ),
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n, evalLogZpow Q a (m : ℝ)) -
            (d + ∑ j ∈ Finset.range (Int.toNat (A - a + 1) + 1),
              evalLogZpow (Q_coeff j) (a - 1 + j) (n : ℝ)))
          =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-((A : ℝ) + ε))) ∧
      ((fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n, evalLogZpow Q a (m : ℝ)) -
          (d + ∑ j ∈ Finset.range (Int.toNat (A - a + 1) + 1),
            evalLogZpow (Q_coeff j) (a - 1 + j) (n : ℝ)))
        =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) := by
  let K : ℕ := Int.toNat (A - a + 1)
  have hK_eq : (K : ℤ) = A - a + 1 := Int.toNat_of_nonneg (by omega)
  let M : ℕ := max (K + 1) (Int.toNat (2 - a) + 1)
  have hM1 : 1 ≤ M := le_trans (Nat.le_add_left 1 K) (le_max_left _ _)
  have hKM : K + 1 ≤ M := le_max_left _ _
  have haM2 : 2 ≤ a + (M : ℤ) := by have : Int.toNat (2 - a) + 1 ≤ M := le_max_right _ _; omega
  have hAM : A + 1 ≤ a + (M : ℤ) - 1 := by omega
  let D : ℕ → ℝ → ℂ := fun r ↦ evalLogZpow (iterDerivPoly a r Q) (a + r)
  let bCoeff : ℕ → ℂ := fun r ↦ (((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ) : ℝ) : ℂ)
  let Q_coeff : ℕ → Polynomial ℂ := fun j ↦
    if j = 0 then antiderivPoly a Q
    else if j = 1 then (-1 / 2 : ℂ) • Q
    else bCoeff j • iterDerivPoly a (j - 1) Q
  obtain ⟨c_int, hc_int⟩ := integral_bounded_mul_evalLogZpow_asymptotic 1
    (K := fun x ↦ (Asymptotics.periodicBernoulli M x : ℂ)) (B := Asymptotics.bernoulliPolyBound M)
    (fun x _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound M x)
    (iterDerivPoly a M Q) haM2
    (fun m hm ↦ intervalIntegrable_periodicBernoulli_mul_complex M (by exact_mod_cast Nat.le_succ m)
      ((continuousOn_evalLogZpow _ _).mono fun x hx ↦
        lt_of_lt_of_le (by exact_mod_cast hm : (0 : ℝ) < m) hx.1))
  let c_rem : ℂ := (((-1 : ℝ) ^ (M + 1) / (M.factorial : ℝ) : ℝ) : ℂ)
  let d : ℂ := -evalLogZpow (antiderivPoly a Q) (a - 1) 1 + evalLogZpow Q a 1 / 2 -
    (∑ r ∈ Finset.Icc 2 M, bCoeff r * D (r - 1) 1) + c_rem * c_int
  have hbigM : IsLogZpowBigO (A + 1)
      (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n, evalLogZpow Q a (m : ℝ)) -
        (d + ∑ j ∈ Finset.range (M + 1), evalLogZpow (Q_coeff j) (a - 1 + j) (n : ℝ))) := by
    have hintO : IsLogZpowBigO (A + 1)
        (fun n : ℕ ↦ c_rem * ((∫ x in (1 : ℝ)..(n : ℝ),
          (Asymptotics.periodicBernoulli M x : ℂ) * D M x) - c_int)) := by
      simpa [Nat.cast_one, D] using
        IsLogZpowBigO.const_mul c_rem (IsLogZpowBigO.mono hAM ⟨_, hc_int⟩)
    refine hintO.congr_eventually ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hEM := sum_Ioc_euler_maclaurin_complex (D := D) hM1 hn
      (fun r _ x hx ↦ hasDerivAt_iterDerivPoly_evalLogZpow Q a r (lt_of_lt_of_le zero_lt_one hx.1))
      ((continuousOn_evalLogZpow _ _).mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1)
    have hIoo := sum_Ioo_nat_eq_sum_Ioc_int (D 0) hn
    have hD0 : D 0 = evalLogZpow Q a := by ext x; simp [D]
    have hrangeM : ∑ j ∈ Finset.range (M + 1), evalLogZpow (Q_coeff j) (a - 1 + j) (n : ℝ) =
        evalLogZpow (antiderivPoly a Q) (a - 1) (n : ℝ) - evalLogZpow Q a (n : ℝ) / 2 +
          ∑ r ∈ Finset.Icc 2 M, bCoeff r * D (r - 1) (n : ℝ) := by
      have hsplit2 : Finset.range (M + 1) = insert 0 (insert 1 (Finset.Icc 2 M)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h0 : evalLogZpow (Q_coeff 0) (a - 1 + (0 : ℕ)) (n : ℝ) =
          evalLogZpow (antiderivPoly a Q) (a - 1) (n : ℝ) := by simp [Q_coeff]
      have h1 : evalLogZpow (Q_coeff 1) (a - 1 + (1 : ℕ)) (n : ℝ) =
          -evalLogZpow Q a (n : ℝ) / 2 := by
        simp only [Q_coeff, one_ne_zero, ↓reduceIte, evalLogZpow_smul, Nat.cast_one,
          sub_add_cancel]; ring
      have h2 : ∑ r ∈ Finset.Icc 2 M, evalLogZpow (Q_coeff r) (a - 1 + r) (n : ℝ) =
          ∑ r ∈ Finset.Icc 2 M, bCoeff r * D (r - 1) (n : ℝ) :=
        Finset.sum_congr rfl fun r hr ↦ by
          have := (Finset.mem_Icc.mp hr).1
          dsimp only [Q_coeff, D]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), evalLogZpow_smul]
          congr 2; omega
      rw [h0, h1, h2]; ring
    rw [hD0] at hIoo hEM
    have hsub_sum : ∑ r ∈ Finset.Icc 2 M, bCoeff r * (D (r - 1) (n : ℝ) - D (r - 1) 1) =
        (∑ r ∈ Finset.Icc 2 M, bCoeff r * D (r - 1) (n : ℝ)) -
          ∑ r ∈ Finset.Icc 2 M, bCoeff r * D (r - 1) 1 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    change c_rem * ((∫ x in (1 : ℝ)..(n : ℝ),
        (Asymptotics.periodicBernoulli M x : ℂ) * D M x) - c_int) = _
    rw [hIoo, hEM, integral_evalLogZpow_one_natCast Q a hn, hrangeM]
    dsimp only [d]; linear_combination -hsub_sum
  have hdrop := isLogZpowBigO_finset_sum (Finset.Ico (K + 1) (M + 1)) (b := A + 1)
    (fun j (n : ℕ) ↦ evalLogZpow (Q_coeff j) (a - 1 + j) (n : ℝ)) fun j hj ↦
      isLogZpowBigO_evalLogZpow (Q_coeff j) (by have := (Finset.mem_Ico.mp hj).1; omega)
  have hbigK : IsLogZpowBigO (A + 1)
      (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n, evalLogZpow Q a (m : ℝ)) -
        (d + ∑ j ∈ Finset.range (K + 1), evalLogZpow (Q_coeff j) (a - 1 + j) (n : ℝ))) := by
    refine (hbigM.add hdrop).congr_eventually (Filter.Eventually.of_forall fun n ↦ ?_)
    have hsplit : ∑ j ∈ Finset.range (M + 1), evalLogZpow (Q_coeff j) (a - 1 + j) (n : ℝ) =
        (∑ j ∈ Finset.range (K + 1), evalLogZpow (Q_coeff j) (a - 1 + j) (n : ℝ)) +
          ∑ j ∈ Finset.Ico (K + 1) (M + 1), evalLogZpow (Q_coeff j) (a - 1 + j) (n : ℝ) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)).symm
    dsimp only; rw [hsplit]; ring
  refine ⟨d, Q_coeff, fun ε _ hε1 ↦ hbigK.isLittleO_rpow (by push_cast; linarith), ?_⟩
  exact (hbigK.isLittleO_rpow (by push_cast; linarith : (A : ℝ) < ((A + 1 : ℤ) : ℝ))).congr_right
    fun n ↦ by rw [← Real.rpow_intCast, Int.cast_neg]

/-! ### 5. Root-of-Unity Twisted Polynomial-Logarithmic Summation -/

private lemma intervalIntegrable_periodicGenEuler_evalLogZpow {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hzk : z ^ k = 1) (r : ℕ) (P : Polynomial ℂ) (b : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    IntervalIntegrable (fun x ↦ periodicGenEuler k z r (k - x) * evalLogZpow P b x)
      MeasureTheory.volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_pow (by omega)] at hzk; exact zero_ne_one hzk
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  let g : ℝ → ℂ := fun x ↦
    (z ^ ((m : ℤ) + 1) * genEulerComplex k r (((m : ℝ) + 1 - x : ℝ) : ℂ)) * evalLogZpow P b x
  have hg_cont : ContinuousOn g (Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    exact (continuous_const.mul ((continuous_genEulerComplex k r).comp
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).continuousOn.mul
      ((continuousOn_evalLogZpow P b).mono fun x hx ↦
        lt_of_lt_of_le (by exact_mod_cast hm : (0 : ℝ) < m) hx.1)
  refine hg_cont.intervalIntegrable.congr_ae ?_
  rw [Set.uIoc_of_le hle, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with x hx
  have hx' : x ∈ Set.Ioo ((m : ℤ) : ℝ) (((m : ℤ) : ℝ) + 1) := by
    push_cast at hx ⊢; exact ⟨hx.1, by linarith [hx.2]⟩
  dsimp only [g]; rw [periodicGenEuler_k_sub_eq_of_mem_Ioo k hzk hz0 r hx']; push_cast; rfl

private noncomputable def shiftTaylorPoly (P : Polynomial ℂ) (a : ℤ) (t j : ℕ) : Polynomial ℂ :=
  ((t : ℂ) ^ j / (j.factorial : ℂ)) • iterDerivPoly a j P

private lemma norm_pow_le_one_of_pow_eq_one {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hzk : z ^ k = 1)
    (n : ℕ) : ‖z ^ n‖ ≤ 1 := by
  have hz1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) hk).mp (by rw [← norm_pow, hzk, norm_one])
  rw [norm_pow, hz1, one_pow]

private lemma genEulerBooleBoundary_taylor {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hzk : z ^ k = 1)
    (P : Polynomial ℂ) (a : ℤ) (d : ℕ) :
    ∃ (c_bdry : ℂ) (B_coeff : ℕ → Polynomial ℂ),
      IsLogZpowBigO (a + d + 1)
        (fun n : ℕ ↦ genEulerBooleBoundary k n z (evalLogZpow P a) -
          (c_bdry + ∑ j ∈ Finset.range (d + 1),
            z ^ n * evalLogZpow (B_coeff j) (a + j) (n : ℝ))) := by
  have hpow_le : ∀ n : ℕ, ‖z ^ n‖ ≤ 1 := norm_pow_le_one_of_pow_eq_one (by omega) hzk
  have hshift : ∀ t : ℕ, IsLogZpowBigO (a + d + 1)
      (fun n : ℕ ↦ z ^ n * evalLogZpow P a ((n + t : ℕ) : ℝ) -
        ∑ j ∈ Finset.range (d + 1),
          z ^ n * evalLogZpow (shiftTaylorPoly P a t j) (a + j) (n : ℝ)) := fun t ↦ by
    refine (IsLogZpowBigO.mul_bounded hpow_le
      ⟨P.natDegree, taylor_evalLogZpow_nat_add_isBigO P a t d⟩).congr_eventually
      (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [shiftTaylorPoly]; simp_rw [evalLogZpow_smul]; rw [mul_sub, Finset.mul_sum]; rfl
  let f := evalLogZpow P a
  let W : ℕ → ℂ := fun i ↦ inner ℂ (genEulerVecW k i (k - 1)) (genEulerVecV z i (k - 1))
  let c_bdry : ℂ := (1 / (k : ℂ)) * (∑ t ∈ Finset.Ico 1 k, f t * ∑ q ∈ Finset.Icc 1 t, z ^ q) +
    ∑ i ∈ Finset.Ico 1 (k - 1),
      inner ℂ (genEulerVecW k 1 i) (genEulerVecV z 1 i) * (f ((i + 1 : ℕ) : ℝ) - f i)
  let B_coeff : ℕ → Polynomial ℂ := fun j ↦
    (1 / (k : ℂ)) • (∑ t ∈ Finset.range (k - 1), (∑ q ∈ Finset.Ico (t + 1) k, z ^ q) •
      shiftTaylorPoly P a t j) +
      ∑ i ∈ Finset.Ico 2 k, W i • (shiftTaylorPoly P a (i - 1) j - shiftTaylorPoly P a (i - 2) j)
  have herr1 := IsLogZpowBigO.const_mul (1 / (k : ℂ))
    (isLogZpowBigO_finset_sum (Finset.range (k - 1)) _ fun t _ ↦
      (hshift t).const_mul (∑ q ∈ Finset.Ico (t + 1) k, z ^ q))
  have herr2 := isLogZpowBigO_finset_sum (Finset.Ico 2 k) _ fun i _ ↦
    ((hshift (i - 1)).sub (hshift (i - 2))).const_mul (W i)
  refine ⟨c_bdry, B_coeff,
    (herr1.add herr2).congr_eventually (Filter.Eventually.of_forall fun n ↦ ?_)⟩
  dsimp only [c_bdry, f]; rw [genEulerBooleBoundary_def]
  have hB : ∑ j ∈ Finset.range (d + 1), z ^ n * evalLogZpow (B_coeff j) (a + j) (n : ℝ) =
      (1 / (k : ℂ)) * (∑ t ∈ Finset.range (k - 1), (∑ q ∈ Finset.Ico (t + 1) k, z ^ q) *
          ∑ j ∈ Finset.range (d + 1),
            z ^ n * evalLogZpow (shiftTaylorPoly P a t j) (a + j) (n : ℝ)) +
        ∑ i ∈ Finset.Ico 2 k, W i *
          ((∑ j ∈ Finset.range (d + 1),
              z ^ n * evalLogZpow (shiftTaylorPoly P a (i - 1) j) (a + j) (n : ℝ)) -
            ∑ j ∈ Finset.range (d + 1),
              z ^ n * evalLogZpow (shiftTaylorPoly P a (i - 2) j) (a + j) (n : ℝ)) := by
    have hterm : ∀ j ∈ Finset.range (d + 1),
        z ^ n * evalLogZpow (B_coeff j) (a + j) (n : ℝ) =
          (1 / (k : ℂ)) * (∑ t ∈ Finset.range (k - 1), (∑ q ∈ Finset.Ico (t + 1) k, z ^ q) *
              (z ^ n * evalLogZpow (shiftTaylorPoly P a t j) (a + j) (n : ℝ))) +
            ∑ i ∈ Finset.Ico 2 k, W i *
              (z ^ n * evalLogZpow (shiftTaylorPoly P a (i - 1) j) (a + j) (n : ℝ) -
                z ^ n * evalLogZpow (shiftTaylorPoly P a (i - 2) j) (a + j) (n : ℝ)) := fun j _ ↦ by
      simp only [B_coeff, evalLogZpow_add, evalLogZpow_smul, evalLogZpow_finset_sum,
        evalLogZpow_sub, mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have hi_idx : ∑ i ∈ Finset.Ico 2 k,
      inner ℂ (genEulerVecW k i (k - 1)) (genEulerVecV z i (k - 1)) *
        (evalLogZpow P a ((i + n - 1 : ℕ) : ℝ) - evalLogZpow P a ((i + n - 2 : ℕ) : ℝ)) =
      ∑ i ∈ Finset.Ico 2 k, W i *
        (evalLogZpow P a ((n + (i - 1) : ℕ) : ℝ) - evalLogZpow P a ((n + (i - 2) : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have := (Finset.mem_Ico.mp hi).1
      rw [show i + n - 1 = n + (i - 1) by omega, show i + n - 2 = n + (i - 2) by omega]
  have hr1 : ∑ t ∈ Finset.range (k - 1), (∑ q ∈ Finset.Ico (t + 1) k, z ^ q) *
        (z ^ n * evalLogZpow P a ((n + t : ℕ) : ℝ) - ∑ j ∈ Finset.range (d + 1),
          z ^ n * evalLogZpow (shiftTaylorPoly P a t j) (a + j) (n : ℝ)) =
      z ^ n * (∑ t ∈ Finset.range (k - 1),
        evalLogZpow P a ((n + t : ℕ) : ℝ) * ∑ q ∈ Finset.Ico (t + 1) k, z ^ q) -
      ∑ t ∈ Finset.range (k - 1), (∑ q ∈ Finset.Ico (t + 1) k, z ^ q) *
        ∑ j ∈ Finset.range (d + 1),
          z ^ n * evalLogZpow (shiftTaylorPoly P a t j) (a + j) (n : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hr2 : ∑ i ∈ Finset.Ico 2 k, W i *
        ((z ^ n * evalLogZpow P a ((n + (i - 1) : ℕ) : ℝ) - ∑ j ∈ Finset.range (d + 1),
            z ^ n * evalLogZpow (shiftTaylorPoly P a (i - 1) j) (a + j) (n : ℝ)) -
          (z ^ n * evalLogZpow P a ((n + (i - 2) : ℕ) : ℝ) - ∑ j ∈ Finset.range (d + 1),
            z ^ n * evalLogZpow (shiftTaylorPoly P a (i - 2) j) (a + j) (n : ℝ))) =
      z ^ n * (∑ i ∈ Finset.Ico 2 k, W i *
        (evalLogZpow P a ((n + (i - 1) : ℕ) : ℝ) - evalLogZpow P a ((n + (i - 2) : ℕ) : ℝ))) -
      ∑ i ∈ Finset.Ico 2 k, W i *
        ((∑ j ∈ Finset.range (d + 1),
            z ^ n * evalLogZpow (shiftTaylorPoly P a (i - 1) j) (a + j) (n : ℝ)) -
          ∑ j ∈ Finset.range (d + 1),
            z ^ n * evalLogZpow (shiftTaylorPoly P a (i - 2) j) (a + j) (n : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hi_idx, hB, hr1, hr2]; ring

private lemma sum_rootOfUnity_high_order {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hzk : z ^ k = 1)
    (hz1 : z ≠ 1) (R : Polynomial ℂ) {b : ℤ} (hb : 3 ≤ b) :
    ∃ c : ℂ, IsLogZpowBigO b
      (fun n : ℕ ↦ (∑ m ∈ Finset.Ico 1 n, z ^ m * evalLogZpow R b (m : ℝ)) - c) := by
  have hpow_le : ∀ n : ℕ, ‖z ^ n‖ ≤ 1 := norm_pow_le_one_of_pow_eq_one (by omega) hzk
  obtain ⟨c_bdry, B_coeff, hbdry⟩ := genEulerBooleBoundary_taylor hk hzk R b 0
  have hbdry_c : IsLogZpowBigO b
      (fun n : ℕ ↦ genEulerBooleBoundary k n z (evalLogZpow R b) - c_bdry) := by
    refine ((hbdry.mono (by omega : b ≤ b + (0 : ℕ) + 1)).add
      (IsLogZpowBigO.mul_bounded hpow_le
        (isLogZpowBigO_evalLogZpow (B_coeff 0) le_rfl))).congr_eventually
      (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [Finset.sum_range_one, Nat.cast_zero, add_zero]; ring
  obtain ⟨c_int, hc_int⟩ := integral_bounded_mul_evalLogZpow_asymptotic (k - 1)
    (K := fun x ↦ periodicGenEuler k z 0 (k - x))
    (B := ∑ d ∈ (genEulerPoly k 0).support, |((genEulerPoly k 0).coeff d : ℝ)|)
    (fun x _ ↦ norm_periodicGenEuler_le_of_pow_eq_one (by omega) 0 hzk (k - x))
    (derivPolyOp b R) (by omega : 2 ≤ b + 1)
    (fun m hm ↦ intervalIntegrable_periodicGenEuler_evalLogZpow hk hzk 0
      (derivPolyOp b R) (b + 1) (by omega))
  let w := inner ℂ (genEulerVecW k 1 (k - 1)) (genEulerVecV z 1 (k - 1))
  have hint_c := IsLogZpowBigO.const_mul w
    (IsLogZpowBigO.mono (by omega : b ≤ b + 1 - 1) ⟨_, hc_int⟩)
  refine ⟨c_bdry + w * c_int, (hbdry_c.add hint_c).congr_eventually ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  have hfo := generalisedEulerBoole_first_order hk hn hzk hz1
    (f := evalLogZpow R b) (f' := evalLogZpow (derivPolyOp b R) (b + 1))
    (fun x hx ↦ hasDerivAt_evalLogZpow R b (lt_of_lt_of_le zero_lt_one hx.1))
    ((continuousOn_evalLogZpow _ _).mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1)
  dsimp only [w]; rw [hfo]; ring

private lemma sum_rootOfUnity_ge_two_aux {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hzk : z ^ k = 1)
    (hz1 : z ≠ 1) (d : ℕ) :
    ∀ (a A : ℤ) (P : Polynomial ℂ), a ≤ A → 2 ≤ A → A = a + d →
      ∃ (c : ℂ) (P_coeff : ℕ → Polynomial ℂ),
        IsLogZpowBigO (A + 1)
          (fun n : ℕ ↦ (∑ m ∈ Finset.Ico 1 n, z ^ m * evalLogZpow P a (m : ℝ)) -
            (c + ∑ j ∈ Finset.range (d + 1),
              z ^ n * evalLogZpow (P_coeff j) (a + j) (n : ℝ))) := by
  have hpow_le : ∀ n : ℕ, ‖z ^ n‖ ≤ 1 := norm_pow_le_one_of_pow_eq_one (by omega) hzk
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a A P haA hA2 hAd
    let m : ℕ := d + 2
    let D : ℕ → ℝ → ℂ := fun r ↦ evalLogZpow (iterDerivPoly a r P) (a + r)
    let w : ℂ := inner ℂ (genEulerVecW k 1 (k - 1)) (genEulerVecV z 1 (k - 1))
    let ej : ℕ → ℂ := fun j ↦ z * genEulerComplex k j 1 - genEulerComplex k j 0
    let jumpCoeff : ℕ → ℂ := fun j ↦ w * (1 / (j.factorial : ℂ)) * ej j
    let rightCoeff : ℕ → ℂ := fun j ↦ -(w * (1 / (j.factorial : ℂ)) * genEulerComplex k j 0)
    let leftConst : ℕ → ℂ := fun j ↦ w * (1 / (j.factorial : ℂ)) *
      (genEulerComplex k j 1 * D j ((k - 1 : ℕ) : ℝ) - ej j * ∑ i ∈ Finset.Ico 1 k, z ^ i * D j i)
    obtain ⟨c_bdry, B_coeff, hbdry⟩ := genEulerBooleBoundary_taylor hk hzk P a d
    obtain ⟨c_int, hc_int⟩ := integral_bounded_mul_evalLogZpow_asymptotic (k - 1)
      (K := fun x ↦ periodicGenEuler k z (m - 1) (k - x))
      (B := ∑ q ∈ (genEulerPoly k (m - 1)).support, |((genEulerPoly k (m - 1)).coeff q : ℝ)|)
      (fun x _ ↦ norm_periodicGenEuler_le_of_pow_eq_one (by omega) (m - 1) hzk (k - x))
      (iterDerivPoly a m P) (by omega : 2 ≤ a + (m : ℤ))
      (fun r hr ↦ intervalIntegrable_periodicGenEuler_evalLogZpow hk hzk (m - 1)
        (iterDerivPoly a m P) (a + m) (by omega))
    obtain ⟨c_top, htop⟩ := sum_rootOfUnity_high_order hk hzk hz1
      (iterDerivPoly a (d + 1) P) (b := a + ((d + 1 : ℕ) : ℤ)) (by omega)
    have hsub_ex : ∀ j : ℕ, ∃ (c_j : ℂ) (Q_j : ℕ → Polynomial ℂ), (1 ≤ j ∧ j ≤ d) →
        IsLogZpowBigO (A + 1)
          (fun n : ℕ ↦ (∑ i ∈ Finset.Ico 1 n, z ^ i * D j i) - (c_j + ∑ s ∈ Finset.range (d + 1),
            z ^ n * evalLogZpow (if j ≤ s then Q_j (s - j) else 0) (a + s) (n : ℝ))) := fun j ↦ by
      by_cases hj : 1 ≤ j ∧ j ≤ d
      · obtain ⟨c_j, Q_j, hQ⟩ := ih (d - j) (by omega) (a + j) A (iterDerivPoly a j P)
          (by omega) hA2 (by omega)
        refine ⟨c_j, Q_j, fun _ ↦ hQ.congr_eventually (Filter.Eventually.of_forall fun n ↦ ?_)⟩
        dsimp only [D]; congr 2; symm
        have hsplit : Finset.range (d + 1) = Finset.range j ∪ Finset.Ico j (d + 1) := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
          exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le j) (by omega)).symm
        rw [hsplit, Finset.sum_union (by
          rw [Finset.disjoint_left]; intro s hs1 hs2
          have := Finset.mem_range.mp hs1; have := (Finset.mem_Ico.mp hs2).1; omega)]
        rw [Finset.sum_eq_zero fun s hs ↦ by
            have := Finset.mem_range.mp hs
            rw [ite_eq_right_iff.mpr (by omega), evalLogZpow_zero, mul_zero],
          zero_add, Finset.sum_Ico_eq_sum_range, show d + 1 - j = d - j + 1 by omega]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel_left]; congr 2; push_cast; ring
      · exact ⟨0, fun _ ↦ 0, fun h ↦ absurd h hj⟩
    let cJ : ℕ → ℂ := fun j ↦ Classical.choose (hsub_ex j)
    let QJ : ℕ → ℕ → Polynomial ℂ := fun j ↦ Classical.choose (Classical.choose_spec (hsub_ex j))
    have hJ : ∀ j ∈ Finset.Ico 1 (d + 1), IsLogZpowBigO (A + 1)
        (fun n : ℕ ↦ (∑ i ∈ Finset.Ico 1 n, z ^ i * D j i) - (cJ j + ∑ s ∈ Finset.range (d + 1),
          z ^ n * evalLogZpow (if j ≤ s then QJ j (s - j) else 0) (a + s) (n : ℝ))) :=
      fun j hj ↦ (Classical.choose_spec (Classical.choose_spec (hsub_ex j)))
        ⟨(Finset.mem_Ico.mp hj).1, Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2⟩
    let w_rem : ℂ := w * (1 / ((m - 1).factorial : ℂ))
    let c : ℂ := c_bdry + (∑ j ∈ Finset.Ico 1 m, leftConst j) +
      (∑ j ∈ Finset.Ico 1 (d + 1), jumpCoeff j * cJ j) + jumpCoeff (d + 1) * c_top + w_rem * c_int
    let P_coeff : ℕ → Polynomial ℂ := fun s ↦ B_coeff s +
      (if 1 ≤ s ∧ s ≤ d then rightCoeff s • iterDerivPoly a s P else 0) +
      ∑ j ∈ Finset.Ico 1 (d + 1), jumpCoeff j • (if j ≤ s then QJ j (s - j) else 0)
    have hD0_eq : D 0 = evalLogZpow P a := by ext x; simp [D]
    have herr_bdry : IsLogZpowBigO (A + 1) (fun n : ℕ ↦ genEulerBooleBoundary k n z (D 0) -
        (c_bdry + ∑ s ∈ Finset.range (d + 1), z ^ n * evalLogZpow (B_coeff s) (a + s) (n : ℝ))) :=
      by rw [hD0_eq]; exact hbdry.mono (by omega)
    have herr_right_top := (IsLogZpowBigO.mul_bounded hpow_le
      (isLogZpowBigO_evalLogZpow (iterDerivPoly a (d + 1) P)
        (by push_cast; omega : A + 1 ≤ a + ((d + 1 : ℕ) : ℤ)))).const_mul (rightCoeff (d + 1))
    have herr_jump_top :=
      (htop.mono (by push_cast; omega : A + 1 ≤ _)).const_mul (jumpCoeff (d + 1))
    have herr_jumps := isLogZpowBigO_finset_sum (Finset.Ico 1 (d + 1)) _
      fun j hj ↦ (hJ j hj).const_mul (jumpCoeff j)
    have herr_int := IsLogZpowBigO.const_mul w_rem
      (IsLogZpowBigO.mono (by omega : A + 1 ≤ a + m - 1) ⟨_, hc_int⟩)
    refine ⟨c, P_coeff, ((((herr_bdry.add herr_right_top).add herr_jump_top).add
      herr_jumps).add herr_int).congr_eventually ?_⟩
    filter_upwards [eventually_ge_atTop k] with n hn
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hrep := generalisedEulerBoole_repaired hk (by omega : 1 ≤ m) hn hzk hz1 (D := D)
      (fun x hx ↦ hasDerivAt_iterDerivPoly_evalLogZpow P a 0 (lt_of_lt_of_le zero_lt_one hx.1))
      (((continuousOn_evalLogZpow _ _).mono fun x hx ↦ lt_of_lt_of_le zero_lt_one (by
        rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ n + k - 2))] at hx
        exact hx.1)).intervalIntegrable)
      (fun r _ _ x hx ↦ hasDerivAt_iterDerivPoly_evalLogZpow P a r (lt_of_lt_of_le hk1_pos hx.1))
      (((continuousOn_evalLogZpow _ _).mono fun x hx ↦ lt_of_lt_of_le hk1_pos (by
        rw [Set.uIcc_of_le (by exact_mod_cast (by omega : k - 1 ≤ n))] at hx
        exact hx.1)).intervalIntegrable)
    have hP_sum : ∑ s ∈ Finset.range (d + 1), z ^ n * evalLogZpow (P_coeff s) (a + s) (n : ℝ) =
        (∑ s ∈ Finset.range (d + 1), z ^ n * evalLogZpow (B_coeff s) (a + s) (n : ℝ)) +
        (∑ j ∈ Finset.Ico 1 (d + 1), rightCoeff j * (z ^ n * D j (n : ℝ))) +
        ∑ j ∈ Finset.Ico 1 (d + 1), jumpCoeff j * ∑ s ∈ Finset.range (d + 1),
          z ^ n * evalLogZpow (if j ≤ s then QJ j (s - j) else 0) (a + s) (n : ℝ) := by
      have hs_each : ∀ s ∈ Finset.range (d + 1), z ^ n * evalLogZpow (P_coeff s) (a + s) (n : ℝ) =
          z ^ n * evalLogZpow (B_coeff s) (a + s) (n : ℝ) +
          (if 1 ≤ s ∧ s ≤ d then rightCoeff s * (z ^ n * D s (n : ℝ)) else 0) +
          ∑ j ∈ Finset.Ico 1 (d + 1), jumpCoeff j *
            (z ^ n * evalLogZpow (if j ≤ s then QJ j (s - j) else 0) (a + s) (n : ℝ)) :=
        fun s _ ↦ by
        simp only [P_coeff, evalLogZpow_add, evalLogZpow_finset_sum, evalLogZpow_smul,
          mul_add, Finset.mul_sum, D]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        split_ifs <;> simp [evalLogZpow_smul, mul_left_comm]
      rw [Finset.sum_congr rfl hs_each, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1; rw [← Finset.sum_filter]; congr 1; ext s
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have hinner_sum : w * (∑ j ∈ Finset.Ico 1 m, (1 / (j.factorial : ℂ)) *
          (genEulerComplex k j 1 * D j ((k - 1 : ℕ) : ℝ) -
            z ^ n * genEulerComplex k j 0 * D j (n : ℝ) +
            ej j * ∑ i ∈ Finset.Ico k n, z ^ i * D j i)) =
        (∑ j ∈ Finset.Ico 1 m, leftConst j) +
        (∑ j ∈ Finset.Ico 1 (d + 1), rightCoeff j * (z ^ n * D j (n : ℝ))) +
        rightCoeff (d + 1) * (z ^ n * D (d + 1) (n : ℝ)) +
        (∑ j ∈ Finset.Ico 1 (d + 1), jumpCoeff j * ∑ i ∈ Finset.Ico 1 n, z ^ i * D j i) +
        jumpCoeff (d + 1) * ∑ i ∈ Finset.Ico 1 n, z ^ i * D (d + 1) i := by
      have hterm : ∀ j ∈ Finset.Ico 1 m,
          w * ((1 / (j.factorial : ℂ)) * (genEulerComplex k j 1 * D j ((k - 1 : ℕ) : ℝ) -
              z ^ n * genEulerComplex k j 0 * D j (n : ℝ) +
              ej j * ∑ i ∈ Finset.Ico k n, z ^ i * D j i)) =
          leftConst j + rightCoeff j * (z ^ n * D j (n : ℝ)) +
            jumpCoeff j * ∑ i ∈ Finset.Ico 1 n, z ^ i * D j i := fun j _ ↦ by
        have hIco := Finset.sum_Ico_consecutive (fun i ↦ z ^ i * D j i) (by omega : 1 ≤ k) hn
        dsimp only [leftConst, rightCoeff, jumpCoeff]
        linear_combination w * (1 / (j.factorial : ℂ)) * ej j * hIco
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      have hIm : Finset.Ico 1 m = insert (d + 1) (Finset.Ico 1 (d + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert, m]; omega
      (conv_lhs => arg 1; arg 2; rw [hIm]); (conv_lhs => arg 2; rw [hIm])
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
    dsimp only [c, w_rem, D] at hrep herr_int herr_right_top ⊢; change _ = _ at hinner_sum
    rw [← hD0_eq, hrep, hinner_sum, hP_sum]
    simp only [jumpCoeff, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

/-- **Root-of-unity twisted polynomial-logarithmic power summation**: for any root of unity
$z \in \mathbb{C}$ with $z \ne 1$, any $a \in \mathbb{Z}$, $P \in \mathbb{C}[X]$, and
$A \in \mathbb{Z}$ with $a \le A$, there exist $c \in \mathbb{C}$ and
$P_{\mathrm{coeff}} : \mathbb{N} \to \mathbb{C}[X]$ such that
$\sum_{0 < m < n} z^m P(\log m) m^{-a} = c + \sum_{j=0}^{A - a} z^n P_j(\log n) n^{-(a + j)} +
o(n^{-(A + \varepsilon)})$ for every $0 < \varepsilon < 1$ (and $o(n^{-A})$). -/
theorem sum_rootOfUnity_poly_log_zpow_asymptotic {z : ℂ} (hz : ∃ k : ℕ, 0 < k ∧ z ^ k = 1)
    (hz1 : z ≠ 1) (a : ℤ) (P : Polynomial ℂ) {A : ℤ} (hA : a ≤ A) :
    ∃ (c : ℂ) (P_coeff : ℕ → Polynomial ℂ),
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n, z ^ m * evalLogZpow P a (m : ℝ)) -
            (c + ∑ j ∈ Finset.range (Int.toNat (A - a) + 1),
              z ^ n * evalLogZpow (P_coeff j) (a + j) (n : ℝ)))
          =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-((A : ℝ) + ε))) ∧
      ((fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n, z ^ m * evalLogZpow P a (m : ℝ)) -
          (c + ∑ j ∈ Finset.range (Int.toNat (A - a) + 1),
            z ^ n * evalLogZpow (P_coeff j) (a + j) (n : ℝ)))
        =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) := by
  obtain ⟨k, hk0, hzk⟩ := hz
  have hk2 : 2 ≤ k := by
    by_cases hk1 : k = 1; · subst hk1; exact absurd (by simpa using hzk) hz1
    · omega
  have hpow_le : ∀ n : ℕ, ‖z ^ n‖ ≤ 1 := norm_pow_le_one_of_pow_eq_one (by omega) hzk
  let A' : ℤ := max (A + 1) 2; let d' : ℕ := Int.toNat (A' - a); let d : ℕ := Int.toNat (A - a)
  have hd_eq : (d : ℤ) = A - a := Int.toNat_of_nonneg (by omega)
  have hd'_eq : (d' : ℤ) = A' - a := Int.toNat_of_nonneg (by omega)
  obtain ⟨c, P_coeff, hbig'⟩ := sum_rootOfUnity_ge_two_aux hk2 hzk hz1 d' a A' P
    (by omega) (le_max_right _ _) (by omega)
  have hdrop := isLogZpowBigO_finset_sum (Finset.Ico (d + 1) (d' + 1)) (b := A + 1)
    (fun j (n : ℕ) ↦ z ^ n * evalLogZpow (P_coeff j) (a + j) (n : ℝ)) fun j hj ↦
      IsLogZpowBigO.mul_bounded hpow_le
        (isLogZpowBigO_evalLogZpow (P_coeff j) (by have := (Finset.mem_Ico.mp hj).1; omega))
  have hbig : IsLogZpowBigO (A + 1)
      (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n, z ^ m * evalLogZpow P a (m : ℝ)) -
        (c + ∑ j ∈ Finset.range (d + 1), z ^ n * evalLogZpow (P_coeff j) (a + j) (n : ℝ))) := by
    refine ((hbig'.mono (by omega : A + 1 ≤ A' + 1)).add hdrop).congr_eventually
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hIoo : Finset.Ioo 0 n = Finset.Ico 1 n := Finset.ext fun _ ↦ by simp; omega
    have hsplit : ∑ j ∈ Finset.range (d' + 1), z ^ n * evalLogZpow (P_coeff j) (a + j) (n : ℝ) =
        (∑ j ∈ Finset.range (d + 1), z ^ n * evalLogZpow (P_coeff j) (a + j) (n : ℝ)) +
          ∑ j ∈ Finset.Ico (d + 1) (d' + 1), z ^ n * evalLogZpow (P_coeff j) (a + j) (n : ℝ) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)).symm
    dsimp only; rw [hIoo, hsplit]; ring
  refine ⟨c, P_coeff, fun ε _ hε1 ↦ hbig.isLittleO_rpow (by push_cast; linarith), ?_⟩
  exact (hbig.isLittleO_rpow (by push_cast; linarith : (A : ℝ) < ((A + 1 : ℤ) : ℝ))).congr_right
    fun n ↦ by rw [← Real.rpow_intCast, Int.cast_neg]

end Papers.arxiv_2511_00889
