module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Mouzaia, Bakir Farhi, "A polynomial
   approach to Carlitz's $q$-Bernoulli numbers", arXiv:2507.20384v1,
   https://arxiv.org/abs/2507.20384v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Papers.arxiv_2507_20384.CarlitzPolynomials
public import Papers.arxiv_2507_20384.QCalculus

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jackson-Integral $q$-Bernoulli Polynomials, Carlitz Connection, and Classical Limit

This module formalizes the polynomial $q$-Bernoulli theory of Mouzaia and Farhi in Lean with
standard axioms:

1. **Classical Bernoulli polynomial characterization (Section 1)**: binomial expansion
   (Eq. (1.1)), unit-shift interval integral identity Eq. (1.2), and polynomial uniqueness
   from Eq. (1.2).
2. **Existence and uniqueness of $B_{n,q}(X)$ (Proposition 2.1, Eq. (2.1))**: via the
   $\mathbb{R}$-linear map $\varphi_n(P) = \int_X^{q X + 1} P(t)\,d_q t$ from $\mathbb{R}_n[X]$
   to the root-constrained subspace $E_n = \{P \in \mathbb{R}_{n+1}[X] \mid P(1 / (1 - q)) = 0\}$,
   defining `qBernoulliPoly`, `qBernoulliNum`, and the polynomial $q$-antiderivative
   `qBernoulliAntideriv` ($F_{n,q}(X) = \int_0^X B_{n,q}(t)\,d_q t$).
3. **Explicit low-order formulas and derivative at $0$ (Proposition 2.7)**: $B_{0,q}, B_{1,q},
B_{2,q}$
   (polynomials and numbers) and $B_{n,q}(0) = F_{n,q}'(0)$.
4. **Carlitz $q$-polynomial connection (Theorem 2.8, Corollaries 2.9–2.10)**:
   $F_{n,q}([X]_q) = (\eta_{n+1,q}(X) - \eta_{n+1,q}) / (n + 1)$,
   $F_{n,q}'([X]_q) = \beta_{n,q}(X)$, and coincidence $B_{n,q} = \beta_{n,q}$ with Carlitz's
   $q$-Bernoulli numbers.
5. **Explicit expansion and $q \to 1$ classical limit (Theorem 2.11 and Remark 2.12)**: double
   binomial formula for $B_{n,q}(X)$, coefficientwise and pointwise convergence
   $\lim_{q \to 1} B_{n,q}(X) = B_n(X)$, and Jackson-integral derivative formulas for
   $\beta_{n,q}(X)$.

## Main declarations

* `Papers.arxiv_2507_20384.bernoulli_eq_sum_polynomial`, `bernoulliFun_eq_sum`,
  `intervalIntegral_bernoulliFun`, `eq_bernoulli_of_intervalIntegral`.
* `shiftRootSubspace`, `mem_shiftRootSubspace`, `jacksonShiftMap`, `jacksonShiftMap_apply`,
  `jacksonShiftMap_injective`, `finrank_degreeLE`, `finrank_shiftRootSubspace`,
  `jacksonShiftEquiv`.
* `existsUnique_qBernoulliPoly`, `qBernoulliPoly`, `qBernoulliPoly_spec`, `qBernoulliPoly_eq`,
  `qBernoulliPoly_unique`, `natDegree_qBernoulliPoly`, `leadingCoeff_qBernoulliPoly`.
* `qBernoulliNum`, `qBernoulliNum_def`, `qBernoulliAntideriv`, `qBernoulliAntideriv_def`,
  `qBernoulliAntideriv_eval_zero`, `qBernoulliAntideriv_eval`, `polyQDeriv_qBernoulliAntideriv`.
* `qBernoulliPoly_zero`, `qBernoulliPoly_one`, `qBernoulliPoly_two`,
  `qBernoulliNum_zero`, `qBernoulliNum_one`, `qBernoulliNum_two`.
* `hasDerivAt_qBernoulliAntideriv_zero`, `qBernoulliNum_eq_deriv_qBernoulliAntideriv`,
  `qBernoulliAntideriv_eval_qBracket`, `deriv_qBernoulliAntideriv_eval_qBracket`,
  `eval_derivative_qBernoulliAntideriv_qBracket`, `qBernoulliNum_eq_betaQNum`.
* `qBernoulliPoly_eq_sum`, `tendsto_qBernoulliPoly_coeff`, `tendsto_qBernoulliPoly_eval`,
  `betaQ_eq_deriv_jacksonIntegralOn_qBernoulliPoly`,
  `betaQ_eq_deriv_jacksonIntegralOn_sub_one_div`.

## Source correspondence

* `A-new-apprach-Carlitz-q-Bernoulli.tex`:
  - Section 1 (Eqs. (1.1)–(1.2)):
    `bernoulli_eq_sum_polynomial`, `bernoulliFun_eq_sum`, `intervalIntegral_bernoulliFun`,
    `eq_bernoulli_of_intervalIntegral`.
  - Section 2 (Proposition 2.1, Eq. (2.1), Notation 2.3 $F_{n,q}$):
    `shiftRootSubspace`, `jacksonShiftMap`, `jacksonShiftMap_injective`, `finrank_degreeLE`,
    `finrank_shiftRootSubspace`, `jacksonShiftEquiv`, `existsUnique_qBernoulliPoly`,
    `qBernoulliPoly`, `qBernoulliNum`, `qBernoulliAntideriv`.
  - Section 2 (Examples 2.4): `qBernoulliPoly_zero`, `qBernoulliPoly_one`, `qBernoulliPoly_two`,
    `qBernoulliNum_zero`, `qBernoulliNum_one`, `qBernoulliNum_two`.
  - Section 2 (Proposition 2.7, Theorem 2.8, Corollaries 2.9–2.10):
    `hasDerivAt_qBernoulliAntideriv_zero`, `qBernoulliNum_eq_deriv_qBernoulliAntideriv`,
    `qBernoulliAntideriv_eval_qBracket`, `deriv_qBernoulliAntideriv_eval_qBracket`,
    `eval_derivative_qBernoulliAntideriv_qBracket`, `qBernoulliNum_eq_betaQNum`.
  - Section 2 (Theorem 2.11, Remark 2.12): `qBernoulliPoly_eq_sum`,
    `tendsto_qBernoulliPoly_coeff`, `tendsto_qBernoulliPoly_eval`,
    `betaQ_eq_deriv_jacksonIntegralOn_qBernoulliPoly`,
    `betaQ_eq_deriv_jacksonIntegralOn_sub_one_div`.
-/

public section

namespace Papers.arxiv_2507_20384

open scoped Polynomial

/-! ### Classical Bernoulli polynomial properties (Section 1, Eqs. (1.1)–(1.2)) -/

section ClassicalBernoulli

/-- Binomial expansion of the $n$-th classical Bernoulli polynomial over $\mathbb{Q}[X]$:
$B_n(X) = \sum_{k=0}^n \binom{n}{k} B_k X^{n-k}$. -/
theorem bernoulli_eq_sum_polynomial (n : ℕ) :
    Polynomial.bernoulli n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : ℚ) * _root_.bernoulli k) * Polynomial.X ^ (n - k) := by
  rw [Polynomial.bernoulli]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial, mul_comm (_root_.bernoulli k)]

/-- Real polynomial binomial expansion of `bernoulliFun`:
$B_n(x) = \sum_{k=0}^n \binom{n}{k} B_k x^{n-k}$. -/
theorem bernoulliFun_eq_sum (n : ℕ) (x : ℝ) :
    bernoulliFun n x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (_root_.bernoulli k : ℝ) * x ^ (n - k) :=
  bernoulliFun_eq_sum_bernoulli n x

/-- Unit-interval integral identity for classical Bernoulli polynomials:
$\int_x^{x+1} B_n(t)\,dt = x^n$. -/
theorem intervalIntegral_bernoulliFun (n : ℕ) (x : ℝ) :
    ∫ t in x..(x + 1), bernoulliFun n t = x ^ n := by
  have hderiv : ∀ t ∈ Set.uIcc x (x + 1),
      HasDerivAt (fun u ↦ bernoulliFun (n + 1) u / (n + 1 : ℝ)) (bernoulliFun n t) t :=
    fun t _ ↦ antideriv_bernoulliFun n t
  have hint : IntervalIntegrable (bernoulliFun n) MeasureTheory.volume x (x + 1) :=
    intervalIntegrable_bernoulliFun n x (x + 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    ← sub_div, bernoulliFun_add_one, Nat.add_sub_cancel]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnum : bernoulliFun (n + 1) x + ((n + 1 : ℕ) : ℝ) * x ^ n - bernoulliFun (n + 1) x =
      (n + 1 : ℝ) * x ^ n := by
    push_cast
    ring
  rw [hnum, mul_div_cancel_left₀ _ hn1]

/-- Uniqueness characterization of the $n$-th Bernoulli polynomial via unit-shift integrals:
any $P \in \mathbb{R}[X]$ satisfying $\int_x^{x+1} P(t)\,dt = x^n$ for all $x \in \mathbb{R}$
equals $B_n(X)$. -/
theorem eq_bernoulli_of_intervalIntegral {n : ℕ} {P : ℝ[X]}
    (hP : ∀ x : ℝ, ∫ t in x..(x + 1), P.eval t = x ^ n) :
    P = Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli n) := by
  let D : ℝ[X] := P - Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli n)
  let Q : ℝ[X] := D.sum fun k c ↦ Polynomial.monomial (k + 1) (c / (k + 1 : ℝ))
  have hQ_deriv : Q.derivative = D := by
    ext k
    dsimp only [Q]
    rw [Polynomial.coeff_derivative, Polynomial.sum, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]
    · intro b _ hb
      simp [Polynomial.coeff_monomial, hb]
    · intro hk
      rw [Polynomial.notMem_support_iff.mp hk, zero_div]
      simp
  have hQ_int : ∀ x : ℝ, Q.eval (x + 1) - Q.eval x = 0 := by
    intro x
    have hderiv : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt (fun u ↦ Q.eval u) (D.eval t) t := by
      intro t _
      rw [← hQ_deriv]
      exact Q.hasDerivAt t
    have hint : IntervalIntegrable (fun t ↦ D.eval t) MeasureTheory.volume x (x + 1) :=
      D.continuous.intervalIntegrable x (x + 1)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hD_eval : (fun t ↦ D.eval t) = fun t ↦ P.eval t - bernoulliFun n t := by
      ext t
      simp [D, bernoulliFun]
    rw [hD_eval, intervalIntegral.integral_sub (P.continuous.intervalIntegrable x (x + 1))
      (intervalIntegrable_bernoulliFun n x (x + 1)), hP x, intervalIntegral_bernoulliFun n x,
      sub_self]
  let R : ℝ[X] := Q - Polynomial.C (Q.eval 0)
  have hR_zero : ∀ k : ℕ, R.eval (k : ℝ) = 0 := by
    intro k
    induction k with
    | zero => simp [R]
    | succ k ih =>
      have hstep : R.eval ((k + 1 : ℕ) : ℝ) - R.eval (k : ℝ) = 0 := by
        dsimp only [R]
        push_cast
        simpa [sub_eq_add_neg] using hQ_int (k : ℝ)
      linarith
  have hinf : Set.Infinite {x : ℝ | R.IsRoot x} := by
    have himg : ((fun k : ℕ ↦ (k : ℝ)) '' Set.univ).Infinite :=
      Set.infinite_univ.image Nat.cast_injective.injOn
    refine himg.mono ?_
    rintro _ ⟨k, _, rfl⟩
    exact hR_zero k
  have hR0 : R = 0 := Polynomial.eq_zero_of_infinite_isRoot R hinf
  have hQ_const : Q = Polynomial.C (Q.eval 0) := sub_eq_zero.mp hR0
  have hD0 : D = 0 := by
    rw [← hQ_deriv, hQ_const, Polynomial.derivative_C]
  exact sub_eq_zero.mp hD0

end ClassicalBernoulli

/-! ### Existence and uniqueness of $B_{n,q}(X)$ (Proposition 2.1, Eq. (2.1)) -/

section Proposition1

/-- The subspace $E_n = \{P \in \mathbb{R}_{n+1}[X] \mid P(1 / (1 - q)) = 0\}$. -/
@[nolint defsWithUnderscore]
noncomputable def shiftRootSubspace (q : ℝ) (n : ℕ) : Submodule ℝ ℝ[X] :=
  Polynomial.degreeLE ℝ ↑(n + 1) ⊓
    LinearMap.ker (Polynomial.aeval (1 / (1 - q)) : ℝ[X] →ₐ[ℝ] ℝ).toLinearMap

/-- Membership characterization for `shiftRootSubspace`. -/
theorem mem_shiftRootSubspace {q : ℝ} {n : ℕ} {P : ℝ[X]} :
    P ∈ shiftRootSubspace q n ↔
      P ∈ Polynomial.degreeLE ℝ ↑(n + 1) ∧ P.eval (1 / (1 - q)) = 0 := by
  simp [shiftRootSubspace, LinearMap.mem_ker, Polynomial.aeval_def]

/-- Membership of $Q(q X + 1) - Q(X)$ in `shiftRootSubspace q n` for $Q$ the polynomial
$q$-antiderivative of $P \in \mathbb{R}_n[X]$. -/
lemma comp_q_mul_X_add_one_sub_mem_degreeLE {q : ℝ} (hq1 : q ≠ 1) (n : ℕ)
    (P : Polynomial.degreeLE ℝ ↑n) :
    (polyQAntideriv q (P : ℝ[X])).comp (Polynomial.C q * Polynomial.X + 1) -
        polyQAntideriv q (P : ℝ[X]) ∈ shiftRootSubspace q n := by
  rw [mem_shiftRootSubspace]
  have hQ : polyQAntideriv q (P : ℝ[X]) ∈ Polynomial.degreeLE ℝ ↑(n + 1) :=
    degree_polyQAntideriv_le q P.property
  have hQ_deg : (polyQAntideriv q (P : ℝ[X])).degree ≤ ↑(n + 1) := Polynomial.mem_degreeLE.mp hQ
  have hlin_deg : (Polynomial.C q * Polynomial.X + 1 : ℝ[X]).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    have h1 : (Polynomial.C q * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le q Polynomial.X).trans (by simp)
    have h2 : (1 : ℝ[X]).natDegree ≤ 1 := by simp
    exact max_le h1 h2
  have hcomp_deg :
      ((polyQAntideriv q (P : ℝ[X])).comp (Polynomial.C q * Polynomial.X + 1)).degree ≤
        ↑(n + 1) := by
    refine Polynomial.degree_le_of_natDegree_le ?_
    refine Polynomial.natDegree_comp_le.trans ?_
    have hnat : (polyQAntideriv q (P : ℝ[X])).natDegree ≤ n + 1 :=
      Polynomial.natDegree_le_of_degree_le hQ_deg
    calc
      (polyQAntideriv q (P : ℝ[X])).natDegree *
          (Polynomial.C q * Polynomial.X + 1).natDegree
        ≤ (polyQAntideriv q (P : ℝ[X])).natDegree * 1 := Nat.mul_le_mul_left _ hlin_deg
      _ = (polyQAntideriv q (P : ℝ[X])).natDegree := mul_one _
      _ ≤ n + 1 := hnat
  refine ⟨Polynomial.mem_degreeLE.mpr ((Polynomial.degree_sub_le _ _).trans
    (max_le hcomp_deg hQ_deg)), ?_⟩
  have hfix : q * (1 / (1 - q)) + 1 = 1 / (1 - q) := by
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    field_simp [h1q]
    ring
  rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, one_div]
  have hfix' : q * (1 - q)⁻¹ + 1 = (1 - q)⁻¹ := by
    simpa only [one_div] using hfix
  rw [hfix', sub_self]

/-- The $\mathbb{R}$-linear map $\varphi_n : \mathbb{R}_n[X] \to E_n$ sending $P$ to
$Q(q X + 1) - Q(X)$ where $Q$ is the polynomial $q$-antiderivative of $P$. -/
@[nolint defsWithUnderscore]
noncomputable def jacksonShiftMap {q : ℝ} (hq1 : q ≠ 1) (n : ℕ) :
    Polynomial.degreeLE ℝ ↑n →ₗ[ℝ] shiftRootSubspace q n where
  toFun P :=
    ⟨(polyQAntideriv q (P : ℝ[X])).comp (Polynomial.C q * Polynomial.X + 1) -
        polyQAntideriv q (P : ℝ[X]),
      comp_q_mul_X_add_one_sub_mem_degreeLE hq1 n P⟩
  map_add' P Q := by
    ext1
    simp [map_add, Polynomial.add_comp]
    ring
  map_smul' c P := by
    ext1
    simp only [SetLike.val_smul, Polynomial.smul_eq_C_mul]
    change (polyQAntideriv q (Polynomial.C c * (P : ℝ[X]))).comp (Polynomial.C q * Polynomial.X + 1)
        - polyQAntideriv q (Polynomial.C c * (P : ℝ[X])) =
      Polynomial.C c * ((polyQAntideriv q (P : ℝ[X])).comp (Polynomial.C q * Polynomial.X + 1) -
        polyQAntideriv q (P : ℝ[X]))
    rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul,
      Polynomial.mul_comp, Polynomial.C_comp]
    ring

/-- Pointwise Jackson-integral formula for `jacksonShiftMap`:
$(\varphi_n P)(x) = \int_x^{q x + 1} P(t)\,d_q t$ when $q > 0$, $q \ne 1$. -/
theorem jacksonShiftMap_apply {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ)
    (P : Polynomial.degreeLE ℝ ↑n) (x : ℝ) :
    (jacksonShiftMap hq1 n P : ℝ[X]).eval x =
      jacksonIntegralOn q (fun t ↦ (P : ℝ[X]).eval t) x (q * x + 1) := by
  rw [jacksonIntegralOn_poly_eq hq0 hq1 (P : ℝ[X]) x (q * x + 1)]
  change ((polyQAntideriv q (P : ℝ[X])).comp (Polynomial.C q * Polynomial.X + 1) -
      polyQAntideriv q (P : ℝ[X])).eval x = _
  rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]

/-- Injectivity of `jacksonShiftMap` for $q > 0$, $q \ne 1$. -/
theorem jacksonShiftMap_injective {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    Function.Injective (jacksonShiftMap hq1 n) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  let Q : ℝ[X] := polyQAntideriv q (P : ℝ[X])
  have hQ_step : ∀ k : ℕ, Q.eval (Real.qBracket q (k + 1 : ℕ)) -
      Q.eval (Real.qBracket q k) = 0 := by
    intro k
    have hk_next : q * Real.qBracket q k + 1 = Real.qBracket q (k + 1 : ℕ) := by
      rw [qBracket_natCast_eq_qInt hq0 k, qBracket_natCast_eq_qInt hq0 (k + 1),
        QAnalogue.qInt_succ']
      ring
    have heval := congrArg (fun R : shiftRootSubspace q n ↦ (R : ℝ[X]).eval (Real.qBracket q k)) hP
    have hlhs : ((jacksonShiftMap hq1 n P : shiftRootSubspace q n) : ℝ[X]).eval
        (Real.qBracket q k) = Q.eval (q * Real.qBracket q k + 1) - Q.eval (Real.qBracket q k) := by
      change ((polyQAntideriv q (P : ℝ[X])).comp (Polynomial.C q * Polynomial.X + 1) -
        polyQAntideriv q (P : ℝ[X])).eval (Real.qBracket q k) = _
      rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    rw [hlhs, hk_next] at heval
    simpa using heval
  have hQ_zero : ∀ N : ℕ, 0 < N → Q.eval (Real.qBracket q N) = 0 := by
    intro N _
    have htele :
        ∑ k ∈ Finset.range N, (Q.eval (Real.qBracket q (k + 1 : ℕ)) - Q.eval (Real.qBracket q k)) =
          Q.eval (Real.qBracket q N) - Q.eval (Real.qBracket q (0 : ℕ)) :=
      Finset.sum_range_sub (fun k ↦ Q.eval (Real.qBracket q k)) N
    have hsum0 : ∑ k ∈ Finset.range N,
        (Q.eval (Real.qBracket q (k + 1 : ℕ)) - Q.eval (Real.qBracket q k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hQ_step k
    rw [hsum0, Nat.cast_zero, Real.qBracket_zero,
      show Q.eval 0 = 0 from polyQAntideriv_eval_zero q (P : ℝ[X]), sub_zero] at htele
    exact htele.symm
  have hQ0 : Q = 0 := by
    refine eq_of_forall_natCast_qBracket_eval_eq hq0 fun N hN ↦ ?_
    rw [hQ_zero N hN, Polynomial.eval_zero]
  have hP0 : (P : ℝ[X]) = 0 := by
    calc
      (P : ℝ[X]) = polyQDeriv q Q := (polyQDeriv_polyQAntideriv hq0 (P : ℝ[X])).symm
      _ = polyQDeriv q 0 := by rw [hQ0]
      _ = 0 := map_zero _
  exact Subtype.ext hP0

/-- Dimension of $\mathbb{R}_n[X]$: `Module.finrank ℝ (Polynomial.degreeLE ℝ ↑n) = n + 1`. -/
theorem finrank_degreeLE (n : ℕ) : Module.finrank ℝ (Polynomial.degreeLE ℝ ↑n) = n + 1 := by
  rw [← Polynomial.degreeLT_succ_eq_degreeLE]
  rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis ℝ (n + 1)), Fintype.card_fin]

/-- Finite-dimensionality of `shiftRootSubspace q n`. -/
instance instFiniteDimensionalShiftRootSubspace (q : ℝ) (n : ℕ) :
    FiniteDimensional ℝ (shiftRootSubspace q n) := by
  have : FiniteDimensional ℝ (Polynomial.degreeLE ℝ ↑(n + 1)) := by
    rw [← Polynomial.degreeLT_succ_eq_degreeLE]
    infer_instance
  exact FiniteDimensional.of_injective
    (Submodule.inclusion (inf_le_left : shiftRootSubspace q n ≤ Polynomial.degreeLE ℝ ↑(n + 1)))
    (Submodule.inclusion_injective _)

/-- Dimension of $E_n$: `Module.finrank ℝ (shiftRootSubspace q n) = n + 1`. -/
theorem finrank_shiftRootSubspace (q : ℝ) (n : ℕ) :
    Module.finrank ℝ (shiftRootSubspace q n) = n + 1 := by
  have : FiniteDimensional ℝ (Polynomial.degreeLE ℝ ↑(n + 1)) := by
    rw [← Polynomial.degreeLT_succ_eq_degreeLE]
    infer_instance
  let a : ℝ := 1 / (1 - q)
  let ev : Polynomial.degreeLE ℝ ↑(n + 1) →ₗ[ℝ] ℝ :=
    (Polynomial.aeval a : ℝ[X] →ₐ[ℝ] ℝ).toLinearMap.comp
      (Polynomial.degreeLE ℝ ↑(n + 1)).subtype
  have hev_surj : Function.Surjective ev := by
    intro y
    refine ⟨⟨Polynomial.C y, Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _)))⟩, ?_⟩
    simp [ev]
  have hrk := LinearMap.finrank_range_add_finrank_ker ev
  rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_self] at hrk
  have hker_eq : (LinearMap.ker ev).map (Polynomial.degreeLE ℝ ↑(n + 1)).subtype =
      shiftRootSubspace q n := by
    ext P
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, ev,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.aeval_def,
      mem_shiftRootSubspace]
    constructor
    · rintro ⟨⟨Q, hQ⟩, hQ0, rfl⟩
      exact ⟨hQ, by simpa [a] using hQ0⟩
    · rintro ⟨hP, hPa⟩
      exact ⟨⟨P, hP⟩, by simpa [a] using hPa, rfl⟩
  have hker_dim : Module.finrank ℝ (shiftRootSubspace q n) =
      Module.finrank ℝ (LinearMap.ker ev) := by
    rw [← hker_eq, Submodule.finrank_map_subtype_eq]
  have hle_dim := finrank_degreeLE (n + 1)
  omega

/-- Linear isomorphism $\varphi_n : \mathbb{R}_n[X] \xrightarrow{\sim} E_n$ for $q > 0$,
$q \ne 1$. -/
@[nolint defsWithUnderscore]
noncomputable def jacksonShiftEquiv (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    Polynomial.degreeLE ℝ ↑n ≃ₗ[ℝ] shiftRootSubspace q n :=
  have : FiniteDimensional ℝ (Polynomial.degreeLE ℝ ↑n) := by
    rw [← Polynomial.degreeLT_succ_eq_degreeLE]
    infer_instance
  (jacksonShiftMap hq1 n).linearEquivOfInjective (jacksonShiftMap_injective hq0 hq1 n)
    (by rw [finrank_degreeLE, finrank_shiftRootSubspace])

@[simp, grind =]
theorem jacksonShiftEquiv_apply {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ)
    (P : Polynomial.degreeLE ℝ ↑n) :
    jacksonShiftEquiv q hq0 hq1 n P = jacksonShiftMap hq1 n P := by
  rfl

private lemma comp_q_mul_X_add_one_sub_natDegree {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {P : ℝ[X]} (hP : P ≠ 0) :
    ((polyQAntideriv q P).comp (Polynomial.C q * Polynomial.X + 1) -
        polyQAntideriv q P).natDegree = P.natDegree + 1 := by
  let Q : ℝ[X] := polyQAntideriv q P
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hP0 : P = 0 := by
      calc
        P = polyQDeriv q Q := (polyQDeriv_polyQAntideriv hq0 P).symm
        _ = 0 := by simp [h0]
    exact hP hP0
  have hQ_deg : Q.natDegree = P.natDegree + 1 := by
    have hle : Q.natDegree ≤ P.natDegree + 1 := natDegree_polyQAntideriv_le q P
    have hcoeff : Q.coeff (P.natDegree + 1) =
        P.leadingCoeff / QAnalogue.qInt q (P.natDegree + 1) := by
      dsimp only [Q]
      rw [coeff_polyQAntideriv_succ, Polynomial.coeff_natDegree]
    have hne_coeff : Q.coeff (P.natDegree + 1) ≠ 0 := by
      rw [hcoeff]
      exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP)
        (QCalculus.qInt_pos hq0.le (Nat.succ_pos _)).ne'
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne_coeff)
  have hdeg_pos : 0 < Q.natDegree := by omega
  have hlin_eq : (Polynomial.C q * Polynomial.X + 1 : ℝ[X]) =
      Polynomial.C q * Polynomial.X + Polynomial.C 1 := by
    simp
  have hlin_deg : (Polynomial.C q * Polynomial.X + 1 : ℝ[X]).natDegree = 1 := by
    rw [hlin_eq]
    exact Polynomial.natDegree_linear hq0.ne'
  have hlin_lc : (Polynomial.C q * Polynomial.X + 1 : ℝ[X]).leadingCoeff = q := by
    rw [hlin_eq]
    exact Polynomial.leadingCoeff_linear hq0.ne'
  have hcomp_deg : (Q.comp (Polynomial.C q * Polynomial.X + 1)).natDegree = Q.natDegree := by
    rw [Polynomial.natDegree_comp, hlin_deg, mul_one]
  have hcomp_lc : (Q.comp (Polynomial.C q * Polynomial.X + 1)).leadingCoeff =
      Q.leadingCoeff * q ^ Q.natDegree := by
    rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; exact one_ne_zero), hlin_lc]
  let R : ℝ[X] := Q.comp (Polynomial.C q * Polynomial.X + 1) - Q
  have hR_le : R.natDegree ≤ Q.natDegree :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hcomp_deg.le le_rfl)
  have hcoeff_top : R.coeff Q.natDegree = Q.leadingCoeff * (q ^ Q.natDegree - 1) := by
    dsimp only [R]
    rw [Polynomial.coeff_sub]
    have hc1 : (Q.comp (Polynomial.C q * Polynomial.X + 1)).coeff Q.natDegree =
        Q.leadingCoeff * q ^ Q.natDegree := by
      calc
        (Q.comp (Polynomial.C q * Polynomial.X + 1)).coeff Q.natDegree
          = (Q.comp (Polynomial.C q * Polynomial.X + 1)).coeff
              (Q.comp (Polynomial.C q * Polynomial.X + 1)).natDegree := by rw [hcomp_deg]
        _ = (Q.comp (Polynomial.C q * Polynomial.X + 1)).leadingCoeff := rfl
        _ = Q.leadingCoeff * q ^ Q.natDegree := hcomp_lc
    have hc2 : Q.coeff Q.natDegree = Q.leadingCoeff := rfl
    rw [hc1, hc2]
    ring
  have hpow_ne : q ^ Q.natDegree - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro h1
    rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · have hlt1 : q ^ Q.natDegree < 1 := pow_lt_one₀ hq0.le hlt hdeg_pos.ne'
      linarith
    · have hgt1 : 1 < q ^ Q.natDegree := one_lt_pow₀ hgt hdeg_pos.ne'
      linarith
  have hR_ne : R.coeff Q.natDegree ≠ 0 := by
    rw [hcoeff_top]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne) hpow_ne
  have hR_ge : Q.natDegree ≤ R.natDegree := Polynomial.le_natDegree_of_ne_zero hR_ne
  rw [← hQ_deg]
  exact le_antisymm hR_le hR_ge

/-- Membership of $(q - 1) X^{n + 1} + X^n$ in `shiftRootSubspace q n`. -/
lemma target_mem_shiftRootSubspace {q : ℝ} (hq1 : q ≠ 1) (n : ℕ) :
    Polynomial.C (q - 1) * Polynomial.X ^ (n + 1) + Polynomial.X ^ n ∈
      shiftRootSubspace q n := by
  rw [mem_shiftRootSubspace]
  have hdeg1 : (Polynomial.C (q - 1) * Polynomial.X ^ (n + 1) : ℝ[X]).degree ≤ ↑(n + 1) :=
    Polynomial.degree_C_mul_X_pow_le (n + 1) (q - 1)
  have hdeg2 : (Polynomial.X ^ n : ℝ[X]).degree ≤ ↑(n + 1) :=
    (Polynomial.degree_X_pow_le n).trans (WithBot.coe_le_coe.mpr (Nat.le_succ n))
  refine ⟨Polynomial.mem_degreeLE.mpr ((Polynomial.degree_add_le _ _).trans
    (max_le hdeg1 hdeg2)), ?_⟩
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [pow_succ, show (q - 1) * ((1 / (1 - q)) ^ n * (1 / (1 - q))) =
    ((q - 1) * (1 / (1 - q))) * (1 / (1 - q)) ^ n by ring]
  have hmul : (q - 1) * (1 / (1 - q)) = -1 := by
    field_simp [h1q]
    ring
  rw [hmul]
  ring

/-- Existence and uniqueness of the $n$-th $q$-Bernoulli polynomial $B_{n,q}(X)$ in
$\mathbb{R}[X]$ for $q > 0$, $q \ne 1$. -/
theorem existsUnique_qBernoulliPoly {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    ∃! P : ℝ[X], ∀ x : ℝ,
      jacksonIntegralOn q (fun t ↦ P.eval t) x (q * x + 1) = (q - 1) * x ^ (n + 1) + x ^ n := by
  let target : ℝ[X] := Polynomial.C (q - 1) * Polynomial.X ^ (n + 1) + Polynomial.X ^ n
  let targetSub : shiftRootSubspace q n := ⟨target, target_mem_shiftRootSubspace hq1 n⟩
  let P₀ : Polynomial.degreeLE ℝ ↑n := (jacksonShiftEquiv q hq0 hq1 n).symm targetSub
  have hP₀_eq : (jacksonShiftMap hq1 n P₀ : ℝ[X]) = target := by
    have h1 : jacksonShiftEquiv q hq0 hq1 n P₀ = targetSub :=
      (jacksonShiftEquiv q hq0 hq1 n).apply_symm_apply targetSub
    rw [jacksonShiftEquiv_apply] at h1
    exact congrArg Subtype.val h1
  refine ⟨(P₀ : ℝ[X]), ?_, ?_⟩
  · intro x
    rw [← jacksonShiftMap_apply hq0 hq1 n P₀ x, hP₀_eq]
    simp [target]
  · intro P hP
    have hpoly_eq :
        (polyQAntideriv q P).comp (Polynomial.C q * Polynomial.X + 1) -
            polyQAntideriv q P = target := by
      refine Polynomial.funext fun x ↦ ?_
      have hx := hP x
      rw [jacksonIntegralOn_poly_eq hq0 hq1 P x (q * x + 1)] at hx
      simpa [target, Polynomial.eval_sub, Polynomial.eval_comp] using hx
    have htarget_ne : target ≠ 0 := by
      intro h0
      have heval := congrArg (fun R : ℝ[X] ↦ R.eval 1) h0
      simp only [target, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, Polynomial.eval_zero,
        sub_add_cancel] at heval
      exact hq0.ne' heval
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, map_zero, Polynomial.zero_comp, sub_zero] at hpoly_eq
      exact htarget_ne hpoly_eq.symm
    have htarget_deg : target.natDegree = n + 1 := by
      have hterm1 : (Polynomial.C (q - 1) * Polynomial.X ^ (n + 1) : ℝ[X]).natDegree = n + 1 :=
        Polynomial.natDegree_C_mul_X_pow (n + 1) (q - 1) (sub_ne_zero.mpr hq1)
      have hterm2 : (Polynomial.X ^ n : ℝ[X]).degree <
          (Polynomial.C (q - 1) * Polynomial.X ^ (n + 1) : ℝ[X]).degree := by
        rw [Polynomial.degree_C_mul_X_pow (n + 1) (sub_ne_zero.mpr hq1), Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
      dsimp only [target]
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hterm2, hterm1]
    have hdeg_eq : P.natDegree + 1 = n + 1 := by
      rw [← comp_q_mul_X_add_one_sub_natDegree hq0 hq1 hP_ne, hpoly_eq, htarget_deg]
    have hP_deg : P.natDegree = n := Nat.succ_injective hdeg_eq
    have hP_mem : P ∈ Polynomial.degreeLE ℝ ↑n := by
      rw [Polynomial.mem_degreeLE]
      exact Polynomial.degree_le_of_natDegree_le hP_deg.le
    let PSub : Polynomial.degreeLE ℝ ↑n := ⟨P, hP_mem⟩
    have hmap : jacksonShiftMap hq1 n PSub = jacksonShiftMap hq1 n P₀ := by
      ext1
      change (polyQAntideriv q P).comp (Polynomial.C q * Polynomial.X + 1) -
        polyQAntideriv q P = (jacksonShiftMap hq1 n P₀ : ℝ[X])
      rw [hpoly_eq, hP₀_eq]
    exact congrArg Subtype.val (jacksonShiftMap_injective hq0 hq1 n hmap)

/-- The $n$-th $q$-Bernoulli polynomial $B_{n,q}(X) \in \mathbb{R}[X]$ for $q > 0$, $q \ne 1$,
defined as the unique preimage of $(q - 1) X^{n + 1} + X^n$ under `jacksonShiftEquiv` (and `0`
otherwise). -/
@[nolint defsWithUnderscore]
noncomputable def qBernoulliPoly (q : ℝ) (n : ℕ) : ℝ[X] :=
  if hq : 0 < q ∧ q ≠ 1 then
    ((jacksonShiftEquiv q hq.1 hq.2 n).symm
      ⟨Polynomial.C (q - 1) * Polynomial.X ^ (n + 1) + Polynomial.X ^ n,
        target_mem_shiftRootSubspace hq.2 n⟩ : Polynomial.degreeLE ℝ ↑n)
  else 0

/-- Defining Jackson-integral identity for `qBernoulliPoly`: for $q > 0$ and $q \ne 1$,
$\int_x^{q x + 1} B_{n,q}(t)\,d_q t = (q - 1) x^{n + 1} + x^n$. -/
theorem qBernoulliPoly_spec {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) (x : ℝ) :
    jacksonIntegralOn q (fun t ↦ (qBernoulliPoly q n).eval t) x (q * x + 1) =
      (q - 1) * x ^ (n + 1) + x ^ n := by
  have hq : 0 < q ∧ q ≠ 1 := ⟨hq0, hq1⟩
  have hdef : qBernoulliPoly q n =
      ((jacksonShiftEquiv q hq0 hq1 n).symm
        ⟨Polynomial.C (q - 1) * Polynomial.X ^ (n + 1) + Polynomial.X ^ n,
          target_mem_shiftRootSubspace hq1 n⟩ : Polynomial.degreeLE ℝ ↑n) := by
    dsimp only [qBernoulliPoly]
    split_ifs
    rfl
  rw [hdef, ← jacksonShiftMap_apply hq0 hq1 n, ← jacksonShiftEquiv_apply hq0 hq1 n,
    (jacksonShiftEquiv q hq0 hq1 n).apply_symm_apply]
  simp

/-- Polynomial $q$-antiderivative shift equation for `qBernoulliPoly`:
$F_{n,q}(q X + 1) - F_{n,q}(X) = (q - 1) X^{n + 1} + X^n$. -/
theorem qBernoulliPoly_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    (polyQAntideriv q (qBernoulliPoly q n)).comp (Polynomial.C q * Polynomial.X + 1) -
        polyQAntideriv q (qBernoulliPoly q n) =
      Polynomial.C (q - 1) * Polynomial.X ^ (n + 1) + Polynomial.X ^ n := by
  refine Polynomial.funext fun x ↦ ?_
  have hx := qBernoulliPoly_spec hq0 hq1 n x
  rw [jacksonIntegralOn_poly_eq hq0 hq1 (qBernoulliPoly q n) x (q * x + 1)] at hx
  simpa [Polynomial.eval_sub, Polynomial.eval_comp] using hx

/-- Uniqueness of `qBernoulliPoly`: for $q > 0$ and $q \ne 1$, any real polynomial satisfying
$\int_x^{q x + 1} P(t)\,d_q t = (q - 1) x^{n + 1} + x^n$ equals `qBernoulliPoly q n`. -/
theorem qBernoulliPoly_unique {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {n : ℕ} {P : ℝ[X]}
    (hP : ∀ x : ℝ, jacksonIntegralOn q (fun t ↦ P.eval t) x (q * x + 1) =
      (q - 1) * x ^ (n + 1) + x ^ n) :
    P = qBernoulliPoly q n := by
  obtain ⟨Q, _, hQuniq⟩ := existsUnique_qBernoulliPoly hq0 hq1 n
  exact (hQuniq P hP).trans (hQuniq (qBernoulliPoly q n) (qBernoulliPoly_spec hq0 hq1 n)).symm

/-- Degree of `qBernoulliPoly q n` is $n$ for $q > 0$, $q \ne 1$. -/
theorem natDegree_qBernoulliPoly {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    (qBernoulliPoly q n).natDegree = n := by
  have heq := qBernoulliPoly_eq hq0 hq1 n
  have htarget_ne :
      Polynomial.C (q - 1) * Polynomial.X ^ (n + 1) + Polynomial.X ^ n ≠ (0 : ℝ[X]) := by
    intro h0
    have he := congrArg (fun R : ℝ[X] ↦ R.eval 1) h0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, Polynomial.eval_zero,
      sub_add_cancel] at he
    exact hq0.ne' he
  have hP_ne : qBernoulliPoly q n ≠ 0 := by
    intro h0
    rw [h0, map_zero, Polynomial.zero_comp, sub_zero] at heq
    exact htarget_ne heq.symm
  have htarget_deg :
      (Polynomial.C (q - 1) * Polynomial.X ^ (n + 1) + Polynomial.X ^ n : ℝ[X]).natDegree =
        n + 1 := by
    have hterm1 : (Polynomial.C (q - 1) * Polynomial.X ^ (n + 1) : ℝ[X]).natDegree = n + 1 :=
      Polynomial.natDegree_C_mul_X_pow (n + 1) (q - 1) (sub_ne_zero.mpr hq1)
    have hterm2 : (Polynomial.X ^ n : ℝ[X]).degree <
        (Polynomial.C (q - 1) * Polynomial.X ^ (n + 1) : ℝ[X]).degree := by
      rw [Polynomial.degree_C_mul_X_pow (n + 1) (sub_ne_zero.mpr hq1), Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hterm2, hterm1]
  have hdeg := comp_q_mul_X_add_one_sub_natDegree hq0 hq1 hP_ne
  rw [heq, htarget_deg] at hdeg
  exact Nat.succ_injective hdeg.symm

/-- Leading coefficient of `qBernoulliPoly q n` is $1$ for $q > 0$, $q \ne 1$. -/
theorem leadingCoeff_qBernoulliPoly {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    (qBernoulliPoly q n).leadingCoeff = 1 := by
  let P : ℝ[X] := qBernoulliPoly q n
  let Q : ℝ[X] := polyQAntideriv q P
  have hP_deg : P.natDegree = n := natDegree_qBernoulliPoly hq0 hq1 n
  have hP_ne : P ≠ 0 := by
    intro h0
    have he := congrArg (fun R : ℝ[X] ↦ R.eval 1) (qBernoulliPoly_eq hq0 hq1 n)
    change Polynomial.eval 1 ((polyQAntideriv q P).comp (Polynomial.C q * Polynomial.X + 1) -
      polyQAntideriv q P) = Polynomial.eval 1 (Polynomial.C (q - 1) * Polynomial.X ^ (n + 1) +
      Polynomial.X ^ n) at he
    rw [h0, map_zero, Polynomial.zero_comp, sub_zero] at he
    simp only [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, sub_add_cancel] at he
    exact hq0.ne' he.symm
  have hQ_deg : Q.natDegree = n + 1 := by
    have hle : Q.natDegree ≤ P.natDegree + 1 := natDegree_polyQAntideriv_le q P
    have hcoeff : Q.coeff (n + 1) = P.leadingCoeff / QAnalogue.qInt q (n + 1) := by
      dsimp only [Q]
      rw [coeff_polyQAntideriv_succ, ← hP_deg, Polynomial.coeff_natDegree]
    have hne : Q.coeff (n + 1) ≠ 0 := by
      rw [hcoeff]
      exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
        (QCalculus.qInt_pos hq0.le (Nat.succ_pos n)).ne'
    exact le_antisymm (hP_deg ▸ hle) (Polynomial.le_natDegree_of_ne_zero hne)
  have hQ_lc : Q.leadingCoeff = P.leadingCoeff / QAnalogue.qInt q (n + 1) := by
    rw [Polynomial.leadingCoeff, hQ_deg]
    dsimp only [Q]
    rw [coeff_polyQAntideriv_succ, ← hP_deg, Polynomial.coeff_natDegree]
  have hlin_eq : (Polynomial.C q * Polynomial.X + 1 : ℝ[X]) =
      Polynomial.C q * Polynomial.X + Polynomial.C 1 := by
    simp
  have hlin_deg : (Polynomial.C q * Polynomial.X + 1 : ℝ[X]).natDegree = 1 := by
    rw [hlin_eq]
    exact Polynomial.natDegree_linear hq0.ne'
  have hlin_lc : (Polynomial.C q * Polynomial.X + 1 : ℝ[X]).leadingCoeff = q := by
    rw [hlin_eq]
    exact Polynomial.leadingCoeff_linear hq0.ne'
  have hcomp_deg : (Q.comp (Polynomial.C q * Polynomial.X + 1)).natDegree = n + 1 := by
    rw [Polynomial.natDegree_comp, hQ_deg, hlin_deg, mul_one]
  have hcomp_lc : (Q.comp (Polynomial.C q * Polynomial.X + 1)).leadingCoeff =
      Q.leadingCoeff * q ^ (n + 1) := by
    rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; exact one_ne_zero), hQ_deg, hlin_lc]
  have hcoeff_eq := congrArg (fun R : ℝ[X] ↦ R.coeff (n + 1)) (qBernoulliPoly_eq hq0 hq1 n)
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    ite_eq_left rfl, Polynomial.coeff_X_pow] at hcoeff_eq
  have hne_succ : ¬ n + 1 = n := Nat.ne_of_gt (Nat.lt_succ_self n)
  rw [ite_eq_right hne_succ, add_zero] at hcoeff_eq
  have hlhs_eq : (Q.comp (Polynomial.C q * Polynomial.X + 1)).coeff (n + 1) - Q.coeff (n + 1) =
      Q.leadingCoeff * (q ^ (n + 1) - 1) := by
    have hc1 : (Q.comp (Polynomial.C q * Polynomial.X + 1)).coeff (n + 1) =
        Q.leadingCoeff * q ^ (n + 1) := by
      calc
        (Q.comp (Polynomial.C q * Polynomial.X + 1)).coeff (n + 1)
          = (Q.comp (Polynomial.C q * Polynomial.X + 1)).coeff
              (Q.comp (Polynomial.C q * Polynomial.X + 1)).natDegree := by rw [hcomp_deg]
        _ = (Q.comp (Polynomial.C q * Polynomial.X + 1)).leadingCoeff := rfl
        _ = Q.leadingCoeff * q ^ (n + 1) := hcomp_lc
    have hc2 : Q.coeff (n + 1) = Q.leadingCoeff := by
      rw [← hQ_deg]
      rfl
    rw [hc1, hc2]
    ring
  change (Q.comp (Polynomial.C q * Polynomial.X + 1)).coeff (n + 1) - Q.coeff (n + 1) = q - 1
    at hcoeff_eq
  rw [hlhs_eq, hQ_lc] at hcoeff_eq
  have hqInt_eq : (q ^ (n + 1) - 1) = QAnalogue.qInt q (n + 1) * (q - 1) :=
    (QAnalogue.qInt_mul_sub_one q (n + 1)).symm
  have hqi : QAnalogue.qInt q (n + 1) ≠ 0 := (QCalculus.qInt_pos hq0.le (Nat.succ_pos n)).ne'
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [hqInt_eq, ← mul_assoc, div_mul_cancel₀ _ hqi] at hcoeff_eq
  exact mul_right_cancel₀ hq1' (by simpa using hcoeff_eq)

/-- The $n$-th $q$-Bernoulli number $B_{n,q} := B_{n,q}(0)$. -/
@[nolint defsWithUnderscore]
noncomputable def qBernoulliNum (q : ℝ) (n : ℕ) : ℝ := (qBernoulliPoly q n).eval 0

/-- Unfolding of `qBernoulliNum`. -/
theorem qBernoulliNum_def (q : ℝ) (n : ℕ) : qBernoulliNum q n = (qBernoulliPoly q n).eval 0 := by
  rfl

/-- The polynomial $q$-antiderivative $F_{n,q}(X) = \int_0^X B_{n,q}(t)\,d_q t$ satisfying
$F_{n,q}(0) = 0$. -/
@[nolint defsWithUnderscore]
noncomputable def qBernoulliAntideriv (q : ℝ) (n : ℕ) : ℝ[X] :=
  polyQAntideriv q (qBernoulliPoly q n)

/-- Unfolding of `qBernoulliAntideriv`. -/
theorem qBernoulliAntideriv_def (q : ℝ) (n : ℕ) :
    qBernoulliAntideriv q n = polyQAntideriv q (qBernoulliPoly q n) := by
  rfl

/-- Vanishing of $F_{n,q}$ at $0$. -/
@[simp, grind =]
theorem qBernoulliAntideriv_eval_zero (q : ℝ) (n : ℕ) : (qBernoulliAntideriv q n).eval 0 = 0 :=
  polyQAntideriv_eval_zero q (qBernoulliPoly q n)

/-- Jackson-integral representation $F_{n,q}(x) = \int_0^x B_{n,q}(t)\,d_q t$ for $q > 0$,
$q \ne 1$. -/
theorem qBernoulliAntideriv_eval {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) (x : ℝ) :
    (qBernoulliAntideriv q n).eval x =
      jacksonIntegralOn q (fun t ↦ (qBernoulliPoly q n).eval t) 0 x :=
  (jacksonIntegralOn_poly_zero_left hq0 hq1 (qBernoulliPoly q n) x).symm

/-- Polynomial $q$-derivative identity $D_q F_{n,q} = B_{n,q}$ for $q > 0$. -/
@[simp, grind =]
theorem polyQDeriv_qBernoulliAntideriv {q : ℝ} (hq0 : 0 < q) (n : ℕ) :
    polyQDeriv q (qBernoulliAntideriv q n) = qBernoulliPoly q n :=
  polyQDeriv_polyQAntideriv hq0 (qBernoulliPoly q n)

end Proposition1

/-! ### Explicit examples (Examples 2.4 in Section 2) -/

section Examples

private lemma qInt_two_eq (q : ℝ) : QAnalogue.qInt q 2 = q + 1 := by
  rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one, add_comm]

private lemma qInt_three_eq (q : ℝ) : QAnalogue.qInt q 3 = q ^ 2 + q + 1 := by
  rw [QAnalogue.qInt_succ, qInt_two_eq]
  ring

/-- Explicit formula $B_{0,q}(X) = 1$ for $q > 0$, $q \ne 1$. -/
theorem qBernoulliPoly_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) : qBernoulliPoly q 0 = 1 := by
  symm
  refine qBernoulliPoly_unique hq0 hq1 fun x ↦ ?_
  rw [jacksonIntegralOn_poly_eq hq0 hq1 1 x (q * x + 1), show (1 : ℝ[X]) = Polynomial.C 1 from rfl,
    polyQAntideriv_C]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, one_mul, pow_zero]
  ring

/-- Explicit formula $B_{1,q}(X) = X - \frac{1}{q + 1}$ for $q > 0$, $q \ne 1$. -/
theorem qBernoulliPoly_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    qBernoulliPoly q 1 = Polynomial.X - Polynomial.C (1 / (q + 1)) := by
  symm
  refine qBernoulliPoly_unique hq0 hq1 fun x ↦ ?_
  have hq2 : q + 1 ≠ 0 := by linarith
  have hanti : polyQAntideriv q (Polynomial.X - Polynomial.C (1 / (q + 1))) =
      Polynomial.C (QAnalogue.qInt q 2)⁻¹ * Polynomial.X ^ 2 -
        Polynomial.C (1 / (q + 1)) * Polynomial.X := by
    rw [map_sub, ← pow_one (Polynomial.X : ℝ[X]), polyQAntideriv_X_pow, polyQAntideriv_C]
    norm_num
  rw [jacksonIntegralOn_poly_eq hq0 hq1 _ x (q * x + 1), hanti]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, qInt_two_eq]
  field_simp [hq2]
  ring

/-- Explicit formula
$B_{2,q}(X) = X^2 - \frac{2 q + 1}{q^2 + q + 1} X + \frac{q}{(q + 1)(q^2 + q + 1)}$ for
$q > 0$, $q \ne 1$. -/
theorem qBernoulliPoly_two {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    qBernoulliPoly q 2 =
      Polynomial.X ^ 2 - Polynomial.C ((2 * q + 1) / (q ^ 2 + q + 1)) * Polynomial.X +
        Polynomial.C (q / ((q + 1) * (q ^ 2 + q + 1))) := by
  symm
  refine qBernoulliPoly_unique hq0 hq1 fun x ↦ ?_
  have hq2 : q + 1 ≠ 0 := by linarith
  have hq3 : q ^ 2 + q + 1 ≠ 0 := by nlinarith
  have hanti :
      polyQAntideriv q
          (Polynomial.X ^ 2 - Polynomial.C ((2 * q + 1) / (q ^ 2 + q + 1)) * Polynomial.X +
            Polynomial.C (q / ((q + 1) * (q ^ 2 + q + 1)))) =
        Polynomial.C (QAnalogue.qInt q 3)⁻¹ * Polynomial.X ^ 3 -
          ((2 * q + 1) / (q ^ 2 + q + 1)) •
            (Polynomial.C (QAnalogue.qInt q 2)⁻¹ * Polynomial.X ^ 2) +
          Polynomial.C (q / ((q + 1) * (q ^ 2 + q + 1))) * Polynomial.X := by
    rw [map_add, map_sub, polyQAntideriv_X_pow]
    congr 1
    · congr 1
      rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, ← pow_one (Polynomial.X : ℝ[X]),
        polyQAntideriv_X_pow]
      norm_num
    · rw [polyQAntideriv_C]
  rw [jacksonIntegralOn_poly_eq hq0 hq1 _ x (q * x + 1), hanti]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_smul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, qInt_two_eq,
    qInt_three_eq]
  field_simp [hq2, hq3]
  ring

/-- Explicit value $B_{0,q} = 1$ for $q > 0$, $q \ne 1$. -/
theorem qBernoulliNum_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) : qBernoulliNum q 0 = 1 := by
  rw [qBernoulliNum_def, qBernoulliPoly_zero hq0 hq1, Polynomial.eval_one]

/-- Explicit value $B_{1,q} = -1 / [2]_q$ for $q > 0$, $q \ne 1$. -/
theorem qBernoulliNum_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    qBernoulliNum q 1 = -(1 / QAnalogue.qInt q 2) := by
  rw [qBernoulliNum_def, qBernoulliPoly_one hq0 hq1]
  simp [qInt_two_eq]

/-- Explicit value $B_{2,q} = q / ([2]_q [3]_q)$ for $q > 0$, $q \ne 1$. -/
theorem qBernoulliNum_two {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    qBernoulliNum q 2 = q / (QAnalogue.qInt q 2 * QAnalogue.qInt q 3) := by
  rw [qBernoulliNum_def, qBernoulliPoly_two hq0 hq1]
  simp [qInt_two_eq, qInt_three_eq]

end Examples

/-! ### Derivative at $0$ and Carlitz connection
(Proposition 2.7, Theorem 2.8, Corollaries 2.9–2.10) -/

section MainTheorems

/-- Derivative of $F_{n,q}$ at $0$ equals $B_{n,q}(0) = B_{n,q}$. -/
theorem hasDerivAt_qBernoulliAntideriv_zero (q : ℝ) (n : ℕ) :
    HasDerivAt (fun x ↦ (qBernoulliAntideriv q n).eval x) (qBernoulliNum q n) 0 := by
  have hd := (qBernoulliAntideriv q n).hasDerivAt 0
  have hval : (qBernoulliAntideriv q n).derivative.eval 0 = qBernoulliNum q n := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, Nat.zero_add,
      Nat.cast_zero, zero_add, mul_one, qBernoulliAntideriv_def, coeff_polyQAntideriv_succ,
      QAnalogue.qInt_one_right, div_one, Polynomial.coeff_zero_eq_eval_zero, ← qBernoulliNum_def]
  exact hval ▸ hd

/-- Exact derivative formula $B_{n,q} = F_{n,q}'(0)$. -/
theorem qBernoulliNum_eq_deriv_qBernoulliAntideriv (q : ℝ) (n : ℕ) :
    qBernoulliNum q n = deriv (fun x ↦ (qBernoulliAntideriv q n).eval x) 0 :=
  (hasDerivAt_qBernoulliAntideriv_zero q n).deriv.symm

/-- Relation between $F_{n,q}([x]_q)$ and Carlitz's $\eta_{n+1,q}(x)$ for $q > 0$, $q \ne 1$:
$F_{n,q}([x]_q) = (\eta_{n+1,q}(x) - \eta_{n+1,q}) / (n + 1)$. -/
theorem qBernoulliAntideriv_eval_qBracket {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) (x : ℝ) :
    (qBernoulliAntideriv q n).eval (Real.qBracket q x) =
      (etaQ q (n + 1) x - etaQNum q (n + 1)) / (n + 1 : ℝ) := by
  let F : ℝ[X] := qBernoulliAntideriv q n
  have hstep : ∀ k : ℕ,
      F.eval (Real.qBracket q (k + 1 : ℕ)) - F.eval (Real.qBracket q k) =
        q ^ k * (QAnalogue.qInt q k) ^ n := by
    intro k
    have hk_next : q * Real.qBracket q k + 1 = Real.qBracket q (k + 1 : ℕ) := by
      rw [qBracket_natCast_eq_qInt hq0 k, qBracket_natCast_eq_qInt hq0 (k + 1),
        QAnalogue.qInt_succ']
      ring
    have hspec := qBernoulliPoly_spec hq0 hq1 n (Real.qBracket q k)
    rw [jacksonIntegralOn_poly_eq hq0 hq1 (qBernoulliPoly q n)
      (Real.qBracket q k) (q * Real.qBracket q k + 1), hk_next] at hspec
    change F.eval (Real.qBracket q (k + 1 : ℕ)) - F.eval (Real.qBracket q k) = _ at hspec
    rw [hspec, qBracket_natCast_eq_qInt hq0 k]
    have hpow : (q - 1) * (QAnalogue.qInt q k) ^ (n + 1) + (QAnalogue.qInt q k) ^ n =
        q ^ k * (QAnalogue.qInt q k) ^ n := by
      rw [pow_succ' (QAnalogue.qInt q k) n, ← mul_assoc, mul_comm (q - 1) (QAnalogue.qInt q k),
        QAnalogue.qInt_mul_sub_one q k]
      ring
    exact hpow
  have hN_eq : ∀ N : ℕ, 0 < N →
      F.eval (Real.qBracket q N) = (etaQ q (n + 1) (N : ℝ) - etaQNum q (n + 1)) / (n + 1 : ℝ) := by
    intro N _
    have htele :
        ∑ k ∈ Finset.range N, (F.eval (Real.qBracket q (k + 1 : ℕ)) - F.eval (Real.qBracket q k)) =
          F.eval (Real.qBracket q N) - F.eval (Real.qBracket q (0 : ℕ)) :=
      Finset.sum_range_sub (fun k ↦ F.eval (Real.qBracket q k)) N
    have hsum_eq :
        ∑ k ∈ Finset.range N, (F.eval (Real.qBracket q (k + 1 : ℕ)) - F.eval (Real.qBracket q k)) =
          ∑ k ∈ Finset.range N, q ^ k * (QAnalogue.qInt q k) ^ n :=
      Finset.sum_congr rfl fun k _ ↦ hstep k
    rw [hsum_eq, Nat.cast_zero, Real.qBracket_zero,
      show F.eval 0 = 0 from qBernoulliAntideriv_eval_zero q n, sub_zero] at htele
    have hps := sum_qPow_mul_qInt_pow hq0 hq1 (Nat.succ_pos n) N
    rw [show n.succ - 1 = n from Nat.add_sub_cancel n 1, Nat.succ_eq_add_one,
      Nat.cast_add, Nat.cast_one] at hps
    exact htele.symm.trans hps
  let Pcomp : ℝ[X] := F.comp (Polynomial.C (1 - q)⁻¹ * (1 - Polynomial.X))
  let c : ℕ → ℝ := fun k ↦ if k ≤ F.natDegree then Pcomp.coeff k else 0
  let d : ℕ → ℝ := fun k ↦
    if k ≤ n + 1 then
      (if k = 0 then
        ((q - 1)⁻¹ ^ (n + 1) * (-1 : ℝ) ^ (n + 1) * ((n + 1).choose 0 : ℝ) * 1 -
          etaQNum q (n + 1)) / (n + 1 : ℝ)
      else
        ((q - 1)⁻¹ ^ (n + 1) * (-1 : ℝ) ^ (n + 1 - k) * ((n + 1).choose k : ℝ) *
          ((k : ℝ) / QAnalogue.qInt q k)) / (n + 1 : ℝ))
    else 0
  let M : ℕ := max F.natDegree (n + 1)
  have hc_eval : ∀ y : ℝ, F.eval (Real.qBracket q y) =
      ∑ k ∈ Finset.range (M + 1), c k * q ^ ((k : ℝ) * y) := by
    intro y
    rw [eval_qBracket_eq_eval_comp hq1 F y, Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _)]
    have hPcomp_le : Pcomp.natDegree ≤ F.natDegree := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have hlin : (Polynomial.C (1 - q)⁻¹ * (1 - Polynomial.X) : ℝ[X]).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        have hsub : (1 - Polynomial.X : ℝ[X]) = -Polynomial.X + Polynomial.C 1 := by
          rw [Polynomial.C_1, sub_eq_add_neg, add_comm]
        rw [hsub, Polynomial.natDegree_add_C, Polynomial.natDegree_neg]
        exact Polynomial.natDegree_X_le
      calc
        F.natDegree * (Polynomial.C (1 - q)⁻¹ * (1 - Polynomial.X) : ℝ[X]).natDegree
          ≤ F.natDegree * 1 := Nat.mul_le_mul_left _ hlin
        _ = F.natDegree := mul_one _
    have hsplit : M + 1 = (Pcomp.natDegree + 1) + (M - Pcomp.natDegree) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hlow :
        ∑ k ∈ Finset.range (Pcomp.natDegree + 1), Pcomp.coeff k * (q ^ y) ^ k =
          ∑ k ∈ Finset.range (Pcomp.natDegree + 1), c k * q ^ ((k : ℝ) * y) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkM : k ≤ F.natDegree := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hPcomp_le
      dsimp only [c]
      rw [ite_eq_left hkM, mul_comm (k : ℝ) y, Real.rpow_mul hq0.le, Real.rpow_natCast]
    have hhigh :
        ∑ j ∈ Finset.range (M - Pcomp.natDegree),
            c (Pcomp.natDegree + 1 + j) * q ^ (((Pcomp.natDegree + 1 + j : ℕ) : ℝ) * y) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [c]
      split_ifs with hle
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      · rw [zero_mul]
    rw [hlow, hhigh, add_zero]
  have hd_eval : ∀ y : ℝ, (etaQ q (n + 1) y - etaQNum q (n + 1)) / (n + 1 : ℝ) =
      ∑ k ∈ Finset.range (M + 1), d k * q ^ ((k : ℝ) * y) := by
    intro y
    rw [etaQ_def]
    have hsplit_M : M + 1 = (n + 1 + 1) + (M - (n + 1)) := by omega
    have hrhs_split :
        ∑ k ∈ Finset.range (M + 1), d k * q ^ ((k : ℝ) * y) =
          ∑ k ∈ Finset.range (n + 1 + 1), d k * q ^ ((k : ℝ) * y) := by
      rw [hsplit_M, Finset.sum_range_add]
      have hhigh :
          ∑ j ∈ Finset.range (M - (n + 1)),
              d (n + 1 + 1 + j) * q ^ (((n + 1 + 1 + j : ℕ) : ℝ) * y) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp only [d]
        rw [ite_eq_right (by omega), zero_mul]
      rw [hhigh, add_zero]
    rw [hrhs_split]
    rw [Finset.sum_range_succ' (fun k ↦ d k * q ^ ((k : ℝ) * y)) (n + 1)]
    rw [Finset.sum_range_succ'
      (fun k ↦ (-1 : ℝ) ^ (n + 1 - k) * ((n + 1).choose k : ℝ) *
        (if k = 0 then 1 else (k : ℝ) / QAnalogue.qInt q k) * q ^ ((k : ℝ) * y)) (n + 1)]
    rw [mul_add, add_sub_assoc, add_div, Finset.mul_sum, Finset.sum_div]
    rw [add_comm (∑ k ∈ Finset.range (n + 1), d (k + 1) * q ^ (((k + 1 : ℕ) : ℝ) * y)),
      add_comm (∑ k ∈ Finset.range (n + 1), _)]
    congr 1
    · dsimp only [d]
      rw [ite_eq_left (Nat.zero_le _), ite_eq_left rfl, ite_eq_left rfl]
      simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one, tsub_zero]
      ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      dsimp only [d]
      rw [ite_eq_left hkn, ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k)]
      push_cast
      ring
  have heval_N : ∀ N : ℕ, 0 < N →
      ∑ k ∈ Finset.range (M + 1), c k * q ^ ((k : ℝ) * N) =
        ∑ k ∈ Finset.range (M + 1), d k * q ^ ((k : ℝ) * N) := fun N hN ↦ by
    rw [← hc_eval N, ← hd_eval N]
    exact hN_eq N hN
  rw [hc_eval x, hd_eval x]
  exact qExp_eval_eq_of_forall_natCast hq0 hq1 heval_N x

/-- Analytic derivative identity $F_{n,q}'([x]_q) = \beta_{n,q}(x)$ for $q > 0$ and $q \ne 1$. -/
theorem deriv_qBernoulliAntideriv_eval_qBracket {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ)
    (x : ℝ) :
    deriv (fun t ↦ (qBernoulliAntideriv q n).eval t) (Real.qBracket q x) = betaQ q n x := by
  have hlog : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq0 hq1
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hqb_deriv : HasDerivAt (Real.qBracket q) ((Real.log q / (q - 1)) * q ^ x) x := by
    have hfun : Real.qBracket q = fun t ↦ (q ^ t - 1) / (q - 1) := by
      ext t
      rw [Real.qBracket_def, ite_eq_right hq1]
      have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr hq1.symm
      field_simp [h1q, hq1']
      ring
    rw [hfun]
    have hd := (((hasDerivAt_id x).const_rpow hq0).sub_const (1 : ℝ)).div_const (q - 1)
    refine hd.congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have hF_deriv :
      HasDerivAt (fun t ↦ (qBernoulliAntideriv q n).eval t)
        (deriv (fun t ↦ (qBernoulliAntideriv q n).eval t) (Real.qBracket q x))
        (Real.qBracket q x) :=
    ((qBernoulliAntideriv q n).hasDerivAt (Real.qBracket q x)).differentiableAt.hasDerivAt
  have hlhs := hF_deriv.comp x hqb_deriv
  have hrhs := ((hasDerivAt_etaQ hq0 hq1 (Nat.succ_pos n) x).sub_const
    (etaQNum q (n + 1))).div_const (n + 1 : ℝ)
  have hcomp_eq :
      (fun t ↦ (qBernoulliAntideriv q n).eval t) ∘ Real.qBracket q =
        fun y ↦ (etaQ q (n + 1) y - etaQNum q (n + 1)) / (n + 1 : ℝ) :=
    funext (qBernoulliAntideriv_eval_qBracket hq0 hq1 n)
  rw [hcomp_eq] at hlhs
  have hderiv_eq := hlhs.unique hrhs
  have hnat_sub : (n.succ - 1) = n := Nat.add_sub_cancel n 1
  rw [hnat_sub] at hderiv_eq
  have hfac : ((Real.log q / (q - 1)) * q ^ x) ≠ 0 :=
    mul_ne_zero (div_ne_zero hlog hq1') (Real.rpow_pos_of_pos hq0 x).ne'
  have hlin :
      deriv (fun t ↦ (qBernoulliAntideriv q n).eval t) (Real.qBracket q x) *
          ((Real.log q / (q - 1)) * q ^ x) =
        betaQ q n x * ((Real.log q / (q - 1)) * q ^ x) := by
    rw [hderiv_eq]
    rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    field_simp [hn1]
  exact mul_right_cancel₀ hfac hlin

/-- Algebraic polynomial derivative identity $F_{n,q}'([x]_q) = \beta_{n,q}(x)$ for $q > 0$
and $q \ne 1$. -/
theorem eval_derivative_qBernoulliAntideriv_qBracket {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ)
    (x : ℝ) :
    (qBernoulliAntideriv q n).derivative.eval (Real.qBracket q x) = betaQ q n x := by
  rw [← Polynomial.deriv, deriv_qBernoulliAntideriv_eval_qBracket hq0 hq1 n x]

/-- Coincidence $B_{n,q} = \beta_{n,q}$ for all $n \in \mathbb{N}$ and $q > 0$, $q \ne 1$. -/
theorem qBernoulliNum_eq_betaQNum {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    qBernoulliNum q n = betaQNum q n := by
  rw [qBernoulliNum_eq_deriv_qBernoulliAntideriv q n, betaQNum_def]
  simpa only [Real.qBracket_zero] using deriv_qBernoulliAntideriv_eval_qBracket hq0 hq1 n 0

end MainTheorems

/-! ### Explicit expansion, $q \to 1$ classical limit (Theorem 2.11), and Remark 2.12 -/

section Theorem2AndRemark

/-- Explicit double-sum expansion of `qBernoulliPoly q n` for $q > 0$ and $q \ne 1$:
$B_{n,q}(X) = \sum_{k=0}^n \sum_{i=0}^k \binom{n}{k} \binom{k}{i} \beta_{k,q} (q - 1)^i
\frac{[n + i - k + 1]_q}{n + i - k + 1} X^{n + i - k}$. -/
theorem qBernoulliPoly_eq_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    qBernoulliPoly q n =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        Polynomial.C ((n.choose k : ℝ) * (k.choose i : ℝ) * betaQNum q k * (q - 1) ^ i *
          (QAnalogue.qInt q (n + i - k + 1) / (n + i - k + 1 : ℝ))) *
          Polynomial.X ^ (n + i - k) := by
  let F : ℝ[X] := qBernoulliAntideriv q n
  let G : ℝ[X] :=
    ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
      Polynomial.C ((n.choose k : ℝ) * (k.choose i : ℝ) * betaQNum q k * (q - 1) ^ i) *
        Polynomial.X ^ (n + i - k)
  let H : ℝ[X] :=
    ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
      Polynomial.C ((n.choose k : ℝ) * (k.choose i : ℝ) * betaQNum q k * (q - 1) ^ i /
        (n + i - k + 1 : ℝ)) * Polynomial.X ^ (n + i - k + 1)
  have hderiv_G : ∀ x : ℝ, F.derivative.eval (Real.qBracket q x) = G.eval (Real.qBracket q x) := by
    intro x
    rw [eval_derivative_qBernoulliAntideriv_qBracket hq0 hq1 n x, betaQ_eq_sum hq0 hq1 n x]
    have hqx : q ^ x = (q - 1) * Real.qBracket q x + 1 := by
      rw [Real.qBracket_def, ite_eq_right hq1]
      have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr hq1.symm
      have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
      field_simp [h1q, hq1']
      ring
    dsimp only [G]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hqpow : q ^ ((k : ℝ) * x) = ((q - 1) * Real.qBracket q x + 1) ^ k := by
      rw [← hqx, mul_comm (k : ℝ) x, Real.rpow_mul hq0.le, Real.rpow_natCast]
    rw [hqpow, add_pow]
    simp_rw [mul_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hexp : n + i - k = i + (n - k) := by omega
    rw [hexp, pow_add, one_pow, mul_one]
    ring
  have hFG : F.derivative = G := by
    refine eq_of_forall_natCast_qBracket_eval_eq hq0 fun N _ ↦ hderiv_G N
  have hH_deriv : H.derivative = G := by
    dsimp only [H, G]
    rw [Polynomial.derivative_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.derivative_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hden : (n : ℝ) + (i : ℝ) - (k : ℝ) + 1 ≠ 0 := by
      have : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    rw [Nat.add_sub_cancel, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hnatcast : ((n + i - k + 1 : ℕ) : ℝ) = (n : ℝ) + (i : ℝ) - (k : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hnatcast, div_mul_cancel₀ _ hden]
  have hFH_deriv : (F - H).derivative = 0 := by
    rw [Polynomial.derivative_sub, hFG, hH_deriv, sub_self]
  have hFH_const : F - H = Polynomial.C ((F - H).coeff 0) :=
    Polynomial.eq_C_of_derivative_eq_zero hFH_deriv
  have hH0 : H.eval 0 = 0 := by
    dsimp only [H]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, pow_succ, mul_zero, Finset.sum_const_zero]
  have hFH0 : (F - H).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub,
      show F.eval 0 = 0 from qBernoulliAntideriv_eval_zero q n, hH0, sub_zero]
  have hFH : F = H := by
    rw [hFH0, map_zero] at hFH_const
    exact sub_eq_zero.mp hFH_const
  calc
    qBernoulliPoly q n = polyQDeriv q F := (polyQDeriv_qBernoulliAntideriv hq0 n).symm
    _ = polyQDeriv q H := by rw [hFH]
    _ = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
          Polynomial.C ((n.choose k : ℝ) * (k.choose i : ℝ) * betaQNum q k * (q - 1) ^ i *
            (QAnalogue.qInt q (n + i - k + 1) / (n + i - k + 1 : ℝ))) *
            Polynomial.X ^ (n + i - k) := by
        dsimp only [H]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, polyQDeriv_X_pow_succ,
          Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
        congr 2
        ring

private lemma tendsto_qInt_nhdsWithin_one (m : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ QAnalogue.qInt q m) (nhdsWithin 1 {1}ᶜ) (nhds (m : ℝ)) := by
  have hcont : Continuous (fun q : ℝ ↦ QAnalogue.qInt q m) := by
    simp_rw [QAnalogue.qInt_def]
    exact continuous_finsetSum _ fun i _ ↦ continuous_pow i
  have hlim : Filter.Tendsto (fun q : ℝ ↦ QAnalogue.qInt q m) (nhds (1 : ℝ)) (nhds (m : ℝ)) := by
    have ht := hcont.continuousAt (x := (1 : ℝ))
    simpa only [ContinuousAt, QAnalogue.qInt_one_left] using ht
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Coefficientwise convergence $\lim_{q \to 1} B_{n,q}(X) = B_n(X)$. -/
theorem tendsto_qBernoulliPoly_coeff (n j : ℕ) :
    Filter.Tendsto (fun q ↦ (qBernoulliPoly q n).coeff j) (nhdsWithin 1 {1}ᶜ)
      (nhds ((Polynomial.bernoulli n).coeff j : ℝ)) := by
  have hS_mem : {q : ℝ | 0 < q ∧ q ≠ 1} ∈ nhdsWithin (1 : ℝ) {1}ᶜ := by
    have hpos : {q : ℝ | 0 < q} ∈ nhds (1 : ℝ) := Ioi_mem_nhds zero_lt_one
    filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with q h1 h2
    exact ⟨h1, h2⟩
  let sumCoeff : ℝ → ℝ := fun q ↦
    ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
      (n.choose k : ℝ) * (k.choose i : ℝ) * betaQNum q k * (q - 1) ^ i *
        (QAnalogue.qInt q (n + i - k + 1) / (n + i - k + 1 : ℝ)) *
        (if n + i - k = j then 1 else 0)
  have htarget_eq :
      ((Polynomial.bernoulli n).coeff j : ℝ) =
        ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
          (n.choose k : ℝ) * (k.choose i : ℝ) * (_root_.bernoulli k : ℝ) * (0 : ℝ) ^ i *
            (((n + i - k + 1 : ℕ) : ℝ) / ((n + i - k + 1 : ℕ) : ℝ)) *
            (if n + i - k = j then 1 else 0) := by
    rw [bernoulli_eq_sum_polynomial]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_range_succ' _ k]
    have h0 : ∑ i ∈ Finset.range k,
        (n.choose k : ℝ) * (k.choose (i + 1) : ℝ) * (_root_.bernoulli k : ℝ) * (0 : ℝ) ^ (i + 1) *
          (((n + (i + 1) - k + 1 : ℕ) : ℝ) / ((n + (i + 1) - k + 1 : ℕ) : ℝ)) *
          (if n + (i + 1) - k = j then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [h0, zero_add]
    have hden : ((n + 0 - k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero]
    by_cases hj : j = n - k
    · rw [ite_eq_left hj, ite_eq_left (show n + 0 - k = j by omega), div_self hden, mul_one]
      push_cast
      rw [mul_one]
    · have hj' : ¬ n + 0 - k = j := fun h ↦ hj (by omega)
      rw [ite_eq_right hj, ite_eq_right hj', Rat.cast_zero, mul_zero]
  have hlim_sum : Filter.Tendsto sumCoeff (nhdsWithin 1 {1}ᶜ)
      (nhds ((Polynomial.bernoulli n).coeff j : ℝ)) := by
    rw [htarget_eq]
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub_lim :
        Filter.Tendsto (fun q : ℝ ↦ (q - 1) ^ i) (nhdsWithin 1 {1}ᶜ) (nhds ((0 : ℝ) ^ i)) := by
      have hcont : Continuous (fun q : ℝ ↦ (q - 1) ^ i) :=
        (continuous_id.sub continuous_const).pow i
      have ht' : Filter.Tendsto (fun q : ℝ ↦ (q - 1) ^ i) (nhds (1 : ℝ)) (nhds ((0 : ℝ) ^ i)) := by
        simpa [ContinuousAt] using hcont.continuousAt (x := (1 : ℝ))
      exact ht'.mono_left nhdsWithin_le_nhds
    have hqInt_lim :
        Filter.Tendsto (fun q : ℝ ↦ QAnalogue.qInt q (n + i - k + 1) / (n + i - k + 1 : ℝ))
          (nhdsWithin 1 {1}ᶜ)
          (nhds (((n + i - k + 1 : ℕ) : ℝ) / ((n + i - k + 1 : ℕ) : ℝ))) := by
      have hcast : ((n + i - k + 1 : ℕ) : ℝ) = (n : ℝ) + (i : ℝ) - (k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hcast]
      exact (hcast ▸ tendsto_qInt_nhdsWithin_one (n + i - k + 1)).div_const
        ((n : ℝ) + (i : ℝ) - (k : ℝ) + 1)
    exact ((((tendsto_const_nhds.mul (tendsto_betaQNum_one k)).mul hsub_lim).mul hqInt_lim).mul
      tendsto_const_nhds)
  refine hlim_sum.congr' ?_
  filter_upwards [hS_mem] with q hq
  rw [qBernoulliPoly_eq_sum hq.1 hq.2 n]
  dsimp only [sumCoeff]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hj : n + i - k = j
  · rw [ite_eq_left hj, ite_eq_left hj.symm, mul_one]
  · have hj' : ¬ j = n + i - k := fun h ↦ hj h.symm
    rw [ite_eq_right hj, ite_eq_right hj', mul_zero]

/-- Pointwise convergence $\lim_{q \to 1} B_{n,q}(x) = B_n(x)$ for all $x \in \mathbb{R}$. -/
theorem tendsto_qBernoulliPoly_eval (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun q ↦ (qBernoulliPoly q n).eval x) (nhdsWithin 1 {1}ᶜ)
      (nhds (bernoulliFun n x)) := by
  have hS_mem : {q : ℝ | 0 < q ∧ q ≠ 1} ∈ nhdsWithin (1 : ℝ) {1}ᶜ := by
    have hpos : {q : ℝ | 0 < q} ∈ nhds (1 : ℝ) := Ioi_mem_nhds zero_lt_one
    filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with q h1 h2
    exact ⟨h1, h2⟩
  have hB_deg : (Polynomial.bernoulli n).natDegree ≤ n := by
    rw [Polynomial.bernoulli]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k _ ↦ ?_
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le n k)
  have hB_eval : bernoulliFun n x =
      ∑ j ∈ Finset.range (n + 1), ((Polynomial.bernoulli n).coeff j : ℝ) * x ^ j := by
    rw [bernoulliFun, Polynomial.eval_map_algebraMap, Polynomial.aeval_eq_sum_range'
      (Nat.lt_succ_of_le hB_deg)]
    simp [Algebra.smul_def, mul_comm]
  have hlim_sum :
      Filter.Tendsto
        (fun q ↦ ∑ j ∈ Finset.range (n + 1), (qBernoulliPoly q n).coeff j * x ^ j)
        (nhdsWithin 1 {1}ᶜ) (nhds (bernoulliFun n x)) := by
    rw [hB_eval]
    exact tendsto_finsetSum _ fun j _ ↦ (tendsto_qBernoulliPoly_coeff n j).mul tendsto_const_nhds
  refine hlim_sum.congr' ?_
  filter_upwards [hS_mem] with q hq
  rw [Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (natDegree_qBernoulliPoly hq.1 hq.2 n).le)]

/-- Derivative-of-Jackson-integral expression for $\beta_{n,q}(x)$ via $B_{n,q}(t)$ ($q > 0$,
$q \ne 1$):
$\beta_{n,q}(x) = \left.\frac{d}{ds}\left(\int_0^s B_{n,q}(t)\,d_q t\right)\right|_{s = [x]_q}$. -/
theorem betaQ_eq_deriv_jacksonIntegralOn_qBernoulliPoly {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    (n : ℕ) (x : ℝ) :
    betaQ q n x =
      deriv (fun s ↦ jacksonIntegralOn q (fun t ↦ (qBernoulliPoly q n).eval t) 0 s)
        (Real.qBracket q x) := by
  have hfun : (fun s ↦ jacksonIntegralOn q (fun t ↦ (qBernoulliPoly q n).eval t) 0 s) =
      fun s ↦ (qBernoulliAntideriv q n).eval s :=
    funext fun s ↦ (qBernoulliAntideriv_eval hq0 hq1 n s).symm
  rw [hfun, deriv_qBernoulliAntideriv_eval_qBracket hq0 hq1 n x]

/-- Derivative-of-Jackson-integral expression for $\beta_{n,q}(x)$ via
$((t - 1) / (q - 1))^n$ ($q > 0$, $q \ne 1$):
$\beta_{n,q}(x) =
\left.\frac{d}{ds}\left(\int_0^s \left(\frac{t - 1}{q - 1}\right)^n\,d_q t\right)\right|_{s = q^x}$.
-/
theorem betaQ_eq_deriv_jacksonIntegralOn_sub_one_div {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    (n : ℕ) (x : ℝ) :
    betaQ q n x =
      deriv (fun s ↦ jacksonIntegralOn q (fun t ↦ ((t - 1) / (q - 1)) ^ n) 0 s) (q ^ x) := by
  let P : ℝ[X] := (Polynomial.C (q - 1)⁻¹ * (Polynomial.X - 1)) ^ n
  let Q : ℝ[X] := polyQAntideriv q P
  have hP_eval : ∀ t : ℝ, ((t - 1) / (q - 1)) ^ n = P.eval t := fun t ↦ by
    simp [P, div_eq_inv_mul]
  have hfun : (fun s ↦ jacksonIntegralOn q (fun t ↦ ((t - 1) / (q - 1)) ^ n) 0 s) =
      fun s ↦ Q.eval s := funext fun s ↦ by
    simp_rw [hP_eval]
    exact jacksonIntegralOn_poly_zero_left hq0 hq1 P s
  rw [hfun, Polynomial.deriv]
  have hQ_deriv : Q.derivative =
      (q - 1)⁻¹ ^ n •
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
            ((k + 1 : ℝ) / QAnalogue.qInt q (k + 1))) * Polynomial.X ^ k := by
    have hP_exp : P = (Polynomial.C (q - 1)⁻¹) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ)) * Polynomial.X ^ k := by
      dsimp only [P]
      rw [mul_pow]
      congr 1
      have hp := add_pow (Polynomial.X : ℝ[X]) (-1 : ℝ[X]) n
      rw [show (Polynomial.X : ℝ[X]) + (-1 : ℝ[X]) = Polynomial.X - 1 by ring] at hp
      rw [hp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
        Polynomial.C_mul]
      ring
    have hQ_exp : Q = (q - 1)⁻¹ ^ n •
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) / QAnalogue.qInt q (k + 1)) *
            Polynomial.X ^ (k + 1) := by
      dsimp only [Q]
      rw [hP_exp, ← Polynomial.C_pow, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, polyQAntideriv_X_pow,
        Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, ← div_eq_mul_inv]
    rw [hQ_exp, Polynomial.derivative_smul, Polynomial.derivative_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
      ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    rw [Nat.cast_add, Nat.cast_one, mul_div_assoc', div_mul_eq_mul_div, mul_assoc]
  rw [hQ_deriv, betaQ_def]
  simp only [Polynomial.eval_smul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrpow : (q ^ x) ^ k = q ^ ((k : ℝ) * x) := by
    rw [mul_comm (k : ℝ) x, Real.rpow_mul hq0.le, Real.rpow_natCast]
  rw [hrpow]

end Theorem2AndRemark

end Papers.arxiv_2507_20384
