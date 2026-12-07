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

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bilateral Jackson $q$-Integral, Polynomial $q$-Calculus, and $q$-Polynomial Identities

This module develops the $q$-calculus foundations needed for the polynomial approach to Carlitz's
$q$-Bernoulli numbers and polynomials over $\mathbb{R}$:

1. **Bilateral Jackson $q$-integral `jacksonIntegralOn`**: extends `QCalculus.jacksonIntegral` from
   $0 < q < 1$ to arbitrary $q > 0$ ($q \ne 1$) via the Kac--Cheung inversion identity
   $\int_0^b f(t)\,d_q t = q \int_0^{b/q} f(t)\,d_{q^{-1}} t$ for $q > 1$, together with interval
   additivity, symmetry, scalar and additive linearity, and the explicit $q > 1$ series formula.
2. **Fundamental Theorem of $q$-Calculus**: proves both
   $\int_a^b D_q F(t)\,d_q t = F(b) - F(a)$ (under differentiability or continuity at $0$ with
   summability) and $D_q\bigl(\int_a^x f(t)\,d_q t\bigr) = f(x)$ for $x \ne 0$.
3. **Polynomial $q$-derivative and $q$-antiderivative**: defines the $\mathbb{R}$-linear operators
   `polyQDeriv` and `polyQAntideriv` on $\mathbb{R}[X]$, establishes coefficient, degree,
   specialization ($q = 1$), evaluation, and uniqueness identities, and evaluates the Jackson
   integral of any polynomial on $[a, b]$.
4. **$q$-polynomial identity principles**: proves injectivity of $N \mapsto q^N$ (for $q > 0$,
   $q \ne 1$) and $N \mapsto [N]_q$ (for $q > 0$), linear independence of $(q^{k X})_{k \le n}$ on
   $\mathbb{N}_{> 0}$, and identity principles for polynomials evaluated at $[N]_q$ and real
   $q$-polynomials.
5. **Literal $q > 1$ source definition**: defines `paperJacksonIntegralOn` matching the $n = 0$
   series in the source manuscript and documents the resulting shift by $q$ relative to
   `jacksonIntegralOn`.

## Main declarations

* `Papers.arxiv_2507_20384.jacksonIntegralOn`, `jacksonIntegralOn_of_one_lt`,
  `jacksonIntegralOn_self`, `jacksonIntegralOn_symm`, `jacksonIntegralOn_add_adjacent`,
  `jacksonIntegralOn_zero_left`, `jacksonIntegralOn_one_left`, `jacksonIntegralOn_const_mul`,
  `jacksonIntegralOn_add`, `jacksonIntegralOn_sub`.
* `jacksonIntegralOn_qDeriv`, `jacksonIntegralOn_qDeriv_of_differentiableAt_zero`,
  `jacksonIntegralOn_qDeriv_of_continuousAt_zero`, `qDeriv_jacksonIntegralOn`.
* `polyQDeriv`, `polyQAntideriv`, `eval_polyQDeriv`, `polyQDeriv_one_left`,
  `polyQDeriv_polyQAntideriv`, `eq_polyQAntideriv_of_polyQDeriv`, `jacksonIntegralOn_poly_eq`.
* `eq_zero_of_forall_natCast_exp_sum_eq_zero`, `qInt_strictMono_or_strictAnti`,
  `eq_of_forall_natCast_qBracket_eval_eq`, `qExp_eval_eq_of_forall_natCast`.
* `paperJacksonIntegralOn`, `paperJacksonIntegralOn_eq_jacksonIntegralOn_mul`,
  `paperJacksonIntegralOn_const_one_counterexample`, `paperJacksonIntegralOn_prop1_counterexample`.

## Source correspondence

* `A-new-apprach-Carlitz-q-Bernoulli.tex`:
  - Section 1 ($q$-derivative, Jackson $q$-integral, fundamental theorem of $q$-calculus):
    `jacksonIntegralOn`, `jacksonIntegralOn_of_one_lt`, `jacksonIntegralOn_qDeriv`,
    `qDeriv_jacksonIntegralOn`.
  - Section 1 ($q$-polynomials and uniqueness on infinite subsets):
    `eq_zero_of_forall_natCast_exp_sum_eq_zero`, `qInt_strictMono_or_strictAnti`,
    `eq_of_forall_natCast_qBracket_eval_eq`, `qExp_eval_eq_of_forall_natCast`.
  - Section 2 (Proposition 2.1, Eq. (2.1), polynomial $q$-derivative and $q$-antiderivative):
    `polyQDeriv`, `polyQAntideriv`, `eval_polyQDeriv`, `polyQDeriv_polyQAntideriv`,
    `eq_polyQAntideriv_of_polyQDeriv`, `jacksonIntegralOn_poly_eq`.
-/

public section

namespace Papers.arxiv_2507_20384

open scoped Polynomial

/-! ### Bilateral Jackson $q$-integral on $[a, b]$ -/

section JacksonIntegralOn

/-- The bilateral Jackson $q$-integral $\int_a^b f(t)\,d_q t$ for $q \in \mathbb{R}$ and
$a, b \in \mathbb{R}$, defined via `QCalculus.jacksonIntegral` directly for $q < 1$ and via
the Kac--Cheung $q^{-1}$-inversion $q \int_0^{x/q} f(t)\,d_{q^{-1}} t$ for $q \ge 1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def jacksonIntegralOn (q : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if q < 1 then
    QCalculus.jacksonIntegral q f b - QCalculus.jacksonIntegral q f a
  else
    q * QCalculus.jacksonIntegral q⁻¹ f (b / q) - q * QCalculus.jacksonIntegral q⁻¹ f (a / q)

/-- Unfolding of `jacksonIntegralOn`. -/
theorem jacksonIntegralOn_def (q : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    jacksonIntegralOn q f a b =
      if q < 1 then
        QCalculus.jacksonIntegral q f b - QCalculus.jacksonIntegral q f a
      else
        q * QCalculus.jacksonIntegral q⁻¹ f (b / q) -
          q * QCalculus.jacksonIntegral q⁻¹ f (a / q) :=
  rfl

/-- Explicit `q < 1` form of `jacksonIntegralOn`. -/
theorem jacksonIntegralOn_of_lt_one {q : ℝ} (hq : q < 1) (f : ℝ → ℝ) (a b : ℝ) :
    jacksonIntegralOn q f a b =
      QCalculus.jacksonIntegral q f b - QCalculus.jacksonIntegral q f a := by
  simp [jacksonIntegralOn_def, hq]

/-- Explicit `1 ≤ q` form of `jacksonIntegralOn`. -/
theorem jacksonIntegralOn_of_one_le {q : ℝ} (hq : 1 ≤ q) (f : ℝ → ℝ) (a b : ℝ) :
    jacksonIntegralOn q f a b =
      q * QCalculus.jacksonIntegral q⁻¹ f (b / q) -
        q * QCalculus.jacksonIntegral q⁻¹ f (a / q) := by
  simp [jacksonIntegralOn_def, not_lt.mpr hq]

private lemma mul_jacksonIntegral_inv_div_eq {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ) (x : ℝ) :
    q * QCalculus.jacksonIntegral q⁻¹ f (x / q) =
      (q - 1) * x * ∑' n : ℕ, q ^ (-(n + 1 : ℤ)) * f (x * q ^ (-(n + 1 : ℤ))) := by
  have hq0 : q ≠ 0 := hq.ne'
  rw [QCalculus.jacksonIntegral_def, ← mul_assoc, ← mul_assoc,
    show q * (1 - q⁻¹) * (x / q) = ((q - 1) * x) * q⁻¹ by field_simp [hq0],
    mul_assoc ((q - 1) * x) q⁻¹, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hpow : q⁻¹ * (q⁻¹) ^ n = q ^ (-(n + 1 : ℤ)) := by
    rw [← pow_succ', inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_add, Nat.cast_one]
  have harg : (x / q) * (q⁻¹) ^ n = x * q ^ (-(n + 1 : ℤ)) := by
    rw [div_eq_mul_inv, mul_assoc, hpow]
  rw [← mul_assoc, hpow, harg]

/-- Kac--Cheung series representation of `jacksonIntegralOn` for $q > 1$ (starting at $n = 1$,
written as $q^{-(n + 1)}$ over $n \in \mathbb{N}$). -/
theorem jacksonIntegralOn_of_one_lt {q : ℝ} (hq : 1 < q) (f : ℝ → ℝ) (a b : ℝ) :
    jacksonIntegralOn q f a b =
      (q - 1) * b * (∑' n : ℕ, q ^ (-(n + 1 : ℤ)) * f (b * q ^ (-(n + 1 : ℤ)))) -
        (q - 1) * a * (∑' n : ℕ, q ^ (-(n + 1 : ℤ)) * f (a * q ^ (-(n + 1 : ℤ)))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [jacksonIntegralOn_of_one_le hq.le, mul_jacksonIntegral_inv_div_eq hq0 f b,
    mul_jacksonIntegral_inv_div_eq hq0 f a]

/-- Vanishing of `jacksonIntegralOn` on a degenerate interval `[a, a]`. -/
@[simp, grind =]
theorem jacksonIntegralOn_self (q : ℝ) (f : ℝ → ℝ) (a : ℝ) :
    jacksonIntegralOn q f a a = 0 := by
  rw [jacksonIntegralOn_def]
  split_ifs <;> simp

/-- Antisymmetry of `jacksonIntegralOn` under swapping endpoints. -/
theorem jacksonIntegralOn_symm (q : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    jacksonIntegralOn q f b a = -jacksonIntegralOn q f a b := by
  rw [jacksonIntegralOn_def, jacksonIntegralOn_def]
  split_ifs <;> ring

/-- Interval additivity $\int_a^b f(t)\,d_q t + \int_b^c f(t)\,d_q t = \int_a^c f(t)\,d_q t$. -/
theorem jacksonIntegralOn_add_adjacent (q : ℝ) (f : ℝ → ℝ) (a b c : ℝ) :
    jacksonIntegralOn q f a b + jacksonIntegralOn q f b c = jacksonIntegralOn q f a c := by
  rw [jacksonIntegralOn_def, jacksonIntegralOn_def, jacksonIntegralOn_def]
  split_ifs <;> ring

/-- Evaluation of `jacksonIntegralOn` with left endpoint `0`. -/
theorem jacksonIntegralOn_zero_left (q : ℝ) (f : ℝ → ℝ) (b : ℝ) :
    jacksonIntegralOn q f 0 b =
      if q < 1 then QCalculus.jacksonIntegral q f b
      else q * QCalculus.jacksonIntegral q⁻¹ f (b / q) := by
  rw [jacksonIntegralOn_def]
  split_ifs with hq
  · simp [QCalculus.jacksonIntegral_zero_right]
  · simp [zero_div, QCalculus.jacksonIntegral_zero_right]

/-- Evaluation of `jacksonIntegralOn` with left endpoint `0` for `q < 1`. -/
theorem jacksonIntegralOn_zero_left_of_lt_one {q : ℝ} (hq : q < 1) (f : ℝ → ℝ) (b : ℝ) :
    jacksonIntegralOn q f 0 b = QCalculus.jacksonIntegral q f b := by
  simp [jacksonIntegralOn_zero_left, hq]

/-- Evaluation of `jacksonIntegralOn` with left endpoint `0` for `1 ≤ q`. -/
theorem jacksonIntegralOn_zero_left_of_one_le {q : ℝ} (hq : 1 ≤ q) (f : ℝ → ℝ) (b : ℝ) :
    jacksonIntegralOn q f 0 b = q * QCalculus.jacksonIntegral q⁻¹ f (b / q) := by
  simp [jacksonIntegralOn_zero_left, not_lt.mpr hq]

/-- Evaluation of `jacksonIntegralOn` with right endpoint `0`. -/
theorem jacksonIntegralOn_zero_right (q : ℝ) (f : ℝ → ℝ) (a : ℝ) :
    jacksonIntegralOn q f a 0 = -jacksonIntegralOn q f 0 a :=
  jacksonIntegralOn_symm q f 0 a

/-- Specialization of `jacksonIntegralOn` at `q = 1`. -/
@[simp, grind =]
theorem jacksonIntegralOn_one_left (f : ℝ → ℝ) (a b : ℝ) :
    jacksonIntegralOn 1 f a b = 0 := by
  simp [jacksonIntegralOn_def]

private lemma jacksonIntegral_const_mul (q c : ℝ) (f : ℝ → ℝ) (a : ℝ) :
    QCalculus.jacksonIntegral q (fun t ↦ c * f t) a = c * QCalculus.jacksonIntegral q f a := by
  rw [QCalculus.jacksonIntegral_def, QCalculus.jacksonIntegral_def]
  have hsum :
      ∑' n : ℕ, q ^ n * (c * f (a * q ^ n)) = c * ∑' n : ℕ, q ^ n * f (a * q ^ n) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    ring
  rw [hsum]
  ring

/-- Left scalar linearity of `jacksonIntegralOn` (unconditional over $\mathbb{R}$). -/
theorem jacksonIntegralOn_const_mul (q c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    jacksonIntegralOn q (fun t ↦ c * f t) a b = c * jacksonIntegralOn q f a b := by
  rw [jacksonIntegralOn_def, jacksonIntegralOn_def]
  split_ifs
  · rw [jacksonIntegral_const_mul, jacksonIntegral_const_mul]
    ring
  · rw [jacksonIntegral_const_mul, jacksonIntegral_const_mul]
    ring

/-- Right scalar linearity of `jacksonIntegralOn` (unconditional over $\mathbb{R}$). -/
theorem jacksonIntegralOn_mul_const (q c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    jacksonIntegralOn q (fun t ↦ f t * c) a b = jacksonIntegralOn q f a b * c := by
  simp only [mul_comm _ c]
  exact jacksonIntegralOn_const_mul q c f a b

/-- Negation rule for `jacksonIntegralOn`. -/
theorem jacksonIntegralOn_neg (q : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    jacksonIntegralOn q (fun t ↦ -f t) a b = -jacksonIntegralOn q f a b := by
  simpa using jacksonIntegralOn_const_mul q (-1) f a b

private lemma summable_inv_div_iff {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ) (x : ℝ) :
    Summable (fun n : ℕ ↦ (q⁻¹) ^ n * f ((x / q) * (q⁻¹) ^ n)) ↔
      Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * f (x * q ^ (-(n + 1 : ℤ))) := by
  have hq0 : q ≠ 0 := hq.ne'
  rw [← summable_mul_left_iff (inv_ne_zero hq0)]
  refine summable_congr fun n ↦ ?_
  have hpow : q⁻¹ * (q⁻¹) ^ n = q ^ (-(n + 1 : ℤ)) := by
    rw [← pow_succ', inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, hpow, div_eq_mul_inv, mul_assoc x q⁻¹, hpow]

private lemma jacksonIntegral_add {q : ℝ} {f g : ℝ → ℝ} {a : ℝ}
    (hf : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hg : Summable fun n : ℕ ↦ q ^ n * g (a * q ^ n)) :
    QCalculus.jacksonIntegral q (fun t ↦ f t + g t) a =
      QCalculus.jacksonIntegral q f a + QCalculus.jacksonIntegral q g a := by
  rw [QCalculus.jacksonIntegral_def, QCalculus.jacksonIntegral_def, QCalculus.jacksonIntegral_def]
  have hsum :
      ∑' n : ℕ, q ^ n * (f (a * q ^ n) + g (a * q ^ n)) =
        (∑' n : ℕ, q ^ n * f (a * q ^ n)) + ∑' n : ℕ, q ^ n * g (a * q ^ n) := by
    rw [← hf.tsum_add hg]
    exact tsum_congr fun n ↦ mul_add (q ^ n) (f (a * q ^ n)) (g (a * q ^ n))
  rw [hsum]
  ring

private lemma jacksonIntegral_sub {q : ℝ} {f g : ℝ → ℝ} {a : ℝ}
    (hf : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hg : Summable fun n : ℕ ↦ q ^ n * g (a * q ^ n)) :
    QCalculus.jacksonIntegral q (fun t ↦ f t - g t) a =
      QCalculus.jacksonIntegral q f a - QCalculus.jacksonIntegral q g a := by
  rw [QCalculus.jacksonIntegral_def, QCalculus.jacksonIntegral_def, QCalculus.jacksonIntegral_def]
  have hsum :
      ∑' n : ℕ, q ^ n * (f (a * q ^ n) - g (a * q ^ n)) =
        (∑' n : ℕ, q ^ n * f (a * q ^ n)) - ∑' n : ℕ, q ^ n * g (a * q ^ n) := by
    rw [← hf.tsum_sub hg]
    exact tsum_congr fun n ↦ mul_sub (q ^ n) (f (a * q ^ n)) (g (a * q ^ n))
  rw [hsum]
  ring

/-- Additivity of `jacksonIntegralOn` under convergence at both endpoints. -/
theorem jacksonIntegralOn_add {q : ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hfa : q < 1 → Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hfb : q < 1 → Summable fun n : ℕ ↦ q ^ n * f (b * q ^ n))
    (hga : q < 1 → Summable fun n : ℕ ↦ q ^ n * g (a * q ^ n))
    (hgb : q < 1 → Summable fun n : ℕ ↦ q ^ n * g (b * q ^ n))
    (hfa' : 1 < q → Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * f (a * q ^ (-(n + 1 : ℤ))))
    (hfb' : 1 < q → Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * f (b * q ^ (-(n + 1 : ℤ))))
    (hga' : 1 < q → Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * g (a * q ^ (-(n + 1 : ℤ))))
    (hgb' : 1 < q → Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * g (b * q ^ (-(n + 1 : ℤ)))) :
    jacksonIntegralOn q (fun t ↦ f t + g t) a b =
      jacksonIntegralOn q f a b + jacksonIntegralOn q g a b := by
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · rw [jacksonIntegralOn_of_lt_one hlt, jacksonIntegralOn_of_lt_one hlt,
      jacksonIntegralOn_of_lt_one hlt, jacksonIntegral_add (hfb hlt) (hgb hlt),
      jacksonIntegral_add (hfa hlt) (hga hlt)]
    ring
  · simp
  · have hq0 : 0 < q := zero_lt_one.trans hgt
    have hfa'' : Summable fun n : ℕ ↦ (q⁻¹) ^ n * f ((a / q) * (q⁻¹) ^ n) :=
      (summable_inv_div_iff hq0 f a).mpr (hfa' hgt)
    have hfb'' : Summable fun n : ℕ ↦ (q⁻¹) ^ n * f ((b / q) * (q⁻¹) ^ n) :=
      (summable_inv_div_iff hq0 f b).mpr (hfb' hgt)
    have hga'' : Summable fun n : ℕ ↦ (q⁻¹) ^ n * g ((a / q) * (q⁻¹) ^ n) :=
      (summable_inv_div_iff hq0 g a).mpr (hga' hgt)
    have hgb'' : Summable fun n : ℕ ↦ (q⁻¹) ^ n * g ((b / q) * (q⁻¹) ^ n) :=
      (summable_inv_div_iff hq0 g b).mpr (hgb' hgt)
    rw [jacksonIntegralOn_of_one_le hgt.le, jacksonIntegralOn_of_one_le hgt.le,
      jacksonIntegralOn_of_one_le hgt.le, jacksonIntegral_add hfb'' hgb'',
      jacksonIntegral_add hfa'' hga'']
    ring

/-- Subtractivity of `jacksonIntegralOn` under convergence at both endpoints. -/
theorem jacksonIntegralOn_sub {q : ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hfa : q < 1 → Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hfb : q < 1 → Summable fun n : ℕ ↦ q ^ n * f (b * q ^ n))
    (hga : q < 1 → Summable fun n : ℕ ↦ q ^ n * g (a * q ^ n))
    (hgb : q < 1 → Summable fun n : ℕ ↦ q ^ n * g (b * q ^ n))
    (hfa' : 1 < q → Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * f (a * q ^ (-(n + 1 : ℤ))))
    (hfb' : 1 < q → Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * f (b * q ^ (-(n + 1 : ℤ))))
    (hga' : 1 < q → Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * g (a * q ^ (-(n + 1 : ℤ))))
    (hgb' : 1 < q → Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * g (b * q ^ (-(n + 1 : ℤ)))) :
    jacksonIntegralOn q (fun t ↦ f t - g t) a b =
      jacksonIntegralOn q f a b - jacksonIntegralOn q g a b := by
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · rw [jacksonIntegralOn_of_lt_one hlt, jacksonIntegralOn_of_lt_one hlt,
      jacksonIntegralOn_of_lt_one hlt, jacksonIntegral_sub (hfb hlt) (hgb hlt),
      jacksonIntegral_sub (hfa hlt) (hga hlt)]
    ring
  · simp
  · have hq0 : 0 < q := zero_lt_one.trans hgt
    have hfa'' : Summable fun n : ℕ ↦ (q⁻¹) ^ n * f ((a / q) * (q⁻¹) ^ n) :=
      (summable_inv_div_iff hq0 f a).mpr (hfa' hgt)
    have hfb'' : Summable fun n : ℕ ↦ (q⁻¹) ^ n * f ((b / q) * (q⁻¹) ^ n) :=
      (summable_inv_div_iff hq0 f b).mpr (hfb' hgt)
    have hga'' : Summable fun n : ℕ ↦ (q⁻¹) ^ n * g ((a / q) * (q⁻¹) ^ n) :=
      (summable_inv_div_iff hq0 g a).mpr (hga' hgt)
    have hgb'' : Summable fun n : ℕ ↦ (q⁻¹) ^ n * g ((b / q) * (q⁻¹) ^ n) :=
      (summable_inv_div_iff hq0 g b).mpr (hgb' hgt)
    rw [jacksonIntegralOn_of_one_le hgt.le, jacksonIntegralOn_of_one_le hgt.le,
      jacksonIntegralOn_of_one_le hgt.le, jacksonIntegral_sub hfb'' hgb'',
      jacksonIntegral_sub hfa'' hga'']
    ring

/-- Automatic Jackson summability for functions continuous at `0` when `0 ≤ q < 1`. -/
theorem summable_pow_mul_of_continuousAt_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {f : ℝ → ℝ} (hf : ContinuousAt f 0) (a : ℝ) :
    Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have harg : Filter.Tendsto (fun n : ℕ ↦ a * q ^ n) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm)
  have hbdd : ∀ᶠ n : ℕ in Filter.atTop, ‖f (a * q ^ n)‖ ≤ ‖f 0‖ + 1 := by
    filter_upwards [(hf.tendsto.comp harg).eventually (Metric.ball_mem_nhds (f 0) one_pos)]
      with n hn
    change dist (f (a * q ^ n)) (f 0) < 1 at hn
    rw [dist_eq_norm] at hn
    linarith [norm_le_norm_sub_add (f (a * q ^ n)) (f 0)]
  refine Summable.of_norm_bounded_eventually (g := fun n ↦ (‖f 0‖ + 1) * ‖q‖ ^ n)
    ((summable_geometric_of_lt_one (norm_nonneg q) hnorm).mul_left (‖f 0‖ + 1)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hbdd] with n hn
  rw [norm_mul, norm_pow, mul_comm (‖f 0‖ + 1)]
  exact mul_le_mul_of_nonneg_left hn (pow_nonneg (norm_nonneg q) n)

/-- Automatic Jackson summability for functions continuous at `0` when `1 < q`. -/
theorem summable_zpow_neg_succ_mul_of_continuousAt_zero {q : ℝ} (hq : 1 < q)
    {f : ℝ → ℝ} (hf : ContinuousAt f 0) (a : ℝ) :
    Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * f (a * q ^ (-(n + 1 : ℤ))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [← summable_inv_div_iff hq0]
  exact summable_pow_mul_of_continuousAt_zero (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq)
    hf (a / q)

/-- Additivity of `jacksonIntegralOn` for functions continuous at `0` with `0 ≤ q`. -/
theorem jacksonIntegralOn_add_of_continuousAt_zero {q : ℝ} (hq : 0 ≤ q)
    {f g : ℝ → ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (a b : ℝ) :
    jacksonIntegralOn q (fun t ↦ f t + g t) a b =
      jacksonIntegralOn q f a b + jacksonIntegralOn q g a b :=
  jacksonIntegralOn_add
    (fun h ↦ summable_pow_mul_of_continuousAt_zero hq h hf a)
    (fun h ↦ summable_pow_mul_of_continuousAt_zero hq h hf b)
    (fun h ↦ summable_pow_mul_of_continuousAt_zero hq h hg a)
    (fun h ↦ summable_pow_mul_of_continuousAt_zero hq h hg b)
    (fun h ↦ summable_zpow_neg_succ_mul_of_continuousAt_zero h hf a)
    (fun h ↦ summable_zpow_neg_succ_mul_of_continuousAt_zero h hf b)
    (fun h ↦ summable_zpow_neg_succ_mul_of_continuousAt_zero h hg a)
    (fun h ↦ summable_zpow_neg_succ_mul_of_continuousAt_zero h hg b)

/-- Subtractivity of `jacksonIntegralOn` for functions continuous at `0` with `0 ≤ q`. -/
theorem jacksonIntegralOn_sub_of_continuousAt_zero {q : ℝ} (hq : 0 ≤ q)
    {f g : ℝ → ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (a b : ℝ) :
    jacksonIntegralOn q (fun t ↦ f t - g t) a b =
      jacksonIntegralOn q f a b - jacksonIntegralOn q g a b :=
  jacksonIntegralOn_sub
    (fun h ↦ summable_pow_mul_of_continuousAt_zero hq h hf a)
    (fun h ↦ summable_pow_mul_of_continuousAt_zero hq h hf b)
    (fun h ↦ summable_pow_mul_of_continuousAt_zero hq h hg a)
    (fun h ↦ summable_pow_mul_of_continuousAt_zero hq h hg b)
    (fun h ↦ summable_zpow_neg_succ_mul_of_continuousAt_zero h hf a)
    (fun h ↦ summable_zpow_neg_succ_mul_of_continuousAt_zero h hf b)
    (fun h ↦ summable_zpow_neg_succ_mul_of_continuousAt_zero h hg a)
    (fun h ↦ summable_zpow_neg_succ_mul_of_continuousAt_zero h hg b)

end JacksonIntegralOn

/-! ### Fundamental Theorem of $q$-Calculus for `jacksonIntegralOn` -/

section FTC

private lemma mul_jacksonIntegral_inv_qDeriv {q : ℝ} (hq : 0 < q) (F : ℝ → ℝ) (b : ℝ) :
    q * QCalculus.jacksonIntegral q⁻¹ (QCalculus.qDeriv q F) (b / q) =
      QCalculus.jacksonIntegral q⁻¹ (QCalculus.qDeriv q⁻¹ F) b := by
  by_cases hb : b = 0
  · subst hb
    simp [zero_div, QCalculus.jacksonIntegral_zero_right]
  · have hq0 : q ≠ 0 := hq.ne'
    rw [QCalculus.jacksonIntegral_def, QCalculus.jacksonIntegral_def, ← mul_assoc, ← mul_assoc,
      show q * (1 - q⁻¹) * (b / q) = (1 - q⁻¹) * b by field_simp [hq0]]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have hxn : b * (q⁻¹) ^ n ≠ 0 := mul_ne_zero hb (pow_ne_zero n (inv_ne_zero hq0))
    have hdiv : (b / q) * (q⁻¹) ^ n = (b * (q⁻¹) ^ n) / q := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [hdiv, ← QCalculus.qDerivInv_eq_qDeriv_div q F hxn hq0, QCalculus.qDerivInv_def]

private lemma summable_inv_qDeriv_of_summable_zpow {q : ℝ} (hq : 1 < q) {F : ℝ → ℝ} {b : ℝ}
    (hb : b ≠ 0)
    (hs : Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * QCalculus.qDeriv q F (b * q ^ (-(n + 1 : ℤ)))) :
    Summable fun n : ℕ ↦ (q⁻¹) ^ n * QCalculus.qDeriv q⁻¹ F (b * (q⁻¹) ^ n) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  refine (hs.mul_left q).congr fun n ↦ ?_
  have hxn : b * (q⁻¹) ^ n ≠ 0 := mul_ne_zero hb (pow_ne_zero n (inv_ne_zero hq0))
  have hpow : q * q ^ (-(n + 1 : ℤ)) = (q⁻¹) ^ n := by
    have h1 : q ^ (-(n + 1 : ℤ)) = q⁻¹ * (q⁻¹) ^ n := by
      rw [← pow_succ', inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_add, Nat.cast_one]
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
  have harg : b * q ^ (-(n + 1 : ℤ)) = (b * (q⁻¹) ^ n) / q := by
    have h1 : q ^ (-(n + 1 : ℤ)) = (q⁻¹) ^ n * q⁻¹ := by
      rw [← pow_succ, inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_add, Nat.cast_one]
    rw [h1, ← mul_assoc, ← div_eq_mul_inv]
  rw [← mul_assoc, hpow, harg, ← QCalculus.qDerivInv_eq_qDeriv_div q F hxn hq0,
    QCalculus.qDerivInv_def]

/-- Fundamental Theorem of $q$-Calculus for `jacksonIntegralOn` when `F` is continuous at `0` and
the Jackson series of $D_q F$ converges at both endpoints. -/
theorem jacksonIntegralOn_qDeriv_of_continuousAt_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {F : ℝ → ℝ} (hF : ContinuousAt F 0) (a b : ℝ)
    (ha_lt : q < 1 → Summable fun n : ℕ ↦ q ^ n * QCalculus.qDeriv q F (a * q ^ n))
    (hb_lt : q < 1 → Summable fun n : ℕ ↦ q ^ n * QCalculus.qDeriv q F (b * q ^ n))
    (ha_gt : 1 < q →
      Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * QCalculus.qDeriv q F (a * q ^ (-(n + 1 : ℤ))))
    (hb_gt : 1 < q →
      Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * QCalculus.qDeriv q F (b * q ^ (-(n + 1 : ℤ)))) :
    jacksonIntegralOn q (QCalculus.qDeriv q F) a b = F b - F a := by
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    rw [jacksonIntegralOn_of_lt_one hlt,
      QCalculus.jacksonIntegral_qDeriv_of_continuousAt_zero hnorm hF (hb_lt hlt),
      QCalculus.jacksonIntegral_qDeriv_of_continuousAt_zero hnorm hF (ha_lt hlt)]
    ring
  · have hnorm : ‖q⁻¹‖ < 1 := by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hq0.le)]
      exact inv_lt_one_of_one_lt₀ hgt
    have heval : ∀ x : ℝ,
        (1 < q →
          Summable fun n : ℕ ↦
            q ^ (-(n + 1 : ℤ)) * QCalculus.qDeriv q F (x * q ^ (-(n + 1 : ℤ)))) →
        q * QCalculus.jacksonIntegral q⁻¹ (QCalculus.qDeriv q F) (x / q) = F x - F 0 := by
      intro x hx
      rw [mul_jacksonIntegral_inv_qDeriv hq0]
      by_cases hx0 : x = 0
      · subst hx0; simp [QCalculus.jacksonIntegral_zero_right]
      · exact QCalculus.jacksonIntegral_qDeriv_of_continuousAt_zero hnorm hF
          (summable_inv_qDeriv_of_summable_zpow hgt hx0 (hx hgt))
    rw [jacksonIntegralOn_of_one_le hgt.le, heval b hb_gt, heval a ha_gt]
    ring

/-- Fundamental Theorem of $q$-Calculus for `jacksonIntegralOn` when `F` is differentiable at
`0`. -/
theorem jacksonIntegralOn_qDeriv_of_differentiableAt_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F 0) (a b : ℝ) :
    jacksonIntegralOn q (QCalculus.qDeriv q F) a b = F b - F a := by
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    rw [jacksonIntegralOn_of_lt_one hlt,
      QCalculus.jacksonIntegral_qDeriv_of_differentiableAt_zero hnorm hF b,
      QCalculus.jacksonIntegral_qDeriv_of_differentiableAt_zero hnorm hF a]
    ring
  · have hnorm : ‖q⁻¹‖ < 1 := by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hq0.le)]
      exact inv_lt_one_of_one_lt₀ hgt
    rw [jacksonIntegralOn_of_one_le hgt.le,
      mul_jacksonIntegral_inv_qDeriv hq0 F b, mul_jacksonIntegral_inv_qDeriv hq0 F a,
      QCalculus.jacksonIntegral_qDeriv_of_differentiableAt_zero hnorm hF b,
      QCalculus.jacksonIntegral_qDeriv_of_differentiableAt_zero hnorm hF a]
    ring

/-- Fundamental Theorem of $q$-Calculus for `jacksonIntegralOn` under differentiability at `0`. -/
theorem jacksonIntegralOn_qDeriv {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F 0) (a b : ℝ) :
    jacksonIntegralOn q (QCalculus.qDeriv q F) a b = F b - F a :=
  jacksonIntegralOn_qDeriv_of_differentiableAt_zero hq0 hq1 hF a b

/-- Differentiation of `jacksonIntegralOn` with respect to the upper endpoint for $q < 1$. -/
theorem qDeriv_jacksonIntegralOn_of_lt_one {q : ℝ} (hq1 : q < 1) (f : ℝ → ℝ) (a : ℝ)
    {x : ℝ} (hx : x ≠ 0) (hs : Summable fun n : ℕ ↦ q ^ n * f (x * q ^ n)) :
    QCalculus.qDeriv q (jacksonIntegralOn q f a) x = f x := by
  have hfun : jacksonIntegralOn q f a = fun t ↦
      QCalculus.jacksonIntegral q f t - QCalculus.jacksonIntegral q f a :=
    funext fun t ↦ jacksonIntegralOn_of_lt_one hq1 f a t
  rw [hfun, QCalculus.qDeriv_sub q _ _ hx, QCalculus.qDeriv_const, sub_zero]
  exact QCalculus.qDeriv_jacksonIntegral hq1.ne f hx hs

/-- Differentiation of `jacksonIntegralOn` with respect to the upper endpoint for $1 < q$. -/
theorem qDeriv_jacksonIntegralOn_of_one_lt {q : ℝ} (hq1 : 1 < q) (f : ℝ → ℝ) (a : ℝ)
    {x : ℝ} (hx : x ≠ 0)
    (hs : Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * f (x * q ^ (-(n + 1 : ℤ)))) :
    QCalculus.qDeriv q (jacksonIntegralOn q f a) x = f x := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hfun : jacksonIntegralOn q f a = fun t ↦
      q * QCalculus.jacksonIntegral q⁻¹ f (t / q) -
        q * QCalculus.jacksonIntegral q⁻¹ f (a / q) :=
    funext fun t ↦ jacksonIntegralOn_of_one_le hq1.le f a t
  rw [hfun, QCalculus.qDeriv_sub q _ _ hx, QCalculus.qDeriv_const, sub_zero,
    QCalculus.qDeriv_const_mul q q _ hx]
  have hstep :
      q * QCalculus.qDeriv q (fun t ↦ QCalculus.jacksonIntegral q⁻¹ f (t / q)) x =
        QCalculus.qDeriv q⁻¹ (QCalculus.jacksonIntegral q⁻¹ f) x := by
    rw [QCalculus.qDeriv_of_ne_zero hx, QCalculus.qDeriv_of_ne_zero hx,
      mul_div_cancel_left₀ x hq0, inv_mul_eq_div]
    field_simp [sub_ne_zero.mpr hq1.ne, sub_ne_zero.mpr (inv_ne_one.mpr hq1.ne').symm]
    ring
  rw [hstep]
  refine QCalculus.qDeriv_jacksonIntegral (inv_ne_one.mpr hq1.ne') f hx ?_
  rw [← summable_nat_add_iff 1]
  refine hs.congr fun n ↦ ?_
  have hpow : q ^ (-(n + 1 : ℤ)) = (q⁻¹) ^ (n + 1) := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_add, Nat.cast_one]
  rw [hpow]

/-- Differentiation of `jacksonIntegralOn` with respect to the upper endpoint for $q \ne 1$ and
$x \ne 0$. -/
theorem qDeriv_jacksonIntegralOn {q : ℝ} (hq1 : q ≠ 1) (f : ℝ → ℝ) (a : ℝ)
    {x : ℝ} (hx : x ≠ 0)
    (hs : if q < 1 then Summable fun n : ℕ ↦ q ^ n * f (x * q ^ n)
      else Summable fun n : ℕ ↦ q ^ (-(n + 1 : ℤ)) * f (x * q ^ (-(n + 1 : ℤ)))) :
    QCalculus.qDeriv q (jacksonIntegralOn q f a) x = f x := by
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · simp only [hlt, ↓reduceIte] at hs
    exact qDeriv_jacksonIntegralOn_of_lt_one hlt f a hx hs
  · have hnlt : ¬ q < 1 := not_lt.mpr hgt.le
    simp only [hnlt, ↓reduceIte] at hs
    exact qDeriv_jacksonIntegralOn_of_one_lt hgt f a hx hs

/-- Differentiation of `jacksonIntegralOn` at `x ≠ 0` when `f` is continuous at `0` ($q > 0$,
$q \ne 1$). -/
theorem qDeriv_jacksonIntegralOn_of_continuousAt_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {f : ℝ → ℝ} (hf : ContinuousAt f 0) (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    QCalculus.qDeriv q (jacksonIntegralOn q f a) x = f x := by
  refine qDeriv_jacksonIntegralOn hq1 f a hx ?_
  split_ifs with hlt
  · exact summable_pow_mul_of_continuousAt_zero hq0.le hlt hf x
  · exact summable_zpow_neg_succ_mul_of_continuousAt_zero (lt_of_le_of_ne (not_lt.mp hlt) hq1.symm)
      hf x

end FTC

/-! ### Polynomial $q$-derivative and $q$-antiderivative -/

section PolyQCalculus

/-- The $q$-derivative operator on real polynomials $\mathbb{R}[X]$, sending $c X^n$ to
$c [n]_q X^{n - 1}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def polyQDeriv (q : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := P.sum fun n a ↦ Polynomial.monomial (n - 1) (a * QAnalogue.qInt q n)
  map_add' P Q := by
    rw [Polynomial.sum_add_index] <;> simp [add_mul]
  map_smul' c P := by
    dsimp
    rw [Polynomial.sum_smul_index]
    · simp only [Polynomial.sum, Finset.smul_sum, Polynomial.smul_monomial, smul_eq_mul,
        mul_assoc]
    · simp

/-- Definitional unfolding of `polyQDeriv`. -/
theorem polyQDeriv_apply (q : ℝ) (P : ℝ[X]) :
    polyQDeriv q P = P.sum fun n a ↦ Polynomial.monomial (n - 1) (a * QAnalogue.qInt q n) :=
  rfl

/-- Coefficient formula for `polyQDeriv`. -/
@[simp, grind =]
theorem coeff_polyQDeriv (q : ℝ) (P : ℝ[X]) (n : ℕ) :
    (polyQDeriv q P).coeff n = P.coeff (n + 1) * QAnalogue.qInt q (n + 1) := by
  rw [polyQDeriv_apply, Polynomial.sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (n + 1)]
  · simp
  · intro b _ hb
    cases b with
    | zero => simp
    | succ k =>
      have hkn : k ≠ n := fun h ↦ hb (congrArg Nat.succ h)
      simp [Polynomial.coeff_monomial, hkn]
  · intro hn
    rw [Polynomial.notMem_support_iff.mp hn, zero_mul]
    simp

/-- Evaluation of `polyQDeriv` on a monomial. -/
theorem polyQDeriv_monomial (q : ℝ) (n : ℕ) (c : ℝ) :
    polyQDeriv q (Polynomial.monomial n c) =
      Polynomial.monomial (n - 1) (c * QAnalogue.qInt q n) := by
  rw [polyQDeriv_apply, Polynomial.sum_monomial_index]
  simp

/-- Evaluation of `polyQDeriv` on a successor monomial. -/
@[simp, grind =]
theorem polyQDeriv_monomial_succ (q : ℝ) (n : ℕ) (c : ℝ) :
    polyQDeriv q (Polynomial.monomial (n + 1) c) =
      Polynomial.monomial n (c * QAnalogue.qInt q (n + 1)) := by
  rw [polyQDeriv_monomial, Nat.add_sub_cancel]

/-- Evaluation of `polyQDeriv` on $X^n$. -/
theorem polyQDeriv_X_pow (q : ℝ) (n : ℕ) :
    polyQDeriv q (Polynomial.X ^ n) =
      Polynomial.C (QAnalogue.qInt q n) * Polynomial.X ^ (n - 1) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, polyQDeriv_monomial, one_mul,
    Polynomial.C_mul_X_pow_eq_monomial]

/-- Evaluation of `polyQDeriv` on $X^{n+1}$. -/
@[simp, grind =]
theorem polyQDeriv_X_pow_succ (q : ℝ) (n : ℕ) :
    polyQDeriv q (Polynomial.X ^ (n + 1)) =
      Polynomial.C (QAnalogue.qInt q (n + 1)) * Polynomial.X ^ n := by
  rw [polyQDeriv_X_pow, Nat.add_sub_cancel]

/-- Evaluation of `polyQDeriv` on $X$. -/
@[simp, grind =]
theorem polyQDeriv_X (q : ℝ) : polyQDeriv q Polynomial.X = 1 := by
  simpa using polyQDeriv_X_pow_succ q 0

/-- Vanishing of `polyQDeriv` on constants. -/
@[simp, grind =]
theorem polyQDeriv_C (q c : ℝ) : polyQDeriv q (Polynomial.C c) = 0 := by
  rw [← Polynomial.monomial_zero_left, polyQDeriv_monomial]
  simp

/-- Vanishing of `polyQDeriv` on `1`. -/
@[simp, grind =]
theorem polyQDeriv_one (q : ℝ) : polyQDeriv q 1 = 0 := by
  simpa only [map_one] using polyQDeriv_C q 1

/-- Specialization at $q = 1$: `polyQDeriv 1` equals the formal polynomial derivative. -/
theorem polyQDeriv_one_left (P : ℝ[X]) : polyQDeriv 1 P = Polynomial.derivative P := by
  ext n
  rw [coeff_polyQDeriv, Polynomial.coeff_derivative, QAnalogue.qInt_one_left, Nat.cast_add,
    Nat.cast_one]

/-- Strict degree drop of `polyQDeriv` for nonzero polynomials. -/
theorem degree_polyQDeriv_lt {q : ℝ} {P : ℝ[X]} (hP : P ≠ 0) :
    (polyQDeriv q P).degree < P.degree := by
  refine (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (mt Polynomial.degree_eq_bot.mp hP))).mpr ?_
  intro n hn
  have hmem : n + 1 ∈ P.support := Polynomial.mem_support_iff.mpr fun h0 ↦ by
    rw [Polynomial.mem_support_iff, coeff_polyQDeriv, h0, zero_mul] at hn
    exact hn rfl
  exact lt_of_lt_of_le (WithBot.coe_lt_coe.mpr n.lt_succ_self) (Finset.le_sup hmem)

/-- Weak degree monotonicity for `polyQDeriv`. -/
theorem degree_polyQDeriv_le (q : ℝ) (P : ℝ[X]) : (polyQDeriv q P).degree ≤ P.degree := by
  by_cases hP : P = 0
  · subst hP; simp
  · exact (degree_polyQDeriv_lt hP).le

/-- Natural degree bound `(polyQDeriv q P).natDegree ≤ P.natDegree - 1`. -/
theorem natDegree_polyQDeriv_le (q : ℝ) (P : ℝ[X]) :
    (polyQDeriv q P).natDegree ≤ P.natDegree - 1 := by
  by_cases h0 : P.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, polyQDeriv_C, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · rcases eq_or_ne (polyQDeriv q P) 0 with hq0 | hq0
    · rw [hq0, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have hne : P ≠ 0 := fun h ↦ h0 (by simp [h])
      have hlt : (polyQDeriv q P).natDegree < P.natDegree :=
        (Polynomial.natDegree_lt_natDegree_iff hq0).mpr (degree_polyQDeriv_lt hne)
      omega

/-- Submodule degree bound for `polyQDeriv` on `Polynomial.degreeLE`. -/
theorem polyQDeriv_mem_degreeLE (q : ℝ) {n : ℕ} {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ (n : WithBot ℕ)) :
    polyQDeriv q P ∈ Polynomial.degreeLE ℝ ↑(n - 1) := by
  rw [Polynomial.mem_degreeLE] at hP ⊢
  rw [Polynomial.degree_le_iff_coeff_zero] at hP ⊢
  intro k hk
  have hlt : n - 1 < k := by simpa using hk
  have hlt2 : n < k + 1 := by omega
  rw [coeff_polyQDeriv, hP (k + 1) (by exact_mod_cast hlt2), zero_mul]

/-- Evaluation of `polyQDeriv q P` coincides pointwise with `QCalculus.qDeriv q` of `P.eval` for
every $q \ne 1$ and $x \in \mathbb{R}$ (including $x = 0$). -/
theorem eval_polyQDeriv {q : ℝ} (hq : q ≠ 1) (P : ℝ[X]) (x : ℝ) :
    (polyQDeriv q P).eval x = QCalculus.qDeriv q (fun t ↦ P.eval t) x := by
  by_cases hx : x = 0
  · subst hx
    rw [QCalculus.qDeriv_zero, (P.hasDerivAt 0).deriv, ← Polynomial.coeff_zero_eq_eval_zero,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_polyQDeriv, Polynomial.coeff_derivative,
      QAnalogue.qInt_one_right]
    simp
  · induction P using Polynomial.induction_on' with
    | add P Q ihP ihQ =>
      rw [map_add, Polynomial.eval_add, ihP, ihQ]
      simpa only [Polynomial.eval_add] using (QCalculus.qDeriv_add q P.eval Q.eval hx).symm
    | monomial n c =>
      rw [polyQDeriv_monomial, Polynomial.eval_monomial,
        show (fun t : ℝ ↦ (Polynomial.monomial n c).eval t) = fun t ↦ c * t ^ n from
          funext fun t ↦ Polynomial.eval_monomial,
        QCalculus.qDeriv_const_mul q c _ hx, QCalculus.qDeriv_pow hq n x]
      ring

/-- The polynomial $q$-antiderivative operator on $\mathbb{R}[X]$, sending $c X^n$ to
$\frac{c}{[n + 1]_q} X^{n + 1}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def polyQAntideriv (q : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := P.sum fun n a ↦ Polynomial.monomial (n + 1) (a / QAnalogue.qInt q (n + 1))
  map_add' P Q := by
    rw [Polynomial.sum_add_index] <;> simp [add_div]
  map_smul' c P := by
    dsimp
    rw [Polynomial.sum_smul_index]
    · simp only [Polynomial.sum, Finset.smul_sum, Polynomial.smul_monomial, smul_eq_mul,
        mul_div_assoc']
    · simp

/-- Definitional unfolding of `polyQAntideriv`. -/
theorem polyQAntideriv_apply (q : ℝ) (P : ℝ[X]) :
    polyQAntideriv q P =
      P.sum fun n a ↦ Polynomial.monomial (n + 1) (a / QAnalogue.qInt q (n + 1)) :=
  rfl

/-- Constant coefficient of `polyQAntideriv q P` is zero. -/
@[simp, grind =]
theorem coeff_polyQAntideriv_zero (q : ℝ) (P : ℝ[X]) :
    (polyQAntideriv q P).coeff 0 = 0 := by
  rw [polyQAntideriv_apply, Polynomial.sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun b _ ↦ by simp [Polynomial.coeff_monomial]

/-- Coefficient formula for `polyQAntideriv` at positive degree `n + 1`. -/
@[simp, grind =]
theorem coeff_polyQAntideriv_succ (q : ℝ) (P : ℝ[X]) (n : ℕ) :
    (polyQAntideriv q P).coeff (n + 1) = P.coeff n / QAnalogue.qInt q (n + 1) := by
  rw [polyQAntideriv_apply, Polynomial.sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
  · simp
  · intro b _ hb
    simp [Polynomial.coeff_monomial, hb]
  · intro hn
    rw [Polynomial.notMem_support_iff.mp hn, zero_div]
    simp

/-- Evaluation of `polyQAntideriv` on a monomial. -/
theorem polyQAntideriv_monomial (q : ℝ) (n : ℕ) (c : ℝ) :
    polyQAntideriv q (Polynomial.monomial n c) =
      Polynomial.monomial (n + 1) (c / QAnalogue.qInt q (n + 1)) := by
  rw [polyQAntideriv_apply, Polynomial.sum_monomial_index]
  simp

/-- Evaluation of `polyQAntideriv` on $X^n$. -/
theorem polyQAntideriv_X_pow (q : ℝ) (n : ℕ) :
    polyQAntideriv q (Polynomial.X ^ n) =
      Polynomial.C (QAnalogue.qInt q (n + 1))⁻¹ * Polynomial.X ^ (n + 1) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, polyQAntideriv_monomial, one_div,
    Polynomial.C_mul_X_pow_eq_monomial]

/-- Evaluation of `polyQAntideriv` on a constant polynomial. -/
theorem polyQAntideriv_C (q c : ℝ) :
    polyQAntideriv q (Polynomial.C c) = Polynomial.C c * Polynomial.X := by
  nth_rw 1 [← Polynomial.monomial_zero_left]
  rw [polyQAntideriv_monomial, zero_add, QAnalogue.qInt_one_right, div_one,
    ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]

/-- Every polynomial $q$-antiderivative vanishes at $0$. -/
theorem polyQAntideriv_eval_zero (q : ℝ) (P : ℝ[X]) : (polyQAntideriv q P).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_polyQAntideriv_zero]

/-- Submodule degree bound `P ∈ degreeLE ℝ n → polyQAntideriv q P ∈ degreeLE ℝ (n + 1)`. -/
theorem degree_polyQAntideriv_le (q : ℝ) {n : ℕ} {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ (n : WithBot ℕ)) :
    polyQAntideriv q P ∈ Polynomial.degreeLE ℝ ↑(n + 1) := by
  rw [Polynomial.mem_degreeLE] at hP ⊢
  rw [Polynomial.degree_le_iff_coeff_zero] at hP ⊢
  intro k hk
  cases k with
  | zero => simp
  | succ m =>
    rw [coeff_polyQAntideriv_succ,
      hP m (WithBot.coe_lt_coe.mpr (Nat.lt_of_succ_lt_succ (WithBot.coe_lt_coe.mp hk))), zero_div]

/-- Natural degree bound `(polyQAntideriv q P).natDegree ≤ P.natDegree + 1`. -/
theorem natDegree_polyQAntideriv_le (q : ℝ) (P : ℝ[X]) :
    (polyQAntideriv q P).natDegree ≤ P.natDegree + 1 := by
  have hmem : polyQAntideriv q P ∈ Polynomial.degreeLE ℝ ↑(P.natDegree + 1) :=
    degree_polyQAntideriv_le q (Polynomial.mem_degreeLE.mpr Polynomial.degree_le_natDegree)
  exact Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hmem)

/-- Left-inverse property $D_q (\mathrm{polyQAntideriv}_q P) = P$ for $0 < q$. -/
theorem polyQDeriv_polyQAntideriv {q : ℝ} (hq : 0 < q) (P : ℝ[X]) :
    polyQDeriv q (polyQAntideriv q P) = P := by
  ext n
  rw [coeff_polyQDeriv, coeff_polyQAntideriv_succ,
    div_mul_cancel₀ _ (QCalculus.qInt_pos hq.le (Nat.succ_pos n)).ne']

/-- Fundamental identity $\mathrm{polyQAntideriv}_q (D_q P) = P - P(0)$ for $0 < q$. -/
theorem polyQAntideriv_polyQDeriv {q : ℝ} (hq : 0 < q) (P : ℝ[X]) :
    polyQAntideriv q (polyQDeriv q P) = P - Polynomial.C (P.eval 0) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_polyQAntideriv_zero, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      ← Polynomial.coeff_zero_eq_eval_zero, sub_self]
  | succ k =>
    rw [coeff_polyQAntideriv_succ, coeff_polyQDeriv,
      mul_div_cancel_right₀ _ (QCalculus.qInt_pos hq.le (Nat.succ_pos k)).ne',
      Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero]

/-- Uniqueness of polynomial $q$-antiderivatives vanishing at $0$ for $0 < q$. -/
theorem eq_polyQAntideriv_of_polyQDeriv {q : ℝ} (hq : 0 < q) {P Q : ℝ[X]}
    (hQ : polyQDeriv q Q = P) (hQ0 : Q.eval 0 = 0) :
    Q = polyQAntideriv q P := by
  rw [← hQ, polyQAntideriv_polyQDeriv hq, hQ0, map_zero, sub_zero]

/-- Evaluation of the bilateral Jackson integral of a polynomial on `[a, b]` for $0 < q$,
$q \ne 1$. -/
theorem jacksonIntegralOn_poly_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (P : ℝ[X]) (a b : ℝ) :
    jacksonIntegralOn q (fun t ↦ P.eval t) a b =
      (polyQAntideriv q P).eval b - (polyQAntideriv q P).eval a := by
  have hderiv : (fun t ↦ P.eval t) =
      QCalculus.qDeriv q (fun t ↦ (polyQAntideriv q P).eval t) := by
    ext t
    rw [← eval_polyQDeriv hq1, polyQDeriv_polyQAntideriv hq0]
  rw [hderiv]
  exact jacksonIntegralOn_qDeriv_of_differentiableAt_zero hq0 hq1
    (Polynomial.differentiableAt (polyQAntideriv q P)) a b

/-- Evaluation of the bilateral Jackson integral of a polynomial on `[0, b]` for $0 < q$,
$q \ne 1$. -/
theorem jacksonIntegralOn_poly_zero_left {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (P : ℝ[X])
    (b : ℝ) :
    jacksonIntegralOn q (fun t ↦ P.eval t) 0 b = (polyQAntideriv q P).eval b := by
  rw [jacksonIntegralOn_poly_eq hq0 hq1 P 0 b, polyQAntideriv_eval_zero, sub_zero]

end PolyQCalculus

/-! ### $q$-polynomial identity principles -/

section QPolynomialIdentity

private lemma pow_injective {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    Function.Injective (fun n : ℕ ↦ q ^ n) := by
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · exact (pow_right_strictAnti₀ hq0 hlt).injective
  · exact (pow_right_strictMono₀ hgt).injective

/-- Linear independence of the $q$-powers $(q^{k m})_{k \le N}$ evaluated on positive integers
$m \in \mathbb{N}_{>0}$ for $0 < q$, $q \ne 1$. -/
theorem eq_zero_of_forall_natCast_exp_sum_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {N : ℕ} {c : Fin (N + 1) → ℝ}
    (hc : ∀ m : ℕ, 0 < m → ∑ k : Fin (N + 1), c k * q ^ ((k : ℕ) * m) = 0) :
    ∀ k : Fin (N + 1), c k = 0 := by
  let P : ℝ[X] := ∑ k : Fin (N + 1), Polynomial.monomial (k : ℕ) (c k)
  have hroot : ∀ m : ℕ, 0 < m → P.IsRoot (q ^ m) := by
    intro m hm
    rw [Polynomial.IsRoot.def]
    change (Polynomial.evalRingHom (q ^ m)) P = 0
    rw [map_sum]
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, ← pow_mul, mul_comm m] using
      hc m hm
  have hinf : Set.Infinite {x : ℝ | P.IsRoot x} := by
    have hpos_inf : (Set.Ioi (0 : ℕ)).Infinite := Set.Ioi_infinite 0
    have himg : ((fun m : ℕ ↦ q ^ m) '' Set.Ioi (0 : ℕ)).Infinite :=
      hpos_inf.image (pow_injective hq0 hq1).injOn
    refine himg.mono ?_
    rintro _ ⟨m, hm, rfl⟩
    exact hroot m hm
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
  intro k
  have hcoeff := congrArg (fun Q : ℝ[X] ↦ Q.coeff (k : ℕ)) hP0
  dsimp only [P] at hcoeff
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k] at hcoeff
  · simpa using hcoeff
  · intro j _ hj
    simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hj]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Strict monotonicity of $N \mapsto [N]_q$ on $\mathbb{N}$ for $0 < q$. -/
theorem qInt_strictMono {q : ℝ} (hq0 : 0 < q) :
    StrictMono (fun N : ℕ ↦ QAnalogue.qInt q N) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [QAnalogue.qInt_succ]
    exact lt_add_of_pos_right _ (pow_pos hq0 n)

/-- Injectivity of $N \mapsto [N]_q$ on $\mathbb{N}$ for $0 < q$. -/
theorem qInt_strictMono_or_strictAnti {q : ℝ} (hq0 : 0 < q) :
    Function.Injective (fun N : ℕ ↦ QAnalogue.qInt q N) :=
  (qInt_strictMono hq0).injective

/-- Coincidence of `Real.qBracket q (N : ℝ)` and `QAnalogue.qInt q N` for $0 < q$ and
$N \in \mathbb{N}$. -/
theorem qBracket_natCast_eq_qInt {q : ℝ} (hq0 : 0 < q) (N : ℕ) :
    Real.qBracket q (N : ℝ) = QAnalogue.qInt q N := by
  rw [show (N : ℝ) = ((N : ℤ) : ℝ) by norm_cast, Real.qBracket_intCast hq0 (N : ℤ),
    qBracket_natCast]

/-- Injectivity of $N \mapsto [N]_q$ (`Real.qBracket`) on $\mathbb{N}$ for $0 < q$. -/
private lemma qBracket_natCast_injective {q : ℝ} (hq0 : 0 < q) :
    Function.Injective (fun N : ℕ ↦ Real.qBracket q (N : ℝ)) := by
  simpa only [funext (qBracket_natCast_eq_qInt hq0)] using qInt_strictMono_or_strictAnti hq0

/-- Two polynomials in $\mathbb{R}[X]$ that agree at $[N]_q$ for all $N \in \mathbb{N}_{> 0}$
(with $q > 0$) are identical. -/
theorem eq_of_forall_natCast_qBracket_eval_eq {q : ℝ} (hq0 : 0 < q) {P Q : ℝ[X]}
    (hPQ : ∀ N : ℕ, 0 < N → P.eval (Real.qBracket q N) = Q.eval (Real.qBracket q N)) :
    P = Q := by
  have hinf : Set.Infinite {x : ℝ | (P - Q).IsRoot x} := by
    have hpos_inf : (Set.Ioi (0 : ℕ)).Infinite := Set.Ioi_infinite 0
    have himg : ((fun N : ℕ ↦ Real.qBracket q (N : ℝ)) '' Set.Ioi (0 : ℕ)).Infinite :=
      hpos_inf.image (qBracket_natCast_injective hq0).injOn
    refine himg.mono ?_
    rintro _ ⟨N, hN, rfl⟩
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, hPQ N hN, sub_self]
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot (P - Q) hinf)

/-- Coefficient equality of real $q$-polynomials agreeing on all $N \in \mathbb{N}_{>0}$ for
$0 < q$, $q \ne 1$. -/
theorem qExp_coeff_eq_of_forall_natCast {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {c d : ℕ → ℝ} {n : ℕ}
    (hcd : ∀ N : ℕ, 0 < N →
      ∑ k ∈ Finset.range (n + 1), c k * q ^ ((k : ℝ) * N) =
        ∑ k ∈ Finset.range (n + 1), d k * q ^ ((k : ℝ) * N)) :
    ∀ k ≤ n, c k = d k := by
  have hzero : ∀ N : ℕ, 0 < N →
      ∑ k : Fin (n + 1), (c k - d k) * q ^ ((k : ℕ) * N) = 0 := by
    intro N hN
    have heq := hcd N hN
    have hterm : ∀ k : ℕ, (c k - d k) * q ^ (k * N) =
        c k * q ^ ((k : ℝ) * N) - d k * q ^ ((k : ℝ) * N) := fun k ↦ by
      rw [← Nat.cast_mul, Real.rpow_natCast, sub_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (c k - d k) * q ^ (k * N))]
    simp_rw [hterm, Finset.sum_sub_distrib, heq, sub_self]
  have hfin := eq_zero_of_forall_natCast_exp_sum_eq_zero hq0 hq1 hzero
  intro k hk
  exact sub_eq_zero.mp (hfin ⟨k, Nat.lt_succ_of_le hk⟩)

/-- Real-argument identity principle for $q$-polynomials: if two real $q$-polynomials of degree at
most $n$ agree on $\mathbb{N}_{> 0}$ (with $0 < q$, $q \ne 1$), they agree for all
$x \in \mathbb{R}$. -/
theorem qExp_eval_eq_of_forall_natCast {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {c d : ℕ → ℝ} {n : ℕ}
    (hcd : ∀ N : ℕ, 0 < N →
      ∑ k ∈ Finset.range (n + 1), c k * q ^ ((k : ℝ) * N) =
        ∑ k ∈ Finset.range (n + 1), d k * q ^ ((k : ℝ) * N)) :
    ∀ x : ℝ,
      ∑ k ∈ Finset.range (n + 1), c k * q ^ ((k : ℝ) * x) =
        ∑ k ∈ Finset.range (n + 1), d k * q ^ ((k : ℝ) * x) := by
  have hcoeff := qExp_coeff_eq_of_forall_natCast hq0 hq1 hcd
  intro x
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hcoeff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Rewriting $P([x]_q)$ as a polynomial in $q^x$ when $q \ne 1$. -/
theorem eval_qBracket_eq_eval_comp {q : ℝ} (hq1 : q ≠ 1) (P : ℝ[X]) (x : ℝ) :
    P.eval (Real.qBracket q x) =
      (P.comp (Polynomial.C (1 - q)⁻¹ * (1 - Polynomial.X))).eval (q ^ x) := by
  rw [Real.qBracket_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq1), Polynomial.eval_comp]
  simp [div_eq_inv_mul]

end QPolynomialIdentity

/-! ### Literal source $q > 1$ Jackson integral and erratum witnesses -/

section SourceErratum

/-- Literal $n = 0$ formula from the $q > 1$ branch of the source manuscript's Jackson integral
definition. For $q < 1$, this agrees with `jacksonIntegralOn`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def paperJacksonIntegralOn (q : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if q < 1 then
    QCalculus.jacksonIntegral q f b - QCalculus.jacksonIntegral q f a
  else
    (q - 1) * b * (∑' n : ℕ, q ^ (-(n : ℤ)) * f (b * q ^ (-(n : ℤ)))) -
      (q - 1) * a * (∑' n : ℕ, q ^ (-(n : ℤ)) * f (a * q ^ (-(n : ℤ))))

/-- Unfolding of `paperJacksonIntegralOn`. -/
theorem paperJacksonIntegralOn_def (q : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    paperJacksonIntegralOn q f a b =
      if q < 1 then
        QCalculus.jacksonIntegral q f b - QCalculus.jacksonIntegral q f a
      else
        (q - 1) * b * (∑' n : ℕ, q ^ (-(n : ℤ)) * f (b * q ^ (-(n : ℤ)))) -
          (q - 1) * a * (∑' n : ℕ, q ^ (-(n : ℤ)) * f (a * q ^ (-(n : ℤ)))) :=
  rfl

/-- Agreement of `paperJacksonIntegralOn` and `jacksonIntegralOn` for $q < 1$. -/
theorem paperJacksonIntegralOn_of_lt_one {q : ℝ} (hq : q < 1) (f : ℝ → ℝ) (a b : ℝ) :
    paperJacksonIntegralOn q f a b = jacksonIntegralOn q f a b := by
  simp [paperJacksonIntegralOn_def, jacksonIntegralOn_def, hq]

/-- For $q > 1$, the literal $n = 0$ source formula equals the corrected Kac--Cheung integral on
the scaled interval $[q a, q b]$. -/
theorem paperJacksonIntegralOn_eq_jacksonIntegralOn_mul {q : ℝ} (hq : 1 < q)
    (f : ℝ → ℝ) (a b : ℝ) :
    paperJacksonIntegralOn q f a b = jacksonIntegralOn q f (q * a) (q * b) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hnlt : ¬ q < 1 := not_lt.mpr hq.le
  rw [paperJacksonIntegralOn_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnlt,
    jacksonIntegralOn_of_one_lt hq]
  have hterm : ∀ x : ℝ,
      (q - 1) * (q * x) * (∑' n : ℕ, q ^ (-(n + 1 : ℤ)) * f ((q * x) * q ^ (-(n + 1 : ℤ)))) =
        (q - 1) * x * (∑' n : ℕ, q ^ (-(n : ℤ)) * f (x * q ^ (-(n : ℤ)))) := by
    intro x
    rw [show (q - 1) * (q * x) = ((q - 1) * x) * q by ring, mul_assoc ((q - 1) * x) q,
      ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have hpow : q * q ^ (-(n + 1 : ℤ)) = q ^ (-(n : ℤ)) := by
      rw [← zpow_one_add₀ hq0]
      congr 1
      omega
    have harg : (q * x) * q ^ (-(n + 1 : ℤ)) = x * q ^ (-(n : ℤ)) := by
      rw [mul_comm q x, mul_assoc, hpow]
    rw [← mul_assoc, hpow, harg]
  rw [hterm b, hterm a]

/-- Sanity check: the corrected `jacksonIntegralOn` evaluates $\int_a^b 1\,d_q t = b - a$ for all
$q > 0$, $q \ne 1$. -/
theorem jacksonIntegralOn_const_one_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (a b : ℝ) :
    jacksonIntegralOn q (fun _ ↦ 1) a b = b - a := by
  have hid : (fun _ : ℝ ↦ (1 : ℝ)) = QCalculus.qDeriv q id :=
    funext fun x ↦ (QCalculus.qDeriv_id hq1 x).symm
  rw [hid]
  exact jacksonIntegralOn_qDeriv_of_differentiableAt_zero hq0 hq1 differentiableAt_id a b

/-- Counterexample showing that the literal $q > 1$ formula `paperJacksonIntegralOn` violates the
Fundamental Theorem of $q$-Calculus at $q = 2$, $F = \mathrm{id}$, $a = 0$, $b = 1$:
`paperJacksonIntegralOn 2 (fun _ ↦ 1) 0 1 = 2`, whereas `id 1 - id 0 = 1`. -/
theorem paperJacksonIntegralOn_const_one_counterexample :
    paperJacksonIntegralOn 2 (fun _ ↦ 1) 0 1 = 2 ∧
      id (1 : ℝ) - id (0 : ℝ) = 1 ∧
      QCalculus.qDeriv (2 : ℝ) id = (fun _ ↦ 1) ∧
      ContinuousAt (id : ℝ → ℝ) 0 ∧
      paperJacksonIntegralOn 2 (fun _ ↦ 1) 0 1 ≠ id (1 : ℝ) - id (0 : ℝ) := by
  have hval : paperJacksonIntegralOn 2 (fun _ ↦ 1) 0 1 = 2 := by
    rw [paperJacksonIntegralOn_eq_jacksonIntegralOn_mul (by norm_num : (1 : ℝ) < 2),
      jacksonIntegralOn_const_one_eq (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hval, by norm_num, funext (QCalculus.qDeriv_id (𝕜 := ℝ) (by norm_num)),
    continuous_id.continuousAt, ?_⟩
  rw [hval]
  norm_num

/-- Counterexample showing that the literal $q > 1$ formula `paperJacksonIntegralOn` violates the
defining integral relation for $B_{0,q}(X) = 1$ at $q = 2$, $n = 0$, $X = 0$:
`paperJacksonIntegralOn 2 (fun _ ↦ 1) 0 (2 * 0 + 1) = 2`, whereas
`(2 - 1 : ℝ) * 0 ^ 1 + 0 ^ 0 = 1`. -/
theorem paperJacksonIntegralOn_prop1_counterexample :
    paperJacksonIntegralOn 2 (fun _ ↦ 1) 0 (2 * 0 + 1) = 2 ∧
      (2 - 1 : ℝ) * (0 : ℝ) ^ 1 + (0 : ℝ) ^ 0 = 1 ∧
      paperJacksonIntegralOn 2 (fun _ ↦ 1) 0 (2 * 0 + 1) ≠
        (2 - 1 : ℝ) * (0 : ℝ) ^ 1 + (0 : ℝ) ^ 0 := by
  have hval : paperJacksonIntegralOn 2 (fun _ ↦ 1) 0 (2 * 0 + 1) = 2 := by
    simpa using paperJacksonIntegralOn_const_one_counterexample.1
  refine ⟨hval, by norm_num, ?_⟩
  rw [hval]
  norm_num

end SourceErratum

end Papers.arxiv_2507_20384
