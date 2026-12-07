module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cook, "The Resonance Bias
   Framework: Resonance, Structure, and Arithmetic in Quadrature Error", arXiv:2503.12117 (v3),
   https://arxiv.org/abs/2503.12117. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2503_12117.ResonanceFunction

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fine Structure, Taylor Expansion, Totient Zeros, and $P \to \infty$ Asymptotics of $\chi_P$

This module formalizes Section 4.6 of William Cook, *The Resonance Bias Framework: Resonance,
Structure, and Arithmetic in Quadrature Error* (`arXiv:2503.12117v3`):

1. **Smoothness and derivatives near integer resonances**: $C^\infty$ smoothness of $\chi_P$,
   vanishing first derivative $\chi_P'(k) = 0$, second derivative
   $\chi_P''(k) = -\frac{2\pi^2 (P-1)(2P-1)}{3}$, and quadratic Taylor expansion
   $\chi_P(k + \epsilon) = 1 - \frac{\pi^2 (P-1)(2P-1)}{3}\epsilon^2 + O(\epsilon^3)$.
2. **Primitive rational zeros and Euler's totient**: the set of primitive zeros
   $\{n/P \mid 0 \le n < P,\, \gcd(n, P) = 1\}$ has cardinality $\varphi(P)$ for $P \ge 2$, and
   $\tilde{\chi}_P(q) = 0$ at every primitive rational zero $q$.
3. **Asymptotic behavior as $P \to \infty$**: pointwise convergence
   $\lim_{P \to \infty} \tilde{\chi}_P(y) = 0$ for every $y \notin \mathbb{Z}$ (covering both
   irrational $y$ and non-integer rational $y$), together with the explicit half-integer witness
   $y = 1/2$ and the non-convergence of the unnormalized sum $P \tilde{\chi}_P(1/2)$.

## Main declarations

* `contDiff_realResonance`, `deriv_realResonance_int`, `deriv_deriv_realResonance_int`,
  `realResonance_taylor_near_int`: local quadratic Taylor expansion near integer resonances.
* `primitiveRationalZeros`, `card_primitiveRationalZeros`,
  `complexResonance_mem_primitiveRationalZeros`: Euler totient count of primitive rational zeros.
* `tendsto_complexResonance_atTop_of_not_int`, `tendsto_complexResonance_half_atTop`,
  `not_tendsto_unnormalized_half_atTop`: $P \to \infty$ asymptotics (Remark 4.6).

## Source correspondence

* `main.tex` (`arXiv:2503.12117v3`, Section 4.6):
  * `\label{eq:taylor_near_resonance}`: `deriv_realResonance_int`,
    `deriv_deriv_realResonance_int`, `realResonance_taylor_near_int`.
  * Primitive zeros and Farey denominators: `primitiveRationalZeros`, `card_primitiveRationalZeros`,
    `complexResonance_mem_primitiveRationalZeros`.
  * Section 4.6 Remark ($P \to \infty$ limits): `tendsto_complexResonance_atTop_of_not_int`,
    `tendsto_complexResonance_half_atTop`, `not_tendsto_unnormalized_half_atTop`.

## Formalization Notes

* In Section 4.6 (Remark, line 343 of `main.tex`), the text states that for a non-integer rational
  $y = n/q$ ($q > 1$), $\lim_{P \to \infty} \tilde{\chi}_P(y)$ typically does not exist. In fact,
  because of the $1/P$ normalization, $\lim_{P \to \infty} \tilde{\chi}_P(y) = 0$ holds for every
  $y \notin \mathbb{Z}$, including rationals (`tendsto_complexResonance_atTop_of_not_int` and
  `tendsto_complexResonance_half_atTop`), whereas the unnormalized sum $P \tilde{\chi}_P(n/q)$
  oscillates with $P \pmod q$ (`not_tendsto_unnormalized_half_atTop`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Asymptotics MeasureTheory Set
open scoped Real Topology Interval

namespace Papers.arxiv_2503_12117

/-! ### 1. Smoothness, Derivatives, and Taylor Expansion near Integer Resonances -/

/-- Smoothness ($C^\infty$) of $\chi_P$. -/
theorem contDiff_realResonance (P : ℕ) : ContDiff ℝ ⊤ (realResonance P) := by
  have hfn : realResonance P =
      fun y : ℝ ↦ ((P : ℝ))⁻¹ * ∑ j ∈ Finset.range P, Real.cos (2 * Real.pi * y * j) :=
    funext (realResonance_eq_sum P)
  rw [hfn]
  fun_prop

private lemma hasDerivAt_realResonance (P : ℕ) (y : ℝ) :
    HasDerivAt (realResonance P)
      (((P : ℝ))⁻¹ *
        ∑ j ∈ Finset.range P, -(2 * Real.pi * (j : ℝ) * Real.sin (2 * Real.pi * y * j))) y := by
  have hfn : realResonance P =
      fun x : ℝ ↦ ((P : ℝ))⁻¹ * ∑ j ∈ Finset.range P, Real.cos (2 * Real.pi * x * j) :=
    funext (realResonance_eq_sum P)
  rw [hfn]
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ j ∈ Finset.range P, Real.cos (2 * Real.pi * x * j))
      (∑ j ∈ Finset.range P, -(2 * Real.pi * (j : ℝ) * Real.sin (2 * Real.pi * y * j))) y := by
    have hterm : ∀ j ∈ Finset.range P,
        HasDerivAt (fun x : ℝ ↦ Real.cos (2 * Real.pi * x * (j : ℝ)))
          (-(2 * Real.pi * (j : ℝ) * Real.sin (2 * Real.pi * y * (j : ℝ)))) y := by
      intro j _
      have hinner :
          HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x * (j : ℝ)) (2 * Real.pi * (j : ℝ) * 1) y := by
        convert (hasDerivAt_id y).const_mul (2 * Real.pi * (j : ℝ)) using 1
        ext x; dsimp; ring
      convert (Real.hasDerivAt_cos (2 * Real.pi * y * (j : ℝ))).comp y hinner using 1
      · ext x; dsimp
      · ring
    exact HasDerivAt.fun_sum hterm
  simpa using hsum.const_mul ((P : ℝ))⁻¹

private lemma hasDerivAt_deriv_realResonance (P : ℕ) (y : ℝ) :
    HasDerivAt (deriv (realResonance P))
      (((P : ℝ))⁻¹ *
        ∑ j ∈ Finset.range P,
          -((2 * Real.pi * (j : ℝ)) ^ 2 * Real.cos (2 * Real.pi * y * j))) y := by
  have hderiv_fn : deriv (realResonance P) =
      fun x : ℝ ↦ ((P : ℝ))⁻¹ *
        ∑ j ∈ Finset.range P, -(2 * Real.pi * (j : ℝ) * Real.sin (2 * Real.pi * x * j)) :=
    funext fun x ↦ (hasDerivAt_realResonance P x).deriv
  rw [hderiv_fn]
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ j ∈ Finset.range P,
        -(2 * Real.pi * (j : ℝ) * Real.sin (2 * Real.pi * x * j)))
      (∑ j ∈ Finset.range P,
        -((2 * Real.pi * (j : ℝ)) ^ 2 * Real.cos (2 * Real.pi * y * j))) y := by
    have hterm : ∀ j ∈ Finset.range P,
        HasDerivAt (fun x : ℝ ↦ -(2 * Real.pi * (j : ℝ) * Real.sin (2 * Real.pi * x * j)))
          (-((2 * Real.pi * (j : ℝ)) ^ 2 * Real.cos (2 * Real.pi * y * j))) y := by
      intro j _
      have hinner :
          HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x * (j : ℝ)) (2 * Real.pi * (j : ℝ) * 1) y := by
        convert (hasDerivAt_id y).const_mul (2 * Real.pi * (j : ℝ)) using 1
        ext x; dsimp; ring
      have hsin := ((Real.hasDerivAt_sin (2 * Real.pi * y * (j : ℝ))).comp y hinner).const_mul
        (2 * Real.pi * (j : ℝ))
      convert hsin.neg using 1
      · ext x; dsimp
      · ring
    exact HasDerivAt.fun_sum hterm
  simpa using hsum.const_mul ((P : ℝ))⁻¹

/-- First derivative vanishes at integers: $\chi_P'(k) = 0$. -/
@[simp]
theorem deriv_realResonance_int (P : ℕ) (k : ℤ) :
    deriv (realResonance P) (k : ℝ) = 0 := by
  rw [(hasDerivAt_realResonance P (k : ℝ)).deriv]
  have hzero : ∀ j ∈ Finset.range P,
      -(2 * Real.pi * (j : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ))) = 0 := by
    intro j _
    have hsin : Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ)) = 0 := by
      rw [Real.sin_eq_zero_iff]
      refine ⟨2 * k * (j : ℤ), ?_⟩
      push_cast
      ring
    simp [hsin]
  rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma six_mul_sum_range_sq_real (P : ℕ) :
    6 * ∑ j ∈ Finset.range P, (j : ℝ) ^ 2 =
      ((P : ℝ) - 1) * (P : ℝ) * (2 * (P : ℝ) - 1) := by
  induction P with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Second derivative at integers: $\chi_P''(k) = -\frac{2\pi^2 (P-1)(2P-1)}{3}$. -/
theorem deriv_deriv_realResonance_int {P : ℕ} (hP : 0 < P) (k : ℤ) :
    deriv (deriv (realResonance P)) (k : ℝ) =
      -(2 * Real.pi ^ 2 * ((P : ℝ) - 1) * (2 * (P : ℝ) - 1) / 3) := by
  rw [(hasDerivAt_deriv_realResonance P (k : ℝ)).deriv]
  have hcos : ∀ j ∈ Finset.range P,
      -((2 * Real.pi * (j : ℝ)) ^ 2 * Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ))) =
        -(4 * Real.pi ^ 2) * (j : ℝ) ^ 2 := by
    intro j _
    have hcos1 : Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ)) = 1 := by
      have harg : 2 * Real.pi * (k : ℝ) * (j : ℝ) = ((2 * k * (j : ℤ) : ℤ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [harg, Real.cos_int_mul_pi]
      have heven : Even (2 * k * (j : ℤ)) := ⟨k * (j : ℤ), by ring⟩
      simp [heven.neg_one_zpow]
    rw [hcos1]
    ring
  rw [Finset.sum_congr rfl hcos, ← Finset.mul_sum]
  have h6 := six_mul_sum_range_sq_real P
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hsum : ∑ j ∈ Finset.range P, (j : ℝ) ^ 2 =
      ((P : ℝ) - 1) * (P : ℝ) * (2 * (P : ℝ) - 1) / 6 := by
    linarith
  rw [hsum]
  field_simp
  ring

/-- Quadratic Taylor expansion of $\chi_P(k + \epsilon)$ around $k \in \mathbb{Z}$:
$\chi_P(k + \epsilon) = 1 - \frac{\pi^2 (P-1)(2P-1)}{3} \epsilon^2 + O(\epsilon^3)$. -/
theorem realResonance_taylor_near_int {P : ℕ} (hP : 0 < P) (k : ℤ) :
    (fun ε : ℝ ↦ realResonance P ((k : ℝ) + ε) -
      (1 - Real.pi ^ 2 * ((P : ℝ) - 1) * (2 * (P : ℝ) - 1) / 3 * ε ^ 2)) =O[𝓝 0]
      fun ε : ℝ ↦ ε ^ 3 := by
  have hcont3 : Continuous (iteratedDeriv 3 (realResonance P)) :=
    (contDiff_realResonance P).continuous_iteratedDeriv 3 (by norm_cast)
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (k : ℝ) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one) hcont3.norm.continuousOn
  set C : ℝ := ‖iteratedDeriv 3 (realResonance P) x₀‖
  have hC : ∀ t ∈ Metric.closedBall (k : ℝ) 1, ‖iteratedDeriv 3 (realResonance P) t‖ ≤ C :=
    fun t ht ↦ hx₀ ht
  rw [isBigO_iff]
  refine ⟨C / 2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
  rw [mem_ball_zero_iff] at hε
  rcases eq_or_ne ε 0 with rfl | hε0
  · simp [realResonance_int hP k]
  · have hcont_on : ContDiffOn ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) (realResonance P)
        (uIcc (k : ℝ) ((k : ℝ) + ε)) :=
      ((contDiff_realResonance P).of_le le_top).contDiffOn
    have hrem := taylor_integral_remainder (f := realResonance P) (x := (k : ℝ) + ε)
      (x₀ := (k : ℝ)) (n := 2) hcont_on
    have hu : UniqueDiffOn ℝ (uIcc (k : ℝ) ((k : ℝ) + ε)) :=
      uniqueDiffOn_uIcc (by intro h; apply hε0; linarith)
    have hx0_mem : (k : ℝ) ∈ uIcc (k : ℝ) ((k : ℝ) + ε) := left_mem_uIcc
    have hcd1 : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (realResonance P) (k : ℝ) :=
      ((contDiff_realResonance P).of_le le_top).contDiffAt
    have hcd2 : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (realResonance P) (k : ℝ) :=
      ((contDiff_realResonance P).of_le le_top).contDiffAt
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval] at hrem
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hcd2 hx0_mem,
      iteratedDerivWithin_eq_iteratedDeriv hu hcd1 hx0_mem,
      iteratedDeriv_succ, iteratedDeriv_zero] at hrem
    simp only [realResonance_int hP k, deriv_realResonance_int P k,
      add_sub_cancel_left, smul_eq_mul, Nat.cast_zero, Nat.cast_one] at hrem
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_realResonance_int hP k] at hrem
    have hpoly :
        (1 : ℝ) + (((0 : ℝ) + 1) * (Nat.factorial 0 : ℝ))⁻¹ * ε ^ (0 + 1) * 0 +
          (((1 : ℝ) + 1) * (Nat.factorial 1 : ℝ))⁻¹ * ε ^ (1 + 1) *
            (-(2 * Real.pi ^ 2 * ((P : ℝ) - 1) * (2 * (P : ℝ) - 1) / 3)) =
          1 - Real.pi ^ 2 * ((P : ℝ) - 1) * (2 * (P : ℝ) - 1) / 3 * ε ^ 2 := by
      norm_num [Nat.factorial]
      ring
    rw [hpoly] at hrem
    rw [hrem, Real.norm_eq_abs]
    have hsub_ball : uIcc (k : ℝ) ((k : ℝ) + ε) ⊆ Metric.closedBall (k : ℝ) 1 := by
      intro u hu'
      rw [Metric.mem_closedBall, Real.dist_eq]
      rcases mem_uIcc.mp hu' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_le]
        constructor <;> linarith [abs_lt.mp hε]
      · rw [abs_le]
        constructor <;> linarith [abs_lt.mp hε]
    have hint_bound : ∀ t ∈ uIcc (k : ℝ) ((k : ℝ) + ε),
        ‖(((k : ℝ) + ε - t) ^ 2 / (Nat.factorial 2 : ℝ)) •
            iteratedDerivWithin (2 + 1) (realResonance P) (uIcc (k : ℝ) ((k : ℝ) + ε)) t‖ ≤
          C / 2 * |ε| ^ 2 := by
      intro t ht
      have hkt_le : |(k : ℝ) + ε - t| ≤ |ε| := by
        rcases mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
      have hcdt : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (realResonance P) t :=
        ((contDiff_realResonance P).of_le le_top).contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hcdt ht,
        norm_smul, Real.norm_eq_abs, abs_div, abs_pow]
      have hfact : |(Nat.factorial 2 : ℝ)| = 2 := by norm_num [Nat.factorial]
      rw [hfact]
      have hC_t : ‖iteratedDeriv 3 (realResonance P) t‖ ≤ C := hC t (hsub_ball ht)
      have hsq_le : |(k : ℝ) + ε - t| ^ 2 / 2 ≤ |ε| ^ 2 / 2 := by gcongr
      calc
        |(k : ℝ) + ε - t| ^ 2 / 2 * ‖iteratedDeriv 3 (realResonance P) t‖
            ≤ |ε| ^ 2 / 2 * C := by gcongr
        _ = C / 2 * |ε| ^ 2 := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht ↦ hint_bound t (Ioc_subset_Icc_self ht))
    rw [Real.norm_eq_abs, add_sub_cancel_left] at hint_le
    calc
      |∫ t in (k : ℝ)..((k : ℝ) + ε),
          (((k : ℝ) + ε - t) ^ 2 / (Nat.factorial 2 : ℝ)) •
            iteratedDerivWithin (2 + 1) (realResonance P) (uIcc (k : ℝ) ((k : ℝ) + ε)) t|
          ≤ C / 2 * |ε| ^ 2 * |ε| := hint_le
      _ = C / 2 * |ε ^ 3| := by
          rw [abs_pow]
          ring

/-! ### 2. Primitive Rational Zeros and Euler's Totient (Section 4.6) -/

/-- The set of primitive rational zeros $\{n/P \mid 0 \le n < P,\, \gcd(n, P) = 1\}$ in $[0, 1)$
(Section 4.6). -/
def primitiveRationalZeros (P : ℕ) : Finset ℚ :=
  ((Finset.range P).filter (fun n : ℕ ↦ Nat.Coprime n P)).image (fun n : ℕ ↦ (n : ℚ) / (P : ℚ))

/-- For $P \ge 2$, the number of primitive rational zeros in $[0, 1)$ equals Euler's totient
$\varphi(P)$. -/
theorem card_primitiveRationalZeros {P : ℕ} (hP : 2 ≤ P) :
    (primitiveRationalZeros P).card = Nat.totient P := by
  unfold primitiveRationalZeros
  have hP0 : P ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hP)
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP0
  rw [Finset.card_image_of_injOn]
  · rw [Nat.totient_eq_card_coprime]
    refine congrArg Finset.card (Finset.ext fun n ↦ ?_)
    simp [Nat.coprime_comm]
  · intro a _ b _ hab
    have hq : (a : ℚ) = (b : ℚ) := (div_left_inj₀ hP_ne).mp hab
    exact Nat.cast_injective hq

/-- Every primitive rational zero $q \in \{n/P \mid \gcd(n, P) = 1\}$ satisfies
$\tilde{\chi}_P(q) = 0$ for $P \ge 2$. -/
theorem complexResonance_mem_primitiveRationalZeros {P : ℕ} (hP : 2 ≤ P) {q : ℚ}
    (hq : q ∈ primitiveRationalZeros P) :
    complexResonance P (q : ℝ) = 0 := by
  unfold primitiveRationalZeros at hq
  rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
  rcases Finset.mem_filter.mp hn with ⟨_, hcop⟩
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  have hndiv : ¬ ((P : ℤ) ∣ (n : ℤ)) := by
    intro hdiv
    have hdiv_nat : P ∣ n := Int.ofNat_dvd.mp hdiv
    have hg := Nat.dvd_gcd hdiv_nat dvd_rfl
    rw [hcop.gcd_eq_one] at hg
    have hP1 : P = 1 := Nat.eq_one_of_dvd_one hg
    subst hP1
    contradiction
  have hcast : (((n : ℚ) / (P : ℚ) : ℚ) : ℝ) = ((n : ℤ) : ℝ) / (P : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  exact complexResonance_int_div_eq_zero hP0 hndiv

/-! ### 3. Pointwise Convergence as $P \to \infty$ (Section 4.6 Remark) -/

private lemma cexp_two_pi_I_ne_one_of_not_int {y : ℝ} (hy : ∀ k : ℤ, y ≠ (k : ℝ)) :
    Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) ≠ 1 := by
  rw [ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  apply hy k
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 * Real.pi * Complex.I : ℂ) * (y : ℂ) =
      (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
    calc
      (2 * Real.pi * Complex.I : ℂ) * (y : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
  exact Complex.ofReal_inj.mp (mul_left_cancel₀ hpi hmul)

/-- Pointwise convergence $\lim_{P \to \infty} \tilde{\chi}_P(y) = 0$ for any $y \notin \mathbb{Z}$
(both irrational and non-integer rational $y$; Section 4.6). -/
theorem tendsto_complexResonance_atTop_of_not_int {y : ℝ} (hy : ∀ k : ℤ, y ≠ (k : ℝ)) :
    Tendsto (fun P : ℕ ↦ complexResonance P y) atTop (𝓝 0) := by
  set d : ℝ := ‖1 - Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))‖
  have hd_pos : 0 < d := by
    rw [norm_pos_iff, sub_ne_zero]
    exact (cexp_two_pi_I_ne_one_of_not_int hy).symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (d * ε))
  refine ⟨max N 1, fun P hP ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hP)
  have hP_real : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  rw [dist_zero_right, complexResonance_eq_geom P hy, norm_mul, norm_div, norm_inv,
    Complex.norm_natCast]
  have hnum : ‖1 - Complex.exp (2 * Real.pi * Complex.I * (P : ℂ) * (y : ℂ))‖ ≤ 2 := by
    calc
      ‖1 - Complex.exp (2 * Real.pi * Complex.I * (P : ℂ) * (y : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (2 * Real.pi * Complex.I * (P : ℂ) * (y : ℂ))‖ :=
        norm_sub_le _ _
      _ = 2 := by
        have harg : (2 : ℂ) * Real.pi * Complex.I * (P : ℂ) * (y : ℂ) =
            ((2 * Real.pi * ((P : ℝ) * y) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [norm_one, harg, Complex.norm_exp_ofReal_mul_I]
        norm_num
  have hbound : ((P : ℝ))⁻¹ *
      (‖1 - Complex.exp (2 * Real.pi * Complex.I * (P : ℂ) * (y : ℂ))‖ / d) ≤
        2 / ((P : ℝ) * d) := by
    calc
      ((P : ℝ))⁻¹ *
          (‖1 - Complex.exp (2 * Real.pi * Complex.I * (P : ℂ) * (y : ℂ))‖ / d)
          ≤ ((P : ℝ))⁻¹ * (2 / d) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hd_pos.le)
          (inv_nonneg.mpr hP_real.le)
      _ = 2 / ((P : ℝ) * d) := by ring
  refine lt_of_le_of_lt hbound ?_
  rw [div_lt_iff₀ (mul_pos hP_real hd_pos)]
  have hN_lt_P : (N : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left N 1) hP)
  have h2 : 2 < (N : ℝ) * (d * ε) := (div_lt_iff₀ (mul_pos hd_pos hε)).mp hN
  calc
    (2 : ℝ) < (N : ℝ) * (d * ε) := h2
    _ ≤ (P : ℝ) * (d * ε) :=
      mul_le_mul_of_nonneg_right hN_lt_P (mul_pos hd_pos hε).le
    _ = ε * ((P : ℝ) * d) := by ring

/-- Explicit rational witness at $y = 1/2$: $\lim_{P \to \infty} \tilde{\chi}_P(1/2) = 0$
(clarifying Remark 4.6). -/
theorem tendsto_complexResonance_half_atTop :
    Tendsto (fun P : ℕ ↦ complexResonance P (1 / 2 : ℝ)) atTop (𝓝 0) := by
  refine tendsto_complexResonance_atTop_of_not_int fun k hk ↦ ?_
  have h2 : (1 : ℝ) = 2 * (k : ℝ) := by linarith
  have hint : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

/-- The unnormalized sum $P \tilde{\chi}_P(1/2)$ oscillates between $0$ and $1$ and has no limit
as $P \to \infty$. -/
theorem not_tendsto_unnormalized_half_atTop :
    ¬ ∃ L : ℂ, Tendsto (fun P : ℕ ↦ (P : ℂ) * complexResonance P (1 / 2 : ℝ)) atTop (𝓝 L) := by
  have heven : ∀ m : ℕ, ((2 * m : ℕ) : ℂ) * complexResonance (2 * m) (1 / 2 : ℝ) = 0 := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h2m : 0 < 2 * m := by omega
      have hhalf : (1 / 2 : ℝ) = ((m : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
        push_cast
        field_simp
      have hndiv : ¬ (((2 * m : ℕ) : ℤ) ∣ (m : ℤ)) := by
        intro hdiv
        have hnat : 2 * m ∣ m := Int.ofNat_dvd.mp hdiv
        have hle := Nat.le_of_dvd hm hnat
        omega
      rw [hhalf, complexResonance_int_div_eq_zero h2m hndiv, mul_zero]
  have hodd : ∀ m : ℕ, ((2 * m + 1 : ℕ) : ℂ) * complexResonance (2 * m + 1) (1 / 2 : ℝ) = 1 := by
    intro m
    have hpos : 0 < 2 * m + 1 := by omega
    have hne : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (((2 * m + 1 : ℕ) : ℂ)) * (1 / 2 : ℝ)) = -1 := by
      have harg : (2 : ℂ) * Real.pi * Complex.I * (((2 * m + 1 : ℕ) : ℂ)) * (1 / 2 : ℝ) =
          ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
      ring
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      have harg : (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_pi_mul_I]
    have hy : ∀ k : ℤ, (1 / 2 : ℝ) ≠ (k : ℝ) := by
      intro k hk
      have : (1 : ℤ) = 2 * k := by exact_mod_cast (show (1 : ℝ) = 2 * (k : ℝ) by linarith)
      omega
    rw [complexResonance_eq_geom (2 * m + 1) hy, mul_inv_cancel_left₀ hne, hexp, hexp1]
    norm_num
  rintro ⟨L, hL⟩
  have heven_tendsto : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m : ℕ ↦ by simp only [id_eq]; omega) tendsto_id
  have hodd_tendsto : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m : ℕ ↦ by simp only [id_eq]; omega) tendsto_id
  have hL0 : L = 0 := tendsto_nhds_unique
    ((hL.comp heven_tendsto).congr fun m ↦ heven m) tendsto_const_nhds
  have hL1 : L = 1 := tendsto_nhds_unique
    ((hL.comp hodd_tendsto).congr fun m ↦ hodd m) tendsto_const_nhds
  rw [hL0] at hL1
  norm_num at hL1

end Papers.arxiv_2503_12117
