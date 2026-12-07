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

public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Complex and Real Resonance Functions $\tilde{\chi}_P(y)$ and $\chi_P(y)$

This module formalizes Sections 4.1–4.5 of William Cook, *The Resonance Bias Framework: Resonance,
Structure, and Arithmetic in Quadrature Error* (`arXiv:2503.12117v3`):

1. **Resonance functions** (`complexResonance` and `realResonance`, Definition 4.1):
   $\tilde{\chi}_P(y) = \frac{1}{P} \sum_{j=0}^{P-1} e^{2\pi i y j}$ and
   $\chi_P(y) = \mathrm{Re}[\tilde{\chi}_P(y)] = \frac{1}{P} \sum_{j=0}^{P-1} \cos(2\pi y j)$.
2. **Fundamental properties** (Proposition 4.2): $1$-periodicity, unit peaks at integers,
   conjugate symmetry and evenness, boundedness by $1$ with saturation $|\tilde{\chi}_P(y)| = 1$
   iff $y \in \mathbb{Z}$ for $P \ge 2$, exact cancellation at non-integer rationals $n/P$
   ($P \nmid n$), indicator characterization at $k/P$, and continuity.
3. **Closed forms and Dirichlet kernel** (Section 4.3): geometric ratio and sine-ratio closed
   forms for $y \notin \mathbb{Z}$, integer limit $\lim_{y \to k} \tilde{\chi}_P(y) = 1$, and
   exact relation to the symmetric Dirichlet kernel $D_N(\theta)$.
4. **Geometric rotating-arrows model and DFT on $\mathbb{Z}/P\mathbb{Z}$** (Sections 4.4–4.5):
   unit-circle vector centroid representation and equivalence to the inverse discrete Fourier
   transform `ZMod.dft.symm` on `ZMod P`.

## Main declarations

* `complexResonance`, `realResonance`: complex and real resonance functions $\tilde{\chi}_P(y)$
  and $\chi_P(y)$ (Definition 4.1).
* `complexResonance_add_one`, `complexResonance_int`, `conj_complexResonance`,
  `norm_complexResonance_le_one`, `norm_complexResonance_eq_one_iff`,
  `complexResonance_int_div_eq_zero`, `complexResonance_int_div_eq_ite`,
  `continuous_complexResonance`: fundamental properties (Proposition 4.2).
* `complexResonance_eq_sin_div_sin`, `realResonance_eq_sin_div_sin_mul_cos`, `dirichletKernel`,
  `complexResonance_odd_eq_dirichletKernel`: sine-ratio closed forms and Dirichlet kernel link.
* `sum_stdAddChar_eq_mul_complexResonance`, `invDFT_one_eq_complexResonance`: discrete Fourier
  transform characterization on `ZMod P`.

## Source correspondence

* `main.tex` (`arXiv:2503.12117v3`, Sections 4.1–4.5):
  * `\label{def:resonance_functions}`, `\label{eq:def_chi_real}`:
    `complexResonance`, `realResonance`, `realResonance_eq_sum`.
  * `\label{prop:chi_properties}`: `complexResonance_add_one`, `complexResonance_int`,
    `conj_complexResonance`, `realResonance_neg`, `norm_complexResonance_le_one`,
    `norm_complexResonance_eq_one_iff`, `complexResonance_int_div_eq_zero`,
    `continuous_complexResonance`.
  * `\label{eq:chi_tilde_closed_form}`, `\label{eq:chi_real_closed_form}`:
    `complexResonance_eq_sin_div_sin`, `realResonance_eq_sin_div_sin_mul_cos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset
open scoped Real Topology

namespace Papers.arxiv_2503_12117

/-! ### 1. Definition of the Complex and Real Resonance Functions (Definition 4.1) -/

/-- The complex resonance function $\tilde{\chi}_P(y) = \frac{1}{P} \sum_{j=0}^{P-1} e^{2\pi i y j}$
for grid size `P : ℕ` and relative frequency `y : ℝ`. -/
def complexResonance (P : ℕ) (y : ℝ) : ℂ :=
  ((P : ℂ))⁻¹ * ∑ j ∈ Finset.range P, Complex.exp (2 * Real.pi * Complex.I * y * j)

/-- Definitional unfolding of `complexResonance`. -/
theorem complexResonance_def (P : ℕ) (y : ℝ) :
    complexResonance P y =
      ((P : ℂ))⁻¹ * ∑ j ∈ Finset.range P, Complex.exp (2 * Real.pi * Complex.I * y * j) :=
  rfl

/-- The real resonance function $\chi_P(y) = \mathrm{Re}[\tilde{\chi}_P(y)]$. -/
def realResonance (P : ℕ) (y : ℝ) : ℝ :=
  (complexResonance P y).re

/-- Definitional unfolding of `realResonance`. -/
theorem realResonance_def (P : ℕ) (y : ℝ) :
    realResonance P y = (complexResonance P y).re :=
  rfl

@[simp]
theorem complexResonance_zero_steps (y : ℝ) : complexResonance 0 y = 0 := by
  simp [complexResonance]

@[simp]
theorem realResonance_zero_steps (y : ℝ) : realResonance 0 y = 0 := by
  simp [realResonance]

@[simp]
theorem complexResonance_one (y : ℝ) : complexResonance 1 y = 1 := by
  simp [complexResonance]

@[simp]
theorem realResonance_one (y : ℝ) : realResonance 1 y = 1 := by
  simp [realResonance]

/-- Real cosine-sum formula for $\chi_P(y)$. -/
theorem realResonance_eq_sum (P : ℕ) (y : ℝ) :
    realResonance P y = ((P : ℝ))⁻¹ * ∑ j ∈ Finset.range P, Real.cos (2 * Real.pi * y * j) := by
  rw [realResonance_def, complexResonance_def, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : (2 : ℂ) * Real.pi * Complex.I * (y : ℂ) * (j : ℂ) =
      ((2 * Real.pi * y * (j : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-! ### 2. Fundamental Properties (Proposition 4.2) -/

private lemma cexp_two_pi_I_mul_int (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  have harg : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- Property 1a: $1$-periodicity of $\tilde{\chi}_P(y)$. -/
@[simp]
theorem complexResonance_add_one (P : ℕ) (y : ℝ) :
    complexResonance P (y + 1) = complexResonance P y := by
  simp only [complexResonance]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit : (2 : ℂ) * Real.pi * Complex.I * ((y + 1 : ℝ) : ℂ) * (j : ℂ) =
      (2 * Real.pi * Complex.I * (y : ℂ) * (j : ℂ)) +
        (2 * Real.pi * Complex.I * ((j : ℤ) : ℂ)) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, cexp_two_pi_I_mul_int, mul_one]

/-- Property 1a (real part): $1$-periodicity of $\chi_P(y)$. -/
@[simp]
theorem realResonance_add_one (P : ℕ) (y : ℝ) :
    realResonance P (y + 1) = realResonance P y := by
  simp [realResonance]

/-- Integer shift invariance of $\tilde{\chi}_P(y)$. -/
theorem complexResonance_add_int (P : ℕ) (y : ℝ) (k : ℤ) :
    complexResonance P (y + (k : ℝ)) = complexResonance P y := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : y + (((n : ℤ) + 1 : ℤ) : ℝ) = (y + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [h, complexResonance_add_one, ih]
  | pred n ih =>
    have h : y + ((-(n : ℤ) : ℤ) : ℝ) = (y + ((-(n : ℤ) - 1 : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [← ih, h, complexResonance_add_one]

/-- Integer shift invariance of $\chi_P(y)$. -/
theorem realResonance_add_int (P : ℕ) (y : ℝ) (k : ℤ) :
    realResonance P (y + (k : ℝ)) = realResonance P y := by
  simp [realResonance, complexResonance_add_int]

/-- Property 1b: full resonance $\tilde{\chi}_P(k) = 1$ at integers $k \in \mathbb{Z}$ for $P
\ge 1$. -/
@[simp]
theorem complexResonance_int {P : ℕ} (hP : 0 < P) (k : ℤ) :
    complexResonance P (k : ℝ) = 1 := by
  simp only [complexResonance]
  have hsum : ∑ j ∈ Finset.range P, Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (j : ℕ)) =
      (P : ℂ) := by
    have hterm : ∀ j ∈ Finset.range P,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (j : ℕ)) = 1 := by
      intro j _
      have harg : (2 : ℂ) * Real.pi * Complex.I * ((k : ℝ) : ℂ) * ((j : ℕ) : ℂ) =
          2 * Real.pi * Complex.I * (((k * (j : ℤ)) : ℤ) : ℂ) := by
        push_cast
        ring
      rw [harg, cexp_two_pi_I_mul_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hP.ne')]

/-- Property 1b (real part): $\chi_P(k) = 1$ at integers $k \in \mathbb{Z}$ for $P \ge 1$. -/
@[simp]
theorem realResonance_int {P : ℕ} (hP : 0 < P) (k : ℤ) :
    realResonance P (k : ℝ) = 1 := by
  simp [realResonance, complexResonance_int hP]

@[simp]
theorem complexResonance_zero {P : ℕ} (hP : 0 < P) : complexResonance P 0 = 1 := by
  simpa using complexResonance_int hP 0

@[simp]
theorem realResonance_zero {P : ℕ} (hP : 0 < P) : realResonance P 0 = 1 := by
  simpa using realResonance_int hP 0

/-- Property 2a: conjugate symmetry $\overline{\tilde{\chi}_P(y)} = \tilde{\chi}_P(-y)$. -/
@[simp]
theorem conj_complexResonance (P : ℕ) (y : ℝ) :
    starRingEnd ℂ (complexResonance P y) = complexResonance P (-y) := by
  simp only [complexResonance, map_mul, map_inv₀, map_ofNat, Complex.conj_natCast, map_sum,
    ← Complex.exp_conj]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- Property 2b: $\chi_P$ is an even function. -/
@[simp]
theorem realResonance_neg (P : ℕ) (y : ℝ) :
    realResonance P (-y) = realResonance P y := by
  rw [realResonance, ← conj_complexResonance, Complex.conj_re, realResonance]

private lemma norm_cexp_two_pi_I_mul (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  have harg : (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Property 3a: boundedness $|\tilde{\chi}_P(y)| \le 1$. -/
theorem norm_complexResonance_le_one {P : ℕ} (hP : 0 < P) (y : ℝ) :
    ‖complexResonance P y‖ ≤ 1 := by
  rw [complexResonance_def, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum :
      ‖∑ j ∈ Finset.range P, Complex.exp (2 * Real.pi * Complex.I * y * j)‖ ≤ (P : ℝ) := by
    calc
      ‖∑ j ∈ Finset.range P, Complex.exp (2 * Real.pi * Complex.I * y * j)‖
          ≤ ∑ j ∈ Finset.range P, ‖Complex.exp (2 * Real.pi * Complex.I * y * j)‖ :=
        norm_sum_le _ _
      _ = ∑ _j ∈ Finset.range P, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have harg : (2 : ℂ) * Real.pi * Complex.I * (y : ℂ) * (j : ℂ) =
            2 * Real.pi * Complex.I * ((y * (j : ℝ) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [harg, norm_cexp_two_pi_I_mul]
      _ = (P : ℝ) := by simp
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  rw [inv_mul_le_iff₀ hP_pos]
  linarith

/-- Property 3b: boundedness $|\chi_P(y)| \le 1$. -/
theorem abs_realResonance_le_one {P : ℕ} (hP : 0 < P) (y : ℝ) :
    |realResonance P y| ≤ 1 := by
  rw [realResonance_def]
  exact (Complex.abs_re_le_norm _).trans (norm_complexResonance_le_one hP y)

private lemma cexp_two_pi_I_eq_one_iff (y : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) = 1 ↔ ∃ k : ℤ, y = (k : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (2 * Real.pi * Complex.I : ℂ) * (y : ℂ) =
        (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
      calc
        (2 * Real.pi * Complex.I : ℂ) * (y : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
    exact Complex.ofReal_inj.mp (mul_left_cancel₀ hpi hmul)
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

private lemma norm_sum_unit_pow_eq_iff {r : ℂ} (hr : ‖r‖ = 1) {P : ℕ} (hP : 2 ≤ P) :
    ‖∑ j ∈ Finset.range P, r ^ j‖ = (P : ℝ) ↔ r = 1 := by
  constructor
  · intro hnorm
    have htail : ‖∑ j ∈ Finset.Ico 2 P, r ^ j‖ ≤ ((P - 2 : ℕ) : ℝ) := by
      calc
        ‖∑ j ∈ Finset.Ico 2 P, r ^ j‖ ≤ ∑ j ∈ Finset.Ico 2 P, ‖r ^ j‖ := norm_sum_le _ _
        _ = ∑ _j ∈ Finset.Ico 2 P, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_pow, hr, one_pow]
        _ = ((P - 2 : ℕ) : ℝ) := by simp
    have hsplit : ∑ j ∈ Finset.range P, r ^ j = (1 + r) + ∑ j ∈ Finset.Ico 2 P, r ^ j := by
      rw [Finset.sum_Ico_eq_sub (fun j : ℕ ↦ r ^ j) hP, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [pow_zero, pow_one]
      ring
    have htri : (P : ℝ) ≤ ‖1 + r‖ + ((P - 2 : ℕ) : ℝ) := by
      calc
        (P : ℝ) = ‖(1 + r) + ∑ j ∈ Finset.Ico 2 P, r ^ j‖ := by rw [← hsplit, hnorm]
        _ ≤ ‖1 + r‖ + ‖∑ j ∈ Finset.Ico 2 P, r ^ j‖ := norm_add_le _ _
        _ ≤ ‖1 + r‖ + ((P - 2 : ℕ) : ℝ) := add_le_add_right htail _
    have hP2 : ((P - 2 : ℕ) : ℝ) = (P : ℝ) - 2 := Nat.cast_sub hP
    have h1r : 2 ≤ ‖1 + r‖ := by linarith
    have hsq : ‖1 + r‖ ^ 2 = 2 + 2 * r.re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      have hnorm_sq : r.re * r.re + r.im * r.im = 1 := by
        have := congrArg (fun t : ℝ ↦ t ^ 2) hr
        rw [Complex.sq_norm, Complex.normSq_apply] at this
        simpa [sq] using this
      linarith
    have hre1 : r.re = 1 := by
      have hle : r.re ≤ 1 := by linarith [Complex.re_le_norm r]
      have hge : 4 ≤ ‖1 + r‖ ^ 2 := by nlinarith
      linarith
    have him0 : r.im = 0 := by
      have hnorm_sq : r.re * r.re + r.im * r.im = 1 := by
        have := congrArg (fun t : ℝ ↦ t ^ 2) hr
        rw [Complex.sq_norm, Complex.normSq_apply] at this
        simpa [sq] using this
      nlinarith
    exact Complex.ext hre1 him0
  · rintro rfl
    simp

/-- Property 3c: for $P \ge 2$, $|\tilde{\chi}_P(y)| = 1$ holds if and only if $y \in
\mathbb{Z}$. -/
theorem norm_complexResonance_eq_one_iff {P : ℕ} (hP : 2 ≤ P) (y : ℝ) :
    ‖complexResonance P y‖ = 1 ↔ ∃ k : ℤ, y = (k : ℝ) := by
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP0
  set r : ℂ := Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))
  have hr_norm : ‖r‖ = 1 := norm_cexp_two_pi_I_mul y
  have hpow : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (j : ℂ)) = r ^ j := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [complexResonance_def, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_eq_iff_eq_mul₀ hP_pos.ne', mul_one]
  simp_rw [hpow]
  rw [norm_sum_unit_pow_eq_iff hr_norm hP, cexp_two_pi_I_eq_one_iff]

/-- Strict interior bound $|\tilde{\chi}_P(y)| < 1$ when $P \ge 2$ and $y \notin \mathbb{Z}$. -/
theorem norm_complexResonance_lt_one {P : ℕ} (hP : 2 ≤ P) {y : ℝ} (hy : ∀ k : ℤ, y ≠ (k : ℝ)) :
    ‖complexResonance P y‖ < 1 := by
  have hP0 : 0 < P := lt_of_lt_of_le Nat.zero_lt_two hP
  refine lt_of_le_of_ne (norm_complexResonance_le_one hP0 y) ?_
  intro heq
  obtain ⟨k, hk⟩ := (norm_complexResonance_eq_one_iff hP y).mp heq
  exact hy k hk

/-- Geometric sum representation of $\tilde{\chi}_P(y)$ for $y \notin \mathbb{Z}$. -/
theorem complexResonance_eq_geom (P : ℕ) {y : ℝ} (hy : ∀ k : ℤ, y ≠ (k : ℝ)) :
    complexResonance P y =
      ((P : ℂ))⁻¹ *
        ((1 - Complex.exp (2 * Real.pi * Complex.I * P * y)) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * y))) := by
  rw [complexResonance_def]
  congr 1
  set r : ℂ := Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))
  have hr : r ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := (cexp_two_pi_I_eq_one_iff y).mp h1
    exact hy k hk
  have hpow : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (j : ℂ)) = r ^ j := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  rw [geom_sum_eq hr]
  have hrP : r ^ P = Complex.exp (2 * Real.pi * Complex.I * (P : ℂ) * (y : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hrP, ← neg_sub (1 : ℂ) (Complex.exp _), ← neg_sub (1 : ℂ) r, neg_div_neg_eq]

/-- Property 4a: rational cancellation $\tilde{\chi}_P(n/P) = 0$ when $P \nmid n$. -/
theorem complexResonance_int_div_eq_zero {P : ℕ} (hP : 0 < P) {n : ℤ} (hn : ¬ ((P : ℤ) ∣ n)) :
    complexResonance P ((n : ℝ) / (P : ℝ)) = 0 := by
  have hy : ∀ k : ℤ, (n : ℝ) / (P : ℝ) ≠ (k : ℝ) := by
    intro k hk
    have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    rw [div_eq_iff hP_ne] at hk
    have hint : n = (P : ℤ) * k := by
      exact_mod_cast (show (n : ℝ) = (P : ℝ) * (k : ℝ) by linarith)
    exact hn ⟨k, hint⟩
  rw [complexResonance_eq_geom P hy]
  have hP_ne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have harg : (2 : ℂ) * Real.pi * Complex.I * (P : ℂ) * (((n : ℝ) / (P : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (n : ℂ) := by
    push_cast
    field_simp
  rw [harg, cexp_two_pi_I_mul_int, sub_self, zero_div, mul_zero]

/-- Property 4b: rational cancellation $\chi_P(n/P) = 0$ when $P \nmid n$. -/
theorem realResonance_int_div_eq_zero {P : ℕ} (hP : 0 < P) {n : ℤ} (hn : ¬ ((P : ℤ) ∣ n)) :
    realResonance P ((n : ℝ) / (P : ℝ)) = 0 := by
  simp [realResonance, complexResonance_int_div_eq_zero hP hn]

/-- Divisibility-indicator form of $\tilde{\chi}_P(k/P)$ for $k \in \mathbb{Z}$. -/
theorem complexResonance_int_div_eq_ite {P : ℕ} (hP : 0 < P) (k : ℤ) :
    complexResonance P ((k : ℝ) / (P : ℝ)) = if (P : ℤ) ∣ k then 1 else 0 := by
  split_ifs with hdiv
  · rcases hdiv with ⟨l, rfl⟩
    have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    have hdiv_eq : (((P : ℤ) * l : ℤ) : ℝ) / (P : ℝ) = (l : ℝ) := by
      push_cast
      field_simp
    rw [hdiv_eq, complexResonance_int hP l]
  · exact complexResonance_int_div_eq_zero hP hdiv

/-- Divisibility-indicator form of $\chi_P(k/P)$ for $k \in \mathbb{Z}$. -/
theorem realResonance_int_div_eq_ite {P : ℕ} (hP : 0 < P) (k : ℤ) :
    realResonance P ((k : ℝ) / (P : ℝ)) = if (P : ℤ) ∣ k then 1 else 0 := by
  rw [realResonance, complexResonance_int_div_eq_ite hP k]
  split_ifs <;> simp

/-- Property 5a: continuity of $\tilde{\chi}_P$. -/
theorem continuous_complexResonance (P : ℕ) : Continuous (complexResonance P) := by
  unfold complexResonance
  fun_prop

/-- Property 5b: continuity of $\chi_P$. -/
theorem continuous_realResonance (P : ℕ) : Continuous (realResonance P) :=
  Complex.continuous_re.comp (continuous_complexResonance P)

/-! ### 3. Closed Forms and Connection to the Dirichlet Kernel (Section 4.3) -/

private lemma one_sub_cexp_two_mul_I (θ : ℝ) :
    1 - Complex.exp (2 * (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * (-2 * Complex.I * (Real.sin θ : ℂ)) := by
  have hexp_pos : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    simpa using Complex.exp_mul_I (θ : ℂ)
  have hexp_neg : Complex.exp (-((θ : ℂ) * Complex.I)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have h1 : -((θ : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [h1]
    simpa [Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using Complex.exp_mul_I ((-θ : ℝ) : ℂ)
  have h2 : Complex.exp (2 * (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    1 - Complex.exp (2 * (θ : ℂ) * Complex.I)
        = Complex.exp ((θ : ℂ) * Complex.I) *
            (Complex.exp (-((θ : ℂ) * Complex.I)) - Complex.exp ((θ : ℂ) * Complex.I)) := by
          rw [mul_sub, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, h2]
    _ = Complex.exp ((θ : ℂ) * Complex.I) * (-2 * Complex.I * (Real.sin θ : ℂ)) := by
          rw [hexp_pos, hexp_neg]
          ring

/-- Sine-ratio closed form for $\tilde{\chi}_P(y)$ when $y \notin \mathbb{Z}$. -/
theorem complexResonance_eq_sin_div_sin (P : ℕ) {y : ℝ} (hy : ∀ k : ℤ, y ≠ (k : ℝ)) :
    complexResonance P y =
      ((P : ℂ))⁻¹ * Complex.exp (Complex.I * Real.pi * ((P : ℝ) - 1) * y) *
        ((Real.sin (Real.pi * P * y) / Real.sin (Real.pi * y) : ℝ) : ℂ) := by
  rw [complexResonance_eq_geom P hy]
  have hsin_ne : (Real.sin (Real.pi * y) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sin_ne_zero_iff]
    intro m hm
    apply hy m
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have : Real.pi * y = Real.pi * (m : ℝ) := by linarith
    exact mul_left_cancel₀ hpi this
  have hnum_arg : (2 : ℂ) * Real.pi * Complex.I * (P : ℂ) * (y : ℂ) =
      2 * ((Real.pi * (P : ℝ) * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hden_arg : (2 : ℂ) * Real.pi * Complex.I * (y : ℂ) =
      2 * ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hnum_arg, hden_arg, one_sub_cexp_two_mul_I, one_sub_cexp_two_mul_I, Complex.ofReal_div]
  have h2I : (-2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hexp_ratio :
      Complex.exp (((Real.pi * (P : ℝ) * y : ℝ) : ℂ) * Complex.I) /
        Complex.exp (((Real.pi * y : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * Real.pi * ((P : ℝ) - 1) * (y : ℂ)) := by
    rw [← Complex.exp_sub]
    congr 1
    push_cast
    ring
  calc
    ((P : ℂ))⁻¹ *
        ((Complex.exp (((Real.pi * (P : ℝ) * y : ℝ) : ℂ) * Complex.I) *
            (-2 * Complex.I * (Real.sin (Real.pi * P * y) : ℂ))) /
          (Complex.exp (((Real.pi * y : ℝ) : ℂ) * Complex.I) *
            (-2 * Complex.I * (Real.sin (Real.pi * y) : ℂ))))
        = ((P : ℂ))⁻¹ *
            ((Complex.exp (((Real.pi * (P : ℝ) * y : ℝ) : ℂ) * Complex.I) /
                Complex.exp (((Real.pi * y : ℝ) : ℂ) * Complex.I)) *
              ((Real.sin (Real.pi * P * y) : ℂ) / (Real.sin (Real.pi * y) : ℂ))) := by
          congr 1
          field_simp
    _ = ((P : ℂ))⁻¹ * Complex.exp (Complex.I * Real.pi * ((P : ℝ) - 1) * y) *
          ((Real.sin (Real.pi * P * y) : ℂ) / (Real.sin (Real.pi * y) : ℂ)) := by
          rw [hexp_ratio]
          ring

/-- Sine-ratio closed form for $\chi_P(y)$ when $y \notin \mathbb{Z}$. -/
theorem realResonance_eq_sin_div_sin_mul_cos (P : ℕ) {y : ℝ}
    (hy : ∀ k : ℤ, y ≠ (k : ℝ)) :
    realResonance P y =
      ((P : ℝ))⁻¹ * (Real.sin (Real.pi * P * y) / Real.sin (Real.pi * y)) *
        Real.cos (Real.pi * ((P : ℝ) - 1) * y) := by
  rw [realResonance_def, complexResonance_eq_sin_div_sin P hy]
  set c : ℝ := ((P : ℝ))⁻¹ * (Real.sin (Real.pi * P * y) / Real.sin (Real.pi * y))
  have hexp_arg : Complex.I * Real.pi * ((P : ℝ) - 1) * (y : ℂ) =
      ((Real.pi * ((P : ℝ) - 1) * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hprod :
      ((P : ℂ))⁻¹ * Complex.exp (Complex.I * Real.pi * ((P : ℝ) - 1) * (y : ℂ)) *
        ((Real.sin (Real.pi * P * y) / Real.sin (Real.pi * y) : ℝ) : ℂ) =
      (c : ℂ) * Complex.exp (((Real.pi * ((P : ℝ) - 1) * y : ℝ) : ℂ) * Complex.I) := by
    rw [hexp_arg]
    simp only [c, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_div]
    ring
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Limit $\lim_{y \to k} \tilde{\chi}_P(y) = 1$ at integers $k \in \mathbb{Z}$ for $P \ge 1$. -/
theorem tendsto_complexResonance_int {P : ℕ} (hP : 0 < P) (k : ℤ) :
    Tendsto (complexResonance P) (𝓝 (k : ℝ)) (𝓝 1) := by
  have hcont : ContinuousAt (complexResonance P) (k : ℝ) :=
    (continuous_complexResonance P).continuousAt
  rw [ContinuousAt, complexResonance_int hP k] at hcont
  exact hcont

/-- The symmetric Dirichlet kernel $D_N(\theta) = \sum_{n=-N}^N e^{i n \theta}$
(Section 4.3). -/
def dirichletKernel (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))

/-- Odd-grid relation between $\tilde{\chi}_{2N+1}(y)$ and the symmetric Dirichlet kernel
$D_N(2\pi y)$: $(2N + 1) \tilde{\chi}_{2N+1}(y) = e^{2\pi i N y} D_N(2\pi y)$. -/
theorem complexResonance_odd_eq_dirichletKernel (N : ℕ) (y : ℝ) :
    ((2 * N + 1 : ℂ)) * complexResonance (2 * N + 1) y =
      Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) * (y : ℂ)) *
        dirichletKernel N (2 * Real.pi * y) := by
  have hne : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((2 * N + 1 : ℕ) : ℂ) = 2 * (N : ℂ) + 1 := by push_cast; ring
  rw [← hcast, complexResonance_def, mul_inv_cancel_left₀ hne, dirichletKernel, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ (j : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    have hj_lt : j < 2 * N + 1 := Finset.mem_range.mp hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
    refine ⟨(n + (N : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

/-! ### 4. Rotating Arrows Model and DFT on `ZMod P` (Sections 4.4–4.5) -/

/-- The $j$-th rotating unit vector $z_j = e^{2\pi i y j}$ in the complex plane (Section 4.4). -/
def unitArrow (y : ℝ) (j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * y * j)

@[simp]
theorem norm_unitArrow_eq_one (y : ℝ) (j : ℕ) : ‖unitArrow y j‖ = 1 := by
  unfold unitArrow
  have harg : (2 : ℂ) * Real.pi * Complex.I * (y : ℂ) * (j : ℂ) =
      2 * Real.pi * Complex.I * ((y * (j : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, norm_cexp_two_pi_I_mul]

/-- Successive arrows rotate by $e^{2\pi i y}$: $z_{j+1} = e^{2\pi i y} z_j$. -/
theorem unitArrow_succ (y : ℝ) (j : ℕ) :
    unitArrow y (j + 1) = Complex.exp (2 * Real.pi * Complex.I * y) * unitArrow y j := by
  unfold unitArrow
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- $\tilde{\chi}_P(y)$ is the centroid of the $P$ rotating unit arrows $z_0, \dots, z_{P-1}$. -/
theorem complexResonance_eq_avg_unitArrow (P : ℕ) (y : ℝ) :
    complexResonance P y = ((P : ℂ))⁻¹ * ∑ j ∈ Finset.range P, unitArrow y j :=
  rfl

/-- Character-sum identity on `ZMod P` (Section 4.5):
$\sum_{j \in \mathbb{Z}/P\mathbb{Z}} \psi_k(j) = P \tilde{\chi}_P(k/P)$. -/
theorem sum_stdAddChar_eq_mul_complexResonance {P : ℕ} [NeZero P] (k : ℤ) :
    ∑ j : ZMod P, ZMod.stdAddChar ((k : ZMod P) * j) =
      (P : ℂ) * complexResonance P ((k : ℝ) / (P : ℝ)) := by
  have hP_ne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  rw [complexResonance_def, mul_inv_cancel_left₀ hP_ne, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (ZMod.finEquiv P).toEquiv.symm _ _ fun j ↦ ?_
  have hj : (((ZMod.finEquiv P).toEquiv.symm j).val : ZMod P) = j := by
    cases P with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ n => exact ZMod.natCast_zmod_val j
  have hcast : ((k : ZMod P) * j) =
      (((k * (((ZMod.finEquiv P).toEquiv.symm j).val : ℤ)) : ℤ) : ZMod P) := by
    conv_lhs => rw [← hj]
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp

/-- Inverse discrete Fourier transform (`ZMod.dft.symm`) of the constant sequence $1$ on `ZMod P`
equals $\tilde{\chi}_P(k/P)$ (Section 4.5). -/
theorem invDFT_one_eq_complexResonance {P : ℕ} [NeZero P] (k : ℤ) :
    ZMod.dft.symm (fun _ : ZMod P ↦ (1 : ℂ)) (k : ZMod P) =
      complexResonance P ((k : ℝ) / (P : ℝ)) := by
  have hP_ne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  rw [ZMod.invDFT_apply]
  simp only [smul_eq_mul, mul_one, mul_comm _ (k : ZMod P)]
  rw [sum_stdAddChar_eq_mul_complexResonance k, inv_mul_cancel_left₀ hP_ne]

end Papers.arxiv_2503_12117
