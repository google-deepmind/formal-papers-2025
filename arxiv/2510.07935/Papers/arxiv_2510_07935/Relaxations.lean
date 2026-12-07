module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diego García-Pérez, Emilio Parrado-Hernández,
John Shawe-Taylor, "Some theoretical improvements on the tightness of PAC-Bayes risk certificates
for neural networks", arXiv:2510.07935 (v2), https://arxiv.org/abs/2510.07935v2. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_07935.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closed-Form PAC-Bayes Relaxations, Bernoulli KL Lower Bounds, and Inversions

This module formalizes the closed-form PAC-Bayes risk bounds, Bernoulli Kullback–Leibler lower
bounds, and closed-form inversion equivalences from Sections 2.1 and 3 and Appendix A of
Diego García-Pérez, Emilio Parrado-Hernández, and John Shawe-Taylor, *"Some theoretical
improvements on the tightness of PAC-Bayes risk certificates for neural networks"*
(`arXiv:2510.07935v2`):

1. **Five closed-form bound functions and corresponding KL lower bounds**:
   - Classic Pinsker: `classicPinskerBound` ($p + \sqrt{K/2}$, Eq. (3)),
   - Refined Pinsker / PAC-Bayes-quadratic (PBQ): `refinedPinskerBound` and
     `refinedPinskerLowerBound` (Eq. (4)),
   - Tolstikhin–Seldin (TS): `tolstikhinSeldinBound` and `tolstikhinSeldinLowerBound` (Eq. (5)),
   - Tighter Refined Pinsker (TRP): `tighterRefinedPinskerBound` and `trpLowerBound`
     (Theorem 3.1, Eq. (6)),
   - Refined Tolstikhin–Seldin (RTS): `refinedTolstikhinSeldinBound` and `rtsLowerBound`
     (Theorem 3.2, Eq. (7)).
2. **Bernoulli KL lower bounds (Appendix A and Section 2.1)**:
   - Mean Value Theorem proofs of `trpLowerBound_le_binaryKLDiv` (Theorem 3.1) and
     `rtsLowerBound_le_binaryKLDiv` (Theorem 3.2) for $0 < p \le q < 1$ using
     `hasDerivAt_binaryKLDiv_right`, plus extensions to the $p = 0$ boundary,
   - Deductions of Classic Pinsker (`two_mul_sq_sub_le_binaryKLDiv`), PBQ
     (`refinedPinskerLowerBound_le_binaryKLDiv`), and TS
     (`tolstikhinSeldinLowerBound_le_binaryKLDiv`).
3. **Closed-form inversions and upper bounds on $\mathrm{kl}^{-1}(p, K)$**:
   - Exact equivalence characterizations between the $K$-lower-bound and $q$-upper-bound forms,
   - Upper bounds `binaryKLInv_le_*` on `binaryKLInv` for all $p \in [0, 1]$ and $K \ge 0$.

## Main declarations

* `Papers.arxiv_2510_07935.classicPinskerBound`,
  `Papers.arxiv_2510_07935.refinedPinskerLowerBound`,
  `Papers.arxiv_2510_07935.refinedPinskerBound`,
  `Papers.arxiv_2510_07935.tolstikhinSeldinLowerBound`,
  `Papers.arxiv_2510_07935.tolstikhinSeldinBound`,
  `Papers.arxiv_2510_07935.trpLowerBound`,
  `Papers.arxiv_2510_07935.tighterRefinedPinskerBound`,
  `Papers.arxiv_2510_07935.rtsLowerBound`,
  `Papers.arxiv_2510_07935.refinedTolstikhinSeldinBound`
* `Papers.arxiv_2510_07935.trpLowerBound_le_binaryKLDiv`,
  `Papers.arxiv_2510_07935.rtsLowerBound_le_binaryKLDiv`,
  `Papers.arxiv_2510_07935.two_mul_sq_sub_le_binaryKLDiv`,
  `Papers.arxiv_2510_07935.refinedPinskerLowerBound_le_binaryKLDiv`,
  `Papers.arxiv_2510_07935.tolstikhinSeldinLowerBound_le_binaryKLDiv`
* `Papers.arxiv_2510_07935.two_mul_sq_sub_le_iff_le_classicPinskerBound`,
  `Papers.arxiv_2510_07935.refinedPinskerLowerBound_le_iff_le_refinedPinskerBound`,
  `Papers.arxiv_2510_07935.trpLowerBound_le_iff_le_tighterRefinedPinskerBound`,
  `Papers.arxiv_2510_07935.rtsLowerBound_le_iff_le_refinedTolstikhinSeldinBound`,
  `Papers.arxiv_2510_07935.tolstikhinSeldinLowerBound_le_iff_le_tolstikhinSeldinBound`
* `Papers.arxiv_2510_07935.binaryKLInv_le_classicPinskerBound`,
  `Papers.arxiv_2510_07935.binaryKLInv_le_refinedPinskerBound`,
  `Papers.arxiv_2510_07935.binaryKLInv_le_tolstikhinSeldinBound`,
  `Papers.arxiv_2510_07935.binaryKLInv_le_tighterRefinedPinskerBound`,
  `Papers.arxiv_2510_07935.binaryKLInv_le_refinedTolstikhinSeldinBound`

## Source correspondence

* Section 2.1 (`\label{subsection: inequalities}`, `inputs/sec2_1.tex`):
  `\label{eq: classic_pinsker}`,
  `\label{subsect: TS bound}`.
* Section 3.1 (`inputs/sec3_1.tex`): `\label{thm: TRP ineq}`, `\label{eq: TRP1}`.
* Section 3.2 (`inputs/sec3_2.tex`): `\label{eq: TRP2}`, `\label{thm: rts}`.
* Appendix A (`\label{appendix: proofs}`, `main.tex` lines 206–258): Mean Value Theorem proofs
  of `trpLowerBound_le_binaryKLDiv` and `rtsLowerBound_le_binaryKLDiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07935

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal unitInterval

/-! ### Closed-form bound functions and KL lower bounds -/

section BoundFunctions

/-- Classic Pinsker upper bound $p + \sqrt{K / 2}$ on the true risk given empirical risk $p$
and PAC-Bayes penalty $K$. -/
noncomputable def classicPinskerBound (p K : ℝ) : ℝ :=
  p + Real.sqrt (K / 2)

/-- Definitional unfolding of `classicPinskerBound`. -/
theorem classicPinskerBound_def (p K : ℝ) :
    classicPinskerBound p K = p + Real.sqrt (K / 2) := by rfl

@[simp, grind =]
theorem classicPinskerBound_zero_right (p : ℝ) : classicPinskerBound p 0 = p := by
  simp [classicPinskerBound_def]

/-- The classic Pinsker bound is always at least $p$. -/
theorem le_classicPinskerBound (p K : ℝ) : p ≤ classicPinskerBound p K := by
  rw [classicPinskerBound_def]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

/-- Monotonicity of `classicPinskerBound` in $p$. -/
theorem classicPinskerBound_mono_left {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) (K : ℝ) :
    classicPinskerBound p₁ K ≤ classicPinskerBound p₂ K := by
  rw [classicPinskerBound_def, classicPinskerBound_def]
  gcongr

/-- Monotonicity of `classicPinskerBound` in $K$. -/
theorem classicPinskerBound_mono_right (p : ℝ) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    classicPinskerBound p K₁ ≤ classicPinskerBound p K₂ := by
  rw [classicPinskerBound_def, classicPinskerBound_def]
  gcongr

/-- Refined Pinsker (PBQ) lower bound $\frac{(q - p)^2}{2q}$ on $\mathrm{kl}(p \Vert q)$. -/
noncomputable def refinedPinskerLowerBound (p q : ℝ) : ℝ :=
  (q - p) ^ 2 / (2 * q)

/-- Definitional unfolding of `refinedPinskerLowerBound`. -/
theorem refinedPinskerLowerBound_def (p q : ℝ) :
    refinedPinskerLowerBound p q = (q - p) ^ 2 / (2 * q) := by rfl

@[simp, grind =]
theorem refinedPinskerLowerBound_self (p : ℝ) : refinedPinskerLowerBound p p = 0 := by
  simp [refinedPinskerLowerBound_def]

/-- Nonnegativity of `refinedPinskerLowerBound p q` for $q \ge 0$. -/
theorem refinedPinskerLowerBound_nonneg (p : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ refinedPinskerLowerBound p q := by
  rw [refinedPinskerLowerBound_def]
  exact div_nonneg (sq_nonneg _) (by linarith)

/-- Refined Pinsker / PAC-Bayes-quadratic (PBQ) upper bound
$\left(\sqrt{p + K/2} + \sqrt{K/2}\right)^2$. -/
noncomputable def refinedPinskerBound (p K : ℝ) : ℝ :=
  (Real.sqrt (p + K / 2) + Real.sqrt (K / 2)) ^ 2

/-- Definitional unfolding of `refinedPinskerBound`. -/
theorem refinedPinskerBound_def (p K : ℝ) :
    refinedPinskerBound p K = (Real.sqrt (p + K / 2) + Real.sqrt (K / 2)) ^ 2 := by rfl

/-- Expanded algebraic identity
$\left(\sqrt{p + K/2} + \sqrt{K/2}\right)^2 = p + K + \sqrt{2pK + K^2}$ for $p \ge 0$ and
$K \ge 0$. -/
theorem refinedPinskerBound_eq_add_sqrt {p K : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K) :
    refinedPinskerBound p K = p + K + Real.sqrt (2 * p * K + K ^ 2) := by
  rw [refinedPinskerBound_def]
  have h1 : 0 ≤ p + K / 2 := by linarith
  have h2 : 0 ≤ K / 2 := by linarith
  have hsqrt : 2 * (Real.sqrt (p + K / 2) * Real.sqrt (K / 2)) =
      Real.sqrt (2 * p * K + K ^ 2) := by
    calc 2 * (Real.sqrt (p + K / 2) * Real.sqrt (K / 2))
        = Real.sqrt (2 ^ 2) * Real.sqrt ((p + K / 2) * (K / 2)) := by
            rw [Real.sqrt_sq (by norm_num), Real.sqrt_mul h1]
      _ = Real.sqrt (2 ^ 2 * ((p + K / 2) * (K / 2))) :=
            (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt (2 * p * K + K ^ 2) := by
            congr 1
            ring
  calc (Real.sqrt (p + K / 2) + Real.sqrt (K / 2)) ^ 2
      = Real.sqrt (p + K / 2) ^ 2 + Real.sqrt (K / 2) ^ 2 +
          2 * (Real.sqrt (p + K / 2) * Real.sqrt (K / 2)) := by ring
    _ = (p + K / 2) + (K / 2) + Real.sqrt (2 * p * K + K ^ 2) := by
          rw [Real.sq_sqrt h1, Real.sq_sqrt h2, hsqrt]
    _ = p + K + Real.sqrt (2 * p * K + K ^ 2) := by ring

@[simp, grind =]
theorem refinedPinskerBound_zero_right {p : ℝ} (hp : 0 ≤ p) : refinedPinskerBound p 0 = p := by
  rw [refinedPinskerBound_eq_add_sqrt hp le_rfl]
  simp

/-- For $K \ge 0$, `refinedPinskerBound p K` is at least $p$. -/
theorem le_refinedPinskerBound (p : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    p ≤ refinedPinskerBound p K := by
  by_cases hp : 0 ≤ p
  · rw [refinedPinskerBound_eq_add_sqrt hp hK]
    linarith [Real.sqrt_nonneg (2 * p * K + K ^ 2)]
  · rw [refinedPinskerBound_def]
    exact (le_of_not_ge hp).trans (sq_nonneg _)

/-- Monotonicity of `refinedPinskerBound` in $p$. -/
theorem refinedPinskerBound_mono_left {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) (K : ℝ) :
    refinedPinskerBound p₁ K ≤ refinedPinskerBound p₂ K := by
  rw [refinedPinskerBound_def, refinedPinskerBound_def]
  gcongr

/-- Monotonicity of `refinedPinskerBound` in $K$. -/
theorem refinedPinskerBound_mono_right (p : ℝ) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    refinedPinskerBound p K₁ ≤ refinedPinskerBound p K₂ := by
  rw [refinedPinskerBound_def, refinedPinskerBound_def]
  gcongr

/-- Tolstikhin–Seldin (TS) lower bound $\frac{2q - p - \sqrt{4qp - 3p^2}}{4}$ on
$\mathrm{kl}(p \Vert q)$. -/
noncomputable def tolstikhinSeldinLowerBound (p q : ℝ) : ℝ :=
  (2 * q - p - Real.sqrt (4 * q * p - 3 * p ^ 2)) / 4

/-- Definitional unfolding of `tolstikhinSeldinLowerBound`. -/
theorem tolstikhinSeldinLowerBound_def (p q : ℝ) :
    tolstikhinSeldinLowerBound p q = (2 * q - p - Real.sqrt (4 * q * p - 3 * p ^ 2)) / 4 := by rfl

@[simp, grind =]
theorem tolstikhinSeldinLowerBound_self {p : ℝ} (hp : 0 ≤ p) :
    tolstikhinSeldinLowerBound p p = 0 := by
  rw [tolstikhinSeldinLowerBound_def,
    show 4 * p * p - 3 * p ^ 2 = p ^ 2 by ring, Real.sqrt_sq hp]
  ring

/-- Nonnegativity of `tolstikhinSeldinLowerBound p q` for $0 \le p \le q$. -/
theorem tolstikhinSeldinLowerBound_nonneg {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    0 ≤ tolstikhinSeldinLowerBound p q := by
  rw [tolstikhinSeldinLowerBound_def]
  have hsq : Real.sqrt (4 * q * p - 3 * p ^ 2) ≤ 2 * q - p := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (q - p)]
  linarith

/-- Tolstikhin–Seldin (TS) upper bound $p + 2K + \sqrt{2pK}$. -/
noncomputable def tolstikhinSeldinBound (p K : ℝ) : ℝ :=
  p + 2 * K + Real.sqrt (2 * p * K)

/-- Definitional unfolding of `tolstikhinSeldinBound`. -/
theorem tolstikhinSeldinBound_def (p K : ℝ) :
    tolstikhinSeldinBound p K = p + 2 * K + Real.sqrt (2 * p * K) := by rfl

@[simp, grind =]
theorem tolstikhinSeldinBound_zero_right (p : ℝ) : tolstikhinSeldinBound p 0 = p := by
  simp [tolstikhinSeldinBound_def]

/-- For $K \ge 0$, `tolstikhinSeldinBound p K` is at least $p$. -/
theorem le_tolstikhinSeldinBound (p : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    p ≤ tolstikhinSeldinBound p K := by
  rw [tolstikhinSeldinBound_def]
  linarith [Real.sqrt_nonneg (2 * p * K)]

/-- Monotonicity of `tolstikhinSeldinBound` in $p$ for $K \ge 0$. -/
theorem tolstikhinSeldinBound_mono_left {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) {K : ℝ} (hK : 0 ≤ K) :
    tolstikhinSeldinBound p₁ K ≤ tolstikhinSeldinBound p₂ K := by
  rw [tolstikhinSeldinBound_def, tolstikhinSeldinBound_def]
  gcongr

/-- Monotonicity of `tolstikhinSeldinBound` in $K$ for $p \ge 0$. -/
theorem tolstikhinSeldinBound_mono_right {p : ℝ} (hp : 0 ≤ p) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    tolstikhinSeldinBound p K₁ ≤ tolstikhinSeldinBound p K₂ := by
  rw [tolstikhinSeldinBound_def, tolstikhinSeldinBound_def]
  gcongr

/-- Tighter Refined Pinsker (TRP) lower bound $\frac{(q - p)^2}{2q(1 - p)}$ on
$\mathrm{kl}(p \Vert q)$. -/
noncomputable def trpLowerBound (p q : ℝ) : ℝ :=
  (q - p) ^ 2 / (2 * q * (1 - p))

/-- Definitional unfolding of `trpLowerBound`. -/
theorem trpLowerBound_def (p q : ℝ) :
    trpLowerBound p q = (q - p) ^ 2 / (2 * q * (1 - p)) := by rfl

@[simp, grind =]
theorem trpLowerBound_self (p : ℝ) : trpLowerBound p p = 0 := by
  simp [trpLowerBound_def]

/-- Relationship between `trpLowerBound` and `refinedPinskerLowerBound`. -/
theorem trpLowerBound_eq_refinedPinskerLowerBound_div (p q : ℝ) :
    trpLowerBound p q = refinedPinskerLowerBound p q / (1 - p) := by
  rw [trpLowerBound_def, refinedPinskerLowerBound_def, div_div]

/-- Nonnegativity of `trpLowerBound p q` for $p \le 1$ and $0 \le q$. -/
theorem trpLowerBound_nonneg {p q : ℝ} (hp : p ≤ 1) (hq : 0 ≤ q) :
    0 ≤ trpLowerBound p q := by
  rw [trpLowerBound_def]
  have hden : 0 ≤ 2 * q * (1 - p) := by nlinarith
  exact div_nonneg (sq_nonneg _) hden

/-- Tighter Refined Pinsker (TRP) upper bound
$\left(\sqrt{p + \frac{K(1 - p)}{2}} + \sqrt{\frac{K(1 - p)}{2}}\right)^2$. -/
noncomputable def tighterRefinedPinskerBound (p K : ℝ) : ℝ :=
  (Real.sqrt (p + K * (1 - p) / 2) + Real.sqrt (K * (1 - p) / 2)) ^ 2

/-- Definitional unfolding of `tighterRefinedPinskerBound`. -/
theorem tighterRefinedPinskerBound_def (p K : ℝ) :
    tighterRefinedPinskerBound p K =
      (Real.sqrt (p + K * (1 - p) / 2) + Real.sqrt (K * (1 - p) / 2)) ^ 2 := by rfl

/-- Reduction of `tighterRefinedPinskerBound p K` to `refinedPinskerBound p (K * (1 - p))`. -/
theorem tighterRefinedPinskerBound_eq_refinedPinskerBound_mul (p K : ℝ) :
    tighterRefinedPinskerBound p K = refinedPinskerBound p (K * (1 - p)) := by
  rw [tighterRefinedPinskerBound_def, refinedPinskerBound_def]

/-- Expanded algebraic identity for `tighterRefinedPinskerBound`:
$\left(\sqrt{p + K(1-p)/2} + \sqrt{K(1-p)/2}\right)^2 =
p + (1 - p) K + \sqrt{2p(1 - p)K + K^2(1 - p)^2}$ for $p \in [0, 1]$ and $K \ge 0$. -/
theorem tighterRefinedPinskerBound_eq_add_sqrt {p K : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 0 ≤ K) :
    tighterRefinedPinskerBound p K =
      p + (1 - p) * K + Real.sqrt (2 * p * (1 - p) * K + K ^ 2 * (1 - p) ^ 2) := by
  rw [tighterRefinedPinskerBound_eq_refinedPinskerBound_mul,
    refinedPinskerBound_eq_add_sqrt hp0 (mul_nonneg hK (sub_nonneg.mpr hp1))]
  congr 1
  · ring
  · congr 1
    ring

@[simp, grind =]
theorem tighterRefinedPinskerBound_zero_right {p : ℝ} (hp : 0 ≤ p) :
    tighterRefinedPinskerBound p 0 = p := by
  rw [tighterRefinedPinskerBound_eq_refinedPinskerBound_mul, zero_mul,
    refinedPinskerBound_zero_right hp]

@[simp, grind =]
theorem tighterRefinedPinskerBound_one_left (K : ℝ) :
    tighterRefinedPinskerBound 1 K = 1 := by
  simp [tighterRefinedPinskerBound_def]

/-- For $K \ge 0$ and $p \le 1$, `tighterRefinedPinskerBound p K` is at least $p$. -/
theorem le_tighterRefinedPinskerBound {p K : ℝ} (hp : p ≤ 1) (hK : 0 ≤ K) :
    p ≤ tighterRefinedPinskerBound p K := by
  rw [tighterRefinedPinskerBound_eq_refinedPinskerBound_mul]
  exact le_refinedPinskerBound p (mul_nonneg hK (sub_nonneg.mpr hp))

/-- Monotonicity of `tighterRefinedPinskerBound` in $K$ for $p \le 1$. -/
theorem tighterRefinedPinskerBound_mono_right {p : ℝ} (hp : p ≤ 1) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    tighterRefinedPinskerBound p K₁ ≤ tighterRefinedPinskerBound p K₂ := by
  rw [tighterRefinedPinskerBound_eq_refinedPinskerBound_mul,
    tighterRefinedPinskerBound_eq_refinedPinskerBound_mul]
  exact refinedPinskerBound_mono_right p (mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hp))

/-- Refined Tolstikhin–Seldin (RTS) lower bound $q - \sqrt{2qp - p^2}$ on
$\mathrm{kl}(p \Vert q)$. -/
noncomputable def rtsLowerBound (p q : ℝ) : ℝ :=
  q - Real.sqrt (2 * q * p - p ^ 2)

/-- Definitional unfolding of `rtsLowerBound`. -/
theorem rtsLowerBound_def (p q : ℝ) :
    rtsLowerBound p q = q - Real.sqrt (2 * q * p - p ^ 2) := by rfl

@[simp, grind =]
theorem rtsLowerBound_self {p : ℝ} (hp : 0 ≤ p) : rtsLowerBound p p = 0 := by
  rw [rtsLowerBound_def, show 2 * p * p - p ^ 2 = p ^ 2 by ring, Real.sqrt_sq hp, sub_self]

/-- Nonnegativity of `rtsLowerBound p q` for $0 \le p \le q$. -/
theorem rtsLowerBound_nonneg {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    0 ≤ rtsLowerBound p q := by
  rw [rtsLowerBound_def]
  have hsq : Real.sqrt (2 * q * p - p ^ 2) ≤ q := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (q - p)]
  linarith

/-- Refined Tolstikhin–Seldin (RTS) upper bound $p + K + \sqrt{2pK}$. -/
noncomputable def refinedTolstikhinSeldinBound (p K : ℝ) : ℝ :=
  p + K + Real.sqrt (2 * p * K)

/-- Definitional unfolding of `refinedTolstikhinSeldinBound`. -/
theorem refinedTolstikhinSeldinBound_def (p K : ℝ) :
    refinedTolstikhinSeldinBound p K = p + K + Real.sqrt (2 * p * K) := by rfl

@[simp, grind =]
theorem refinedTolstikhinSeldinBound_zero_right (p : ℝ) :
    refinedTolstikhinSeldinBound p 0 = p := by
  simp [refinedTolstikhinSeldinBound_def]

/-- For $K \ge 0$, `refinedTolstikhinSeldinBound p K` is at least $p$. -/
theorem le_refinedTolstikhinSeldinBound (p : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    p ≤ refinedTolstikhinSeldinBound p K := by
  rw [refinedTolstikhinSeldinBound_def]
  linarith [Real.sqrt_nonneg (2 * p * K)]

/-- Monotonicity of `refinedTolstikhinSeldinBound` in $p$ for $K \ge 0$. -/
theorem refinedTolstikhinSeldinBound_mono_left {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) {K : ℝ} (hK : 0 ≤ K) :
    refinedTolstikhinSeldinBound p₁ K ≤ refinedTolstikhinSeldinBound p₂ K := by
  rw [refinedTolstikhinSeldinBound_def, refinedTolstikhinSeldinBound_def]
  gcongr

/-- Monotonicity of `refinedTolstikhinSeldinBound` in $K$ for $p \ge 0$. -/
theorem refinedTolstikhinSeldinBound_mono_right {p : ℝ} (hp : 0 ≤ p) {K₁ K₂ : ℝ}
    (hK : K₁ ≤ K₂) :
    refinedTolstikhinSeldinBound p K₁ ≤ refinedTolstikhinSeldinBound p K₂ := by
  rw [refinedTolstikhinSeldinBound_def, refinedTolstikhinSeldinBound_def]
  gcongr

end BoundFunctions

/-! ### Bernoulli KL lower bounds (Appendix A and Section 2.1) -/

section KLLowerBounds

private lemma nonneg_at_right_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hg0 : g 0 = 0) (hcont : ContinuousOn g (Icc 0 b))
    (hderiv : ∀ x ∈ Ioo 0 b, HasDerivAt g (g' x) x)
    (hnonneg : ∀ x ∈ Ioo 0 b, 0 ≤ g' x) : 0 ≤ g b := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hb hcont hderiv
  have hgb : g b = b * g' ξ := by
    rw [hslope, hg0, sub_zero, sub_zero, mul_div_cancel₀ _ hb.ne']
  rw [hgb]
  exact mul_nonneg hb.le (hnonneg ξ hξ)

/-- **Theorem 3.1** (`\label{thm: TRP ineq}`, Appendix A): lower bound
$\frac{(q - p)^2}{2q(1 - p)} \le \mathrm{kl}(p \Vert q)$ for $0 < p \le q < 1$. -/
theorem trpLowerBound_le_binaryKLDiv {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    trpLowerBound p q ≤ binaryKLDiv p q := by
  rcases hpq.eq_or_lt with rfl | hpq_lt
  · simp
  · have hΔ : 0 < q - p := sub_pos.mpr hpq_lt
    have hp1 : 0 < 1 - p := sub_pos.mpr (hpq_lt.trans hq)
    let g : ℝ → ℝ := fun x ↦ binaryKLDiv p (p + x) - trpLowerBound p (p + x)
    let g' : ℝ → ℝ := fun x ↦
      ((1 - p) / (1 - p - x) - p / (p + x)) -
        (x / ((1 - p) * (p + x)) - x ^ 2 / (2 * (1 - p) * (p + x) ^ 2))
    have hg_deriv : ∀ x ∈ Icc 0 (q - p), HasDerivAt g (g' x) x := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hx_le : x ≤ q - p := hx.2
      have hpx_pos : 0 < p + x := by linarith
      have hpx_lt : p + x < 1 := by linarith
      have h1px_pos : 0 < 1 - p - x := by linarith
      have hkl : HasDerivAt (fun t ↦ binaryKLDiv p (p + t))
          ((1 - p) / (1 - p - x) - p / (p + x)) x := by
        have hcomp := (hasDerivAt_binaryKLDiv_right p hpx_pos hpx_lt).comp x
          ((hasDerivAt_id x).const_add p)
        simpa only [Function.comp_def, sub_sub, mul_one] using hcomp
      have hden_deriv : HasDerivAt (fun t ↦ 2 * (p + t) * (1 - p)) (2 * (1 - p)) x := by
        have hlin := ((hasDerivAt_id x).const_add p).const_mul (2 : ℝ)
        simpa using hlin.mul_const (1 - p)
      have hnum_deriv : HasDerivAt (fun t ↦ t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have htrp_raw : HasDerivAt (fun t ↦ t ^ 2 / (2 * (p + t) * (1 - p)))
          ((2 * x * (2 * (p + x) * (1 - p)) - x ^ 2 * (2 * (1 - p))) /
            (2 * (p + x) * (1 - p)) ^ 2) x :=
        hnum_deriv.div hden_deriv (by positivity)
      have htrp_val :
          (2 * x * (2 * (p + x) * (1 - p)) - x ^ 2 * (2 * (1 - p))) /
            (2 * (p + x) * (1 - p)) ^ 2 =
            x / ((1 - p) * (p + x)) - x ^ 2 / (2 * (1 - p) * (p + x) ^ 2) := by
        field_simp [hpx_pos.ne', hp1.ne']
      have htrp : HasDerivAt (fun t ↦ trpLowerBound p (p + t))
          (x / ((1 - p) * (p + x)) - x ^ 2 / (2 * (1 - p) * (p + x) ^ 2)) x := by
        refine (htrp_val ▸ htrp_raw).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [trpLowerBound_def, add_sub_cancel_left]
      exact hkl.sub htrp
    have hg_nonneg : ∀ x ∈ Ioo 0 (q - p), 0 ≤ g' x := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx_lt : x < q - p := hx.2
      have hpx_pos : 0 < p + x := by linarith
      have h1px_pos : 0 < 1 - p - x := by linarith
      have hsplit : g' x =
          x ^ 2 / ((1 - p - x) * (1 - p) * (p + x)) +
            x ^ 2 / (2 * (1 - p) * (p + x) ^ 2) := by
        dsimp [g']
        field_simp [hpx_pos.ne', hp1.ne', h1px_pos.ne']
        ring
      rw [hsplit]
      positivity
    have hgb : 0 ≤ g (q - p) :=
      nonneg_at_right_of_hasDerivAt_nonneg hΔ (by simp [g])
        (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ hg_deriv x ⟨hx.1.le, hx.2.le⟩) hg_nonneg
    dsimp [g] at hgb
    rw [add_sub_cancel] at hgb
    linarith

/-- Boundary $p = 0$ extension of `rtsLowerBound_le_binaryKLDiv`: for $0 \le q < 1$,
`rtsLowerBound 0 q = q ≤ -Real.log (1 - q) = binaryKLDiv 0 q`. -/
theorem rtsLowerBound_zero_left_le_binaryKLDiv {q : ℝ} (hq1 : q < 1) :
    rtsLowerBound 0 q ≤ binaryKLDiv 0 q := by
  rw [rtsLowerBound_def, binaryKLDiv_zero_left]
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_zero]
  have hexp : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have hlog : Real.log (1 - q) ≤ -q :=
    (Real.log_le_log (sub_pos.mpr hq1) hexp).trans (by rw [Real.log_exp])
  linarith

/-- Boundary $p = 0$ extension of `trpLowerBound_le_binaryKLDiv`: for $0 \le q < 1$,
`trpLowerBound 0 q ≤ binaryKLDiv 0 q`. -/
theorem trpLowerBound_zero_left_le_binaryKLDiv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    trpLowerBound 0 q ≤ binaryKLDiv 0 q := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · simp
  · have htrp : trpLowerBound 0 q = q / 2 := by
      rw [trpLowerBound_def]
      field_simp [hq_pos.ne']
      ring
    have hrts := rtsLowerBound_zero_left_le_binaryKLDiv hq1
    rw [rtsLowerBound_def] at hrts
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_zero] at hrts
    linarith

/-- **Theorem 3.2** (`\label{thm: rts}`, Appendix A): lower bound
$q - \sqrt{2qp - p^2} \le \mathrm{kl}(p \Vert q)$ for $0 < p \le q < 1$. -/
theorem rtsLowerBound_le_binaryKLDiv {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    rtsLowerBound p q ≤ binaryKLDiv p q := by
  rcases hpq.eq_or_lt with rfl | hpq_lt
  · rw [rtsLowerBound_self hp.le, binaryKLDiv_self]
  · have hΔ : 0 < q - p := sub_pos.mpr hpq_lt
    let g : ℝ → ℝ := fun x ↦ binaryKLDiv p (p + x) - rtsLowerBound p (p + x)
    let g' : ℝ → ℝ := fun x ↦
      ((1 - p) / (1 - p - x) - p / (p + x)) - (1 - p / Real.sqrt (p ^ 2 + 2 * p * x))
    have hg_deriv : ∀ x ∈ Icc 0 (q - p), HasDerivAt g (g' x) x := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hx_le : x ≤ q - p := hx.2
      have hpx_pos : 0 < p + x := by linarith
      have hpx_lt : p + x < 1 := by linarith
      have hrad_pos : 0 < p ^ 2 + 2 * p * x := by positivity
      have hkl : HasDerivAt (fun t ↦ binaryKLDiv p (p + t))
          ((1 - p) / (1 - p - x) - p / (p + x)) x := by
        have hcomp := (hasDerivAt_binaryKLDiv_right p hpx_pos hpx_lt).comp x
          ((hasDerivAt_id x).const_add p)
        simpa only [Function.comp_def, sub_sub, mul_one] using hcomp
      have hrad_deriv : HasDerivAt (fun t ↦ p ^ 2 + 2 * p * t) (2 * p) x := by
        have hlin := ((hasDerivAt_id x).const_mul (2 * p)).const_add (p ^ 2)
        simpa using hlin
      have hsqrt_deriv : HasDerivAt (fun t ↦ Real.sqrt (p ^ 2 + 2 * p * t))
          (p / Real.sqrt (p ^ 2 + 2 * p * x)) x := by
        have hraw := hrad_deriv.sqrt hrad_pos.ne'
        have hval : 2 * p / (2 * Real.sqrt (p ^ 2 + 2 * p * x)) =
            p / Real.sqrt (p ^ 2 + 2 * p * x) := by
          field_simp
        exact hval ▸ hraw
      have hrts : HasDerivAt (fun t ↦ rtsLowerBound p (p + t))
          (1 - p / Real.sqrt (p ^ 2 + 2 * p * x)) x := by
        have hlin := ((hasDerivAt_id x).const_add p).sub hsqrt_deriv
        refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only [Pi.sub_apply, id_eq]
        rw [rtsLowerBound_def]
        have heq : 2 * (p + t) * p - p ^ 2 = p ^ 2 + 2 * p * t := by ring
        rw [heq]
      exact hkl.sub hrts
    have hg_nonneg : ∀ x ∈ Ioo 0 (q - p), 0 ≤ g' x := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx_lt : x < q - p := hx.2
      have hpx_pos : 0 < p + x := by linarith
      have h1px_pos : 0 < 1 - p - x := by linarith
      have hrad_pos : 0 < p ^ 2 + 2 * p * x := by positivity
      have hsqrt_pos : 0 < Real.sqrt (p ^ 2 + 2 * p * x) := Real.sqrt_pos.mpr hrad_pos
      have hsqrt_le : Real.sqrt (p ^ 2 + 2 * p * x) ≤ p + x := by
        rw [Real.sqrt_le_left hpx_pos.le]
        nlinarith [sq_nonneg x]
      have hfrac1 : 0 ≤ (1 - p) / (1 - p - x) - 1 := by
        rw [sub_nonneg, one_le_div h1px_pos]
        linarith
      have hfrac2 : p / (p + x) ≤ p / Real.sqrt (p ^ 2 + 2 * p * x) :=
        div_le_div_of_nonneg_left hp.le hsqrt_pos hsqrt_le
      dsimp [g']
      linarith
    have hgb : 0 ≤ g (q - p) :=
      nonneg_at_right_of_hasDerivAt_nonneg hΔ (by simp [g, rtsLowerBound_self hp.le])
        (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ hg_deriv x ⟨hx.1.le, hx.2.le⟩) hg_nonneg
    dsimp [g] at hgb
    rw [add_sub_cancel] at hgb
    linarith

/-- Unified $0 \le p \le q < 1$ form of Theorem 3.1 (`trpLowerBound`). -/
theorem trpLowerBound_le_binaryKLDiv_of_nonneg {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q < 1) :
    trpLowerBound p q ≤ binaryKLDiv p q := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · exact trpLowerBound_zero_left_le_binaryKLDiv hpq hq
  · exact trpLowerBound_le_binaryKLDiv hp_pos hpq hq

/-- Unified $0 \le p \le q < 1$ form of Theorem 3.2 (`rtsLowerBound`). -/
theorem rtsLowerBound_le_binaryKLDiv_of_nonneg {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q < 1) :
    rtsLowerBound p q ≤ binaryKLDiv p q := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · exact rtsLowerBound_zero_left_le_binaryKLDiv hq
  · exact rtsLowerBound_le_binaryKLDiv hp_pos hpq hq

/-- Classic Pinsker inequality $2(q - p)^2 \le \mathrm{kl}(p \Vert q)$ for $p \in [0, 1]$ and
$q \in (0, 1)$. -/
theorem two_mul_sq_sub_le_binaryKLDiv {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (q - p) ^ 2 ≤ binaryKLDiv p q := by
  let pu : unitInterval := ⟨p, hp0, hp1⟩
  let qu : unitInterval := ⟨q, hq0.le, hq1.le⟩
  have hkl := ofReal_two_mul_sq_sub_le_binaryKL pu qu
  rw [binaryKL_eq_ofReal_binaryKLDiv pu hq0 hq1] at hkl
  have hle := (ENNReal.ofReal_le_ofReal_iff (binaryKLDiv_nonneg ⟨hp0, hp1⟩ ⟨hq0, hq1⟩)).mp hkl
  rw [show (q - p) ^ 2 = (p - q) ^ 2 by ring]
  exact hle

/-- Non-strict dominance between `refinedPinskerLowerBound` and `trpLowerBound`. -/
theorem refinedPinskerLowerBound_le_trpLowerBound {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hq0 : 0 < q) :
    refinedPinskerLowerBound p q ≤ trpLowerBound p q := by
  rw [trpLowerBound_eq_refinedPinskerLowerBound_div]
  exact le_div_self (refinedPinskerLowerBound_nonneg p hq0.le) (sub_pos.mpr hp1) (by linarith)

/-- Strict dominance `refinedPinskerLowerBound p q < trpLowerBound p q` for $0 < p < 1$,
$p < q$. -/
theorem refinedPinskerLowerBound_lt_trpLowerBound {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : p < q) :
    refinedPinskerLowerBound p q < trpLowerBound p q := by
  rw [trpLowerBound_eq_refinedPinskerLowerBound_div, lt_div_iff₀ (sub_pos.mpr hp1)]
  have hpos : 0 < refinedPinskerLowerBound p q := by
    rw [refinedPinskerLowerBound_def]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hpq)) (by linarith)
  nlinarith

/-- Refined Pinsker (PBQ) lower bound $\frac{(q - p)^2}{2q} \le \mathrm{kl}(p \Vert q)$ for
$0 < p \le q < 1$. -/
theorem refinedPinskerLowerBound_le_binaryKLDiv {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hq : q < 1) :
    refinedPinskerLowerBound p q ≤ binaryKLDiv p q :=
  (refinedPinskerLowerBound_le_trpLowerBound hp.le (hpq.trans_lt hq) (hp.trans_le hpq)).trans
    (trpLowerBound_le_binaryKLDiv hp hpq hq)

private lemma four_mul_sqrt_rts_le {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    4 * Real.sqrt (2 * q * p - p ^ 2) ≤ 2 * q + p + Real.sqrt (4 * q * p - 3 * p ^ 2) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_zero, add_zero]
    linarith
  · have hq_pos : 0 < q := hp_pos.trans_le hpq
    let t : ℝ := Real.sqrt (4 * q / p - 3)
    have h4qp_ge : 1 ≤ 4 * q / p - 3 := by
      rw [le_sub_iff_add_le, show (1 : ℝ) + 3 = 4 by norm_num, le_div_iff₀ hp_pos]
      linarith
    have ht1 : 1 ≤ t := Real.one_le_sqrt.mpr h4qp_ge
    have ht_sq : t ^ 2 = 4 * q / p - 3 := Real.sq_sqrt (by linarith)
    have hq_t : 4 * q = p * (t ^ 2 + 3) := by
      have : 4 * q / p = t ^ 2 + 3 := by linarith
      rw [← this]
      field_simp [hp_pos.ne']
    have hrad1 : 4 * q * p - 3 * p ^ 2 = (p * t) ^ 2 := by
      calc 4 * q * p - 3 * p ^ 2 = p * (t ^ 2 + 3) * p - 3 * p ^ 2 := by rw [hq_t]
        _ = (p * t) ^ 2 := by ring
    have hsqrt1 : Real.sqrt (4 * q * p - 3 * p ^ 2) = p * t := by
      rw [hrad1, Real.sqrt_sq (mul_nonneg hp_pos.le (by linarith))]
    have hfactor :
        (2 * q + p + p * t) ^ 2 - 16 * (2 * q * p - p ^ 2) =
          p ^ 2 * ((t - 1) ^ 3 * (t + 7)) / 4 := by
      have hq' : q = p * (t ^ 2 + 3) / 4 := by linarith
      rw [hq']
      ring
    have hsq_le : 16 * (2 * q * p - p ^ 2) ≤ (2 * q + p + p * t) ^ 2 := by
      have hfac_nonneg : 0 ≤ p ^ 2 * ((t - 1) ^ 3 * (t + 7)) / 4 := by
        have ht1' : 0 ≤ t - 1 := sub_nonneg.mpr ht1
        have ht7 : 0 ≤ t + 7 := by linarith
        positivity
      linarith
    have hrhs_nonneg : 0 ≤ 2 * q + p + p * t := by
      have ht_nonneg : 0 ≤ t := by linarith
      positivity
    rw [hsqrt1, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by norm_num),
      Real.sqrt_le_left hrhs_nonneg]
    linarith

/-- Non-strict dominance between `tolstikhinSeldinLowerBound` and `rtsLowerBound` for
$0 \le p \le q$. -/
theorem tolstikhinSeldinLowerBound_le_rtsLowerBound {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    tolstikhinSeldinLowerBound p q ≤ rtsLowerBound p q := by
  rw [tolstikhinSeldinLowerBound_def, rtsLowerBound_def]
  linarith [four_mul_sqrt_rts_le hp hpq]

/-- Strict dominance `tolstikhinSeldinLowerBound p q < rtsLowerBound p q` for $0 < p < q$. -/
theorem tolstikhinSeldinLowerBound_lt_rtsLowerBound {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    tolstikhinSeldinLowerBound p q < rtsLowerBound p q := by
  have hq_pos : 0 < q := hp.trans hpq
  let t : ℝ := Real.sqrt (4 * q / p - 3)
  have h4qp_gt : 1 < 4 * q / p - 3 := by
    rw [lt_sub_iff_add_lt, show (1 : ℝ) + 3 = 4 by norm_num, lt_div_iff₀ hp]
    linarith
  have ht1 : 1 < t := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one h4qp_gt
  have ht_sq : t ^ 2 = 4 * q / p - 3 := Real.sq_sqrt (by linarith)
  have hq_t : 4 * q = p * (t ^ 2 + 3) := by
    have : 4 * q / p = t ^ 2 + 3 := by linarith
    rw [← this]
    field_simp [hp.ne']
  have hrad1 : 4 * q * p - 3 * p ^ 2 = (p * t) ^ 2 := by
    calc 4 * q * p - 3 * p ^ 2 = p * (t ^ 2 + 3) * p - 3 * p ^ 2 := by rw [hq_t]
      _ = (p * t) ^ 2 := by ring
  have hsqrt1 : Real.sqrt (4 * q * p - 3 * p ^ 2) = p * t := by
    rw [hrad1, Real.sqrt_sq (mul_nonneg hp.le (by linarith))]
  have hfactor :
      (2 * q + p + p * t) ^ 2 - 16 * (2 * q * p - p ^ 2) =
        p ^ 2 * ((t - 1) ^ 3 * (t + 7)) / 4 := by
    have hq' : q = p * (t ^ 2 + 3) / 4 := by linarith
    rw [hq']
    ring
  have hsq_lt : 16 * (2 * q * p - p ^ 2) < (2 * q + p + p * t) ^ 2 := by
    have ht1' : 0 < t - 1 := sub_pos.mpr ht1
    have ht7 : 0 < t + 7 := by linarith
    have hfac_pos : 0 < p ^ 2 * ((t - 1) ^ 3 * (t + 7)) / 4 := by positivity
    linarith
  have hrhs_pos : 0 < 2 * q + p + p * t := by
    have ht_pos : 0 < t := by linarith
    positivity
  have hlt : 4 * Real.sqrt (2 * q * p - p ^ 2) <
      2 * q + p + Real.sqrt (4 * q * p - 3 * p ^ 2) := by
    rw [hsqrt1, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by norm_num),
      Real.sqrt_lt' hrhs_pos]
    linarith
  rw [tolstikhinSeldinLowerBound_def, rtsLowerBound_def]
  linarith

/-- Tolstikhin–Seldin (TS) lower bound
$\frac{2q - p - \sqrt{4qp - 3p^2}}{4} \le \mathrm{kl}(p \Vert q)$ for $0 < p \le q < 1$. -/
theorem tolstikhinSeldinLowerBound_le_binaryKLDiv {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hq : q < 1) :
    tolstikhinSeldinLowerBound p q ≤ binaryKLDiv p q :=
  (tolstikhinSeldinLowerBound_le_rtsLowerBound hp.le hpq).trans
    (rtsLowerBound_le_binaryKLDiv hp hpq hq)

end KLLowerBounds

/-! ### Closed-form inversion equivalences and `binaryKLInv` upper bounds -/

section InversionsAndBounds

/-- Evaluation of the classic Pinsker quadratic form at `classicPinskerBound p K`. -/
theorem two_mul_sq_sub_classicPinskerBound (p : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    2 * (classicPinskerBound p K - p) ^ 2 = K := by
  rw [classicPinskerBound_def, add_sub_cancel_left, Real.sq_sqrt (by linarith)]
  ring

/-- Right-inverse identity for the PBQ bound:
`refinedPinskerLowerBound p (refinedPinskerBound p K) = K` for $p \ge 0$ and $K \ge 0$. -/
theorem refinedPinskerLowerBound_refinedPinskerBound {p K : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K) :
    refinedPinskerLowerBound p (refinedPinskerBound p K) = K := by
  rw [refinedPinskerLowerBound_def, refinedPinskerBound_eq_add_sqrt hp hK]
  rcases hK.eq_or_lt with rfl | hK_pos
  · simp
  · have hq_pos : 0 < p + K + Real.sqrt (2 * p * K + K ^ 2) := by
      linarith [Real.sqrt_nonneg (2 * p * K + K ^ 2)]
    have hsqrt_sq : Real.sqrt (2 * p * K + K ^ 2) ^ 2 = 2 * p * K + K ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [div_eq_iff (mul_ne_zero two_ne_zero hq_pos.ne')]
    calc (p + K + Real.sqrt (2 * p * K + K ^ 2) - p) ^ 2
        = K ^ 2 + 2 * K * Real.sqrt (2 * p * K + K ^ 2) +
            Real.sqrt (2 * p * K + K ^ 2) ^ 2 := by ring
      _ = K ^ 2 + 2 * K * Real.sqrt (2 * p * K + K ^ 2) + (2 * p * K + K ^ 2) := by
            rw [hsqrt_sq]
      _ = K * (2 * (p + K + Real.sqrt (2 * p * K + K ^ 2))) := by ring

/-- Right-inverse identity for the TRP bound:
`trpLowerBound p (tighterRefinedPinskerBound p K) = K` for $p \in [0, 1)$ and $K \ge 0$. -/
theorem trpLowerBound_tighterRefinedPinskerBound {p K : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hK : 0 ≤ K) :
    trpLowerBound p (tighterRefinedPinskerBound p K) = K := by
  rw [trpLowerBound_eq_refinedPinskerLowerBound_div,
    tighterRefinedPinskerBound_eq_refinedPinskerBound_mul,
    refinedPinskerLowerBound_refinedPinskerBound hp0 (mul_nonneg hK (sub_nonneg.mpr hp1.le)),
    mul_div_cancel_right₀ _ (sub_pos.mpr hp1).ne']

/-- Right-inverse identity for the RTS bound:
`rtsLowerBound p (refinedTolstikhinSeldinBound p K) = K` for $p \ge 0$ and $K \ge 0$. -/
theorem rtsLowerBound_refinedTolstikhinSeldinBound {p K : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K) :
    rtsLowerBound p (refinedTolstikhinSeldinBound p K) = K := by
  rw [rtsLowerBound_def, refinedTolstikhinSeldinBound_def]
  have hrad :
      2 * (p + K + Real.sqrt (2 * p * K)) * p - p ^ 2 =
        (p + Real.sqrt (2 * p * K)) ^ 2 := by
    have hsq : Real.sqrt (2 * p * K) ^ 2 = 2 * p * K := Real.sq_sqrt (by positivity)
    linarith [show (p + Real.sqrt (2 * p * K)) ^ 2 =
        p ^ 2 + 2 * p * Real.sqrt (2 * p * K) + Real.sqrt (2 * p * K) ^ 2 by ring]
  rw [hrad, Real.sqrt_sq (add_nonneg hp (Real.sqrt_nonneg _))]
  ring

/-- Right-inverse identity for the Tolstikhin–Seldin bound:
`tolstikhinSeldinLowerBound p (tolstikhinSeldinBound p K) = K` for $p \ge 0$ and $K \ge 0$. -/
theorem tolstikhinSeldinLowerBound_tolstikhinSeldinBound {p K : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K) :
    tolstikhinSeldinLowerBound p (tolstikhinSeldinBound p K) = K := by
  rw [tolstikhinSeldinLowerBound_def, tolstikhinSeldinBound_def]
  have hrad :
      4 * (p + 2 * K + Real.sqrt (2 * p * K)) * p - 3 * p ^ 2 =
        (p + 2 * Real.sqrt (2 * p * K)) ^ 2 := by
    have hsq : Real.sqrt (2 * p * K) ^ 2 = 2 * p * K := Real.sq_sqrt (by positivity)
    linarith [show (p + 2 * Real.sqrt (2 * p * K)) ^ 2 =
        p ^ 2 + 4 * p * Real.sqrt (2 * p * K) + 4 * Real.sqrt (2 * p * K) ^ 2 by ring]
  rw [hrad, Real.sqrt_sq (add_nonneg hp (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))]
  ring

/-- Algebraic inversion equivalence for classic Pinsker:
for $p \le q$ and $K \ge 0$, $2(q - p)^2 \le K \iff q \le p + \sqrt{K/2}$. -/
theorem two_mul_sq_sub_le_iff_le_classicPinskerBound {p q K : ℝ} (hpq : p ≤ q) (hK : 0 ≤ K) :
    2 * (q - p) ^ 2 ≤ K ↔ q ≤ classicPinskerBound p K := by
  rw [classicPinskerBound_def, ← sub_le_iff_le_add']
  have hhalf : (q - p) ^ 2 ≤ K / 2 ↔ q - p ≤ Real.sqrt (K / 2) := by
    rw [Real.le_sqrt (sub_nonneg.mpr hpq) (by linarith)]
  constructor
  · intro h
    exact hhalf.mp (by linarith)
  · intro h
    linarith [hhalf.mpr h]

/-- Algebraic inversion equivalence for Refined Pinsker (PBQ):
for $0 \le p \le q$, $0 < q$, and $K \ge 0$,
$\frac{(q - p)^2}{2q} \le K \iff q \le \mathrm{refinedPinskerBound}\ p\ K$. -/
theorem refinedPinskerLowerBound_le_iff_le_refinedPinskerBound {p q K : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : 0 < q) (hK : 0 ≤ K) :
    refinedPinskerLowerBound p q ≤ K ↔ q ≤ refinedPinskerBound p K := by
  rw [refinedPinskerLowerBound_def, refinedPinskerBound_eq_add_sqrt hp hK,
    div_le_iff₀ (by linarith)]
  by_cases hq_le : q ≤ p + K
  · constructor
    · intro _
      linarith [Real.sqrt_nonneg (2 * p * K + K ^ 2)]
    · intro _
      nlinarith [sub_nonneg.mpr hpq, sub_nonneg.mpr hq_le]
  · have hq_gt : p + K < q := lt_of_not_ge hq_le
    have hrad : 0 ≤ 2 * p * K + K ^ 2 := by positivity
    have hsub : 0 ≤ q - (p + K) := sub_nonneg.mpr hq_gt.le
    calc (q - p) ^ 2 ≤ K * (2 * q)
        ↔ (q - (p + K)) ^ 2 ≤ 2 * p * K + K ^ 2 := by
          constructor <;> intro h <;> nlinarith
      _ ↔ q - (p + K) ≤ Real.sqrt (2 * p * K + K ^ 2) := (Real.le_sqrt hsub hrad).symm
      _ ↔ q ≤ p + K + Real.sqrt (2 * p * K + K ^ 2) := sub_le_iff_le_add'

/-- Algebraic inversion equivalence for Tighter Refined Pinsker (TRP):
for $0 \le p \le q$, $0 < q$, $p < 1$, and $K \ge 0$,
$\frac{(q - p)^2}{2q(1 - p)} \le K \iff q \le \mathrm{tighterRefinedPinskerBound}\ p\ K$. -/
theorem trpLowerBound_le_iff_le_tighterRefinedPinskerBound {p q K : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : 0 < q) (hp1 : p < 1) (hK : 0 ≤ K) :
    trpLowerBound p q ≤ K ↔ q ≤ tighterRefinedPinskerBound p K := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  rw [trpLowerBound_eq_refinedPinskerLowerBound_div, div_le_iff₀ hp1_pos,
    tighterRefinedPinskerBound_eq_refinedPinskerBound_mul]
  exact refinedPinskerLowerBound_le_iff_le_refinedPinskerBound hp hpq hq
    (mul_nonneg hK hp1_pos.le)

/-- Algebraic inversion equivalence for Refined Tolstikhin–Seldin (RTS):
for $0 \le p \le q$ and $K \ge 0$,
$q - \sqrt{2qp - p^2} \le K \iff q \le p + K + \sqrt{2pK}$. -/
theorem rtsLowerBound_le_iff_le_refinedTolstikhinSeldinBound {p q K : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) (hK : 0 ≤ K) :
    rtsLowerBound p q ≤ K ↔ q ≤ refinedTolstikhinSeldinBound p K := by
  rw [rtsLowerBound_def, refinedTolstikhinSeldinBound_def]
  have hrad_q : 0 ≤ 2 * q * p - p ^ 2 := by nlinarith
  by_cases hq_le : q ≤ p + K
  · constructor
    · intro _
      linarith [Real.sqrt_nonneg (2 * p * K)]
    · intro _
      have hp_le_sqrt : p ≤ Real.sqrt (2 * q * p - p ^ 2) := by
        rw [Real.le_sqrt hp hrad_q]
        nlinarith
      linarith
  · have hq_gt : p + K < q := lt_of_not_ge hq_le
    have hqK : 0 ≤ q - K := by linarith
    have hq_pK : 0 ≤ q - (p + K) := sub_nonneg.mpr hq_gt.le
    calc q - Real.sqrt (2 * q * p - p ^ 2) ≤ K
        ↔ q - K ≤ Real.sqrt (2 * q * p - p ^ 2) := by
          constructor <;> intro h <;> linarith
      _ ↔ (q - K) ^ 2 ≤ 2 * q * p - p ^ 2 := Real.le_sqrt hqK hrad_q
      _ ↔ (q - (p + K)) ^ 2 ≤ 2 * p * K := by
          constructor <;> intro h <;> nlinarith
      _ ↔ q - (p + K) ≤ Real.sqrt (2 * p * K) := (Real.le_sqrt hq_pK (by positivity)).symm
      _ ↔ q ≤ p + K + Real.sqrt (2 * p * K) := sub_le_iff_le_add'

private lemma tolstikhinSeldinLowerBound_strictMonoOn {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (tolstikhinSeldinLowerBound p) (Ici p) := by
  intro q₁ hq1 q₂ hq2 h12
  rw [tolstikhinSeldinLowerBound_def, tolstikhinSeldinLowerBound_def]
  have hq1' : p ≤ q₁ := hq1
  have hrad1 : p ^ 2 ≤ 4 * q₁ * p - 3 * p ^ 2 := by nlinarith
  have hrad1_pos : 0 < 4 * q₁ * p - 3 * p ^ 2 := by nlinarith [sq_pos_of_pos hp]
  have hrad2 : 4 * q₁ * p - 3 * p ^ 2 < 4 * q₂ * p - 3 * p ^ 2 := by nlinarith
  have hrad2_pos : 0 < 4 * q₂ * p - 3 * p ^ 2 := hrad1_pos.trans hrad2
  let s₁ : ℝ := Real.sqrt (4 * q₁ * p - 3 * p ^ 2)
  let s₂ : ℝ := Real.sqrt (4 * q₂ * p - 3 * p ^ 2)
  have hs1_ge : p ≤ s₁ := (Real.le_sqrt hp.le hrad1_pos.le).mpr hrad1
  have hs1_lt : s₁ < s₂ := Real.sqrt_lt_sqrt hrad1_pos.le hrad2
  have hs_sum : 2 * p < s₂ + s₁ := by linarith
  have hdiff : (s₂ - s₁) * (s₂ + s₁) = 4 * p * (q₂ - q₁) := by
    have hsq1 : s₁ ^ 2 = 4 * q₁ * p - 3 * p ^ 2 := Real.sq_sqrt hrad1_pos.le
    have hsq2 : s₂ ^ 2 = 4 * q₂ * p - 3 * p ^ 2 := Real.sq_sqrt hrad2_pos.le
    linarith [show (s₂ - s₁) * (s₂ + s₁) = s₂ ^ 2 - s₁ ^ 2 by ring]
  have hs_lt_2q : s₂ - s₁ < 2 * (q₂ - q₁) := by
    have h1 : (s₂ - s₁) * (2 * p) < 4 * p * (q₂ - q₁) := by
      nlinarith [sub_pos.mpr hs1_lt]
    have h2 : 4 * p * (q₂ - q₁) = 2 * (q₂ - q₁) * (2 * p) := by ring
    nlinarith [show 0 < 2 * p by linarith]
  linarith

/-- Algebraic inversion equivalence for Tolstikhin–Seldin (TS):
for $0 \le p \le q$ and $K \ge 0$,
$\frac{2q - p - \sqrt{4qp - 3p^2}}{4} \le K \iff q \le p + 2K + \sqrt{2pK}$. -/
theorem tolstikhinSeldinLowerBound_le_iff_le_tolstikhinSeldinBound {p q K : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) (hK : 0 ≤ K) :
    tolstikhinSeldinLowerBound p q ≤ K ↔ q ≤ tolstikhinSeldinBound p K := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · rw [tolstikhinSeldinLowerBound_def, tolstikhinSeldinBound_def]
    simp only [mul_zero, zero_mul, sub_zero, zero_pow (by norm_num : 2 ≠ 0), Real.sqrt_zero,
      zero_add, add_zero]
    constructor <;> intro h <;> linarith
  · let q₀ : ℝ := tolstikhinSeldinBound p K
    have hq₀_ge : p ≤ q₀ := le_tolstikhinSeldinBound p hK
    have hval : tolstikhinSeldinLowerBound p q₀ = K :=
      tolstikhinSeldinLowerBound_tolstikhinSeldinBound hp_pos.le hK
    have hmono := tolstikhinSeldinLowerBound_strictMonoOn hp_pos
    constructor
    · intro hle
      by_contra hgt
      push Not at hgt
      have hstrict : K < tolstikhinSeldinLowerBound p q := by
        rw [← hval]
        exact hmono hq₀_ge hpq hgt
      linarith
    · intro hle
      rw [← hval]
      exact hmono.monotoneOn hpq hq₀_ge hle

/-- Upper-bound implication for Tolstikhin–Seldin without assuming $p \le q$. -/
theorem le_tolstikhinSeldinBound_of_tolstikhinSeldinLowerBound_le {p q K : ℝ} (hp : 0 ≤ p)
    (hK : 0 ≤ K) (h : tolstikhinSeldinLowerBound p q ≤ K) :
    q ≤ tolstikhinSeldinBound p K := by
  by_cases hpq : p ≤ q
  · exact (tolstikhinSeldinLowerBound_le_iff_le_tolstikhinSeldinBound hp hpq hK).mp h
  · exact (le_of_not_ge hpq).trans (le_tolstikhinSeldinBound p hK)

private lemma binaryKLInv_le_of_lowerBound {B : ℝ → ℝ → ℝ} {p : unitInterval} {K : ℝ}
    (hK : 0 ≤ K) (h0 : K ≤ B 0 K) (h1 : 1 ≤ B 1 K)
    (hinterior : ∀ {r s : ℝ}, 0 < r → r ≤ s → s < 1 → binaryKLDiv r s ≤ K → s ≤ B r K) :
    binaryKLInv p K ≤ B p K := by
  rcases p.2.2.eq_or_lt with hp1 | hp1
  · have hpu : p = 1 := Subtype.ext hp1
    subst hpu
    exact (binaryKLInv_le_one 1 K).trans h1
  · rcases p.2.1.eq_or_lt with hp0 | hp0
    · have hpu : p = 0 := Subtype.ext hp0.symm
      subst hpu
      rcases (binaryKLInv_nonneg 0 K).eq_or_lt with hq0 | hq_pos
      · exact hq0 ▸ hK.trans h0
      · have hq1 : binaryKLInv 0 K < 1 := binaryKLInv_lt_one (p := 0) (by norm_num) K
        have hkl := binaryKLDiv_binaryKLInv_eq (p := 0) (by norm_num) hK hq_pos
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, binaryKLDiv_zero_left] at hkl
        have hexp : 1 - binaryKLInv 0 K = Real.exp (-K) := by
          rw [show -K = Real.log (1 - binaryKLInv 0 K) by linarith,
            Real.exp_log (sub_pos.mpr hq1)]
        have hexp_ge : 1 - K ≤ Real.exp (-K) := by
          linarith [Real.add_one_le_exp (-K)]
        exact (show binaryKLInv 0 K ≤ K by linarith).trans h0
    · exact hinterior hp0 (le_binaryKLInv p K) (binaryKLInv_lt_one hp1 K)
        (binaryKLDiv_binaryKLInv_eq hp1 hK (binaryKLInv_pos hp0 K)).le

/-- Classic Pinsker upper bound on the binary KL inverse:
$\mathrm{kl}^{-1}(p, K) \le p + \sqrt{K/2}$ for all $p \in [0, 1]$ and $K \ge 0$. -/
theorem binaryKLInv_le_classicPinskerBound (p : unitInterval) {K : ℝ} (hK : 0 ≤ K) :
    binaryKLInv p K ≤ classicPinskerBound p K := by
  rw [binaryKLInv_def, classicPinskerBound_def]
  simpa [ENNReal.toReal_ofReal hK] using
    binaryKLUpperInv_le_add_sqrt p (ENNReal.ofReal_ne_top (r := K))

/-- Refined Pinsker (PBQ) upper bound on the binary KL inverse:
$\mathrm{kl}^{-1}(p, K) \le \left(\sqrt{p + K/2} + \sqrt{K/2}\right)^2$ for all $p \in [0, 1]$ and
$K \ge 0$. -/
theorem binaryKLInv_le_refinedPinskerBound (p : unitInterval) {K : ℝ} (hK : 0 ≤ K) :
    binaryKLInv p K ≤ refinedPinskerBound p K := by
  refine binaryKLInv_le_of_lowerBound hK ?_ ?_ ?_
  · rw [refinedPinskerBound_eq_add_sqrt le_rfl hK]
    have hsqrt : Real.sqrt (2 * 0 * K + K ^ 2) = K := by
      simp [Real.sqrt_sq hK]
    linarith
  · rw [refinedPinskerBound_eq_add_sqrt zero_le_one hK]
    linarith [Real.sqrt_nonneg (2 * 1 * K + K ^ 2)]
  · intro r s hr hrs hs1 hkl
    have hlow : refinedPinskerLowerBound r s ≤ K :=
      (refinedPinskerLowerBound_le_binaryKLDiv hr hrs hs1).trans hkl
    exact (refinedPinskerLowerBound_le_iff_le_refinedPinskerBound hr.le hrs (hr.trans_le hrs) hK).mp
      hlow

/-- Tighter Refined Pinsker (TRP) upper bound on the binary KL inverse:
$\mathrm{kl}^{-1}(p, K) \le \mathrm{tighterRefinedPinskerBound}\ p\ K$ for all $p \in [0, 1]$ and
$K \ge 0$. -/
theorem binaryKLInv_le_tighterRefinedPinskerBound (p : unitInterval) {K : ℝ} (hK : 0 ≤ K) :
    binaryKLInv p K ≤ tighterRefinedPinskerBound p K := by
  refine binaryKLInv_le_of_lowerBound hK ?_ ?_ ?_
  · rw [tighterRefinedPinskerBound_eq_add_sqrt le_rfl zero_le_one hK]
    have hsqrt : Real.sqrt (2 * 0 * (1 - 0) * K + K ^ 2 * (1 - 0) ^ 2) = K := by
      simp [Real.sqrt_sq hK]
    linarith
  · rw [tighterRefinedPinskerBound_one_left]
  · intro r s hr hrs hs1 hkl
    have hlow : trpLowerBound r s ≤ K := (trpLowerBound_le_binaryKLDiv hr hrs hs1).trans hkl
    exact (trpLowerBound_le_iff_le_tighterRefinedPinskerBound hr.le hrs (hr.trans_le hrs)
      (hrs.trans_lt hs1) hK).mp hlow

/-- Refined Tolstikhin–Seldin (RTS) upper bound on the binary KL inverse:
$\mathrm{kl}^{-1}(p, K) \le p + K + \sqrt{2pK}$ for all $p \in [0, 1]$ and $K \ge 0$. -/
theorem binaryKLInv_le_refinedTolstikhinSeldinBound (p : unitInterval) {K : ℝ} (hK : 0 ≤ K) :
    binaryKLInv p K ≤ refinedTolstikhinSeldinBound p K := by
  refine binaryKLInv_le_of_lowerBound hK ?_ ?_ ?_
  · simp [refinedTolstikhinSeldinBound_def]
  · rw [refinedTolstikhinSeldinBound_def]
    linarith [Real.sqrt_nonneg (2 * 1 * K)]
  · intro r s hr hrs hs1 hkl
    have hlow : rtsLowerBound r s ≤ K := (rtsLowerBound_le_binaryKLDiv hr hrs hs1).trans hkl
    exact (rtsLowerBound_le_iff_le_refinedTolstikhinSeldinBound hr.le hrs hK).mp hlow

/-- Tolstikhin–Seldin (TS) upper bound on the binary KL inverse:
$\mathrm{kl}^{-1}(p, K) \le p + 2K + \sqrt{2pK}$ for all $p \in [0, 1]$ and $K \ge 0$. -/
theorem binaryKLInv_le_tolstikhinSeldinBound (p : unitInterval) {K : ℝ} (hK : 0 ≤ K) :
    binaryKLInv p K ≤ tolstikhinSeldinBound p K := by
  refine (binaryKLInv_le_refinedTolstikhinSeldinBound p hK).trans ?_
  rw [refinedTolstikhinSeldinBound_def, tolstikhinSeldinBound_def]
  linarith

/-- Bridge from a `binaryKL` sublevel bound to an explicit `binaryKLInv` upper bound for
$p, q \in [0, 1]$. -/
theorem le_binaryKLInv_of_binaryKL_le {p q : unitInterval} {k : ℝ}
    (hkl : binaryKL p q ≤ ENNReal.ofReal k) :
    (q : ℝ) ≤ binaryKLInv p k := by
  rcases le_total p q with hpq | hqp
  · exact (le_binaryKLInv_iff hpq k).mpr hkl
  · exact (show (q : ℝ) ≤ p from hqp).trans (le_binaryKLInv p k)

end InversionsAndBounds

end Papers.arxiv_2510_07935
