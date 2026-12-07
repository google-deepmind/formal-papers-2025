module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Complex tridiagonal
   quantum Hamiltonians and matrix continued fractions", arXiv:2504.16424,
   https://arxiv.org/abs/2504.16424, DOI: https://doi.org/10.1016/j.physleta.2025.130604.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2504_16424.MatrixContinuedFraction

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Divergent Matrix Continued-Fraction Regime and Non-Real Quartic Roots

Formalization of Subsection 4.3, Example 2 (`\label{expedi}`, lines 1244–1280) of Miloslav Znojil,
*Complex tridiagonal quantum Hamiltonians and matrix continued fractions*, Physics Letters A 551
(2025) 130604 (`arXiv:2504.16424v2`).

At $\alpha = 1$ and $(\sigma, \gamma, \beta) = (1, 1/2, 2)$, the fixed-point quartic admits no real
roots: its cleared-denominator multiple $4 + 12 u^4 + 24 u^3 + 15 u^2 + 3 u = -4 P(u)$ is bounded
below by $61/16$, all four complex roots have imaginary part $\pm \sqrt{24\sqrt{3} - 9} / 12 \ne 0$,
and the MCF iteration from $(-1, 2, 1/2)$ is globally nonsingular yet diverges in $\mathbb{R}^3$
and in its diagonal coordinate.

## Main declarations

* `Papers.arxiv_2504_16424.expediClearedQuartic`,
  `Papers.arxiv_2504_16424.fixedPointQuartic_expedi_eq`,
  `Papers.arxiv_2504_16424.neg_four_mul_eval_fixedPointQuartic_expedi`,
  `Papers.arxiv_2504_16424.eval_expediClearedQuartic_biquadratic`,
  `Papers.arxiv_2504_16424.sixty_one_div_sixteen_le_eval_expediClearedQuartic`,
  `Papers.arxiv_2504_16424.expediClearedQuartic_pos`: cleared-denominator quartic, rescaling
  relation, shifted-biquadratic sum of squares, and uniform bound $61/16 > 0$.
* `Papers.arxiv_2504_16424.eval_fixedPointQuartic_expedi_zero`,
  `Papers.arxiv_2504_16424.eval_fixedPointQuartic_expedi_le_neg`,
  `Papers.arxiv_2504_16424.eval_fixedPointQuartic_expedi_neg`,
  `Papers.arxiv_2504_16424.not_forall_pos_eval_fixedPointQuartic_expedi`,
  `Papers.arxiv_2504_16424.eval_fixedPointQuartic_expedi_ne_zero`,
  `Papers.arxiv_2504_16424.not_exists_isMcfFixedPoint_expedi`: negativity $P(u) \le -61/64$,
  absence of real roots, and nonexistence of real MCF fixed points.
* `Papers.arxiv_2504_16424.expediSqrtRe`, `Papers.arxiv_2504_16424.expediSqrtIm`,
  `Papers.arxiv_2504_16424.expediRadicandSqrt`, `Papers.arxiv_2504_16424.expediRadicandSqrt_sq`,
  `Papers.arxiv_2504_16424.star_expediRadicandSqrt_sq`,
  `Papers.arxiv_2504_16424.expediComplexRoot1`, `Papers.arxiv_2504_16424.expediComplexRoot2`,
  `Papers.arxiv_2504_16424.expediComplexRoot3`, `Papers.arxiv_2504_16424.expediComplexRoot4`,
  `Papers.arxiv_2504_16424.map_fixedPointQuartic_expedi_eq`,
  `Papers.arxiv_2504_16424.aeval_fixedPointQuartic_expedi_eq_zero_iff`,
  `Papers.arxiv_2504_16424.abs_im_of_aeval_fixedPointQuartic_expedi_eq_zero`,
  `Papers.arxiv_2504_16424.expediComplexRoot1_enclosure`,
  `Papers.arxiv_2504_16424.expediComplexRoot2_enclosure`,
  `Papers.arxiv_2504_16424.expediComplexRoot3_enclosure`,
  `Papers.arxiv_2504_16424.expediComplexRoot4_enclosure`: principal square root of
  $18 + 6 i \sqrt{183}$, closed-form complex roots, exact factorization, and $10^{-9}$ enclosures.
* `Papers.arxiv_2504_16424.isMcfFixedPoint_of_tendsto_orbit`,
  `Papers.arxiv_2504_16424.not_exists_tendsto_of_isValidMcfOrbit_expedi`,
  `Papers.arxiv_2504_16424.expediOrbit`,
  `Papers.arxiv_2504_16424.expediOrbit_odd_rat_invariant`,
  `Papers.arxiv_2504_16424.isValidMcfOrbit_expediOrbit`,
  `Papers.arxiv_2504_16424.not_exists_tendsto_expediOrbit`,
  `Papers.arxiv_2504_16424.not_exists_tendsto_expediOrbit_fst`: fixed-point limit theorem for
  valid MCF orbits, universal divergence at $(1, 1, 2, 1/2)$, 2-adic odd-denominator invariant for
  `expediOrbit`, and global real non-convergence.

## Source correspondence

* `main.tex`, Subsection 4.3, Example 2 (`lines 1244–1280`):
  - `\label{expedi}` (`lines 1250–1260`): `expediClearedQuartic`, `fixedPointQuartic_expedi_eq`,
    `neg_four_mul_eval_fixedPointQuartic_expedi`, `eval_expediClearedQuartic_biquadratic`,
    `sixty_one_div_sixteen_le_eval_expediClearedQuartic`, `expediClearedQuartic_pos`,
    `eval_fixedPointQuartic_expedi_zero`, `eval_fixedPointQuartic_expedi_le_neg`,
    `eval_fixedPointQuartic_expedi_neg`, `not_forall_pos_eval_fixedPointQuartic_expedi`,
    `eval_fixedPointQuartic_expedi_ne_zero`, `not_exists_isMcfFixedPoint_expedi`,
    `not_exists_hermitianMat2_fixedPoint_expedi`.
  - Complex roots and enclosures (`lines 1261–1273`): `expediSqrtRe`, `expediSqrtIm`,
    `expediRadicandSqrt`, `expediRadicandSqrt_sq`, `star_expediRadicandSqrt_sq`,
    `expediComplexRoot1`, `expediComplexRoot2`, `expediComplexRoot3`, `expediComplexRoot4`,
    `map_expediClearedQuartic_eq`, `map_fixedPointQuartic_expedi_eq`,
    `aeval_fixedPointQuartic_expedi_eq_zero_iff`, `aeval_expediClearedQuartic_eq_zero_iff`,
    `abs_im_of_aeval_fixedPointQuartic_expedi_eq_zero`, `nodup_expediComplexRoots`,
    `expediComplexRoot1_enclosure`, `expediComplexRoot2_enclosure`, `expediComplexRoot3_enclosure`,
    `expediComplexRoot4_enclosure`.
  - Non-convergence and oscillatory iterations (`lines 1274–1280`):
    `isMcfFixedPoint_of_tendsto_orbit`, `not_exists_tendsto_of_isValidMcfOrbit_expedi`,
    `expediOrbit`, `expediOrbit_odd_rat_invariant`, `mcfDet_expediOrbit_ne_zero`,
    `isValidMcfOrbit_expediOrbit`, `not_exists_tendsto_expediOrbit`,
    `not_exists_tendsto_expediOrbit_fst`, `not_monotone_expediOrbit_fst`,
    `not_antitone_expediOrbit_fst`.

## Formalization Notes

* `main.tex`, Subsection 4.3 (`lines 1258–1260`): for
  $(\sigma, \gamma, \beta) = (1, 1/2, 2)$, line 1259 writes
  $P(u) = 4 + 12 u^4 + 24 u^3 + 15 u^2 + 3 u$ and states that it is strictly positive. Substituting
  into the unrescaled quartic (`fixedPointQuartic 1 2 (1 / 2)`, lines 1065–1075) gives
  $P(u) = -\frac{1}{4}(4 + 12 u^4 + 24 u^3 + 15 u^2 + 3 u) \le -61/64 < 0$ for all $u \in
  \mathbb{R}$ (`eval_fixedPointQuartic_expedi_le_neg`,
  `not_forall_pos_eval_fixedPointQuartic_expedi`). Line 1259 displays the cleared-denominator
  polynomial $-4 P(u)$ (`expediClearedQuartic`, `fixedPointQuartic_expedi_eq`), which is strictly
  positive (`expediClearedQuartic_pos`) and has the same four non-real complex roots.
-/

public section

open Filter

namespace Papers.arxiv_2504_16424

/-! ### 1. Quartic Specialization at `(σ, γ, β) = (1, 1 / 2, 2)` and Sign/Rescaling Relation -/

/-- Cleared-denominator quartic polynomial $4 + 12 u^4 + 24 u^3 + 15 u^2 + 3 u$ displayed for the
parameter choice $(\sigma, \gamma, \beta) = (1, 1/2, 2)$. -/
noncomputable def expediClearedQuartic : Polynomial ℝ :=
  Polynomial.C 4 + 12 * Polynomial.X ^ 4 + 24 * Polynomial.X ^ 3 +
    15 * Polynomial.X ^ 2 + 3 * Polynomial.X

theorem expediClearedQuartic_def : expediClearedQuartic =
    Polynomial.C 4 + 12 * Polynomial.X ^ 4 + 24 * Polynomial.X ^ 3 +
      15 * Polynomial.X ^ 2 + 3 * Polynomial.X := by rfl

@[simp, grind =] theorem eval_expediClearedQuartic (u : ℝ) :
    expediClearedQuartic.eval u = 4 + 12 * u ^ 4 + 24 * u ^ 3 + 15 * u ^ 2 + 3 * u := by
  simp [expediClearedQuartic_def]

/-- At $(\sigma, \beta, \gamma) = (1, 2, 1/2)$, `fixedPointQuartic 1 2 (1 / 2)` equals
$-\frac{1}{4}$ times `expediClearedQuartic`. -/
theorem fixedPointQuartic_expedi_eq :
    fixedPointQuartic 1 2 (1 / 2) = Polynomial.C (-1 / 4 : ℝ) * expediClearedQuartic := by
  apply Polynomial.funext fun u ↦ ?_
  simp only [eval_fixedPointQuartic, Polynomial.eval_mul, Polynomial.eval_C,
    eval_expediClearedQuartic]
  ring

/-- Pointwise rescaling relation `-4 * P(u) = expediClearedQuartic.eval u`. -/
theorem neg_four_mul_eval_fixedPointQuartic_expedi (u : ℝ) :
    -4 * (fixedPointQuartic 1 2 (1 / 2)).eval u = expediClearedQuartic.eval u := by
  rw [eval_fixedPointQuartic, eval_expediClearedQuartic]; ring

/-- Shifted-biquadratic sum-of-squares decomposition of `expediClearedQuartic`. -/
theorem eval_expediClearedQuartic_biquadratic (u : ℝ) :
    expediClearedQuartic.eval u = 12 * ((u + 1 / 2) ^ 2 - 1 / 8) ^ 2 + 61 / 16 := by
  rw [eval_expediClearedQuartic]; ring

/-- Uniform positive lower bound $61/16 \le 4 + 12 u^4 + 24 u^3 + 15 u^2 + 3 u$ on $\mathbb{R}$. -/
theorem sixty_one_div_sixteen_le_eval_expediClearedQuartic (u : ℝ) :
    61 / 16 ≤ expediClearedQuartic.eval u := by
  rw [eval_expediClearedQuartic_biquadratic]; nlinarith [sq_nonneg ((u + 1 / 2) ^ 2 - 1 / 8)]

/-- `expediClearedQuartic` is strictly positive on $\mathbb{R}$. -/
theorem expediClearedQuartic_pos (u : ℝ) : 0 < expediClearedQuartic.eval u := by
  linarith [sixty_one_div_sixteen_le_eval_expediClearedQuartic u]

/-- At $u = 0$, the unrescaled polynomial `fixedPointQuartic 1 2 (1 / 2)` evaluates to $-1$. -/
theorem eval_fixedPointQuartic_expedi_zero : (fixedPointQuartic 1 2 (1 / 2)).eval 0 = -1 := by
  rw [eval_fixedPointQuartic]; norm_num

/-- For every $u \in \mathbb{R}$, `fixedPointQuartic 1 2 (1 / 2)` satisfies $P(u) \le -61/64$. -/
theorem eval_fixedPointQuartic_expedi_le_neg (u : ℝ) :
    (fixedPointQuartic 1 2 (1 / 2)).eval u ≤ -61 / 64 := by
  linarith [neg_four_mul_eval_fixedPointQuartic_expedi u,
    sixty_one_div_sixteen_le_eval_expediClearedQuartic u]

/-- For every $u \in \mathbb{R}$, `fixedPointQuartic 1 2 (1 / 2)` is strictly negative. -/
theorem eval_fixedPointQuartic_expedi_neg (u : ℝ) : (fixedPointQuartic 1 2 (1 / 2)).eval u < 0 := by
  linarith [eval_fixedPointQuartic_expedi_le_neg u]

/-- Refutation of strict positivity for `fixedPointQuartic 1 2 (1 / 2)` without rescaling. -/
theorem not_forall_pos_eval_fixedPointQuartic_expedi :
    ¬ ∀ u : ℝ, 0 < (fixedPointQuartic 1 2 (1 / 2)).eval u :=
  fun h ↦ by linarith [h 0, eval_fixedPointQuartic_expedi_zero]

/-- `fixedPointQuartic 1 2 (1 / 2)` has no real roots. -/
theorem eval_fixedPointQuartic_expedi_ne_zero (u : ℝ) :
    (fixedPointQuartic 1 2 (1 / 2)).eval u ≠ 0 := (eval_fixedPointQuartic_expedi_neg u).ne

/-- `expediClearedQuartic` has no real roots. -/
theorem eval_expediClearedQuartic_ne_zero (u : ℝ) :
    expediClearedQuartic.eval u ≠ 0 := (expediClearedQuartic_pos u).ne'

/-- At $(\alpha, \sigma, \beta, \gamma) = (1, 1, 2, 1/2)$, `mcfStep` has no real nonsingular fixed
point. -/
theorem not_exists_isMcfFixedPoint_expedi : ¬ ∃ p : ℝ × ℝ × ℝ, IsMcfFixedPoint 1 1 2 (1 / 2) p :=
  fun ⟨⟨u, _, _⟩, hp⟩ ↦ eval_fixedPointQuartic_expedi_ne_zero u (isMcfFixedPoint_one_imp hp).1

/-- At $(\alpha, \sigma, \beta, \gamma) = (1, 1, 2, 1/2)$, the $2 \times 2$ Hermitian matrix
continued-fraction recurrence has no nonsingular diagonal-symmetric Hermitian fixed point. -/
theorem not_exists_hermitianMat2_fixedPoint_expedi :
    ¬ ∃ u x y : ℝ, (hermitianMat2 u u x y).det ≠ 0 ∧
      hermitianMat2 0 0 2 (1 / 2) - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        hermitianMat2 0 0 1 0 * (hermitianMat2 u u x y)⁻¹ * hermitianMat2 0 0 1 0 =
      hermitianMat2 u u x y :=
  fun ⟨u, x, y, h⟩ ↦ not_exists_isMcfFixedPoint_expedi
    ⟨(u, x, y), (hermitianMat2_fixedPoint_iff_isMcfFixedPoint 1 1 2 (1 / 2) u x y).mp h⟩

/-! ### 2. Exact Non-Real Complex Roots, Factorization, and Numerical Enclosures -/

/-- Real part $\sqrt{9 + 24\sqrt{3}}$ of the principal square root of $18 + 6 i \sqrt{183}$. -/
noncomputable def expediSqrtRe : ℝ := √(9 + 24 * √3)
theorem expediSqrtRe_def : expediSqrtRe = √(9 + 24 * √3) := by rfl

/-- Imaginary part $\sqrt{24\sqrt{3} - 9}$ of the principal square root of $18 + 6 i \sqrt{183}$. -/
noncomputable def expediSqrtIm : ℝ := √(24 * √3 - 9)
theorem expediSqrtIm_def : expediSqrtIm = √(24 * √3 - 9) := by rfl

/-- Principal complex square root $\sqrt{9 + 24\sqrt{3}} + i\sqrt{24\sqrt{3} - 9}$ of
$18 + 6 i \sqrt{183}$. -/
noncomputable def expediRadicandSqrt : ℂ := (expediSqrtRe : ℂ) + Complex.I * (expediSqrtIm : ℂ)
theorem expediRadicandSqrt_def :
    expediRadicandSqrt = (expediSqrtRe : ℂ) + Complex.I * (expediSqrtIm : ℂ) := by rfl

@[simp, grind =] theorem expediRadicandSqrt_re : expediRadicandSqrt.re = expediSqrtRe := by
  simp [expediRadicandSqrt_def]
@[simp, grind =] theorem expediRadicandSqrt_im : expediRadicandSqrt.im = expediSqrtIm := by
  simp [expediRadicandSqrt_def]

private lemma nine_lt_twenty_four_mul_sqrt_three : (9 : ℝ) < 24 * √3 := by
  have hsq : (9 : ℝ) ^ 2 < (24 * √3) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-- `expediSqrtRe` is strictly positive. -/
theorem expediSqrtRe_pos : 0 < expediSqrtRe := by
  rw [expediSqrtRe_def]; exact Real.sqrt_pos.mpr (by linarith [nine_lt_twenty_four_mul_sqrt_three])

/-- `expediSqrtIm` is strictly positive. -/
theorem expediSqrtIm_pos : 0 < expediSqrtIm := by
  rw [expediSqrtIm_def]; exact Real.sqrt_pos.mpr (by linarith [nine_lt_twenty_four_mul_sqrt_three])

/-- Exact square of `expediSqrtRe`. -/
theorem expediSqrtRe_sq : expediSqrtRe ^ 2 = 9 + 24 * √3 := by
  rw [expediSqrtRe_def, Real.sq_sqrt (by linarith [nine_lt_twenty_four_mul_sqrt_three])]

/-- Exact square of `expediSqrtIm`. -/
theorem expediSqrtIm_sq : expediSqrtIm ^ 2 = 24 * √3 - 9 := by
  rw [expediSqrtIm_def, Real.sq_sqrt (by linarith [nine_lt_twenty_four_mul_sqrt_three])]

/-- Difference of squares `expediSqrtRe ^ 2 - expediSqrtIm ^ 2 = 18`. -/
theorem expediSqrtRe_sq_sub_expediSqrtIm_sq : expediSqrtRe ^ 2 - expediSqrtIm ^ 2 = 18 := by
  rw [expediSqrtRe_sq, expediSqrtIm_sq]; ring

/-- Product identity `2 * expediSqrtRe * expediSqrtIm = 6 * √183`. -/
theorem two_mul_expediSqrtRe_mul_expediSqrtIm : 2 * expediSqrtRe * expediSqrtIm = 6 * √183 := by
  have hlhs : 0 ≤ 2 * expediSqrtRe * expediSqrtIm :=
    mul_nonneg (mul_nonneg (by norm_num) expediSqrtRe_pos.le) expediSqrtIm_pos.le
  rw [← sq_eq_sq₀ hlhs (mul_nonneg (by norm_num) (Real.sqrt_nonneg 183)),
    show (2 * expediSqrtRe * expediSqrtIm) ^ 2 = 4 * expediSqrtRe ^ 2 * expediSqrtIm ^ 2 by ring,
    expediSqrtRe_sq, expediSqrtIm_sq,
    show 4 * (9 + 24 * √3) * (24 * √3 - 9) = 4 * (576 * √3 ^ 2 - 81) by ring,
    mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Exact square identity `expediRadicandSqrt ^ 2 = 18 + 6 * i * √183`. -/
theorem expediRadicandSqrt_sq :
    expediRadicandSqrt ^ 2 = (18 : ℂ) + 6 * Complex.I * (√183 : ℂ) := by
  rw [expediRadicandSqrt_def]
  have hsq : ((expediSqrtRe : ℂ) + Complex.I * (expediSqrtIm : ℂ)) ^ 2 =
      ((expediSqrtRe ^ 2 - expediSqrtIm ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * expediSqrtRe * expediSqrtIm : ℝ) : ℂ) := by
    push_cast; linear_combination (expediSqrtIm : ℂ) ^ 2 * Complex.I_sq
  rw [hsq, expediSqrtRe_sq_sub_expediSqrtIm_sq, two_mul_expediSqrtRe_mul_expediSqrtIm]
  push_cast; ring

/-- Exact conjugate square identity `(star expediRadicandSqrt) ^ 2 = 18 - 6 * i * √183`. -/
theorem star_expediRadicandSqrt_sq :
    (star expediRadicandSqrt) ^ 2 = (18 : ℂ) - 6 * Complex.I * (√183 : ℂ) := by
  rw [← star_pow, expediRadicandSqrt_sq]; simp [sub_eq_add_neg]

/-- First complex fixed-point root $-\frac{1}{2} - \frac{1}{12}\sqrt{18 + 6i\sqrt{183}}$. -/
noncomputable def expediComplexRoot1 : ℂ := -1 / 2 - 1 / 12 * expediRadicandSqrt
theorem expediComplexRoot1_def :
    expediComplexRoot1 = -1 / 2 - 1 / 12 * expediRadicandSqrt := by rfl

/-- Second complex fixed-point root $-\frac{1}{2} - \frac{1}{12}\sqrt{18 - 6i\sqrt{183}}$. -/
noncomputable def expediComplexRoot2 : ℂ := -1 / 2 - 1 / 12 * star expediRadicandSqrt
theorem expediComplexRoot2_def :
    expediComplexRoot2 = -1 / 2 - 1 / 12 * star expediRadicandSqrt := by rfl

/-- Third complex fixed-point root $-\frac{1}{2} + \frac{1}{12}\sqrt{18 + 6i\sqrt{183}}$. -/
noncomputable def expediComplexRoot3 : ℂ := -1 / 2 + 1 / 12 * expediRadicandSqrt
theorem expediComplexRoot3_def :
    expediComplexRoot3 = -1 / 2 + 1 / 12 * expediRadicandSqrt := by rfl

/-- Fourth complex fixed-point root $-\frac{1}{2} + \frac{1}{12}\sqrt{18 - 6i\sqrt{183}}$. -/
noncomputable def expediComplexRoot4 : ℂ := -1 / 2 + 1 / 12 * star expediRadicandSqrt
theorem expediComplexRoot4_def :
    expediComplexRoot4 = -1 / 2 + 1 / 12 * star expediRadicandSqrt := by rfl

@[simp] theorem star_expediComplexRoot1 : star expediComplexRoot1 = expediComplexRoot2 := by
  simp [expediComplexRoot1_def, expediComplexRoot2_def]
@[simp] theorem star_expediComplexRoot3 : star expediComplexRoot3 = expediComplexRoot4 := by
  simp [expediComplexRoot3_def, expediComplexRoot4_def]

private lemma expediComplexRoot1_rect : expediComplexRoot1 =
    ((-1 / 2 - expediSqrtRe / 12 : ℝ) : ℂ) + Complex.I * ((-expediSqrtIm / 12 : ℝ) : ℂ) := by
  rw [expediComplexRoot1_def, expediRadicandSqrt_def]; push_cast; ring

private lemma expediComplexRoot3_rect : expediComplexRoot3 =
    ((-1 / 2 + expediSqrtRe / 12 : ℝ) : ℂ) + Complex.I * ((expediSqrtIm / 12 : ℝ) : ℂ) := by
  rw [expediComplexRoot3_def, expediRadicandSqrt_def]; push_cast; ring

@[simp, grind =] theorem expediComplexRoot1_re :
    expediComplexRoot1.re = -1 / 2 - expediSqrtRe / 12 := by simp [expediComplexRoot1_rect]
@[simp, grind =] theorem expediComplexRoot1_im :
    expediComplexRoot1.im = -expediSqrtIm / 12 := by simp [expediComplexRoot1_rect]
@[simp, grind =] theorem expediComplexRoot2_re :
    expediComplexRoot2.re = -1 / 2 - expediSqrtRe / 12 := by
  rw [← star_expediComplexRoot1, Complex.star_def, Complex.conj_re, expediComplexRoot1_re]
@[simp, grind =] theorem expediComplexRoot2_im : expediComplexRoot2.im = expediSqrtIm / 12 := by
  rw [← star_expediComplexRoot1, Complex.star_def, Complex.conj_im, expediComplexRoot1_im,
    neg_div, neg_neg]
@[simp, grind =] theorem expediComplexRoot3_re :
    expediComplexRoot3.re = -1 / 2 + expediSqrtRe / 12 := by simp [expediComplexRoot3_rect]
@[simp, grind =] theorem expediComplexRoot3_im : expediComplexRoot3.im = expediSqrtIm / 12 := by
  simp [expediComplexRoot3_rect]
@[simp, grind =] theorem expediComplexRoot4_re :
    expediComplexRoot4.re = -1 / 2 + expediSqrtRe / 12 := by
  rw [← star_expediComplexRoot3, Complex.star_def, Complex.conj_re, expediComplexRoot3_re]
@[simp, grind =] theorem expediComplexRoot4_im : expediComplexRoot4.im = -expediSqrtIm / 12 := by
  rw [← star_expediComplexRoot3, Complex.star_def, Complex.conj_im, expediComplexRoot3_im, neg_div]

/-- `expediComplexRoot1` has nonzero imaginary part. -/
theorem expediComplexRoot1_im_ne_zero : expediComplexRoot1.im ≠ 0 := by
  rw [expediComplexRoot1_im]; linarith [expediSqrtIm_pos]

/-- `expediComplexRoot2` has nonzero imaginary part. -/
theorem expediComplexRoot2_im_ne_zero : expediComplexRoot2.im ≠ 0 := by
  rw [expediComplexRoot2_im]; linarith [expediSqrtIm_pos]

/-- `expediComplexRoot3` has nonzero imaginary part. -/
theorem expediComplexRoot3_im_ne_zero : expediComplexRoot3.im ≠ 0 := by
  rw [expediComplexRoot3_im]; linarith [expediSqrtIm_pos]

/-- `expediComplexRoot4` has nonzero imaginary part. -/
theorem expediComplexRoot4_im_ne_zero : expediComplexRoot4.im ≠ 0 := by
  rw [expediComplexRoot4_im]; linarith [expediSqrtIm_pos]

/-- The four complex roots of the divergent-regime quartic are pairwise distinct. -/
theorem nodup_expediComplexRoots :
    [expediComplexRoot1, expediComplexRoot2, expediComplexRoot3, expediComplexRoot4].Nodup := by
  have hre := expediSqrtRe_pos; have him := expediSqrtIm_pos
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h | h)
    · linarith [congr_arg Complex.im h, expediComplexRoot1_im, expediComplexRoot2_im]
    · linarith [congr_arg Complex.re h, expediComplexRoot1_re, expediComplexRoot3_re]
    · linarith [congr_arg Complex.re h, expediComplexRoot1_re, expediComplexRoot4_re]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h)
    · linarith [congr_arg Complex.re h, expediComplexRoot2_re, expediComplexRoot3_re]
    · linarith [congr_arg Complex.re h, expediComplexRoot2_re, expediComplexRoot4_re]
  · simp only [List.mem_singleton]
    exact fun h ↦ by linarith [congr_arg Complex.im h, expediComplexRoot3_im, expediComplexRoot4_im]

private lemma eval_expedi_linear_factors (z : ℂ) :
    12 * (z - expediComplexRoot1) * (z - expediComplexRoot2) *
        (z - expediComplexRoot3) * (z - expediComplexRoot4) =
      4 + 12 * z ^ 4 + 24 * z ^ 3 + 15 * z ^ 2 + 3 * z := by
  have hp13 : (z - expediComplexRoot1) * (z - expediComplexRoot3) =
      (z + 1 / 2) ^ 2 - 1 / 8 - Complex.I * (√183 : ℂ) / 24 := by
    rw [expediComplexRoot1_def, expediComplexRoot3_def]
    linear_combination -(1 / 144 : ℂ) * expediRadicandSqrt_sq
  have hp24 : (z - expediComplexRoot2) * (z - expediComplexRoot4) =
      (z + 1 / 2) ^ 2 - 1 / 8 + Complex.I * (√183 : ℂ) / 24 := by
    rw [expediComplexRoot2_def, expediComplexRoot4_def]
    linear_combination -(1 / 144 : ℂ) * star_expediRadicandSqrt_sq
  have h183 : ((√183 : ℂ)) ^ 2 = (183 : ℂ) := by norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [show 12 * (z - expediComplexRoot1) * (z - expediComplexRoot2) *
        (z - expediComplexRoot3) * (z - expediComplexRoot4) =
      12 * ((z - expediComplexRoot1) * (z - expediComplexRoot3)) *
        ((z - expediComplexRoot2) * (z - expediComplexRoot4)) by ring, hp13, hp24,
    show 12 * ((z + 1 / 2) ^ 2 - 1 / 8 - Complex.I * (√183 : ℂ) / 24) *
        ((z + 1 / 2) ^ 2 - 1 / 8 + Complex.I * (√183 : ℂ) / 24) =
      12 * ((z + 1 / 2) ^ 2 - 1 / 8) ^ 2 - (1 / 48 : ℂ) * Complex.I ^ 2 * ((√183 : ℂ)) ^ 2 by ring,
    Complex.I_sq, h183]
  ring

/-- Exact complex linear factorization of `expediClearedQuartic` over $\mathbb{C}$. -/
theorem map_expediClearedQuartic_eq :
    expediClearedQuartic.map (algebraMap ℝ ℂ) =
      Polynomial.C (12 : ℂ) * (Polynomial.X - Polynomial.C expediComplexRoot1) *
        (Polynomial.X - Polynomial.C expediComplexRoot2) *
        (Polynomial.X - Polynomial.C expediComplexRoot3) *
        (Polynomial.X - Polynomial.C expediComplexRoot4) := by
  apply Polynomial.funext fun z ↦ ?_
  rw [expediClearedQuartic_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    Polynomial.map_X, map_ofNat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_sub]
  exact (eval_expedi_linear_factors z).symm

/-- Exact complex linear factorization of `(fixedPointQuartic 1 2 (1 / 2)).map (algebraMap ℝ ℂ)`
into its four non-real linear factors with leading coefficient $-3$. -/
theorem map_fixedPointQuartic_expedi_eq :
    (fixedPointQuartic 1 2 (1 / 2)).map (algebraMap ℝ ℂ) =
      Polynomial.C (-3 : ℂ) * (Polynomial.X - Polynomial.C expediComplexRoot1) *
        (Polynomial.X - Polynomial.C expediComplexRoot2) *
        (Polynomial.X - Polynomial.C expediComplexRoot3) *
        (Polynomial.X - Polynomial.C expediComplexRoot4) := by
  apply Polynomial.funext fun z ↦ ?_
  rw [fixedPointQuartic_expedi_eq, Polynomial.map_mul, Polynomial.map_C,
    map_expediClearedQuartic_eq]
  simp only [map_div₀, map_neg, map_one, map_ofNat, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_ofNat]
  ring

/-- Exact characterization of the complex roots of `fixedPointQuartic 1 2 (1 / 2)`. -/
theorem aeval_fixedPointQuartic_expedi_eq_zero_iff (z : ℂ) :
    Polynomial.aeval z (fixedPointQuartic 1 2 (1 / 2)) = 0 ↔
      z = expediComplexRoot1 ∨ z = expediComplexRoot2 ∨
        z = expediComplexRoot3 ∨ z = expediComplexRoot4 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_fixedPointQuartic_expedi_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
  tauto

/-- Exact characterization of the complex roots of `expediClearedQuartic`. -/
theorem aeval_expediClearedQuartic_eq_zero_iff (z : ℂ) :
    Polynomial.aeval z expediClearedQuartic = 0 ↔
      z = expediComplexRoot1 ∨ z = expediComplexRoot2 ∨
        z = expediComplexRoot3 ∨ z = expediComplexRoot4 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_expediClearedQuartic_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
  tauto

/-- Every complex root `z` of `fixedPointQuartic 1 2 (1 / 2)` satisfies
`|z.im| = expediSqrtIm / 12` and `0 < |z.im|`. -/
theorem abs_im_of_aeval_fixedPointQuartic_expedi_eq_zero {z : ℂ}
    (hz : Polynomial.aeval z (fixedPointQuartic 1 2 (1 / 2)) = 0) :
    |z.im| = expediSqrtIm / 12 ∧ 0 < |z.im| := by
  have him_pos : 0 < expediSqrtIm / 12 := div_pos expediSqrtIm_pos (by norm_num)
  suffices |z.im| = expediSqrtIm / 12 from ⟨this, this ▸ him_pos⟩
  rcases (aeval_fixedPointQuartic_expedi_eq_zero_iff z).mp hz with rfl | rfl | rfl | rfl
  · rw [expediComplexRoot1_im, neg_div, abs_neg, abs_of_pos him_pos]
  · rw [expediComplexRoot2_im, abs_of_pos him_pos]
  · rw [expediComplexRoot3_im, abs_of_pos him_pos]
  · rw [expediComplexRoot4_im, neg_div, abs_neg, abs_of_pos him_pos]

private lemma sqrt_lt_and_lt_sqrt {x a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hx0 : 0 ≤ x)
    (ha : a ^ 2 < x) (hb : x < b ^ 2) : a < √x ∧ √x < b :=
  ⟨by rw [← Real.sqrt_sq ha0]; exact Real.sqrt_lt_sqrt (sq_nonneg a) ha,
    by rw [← Real.sqrt_sq hb0]; exact Real.sqrt_lt_sqrt hx0 hb⟩

private lemma abs_expediSqrtRe_div_twelve_sub_lt :
    |expediSqrtRe / 12 - 59260031606 / 10 ^ 11| < 1 / 10 ^ 11 := by
  let a : ℝ := 12 * (59260031606 / 10 ^ 11 - 1 / 10 ^ 11)
  let b : ℝ := 12 * (59260031606 / 10 ^ 11 + 1 / 10 ^ 11)
  have hs3 : (24 * √3) ^ 2 = 1728 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha : (a ^ 2 - 9) ^ 2 < (24 * √3) ^ 2 := by rw [hs3]; norm_num [a]
  have hb : (24 * √3) ^ 2 < (b ^ 2 - 9) ^ 2 ∧ 0 ≤ b ^ 2 - 9 := by rw [hs3]; norm_num [b]
  obtain ⟨hl, hh⟩ := sqrt_lt_and_lt_sqrt (a := a) (b := b) (x := 9 + 24 * √3) (by norm_num [a])
    (by norm_num [b]) (by linarith [nine_lt_twenty_four_mul_sqrt_three])
    (by nlinarith [Real.sqrt_nonneg 3]) (by nlinarith [Real.sqrt_nonneg 3])
  rw [← expediSqrtRe_def] at hl hh; dsimp only [a, b] at hl hh
  rw [abs_lt]; constructor <;> linarith

private lemma abs_expediSqrtIm_div_twelve_sub_lt :
    |expediSqrtIm / 12 - 4755787365 / 10 ^ 10| < 1 / 10 ^ 10 := by
  let c : ℝ := 12 * (4755787365 / 10 ^ 10 - 1 / 10 ^ 10)
  let d : ℝ := 12 * (4755787365 / 10 ^ 10 + 1 / 10 ^ 10)
  have hs3 : (24 * √3) ^ 2 = 1728 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc : (c ^ 2 + 9) ^ 2 < (24 * √3) ^ 2 := by rw [hs3]; norm_num [c]
  have hd : (24 * √3) ^ 2 < (d ^ 2 + 9) ^ 2 := by rw [hs3]; norm_num [d]
  obtain ⟨hl, hh⟩ := sqrt_lt_and_lt_sqrt (a := c) (b := d) (x := 24 * √3 - 9) (by norm_num [c])
    (by norm_num [d]) (by linarith [nine_lt_twenty_four_mul_sqrt_three])
    (by nlinarith [Real.sqrt_nonneg 3]) (by nlinarith [Real.sqrt_nonneg 3])
  rw [← expediSqrtIm_def] at hl hh; dsimp only [c, d] at hl hh
  rw [abs_lt]; constructor <;> linarith

private lemma expediComplexRoot_enclosure_aux {z : ℂ} {sr si a b : ℝ}
    (hre_eq : z.re = -1 / 2 + sr * (expediSqrtRe / 12))
    (him_eq : z.im = si * (expediSqrtIm / 12)) (hsr : |sr| = 1) (hsi : |si| = 1)
    (ha : |-1 / 2 + sr * (59260031606 / 10 ^ 11) - a| + 1 / 10 ^ 11 ≤ 1 / 10 ^ 10)
    (hb : b = si * (4755787365 / 10 ^ 10)) :
    |z.re - a| < 1 / 10 ^ 9 ∧ |z.im - b| < 1 / 10 ^ 9 ∧
      ‖z - ((a : ℂ) + (b : ℂ) * Complex.I)‖ < 1 / 10 ^ 9 := by
  have hre10 : |z.re - a| < 1 / 10 ^ 10 := by
    rw [hre_eq, show -1 / 2 + sr * (expediSqrtRe / 12) - a =
      (-1 / 2 + sr * (59260031606 / 10 ^ 11) - a) +
        sr * (expediSqrtRe / 12 - 59260031606 / 10 ^ 11) by ring]
    have htri := abs_add_le (-1 / 2 + sr * (59260031606 / 10 ^ 11) - a)
      (sr * (expediSqrtRe / 12 - 59260031606 / 10 ^ 11))
    rw [abs_mul, hsr, one_mul] at htri; linarith [abs_expediSqrtRe_div_twelve_sub_lt]
  have him10 : |z.im - b| < 1 / 10 ^ 10 := by
    rw [him_eq, hb, show si * (expediSqrtIm / 12) - si * (4755787365 / 10 ^ 10) =
      si * (expediSqrtIm / 12 - 4755787365 / 10 ^ 10) by ring, abs_mul, hsi, one_mul]
    exact abs_expediSqrtIm_div_twelve_sub_lt
  have hle := Complex.norm_le_abs_re_add_abs_im (z - ((a : ℂ) + (b : ℂ) * Complex.I))
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im,
    Complex.add_im, Complex.mul_im, zero_add] at hle
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Decimal enclosure of `expediComplexRoot1` around $-1.092600316 - 0.4755787365 i$. -/
theorem expediComplexRoot1_enclosure :
    |expediComplexRoot1.re - (-1.092600316)| < 1 / 10 ^ 9 ∧
      |expediComplexRoot1.im - (-0.4755787365)| < 1 / 10 ^ 9 ∧
      ‖expediComplexRoot1 - ((-1.092600316 : ℝ) + (-0.4755787365 : ℝ) * Complex.I)‖ < 1 / 10 ^ 9 :=
  expediComplexRoot_enclosure_aux (sr := -1) (si := -1) (by rw [expediComplexRoot1_re]; ring)
    (by rw [expediComplexRoot1_im]; ring) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Decimal enclosure of `expediComplexRoot2` around $-1.092600316 + 0.4755787365 i$. -/
theorem expediComplexRoot2_enclosure :
    |expediComplexRoot2.re - (-1.092600316)| < 1 / 10 ^ 9 ∧
      |expediComplexRoot2.im - 0.4755787365| < 1 / 10 ^ 9 ∧
      ‖expediComplexRoot2 - ((-1.092600316 : ℝ) + (0.4755787365 : ℝ) * Complex.I)‖ < 1 / 10 ^ 9 :=
  expediComplexRoot_enclosure_aux (sr := -1) (si := 1) (by rw [expediComplexRoot2_re]; ring)
    (by rw [expediComplexRoot2_im]; ring) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Decimal enclosure of `expediComplexRoot3` around $0.09260031606 + 0.4755787365 i$. -/
theorem expediComplexRoot3_enclosure :
    |expediComplexRoot3.re - 0.09260031606| < 1 / 10 ^ 9 ∧
      |expediComplexRoot3.im - 0.4755787365| < 1 / 10 ^ 9 ∧
      ‖expediComplexRoot3 - ((0.09260031606 : ℝ) + (0.4755787365 : ℝ) * Complex.I)‖ < 1 / 10 ^ 9 :=
  expediComplexRoot_enclosure_aux (sr := 1) (si := 1) (by rw [expediComplexRoot3_re]; ring)
    (by rw [expediComplexRoot3_im]; ring) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Decimal enclosure of `expediComplexRoot4` around $0.09260031606 - 0.4755787365 i$. -/
theorem expediComplexRoot4_enclosure :
    |expediComplexRoot4.re - 0.09260031606| < 1 / 10 ^ 9 ∧
      |expediComplexRoot4.im - (-0.4755787365)| < 1 / 10 ^ 9 ∧
      ‖expediComplexRoot4 - ((0.09260031606 : ℝ) + (-0.4755787365 : ℝ) * Complex.I)‖ < 1 / 10 ^ 9 :=
  expediComplexRoot_enclosure_aux (sr := 1) (si := -1) (by rw [expediComplexRoot4_re]; ring)
    (by rw [expediComplexRoot4_im]; ring) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### 3. Orbit Limit Theorem, 2-Adic Nonsingularity Invariant, and Global Divergence -/

@[fun_prop]
private lemma continuous_mcfDet : Continuous mcfDet := by
  rw [show mcfDet = fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 - p.2.1 ^ 2 - p.2.2 ^ 2 from funext mcfDet_def]
  fun_prop

private lemma limit_eq_of_orbit_rel {f g : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ}
    {z : ℕ → ℝ × ℝ × ℝ} {L : ℝ × ℝ × ℝ} (hf : Continuous f) (hg : Continuous g)
    (hL : Tendsto z atTop (nhds L)) (hfg : ∀ n, f (z n, z (n + 1)) = g (z n, z (n + 1))) :
    f (L, L) = g (L, L) := by
  have hp : Tendsto (fun n ↦ (z n, z (n + 1))) atTop (nhds (L, L)) :=
    hL.prodMk_nhds ((tendsto_add_atTop_iff_nat 1).mpr hL)
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hp)
    (by rw [show f ∘ (fun n ↦ (z n, z (n + 1))) = g ∘ (fun n ↦ (z n, z (n + 1))) from
      funext hfg]; exact hg.continuousAt.tendsto.comp hp)

private lemma mcfStep_cleared_relations {α σ β γ : ℝ} {p q : ℝ × ℝ × ℝ}
    (hd : mcfDet p ≠ 0) (hq : q = mcfStep α σ β γ p) :
    (q.1 + σ) * mcfDet p = -α ^ 2 * p.1 ∧ (q.2.1 - β) * mcfDet p = α ^ 2 * p.2.1 ∧
      (q.2.2 - γ) * mcfDet p = -α ^ 2 * p.2.2 ∧
      ((q.1 + σ) ^ 2 - (q.2.1 - β) ^ 2 - (q.2.2 - γ) ^ 2) * mcfDet p = α ^ 4 := by
  have h1 : (q.1 + σ) * mcfDet p = -α ^ 2 * p.1 := by rw [hq, mcfStep_fst]; field_simp [hd]; ring
  have h2 : (q.2.1 - β) * mcfDet p = α ^ 2 * p.2.1 := by
    rw [hq, mcfStep_snd_fst]; field_simp [hd]; ring
  have h3 : (q.2.2 - γ) * mcfDet p = -α ^ 2 * p.2.2 := by
    rw [hq, mcfStep_snd_snd]; field_simp [hd]; ring
  have hsq : (((q.1 + σ) ^ 2 - (q.2.1 - β) ^ 2 - (q.2.2 - γ) ^ 2) * mcfDet p - α ^ 4) *
      mcfDet p = 0 := by
    rw [show (((q.1 + σ) ^ 2 - (q.2.1 - β) ^ 2 - (q.2.2 - γ) ^ 2) * mcfDet p - α ^ 4) * mcfDet p =
      ((q.1 + σ) * mcfDet p) ^ 2 - ((q.2.1 - β) * mcfDet p) ^ 2 -
        ((q.2.2 - γ) * mcfDet p) ^ 2 - α ^ 4 * mcfDet p by ring, h1, h2, h3, mcfDet_def]
    ring
  exact ⟨h1, h2, h3, by linarith [(mul_eq_zero.mp hsq).resolve_right hd]⟩

/-- Any finite limit `L` of a valid real MCF orbit `z` is a nonsingular fixed point of
`mcfStep α σ β γ` (with `mcfDet L ≠ 0`). -/
theorem isMcfFixedPoint_of_tendsto_orbit {α σ β γ : ℝ} {z : ℕ → ℝ × ℝ × ℝ} {L : ℝ × ℝ × ℝ}
    (hz : IsValidMcfOrbit α σ β γ z) (hL : Tendsto z atTop (nhds L)) :
    IsMcfFixedPoint α σ β γ L := by
  have hstep := isValidMcfOrbit_iff.mp hz
  by_cases hα : α = 0
  · subst hα
    have hconst : ∀ n, z (n + 1) = (-σ, β, γ) := fun n ↦ by
      rw [(hstep n).2]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    have hL_eq : L = (-σ, β, γ) := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hL)
      (by simp_rw [hconst]; exact tendsto_const_nhds)
    have hd1 : mcfDet (-σ, β, γ) ≠ 0 := by have h := (hstep 1).1; rwa [hconst 0] at h
    rw [isMcfFixedPoint_iff, hL_eq]
    exact ⟨hd1, Prod.ext (by simp) (Prod.ext (by simp) (by simp))⟩
  · have hrel := fun n ↦ mcfStep_cleared_relations (hstep n).1 (hstep n).2
    have hprod_eq : ((L.1 + σ) ^ 2 - (L.2.1 - β) ^ 2 - (L.2.2 - γ) ^ 2) * mcfDet L = α ^ 4 :=
      limit_eq_of_orbit_rel
        (f := fun pq ↦ ((pq.2.1 + σ) ^ 2 - (pq.2.2.1 - β) ^ 2 - (pq.2.2.2 - γ) ^ 2) * mcfDet pq.1)
        (g := fun _ ↦ α ^ 4) (by fun_prop) (by fun_prop) hL fun n ↦ (hrel n).2.2.2
    have hdL : mcfDet L ≠ 0 := fun hd0 ↦
      pow_ne_zero 4 hα (by rw [hd0, mul_zero] at hprod_eq; exact hprod_eq.symm)
    have hu_eq : (L.1 + σ) * mcfDet L = -α ^ 2 * L.1 :=
      limit_eq_of_orbit_rel (f := fun pq ↦ (pq.2.1 + σ) * mcfDet pq.1)
        (g := fun pq ↦ -α ^ 2 * pq.1.1) (by fun_prop) (by fun_prop) hL fun n ↦ (hrel n).1
    have hx_eq : (L.2.1 - β) * mcfDet L = α ^ 2 * L.2.1 :=
      limit_eq_of_orbit_rel (f := fun pq ↦ (pq.2.2.1 - β) * mcfDet pq.1)
        (g := fun pq ↦ α ^ 2 * pq.1.2.1) (by fun_prop) (by fun_prop) hL fun n ↦ (hrel n).2.1
    have hy_eq : (L.2.2 - γ) * mcfDet L = -α ^ 2 * L.2.2 :=
      limit_eq_of_orbit_rel (f := fun pq ↦ (pq.2.2.2 - γ) * mcfDet pq.1)
        (g := fun pq ↦ -α ^ 2 * pq.1.2.2) (by fun_prop) (by fun_prop) hL fun n ↦ (hrel n).2.2.1
    exact isMcfFixedPoint_iff.mpr ⟨hdL, Prod.ext (by rw [mcfStep_fst]; field_simp [hdL]; linarith)
      (Prod.ext (by rw [mcfStep_snd_fst]; field_simp [hdL]; linarith)
        (by rw [mcfStep_snd_snd]; field_simp [hdL]; linarith))⟩

/-- Universal real orbit divergence at $(\alpha, \sigma, \beta, \gamma) = (1, 1, 2, 1/2)$: no
valid real MCF orbit converges to a finite limit in $\mathbb{R}^3$. -/
theorem not_exists_tendsto_of_isValidMcfOrbit_expedi {z : ℕ → ℝ × ℝ × ℝ}
    (hz : IsValidMcfOrbit 1 1 2 (1 / 2) z) : ¬ ∃ L : ℝ × ℝ × ℝ, Tendsto z atTop (nhds L) :=
  fun ⟨L, hL⟩ ↦ not_exists_isMcfFixedPoint_expedi ⟨L, isMcfFixedPoint_of_tendsto_orbit hz hL⟩

/-- Canonical MCF trajectory at $(\alpha, \sigma, \beta, \gamma) = (1, 1, 2, 1/2)$ starting from
`mcfInit 1 2 (1 / 2) = (-1, 2, 1 / 2)`. -/
noncomputable def expediOrbit (n : ℕ) : ℝ × ℝ × ℝ :=
  (mcfStep 1 1 2 (1 / 2))^[n] (mcfInit 1 2 (1 / 2))
theorem expediOrbit_def (n : ℕ) :
    expediOrbit n = (mcfStep 1 1 2 (1 / 2))^[n] (mcfInit 1 2 (1 / 2)) := by rfl

@[simp, grind =] theorem expediOrbit_zero : expediOrbit 0 = mcfInit 1 2 (1 / 2) := by rfl
@[simp, grind =] theorem expediOrbit_succ (n : ℕ) :
    expediOrbit (n + 1) = mcfStep 1 1 2 (1 / 2) (expediOrbit n) :=
  Function.iterate_succ_apply' (mcfStep 1 1 2 (1 / 2)) n (mcfInit 1 2 (1 / 2))

private lemma odd_int_cast_ne_zero {q : ℤ} (hq : Odd q) : (q : ℝ) ≠ 0 :=
  let ⟨k, hk⟩ := hq; hk ▸ by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)

private lemma mcfDet_odd_rat {p r q : ℤ} (hq : (q : ℝ) ≠ 0) :
    mcfDet ((p : ℝ) / q, 2 * (r : ℝ) / q, -(p : ℝ) / (2 * q)) =
      ((3 * p ^ 2 - 16 * r ^ 2 : ℤ) : ℝ) / (4 * (q : ℝ) ^ 2) := by
  rw [mcfDet_mk]; push_cast; field_simp [hq]; ring

/-- Exact 2-adic rational representation of `expediOrbit n` with odd numerator `p` and odd
denominator `q`: at every step `n`, `expediOrbit n = (p / q, 2 r / q, -p / (2 q))`. -/
theorem expediOrbit_odd_rat_invariant (n : ℕ) :
    ∃ p r q : ℤ, Odd p ∧ Odd q ∧
      expediOrbit n = ((p : ℝ) / (q : ℝ), (2 * (r : ℝ)) / (q : ℝ), -(p : ℝ) / (2 * (q : ℝ))) := by
  induction n with
  | zero =>
      refine ⟨-1, 1, 1, by decide, by decide, ?_⟩; rw [expediOrbit_zero, mcfInit_def]; norm_num
  | succ n ih =>
      rcases ih with ⟨p, r, q, hp_odd, hq_odd, hn⟩
      set M : ℤ := 3 * p ^ 2 - 16 * r ^ 2
      have hM_odd : Odd M := (Odd.mul (by decide) hp_odd.pow).sub_even ⟨8 * r ^ 2, by ring⟩
      have hp'_odd : Odd (-(M + 4 * p * q)) := (hM_odd.add_even ⟨2 * p * q, by ring⟩).neg
      have hq_ne : (q : ℝ) ≠ 0 := odd_int_cast_ne_zero hq_odd
      have hM_ne : (M : ℝ) ≠ 0 := odd_int_cast_ne_zero hM_odd
      have hdet : mcfDet (expediOrbit n) = (M : ℝ) / (4 * (q : ℝ) ^ 2) := by
        rw [hn, mcfDet_odd_rat hq_ne]
      refine ⟨-(M + 4 * p * q), M + 4 * r * q, M, hp'_odd, hM_odd, ?_⟩
      rw [expediOrbit_succ]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [mcfStep_fst, hdet, hn]; dsimp only; push_cast; field_simp [hq_ne, hM_ne]; ring
      · rw [mcfStep_snd_fst, hdet, hn]; dsimp only; push_cast; field_simp [hq_ne, hM_ne]
      · rw [mcfStep_snd_snd, hdet, hn]; dsimp only; push_cast; field_simp [hq_ne, hM_ne]; ring

/-- Every iterate `expediOrbit n` has nonzero determinant `mcfDet (expediOrbit n) ≠ 0`. -/
theorem mcfDet_expediOrbit_ne_zero (n : ℕ) : mcfDet (expediOrbit n) ≠ 0 := by
  rcases expediOrbit_odd_rat_invariant n with ⟨p, r, q, hp_odd, hq_odd, hn⟩
  have hM_ne : ((3 * p ^ 2 - 16 * r ^ 2 : ℤ) : ℝ) ≠ 0 :=
    odd_int_cast_ne_zero ((Odd.mul (by decide) hp_odd.pow).sub_even ⟨8 * r ^ 2, by ring⟩)
  have hq_ne : (q : ℝ) ≠ 0 := odd_int_cast_ne_zero hq_odd
  rw [hn, mcfDet_odd_rat hq_ne]
  exact div_ne_zero hM_ne (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq_ne))

/-- `expediOrbit` is a globally valid nonsingular MCF orbit. -/
theorem isValidMcfOrbit_expediOrbit : IsValidMcfOrbit 1 1 2 (1 / 2) expediOrbit :=
  isValidMcfOrbit_iff.mpr fun n ↦ ⟨mcfDet_expediOrbit_ne_zero n, expediOrbit_succ n⟩

/-- `expediOrbit` does not converge to any limit in $\mathbb{R}^3$. -/
theorem not_exists_tendsto_expediOrbit : ¬ ∃ L : ℝ × ℝ × ℝ, Tendsto expediOrbit atTop (nhds L) :=
  not_exists_tendsto_of_isValidMcfOrbit_expedi isValidMcfOrbit_expediOrbit

private lemma tendsto_zero_of_sq_tendsto_zero {f : ℕ → ℝ}
    (hf : Tendsto (fun n ↦ f n ^ 2) atTop (nhds 0)) : Tendsto f atTop (nhds 0) := by
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hf
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hsqrt

/-- Even the scalar diagonal coordinate `n ↦ (expediOrbit n).1` of `expediOrbit` does not converge
to any finite real limit. -/
theorem not_exists_tendsto_expediOrbit_fst :
    ¬ ∃ u : ℝ, Tendsto (fun n ↦ (expediOrbit n).1) atTop (nhds u) := by
  rintro ⟨u, hu⟩
  let uSeq := fun n ↦ (expediOrbit n).1; let xSeq := fun n ↦ (expediOrbit n).2.1
  let ySeq := fun n ↦ (expediOrbit n).2.2; let dSeq := fun n ↦ mcfDet (expediOrbit n)
  have hu' : Tendsto uSeq atTop (nhds u) := hu
  have hy : Tendsto ySeq atTop (nhds (-(1 / 2) * u)) := by
    rw [show ySeq = fun n ↦ -(1 / 2) * uSeq n from funext fun n ↦ by
      linarith [isValidMcfOrbit_expediOrbit.linear_invariant expediOrbit_zero n]]
    exact tendsto_const_nhds.mul hu'
  have hu_succ : Tendsto (fun n ↦ uSeq (n + 1)) atTop (nhds u) :=
    (tendsto_add_atTop_iff_nat 1).mpr hu'
  have hstep_u : ∀ n, uSeq (n + 1) + 1 = -(uSeq n / dSeq n) := fun n ↦ by
    dsimp only [uSeq, dSeq]; rw [expediOrbit_succ, mcfStep_fst]; ring
  have hstep_x : ∀ n, xSeq (n + 1) = 2 + xSeq n / dSeq n := fun n ↦ by
    dsimp only [xSeq, dSeq]; rw [expediOrbit_succ, mcfStep_snd_fst]; ring
  have hx_sq_eq : ∀ n, xSeq n ^ 2 = uSeq n ^ 2 - ySeq n ^ 2 - dSeq n := fun n ↦ by
    dsimp only [uSeq, xSeq, ySeq, dSeq]; rw [mcfDet_def]; ring
  suffices ∃ x : ℝ, Tendsto xSeq atTop (nhds x) from
    let ⟨x, hx⟩ := this
    not_exists_tendsto_expediOrbit ⟨(u, x, -(1 / 2) * u), hu'.prodMk_nhds (hx.prodMk_nhds hy)⟩
  by_cases hu1 : u = -1
  · subst hu1
    have hinv_d : Tendsto (fun n ↦ 1 / dSeq n) atTop (nhds 0) := by
      have hlim : Tendsto (fun n ↦ -(uSeq (n + 1) + 1) / uSeq n) atTop (nhds (-(-1 + 1) / (-1))) :=
        (hu_succ.add tendsto_const_nhds).neg.div hu' (by norm_num)
      rw [show (-(-1 + 1) / (-1) : ℝ) = 0 by norm_num] at hlim; refine hlim.congr' ?_
      filter_upwards [hu'.eventually_ne (by norm_num : (-1 : ℝ) ≠ 0)] with n hun
      have hd : dSeq n ≠ 0 := mcfDet_expediOrbit_ne_zero n; rw [hstep_u n]; field_simp [hun, hd]
    have hxd_sq : Tendsto (fun n ↦ (xSeq n / dSeq n) ^ 2) atTop (nhds 0) := by
      rw [show (fun n ↦ (xSeq n / dSeq n) ^ 2) =
        fun n ↦ (uSeq n ^ 2 - ySeq n ^ 2) * (1 / dSeq n) ^ 2 - 1 / dSeq n from funext fun n ↦ by
          have hd : dSeq n ≠ 0 := mcfDet_expediOrbit_ne_zero n; rw [div_pow, hx_sq_eq n]
          field_simp [hd],
        show (0 : ℝ) = ((-1) ^ 2 - (-(1 / 2) * (-1)) ^ 2) * 0 ^ 2 - 0 by norm_num]
      exact (((hu'.pow 2).sub (hy.pow 2)).mul (hinv_d.pow 2)).sub hinv_d
    have h2 := (tendsto_const_nhds (x := (2 : ℝ))).add (tendsto_zero_of_sq_tendsto_zero hxd_sq)
    rw [add_zero, ← funext hstep_x] at h2; exact ⟨2, (tendsto_add_atTop_iff_nat 1).mp h2⟩
  · have hu1_ne : u + 1 ≠ 0 := fun h ↦ hu1 (by linarith)
    have hd_lim : Tendsto dSeq atTop (nhds (-u / (u + 1))) := by
      refine (Tendsto.congr' ?_ (show Tendsto (fun n ↦ -uSeq n / (uSeq (n + 1) + 1)) atTop
        (nhds (-u / (u + 1))) from hu'.neg.div (hu_succ.add tendsto_const_nhds) hu1_ne))
      filter_upwards [(hu_succ.add tendsto_const_nhds).eventually_ne hu1_ne] with n hn
      have hs := hstep_u n; have hd : dSeq n ≠ 0 := mcfDet_expediOrbit_ne_zero n
      rw [div_eq_iff hn]; field_simp [hd] at hs; linarith
    set S : ℝ := u ^ 2 - (-(1 / 2) * u) ^ 2 - (-u / (u + 1))
    have hx_sq : Tendsto (fun n ↦ xSeq n ^ 2) atTop (nhds S) := by
      rw [show (fun n ↦ xSeq n ^ 2) = fun n ↦ uSeq n ^ 2 - ySeq n ^ 2 - dSeq n from funext hx_sq_eq]
      exact ((hu'.pow 2).sub (hy.pow 2)).sub hd_lim
    by_cases hu0 : u = 0
    · rw [show S = 0 by simp [S, hu0]] at hx_sq; exact ⟨0, tendsto_zero_of_sq_tendsto_zero hx_sq⟩
    · have hd_ne : -u / (u + 1) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu0) hu1_ne
      have hx_succ_sq := (tendsto_add_atTop_iff_nat 1).mpr hx_sq
      have hxd_sq : Tendsto (fun n ↦ (xSeq n / dSeq n) ^ 2) atTop
          (nhds (S / (-u / (u + 1)) ^ 2)) := by
        rw [show (fun n ↦ (xSeq n / dSeq n) ^ 2) = fun n ↦ xSeq n ^ 2 / dSeq n ^ 2 from
          funext fun n ↦ div_pow _ _ 2]
        exact hx_sq.div (hd_lim.pow 2) (pow_ne_zero 2 hd_ne)
      have hx_succ : Tendsto (fun n ↦ xSeq (n + 1)) atTop
          (nhds ((S - S / (-u / (u + 1)) ^ 2 + 4) / 4)) := by
        rw [show (fun n ↦ xSeq (n + 1)) =
          fun n ↦ (xSeq (n + 1) ^ 2 - (xSeq n / dSeq n) ^ 2 + 4) / 4 from
            funext fun n ↦ by rw [hstep_x n]; ring]
        exact ((hx_succ_sq.sub hxd_sq).add tendsto_const_nhds).div_const 4
      exact ⟨(S - S / (-u / (u + 1)) ^ 2 + 4) / 4, (tendsto_add_atTop_iff_nat 1).mp hx_succ⟩

private lemma expediOrbit_first_four : (expediOrbit 0).1 = -1 ∧ (expediOrbit 1).1 = -17 / 13 ∧
    (expediOrbit 2).1 = -101 / 33 ∧ (expediOrbit 3).1 = -519 / 923 := by
  have h0 : expediOrbit 0 = (-1, 2, 1 / 2) := by rw [expediOrbit_zero, mcfInit_def]
  have h1 : expediOrbit 1 = (-17 / 13, 18 / 13, 17 / 26) := by
    rw [expediOrbit_succ, h0, mcfStep_def]; dsimp only; rw [mcfDet_mk]; norm_num
  have h2 : expediOrbit 2 = (-101 / 33, -2 / 11, 101 / 66) := by
    rw [expediOrbit_succ, h1, mcfStep_def]; dsimp only; rw [mcfDet_mk]; norm_num
  refine ⟨by rw [h0], by rw [h1], by rw [h2], ?_⟩
  rw [expediOrbit_succ, mcfStep_fst, h2]; dsimp only; rw [mcfDet_mk]; norm_num

/-- The diagonal MCF sequence `n ↦ (expediOrbit n).1` is not monotone (`u_1 < u_0`). -/
theorem not_monotone_expediOrbit_fst : ¬ Monotone (fun n ↦ (expediOrbit n).1) := fun h ↦ by
  obtain ⟨h0, h1, -, -⟩ := expediOrbit_first_four; linarith [h (Nat.zero_le 1)]

/-- The diagonal MCF sequence `n ↦ (expediOrbit n).1` is not antitone (`u_2 < u_3`). -/
theorem not_antitone_expediOrbit_fst : ¬ Antitone (fun n ↦ (expediOrbit n).1) := fun h ↦ by
  obtain ⟨-, -, h2, h3⟩ := expediOrbit_first_four; linarith [h (by decide : 2 ≤ 3)]

end Papers.arxiv_2504_16424

end
