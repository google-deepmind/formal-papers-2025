module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guowei Dai, Yingxin Sun, "Complete spectrum
   of the Robin eigenvalue problem on the ball", arXiv:2510.26331,
   https://arxiv.org/abs/2510.26331. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2510_26331.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Section 2: Spectrum of the One-Dimensional Robin Problem on $(0, 1)$

This module formalizes Section 2 of Guowei Dai and Yingxin Sun,
*"Complete spectrum of the Robin eigenvalue problem on the ball"* (`arXiv:2510.26331v3`),
including the analytic properties of the characteristic branches $\alpha_\pm$, Proposition 2.1
(parts (a), (b), and (c)), the critical threshold $\alpha = -2$ for negative eigenvalues, and the
asymptotic limits as $\alpha \to -\infty$.
-/

public section

namespace Papers.arxiv_2510_26331

open Set Filter Real
open scoped Real Topology

/-! ## Section 2.1: Trigonometric Helpers and Positive-Spectrum Characteristic Branches -/

private lemma one_sub_cos_pos_of_sin_ne_zero {k : ℝ} (hsin : sin k ≠ 0) :
    0 < 1 - cos k := by
  have h1 : 0 < sin k ^ 2 := sq_pos_of_ne_zero hsin
  have h2 : cos k ^ 2 < 1 := by linarith [sin_sq_add_cos_sq k]
  have h3 : cos k < 1 := (abs_lt.mp ((sq_lt_one_iff_abs_lt_one (cos k)).mp h2)).2
  linarith

private lemma one_add_cos_pos_of_sin_ne_zero {k : ℝ} (hsin : sin k ≠ 0) :
    0 < 1 + cos k := by
  have h1 : 0 < sin k ^ 2 := sq_pos_of_ne_zero hsin
  have h2 : cos k ^ 2 < 1 := by linarith [sin_sq_add_cos_sq k]
  have h3 : -1 < cos k := (abs_lt.mp ((sq_lt_one_iff_abs_lt_one (cos k)).mp h2)).1
  linarith

private lemma add_sin_pos_of_pos {k : ℝ} (hk : 0 < k) :
    0 < k + sin k := by
  by_cases h1 : k < π
  · linarith [sin_pos_of_pos_of_lt_pi hk h1]
  · push Not at h1
    have hpi : 1 < π / 2 := by simpa [sin_pi_div_two] using sin_lt pi_div_two_pos
    linarith [neg_one_le_sin k, hpi]

private lemma sub_sin_pos_of_pos {k : ℝ} (hk : 0 < k) :
    0 < k - sin k := by
  linarith [sin_lt hk]

private lemma one_sub_cos_div_sin_eq_tan_half {t : ℝ} (hsin : sin t ≠ 0) :
    (1 - cos t) / sin t = tan (t / 2) := by
  have ht : t = 2 * (t / 2) := by ring
  have hsin2 : sin t = 2 * sin (t / 2) * cos (t / 2) := by
    conv_lhs => rw [ht]
    exact sin_two_mul (t / 2)
  have hcos2 : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
    conv_lhs => rw [ht]
    exact cos_two_mul_eq_one_sub (t / 2)
  have hs_ne : sin (t / 2) ≠ 0 := by
    intro h0
    apply hsin
    rw [hsin2, h0]
    ring
  rw [hcos2, hsin2, tan_eq_sin_div_cos]
  have hnum : 1 - (1 - 2 * sin (t / 2) ^ 2) = 2 * sin (t / 2) * sin (t / 2) := by ring
  rw [hnum, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hs_ne)]

private lemma one_add_cos_div_sin_eq_cot_half {t : ℝ} (hsin : sin t ≠ 0) :
    (1 + cos t) / sin t = cos (t / 2) / sin (t / 2) := by
  have ht : t = 2 * (t / 2) := by ring
  have hsin2 : sin t = 2 * sin (t / 2) * cos (t / 2) := by
    conv_lhs => rw [ht]
    exact sin_two_mul (t / 2)
  have hcos2 : cos t = 2 * cos (t / 2) ^ 2 - 1 := by
    conv_lhs => rw [ht]
    exact cos_two_mul (t / 2)
  have hc_ne : cos (t / 2) ≠ 0 := by
    intro h0
    apply hsin
    rw [hsin2, h0]
    ring
  rw [hcos2, hsin2]
  have hnum : 1 + (2 * cos (t / 2) ^ 2 - 1) = cos (t / 2) * (2 * cos (t / 2)) := by ring
  have hden : 2 * sin (t / 2) * cos (t / 2) = sin (t / 2) * (2 * cos (t / 2)) := by ring
  rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero two_ne_zero hc_ne)]

/-- For $k > 0$ with $\sin k \neq 0$, the positive branch $\alpha_+(k)$ is strictly positive
(`Robin_spectral.tex`, lines 330, 378). -/
theorem oneDimAlphaPlusPos_pos {k : ℝ} (hk : 0 < k) (hsin : sin k ≠ 0) :
    0 < oneDimAlphaPlusPos k := by
  rw [oneDimAlphaPlusPos_def]
  rcases lt_or_gt_of_ne hsin with hlt | hgt
  · rw [abs_of_neg hlt]
    have h1 : -k * cos k / sin k + k / -sin k = k * (1 + cos k) / (-sin k) := by
      rw [div_neg]
      ring
    rw [h1]
    exact div_pos (mul_pos hk (one_add_cos_pos_of_sin_ne_zero hsin)) (neg_pos.mpr hlt)
  · rw [abs_of_pos hgt]
    have h1 : -k * cos k / sin k + k / sin k = k * (1 - cos k) / sin k := by ring
    rw [h1]
    exact div_pos (mul_pos hk (one_sub_cos_pos_of_sin_ne_zero hsin)) hgt

/-- For $k > 0$ with $\sin k \neq 0$, the negative branch $\alpha_-(k)$ is strictly negative
(`Robin_spectral.tex`, lines 330, 378). -/
theorem oneDimAlphaMinusPos_neg {k : ℝ} (hk : 0 < k) (hsin : sin k ≠ 0) :
    oneDimAlphaMinusPos k < 0 := by
  rw [oneDimAlphaMinusPos_def]
  rcases lt_or_gt_of_ne hsin with hlt | hgt
  · rw [abs_of_neg hlt]
    have h1 : -k * cos k / sin k - k / -sin k = -(k * (1 - cos k) / (-sin k)) := by
      rw [div_neg]
      ring
    rw [h1, neg_lt_zero]
    exact div_pos (mul_pos hk (one_sub_cos_pos_of_sin_ne_zero hsin)) (neg_pos.mpr hlt)
  · rw [abs_of_pos hgt]
    have h1 : -k * cos k / sin k - k / sin k = -(k * (1 + cos k) / sin k) := by ring
    rw [h1, neg_lt_zero]
    exact div_pos (mul_pos hk (one_add_cos_pos_of_sin_ne_zero hsin)) hgt

/-- Factorization of the Bucur–Freitas–Kennedy quadratic relation into the two branches
$\alpha_+(k)$ and $\alpha_-(k)$ for $\sin k \neq 0$ (`Robin_spectral.tex`, lines 326–330). -/
theorem oneDimAlphaPos_mul_sub_eq_quadratic {k : ℝ} (hsin : sin k ≠ 0) (α : ℝ) :
    (α - oneDimAlphaPlusPos k) * (α - oneDimAlphaMinusPos k) =
      α ^ 2 + 2 * α * k * (cos k / sin k) - k ^ 2 := by
  rw [oneDimAlphaPlusPos_def, oneDimAlphaMinusPos_def]
  have habs : |sin k| ≠ 0 := abs_ne_zero.mpr hsin
  have hsq : |sin k| ^ 2 = sin k ^ 2 := sq_abs (sin k)
  have htrig : cos k ^ 2 - 1 = -sin k ^ 2 := by linarith [sin_sq_add_cos_sq k]
  calc
    (α - (-k * cos k / sin k + k / |sin k|)) * (α - (-k * cos k / sin k - k / |sin k|))
        = α ^ 2 + 2 * α * k * (cos k / sin k) +
            (k ^ 2 * cos k ^ 2 / sin k ^ 2 - k ^ 2 / |sin k| ^ 2) := by ring
    _ = α ^ 2 + 2 * α * k * (cos k / sin k) +
          k ^ 2 * (cos k ^ 2 - 1) / sin k ^ 2 := by
        rw [hsq]
        ring
    _ = α ^ 2 + 2 * α * k * (cos k / sin k) - k ^ 2 := by
        rw [htrig]
        have hsin2 : sin k ^ 2 ≠ 0 := pow_ne_zero 2 hsin
        field_simp [hsin2]
        ring

/-- Equivalence between the characteristic branch equations $\alpha = \alpha_\pm(k)$ and the
Bucur–Freitas–Kennedy quadratic relation $\alpha^2 + 2\alpha k \cot k - k^2 = 0$ for
$\sin k \neq 0$ (`Robin_spectral.tex`, lines 326–330). -/
theorem eq_oneDimAlphaPos_iff_quadratic {α k : ℝ} (hsin : sin k ≠ 0) :
    (α = oneDimAlphaPlusPos k ∨ α = oneDimAlphaMinusPos k) ↔
      α ^ 2 + 2 * α * k * (cos k / sin k) - k ^ 2 = 0 := by
  rw [← oneDimAlphaPos_mul_sub_eq_quadratic hsin α, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Equivalence between the characteristic branch equations $\alpha = \alpha_\pm(k)$ and the
cleared trigonometric boundary relation $(\alpha^2 - k^2)\sin k + 2\alpha k \cos k = 0$ for
$\sin k \neq 0$ (`Robin_spectral.tex`, lines 326–330). -/
theorem eq_oneDimAlphaPos_iff_sin_cos_rel {α k : ℝ} (hsin : sin k ≠ 0) :
    (α = oneDimAlphaPlusPos k ∨ α = oneDimAlphaMinusPos k) ↔
      (α ^ 2 - k ^ 2) * sin k + 2 * α * k * cos k = 0 := by
  rw [eq_oneDimAlphaPos_iff_quadratic hsin]
  have hrel :
      (α ^ 2 + 2 * α * k * (cos k / sin k) - k ^ 2) * sin k =
        (α ^ 2 - k ^ 2) * sin k + 2 * α * k * cos k := by
    have h1 : 2 * α * k * (cos k / sin k) * sin k = 2 * α * k * cos k := by
      rw [mul_assoc, div_mul_cancel₀ _ hsin]
    linarith
  rw [← hrel, mul_eq_zero]
  simp [hsin]

/-! ## Section 2.2: Branch Formulas, Derivatives, and Monotonicity on $(j\pi, (j+1)\pi)$ -/

/-- For $k \in (j\pi, (j+1)\pi)$, the shifted angle $k - j\pi \in (0, \pi)$ has strictly positive
sine (`Robin_spectral.tex`, line 408). -/
theorem sin_sub_nat_mul_pi_pos {j : ℕ} {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    0 < sin (k - (j : ℝ) * π) := by
  refine sin_pos_of_pos_of_lt_pi ?_ ?_
  · linarith [hk.1]
  · linarith [hk.2]

theorem sin_eq_neg_one_pow_mul_sin_sub {j : ℕ} (k : ℝ) :
    sin k = (-1 : ℝ) ^ j * sin (k - (j : ℝ) * π) := by
  have hk : k = (k - (j : ℝ) * π) + (j : ℝ) * π := by ring
  conv_lhs => rw [hk]
  exact sin_add_nat_mul_pi (k - (j : ℝ) * π) j

theorem cos_eq_neg_one_pow_mul_cos_sub {j : ℕ} (k : ℝ) :
    cos k = (-1 : ℝ) ^ j * cos (k - (j : ℝ) * π) := by
  have hk : k = (k - (j : ℝ) * π) + (j : ℝ) * π := by ring
  conv_lhs => rw [hk]
  exact cos_add_nat_mul_pi (k - (j : ℝ) * π) j

theorem abs_sin_eq_sin_sub_of_mem_Ioo {j : ℕ} {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    |sin k| = sin (k - (j : ℝ) * π) := by
  rw [sin_eq_neg_one_pow_mul_sin_sub, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_pos (sin_sub_nat_mul_pi_pos hk)]

theorem sin_ne_zero_of_mem_Ioo_nat_mul_pi {j : ℕ} {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    sin k ≠ 0 := by
  rw [ ← abs_ne_zero, abs_sin_eq_sin_sub_of_mem_Ioo hk]
  exact ne_of_gt (sin_sub_nat_mul_pi_pos hk)

theorem pos_of_mem_Ioo_nat_mul_pi {j : ℕ} {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    0 < k := by
  have hj : 0 ≤ (j : ℝ) * π := mul_nonneg (Nat.cast_nonneg j) (le_of_lt pi_pos)
  linarith [hk.1]

/-- On $(j\pi, (j+1)\pi)$ with $j$ even, $\sin k > 0$ and
$\alpha_+(k) = k(1 - \cos k)/\sin k$ (`Robin_spectral.tex`, lines 382, 408). -/
theorem oneDimAlphaPlusPos_eq_of_even {j : ℕ} (hj : Even j) {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    oneDimAlphaPlusPos k = k * (1 - cos k) / sin k := by
  have hsin_pos : 0 < sin k := by
    rw [sin_eq_neg_one_pow_mul_sin_sub, hj.neg_one_pow, one_mul]
    exact sin_sub_nat_mul_pi_pos hk
  rw [oneDimAlphaPlusPos_def, abs_of_pos hsin_pos]
  ring

/-- On $(j\pi, (j+1)\pi)$ with $j$ even, $\sin k > 0$ and
$\alpha_-(k) = -k(1 + \cos k)/\sin k$ (`Robin_spectral.tex`, lines 382, 408). -/
theorem oneDimAlphaMinusPos_eq_of_even {j : ℕ} (hj : Even j) {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    oneDimAlphaMinusPos k = -k * (1 + cos k) / sin k := by
  have hsin_pos : 0 < sin k := by
    rw [sin_eq_neg_one_pow_mul_sin_sub, hj.neg_one_pow, one_mul]
    exact sin_sub_nat_mul_pi_pos hk
  rw [oneDimAlphaMinusPos_def, abs_of_pos hsin_pos]
  ring

/-- On $(j\pi, (j+1)\pi)$ with $j$ odd, $\sin k < 0$ and
$\alpha_+(k) = -k(1 + \cos k)/\sin k$ (`Robin_spectral.tex`, lines 378, 408). -/
theorem oneDimAlphaPlusPos_eq_of_odd {j : ℕ} (hj : Odd j) {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    oneDimAlphaPlusPos k = -k * (1 + cos k) / sin k := by
  have hsin_neg : sin k < 0 := by
    rw [sin_eq_neg_one_pow_mul_sin_sub, hj.neg_one_pow]
    linarith [sin_sub_nat_mul_pi_pos hk]
  rw [oneDimAlphaPlusPos_def, abs_of_neg hsin_neg, div_neg]
  ring

/-- On $(j\pi, (j+1)\pi)$ with $j$ odd, $\sin k < 0$ and
$\alpha_-(k) = k(1 - \cos k)/\sin k$ (`Robin_spectral.tex`, lines 378, 408). -/
theorem oneDimAlphaMinusPos_eq_of_odd {j : ℕ} (hj : Odd j) {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    oneDimAlphaMinusPos k = k * (1 - cos k) / sin k := by
  have hsin_neg : sin k < 0 := by
    rw [sin_eq_neg_one_pow_mul_sin_sub, hj.neg_one_pow]
    linarith [sin_sub_nat_mul_pi_pos hk]
  rw [oneDimAlphaMinusPos_def, abs_of_neg hsin_neg, div_neg]
  ring

/-- For any $j \in \mathbb{N}$ and $k \in (j\pi, (j+1)\pi)$,
$\alpha_+(k) = k \tan((k - j\pi)/2)$ (`Robin_spectral.tex`, lines 382, 408). -/
theorem oneDimAlphaPlusPos_eq_mul_tan_half_sub {j : ℕ} {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    oneDimAlphaPlusPos k = k * tan ((k - (j : ℝ) * π) / 2) := by
  have hne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have hsin_sub : sin (k - (j : ℝ) * π) ≠ 0 := ne_of_gt (sin_sub_nat_mul_pi_pos hk)
  rw [oneDimAlphaPlusPos_def, abs_sin_eq_sin_sub_of_mem_Ioo hk,
    sin_eq_neg_one_pow_mul_sin_sub (j := j), cos_eq_neg_one_pow_mul_cos_sub (j := j)]
  have h1 :
      -k * ((-1 : ℝ) ^ j * cos (k - (j : ℝ) * π)) / ((-1 : ℝ) ^ j * sin (k - (j : ℝ) * π)) +
          k / sin (k - (j : ℝ) * π) =
        k * ((1 - cos (k - (j : ℝ) * π)) / sin (k - (j : ℝ) * π)) := by
    have hdiv :
        -k * ((-1 : ℝ) ^ j * cos (k - (j : ℝ) * π)) / ((-1 : ℝ) ^ j * sin (k - (j : ℝ) * π)) =
          -k * cos (k - (j : ℝ) * π) / sin (k - (j : ℝ) * π) := by
      rw [show -k * ((-1 : ℝ) ^ j * cos (k - (j : ℝ) * π)) =
        (-1 : ℝ) ^ j * (-k * cos (k - (j : ℝ) * π)) by ring,
        mul_div_mul_left _ _ hne]
    rw [hdiv]
    ring
  rw [h1, one_sub_cos_div_sin_eq_tan_half hsin_sub]

/-- For any $j \in \mathbb{N}$ and $k \in (j\pi, (j+1)\pi)$,
$\alpha_-(k) = -k \cot((k - j\pi)/2)$ (`Robin_spectral.tex`, lines 382, 408). -/
theorem oneDimAlphaMinusPos_eq_neg_mul_cot_half_sub {j : ℕ} {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    oneDimAlphaMinusPos k =
      -k * (cos ((k - (j : ℝ) * π) / 2) / sin ((k - (j : ℝ) * π) / 2)) := by
  have hne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have hsin_sub : sin (k - (j : ℝ) * π) ≠ 0 := ne_of_gt (sin_sub_nat_mul_pi_pos hk)
  rw [oneDimAlphaMinusPos_def, abs_sin_eq_sin_sub_of_mem_Ioo hk,
    sin_eq_neg_one_pow_mul_sin_sub (j := j), cos_eq_neg_one_pow_mul_cos_sub (j := j)]
  have h1 :
      -k * ((-1 : ℝ) ^ j * cos (k - (j : ℝ) * π)) / ((-1 : ℝ) ^ j * sin (k - (j : ℝ) * π)) -
          k / sin (k - (j : ℝ) * π) =
        -k * ((1 + cos (k - (j : ℝ) * π)) / sin (k - (j : ℝ) * π)) := by
    have hdiv :
        -k * ((-1 : ℝ) ^ j * cos (k - (j : ℝ) * π)) / ((-1 : ℝ) ^ j * sin (k - (j : ℝ) * π)) =
          -k * cos (k - (j : ℝ) * π) / sin (k - (j : ℝ) * π) := by
      rw [show -k * ((-1 : ℝ) ^ j * cos (k - (j : ℝ) * π)) =
        (-1 : ℝ) ^ j * (-k * cos (k - (j : ℝ) * π)) by ring,
        mul_div_mul_left _ _ hne]
    rw [hdiv]
    ring
  rw [h1, one_add_cos_div_sin_eq_cot_half hsin_sub]

/-- On $(0, \pi)$, $\alpha_+(k) = k(1 - \cos k)/\sin k$ (`Robin_spectral.tex`, line 382). -/
theorem oneDimAlphaPlusPos_eq_on_Ioo_zero_pi {k : ℝ} (hk : k ∈ Ioo 0 π) :
    oneDimAlphaPlusPos k = k * (1 - cos k) / sin k := by
  have hk0 : k ∈ Ioo (((0 : ℕ) : ℝ) * π) ((((0 : ℕ) : ℝ) + 1) * π) := by simpa using hk
  exact oneDimAlphaPlusPos_eq_of_even Even.zero hk0

/-- On $(0, \pi)$, $\alpha_+(k) = k \tan(k/2)$ (`Robin_spectral.tex`, line 382). -/
theorem oneDimAlphaPlusPos_eq_mul_tan_half {k : ℝ} (hk : k ∈ Ioo 0 π) :
    oneDimAlphaPlusPos k = k * tan (k / 2) := by
  have hk0 : k ∈ Ioo (((0 : ℕ) : ℝ) * π) ((((0 : ℕ) : ℝ) + 1) * π) := by simpa using hk
  simpa using oneDimAlphaPlusPos_eq_mul_tan_half_sub hk0

/-- On $(0, \pi)$, $\alpha_-(k) = -k(1 + \cos k)/\sin k$ (`Robin_spectral.tex`, line 382). -/
theorem oneDimAlphaMinusPos_eq_on_Ioo_zero_pi {k : ℝ} (hk : k ∈ Ioo 0 π) :
    oneDimAlphaMinusPos k = -k * (1 + cos k) / sin k := by
  have hk0 : k ∈ Ioo (((0 : ℕ) : ℝ) * π) ((((0 : ℕ) : ℝ) + 1) * π) := by simpa using hk
  exact oneDimAlphaMinusPos_eq_of_even Even.zero hk0

/-- On $(0, \pi)$, $\alpha_-(k) = -k \cot(k/2)$ (`Robin_spectral.tex`, line 382). -/
theorem oneDimAlphaMinusPos_eq_neg_mul_cot_half {k : ℝ} (hk : k ∈ Ioo 0 π) :
    oneDimAlphaMinusPos k = -k * (cos (k / 2) / sin (k / 2)) := by
  have hk0 : k ∈ Ioo (((0 : ℕ) : ℝ) * π) ((((0 : ℕ) : ℝ) + 1) * π) := by simpa using hk
  simpa using oneDimAlphaMinusPos_eq_neg_mul_cot_half_sub hk0

private lemma hasDerivAt_mul_one_sub_cos_div_sin {k : ℝ} (hsin : sin k ≠ 0) :
    HasDerivAt (fun x ↦ x * (1 - cos x) / sin x)
      ((1 - cos k) * (k + sin k) / sin k ^ 2) k := by
  have hnum : HasDerivAt (fun x ↦ x * (1 - cos x)) (1 * (1 - cos k) + k * (0 - -sin k)) k :=
    (hasDerivAt_id k).mul ((hasDerivAt_const k 1).sub (hasDerivAt_cos k))
  have hquot := hnum.div (hasDerivAt_sin k) hsin
  refine hquot.congr_deriv ?_
  have htrig : sin k ^ 2 = (1 - cos k) * (1 + cos k) := by
    linarith [sin_sq_add_cos_sq k]
  calc
    ((1 * (1 - cos k) + k * (0 - -sin k)) * sin k - k * (1 - cos k) * cos k) / sin k ^ 2
        = ((1 - cos k) * (sin k - k * cos k) + k * sin k ^ 2) / sin k ^ 2 := by ring
    _ = ((1 - cos k) * (sin k - k * cos k) + k * ((1 - cos k) * (1 + cos k))) / sin k ^ 2 := by
        rw [htrig]
    _ = (1 - cos k) * (k + sin k) / sin k ^ 2 := by ring

private lemma hasDerivAt_neg_mul_one_add_cos_div_sin {k : ℝ} (hsin : sin k ≠ 0) :
    HasDerivAt (fun x ↦ -x * (1 + cos x) / sin x)
      ((1 + cos k) * (k - sin k) / sin k ^ 2) k := by
  have hnum : HasDerivAt (fun x ↦ -x * (1 + cos x)) (-1 * (1 + cos k) + -k * (0 + -sin k)) k :=
    (hasDerivAt_id k).neg.mul ((hasDerivAt_const k 1).add (hasDerivAt_cos k))
  have hquot := hnum.div (hasDerivAt_sin k) hsin
  refine hquot.congr_deriv ?_
  have htrig : sin k ^ 2 = (1 + cos k) * (1 - cos k) := by
    linarith [sin_sq_add_cos_sq k]
  calc
    ((-1 * (1 + cos k) + -k * (0 + -sin k)) * sin k - -k * (1 + cos k) * cos k) / sin k ^ 2
        = ((1 + cos k) * (k * cos k - sin k) + k * sin k ^ 2) / sin k ^ 2 := by ring
    _ = ((1 + cos k) * (k * cos k - sin k) + k * ((1 + cos k) * (1 - cos k))) / sin k ^ 2 := by
        rw [htrig]
    _ = (1 + cos k) * (k - sin k) / sin k ^ 2 := by ring

/-- Derivative of $\alpha_+$ on $(j\pi, (j+1)\pi)$ for even $j$
(`Robin_spectral.tex`, line 390). -/
theorem hasDerivAt_oneDimAlphaPlusPos_of_even {j : ℕ} (hj : Even j) {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    HasDerivAt oneDimAlphaPlusPos ((1 - cos k) * (k + sin k) / sin k ^ 2) k := by
  have hsin : sin k ≠ 0 := sin_ne_zero_of_mem_Ioo_nat_mul_pi hk
  have hev : oneDimAlphaPlusPos =ᶠ[𝓝 k] fun x ↦ x * (1 - cos x) / sin x :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hk) fun x hx ↦
      oneDimAlphaPlusPos_eq_of_even hj hx
  exact (hasDerivAt_mul_one_sub_cos_div_sin hsin).congr_of_eventuallyEq hev

/-- Derivative of $\alpha_-$ on $(j\pi, (j+1)\pi)$ for even $j$
(`Robin_spectral.tex`, line 404). -/
theorem hasDerivAt_oneDimAlphaMinusPos_of_even {j : ℕ} (hj : Even j) {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    HasDerivAt oneDimAlphaMinusPos ((1 + cos k) * (k - sin k) / sin k ^ 2) k := by
  have hsin : sin k ≠ 0 := sin_ne_zero_of_mem_Ioo_nat_mul_pi hk
  have hev : oneDimAlphaMinusPos =ᶠ[𝓝 k] fun x ↦ -x * (1 + cos x) / sin x :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hk) fun x hx ↦
      oneDimAlphaMinusPos_eq_of_even hj hx
  exact (hasDerivAt_neg_mul_one_add_cos_div_sin hsin).congr_of_eventuallyEq hev

/-- Derivative of $\alpha_+$ on $(j\pi, (j+1)\pi)$ for odd $j$
(`Robin_spectral.tex`, line 408). -/
theorem hasDerivAt_oneDimAlphaPlusPos_of_odd {j : ℕ} (hj : Odd j) {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    HasDerivAt oneDimAlphaPlusPos ((1 + cos k) * (k - sin k) / sin k ^ 2) k := by
  have hsin : sin k ≠ 0 := sin_ne_zero_of_mem_Ioo_nat_mul_pi hk
  have hev : oneDimAlphaPlusPos =ᶠ[𝓝 k] fun x ↦ -x * (1 + cos x) / sin x :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hk) fun x hx ↦
      oneDimAlphaPlusPos_eq_of_odd hj hx
  exact (hasDerivAt_neg_mul_one_add_cos_div_sin hsin).congr_of_eventuallyEq hev

/-- Derivative of $\alpha_-$ on $(j\pi, (j+1)\pi)$ for odd $j$
(`Robin_spectral.tex`, line 408). -/
theorem hasDerivAt_oneDimAlphaMinusPos_of_odd {j : ℕ} (hj : Odd j) {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    HasDerivAt oneDimAlphaMinusPos ((1 - cos k) * (k + sin k) / sin k ^ 2) k := by
  have hsin : sin k ≠ 0 := sin_ne_zero_of_mem_Ioo_nat_mul_pi hk
  have hev : oneDimAlphaMinusPos =ᶠ[𝓝 k] fun x ↦ x * (1 - cos x) / sin x :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hk) fun x hx ↦
      oneDimAlphaMinusPos_eq_of_odd hj hx
  exact (hasDerivAt_mul_one_sub_cos_div_sin hsin).congr_of_eventuallyEq hev

/-- Derivative formula $\alpha_+'(k) = (1 - \cos k)(k + \sin k)/\sin^2 k$ on $(0, \pi)$
(`Robin_spectral.tex`, line 390). -/
theorem hasDerivAt_oneDimAlphaPlusPos_Ioo_zero_pi {k : ℝ} (hk : k ∈ Ioo 0 π) :
    HasDerivAt oneDimAlphaPlusPos ((1 - cos k) * (k + sin k) / sin k ^ 2) k := by
  have hk0 : k ∈ Ioo (((0 : ℕ) : ℝ) * π) ((((0 : ℕ) : ℝ) + 1) * π) := by simpa using hk
  exact hasDerivAt_oneDimAlphaPlusPos_of_even Even.zero hk0

/-- Derivative formula $\alpha_-'(k) = (1 + \cos k)(k - \sin k)/\sin^2 k$ on $(0, \pi)$
(`Robin_spectral.tex`, line 404). -/
theorem hasDerivAt_oneDimAlphaMinusPos_Ioo_zero_pi {k : ℝ} (hk : k ∈ Ioo 0 π) :
    HasDerivAt oneDimAlphaMinusPos ((1 + cos k) * (k - sin k) / sin k ^ 2) k := by
  have hk0 : k ∈ Ioo (((0 : ℕ) : ℝ) * π) ((((0 : ℕ) : ℝ) + 1) * π) := by simpa using hk
  exact hasDerivAt_oneDimAlphaMinusPos_of_even Even.zero hk0

/-- Strict positivity of $\alpha_+'(k)$ on every interval $(j\pi, (j+1)\pi)$
(`Robin_spectral.tex`, lines 390, 408). -/
theorem deriv_oneDimAlphaPlusPos_pos {j : ℕ} {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    0 < deriv oneDimAlphaPlusPos k := by
  have hk_pos : 0 < k := pos_of_mem_Ioo_nat_mul_pi hk
  have hsin : sin k ≠ 0 := sin_ne_zero_of_mem_Ioo_nat_mul_pi hk
  rcases Nat.even_or_odd j with hj | hj
  · rw [(hasDerivAt_oneDimAlphaPlusPos_of_even hj hk).deriv]
    exact div_pos (mul_pos (one_sub_cos_pos_of_sin_ne_zero hsin) (add_sin_pos_of_pos hk_pos))
      (sq_pos_of_ne_zero hsin)
  · rw [(hasDerivAt_oneDimAlphaPlusPos_of_odd hj hk).deriv]
    exact div_pos (mul_pos (one_add_cos_pos_of_sin_ne_zero hsin) (sub_sin_pos_of_pos hk_pos))
      (sq_pos_of_ne_zero hsin)

/-- Strict positivity of $\alpha_-'(k)$ on every interval $(j\pi, (j+1)\pi)$
(`Robin_spectral.tex`, lines 404, 408). -/
theorem deriv_oneDimAlphaMinusPos_pos {j : ℕ} {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    0 < deriv oneDimAlphaMinusPos k := by
  have hk_pos : 0 < k := pos_of_mem_Ioo_nat_mul_pi hk
  have hsin : sin k ≠ 0 := sin_ne_zero_of_mem_Ioo_nat_mul_pi hk
  rcases Nat.even_or_odd j with hj | hj
  · rw [(hasDerivAt_oneDimAlphaMinusPos_of_even hj hk).deriv]
    exact div_pos (mul_pos (one_add_cos_pos_of_sin_ne_zero hsin) (sub_sin_pos_of_pos hk_pos))
      (sq_pos_of_ne_zero hsin)
  · rw [(hasDerivAt_oneDimAlphaMinusPos_of_odd hj hk).deriv]
    exact div_pos (mul_pos (one_sub_cos_pos_of_sin_ne_zero hsin) (add_sin_pos_of_pos hk_pos))
      (sq_pos_of_ne_zero hsin)

theorem continuousOn_oneDimAlphaPlusPos (j : ℕ) :
    ContinuousOn oneDimAlphaPlusPos (Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) := by
  intro k hk
  rcases Nat.even_or_odd j with hj | hj
  · exact (hasDerivAt_oneDimAlphaPlusPos_of_even hj hk).continuousAt.continuousWithinAt
  · exact (hasDerivAt_oneDimAlphaPlusPos_of_odd hj hk).continuousAt.continuousWithinAt

theorem continuousOn_oneDimAlphaMinusPos (j : ℕ) :
    ContinuousOn oneDimAlphaMinusPos (Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) := by
  intro k hk
  rcases Nat.even_or_odd j with hj | hj
  · exact (hasDerivAt_oneDimAlphaMinusPos_of_even hj hk).continuousAt.continuousWithinAt
  · exact (hasDerivAt_oneDimAlphaMinusPos_of_odd hj hk).continuousAt.continuousWithinAt

/-- The positive branch $\alpha_+$ is strictly increasing on each open interval $(j\pi, (j+1)\pi)$
(`Robin_spectral.tex`, lines 392, 408). -/
theorem strictMonoOn_oneDimAlphaPlusPos (j : ℕ) :
    StrictMonoOn oneDimAlphaPlusPos (Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_oneDimAlphaPlusPos j) ?_
  intro k hk
  rw [interior_Ioo] at hk
  exact deriv_oneDimAlphaPlusPos_pos hk

/-- The negative branch $\alpha_-$ is strictly increasing on each open interval $(j\pi, (j+1)\pi)$
(`Robin_spectral.tex`, lines 406, 408). -/
theorem strictMonoOn_oneDimAlphaMinusPos (j : ℕ) :
    StrictMonoOn oneDimAlphaMinusPos (Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_oneDimAlphaMinusPos j) ?_
  intro k hk
  rw [interior_Ioo] at hk
  exact deriv_oneDimAlphaMinusPos_pos hk

/-! ## Section 2.3: Endpoint Limits and Surjectivity of $\alpha_\pm$ on $(j\pi, (j+1)\pi)$ -/

private lemma eventually_mem_Ioo_nhdsGT {a b : ℝ} (hab : a < b) :
    ∀ᶠ k in 𝓝[>] a, k ∈ Ioo a b :=
  eventually_nhdsWithin_iff.mpr ((eventually_lt_nhds hab).mono fun _ hk1 hk2 ↦ ⟨hk2, hk1⟩)

private lemma eventually_mem_Ioo_nhdsLT {a b : ℝ} (hab : a < b) :
    ∀ᶠ k in 𝓝[<] b, k ∈ Ioo a b :=
  eventually_nhdsWithin_iff.mpr ((eventually_gt_nhds hab).mono fun _ hk1 hk2 ↦ ⟨hk1, hk2⟩)

private lemma nat_mul_pi_lt_succ_mul_pi (j : ℕ) :
    (j : ℝ) * π < ((j : ℝ) + 1) * π := by
  nlinarith [pi_pos]

/-- As $k \to (j\pi)^+$, $\alpha_+(k) \to 0$ (`Robin_spectral.tex`, lines 388, 408). -/
theorem tendsto_oneDimAlphaPlusPos_right (j : ℕ) :
    Tendsto oneDimAlphaPlusPos (𝓝[>] ((j : ℝ) * π)) (𝓝 0) := by
  have hev :
      (fun k ↦ k * tan ((k - (j : ℝ) * π) / 2)) =ᶠ[𝓝[>] ((j : ℝ) * π)]
        oneDimAlphaPlusPos :=
    (eventually_mem_Ioo_nhdsGT (nat_mul_pi_lt_succ_mul_pi j)).mono fun k hk ↦
      (oneDimAlphaPlusPos_eq_mul_tan_half_sub hk).symm
  refine Tendsto.congr' hev ?_
  have hcont : ContinuousAt (fun k ↦ k * (sin ((k - (j : ℝ) * π) / 2) /
      cos ((k - (j : ℝ) * π) / 2))) ((j : ℝ) * π) := by
    have harg : Continuous (fun k : ℝ ↦ (k - (j : ℝ) * π) / 2) := by fun_prop
    refine ContinuousAt.mul continuousAt_id (ContinuousAt.div ?_ ?_ ?_)
    · exact (continuous_sin.comp harg).continuousAt
    · exact (continuous_cos.comp harg).continuousAt
    · simp
  have hlim : (fun k ↦ k * tan ((k - (j : ℝ) * π) / 2)) =
      fun k ↦ k * (sin ((k - (j : ℝ) * π) / 2) / cos ((k - (j : ℝ) * π) / 2)) := by
    ext k
    rw [tan_eq_sin_div_cos]
  rw [hlim]
  have hval : ((j : ℝ) * π) * (sin (((j : ℝ) * π - (j : ℝ) * π) / 2) /
      cos (((j : ℝ) * π - (j : ℝ) * π) / 2)) = 0 := by simp
  conv_rhs => rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- As $k \to ((j+1)\pi)^-$, $\alpha_+(k) \to +\infty$ (`Robin_spectral.tex`, lines 388, 408). -/
theorem tendsto_oneDimAlphaPlusPos_left (j : ℕ) :
    Tendsto oneDimAlphaPlusPos (𝓝[<] (((j : ℝ) + 1) * π)) atTop := by
  have hev :
      (fun k ↦ (k * sin ((k - (j : ℝ) * π) / 2)) *
        (cos ((k - (j : ℝ) * π) / 2))⁻¹) =ᶠ[𝓝[<] (((j : ℝ) + 1) * π)]
        oneDimAlphaPlusPos :=
    (eventually_mem_Ioo_nhdsLT (nat_mul_pi_lt_succ_mul_pi j)).mono fun k hk ↦ by
      dsimp only
      rw [oneDimAlphaPlusPos_eq_mul_tan_half_sub hk, tan_eq_sin_div_cos]
      ring
  refine Tendsto.congr' hev ?_
  have harg_val : (((j : ℝ) + 1) * π - (j : ℝ) * π) / 2 = π / 2 := by ring
  have harg : Continuous (fun k : ℝ ↦ (k - (j : ℝ) * π) / 2) := by fun_prop
  have hnum : Tendsto (fun k ↦ k * sin ((k - (j : ℝ) * π) / 2))
      (𝓝[<] (((j : ℝ) + 1) * π)) (𝓝 (((j : ℝ) + 1) * π)) := by
    have hc : Continuous (fun k : ℝ ↦ k * sin ((k - (j : ℝ) * π) / 2)) :=
      continuous_id.mul (continuous_sin.comp harg)
    have hv : (((j : ℝ) + 1) * π) * sin ((((j : ℝ) + 1) * π - (j : ℝ) * π) / 2) =
        ((j : ℝ) + 1) * π := by
      rw [harg_val, sin_pi_div_two, mul_one]
    conv_rhs => rw [← hv]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcos_nhds : Tendsto (fun k ↦ cos ((k - (j : ℝ) * π) / 2))
      (𝓝[<] (((j : ℝ) + 1) * π)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun k : ℝ ↦ cos ((k - (j : ℝ) * π) / 2)) :=
        continuous_cos.comp harg
      have hv : cos ((((j : ℝ) + 1) * π - (j : ℝ) * π) / 2) = 0 := by
        rw [harg_val, cos_pi_div_two]
      conv_rhs => rw [← hv]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · refine (eventually_mem_Ioo_nhdsLT (nat_mul_pi_lt_succ_mul_pi j)).mono fun k hk ↦ ?_
      refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · linarith [hk.1, pi_pos]
      · linarith [hk.2]
  have hnum_pos : 0 < ((j : ℝ) + 1) * π := by
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith [pi_pos]
  exact Tendsto.pos_mul_atTop hnum_pos hnum (tendsto_inv_nhdsGT_zero.comp hcos_nhds)

/-- As $k \to ((j+1)\pi)^-$, $\alpha_-(k) \to 0$ (`Robin_spectral.tex`, lines 396, 408). -/
theorem tendsto_oneDimAlphaMinusPos_left (j : ℕ) :
    Tendsto oneDimAlphaMinusPos (𝓝[<] (((j : ℝ) + 1) * π)) (𝓝 0) := by
  have hev :
      (fun k ↦ -k * (cos ((k - (j : ℝ) * π) / 2) /
        sin ((k - (j : ℝ) * π) / 2))) =ᶠ[𝓝[<] (((j : ℝ) + 1) * π)]
        oneDimAlphaMinusPos :=
    (eventually_mem_Ioo_nhdsLT (nat_mul_pi_lt_succ_mul_pi j)).mono fun k hk ↦
      (oneDimAlphaMinusPos_eq_neg_mul_cot_half_sub hk).symm
  refine Tendsto.congr' hev ?_
  have harg_val : (((j : ℝ) + 1) * π - (j : ℝ) * π) / 2 = π / 2 := by ring
  have harg : Continuous (fun k : ℝ ↦ (k - (j : ℝ) * π) / 2) := by fun_prop
  have hcont : ContinuousAt (fun k ↦ -k * (cos ((k - (j : ℝ) * π) / 2) /
      sin ((k - (j : ℝ) * π) / 2))) (((j : ℝ) + 1) * π) := by
    refine ContinuousAt.mul continuous_neg.continuousAt (ContinuousAt.div ?_ ?_ ?_)
    · exact (continuous_cos.comp harg).continuousAt
    · exact (continuous_sin.comp harg).continuousAt
    · rw [harg_val, sin_pi_div_two]
      exact one_ne_zero
  have hval : -(((j : ℝ) + 1) * π) * (cos ((((j : ℝ) + 1) * π - (j : ℝ) * π) / 2) /
      sin ((((j : ℝ) + 1) * π - (j : ℝ) * π) / 2)) = 0 := by
    rw [harg_val, cos_pi_div_two, sin_pi_div_two]
    ring
  conv_rhs => rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- As $k \to 0^+$, $\alpha_-(k) \to -2$ (`Robin_spectral.tex`, line 400). -/
theorem tendsto_oneDimAlphaMinusPos_right_zero :
    Tendsto oneDimAlphaMinusPos (𝓝[>] 0) (𝓝 (-2)) := by
  have hev :
      (fun k ↦ (-2 * cos (k / 2)) / (sin (k / 2) / (k / 2))) =ᶠ[𝓝[>] 0]
        oneDimAlphaMinusPos :=
    (eventually_mem_Ioo_nhdsGT pi_pos).mono fun k hk ↦ by
      dsimp only
      rw [oneDimAlphaMinusPos_eq_neg_mul_cot_half hk, div_div_eq_mul_div]
      ring
  refine Tendsto.congr' hev ?_
  have hhalf_ne : Tendsto (fun k : ℝ ↦ k / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun k : ℝ ↦ k / 2) := by fun_prop
      have hv : (0 : ℝ) / 2 = 0 := by ring
      conv_rhs => rw [← hv]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun k (hk : 0 < k) ↦ ne_of_gt (half_pos hk)
  have hden : Tendsto (fun k : ℝ ↦ sin (k / 2) / (k / 2)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sin_div_nhdsNE_zero.comp hhalf_ne
  have hnum : Tendsto (fun k : ℝ ↦ -2 * cos (k / 2)) (𝓝[>] 0) (𝓝 (-2)) := by
    have hc : Continuous (fun k : ℝ ↦ -2 * cos (k / 2)) := by fun_prop
    have hv : -2 * cos ((0 : ℝ) / 2) = -2 := by simp
    conv_rhs => rw [← hv]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv := hnum.div hden one_ne_zero
  rwa [div_one] at hdiv

/-- For $j \ge 1$, as $k \to (j\pi)^+$, $\alpha_-(k) \to -\infty$
(`Robin_spectral.tex`, line 408). -/
theorem tendsto_oneDimAlphaMinusPos_right_of_pos {j : ℕ} (hj : 1 ≤ j) :
    Tendsto oneDimAlphaMinusPos (𝓝[>] ((j : ℝ) * π)) atBot := by
  rw [← tendsto_neg_atTop_iff]
  have hev :
      (fun k ↦ (k * cos ((k - (j : ℝ) * π) / 2)) *
        (sin ((k - (j : ℝ) * π) / 2))⁻¹) =ᶠ[𝓝[>] ((j : ℝ) * π)]
        fun k ↦ -oneDimAlphaMinusPos k :=
    (eventually_mem_Ioo_nhdsGT (nat_mul_pi_lt_succ_mul_pi j)).mono fun k hk ↦ by
      dsimp only
      rw [oneDimAlphaMinusPos_eq_neg_mul_cot_half_sub hk]
      ring
  refine Tendsto.congr' hev ?_
  have harg : Continuous (fun k : ℝ ↦ (k - (j : ℝ) * π) / 2) := by fun_prop
  have hnum : Tendsto (fun k ↦ k * cos ((k - (j : ℝ) * π) / 2))
      (𝓝[>] ((j : ℝ) * π)) (𝓝 ((j : ℝ) * π)) := by
    have hc : Continuous (fun k : ℝ ↦ k * cos ((k - (j : ℝ) * π) / 2)) :=
      continuous_id.mul (continuous_cos.comp harg)
    have hv : ((j : ℝ) * π) * cos (((j : ℝ) * π - (j : ℝ) * π) / 2) = (j : ℝ) * π := by simp
    conv_rhs => rw [← hv]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsin_nhds : Tendsto (fun k ↦ sin ((k - (j : ℝ) * π) / 2))
      (𝓝[>] ((j : ℝ) * π)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun k : ℝ ↦ sin ((k - (j : ℝ) * π) / 2)) :=
        continuous_sin.comp harg
      have hv : sin (((j : ℝ) * π - (j : ℝ) * π) / 2) = 0 := by simp
      conv_rhs => rw [← hv]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · refine (eventually_mem_Ioo_nhdsGT (nat_mul_pi_lt_succ_mul_pi j)).mono fun k hk ↦ ?_
      refine sin_pos_of_pos_of_lt_pi ?_ ?_
      · linarith [hk.1]
      · linarith [hk.2, pi_pos]
  have hnum_pos : 0 < (j : ℝ) * π := by
    have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact mul_pos (by linarith) pi_pos
  exact Tendsto.pos_mul_atTop hnum_pos hnum (tendsto_inv_nhdsGT_zero.comp hsin_nhds)

private lemma existsUnique_mem_Ioo_of_strictMonoOn {f : ℝ → ℝ} {a b y : ℝ}
    (hcont : ContinuousOn f (Ioo a b)) (hmono : StrictMonoOn f (Ioo a b))
    (hleft : ∃ x₁ ∈ Ioo a b, f x₁ < y) (hright : ∃ x₂ ∈ Ioo a b, y < f x₂) :
    ∃! x, x ∈ Ioo a b ∧ f x = y := by
  rcases hleft with ⟨x₁, hx₁, hfx₁⟩
  rcases hright with ⟨x₂, hx₂, hfx₂⟩
  have hx₁₂ : x₁ ≤ x₂ := by
    by_contra hlt
    push Not at hlt
    have hle : f x₂ ≤ f x₁ := hmono.monotoneOn hx₂ hx₁ (le_of_lt hlt)
    linarith
  have hsub : Icc x₁ x₂ ⊆ Ioo a b :=
    fun x hx ↦ ⟨lt_of_lt_of_le hx₁.1 hx.1, lt_of_le_of_lt hx.2 hx₂.2⟩
  have hy : y ∈ Icc (f x₁) (f x₂) := ⟨le_of_lt hfx₁, le_of_lt hfx₂⟩
  rcases intermediate_value_Icc hx₁₂ (hcont.mono hsub) hy with ⟨x, hx_Icc, hfx⟩
  refine ⟨x, ⟨hsub hx_Icc, hfx⟩, ?_⟩
  rintro x' ⟨hx', hfx'⟩
  exact hmono.injOn hx' (hsub hx_Icc) (hfx'.trans hfx.symm)

/-- For every $j \in \mathbb{N}$ and $\alpha > 0$, there exists a unique
$k \in (j\pi, (j+1)\pi)$ such that $\alpha_+(k) = \alpha$
(`Robin_spectral.tex`, Proposition 2.1(a)–(b), lines 346–351, 392, 408). -/
theorem existsUnique_oneDimAlphaPlusPos_eq (j : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃! k, k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π) ∧ oneDimAlphaPlusPos k = α := by
  have hab := nat_mul_pi_lt_succ_mul_pi j
  have hleft : ∃ x₁ ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π), oneDimAlphaPlusPos x₁ < α :=
    ((eventually_mem_Ioo_nhdsGT hab).and
      ((tendsto_oneDimAlphaPlusPos_right j).eventually (eventually_lt_nhds hα))).exists
  have hright : ∃ x₂ ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π), α < oneDimAlphaPlusPos x₂ :=
    ((eventually_mem_Ioo_nhdsLT hab).and
      ((tendsto_oneDimAlphaPlusPos_left j).eventually (eventually_gt_atTop α))).exists
  exact existsUnique_mem_Ioo_of_strictMonoOn (continuousOn_oneDimAlphaPlusPos j)
    (strictMonoOn_oneDimAlphaPlusPos j) hleft hright

/-- For every $\alpha \in (-2, 0)$, there exists a unique $k \in (0, \pi)$ such that
$\alpha_-(k) = \alpha$ (`Robin_spectral.tex`, Proposition 2.1(a)–(b), lines 346–355, 406). -/
theorem existsUnique_oneDimAlphaMinusPos_eq_zero {α : ℝ} (hα1 : -2 < α) (hα2 : α < 0) :
    ∃! k, k ∈ Ioo 0 π ∧ oneDimAlphaMinusPos k = α := by
  have hleft : ∃ x₁ ∈ Ioo 0 π, oneDimAlphaMinusPos x₁ < α :=
    ((eventually_mem_Ioo_nhdsGT pi_pos).and
      (tendsto_oneDimAlphaMinusPos_right_zero.eventually (eventually_lt_nhds hα1))).exists
  have h0 : Tendsto oneDimAlphaMinusPos (𝓝[<] π) (𝓝 0) := by
    simpa using tendsto_oneDimAlphaMinusPos_left 0
  have hright : ∃ x₂ ∈ Ioo 0 π, α < oneDimAlphaMinusPos x₂ :=
    ((eventually_mem_Ioo_nhdsLT pi_pos).and
      (h0.eventually (eventually_gt_nhds hα2))).exists
  have hcont : ContinuousOn oneDimAlphaMinusPos (Ioo 0 π) := by
    simpa using continuousOn_oneDimAlphaMinusPos 0
  have hmono : StrictMonoOn oneDimAlphaMinusPos (Ioo 0 π) := by
    simpa using strictMonoOn_oneDimAlphaMinusPos 0
  exact existsUnique_mem_Ioo_of_strictMonoOn hcont hmono hleft hright

/-- For every $j \ge 1$ and $\alpha < 0$, there exists a unique $k \in (j\pi, (j+1)\pi)$ such that
$\alpha_-(k) = \alpha$ (`Robin_spectral.tex`, Proposition 2.1(a)–(b), lines 346–355, 408). -/
theorem existsUnique_oneDimAlphaMinusPos_eq_of_pos {j : ℕ} (hj : 1 ≤ j) {α : ℝ} (hα : α < 0) :
    ∃! k, k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π) ∧ oneDimAlphaMinusPos k = α := by
  have hab := nat_mul_pi_lt_succ_mul_pi j
  have hleft : ∃ x₁ ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π), oneDimAlphaMinusPos x₁ < α :=
    ((eventually_mem_Ioo_nhdsGT hab).and
      ((tendsto_oneDimAlphaMinusPos_right_of_pos hj).eventually (eventually_lt_atBot α))).exists
  have hright : ∃ x₂ ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π), α < oneDimAlphaMinusPos x₂ :=
    ((eventually_mem_Ioo_nhdsLT hab).and
      ((tendsto_oneDimAlphaMinusPos_left j).eventually (eventually_gt_nhds hα))).exists
  exact existsUnique_mem_Ioo_of_strictMonoOn (continuousOn_oneDimAlphaMinusPos j)
    (strictMonoOn_oneDimAlphaMinusPos j) hleft hright

/-! ## Section 2.4: Negative-Spectrum Characteristic Branches ($\mu < 0$) -/

/-- For $\mu < 0$, $\alpha_+(\mu) = -\sqrt{-\mu}\tanh(\sqrt{-\mu}/2) < 0$
(`Robin_spectral.tex`, lines 412, 433). -/
theorem oneDimAlphaPlusNeg_neg {μ : ℝ} (hμ : μ < 0) :
    oneDimAlphaPlusNeg μ < 0 := by
  rw [oneDimAlphaPlusNeg_def]
  have ht : 0 < √(-μ) := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hth : 0 < tanh (√(-μ) / 2) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr (half_pos ht)) (cosh_pos _)
  linarith [mul_pos ht hth]

/-- For $\mu < 0$, $\alpha_-(\mu) < \alpha_+(\mu)$ (`Robin_spectral.tex`, line 433). -/
theorem oneDimAlphaMinusNeg_lt_oneDimAlphaPlusNeg {μ : ℝ} (hμ : μ < 0) :
    oneDimAlphaMinusNeg μ < oneDimAlphaPlusNeg μ := by
  rw [oneDimAlphaMinusNeg_def, oneDimAlphaPlusNeg_def, tanh_eq_sinh_div_cosh]
  have ht : 0 < √(-μ) := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hsh : 0 < sinh (√(-μ) / 2) := sinh_pos_iff.mpr (half_pos ht)
  have hch : 0 < cosh (√(-μ) / 2) := cosh_pos (√(-μ) / 2)
  have hdiff :
      -√(-μ) * (sinh (√(-μ) / 2) / cosh (√(-μ) / 2)) -
          -√(-μ) * (cosh (√(-μ) / 2) / sinh (√(-μ) / 2)) =
        √(-μ) * (cosh (√(-μ) / 2) ^ 2 - sinh (√(-μ) / 2) ^ 2) /
          (sinh (√(-μ) / 2) * cosh (√(-μ) / 2)) := by
    field_simp [ne_of_gt hsh, ne_of_gt hch]
    ring
  rw [cosh_sq_sub_sinh_sq, mul_one] at hdiff
  have hpos : 0 < √(-μ) / (sinh (√(-μ) / 2) * cosh (√(-μ) / 2)) :=
    div_pos ht (mul_pos hsh hch)
  linarith

/-- Derivative of $\alpha_+(\mu) = -\sqrt{-\mu}\tanh(\sqrt{-\mu}/2)$ for $\mu < 0$
(`Robin_spectral.tex`, lines 420–421). -/
theorem hasDerivAt_oneDimAlphaPlusNeg {μ : ℝ} (hμ : μ < 0) :
    HasDerivAt oneDimAlphaPlusNeg
      ((tanh (√(-μ) / 2) + (√(-μ) / 2) / cosh (√(-μ) / 2) ^ 2) / (2 * √(-μ))) μ := by
  have hμ_pos : 0 < -μ := neg_pos.mpr hμ
  have hsqrt : HasDerivAt (fun x : ℝ ↦ √(-x)) (-1 / (2 * √(-μ))) μ := by
    refine ((hasDerivAt_sqrt (ne_of_gt hμ_pos)).comp μ (hasDerivAt_id μ).neg).congr_deriv ?_
    ring
  have hhalf : HasDerivAt (fun x : ℝ ↦ √(-x) / 2) ((-1 / (2 * √(-μ))) / 2) μ :=
    hsqrt.div_const 2
  have htanh : HasDerivAt (fun x : ℝ ↦ tanh (√(-x) / 2))
      ((1 / cosh (√(-μ) / 2) ^ 2) * ((-1 / (2 * √(-μ))) / 2)) μ :=
    HasDerivAt.comp (h₂ := fun y : ℝ ↦ tanh y) (h := fun x : ℝ ↦ √(-x) / 2) μ
      (hasDerivAt_tanh (√(-μ) / 2)) hhalf
  have hprod := (hsqrt.neg.mul htanh).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ oneDimAlphaPlusNeg_def y)
  refine hprod.congr_deriv ?_
  dsimp only [Pi.neg_apply]
  have ht : √(-μ) ≠ 0 := ne_of_gt (sqrt_pos.mpr hμ_pos)
  have hch : cosh (√(-μ) / 2) ≠ 0 := ne_of_gt (cosh_pos _)
  field_simp [ht, hch]

/-- Derivative of $\alpha_-(\mu) = -\sqrt{-\mu}\coth(\sqrt{-\mu}/2)$ for $\mu < 0$
(`Robin_spectral.tex`, lines 426–429). -/
theorem hasDerivAt_oneDimAlphaMinusNeg {μ : ℝ} (hμ : μ < 0) :
    HasDerivAt oneDimAlphaMinusNeg
      ((sinh (√(-μ)) - √(-μ)) / (4 * √(-μ) * sinh (√(-μ) / 2) ^ 2)) μ := by
  have hμ_pos : 0 < -μ := neg_pos.mpr hμ
  have ht_pos : 0 < √(-μ) := sqrt_pos.mpr hμ_pos
  have hsh_ne : sinh (√(-μ) / 2) ≠ 0 := ne_of_gt (sinh_pos_iff.mpr (half_pos ht_pos))
  have hsqrt : HasDerivAt (fun x : ℝ ↦ √(-x)) (-1 / (2 * √(-μ))) μ := by
    refine ((hasDerivAt_sqrt (ne_of_gt hμ_pos)).comp μ (hasDerivAt_id μ).neg).congr_deriv ?_
    ring
  have hhalf : HasDerivAt (fun x : ℝ ↦ √(-x) / 2) ((-1 / (2 * √(-μ))) / 2) μ :=
    hsqrt.div_const 2
  have hcot : HasDerivAt (fun s : ℝ ↦ cosh s / sinh s)
      ((-1) / sinh (√(-μ) / 2) ^ 2) (√(-μ) / 2) := by
    have hq := (hasDerivAt_cosh (√(-μ) / 2)).div (hasDerivAt_sinh (√(-μ) / 2)) hsh_ne
    refine hq.congr_deriv ?_
    have h1 : sinh (√(-μ) / 2) * sinh (√(-μ) / 2) - cosh (√(-μ) / 2) * cosh (√(-μ) / 2) =
        -(cosh (√(-μ) / 2) ^ 2 - sinh (√(-μ) / 2) ^ 2) := by ring
    rw [h1, cosh_sq_sub_sinh_sq]
  have hcomp : HasDerivAt (fun x : ℝ ↦ cosh (√(-x) / 2) / sinh (√(-x) / 2))
      (((-1) / sinh (√(-μ) / 2) ^ 2) * ((-1 / (2 * √(-μ))) / 2)) μ :=
    HasDerivAt.comp (h₂ := fun s : ℝ ↦ cosh s / sinh s) (h := fun x : ℝ ↦ √(-x) / 2) μ
      hcot hhalf
  have hprod := (hsqrt.neg.mul hcomp).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ oneDimAlphaMinusNeg_def y)
  refine hprod.congr_deriv ?_
  dsimp only [Pi.neg_apply]
  have h2s : sinh (√(-μ)) = 2 * sinh (√(-μ) / 2) * cosh (√(-μ) / 2) := by
    conv_lhs => rw [show √(-μ) = 2 * (√(-μ) / 2) by ring]
    exact sinh_two_mul (√(-μ) / 2)
  rw [h2s]
  have ht_ne : √(-μ) ≠ 0 := ne_of_gt ht_pos
  field_simp [ht_ne, hsh_ne]
  ring

theorem deriv_oneDimAlphaPlusNeg_pos {μ : ℝ} (hμ : μ < 0) :
    0 < deriv oneDimAlphaPlusNeg μ := by
  rw [(hasDerivAt_oneDimAlphaPlusNeg hμ).deriv]
  have ht : 0 < √(-μ) := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hth : 0 < tanh (√(-μ) / 2) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr (half_pos ht)) (cosh_pos _)
  have hsech : 0 < (√(-μ) / 2) / cosh (√(-μ) / 2) ^ 2 :=
    div_pos (half_pos ht) (sq_pos_of_pos (cosh_pos _))
  exact div_pos (add_pos hth hsech) (by linarith)

theorem deriv_oneDimAlphaMinusNeg_pos {μ : ℝ} (hμ : μ < 0) :
    0 < deriv oneDimAlphaMinusNeg μ := by
  rw [(hasDerivAt_oneDimAlphaMinusNeg hμ).deriv]
  have ht : 0 < √(-μ) := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hsh : √(-μ) < sinh (√(-μ)) := self_lt_sinh_iff.mpr ht
  have hsh2 : 0 < sinh (√(-μ) / 2) ^ 2 :=
    sq_pos_of_pos (sinh_pos_iff.mpr (half_pos ht))
  exact div_pos (sub_pos.mpr hsh) (mul_pos (by linarith) hsh2)

theorem continuous_oneDimAlphaPlusNeg :
    Continuous oneDimAlphaPlusNeg := by
  rw [funext oneDimAlphaPlusNeg_def]
  exact (continuous_sqrt.comp continuous_neg).neg.mul
    (continuous_tanh.comp ((continuous_sqrt.comp continuous_neg).div_const 2))

theorem continuousOn_oneDimAlphaMinusNeg :
    ContinuousOn oneDimAlphaMinusNeg (Iio 0) :=
  fun _ hμ ↦ (hasDerivAt_oneDimAlphaMinusNeg hμ).continuousAt.continuousWithinAt

/-- The upper negative-spectrum branch $\alpha_+$ is strictly increasing on $(-\infty, 0]$
(`Robin_spectral.tex`, line 433). -/
theorem strictMonoOn_oneDimAlphaPlusNeg :
    StrictMonoOn oneDimAlphaPlusNeg (Iic 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic 0) continuous_oneDimAlphaPlusNeg.continuousOn ?_
  intro μ hμ
  rw [interior_Iic] at hμ
  exact deriv_oneDimAlphaPlusNeg_pos hμ

/-- The lower negative-spectrum branch $\alpha_-$ is strictly increasing on $(-\infty, 0)$
(`Robin_spectral.tex`, line 433). -/
theorem strictMonoOn_oneDimAlphaMinusNeg :
    StrictMonoOn oneDimAlphaMinusNeg (Iio 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio 0) continuousOn_oneDimAlphaMinusNeg ?_
  intro μ hμ
  rw [interior_Iio] at hμ
  exact deriv_oneDimAlphaMinusNeg_pos hμ

/-- As $\mu \to 0^-$, $\alpha_+(\mu) \to 0$ (`Robin_spectral.tex`, line 433). -/
theorem tendsto_oneDimAlphaPlusNeg_zero :
    Tendsto oneDimAlphaPlusNeg (𝓝[<] 0) (𝓝 0) := by
  have h0 : oneDimAlphaPlusNeg 0 = 0 := oneDimAlphaPlusNeg_zero
  conv_rhs => rw [← h0]
  exact continuous_oneDimAlphaPlusNeg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- As $\mu \to -\infty$, $\alpha_+(\mu) \to -\infty$ (`Robin_spectral.tex`, line 433). -/
theorem tendsto_oneDimAlphaPlusNeg_atBot :
    Tendsto oneDimAlphaPlusNeg atBot atBot := by
  rw [← tendsto_neg_atTop_iff]
  have hth1 : 0 < tanh 1 := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr one_pos) (cosh_pos 1)
  have hlim : Tendsto (fun μ : ℝ ↦ tanh 1 * √(-μ)) atBot atTop := by
    refine Tendsto.const_mul_atTop hth1 ?_
    exact tendsto_sqrt_atTop.comp tendsto_neg_atBot_atTop
  refine tendsto_atTop_mono' atBot ?_ hlim
  filter_upwards [eventually_le_atBot (-4 : ℝ)] with μ hμ
  have hsqrt : 2 ≤ √(-μ) := by
    have h4 : (2 : ℝ) = √4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [h4]
    exact sqrt_le_sqrt (by linarith)
  have hle : tanh 1 ≤ tanh (√(-μ) / 2) :=
    tanh_strictMono.monotone (by linarith)
  rw [oneDimAlphaPlusNeg_def, neg_mul, neg_neg]
  nlinarith

private lemma tendsto_sinh_div_nhdsNE_zero :
    Tendsto (fun x : ℝ ↦ sinh x / x) (𝓝[≠] 0) (𝓝 1) :=
  (hasDerivAt_iff_tendsto_slope.mp (by simpa using hasDerivAt_sinh 0)).congr
    fun _ ↦ by simp [slope_def_field]

/-- As $\mu \to 0^-$, $\alpha_-(\mu) \to -2$ (`Robin_spectral.tex`, line 433). -/
theorem tendsto_oneDimAlphaMinusNeg_zero :
    Tendsto oneDimAlphaMinusNeg (𝓝[<] 0) (𝓝 (-2)) := by
  have hev :
      (fun μ : ℝ ↦ (-2 * cosh (√(-μ) / 2)) /
        (sinh (√(-μ) / 2) / (√(-μ) / 2))) =ᶠ[𝓝[<] 0]
        oneDimAlphaMinusNeg :=
    eventually_nhdsWithin_of_forall fun μ (_ : μ < 0) ↦ by
      dsimp only
      rw [oneDimAlphaMinusNeg_def, div_div_eq_mul_div]
      ring
  refine Tendsto.congr' hev ?_
  have hhalf_ne : Tendsto (fun μ : ℝ ↦ √(-μ) / 2) (𝓝[<] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun μ : ℝ ↦ √(-μ) / 2) :=
        (continuous_sqrt.comp continuous_neg).div_const 2
      have hv : √(-(0 : ℝ)) / 2 = 0 := by simp
      conv_rhs => rw [← hv]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun μ (hμ : μ < 0) ↦
        ne_of_gt (half_pos (sqrt_pos.mpr (neg_pos.mpr hμ)))
  have hden : Tendsto (fun μ : ℝ ↦ sinh (√(-μ) / 2) / (√(-μ) / 2)) (𝓝[<] 0) (𝓝 1) :=
    tendsto_sinh_div_nhdsNE_zero.comp hhalf_ne
  have hnum : Tendsto (fun μ : ℝ ↦ -2 * cosh (√(-μ) / 2)) (𝓝[<] 0) (𝓝 (-2)) := by
    have hc : Continuous (fun μ : ℝ ↦ -2 * cosh (√(-μ) / 2)) :=
      continuous_const.mul
        (continuous_cosh.comp ((continuous_sqrt.comp continuous_neg).div_const 2))
    have hv : -2 * cosh (√(-(0 : ℝ)) / 2) = -2 := by simp
    conv_rhs => rw [← hv]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv := hnum.div hden one_ne_zero
  rwa [div_one] at hdiv

/-- As $\mu \to -\infty$, $\alpha_-(\mu) \to -\infty$ (`Robin_spectral.tex`, line 433). -/
theorem tendsto_oneDimAlphaMinusNeg_atBot :
    Tendsto oneDimAlphaMinusNeg atBot atBot := by
  refine tendsto_atBot_mono' atBot ?_ tendsto_oneDimAlphaPlusNeg_atBot
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with μ hμ
  exact le_of_lt (oneDimAlphaMinusNeg_lt_oneDimAlphaPlusNeg hμ)

private lemma existsUnique_neg_of_strictMonoOn {f : ℝ → ℝ} {y : ℝ}
    (hcont : ContinuousOn f (Iio 0)) (hmono : StrictMonoOn f (Iio 0))
    (hleft : ∃ x₁ < 0, f x₁ < y) (hright : ∃ x₂ < 0, y < f x₂) :
    ∃! x, x < 0 ∧ f x = y := by
  rcases hleft with ⟨x₁, hx₁, hfx₁⟩
  rcases hright with ⟨x₂, hx₂, hfx₂⟩
  have hx₁₂ : x₁ ≤ x₂ := by
    by_contra hlt
    push Not at hlt
    have hle : f x₂ ≤ f x₁ := hmono.monotoneOn hx₂ hx₁ (le_of_lt hlt)
    linarith
  have hsub : Icc x₁ x₂ ⊆ Iio 0 := fun x hx ↦ lt_of_le_of_lt hx.2 hx₂
  have hy : y ∈ Icc (f x₁) (f x₂) := ⟨le_of_lt hfx₁, le_of_lt hfx₂⟩
  rcases intermediate_value_Icc hx₁₂ (hcont.mono hsub) hy with ⟨x, hx_Icc, hfx⟩
  refine ⟨x, ⟨hsub hx_Icc, hfx⟩, ?_⟩
  rintro x' ⟨hx', hfx'⟩
  exact hmono.injOn hx' (hsub hx_Icc) (hfx'.trans hfx.symm)

/-- For every $\alpha < 0$, there exists a unique $\mu < 0$ such that $\alpha_+(\mu) = \alpha$
(`Robin_spectral.tex`, Proposition 2.1(a)–(b), lines 346, 358, 433). -/
theorem existsUnique_oneDimAlphaPlusNeg_eq {α : ℝ} (hα : α < 0) :
    ∃! μ, μ < 0 ∧ oneDimAlphaPlusNeg μ = α := by
  have hleft : ∃ x₁ < 0, oneDimAlphaPlusNeg x₁ < α :=
    ((eventually_lt_atBot (0 : ℝ)).and
      (tendsto_oneDimAlphaPlusNeg_atBot.eventually (eventually_lt_atBot α))).exists
  have hright : ∃ x₂ < 0, α < oneDimAlphaPlusNeg x₂ :=
    ((eventually_nhdsWithin_of_forall fun x (hx : x < 0) ↦ hx).and
      (tendsto_oneDimAlphaPlusNeg_zero.eventually (eventually_gt_nhds hα))).exists
  exact existsUnique_neg_of_strictMonoOn continuous_oneDimAlphaPlusNeg.continuousOn
    (strictMonoOn_oneDimAlphaPlusNeg.mono Iio_subset_Iic_self) hleft hright

/-- For every $\alpha < -2$, there exists a unique $\mu < 0$ such that $\alpha_-(\mu) = \alpha$
(`Robin_spectral.tex`, Proposition 2.1(a)–(b), lines 346, 358, 433). -/
theorem existsUnique_oneDimAlphaMinusNeg_eq {α : ℝ} (hα : α < -2) :
    ∃! μ, μ < 0 ∧ oneDimAlphaMinusNeg μ = α := by
  have hleft : ∃ x₁ < 0, oneDimAlphaMinusNeg x₁ < α :=
    ((eventually_lt_atBot (0 : ℝ)).and
      (tendsto_oneDimAlphaMinusNeg_atBot.eventually (eventually_lt_atBot α))).exists
  have hright : ∃ x₂ < 0, α < oneDimAlphaMinusNeg x₂ :=
    ((eventually_nhdsWithin_of_forall fun x (hx : x < 0) ↦ hx).and
      (tendsto_oneDimAlphaMinusNeg_zero.eventually (eventually_gt_nhds hα))).exists
  exact existsUnique_neg_of_strictMonoOn continuousOn_oneDimAlphaMinusNeg
    strictMonoOn_oneDimAlphaMinusNeg hleft hright

end Papers.arxiv_2510_26331
