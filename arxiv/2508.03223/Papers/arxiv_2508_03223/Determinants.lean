module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Li, Ao-Li Zhu, "Coefficient estimates
   for the class of q-starlike functions", arXiv:2508.03223 (v2),
   https://arxiv.org/abs/2508.03223v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03223.RealBounds
public import PaperLib.Analysis.UnivalentFunctions.OhnoSugawa
public import PaperLib.Analysis.UnivalentFunctions.HankelToeplitz

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Ohno–Sugawa Lemma 2.4 and Hankel Determinants on $S_q^*$

This module formalizes Lemma 2.3, Lemma 2.4 (including the missing denominator factor $(1 + q)^2$
in Equation (11)), and the Hankel determinant bounds of Section 4 of `arXiv:2508.03223v2`
(*Coefficient estimates for the class of $q$-starlike functions*, Ming Li and Ao-Li Zhu) under
standard Lean axioms:

1. **Ohno–Sugawa bounds (Section 2, Lemmas 2.3–2.4)**: open-disc form of Ohno–Sugawa's theorem,
   the quadratic discriminant and positivity of $H(b_1)$, the repaired evaluation of
   `Complex.ohnoSugawaY` for Lemma 2.4, and refutation of the misprinted
   formula in Equation (11).
2. **Second-coefficient omitted-value obstruction**: Schwarz maps omitting a value
   $c \in \mathbb{D}$ with $\lVert b_1 \rVert < 1$ satisfy $\lVert b_2 \rVert < 1 - \lVert b_1
   \rVert^2$, giving uniform strict non-attainment (`<`) throughout Section 4 on $S_q^*$.
3. **Hankel determinant bounds (Theorems 4.1–4.2, Remarks 5–7)**: strict and weak bounds for
   $|a_2 a_3 - a_4|$, $|H_1^{(2)}|$, and $|H_2^{(2)}|$ (both $a_2 = 0$ and $a_2 \ne 0$ via
   rotational reduction to $b_1 \in (0, 1)$), monotonicity comparison $h'(q) < 0$ (Remark 6),
   and $q \to 1^-$ limits (Remarks 5, 7). Symmetric Toeplitz determinants (Theorems 4.3–4.5,
   Remarks 8–9) are continued in `Papers.arxiv_2508_03223.ToeplitzBounds`.

## Main declarations

- `Papers.arxiv_2508_03223.ohnoSugawaY_ball_eq_of_mul_nonneg`,
  `Papers.arxiv_2508_03223.ohnoSugawaY_qStarlike_hankel_eq`,
  `Papers.arxiv_2508_03223.not_ohnoSugawaY_eq_paper_lemmaY2`.
- `Papers.arxiv_2508_03223.norm_taylorCoeffZero_two_lt_one_sub_sq_of_omits`,
  `Papers.arxiv_2508_03223.IsQStarlike.norm_zetaSchwarzMap_coeff_two_lt`.
- `Papers.arxiv_2508_03223.qStarlike_norm_a2_mul_a3_sub_a4_lt`,
  `Papers.arxiv_2508_03223.qStarlike_norm_taylorSeqHankelDet_one_two_lt`,
  `Papers.arxiv_2508_03223.qStarlike_norm_taylorSeqHankelDet_two_two_lt_of_coeff_two_eq_zero`,
  `Papers.arxiv_2508_03223.qStarlike_norm_taylorSeqHankelDet_two_two_lt_of_coeff_two_ne_zero`,
  `Papers.arxiv_2508_03223.qStarlike_norm_taylorSeqHankelDet_two_two_lt`.

## Source correspondence

In `q_starlike_functions0809.tex` (`arXiv:2508.03223v2`):

- Section 2, Equation (10) and Lemma 2.3 (`\label{OhnoSugawa}`, lines 176–191):
  `ohnoSugawaY_ball_eq_of_mul_nonneg`.
- Section 2, Lemma 2.4 and Equation (11) (`\label{abc}`, lines 193–223):
  `lemmaY2_discriminant_neg`, `lemmaY2_quad_pos`, `ohnoSugawaY_qStarlike_hankel_eq`,
  `not_ohnoSugawaY_eq_paper_lemmaY2`, `not_ohnoSugawaY_paper_lemmaY2_half`.
- Section 4, Theorem 4.1 (`\label{thm3}`, lines 345–371) and Remark 5 (lines 373–375):
  `qStarlike_a2_mul_a3_sub_a4_eq`, `qStarlike_norm_a2_mul_a3_sub_a4_lt`,
  `qStarlike_norm_a2_mul_a3_sub_a4_le`, `not_exists_isQStarlike_norm_a2_mul_a3_sub_a4_eq`,
  `tendsto_qStarlike_a2_mul_a3_sub_a4_bound_nhdsLT_one`.
- Section 4, Theorem 4.2 (`\label{theorem:3}`, lines 376–439) and Remarks 6–7 (lines
  442–462): `qStarlike_taylorSeqHankelDet_one_two_eq`, `qStarlike_taylorSeqHankelDet_two_two_eq`,
  `qStarlike_norm_taylorSeqHankelDet_one_two_lt`,
  `qStarlike_norm_taylorSeqHankelDet_two_two_lt_of_coeff_two_eq_zero`,
  `qStarlike_norm_taylorSeqHankelDet_two_two_lt_of_coeff_two_ne_zero`,
  `qStarlike_norm_taylorSeqHankelDet_two_two_lt`, `qStarlike_hankel_bound_lt`,
  `hasDerivAt_hankel_bound_diff`, `deriv_hankel_bound_diff_neg`,
  `tendsto_qStarlike_hankel_two_two_bound_nhdsLT_one`.

## Formalization notes

See `Papers/arxiv_2508_03223/README.md` (`## Formalization Notes`) for: (1) $(1 + q)^2$ in
the numerator rather than denominator in Equation (11) / Lemma 2.4, and
(2) strict non-attainment (`<`) of the Hankel determinant bounds in Section 4 on $S_q^*$.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2508_03223

/-! ### Auxiliary Real-Parameter and Algebraic Helpers -/

section Helpers

private lemma taylorCoeffZero_two (f : ℂ → ℂ) : taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeffZero_def]; norm_num

private lemma taylorCoeffZero_three (f : ℂ → ℂ) :
    taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6 := by
  rw [taylorCoeffZero_def]; norm_num

private lemma norm_ofReal_q_lt_one' {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg hq.1.le]; exact hq.2

private lemma q_ne_zero_c' {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : (q : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr hq.1.ne'

private lemma one_add_q_ne_zero_c' {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 : ℂ) + (q : ℂ) ≠ 0 := by
  rw [← ofReal_one, ← ofReal_add, ofReal_ne_zero]; linarith [hq.1]

private lemma one_add_q_sq_ne_zero_c' {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 : ℂ) + (q : ℂ) + (q : ℂ) ^ 2 ≠ 0 := by
  rw [show (1 : ℂ) + (q : ℂ) + (q : ℂ) ^ 2 = ((1 + q + q ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ofReal_ne_zero]; nlinarith [hq.1]

private lemma exists_sq_eq_complex (w : ℂ) : ∃ s : ℂ, s ^ 2 = w := by
  refine ⟨((Real.sqrt ‖w‖ : ℝ) : ℂ) * Complex.exp (((w.arg / 2 : ℝ) : ℂ) * I), ?_⟩
  rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (norm_nonneg w), ← Complex.exp_nat_mul,
    show (2 : ℕ) * (((w.arg / 2 : ℝ) : ℂ) * I) = (w.arg : ℂ) * I by push_cast; ring]
  exact Complex.norm_mul_exp_arg_mul_I w

private lemma contDiffAt_zero_of_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (n : ℕ) : ContDiffAt ℂ n f 0 :=
  (hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt

private lemma deriv_dslope_zero_eq_taylorCoeffZero_two {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    deriv (dslope ω 0) 0 = taylorCoeffZero ω 2 := by
  let ψ : ℂ → ℂ := dslope ω 0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
  have hω_eq : ω = (fun z : ℂ ↦ z) * ψ := funext fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  have hid_cd : ContDiffAt ℂ (2 : ℕ) (fun z : ℂ ↦ z) 0 := contDiffAt_id
  have h2 := iteratedDeriv_mul hid_cd (contDiffAt_zero_of_ball hψ_diff 2)
  rw [← hω_eq] at h2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_fun_id_zero] at h2
  norm_num at h2
  dsimp only [ψ] at h2
  rw [taylorCoeffZero_def]
  norm_num
  linear_combination -h2 / 2

end Helpers

/-! ### 1. Ohno–Sugawa Lemma 2.3 and Repaired Lemma 2.4 -/

section OhnoSugawaBounds

/-- **Lemma 2.3 (Ohno–Sugawa, open-disc supremum form).** For real coefficients `a, b, c` with
`0 ≤ a * c`, the supremum over `Metric.ball (0 : ℂ) 1` of
`‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2` equals `|a| + |b| + |c|` when
`2 * (1 - |c|) ≤ |b|`, and `1 + |a| + b ^ 2 / (4 * (1 - |c|))` when `|b| < 2 * (1 - |c|)`. -/
theorem ohnoSugawaY_ball_eq_of_mul_nonneg {a b c : ℝ} (hac : 0 ≤ a * c) :
    sSup ((fun z : ℂ ↦ ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
        Metric.ball 0 1) =
      if 2 * (1 - |c|) ≤ |b| then |a| + |b| + |c| else 1 + |a| + b ^ 2 / (4 * (1 - |c|)) :=
  (ohnoSugawaY_eq_sSup_ball a b c).symm.trans (ohnoSugawaY_eq_of_mul_nonneg hac)

/-- Discriminant calculation in Lemma 2.4: for every `q ∈ Set.Ioo 0 1`,
`4 * (1 + q) ^ 4 - 16 * (1 + q + q ^ 2) * (1 + q) = 4 * q ^ 4 - 8 * q ^ 2 - 16 * q - 12 < 0`. -/
theorem lemmaY2_discriminant_neg {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    4 * (1 + q) ^ 4 - 16 * (1 + q + q ^ 2) * (1 + q) =
        4 * q ^ 4 - 8 * q ^ 2 - 16 * q - 12 ∧
      4 * q ^ 4 - 8 * q ^ 2 - 16 * q - 12 < 0 := by
  refine ⟨by ring, ?_⟩
  have hq4 : q ^ 4 < 1 := by
    have hq2 : q ^ 2 < 1 := by nlinarith [hq.1, hq.2]
    nlinarith [sq_nonneg q, hq.1, hq.2]
  have hsq : 0 ≤ 8 * (q + 1) ^ 2 := by positivity
  linarith

/-- Strict positivity of the quadratic `H(b₁)` in Lemma 2.4 for every
`q ∈ Set.Ioo 0 1` and every real `b₁`. -/
theorem lemmaY2_quad_pos {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (b₁ : ℝ) :
    0 < (2 + 2 * q) * b₁ ^ 2 - 2 * (1 + q) ^ 2 * b₁ + 2 * (1 + q + q ^ 2) := by
  have hq0 : 0 < 2 + 2 * q := by linarith [hq.1]
  obtain ⟨hdisc_eq, hdisc_neg⟩ := lemmaY2_discriminant_neg hq
  have hid :
      (2 + 2 * q) * ((2 + 2 * q) * b₁ ^ 2 - 2 * (1 + q) ^ 2 * b₁ + 2 * (1 + q + q ^ 2)) =
        ((2 + 2 * q) * b₁ - (1 + q) ^ 2) ^ 2 -
          (4 * (1 + q) ^ 4 - 16 * (1 + q + q ^ 2) * (1 + q)) / 4 := by
    ring
  have hpos :
      0 < (2 + 2 * q) *
        ((2 + 2 * q) * b₁ ^ 2 - 2 * (1 + q) ^ 2 * b₁ + 2 * (1 + q + q ^ 2)) := by
    rw [hid, hdisc_eq]
    nlinarith [sq_nonneg ((2 + 2 * q) * b₁ - (1 + q) ^ 2)]
  exact pos_of_mul_pos_right hpos hq0.le

/-- **Repaired Lemma 2.4 (`\label{lemmaY2}`, corrected Equation (11)).** For `q ∈ Set.Ioo 0 1` and
`b₁ ∈ Set.Ioo 0 1`, with `c = -b₁ - (1 + q + q ^ 2) * (1 - b₁ ^ 2) / (b₁ * (1 + q) ^ 2)`,
`ohnoSugawaY a b c = (1 - q) * b₁ / ((1 + q) * (1 - b₁ ^ 2)) +`
`(1 + q + q ^ 2) / (b₁ * (1 - b₁ ^ 2) * (1 + q) ^ 2)`. -/
theorem ohnoSugawaY_qStarlike_hankel_eq {q b₁ : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Set.Ioo (0 : ℝ) 1) :
    let a : ℝ := -(2 + q) * b₁ ^ 3 / ((1 - b₁ ^ 2) * (1 + q) ^ 2)
    let b : ℝ := 2 * b₁ / (1 + q) ^ 2
    let c : ℝ := -b₁ - (1 + q + q ^ 2) * (1 - b₁ ^ 2) / (b₁ * (1 + q) ^ 2)
    ohnoSugawaY a b c =
      (1 - q) * b₁ / ((1 + q) * (1 - b₁ ^ 2)) +
        (1 + q + q ^ 2) / (b₁ * (1 - b₁ ^ 2) * (1 + q) ^ 2) := by
  intro a b c
  have h1b : 0 < 1 - b₁ ^ 2 := by nlinarith [hb₁.1, hb₁.2]
  have h1q : 0 < 1 + q := by linarith [hq.1]
  have hq3 : 0 < 1 + q + q ^ 2 := by nlinarith [hq.1]
  have ha_neg : a < 0 := by
    dsimp only [a]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [hq.1]) (pow_pos hb₁.1 3))
      (mul_pos h1b (pow_pos h1q 2))
  have hb_pos : 0 < b := by
    dsimp only [b]; exact div_pos (mul_pos two_pos hb₁.1) (pow_pos h1q 2)
  have hc_neg : c < 0 := by
    dsimp only [c]
    have ht : 0 < (1 + q + q ^ 2) * (1 - b₁ ^ 2) / (b₁ * (1 + q) ^ 2) :=
      div_pos (mul_pos hq3 h1b) (mul_pos hb₁.1 (pow_pos h1q 2))
    linarith [hb₁.1]
  have hac : 0 ≤ a * c := mul_nonneg_of_nonpos_of_nonpos ha_neg.le hc_neg.le
  have hcond : 2 * (1 - |c|) ≤ |b| := by
    rw [abs_of_pos hb_pos, abs_of_neg hc_neg]
    have hdiff : b - 2 * (1 + c) =
        ((2 + 2 * q) * b₁ ^ 2 - 2 * (1 + q) ^ 2 * b₁ + 2 * (1 + q + q ^ 2)) /
          ((1 + q) ^ 2 * b₁) := by
      dsimp only [b, c]
      field_simp [hb₁.1.ne', h1q.ne']
      ring
    have hpos : 0 < b - 2 * (1 + c) := by
      rw [hdiff]
      exact div_pos (lemmaY2_quad_pos hq b₁) (mul_pos (pow_pos h1q 2) hb₁.1)
    linarith
  rw [ohnoSugawaY_eq_add_abs_of_mul_nonneg hac hcond, abs_of_neg ha_neg, abs_of_pos hb_pos,
    abs_of_neg hc_neg]
  dsimp only [a, b, c]
  field_simp [hb₁.1.ne', h1b.ne', h1q.ne']
  ring

/-- **Refutation of Equation (11) / Lemma 2.4.** For
every `q ∈ Set.Ioo 0 1` and every `b₁ ∈ Set.Ioo 0 1`, the paper's coefficient
`c_paper = -b₁ - (1 + q + q ^ 2) * (1 - b₁ ^ 2) * (1 + q) ^ 2 / b₁` with `(1 + q) ^ 2` in the
numerator yields `ohnoSugawaY a b c_paper` strictly larger than the stated right-hand side. -/
theorem not_ohnoSugawaY_eq_paper_lemmaY2 {q b₁ : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Set.Ioo (0 : ℝ) 1) :
    let a : ℝ := -(2 + q) * b₁ ^ 3 / ((1 - b₁ ^ 2) * (1 + q) ^ 2)
    let b : ℝ := 2 * b₁ / (1 + q) ^ 2
    let c_paper : ℝ := -b₁ - (1 + q + q ^ 2) * (1 - b₁ ^ 2) * (1 + q) ^ 2 / b₁
    (1 - q) * b₁ / ((1 + q) * (1 - b₁ ^ 2)) +
        (1 + q + q ^ 2) / (b₁ * (1 - b₁ ^ 2) * (1 + q) ^ 2) <
      ohnoSugawaY a b c_paper := by
  intro a b c_paper
  have h1b : 0 < 1 - b₁ ^ 2 := by nlinarith [hb₁.1, hb₁.2]
  have h1q : 0 < 1 + q := by linarith [hq.1]
  have hq3 : 0 < 1 + q + q ^ 2 := by nlinarith [hq.1]
  have ha_neg : a < 0 := by
    dsimp only [a]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [hq.1]) (pow_pos hb₁.1 3))
      (mul_pos h1b (pow_pos h1q 2))
  have hb_pos : 0 < b := by
    dsimp only [b]; exact div_pos (mul_pos two_pos hb₁.1) (pow_pos h1q 2)
  have hc_neg : c_paper < 0 := by
    dsimp only [c_paper]
    have ht : 0 < (1 + q + q ^ 2) * (1 - b₁ ^ 2) * (1 + q) ^ 2 / b₁ :=
      div_pos (mul_pos (mul_pos hq3 h1b) (pow_pos h1q 2)) hb₁.1
    linarith [hb₁.1]
  have heval := le_ohnoSugawaY_of_mem_closedBall (a := a) (b := b) (c := c_paper) (z := -1)
    (by simp)
  have hcast : ((a : ℂ) + (b : ℂ) * (-1) + (c_paper : ℂ) * (-1) ^ 2) =
      ((a - b + c_paper : ℝ) : ℂ) := by
    push_cast; ring
  have hnorm_m1 : ‖(-1 : ℂ)‖ = 1 := by simp
  rw [hcast, hnorm_m1, one_pow, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by linarith)] at heval
  have hgap :
      (-(a - b + c_paper)) -
          ((1 - q) * b₁ / ((1 + q) * (1 - b₁ ^ 2)) +
            (1 + q + q ^ 2) / (b₁ * (1 - b₁ ^ 2) * (1 + q) ^ 2)) =
        (1 + q + q ^ 2) * (1 - b₁ ^ 2) * ((1 + q) ^ 4 - 1) / (b₁ * (1 + q) ^ 2) := by
    dsimp only [a, b, c_paper]
    field_simp [hb₁.1.ne', h1b.ne', h1q.ne']
    ring
  have h1q4 : 0 < (1 + q) ^ 4 - 1 := by
    have hgt : 1 < 1 + q := by linarith [hq.1]
    have : 1 ^ 4 < (1 + q) ^ 4 := by gcongr
    linarith
  have hgap_pos :
      0 < (1 + q + q ^ 2) * (1 - b₁ ^ 2) * ((1 + q) ^ 4 - 1) / (b₁ * (1 + q) ^ 2) :=
    div_pos (mul_pos (mul_pos hq3 h1b) h1q4) (mul_pos hb₁.1 (pow_pos h1q 2))
  linarith

/-- Concrete counterexample refuting the paper's Equation (11) / Lemma 2.4 at `q = 1 / 2` and
`b₁ = 1 / 2`. -/
theorem not_ohnoSugawaY_paper_lemmaY2_half :
    let q : ℝ := 1 / 2
    let b₁ : ℝ := 1 / 2
    let a : ℝ := -(2 + q) * b₁ ^ 3 / ((1 - b₁ ^ 2) * (1 + q) ^ 2)
    let b : ℝ := 2 * b₁ / (1 + q) ^ 2
    let c_paper : ℝ := -b₁ - (1 + q + q ^ 2) * (1 - b₁ ^ 2) * (1 + q) ^ 2 / b₁
    ohnoSugawaY a b c_paper ≠
      (1 - q) * b₁ / ((1 + q) * (1 - b₁ ^ 2)) +
        (1 + q + q ^ 2) / (b₁ * (1 - b₁ ^ 2) * (1 + q) ^ 2) :=
  (not_ohnoSugawaY_eq_paper_lemmaY2 (q := 1 / 2) (b₁ := 1 / 2)
    (by constructor <;> norm_num) (by constructor <;> norm_num)).ne'

end OhnoSugawaBounds

/-! ### 2. Second-Coefficient Omitted-Value Obstruction and Rotational Reduction -/

section OmittedSecondAndReps

/-- **Strict second-coefficient obstruction for Schwarz maps omitting a disc value.** If
`ω ∈ Complex.IsSchwarzMap` has `‖taylorCoeffZero ω 1‖ < 1` and omits a point `c` in
`Metric.ball (0 : ℂ) 1`, then `‖taylorCoeffZero ω 2‖ < 1 - ‖taylorCoeffZero ω 1‖ ^ 2`. -/
theorem norm_taylorCoeffZero_two_lt_one_sub_sq_of_omits {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (hb₁ : ‖taylorCoeffZero ω 1‖ < 1) {c : ℂ} (hc : ‖c‖ < 1)
    (homit : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω z ≠ c) :
    ‖taylorCoeffZero ω 2‖ < 1 - ‖taylorCoeffZero ω 1‖ ^ 2 := by
  have hle : ‖taylorCoeffZero ω 2‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 := by
    simpa only [taylorCoeffZero_one, taylorCoeffZero_two] using hω.norm_coeff_two_le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  set b₁ : ℂ := taylorCoeffZero ω 1
  set b₂ : ℂ := taylorCoeffZero ω 2
  have hb₁_lt : ‖b₁‖ < 1 := hb₁
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
  have hψ0 : ψ 0 = b₁ := by dsimp only [ψ, b₁]; rw [dslope_same, taylorCoeffZero_one]
  have hψ_maps : MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
    have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z := fun w hw ↦ by
      change ‖ψ w‖ ≤ ‖ψ z‖
      rw [hmax]
      exact hω.norm_dslope_le_one hw
    have hconst : EqOn ψ (Function.const ℂ (ψ z)) (Metric.ball 0 1) :=
      eq_const_of_exists_max hψ_diff hz hismax
    have h0_norm : ‖b₁‖ = 1 := by rw [← hψ0, hconst h0, Function.const_apply, hmax]
    linarith
  let M : ℂ → ℂ := fun w ↦ (w - b₁) / (1 - starRingEnd ℂ b₁ * w)
  let g : ℂ → ℂ := M ∘ ψ
  have hg : IsSchwarzMap g := isSchwarzMap_iff.mpr
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hb₁_lt).comp
        hψ_diff hψ_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hb₁_lt).comp hψ_maps,
      by simp [g, M, hψ0]⟩
  have h1b₁ : (1 : ℂ) - starRingEnd ℂ b₁ * b₁ = ((1 - ‖b₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [conj_mul', ofReal_sub, ofReal_one, ofReal_pow]
  have h1b₁_pos : 0 < 1 - ‖b₁‖ ^ 2 := by nlinarith [norm_nonneg b₁]
  have h1b₁_ne : ((1 - ‖b₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1b₁_pos.ne'
  have hd_ψ : HasDerivAt ψ b₂ 0 := by
    dsimp only [ψ, b₂]
    rw [← deriv_dslope_zero_eq_taylorCoeffZero_two hω]
    exact (hψ_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hd_g0 : deriv g 0 = b₂ / ((1 - ‖b₁‖ ^ 2 : ℝ) : ℂ) := by
    have hnum : HasDerivAt (fun z ↦ ψ z - b₁) b₂ 0 := hd_ψ.sub_const b₁
    have hden : HasDerivAt (fun z ↦ 1 - starRingEnd ℂ b₁ * ψ z)
        (-(starRingEnd ℂ b₁ * b₂)) 0 := by
      simpa using (hd_ψ.const_mul (starRingEnd ℂ b₁)).const_sub 1
    have hdiv := hnum.div hden (by rw [hψ0, h1b₁]; exact h1b₁_ne)
    rw [hψ0, sub_self, zero_mul, sub_zero, h1b₁] at hdiv
    refine hdiv.deriv.trans ?_
    field_simp [h1b₁_ne]
  have hg1_norm : ‖taylorCoeffZero g 1‖ = 1 := by
    rw [taylorCoeffZero_one, hd_g0, norm_div, Complex.norm_real,
      Real.norm_of_nonneg h1b₁_pos.le, heq, div_self h1b₁_pos.ne']
  set u : ℂ := taylorCoeffZero g 1
  have hu_norm : ‖u‖ = 1 := hg1_norm
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hg_eq := eqOn_mul_of_norm_taylorCoeffZero_one_eq_one hg hg1_norm
  have hquad_rel : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ω z * (1 + starRingEnd ℂ b₁ * u * z) = z * (b₁ + u * z) := fun z hz ↦ by
    have hψz_lt : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
    have hden_lt : ‖starRingEnd ℂ b₁ * ψ z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg b₁, norm_nonneg (ψ z)]
    have hden_ne : 1 - starRingEnd ℂ b₁ * ψ z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one hden_lt).ne_zero
    have hgz : (ψ z - b₁) / (1 - starRingEnd ℂ b₁ * ψ z) = u * z := hg_eq hz
    rw [div_eq_iff hden_ne] at hgz
    have hω_mul : ω z = z * ψ z := by
      have h := sub_smul_dslope ω 0 z; rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
      exact h.symm
    rw [hω_mul]
    linear_combination z * hgz
  set B : ℂ := b₁ - c * starRingEnd ℂ b₁ * u
  obtain ⟨s, hs⟩ := exists_sq_eq_complex (B ^ 2 + 4 * u * c)
  let z₁ : ℂ := (-B + s) / (2 * u)
  let z₂ : ℂ := (-B - s) / (2 * u)
  have hz_prod : z₁ * z₂ = -c / u := by
    dsimp only [z₁, z₂]
    field_simp [hu0]
    linear_combination -hs
  have hz_norm_lt : ‖z₁‖ * ‖z₂‖ < 1 := by
    rw [← norm_mul, hz_prod, norm_div, norm_neg, hu_norm, div_one]; exact hc
  have hz_min : ‖z₁‖ < 1 ∨ ‖z₂‖ < 1 := by
    by_contra h
    push Not at h
    have : 1 ≤ ‖z₁‖ * ‖z₂‖ := one_le_mul_of_one_le_of_one_le h.1 h.2
    linarith
  have hit : ∀ z : ℂ, ‖z‖ < 1 → u * z ^ 2 + B * z - c = 0 → False := fun z hz hroot ↦ by
    have hden_lt : ‖starRingEnd ℂ b₁ * u * z‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_conj, hu_norm, mul_one]
      nlinarith [norm_nonneg b₁, norm_nonneg z]
    have hden_ne : 1 + starRingEnd ℂ b₁ * u * z ≠ 0 := by
      rw [← sub_neg_eq_add]
      exact (isUnit_one_sub_of_norm_lt_one (by rwa [norm_neg])).ne_zero
    have hrel := hquad_rel z (mem_ball_zero_iff.mpr hz)
    have hmatch : ω z * (1 + starRingEnd ℂ b₁ * u * z) = c * (1 + starRingEnd ℂ b₁ * u * z) := by
      rw [hrel]; dsimp only [B] at hroot; linear_combination hroot
    exact homit z (mem_ball_zero_iff.mpr hz) (mul_right_cancel₀ hden_ne hmatch)
  rcases hz_min with hz1 | hz2
  · refine hit z₁ hz1 ?_
    have hev : u * z₁ ^ 2 + B * z₁ - c = (s ^ 2 - (B ^ 2 + 4 * u * c)) / (4 * u) := by
      dsimp only [z₁]; field_simp [hu0]; ring
    rw [hev, hs, sub_self, zero_div]
  · refine hit z₂ hz2 ?_
    have hev : u * z₂ ^ 2 + B * z₂ - c = (s ^ 2 - (B ^ 2 + 4 * u * c)) / (4 * u) := by
      dsimp only [z₂]; field_simp [hu0]; ring
    rw [hev, hs, sub_self, zero_div]

/-- **Strict second-coefficient obstruction on $S_q^*$.** For `q ∈ Set.Ioo 0 1` and
`hf : IsQStarlike q f`, `‖b₂‖ < 1 - ‖b₁‖ ^ 2`. -/
theorem IsQStarlike.norm_zetaSchwarzMap_coeff_two_lt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) 2‖ <
      1 - ‖taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) 1‖ ^ 2 := by
  have hω := hf.isZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap (norm_ofReal_q_lt_one' hq).le
  have hb₁ : ‖taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) 1‖ < 1 := by
    simpa only [taylorCoeffZero_one] using hf.norm_deriv_zetaSchwarzMap_zero_lt_one hq
  have hc_pos : 0 < q / (2 - q) := div_pos hq.1 (by linarith [hq.2])
  have hc_lt : ‖((q / (2 - q) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    exact (div_lt_one (by linarith [hq.2])).mpr (by linarith [hq.2])
  exact norm_taylorCoeffZero_two_lt_one_sub_sq_of_omits hω hb₁ hc_lt
    fun _ hz ↦ hf.zetaSchwarzMap_ne_q_div_two_sub hq hz

private lemma zetaSchwarzMap_comp_mul_div {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ ≤ 1) :
    taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 (fun z ↦ f (u * z) / u)) 1 =
      u * taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) 1 := by
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := (norm_ofReal_q_lt_one' hq).le
  let g : ℂ → ℂ := fun z ↦ f (u * z) / u
  have hg : IsQStarlike q g := hf.comp_mul_div hq hu0 hu1
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hu1).trans_lt (mem_ball_zero_iff.mp hz)
  have hd_eq : ∀ z : ℂ, dslope g 0 z = dslope f 0 (u * z) := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [hg.isNormalizedAnalytic.dslope_zero, mul_zero, hf.isNormalizedAnalytic.dslope_zero]
    · rw [hg.isNormalizedAnalytic.dslope_eq_div hz0,
        hf.isNormalizedAnalytic.dslope_eq_div (mul_ne_zero hu0 hz0)]
      dsimp only [g]; rw [div_div, mul_comm u z]
  have hzd_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, zetaDeriv (q : ℂ) g z = zetaDeriv (q : ℂ) f (u * z) :=
    fun z hz ↦ (hasSum_zetaDeriv hq_norm hg.isNormalizedAnalytic.differentiableOn hz).unique <|
      (hasSum_zetaDeriv hq_norm hf.isNormalizedAnalytic.differentiableOn (hmaps hz)).congr_fun
        fun n ↦ by
          have hg_inv : g = fun w ↦ u⁻¹ * f (u * w) := funext fun w ↦ by
            dsimp only [g]; rw [div_eq_inv_mul]
          rw [hg_inv, taylorCoeffZero_inv_mul_comp_mul hf.isNormalizedAnalytic.differentiableOn hu0
            (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, mul_pow]
          ring
  have hω_eq : EqOn (zetaSchwarzMap (q : ℂ) 0 g)
      (fun z ↦ zetaSchwarzMap (q : ℂ) 0 f (u * z)) (Metric.ball 0 1) := fun z hz ↦ by
    simp only [zetaSchwarzMap_apply, cayleySchwarzMap_apply, ofReal_zero, sub_zero, ofReal_one,
      div_one, zetaLogDerivNormalized_def, hzd_eq z hz, hd_eq z]
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev := hω_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
  rw [taylorCoeffZero_eq_of_eqOn_ball hω_eq 1,
    taylorCoeffZero_comp_mul_disc
      (hf.isZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap hq_norm).differentiableOn u 1,
    pow_one]

/-- Exact Schwarz-coefficient expression for `a₂ * a₃ - a₄` on $S_q^*$. -/
theorem qStarlike_a2_mul_a3_sub_a4_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) :
    let ω := zetaSchwarzMap (q : ℂ) 0 f
    taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4 =
      ((2 / (q ^ 2 * (1 + q + q ^ 2)) : ℝ) : ℂ) *
        (-(q : ℂ) * taylorCoeffZero ω 3 - 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
          ((q + 2 : ℝ) : ℂ) * taylorCoeffZero ω 1 ^ 3) := by
  intro ω
  rw [qStarlike_taylorCoeffZero_two_eq hq hf, qStarlike_taylorCoeffZero_three_eq hq hf,
    qStarlike_taylorCoeffZero_four_eq hq hf]
  push_cast
  field_simp [q_ne_zero_c' hq, one_add_q_ne_zero_c' hq, one_add_q_sq_ne_zero_c' hq]
  ring

/-- Exact Schwarz-coefficient expression for `H₁⁽²⁾(f) = a₃ - a₂²` on $S_q^*$. -/
theorem qStarlike_taylorSeqHankelDet_one_two_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) :
    let ω := zetaSchwarzMap (q : ℂ) 0 f
    taylorSeqHankelDet f 1 2 =
      ((2 / (q * (1 + q)) : ℝ) : ℂ) * (taylorCoeffZero ω 2 - taylorCoeffZero ω 1 ^ 2) := by
  intro ω
  rw [hf.isNormalizedAnalytic.taylorSeqHankelDet_one_two, qStarlike_taylorCoeffZero_two_eq hq hf,
    qStarlike_taylorCoeffZero_three_eq hq hf]
  push_cast
  field_simp [q_ne_zero_c' hq, one_add_q_ne_zero_c' hq]
  ring

/-- Exact Schwarz-coefficient expression for `H₂⁽²⁾(f) = a₂ * a₄ - a₃²` on $S_q^*$. -/
theorem qStarlike_taylorSeqHankelDet_two_two_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) :
    let ω := zetaSchwarzMap (q : ℂ) 0 f
    taylorSeqHankelDet f 2 2 =
      ((4 / (q ^ 2 * (1 + q + q ^ 2)) : ℝ) : ℂ) *
        (taylorCoeffZero ω 1 * taylorCoeffZero ω 3 -
          (((1 + q + q ^ 2) / (1 + q) ^ 2 : ℝ) : ℂ) * taylorCoeffZero ω 2 ^ 2 +
          ((2 / (1 + q) ^ 2 : ℝ) : ℂ) * taylorCoeffZero ω 1 ^ 2 * taylorCoeffZero ω 2 -
          (((2 + q) / (1 + q) ^ 2 : ℝ) : ℂ) * taylorCoeffZero ω 1 ^ 4) := by
  intro ω
  rw [taylorSeqHankelDet_two_two, qStarlike_taylorCoeffZero_two_eq hq hf,
    qStarlike_taylorCoeffZero_three_eq hq hf, qStarlike_taylorCoeffZero_four_eq hq hf]
  push_cast
  field_simp [q_ne_zero_c' hq, one_add_q_ne_zero_c' hq, one_add_q_sq_ne_zero_c' hq]
  ring

/-- Exact Schwarz-coefficient expression for `a₃ - 2 * a₂²` on $S_q^*$. -/
theorem qStarlike_a3_sub_two_a2_sq_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) :
    let ω := zetaSchwarzMap (q : ℂ) 0 f
    taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2 =
      (2 * (q : ℂ) * taylorCoeffZero ω 2 - ((4 + 6 * q : ℝ) : ℂ) * taylorCoeffZero ω 1 ^ 2) /
        ((q ^ 2 * (1 + q) : ℝ) : ℂ) := by
  intro ω
  rw [qStarlike_taylorCoeffZero_two_eq hq hf, qStarlike_taylorCoeffZero_three_eq hq hf]
  push_cast
  field_simp [q_ne_zero_c' hq, one_add_q_ne_zero_c' hq]
  ring

end OmittedSecondAndReps

/-! ### 3. Hankel Determinant Bounds (Theorems 4.1–4.2 and Remarks 5–7) -/

section HankelDeterminants

/-- **Theorem 4.1 (`\label{thm3}`, strict inequality).** Every `f ∈ IsQStarlike q`
(`q ∈ Set.Ioo 0 1`) satisfies `‖a₂ * a₃ - a₄‖ < 2 * (q + 2) / (q ^ 2 * (1 + q + q ^ 2))`. -/
theorem qStarlike_norm_a2_mul_a3_sub_a4_lt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) :
    ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ <
      2 * (q + 2) / (q ^ 2 * (1 + q + q ^ 2)) := by
  let ω := zetaSchwarzMap (q : ℂ) 0 f
  have hω : IsSchwarzMap ω :=
    hf.isZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap (norm_ofReal_q_lt_one' hq).le
  have hb₁_lt : ‖deriv ω 0‖ < 1 := hf.norm_deriv_zetaSchwarzMap_zero_lt_one hq
  set μ : ℝ := 2 / q
  set ν : ℝ := -((q + 2) / q)
  have hμ : 1 / 2 ≤ |μ| := by
    rw [abs_of_pos (div_pos two_pos hq.1), le_div_iff₀ hq.1]
    linarith [hq.1, hq.2]
  have hν : ν < -(2 / 3) * (|μ| + 1) := by
    rw [abs_of_pos (div_pos two_pos hq.1)]
    dsimp only [μ, ν]
    have hdiff : -(2 / 3) * (2 / q + 1) - (-((q + 2) / q)) = (q + 2) / (3 * q) := by
      field_simp [hq.1.ne']; ring
    have hpos : 0 < (q + 2) / (3 * q) := by positivity [hq.1]
    linarith
  have hps := hω.norm_prokhorovSzynal_lt_neg_of_half_le_of_norm_deriv_lt_one hb₁_lt hμ hν
  rw [← taylorCoeffZero_one, ← taylorCoeffZero_two, ← taylorCoeffZero_three] at hps
  have hfac : taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4 =
      ((-(2 / (q * (1 + q + q ^ 2))) : ℝ) : ℂ) *
        (taylorCoeffZero ω 3 + (μ : ℂ) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
          (ν : ℂ) * taylorCoeffZero ω 1 ^ 3) := by
    rw [qStarlike_a2_mul_a3_sub_a4_eq hq hf]
    dsimp only [μ, ν]
    push_cast
    field_simp [q_ne_zero_c' hq, one_add_q_sq_ne_zero_c' hq]
    ring
  have hq3_pos : 0 < 1 + q + q ^ 2 := by nlinarith [hq.1]
  have hscale_pos : 0 < 2 / (q * (1 + q + q ^ 2)) := by positivity [hq.1]
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hscale_pos]
  have hrhs : (2 / (q * (1 + q + q ^ 2))) * (-ν) = 2 * (q + 2) / (q ^ 2 * (1 + q + q ^ 2)) := by
    dsimp only [ν]; field_simp [hq.1.ne', hq3_pos.ne']
  rw [← hrhs]
  exact mul_lt_mul_of_pos_left hps hscale_pos

/-- **Theorem 4.1.** Every `f ∈ IsQStarlike q` (`q ∈ Set.Ioo 0 1`) satisfies
`‖a₂ * a₃ - a₄‖ ≤ 2 * (q + 2) / (q ^ 2 * (1 + q + q ^ 2))`. -/
theorem qStarlike_norm_a2_mul_a3_sub_a4_le {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) :
    ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ ≤
      2 * (q + 2) / (q ^ 2 * (1 + q + q ^ 2)) :=
  (qStarlike_norm_a2_mul_a3_sub_a4_lt hq hf).le

/-- **Non-attainment of Theorem 4.1 on $S_q^*$.** No `f ∈ IsQStarlike q` attains
`‖a₂ * a₃ - a₄‖ = 2 * (q + 2) / (q ^ 2 * (1 + q + q ^ 2))`. -/
theorem not_exists_isQStarlike_norm_a2_mul_a3_sub_a4_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧
      ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ =
        2 * (q + 2) / (q ^ 2 * (1 + q + q ^ 2)) := by
  rintro ⟨f, hf, heq⟩; exact (qStarlike_norm_a2_mul_a3_sub_a4_lt hq hf).ne heq

/-- **Remark 5 ($q \to 1^-$ limit).** As `q → 1⁻`, `2 * (q + 2) / (q ^ 2 * (1 + q + q ^ 2)) → 2`.
-/
theorem tendsto_qStarlike_a2_mul_a3_sub_a4_bound_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ 2 * (q + 2) / (q ^ 2 * (1 + q + q ^ 2))) (𝓝[<] (1 : ℝ)) (𝓝 (2 : ℝ)) := by
  have h : ContinuousAt (fun q : ℝ ↦ 2 * (q + 2) / (q ^ 2 * (1 + q + q ^ 2))) 1 :=
    (continuousAt_const.mul (continuousAt_id.add continuousAt_const)).div
      ((continuousAt_id.pow 2).mul
        ((continuousAt_const.add continuousAt_id).add (continuousAt_id.pow 2))) (by norm_num)
  convert h.tendsto.mono_left nhdsWithin_le_nhds; norm_num

/-- **Theorem 4.2 (`\label{theorem:3}`, $H_1^{(2)}$, strict inequality).** Every
`f ∈ IsQStarlike q` (`q ∈ Set.Ioo 0 1`) satisfies `‖taylorSeqHankelDet f 1 2‖ < 2 / (q * (q + 1))`.
-/
theorem qStarlike_norm_taylorSeqHankelDet_one_two_lt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqHankelDet f 1 2‖ < 2 / (q * (q + 1)) := by
  let ω := zetaSchwarzMap (q : ℂ) 0 f
  have hb₂_lt : ‖taylorCoeffZero ω 2‖ < 1 - ‖taylorCoeffZero ω 1‖ ^ 2 :=
    hf.norm_zetaSchwarzMap_coeff_two_lt hq
  have hq0 := hq.1
  have hden_pos : 0 < q * (1 + q) := by positivity
  rw [qStarlike_taylorSeqHankelDet_one_two_eq hq hf, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_pos two_pos hden_pos).le]
  have htri : ‖taylorCoeffZero ω 2 - taylorCoeffZero ω 1 ^ 2‖ < 1 := by
    have h1 := norm_sub_le (taylorCoeffZero ω 2) (taylorCoeffZero ω 1 ^ 2)
    rw [norm_pow] at h1
    linarith
  simpa [mul_comm (q + 1) q, add_comm 1 q] using
    mul_lt_mul_of_pos_left htri (div_pos two_pos hden_pos)

/-- **Theorem 4.2 (`\label{theorem:3}`, $H_1^{(2)}$).** Every `f ∈ IsQStarlike q`
(`q ∈ Set.Ioo 0 1`) satisfies `‖taylorSeqHankelDet f 1 2‖ ≤ 2 / (q * (q + 1))`. -/
theorem qStarlike_norm_taylorSeqHankelDet_one_two_le {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqHankelDet f 1 2‖ ≤ 2 / (q * (q + 1)) :=
  (qStarlike_norm_taylorSeqHankelDet_one_two_lt hq hf).le

/-- **Non-attainment of Theorem 4.2 ($H_1^{(2)}$) on $S_q^*$.** -/
theorem not_exists_isQStarlike_norm_taylorSeqHankelDet_one_two_eq {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧ ‖taylorSeqHankelDet f 1 2‖ = 2 / (q * (q + 1)) := by
  rintro ⟨f, hf, heq⟩; exact (qStarlike_norm_taylorSeqHankelDet_one_two_lt hq hf).ne heq

/-- **Theorem 4.2 (`\label{theorem:3}`, $H_2^{(2)}$ when $a_2 = 0$, strict inequality).** Every
`f ∈ IsQStarlike q` (`q ∈ Set.Ioo 0 1`) with `taylorCoeffZero f 2 = 0` satisfies
`‖taylorSeqHankelDet f 2 2‖ < 4 / (q ^ 2 * (1 + q) ^ 2)`. -/
theorem qStarlike_norm_taylorSeqHankelDet_two_two_lt_of_coeff_two_eq_zero {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsQStarlike q f)
    (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSeqHankelDet f 2 2‖ < 4 / (q ^ 2 * (1 + q) ^ 2) := by
  let ω := zetaSchwarzMap (q : ℂ) 0 f
  have hb₁ : taylorCoeffZero ω 1 = 0 := by
    have h := qStarlike_taylorCoeffZero_two_eq hq hf
    change taylorCoeffZero f 2 = 2 * taylorCoeffZero ω 1 / (q : ℂ) at h
    rw [ha₂] at h
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (q_ne_zero_c' hq)))
      |>.resolve_left (by norm_num)
  have hb₂_lt : ‖taylorCoeffZero ω 2‖ < 1 := by
    have h2 := hf.norm_zetaSchwarzMap_coeff_two_lt hq
    change ‖taylorCoeffZero ω 2‖ < 1 - ‖taylorCoeffZero ω 1‖ ^ 2 at h2
    rw [hb₁, norm_zero, zero_pow two_ne_zero, sub_zero] at h2
    exact h2
  have h1q : 0 < 1 + q := by linarith [hq.1]
  have hq3 : 0 < 1 + q + q ^ 2 := by nlinarith [hq.1]
  have hval : taylorSeqHankelDet f 2 2 =
      -(((4 / (q ^ 2 * (1 + q) ^ 2) : ℝ) : ℂ) * taylorCoeffZero ω 2 ^ 2) := by
    rw [qStarlike_taylorSeqHankelDet_two_two_eq hq hf, hb₁]
    push_cast
    field_simp [q_ne_zero_c' hq, one_add_q_ne_zero_c' hq, one_add_q_sq_ne_zero_c' hq]
    ring
  have hc_pos : 0 < 4 / (q ^ 2 * (1 + q) ^ 2) :=
    div_pos (by norm_num) (mul_pos (pow_pos hq.1 2) (pow_pos h1q 2))
  rw [hval, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, norm_pow]
  have hsq : ‖taylorCoeffZero ω 2‖ ^ 2 < 1 := by nlinarith [norm_nonneg (taylorCoeffZero ω 2)]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hsq hc_pos

/-- **Theorem 4.2 (`\label{theorem:3}`, $H_2^{(2)}$ when $a_2 = 0$).** -/
theorem qStarlike_norm_taylorSeqHankelDet_two_two_le_of_coeff_two_eq_zero {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsQStarlike q f)
    (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSeqHankelDet f 2 2‖ ≤ 4 / (q ^ 2 * (1 + q) ^ 2) :=
  (qStarlike_norm_taylorSeqHankelDet_two_two_lt_of_coeff_two_eq_zero hq hf ha₂).le

/-- **Non-attainment of Theorem 4.2 ($H_2^{(2)}$, $a_2 = 0$ branch).** -/
theorem not_exists_isQStarlike_coeff_two_eq_zero_norm_hankel_two_two_eq {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧ taylorCoeffZero f 2 = 0 ∧
      ‖taylorSeqHankelDet f 2 2‖ = 4 / (q ^ 2 * (1 + q) ^ 2) := by
  rintro ⟨f, hf, ha₂, heq⟩
  exact (qStarlike_norm_taylorSeqHankelDet_two_two_lt_of_coeff_two_eq_zero hq hf ha₂).ne heq

/-- **Theorem 4.2 (`\label{theorem:3}`, $H_2^{(2)}$ when $a_2 \ne 0$, strict inequality).** Every
`f ∈ IsQStarlike q` (`q ∈ Set.Ioo 0 1`) with `taylorCoeffZero f 2 ≠ 0` satisfies
`‖taylorSeqHankelDet f 2 2‖ < 4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2))`. -/
theorem qStarlike_norm_taylorSeqHankelDet_two_two_lt_of_coeff_two_ne_zero {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsQStarlike q f)
    (ha₂ : taylorCoeffZero f 2 ≠ 0) :
    ‖taylorSeqHankelDet f 2 2‖ < 4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2)) := by
  set b₁_c : ℂ := taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) 1
  have hb₁_ne : b₁_c ≠ 0 := by
    intro h0; apply ha₂
    have h2 := qStarlike_taylorCoeffZero_two_eq hq hf
    change taylorCoeffZero f 2 = 2 * b₁_c / (q : ℂ) at h2
    rw [h2, h0, mul_zero, zero_div]
  set r : ℝ := ‖b₁_c‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hb₁_ne
  have hr_lt : r < 1 := by simpa [r, b₁_c, taylorCoeffZero_one] using
    hf.norm_deriv_zetaSchwarzMap_zero_lt_one hq
  let u : ℂ := (r : ℂ) / b₁_c
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by linarith)
  let g : ℂ → ℂ := fun z ↦ f (u * z) / u
  have hg : IsQStarlike q g := hf.comp_mul_div hq hu0 hu_norm.le
  have hdet_eq : ‖taylorSeqHankelDet g 2 2‖ = ‖taylorSeqHankelDet f 2 2‖ := by
    have hg_inv : g = fun z ↦ u⁻¹ * f (u * z) := funext fun z ↦ by
      dsimp only [g]; rw [div_eq_inv_mul]
    rw [hg_inv]
    exact norm_taylorSeqHankelDet_inv_mul_comp_mul hf.isNormalizedAnalytic.differentiableOn
      hu_norm (by decide : 1 ≤ 2) 2
  rw [← hdet_eq]
  set ωg := zetaSchwarzMap (q : ℂ) 0 g
  have hωg : IsSchwarzMap ωg :=
    hg.isZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap (norm_ofReal_q_lt_one' hq).le
  have hb₁g : taylorCoeffZero ωg 1 = (r : ℂ) := by
    change taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 (fun z ↦ f (u * z) / u)) 1 = (r : ℂ)
    rw [zetaSchwarzMap_comp_mul_div hq hf hu0 hu_norm.le]
    dsimp only [u]
    exact div_mul_cancel₀ _ hb₁_ne
  obtain ⟨x, y, hx, hy, h2, h3⟩ := exists_schwarz_coeff_two_three_repr_of_eq_ofReal hωg hb₁g
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have h1q : 0 < 1 + q := by linarith [hq.1]
  have hq3 : 0 < 1 + q + q ^ 2 := by nlinarith [hq.1]
  set a : ℝ := -(2 + q) * r ^ 3 / ((1 - r ^ 2) * (1 + q) ^ 2)
  set b : ℝ := 2 * r / (1 + q) ^ 2
  set c : ℝ := -r - (1 + q + q ^ 2) * (1 - r ^ 2) / (r * (1 + q) ^ 2)
  have hdet_g : taylorSeqHankelDet g 2 2 =
      ((4 * r * (1 - r ^ 2) / (q ^ 2 * (1 + q + q ^ 2)) : ℝ) : ℂ) *
        (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y + (a : ℂ) + (b : ℂ) * x + (c : ℂ) * x ^ 2) := by
    have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
    have h1rc : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by
      rw [← ofReal_one, ← ofReal_pow, ← ofReal_sub, ofReal_ne_zero]; exact h1r.ne'
    rw [qStarlike_taylorSeqHankelDet_two_two_eq hq hg, hb₁g, h2, h3]
    dsimp only [a, b, c]
    push_cast
    field_simp [q_ne_zero_c' hq, one_add_q_ne_zero_c' hq, one_add_q_sq_ne_zero_c' hq, hrc, h1rc]
    ring
  have hscale_pos : 0 < 4 * r * (1 - r ^ 2) / (q ^ 2 * (1 + q + q ^ 2)) := by positivity [hq.1]
  have h1x_nn : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have htri : ‖((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y + (a : ℂ) + (b : ℂ) * x + (c : ℂ) * x ^ 2‖ ≤
      ohnoSugawaY a b c := by
    have hadd : ‖((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y + (a : ℂ) + (b : ℂ) * x + (c : ℂ) * x ^ 2‖ ≤
        (1 - ‖x‖ ^ 2) + ‖(a : ℂ) + (b : ℂ) * x + (c : ℂ) * x ^ 2‖ := by
      have hre : ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y + (a : ℂ) + (b : ℂ) * x + (c : ℂ) * x ^ 2 =
          ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y + ((a : ℂ) + (b : ℂ) * x + (c : ℂ) * x ^ 2) := by ring
      rw [hre]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1x_nn]
      exact mul_le_of_le_one_right h1x_nn hy
    have hY := le_ohnoSugawaY_of_mem_closedBall (a := a) (b := b) (c := c) (z := x)
      (mem_closedBall_zero_iff.mpr hx)
    linarith
  have hYeq := ohnoSugawaY_qStarlike_hankel_eq hq ⟨hr_pos, hr_lt⟩
  change ohnoSugawaY a b c = (1 - q) * r / ((1 + q) * (1 - r ^ 2)) +
    (1 + q + q ^ 2) / (r * (1 - r ^ 2) * (1 + q) ^ 2) at hYeq
  have hprod : (4 * r * (1 - r ^ 2) / (q ^ 2 * (1 + q + q ^ 2))) * ohnoSugawaY a b c =
      4 * r ^ 2 * (1 - q) / (q ^ 2 * (1 + q + q ^ 2) * (1 + q)) + 4 / (q ^ 2 * (1 + q) ^ 2) := by
    rw [hYeq]
    field_simp [hq.1.ne', h1q.ne', hq3.ne', hr_pos.ne', h1r.ne']
  have hbound_le : ‖taylorSeqHankelDet g 2 2‖ ≤
      4 * r ^ 2 * (1 - q) / (q ^ 2 * (1 + q + q ^ 2) * (1 + q)) + 4 / (q ^ 2 * (1 + q) ^ 2) := by
    rw [hdet_g, norm_mul, Complex.norm_real, Real.norm_of_nonneg hscale_pos.le, ← hprod]
    exact mul_le_mul_of_nonneg_left htri hscale_pos.le
  have hr2_lt : r ^ 2 < 1 := by nlinarith [hr_pos, hr_lt]
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hstrict :
      4 * r ^ 2 * (1 - q) / (q ^ 2 * (1 + q + q ^ 2) * (1 + q)) + 4 / (q ^ 2 * (1 + q) ^ 2) <
        4 * (1 - q) / (q ^ 2 * (1 + q + q ^ 2) * (1 + q)) + 4 / (q ^ 2 * (1 + q) ^ 2) := by
    refine add_lt_add_of_lt_of_le (div_lt_div_of_pos_right ?_ (by positivity [hq.1])) le_rfl
    nlinarith
  have hid :
      4 * (1 - q) / (q ^ 2 * (1 + q + q ^ 2) * (1 + q)) + 4 / (q ^ 2 * (1 + q) ^ 2) =
        4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2)) := by
    field_simp [hq.1.ne', h1q.ne', hq3.ne']; ring
  linarith

/-- **Theorem 4.2 (`\label{theorem:3}`, $H_2^{(2)}$ when $a_2 \ne 0$).** -/
theorem qStarlike_norm_taylorSeqHankelDet_two_two_le_of_coeff_two_ne_zero {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsQStarlike q f)
    (ha₂ : taylorCoeffZero f 2 ≠ 0) :
    ‖taylorSeqHankelDet f 2 2‖ ≤ 4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2)) :=
  (qStarlike_norm_taylorSeqHankelDet_two_two_lt_of_coeff_two_ne_zero hq hf ha₂).le

/-- **Remark 6 (comparison of the $a_2 = 0$ and $a_2 \ne 0$ Hankel bounds).** For every
`q ∈ Set.Ioo 0 1`,
`4 / (q ^ 2 * (1 + q) ^ 2) < 4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2))`.
-/
theorem qStarlike_hankel_bound_lt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    4 / (q ^ 2 * (1 + q) ^ 2) < 4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2)) := by
  have h1q : 0 < 1 + q := by linarith [hq.1]
  have hq3 : 0 < 1 + q + q ^ 2 := by nlinarith [hq.1]
  have hdiff :
      4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2)) - 4 / (q ^ 2 * (1 + q) ^ 2) =
        4 * (1 - q) / (q ^ 2 * (1 + q) * (1 + q + q ^ 2)) := by
    field_simp [hq.1.ne', h1q.ne', hq3.ne']; ring
  have hpos : 0 < 4 * (1 - q) / (q ^ 2 * (1 + q) * (1 + q + q ^ 2)) := by
    have : 0 < 1 - q := sub_pos.mpr hq.2; positivity [hq.1]
  linarith

/-- **Remark 6 (derivative identity).** For `q ≠ 0`, `1 + q ≠ 0`, and `1 + q + q ^ 2 ≠ 0`,
`h(q) = 4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2)) - 4 / (q ^ 2 * (1 + q) ^ 2)`
has derivative
`4 * (-2 - 5 * q - 4 * q ^ 2 + q ^ 3 + 4 * q ^ 4) / (q ^ 3 * (1 + q) ^ 2 * (1 + q + q ^ 2) ^ 2)`.
-/
theorem hasDerivAt_hankel_bound_diff {q : ℝ} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    (hq2 : 1 + q + q ^ 2 ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦
        4 * (2 + t) / (t ^ 2 * (1 + t) ^ 2 * (1 + t + t ^ 2)) - 4 / (t ^ 2 * (1 + t) ^ 2))
      (4 * (-2 - 5 * q - 4 * q ^ 2 + q ^ 3 + 4 * q ^ 4) /
        (q ^ 3 * (1 + q) ^ 2 * (1 + q + q ^ 2) ^ 2)) q := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 4 * (1 - t)) (-4) q := by
    simpa using ((hasDerivAt_id q).const_sub 1).const_mul 4
  have hd_t2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * q) q := by
    simpa using hasDerivAt_pow 2 q
  have hd_1t : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 q := by
    simpa using (hasDerivAt_id q).const_add 1
  have hd_q3 : HasDerivAt (fun t : ℝ ↦ 1 + t + t ^ 2) (1 + 2 * q) q := by
    simpa using hd_1t.fun_add (hasDerivAt_pow 2 q)
  have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (1 + t) * (1 + t + t ^ 2))
      (((2 * q) * (1 + q) + q ^ 2 * 1) * (1 + q + q ^ 2) + q ^ 2 * (1 + q) * (1 + 2 * q)) q :=
    ((hd_t2.mul hd_1t).mul hd_q3)
  have hdiv := hnum.div hd_den (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq0) hq1) hq2)
  have hev : (fun t : ℝ ↦ 4 * (1 - t) / (t ^ 2 * (1 + t) * (1 + t + t ^ 2))) =ᶠ[𝓝 q]
      fun t : ℝ ↦
        4 * (2 + t) / (t ^ 2 * (1 + t) ^ 2 * (1 + t + t ^ 2)) - 4 / (t ^ 2 * (1 + t) ^ 2) := by
    have hU : IsOpen {t : ℝ | t ≠ 0 ∧ 1 + t ≠ 0 ∧ 1 + t + t ^ 2 ≠ 0} :=
      isOpen_ne.inter ((isOpen_ne.preimage (continuous_const.add continuous_id)).inter
        (isOpen_ne.preimage (by fun_prop)))
    filter_upwards [hU.mem_nhds ⟨hq0, hq1, hq2⟩] with t ht
    field_simp [ht.1, ht.2.1, ht.2.2]; ring
  refine (hdiv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  field_simp [hq0, hq1, hq2]; ring

/-- **Remark 6 (negative derivative and strict monotonicity).** For `q ∈ Set.Ioo 0 1`, the
derivative of `h(q)` is strictly negative, and `h` is strictly decreasing on `Set.Ioc 0 1` with
`h 1 = 0`. -/
theorem deriv_hankel_bound_diff_neg :
    (∀ q ∈ Set.Ioo (0 : ℝ) 1,
      4 * (-2 - 5 * q - 4 * q ^ 2 + q ^ 3 + 4 * q ^ 4) /
        (q ^ 3 * (1 + q) ^ 2 * (1 + q + q ^ 2) ^ 2) < 0) ∧
      StrictAntiOn
        (fun t : ℝ ↦
          4 * (2 + t) / (t ^ 2 * (1 + t) ^ 2 * (1 + t + t ^ 2)) - 4 / (t ^ 2 * (1 + t) ^ 2))
        (Set.Ioc 0 1) := by
  have hneg : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      4 * (-2 - 5 * q - 4 * q ^ 2 + q ^ 3 + 4 * q ^ 4) /
        (q ^ 3 * (1 + q) ^ 2 * (1 + q + q ^ 2) ^ 2) < 0 := by
    intro q hq
    have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq.1
    have hq3_pos : q ^ 3 < q ^ 2 := by nlinarith [hq.1, hq.2]
    have hq4_pos : q ^ 4 < q ^ 2 := by nlinarith [hq.1, hq.2, sq_nonneg q]
    have hnum : -2 - 5 * q - 4 * q ^ 2 + q ^ 3 + 4 * q ^ 4 < 0 := by
      have h1 : q ^ 2 - 5 * q - 2 < 0 := by nlinarith [hq.1, hq.2]
      linarith
    have hden_pos : 0 < q ^ 3 * (1 + q) ^ 2 * (1 + q + q ^ 2) ^ 2 := by positivity [hq.1]
    exact div_neg_of_neg_of_pos (by linarith) hden_pos
  refine ⟨hneg, ?_⟩
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 1) ?_
    (fun q hq ↦ ?_) (fun q hq ↦ hneg q (by simpa only [interior_Ioc] using hq))
  · intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 + t + t ^ 2 ≠ 0 := by nlinarith [ht.1]
    exact ((hasDerivAt_hankel_bound_diff ht.1.ne' h1 h2).continuousAt).continuousWithinAt
  · rw [interior_Ioc] at hq
    have h1 : 1 + q ≠ 0 := by linarith [hq.1]
    have h2 : 1 + q + q ^ 2 ≠ 0 := by nlinarith [hq.1]
    exact (hasDerivAt_hankel_bound_diff hq.1.ne' h1 h2).hasDerivWithinAt

/-- **Theorem 4.2 (`\label{theorem:3}`, global strict $H_2^{(2)}$ bound on $S_q^*$).** Every
`f ∈ IsQStarlike q` (`q ∈ Set.Ioo 0 1`) satisfies
`‖taylorSeqHankelDet f 2 2‖ < 4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2))`. -/
theorem qStarlike_norm_taylorSeqHankelDet_two_two_lt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqHankelDet f 2 2‖ < 4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2)) := by
  by_cases ha₂ : taylorCoeffZero f 2 = 0
  · exact (qStarlike_norm_taylorSeqHankelDet_two_two_lt_of_coeff_two_eq_zero hq hf ha₂).trans
      (qStarlike_hankel_bound_lt hq)
  · exact qStarlike_norm_taylorSeqHankelDet_two_two_lt_of_coeff_two_ne_zero hq hf ha₂

/-- **Theorem 4.2 (`\label{theorem:3}`, global weak $H_2^{(2)}$ bound on $S_q^*$).** -/
theorem qStarlike_norm_taylorSeqHankelDet_two_two_le {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqHankelDet f 2 2‖ ≤ 4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2)) :=
  (qStarlike_norm_taylorSeqHankelDet_two_two_lt hq hf).le

/-- **Non-attainment of Theorem 4.2 ($H_2^{(2)}$, general branch).** -/
theorem not_exists_isQStarlike_norm_hankel_two_two_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧
      ‖taylorSeqHankelDet f 2 2‖ = 4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2)) := by
  rintro ⟨f, hf, heq⟩; exact (qStarlike_norm_taylorSeqHankelDet_two_two_lt hq hf).ne heq

/-- **Remark 7 ($q \to 1^-$ limit).** As `q → 1⁻`,
`4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2)) → 1` (and `2 / (q * (q + 1)) → 1`). -/
theorem tendsto_qStarlike_hankel_two_two_bound_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ 4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2)))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) ∧
    Tendsto (fun q : ℝ ↦ 2 / (q * (q + 1))) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
  have h1 : ContinuousAt (fun q : ℝ ↦ 4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2))) 1 :=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
      (((continuousAt_id.pow 2).mul ((continuousAt_const.add continuousAt_id).pow 2)).mul
        ((continuousAt_const.add continuousAt_id).add (continuousAt_id.pow 2))) (by norm_num)
  have h2 : ContinuousAt (fun q : ℝ ↦ 2 / (q * (q + 1))) 1 :=
    continuousAt_const.div (continuousAt_id.mul (continuousAt_id.add continuousAt_const))
      (by norm_num)
  exact ⟨by convert h1.tendsto.mono_left nhdsWithin_le_nhds; norm_num,
    by convert h2.tendsto.mono_left nhdsWithin_le_nhds; norm_num⟩

end HankelDeterminants

end Papers.arxiv_2508_03223
