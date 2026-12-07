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

public import Papers.arxiv_2508_03223.Determinants

/-!
# Symmetric Toeplitz Determinants on $S_q^*$

This module formalizes the symmetric Toeplitz determinant estimates of Section 4 of
`arXiv:2508.03223v2` (*Coefficient estimates for the class of $q$-starlike functions*, Ming Li and
Ao-Li Zhu) under standard Lean axioms:

1. **Second-order symmetric Toeplitz determinants (Theorem 4.3, Remark 8)**: strict and weak
   bounds for $|T_1^{(2)}|$, $|T_2^{(2)}|$ (repairing the $4 / q^4$ exponent typo to the sharp
   $4 / q^2$), and $|T_3^{(2)}|$, together with the gap identity `qStarlike_toeplitz_two_two_gap`,
   strict non-attainment on $S_q^*$, and $q \to 1^-$ limits $5, 13, 25$.
2. **Third-order symmetric Toeplitz determinants (Theorems 4.4–4.5, Remark 9)**: Equation (26)
   estimate for $|a_3 - 2 a_2^2|$, strict and weak bounds for $|T_1^{(3)}|$ and $|T_2^{(3)}|$
   (both $a_2 = 0$ and $a_2 \ne 0$, plus the sharper $16 / (q^3 (1 + q)^2 (1 + q + q^2))$ estimate
   when $a_2 = 0$), strict non-attainment on $S_q^*$, classical $q \to 1^-$ limits $24, 84$, and
   non-degenerate intended-domain witness checks on `qKoebeFun` and `qOddStarlikeFun`.

## Main declarations

- `Papers.arxiv_2508_03223.qStarlike_norm_taylorSeqSymmToeplitzDet_one_two_lt`,
  `Papers.arxiv_2508_03223.qStarlike_norm_taylorSeqSymmToeplitzDet_two_two_lt`,
  `Papers.arxiv_2508_03223.qStarlike_toeplitz_two_two_gap`,
  `Papers.arxiv_2508_03223.qStarlike_norm_taylorSeqSymmToeplitzDet_three_two_lt`,
  `Papers.arxiv_2508_03223.qStarlike_norm_taylorSeqSymmToeplitzDet_one_three_lt`,
  `Papers.arxiv_2508_03223.qStarlike_norm_toeplitz_two_three_sharp_of_coeff_two_eq_zero`,
  `Papers.arxiv_2508_03223.qStarlike_norm_toeplitz_two_three_lt_of_coeff_two_eq_zero`,
  `Papers.arxiv_2508_03223.qStarlike_norm_toeplitz_two_three_lt_of_coeff_two_ne_zero`,
  `Papers.arxiv_2508_03223.exists_qStarlike_hankel_toeplitz_witnesses`.

## Source correspondence

In `q_starlike_functions0809.tex` (`arXiv:2508.03223v2`):

- Section 4, Theorem 4.3 (`\label{T123}`, lines 463–491) and Remark 8 (lines 494–502):
  `qStarlike_norm_taylorSeqSymmToeplitzDet_one_two_lt`,
  `qStarlike_norm_taylorSeqSymmToeplitzDet_two_two_lt`,
  `qStarlike_norm_taylorSeqSymmToeplitzDet_two_two_lt_paper`, `qStarlike_toeplitz_two_two_gap`,
  `qStarlike_norm_taylorSeqSymmToeplitzDet_three_two_lt`,
  `tendsto_qStarlike_toeplitz_two_bounds_nhdsLT_one`.
- Section 4, Theorem 4.4 (`\label{T1}`, lines 503–542):
  `qStarlike_a3_sub_two_a2_sq_eq`, `qStarlike_norm_a3_sub_two_a2_sq_lt`,
  `qStarlike_norm_taylorSeqSymmToeplitzDet_one_three_lt`.
- Section 4, Theorem 4.5 (`\label{T2}`, lines 544–577) and Remark 9 (lines 578–585):
  `qStarlike_norm_toeplitz_two_three_sharp_of_coeff_two_eq_zero`,
  `qStarlike_norm_toeplitz_two_three_lt_of_coeff_two_eq_zero`,
  `qStarlike_norm_toeplitz_two_three_lt_of_coeff_two_ne_zero`,
  `tendsto_qStarlike_toeplitz_three_bounds_nhdsLT_one`.

## Formalization notes

See `Papers/arxiv_2508_03223/README.md` (`## Formalization Notes`) for: (1) $4 / q^4$ rather than
$4 / q^2$ in Theorem 4.3 for $|T_2^{(2)}|$, and (2) strict non-attainment (`<`) of the symmetric
Toeplitz determinant bounds throughout Section 4 on $S_q^*$.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2508_03223

section Helpers

private lemma taylorCoeffZero_two' (f : ℂ → ℂ) : taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeffZero_def]; norm_num

private lemma taylorCoeffZero_three' (f : ℂ → ℂ) :
    taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6 := by
  rw [taylorCoeffZero_def]; norm_num

private lemma norm_ofReal_q_lt_one'' {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg hq.1.le]; exact hq.2

private lemma q_ne_zero_c'' {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : (q : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr hq.1.ne'

private lemma one_add_q_ne_zero_c'' {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 : ℂ) + (q : ℂ) ≠ 0 := by
  rw [← ofReal_one, ← ofReal_add, ofReal_ne_zero]; linarith [hq.1]

private lemma one_add_q_sq_ne_zero_c'' {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 : ℂ) + (q : ℂ) + (q : ℂ) ^ 2 ≠ 0 := by
  rw [show (1 : ℂ) + (q : ℂ) + (q : ℂ) ^ 2 = ((1 + q + q ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ofReal_ne_zero]; nlinarith [hq.1]

end Helpers

/-! ### Symmetric Toeplitz Determinants (Theorems 4.3–4.5, Remarks 8–9) -/

section ToeplitzDeterminants

/-- **Theorem 4.3 (`\label{T123}`, $T_1^{(2)}$, strict inequality).** Every `f ∈ IsQStarlike q`
(`q ∈ Set.Ioo 0 1`) satisfies `‖taylorSeqSymmToeplitzDet f 1 2‖ < 1 + 4 / q ^ 2`. -/
theorem qStarlike_norm_taylorSeqSymmToeplitzDet_one_two_lt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqSymmToeplitzDet f 1 2‖ < 1 + 4 / q ^ 2 := by
  rw [hf.isNormalizedAnalytic.taylorSeqSymmToeplitzDet_one_two]
  have ha₂ := qStarlike_norm_taylorCoeffZero_two_lt hq hf
  have hsq : ‖taylorCoeffZero f 2‖ ^ 2 < 4 / q ^ 2 := by
    have h := pow_lt_pow_left₀ ha₂ (norm_nonneg _) two_ne_zero
    linarith [show (2 / q) ^ 2 = 4 / q ^ 2 by ring]
  calc
    ‖1 - taylorCoeffZero f 2 ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖taylorCoeffZero f 2 ^ 2‖ := norm_sub_le _ _
    _ = 1 + ‖taylorCoeffZero f 2‖ ^ 2 := by rw [norm_one, norm_pow]
    _ < 1 + 4 / q ^ 2 := by linarith

/-- **Theorem 4.3 (`\label{T123}`, $T_1^{(2)}$).** -/
theorem qStarlike_norm_taylorSeqSymmToeplitzDet_one_two_le {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqSymmToeplitzDet f 1 2‖ ≤ 1 + 4 / q ^ 2 :=
  (qStarlike_norm_taylorSeqSymmToeplitzDet_one_two_lt hq hf).le

/-- **Non-attainment of Theorem 4.3 ($T_1^{(2)}$).** -/
theorem not_exists_isQStarlike_norm_toeplitz_one_two_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧ ‖taylorSeqSymmToeplitzDet f 1 2‖ = 1 + 4 / q ^ 2 := by
  rintro ⟨f, hf, heq⟩; exact (qStarlike_norm_taylorSeqSymmToeplitzDet_one_two_lt hq hf).ne heq

/-- **Theorem 4.3 (`\label{T123}`, repaired sharp $T_2^{(2)}$, strict inequality).** Every
`f ∈ IsQStarlike q` (`q ∈ Set.Ioo 0 1`) satisfies
`‖taylorSeqSymmToeplitzDet f 2 2‖ < 4 / q ^ 2 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2)`. -/
theorem qStarlike_norm_taylorSeqSymmToeplitzDet_two_two_lt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqSymmToeplitzDet f 2 2‖ < 4 / q ^ 2 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) := by
  rw [taylorSeqSymmToeplitzDet_two_two]
  have ha₂ := qStarlike_norm_taylorCoeffZero_two_lt hq hf
  have ha₃ := qStarlike_norm_taylorCoeffZero_three_lt hq hf
  have hsq2 : ‖taylorCoeffZero f 2‖ ^ 2 < 4 / q ^ 2 := by
    have h := pow_lt_pow_left₀ ha₂ (norm_nonneg _) two_ne_zero
    linarith [show (2 / q) ^ 2 = 4 / q ^ 2 by ring]
  have hsq3 : ‖taylorCoeffZero f 3‖ ^ 2 < 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) := by
    have h := pow_lt_pow_left₀ ha₃ (norm_nonneg _) two_ne_zero
    linarith [show ((4 + 2 * q) / (q ^ 2 * (1 + q))) ^ 2 =
      4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) by rw [div_pow, mul_pow]; ring]
  calc
    ‖taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2‖
        ≤ ‖taylorCoeffZero f 2 ^ 2‖ + ‖taylorCoeffZero f 3 ^ 2‖ := norm_sub_le _ _
    _ = ‖taylorCoeffZero f 2‖ ^ 2 + ‖taylorCoeffZero f 3‖ ^ 2 := by rw [norm_pow, norm_pow]
    _ < 4 / q ^ 2 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) := add_lt_add hsq2 hsq3

/-- **Theorem 4.3 (`\label{T123}`, repaired sharp $T_2^{(2)}$).** -/
theorem qStarlike_norm_taylorSeqSymmToeplitzDet_two_two_le {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqSymmToeplitzDet f 2 2‖ ≤ 4 / q ^ 2 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) :=
  (qStarlike_norm_taylorSeqSymmToeplitzDet_two_two_lt hq hf).le

/-- **Sharp-bound gap for Theorem 4.3 ($T_2^{(2)}$).** For every `q ∈ Set.Ioo 0 1`, the paper's
stated bound `4 / q ^ 4 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2)` exceeds the sharp bound
`4 / q ^ 2 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2)` by the strictly positive quantity
`4 * (1 - q ^ 2) / q ^ 4`. -/
theorem qStarlike_toeplitz_two_two_gap {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (4 / q ^ 4 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2)) -
        (4 / q ^ 2 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2)) =
      4 * (1 - q ^ 2) / q ^ 4 ∧
      4 / q ^ 2 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) <
        4 / q ^ 4 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) := by
  have hgap :
      (4 / q ^ 4 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2)) -
          (4 / q ^ 2 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2)) =
        4 * (1 - q ^ 2) / q ^ 4 := by
    field_simp [hq.1.ne']; ring
  have hpos : 0 < 4 * (1 - q ^ 2) / q ^ 4 := by
    have : 0 < 1 - q ^ 2 := by nlinarith [hq.1, hq.2]
    positivity [hq.1]
  exact ⟨hgap, by linarith⟩

/-- **Theorem 4.3 (`\label{T123}`, paper's stated weaker $T_2^{(2)}$ bound).** -/
theorem qStarlike_norm_taylorSeqSymmToeplitzDet_two_two_lt_paper {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqSymmToeplitzDet f 2 2‖ < 4 / q ^ 4 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) :=
  (qStarlike_norm_taylorSeqSymmToeplitzDet_two_two_lt hq hf).trans
    (qStarlike_toeplitz_two_two_gap hq).2

/-- **Non-attainment of both the repaired and paper-stated Theorem 4.3 ($T_2^{(2)}$) bounds.** -/
theorem not_exists_isQStarlike_norm_toeplitz_two_two_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧
      ‖taylorSeqSymmToeplitzDet f 2 2‖ = 4 / q ^ 2 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2)) ∧
      (¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧
        ‖taylorSeqSymmToeplitzDet f 2 2‖ = 4 / q ^ 4 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2)) :=
  ⟨by rintro ⟨f, hf, heq⟩; exact (qStarlike_norm_taylorSeqSymmToeplitzDet_two_two_lt hq hf).ne heq,
   by rintro ⟨f, hf, heq⟩
      exact (qStarlike_norm_taylorSeqSymmToeplitzDet_two_two_lt_paper hq hf).ne heq⟩

/-- **Theorem 4.3 (`\label{T123}`, $T_3^{(2)}$, strict inequality).** Every `f ∈ IsQStarlike q`
(`q ∈ Set.Ioo 0 1`) satisfies
`‖taylorSeqSymmToeplitzDet f 3 2‖ < 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) +`
`4 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) ^ 2 / (q ^ 6 * (1 + q + q ^ 2) ^ 2 * (1 + q) ^ 2)`. -/
theorem qStarlike_norm_taylorSeqSymmToeplitzDet_three_two_lt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqSymmToeplitzDet f 3 2‖ <
      4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) +
        4 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) ^ 2 /
          (q ^ 6 * (1 + q + q ^ 2) ^ 2 * (1 + q) ^ 2) := by
  rw [taylorSeqSymmToeplitzDet_three_two]
  have ha₃ := qStarlike_norm_taylorCoeffZero_three_lt hq hf
  have ha₄ := qStarlike_norm_taylorCoeffZero_four_lt hq hf
  have hsq3 : ‖taylorCoeffZero f 3‖ ^ 2 < 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) := by
    have h := pow_lt_pow_left₀ ha₃ (norm_nonneg _) two_ne_zero
    linarith [show ((4 + 2 * q) / (q ^ 2 * (1 + q))) ^ 2 =
      4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) by rw [div_pow, mul_pow]; ring]
  have hsq4 : ‖taylorCoeffZero f 4‖ ^ 2 <
      4 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) ^ 2 /
        (q ^ 6 * (1 + q + q ^ 2) ^ 2 * (1 + q) ^ 2) := by
    have h := pow_lt_pow_left₀ ha₄ (norm_nonneg _) two_ne_zero
    linarith [show (2 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) /
        (q ^ 3 * (1 + q + q ^ 2) * (1 + q))) ^ 2 =
      4 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) ^ 2 /
        (q ^ 6 * (1 + q + q ^ 2) ^ 2 * (1 + q) ^ 2) by
      rw [div_pow, mul_pow, mul_pow]; ring]
  calc
    ‖taylorCoeffZero f 3 ^ 2 - taylorCoeffZero f 4 ^ 2‖
        ≤ ‖taylorCoeffZero f 3 ^ 2‖ + ‖taylorCoeffZero f 4 ^ 2‖ := norm_sub_le _ _
    _ = ‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorCoeffZero f 4‖ ^ 2 := by rw [norm_pow, norm_pow]
    _ < 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) +
          4 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) ^ 2 /
            (q ^ 6 * (1 + q + q ^ 2) ^ 2 * (1 + q) ^ 2) := add_lt_add hsq3 hsq4

/-- **Theorem 4.3 (`\label{T123}`, $T_3^{(2)}$).** -/
theorem qStarlike_norm_taylorSeqSymmToeplitzDet_three_two_le {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqSymmToeplitzDet f 3 2‖ ≤
      4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) +
        4 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) ^ 2 /
          (q ^ 6 * (1 + q + q ^ 2) ^ 2 * (1 + q) ^ 2) :=
  (qStarlike_norm_taylorSeqSymmToeplitzDet_three_two_lt hq hf).le

/-- **Non-attainment of Theorem 4.3 ($T_3^{(2)}$).** -/
theorem not_exists_isQStarlike_norm_toeplitz_three_two_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧
      ‖taylorSeqSymmToeplitzDet f 3 2‖ =
        4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) +
          4 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) ^ 2 /
            (q ^ 6 * (1 + q + q ^ 2) ^ 2 * (1 + q) ^ 2) := by
  rintro ⟨f, hf, heq⟩; exact (qStarlike_norm_taylorSeqSymmToeplitzDet_three_two_lt hq hf).ne heq

/-- **Remark 8 ($q \to 1^-$ limits for $T_1^{(2)}, T_2^{(2)}, T_3^{(2)}$).** As `q → 1⁻`,
the bounds converge to `5`, `13`, and `25`. -/
theorem tendsto_qStarlike_toeplitz_two_bounds_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ 1 + 4 / q ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 (5 : ℝ)) ∧
    Tendsto (fun q : ℝ ↦ 4 / q ^ 2 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (13 : ℝ)) ∧
    Tendsto (fun q : ℝ ↦ 4 / q ^ 4 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (13 : ℝ)) ∧
    Tendsto (fun q : ℝ ↦ 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) +
        4 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) ^ 2 /
          (q ^ 6 * (1 + q + q ^ 2) ^ 2 * (1 + q) ^ 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (25 : ℝ)) := by
  have h1 : ContinuousAt (fun q : ℝ ↦ 1 + 4 / q ^ 2) 1 :=
    continuousAt_const.add (continuousAt_const.div (continuousAt_id.pow 2) (by norm_num))
  have h2 : ContinuousAt (fun q : ℝ ↦ 4 / q ^ 2 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2)) 1 :=
    (continuousAt_const.div (continuousAt_id.pow 2) (by norm_num)).add
      ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).pow 2)).div
        ((continuousAt_id.pow 4).mul ((continuousAt_const.add continuousAt_id).pow 2))
        (by norm_num))
  have h2p : ContinuousAt (fun q : ℝ ↦ 4 / q ^ 4 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2)) 1 :=
    (continuousAt_const.div (continuousAt_id.pow 4) (by norm_num)).add
      ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).pow 2)).div
        ((continuousAt_id.pow 4).mul ((continuousAt_const.add continuousAt_id).pow 2))
        (by norm_num))
  have h3 : ContinuousAt (fun q : ℝ ↦ 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) +
      4 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) ^ 2 /
        (q ^ 6 * (1 + q + q ^ 2) ^ 2 * (1 + q) ^ 2)) 1 :=
    ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).pow 2)).div
      ((continuousAt_id.pow 4).mul ((continuousAt_const.add continuousAt_id).pow 2))
      (by norm_num)).add
      ((continuousAt_const.mul ((((continuousAt_const.add (continuousAt_const.mul
          continuousAt_id)).add (continuousAt_const.mul (continuousAt_id.pow 2))).add
        (continuousAt_id.pow 3)).pow 2)).div
        (((continuousAt_id.pow 6).mul
          (((continuousAt_const.add continuousAt_id).add (continuousAt_id.pow 2)).pow 2)).mul
          ((continuousAt_const.add continuousAt_id).pow 2)) (by norm_num))
  refine ⟨by convert h1.tendsto.mono_left nhdsWithin_le_nhds; norm_num,
    by convert h2.tendsto.mono_left nhdsWithin_le_nhds; norm_num,
    by convert h2p.tendsto.mono_left nhdsWithin_le_nhds; norm_num,
    by convert h3.tendsto.mono_left nhdsWithin_le_nhds; norm_num⟩

/-- **Equation (26) (`\label{hc}`, strict inequality).** Every `f ∈ IsQStarlike q`
(`q ∈ Set.Ioo 0 1`) satisfies `‖a₃ - 2 * a₂²‖ < (6 * q + 4) / (q ^ 2 * (1 + q))`. -/
theorem qStarlike_norm_a3_sub_two_a2_sq_lt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) :
    ‖taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2‖ < (6 * q + 4) / (q ^ 2 * (1 + q)) := by
  let ω := zetaSchwarzMap (q : ℂ) 0 f
  have hb₁_lt : ‖taylorCoeffZero ω 1‖ < 1 := by
    simpa only [taylorCoeffZero_one] using hf.norm_deriv_zetaSchwarzMap_zero_lt_one hq
  have hb₂_lt : ‖taylorCoeffZero ω 2‖ < 1 - ‖taylorCoeffZero ω 1‖ ^ 2 :=
    hf.norm_zetaSchwarzMap_coeff_two_lt hq
  have hden_pos : 0 < q ^ 2 * (1 + q) := by positivity [hq.1]
  rw [qStarlike_a3_sub_two_a2_sq_eq hq hf, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hden_pos.le, div_lt_div_iff_of_pos_right hden_pos]
  have htri : ‖2 * (q : ℂ) * taylorCoeffZero ω 2 -
      ((4 + 6 * q : ℝ) : ℂ) * taylorCoeffZero ω 1 ^ 2‖ ≤
      2 * q * ‖taylorCoeffZero ω 2‖ + (4 + 6 * q) * ‖taylorCoeffZero ω 1‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hq.1.le,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [hq.1])]
  have h1 : 2 * q * ‖taylorCoeffZero ω 2‖ + (4 + 6 * q) * ‖taylorCoeffZero ω 1‖ ^ 2 <
      4 * (1 + q) * ‖taylorCoeffZero ω 1‖ ^ 2 + 2 * q := by nlinarith [hq.1]
  have hsq : ‖taylorCoeffZero ω 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (taylorCoeffZero ω 1)]
  nlinarith [hq.1]

/-- **Theorem 4.4 (`\label{T1}`, strict inequality).** Every `f ∈ IsQStarlike q`
(`q ∈ Set.Ioo 0 1`) satisfies
`‖taylorSeqSymmToeplitzDet f 1 3‖ <`
`1 + 8 / q ^ 2 + 4 * (3 * q ^ 2 + 8 * q + 4) / (q ^ 4 * (1 + q) ^ 2)`. -/
theorem qStarlike_norm_taylorSeqSymmToeplitzDet_one_three_lt {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqSymmToeplitzDet f 1 3‖ <
      1 + 8 / q ^ 2 + 4 * (3 * q ^ 2 + 8 * q + 4) / (q ^ 4 * (1 + q) ^ 2) := by
  have ha₂ := qStarlike_norm_taylorCoeffZero_two_lt hq hf
  have ha₃ := qStarlike_norm_taylorCoeffZero_three_lt hq hf
  have hdiff := qStarlike_norm_a3_sub_two_a2_sq_lt hq hf
  have hsq2 : ‖taylorCoeffZero f 2‖ ^ 2 < 4 / q ^ 2 := by
    have h := pow_lt_pow_left₀ ha₂ (norm_nonneg _) two_ne_zero
    linarith [show (2 / q) ^ 2 = 4 / q ^ 2 by ring]
  have hprod : ‖taylorCoeffZero f 3‖ * ‖taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2‖ <
      ((4 + 2 * q) / (q ^ 2 * (1 + q))) * ((6 * q + 4) / (q ^ 2 * (1 + q))) :=
    mul_lt_mul' ha₃.le hdiff (norm_nonneg _) (by positivity [hq.1])
  have hid : ((4 + 2 * q) / (q ^ 2 * (1 + q))) * ((6 * q + 4) / (q ^ 2 * (1 + q))) =
      4 * (3 * q ^ 2 + 8 * q + 4) / (q ^ 4 * (1 + q) ^ 2) := by
    field_simp [hq.1.ne', (show 1 + q ≠ 0 by linarith [hq.1])]; ring
  rw [hid] at hprod
  rw [hf.isNormalizedAnalytic.taylorSeqSymmToeplitzDet_one_three,
    show 1 - 2 * taylorCoeffZero f 2 ^ 2 + 2 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 -
        taylorCoeffZero f 3 ^ 2 =
      (1 - 2 * taylorCoeffZero f 2 ^ 2) -
        taylorCoeffZero f 3 * (taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2) by ring]
  calc
    ‖(1 - 2 * taylorCoeffZero f 2 ^ 2) -
        taylorCoeffZero f 3 * (taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2)‖
        ≤ ‖1 - 2 * taylorCoeffZero f 2 ^ 2‖ +
            ‖taylorCoeffZero f 3 * (taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2)‖ :=
          norm_sub_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖2 * taylorCoeffZero f 2 ^ 2‖) +
          ‖taylorCoeffZero f 3‖ * ‖taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2‖ :=
        add_le_add (norm_sub_le _ _) (norm_mul _ _).le
    _ = 1 + 2 * ‖taylorCoeffZero f 2‖ ^ 2 +
          ‖taylorCoeffZero f 3‖ * ‖taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2‖ := by
        rw [norm_one, norm_mul, norm_ofNat, norm_pow]
    _ < 1 + 8 / q ^ 2 + 4 * (3 * q ^ 2 + 8 * q + 4) / (q ^ 4 * (1 + q) ^ 2) := by
        linarith [show 2 * (4 / q ^ 2) = 8 / q ^ 2 by ring]

/-- **Theorem 4.4.** -/
theorem qStarlike_norm_taylorSeqSymmToeplitzDet_one_three_le {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqSymmToeplitzDet f 1 3‖ ≤
      1 + 8 / q ^ 2 + 4 * (3 * q ^ 2 + 8 * q + 4) / (q ^ 4 * (1 + q) ^ 2) :=
  (qStarlike_norm_taylorSeqSymmToeplitzDet_one_three_lt hq hf).le

/-- **Non-attainment of Theorem 4.4 on $S_q^*$.** -/
theorem not_exists_isQStarlike_norm_toeplitz_one_three_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧
      ‖taylorSeqSymmToeplitzDet f 1 3‖ =
        1 + 8 / q ^ 2 + 4 * (3 * q ^ 2 + 8 * q + 4) / (q ^ 4 * (1 + q) ^ 2) := by
  rintro ⟨f, hf, heq⟩; exact (qStarlike_norm_taylorSeqSymmToeplitzDet_one_three_lt hq hf).ne heq

/-- **Sharper $a_2 = 0$ bound for $T_2^{(3)}$ on $S_q^*$.** When `taylorCoeffZero f 2 = 0`,
`T₂⁽³⁾(f) = 2 * a₄ * a₃²`, yielding `‖T₂⁽³⁾(f)‖ < 16 / (q ^ 3 * (1 + q) ^ 2 * (1 + q + q ^ 2))`.
-/
theorem qStarlike_norm_toeplitz_two_three_sharp_of_coeff_two_eq_zero {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsQStarlike q f)
    (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSeqSymmToeplitzDet f 2 3‖ < 16 / (q ^ 3 * (1 + q) ^ 2 * (1 + q + q ^ 2)) := by
  let ω := zetaSchwarzMap (q : ℂ) 0 f
  have hω : IsSchwarzMap ω :=
    hf.isZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap (norm_ofReal_q_lt_one'' hq).le
  have hb₁ : taylorCoeffZero ω 1 = 0 := by
    have h := qStarlike_taylorCoeffZero_two_eq hq hf
    change taylorCoeffZero f 2 = 2 * taylorCoeffZero ω 1 / (q : ℂ) at h
    rw [ha₂] at h
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (q_ne_zero_c'' hq)))
      |>.resolve_left (by norm_num)
  have hb₂_lt : ‖taylorCoeffZero ω 2‖ < 1 := by
    have h2 := hf.norm_zetaSchwarzMap_coeff_two_lt hq
    change ‖taylorCoeffZero ω 2‖ < 1 - ‖taylorCoeffZero ω 1‖ ^ 2 at h2
    rw [hb₁, norm_zero, zero_pow two_ne_zero, sub_zero] at h2
    exact h2
  have hb₃_le : ‖taylorCoeffZero ω 3‖ ≤ 1 := by
    have hD : ProkhorovSzynalD1 (1 / 2) (-1) :=
      prokhorovSzynalD1_iff.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
    have hps := hω.norm_prokhorovSzynal_le_abs hD
    rw [← taylorCoeffZero_one, ← taylorCoeffZero_two', ← taylorCoeffZero_three'] at hps
    change ‖taylorCoeffZero ω 3 + ((1 / 2 : ℝ) : ℂ) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
      ((-1 : ℝ) : ℂ) * taylorCoeffZero ω 1 ^ 3‖ ≤ |(-1 : ℝ)| at hps
    rw [hb₁] at hps
    norm_num at hps
    exact hps
  have ha₃_eq : taylorCoeffZero f 3 =
      ((2 / (q * (1 + q)) : ℝ) : ℂ) * taylorCoeffZero ω 2 := by
    rw [qStarlike_taylorCoeffZero_three_eq hq hf, hb₁]; push_cast
    field_simp [q_ne_zero_c'' hq, one_add_q_ne_zero_c'' hq]; ring
  have ha₄_eq : taylorCoeffZero f 4 =
      ((2 / (q * (1 + q + q ^ 2)) : ℝ) : ℂ) * taylorCoeffZero ω 3 := by
    rw [qStarlike_taylorCoeffZero_four_eq hq hf, hb₁]; push_cast
    field_simp [q_ne_zero_c'' hq, one_add_q_ne_zero_c'' hq, one_add_q_sq_ne_zero_c'' hq]; ring
  have h1q : 0 < 1 + q := by linarith [hq.1]
  have hq3 : 0 < 1 + q + q ^ 2 := by nlinarith [hq.1]
  have ha₃_lt : ‖taylorCoeffZero f 3‖ < 2 / (q * (1 + q)) := by
    have hpos : 0 < 2 / (q * (1 + q)) := div_pos two_pos (mul_pos hq.1 h1q)
    rw [ha₃_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hb₂_lt hpos
  have ha₄_le : ‖taylorCoeffZero f 4‖ ≤ 2 / (q * (1 + q + q ^ 2)) := by
    have hpos : 0 < 2 / (q * (1 + q + q ^ 2)) := div_pos two_pos (mul_pos hq.1 hq3)
    rw [ha₄_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb₃_le hpos.le
  rw [taylorSeqSymmToeplitzDet_two_three, ha₂]
  simp only [zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    add_zero]
  rw [show -taylorCoeffZero f 4 * -(2 * taylorCoeffZero f 3 ^ 2) =
      2 * taylorCoeffZero f 4 * taylorCoeffZero f 3 ^ 2 by ring,
    norm_mul, norm_mul, norm_ofNat, norm_pow]
  have hsq : ‖taylorCoeffZero f 3‖ ^ 2 < 4 / (q ^ 2 * (1 + q) ^ 2) := by
    have h := pow_lt_pow_left₀ ha₃_lt (norm_nonneg _) two_ne_zero
    linarith [show (2 / (q * (1 + q))) ^ 2 = 4 / (q ^ 2 * (1 + q) ^ 2) by
      rw [div_pow, mul_pow]; ring]
  have hpr : 2 * ‖taylorCoeffZero f 4‖ * ‖taylorCoeffZero f 3‖ ^ 2 <
      2 * (2 / (q * (1 + q + q ^ 2))) * (4 / (q ^ 2 * (1 + q) ^ 2)) := by
    have h4p : 0 < 2 * (2 / (q * (1 + q + q ^ 2))) := by positivity [hq.1]
    have h1 : 2 * ‖taylorCoeffZero f 4‖ * ‖taylorCoeffZero f 3‖ ^ 2 ≤
        2 * (2 / (q * (1 + q + q ^ 2))) * ‖taylorCoeffZero f 3‖ ^ 2 := by
      gcongr
    have h2 : 2 * (2 / (q * (1 + q + q ^ 2))) * ‖taylorCoeffZero f 3‖ ^ 2 <
        2 * (2 / (q * (1 + q + q ^ 2))) * (4 / (q ^ 2 * (1 + q) ^ 2)) :=
      mul_lt_mul_of_pos_left hsq h4p
    linarith
  have hid : 2 * (2 / (q * (1 + q + q ^ 2))) * (4 / (q ^ 2 * (1 + q) ^ 2)) =
      16 / (q ^ 3 * (1 + q) ^ 2 * (1 + q + q ^ 2)) := by
    field_simp [hq.1.ne', h1q.ne', hq3.ne']; ring
  linarith

/-- **Theorem 4.5 (`\label{T2}`, $a_2 = 0$ case, strict inequality).** Every `f ∈ IsQStarlike q`
(`q ∈ Set.Ioo 0 1`) with `taylorCoeffZero f 2 = 0` satisfies
`‖taylorSeqSymmToeplitzDet f 2 3‖ < 8 * (4 + 4*q + 3*q^2 + 2*q^3 + q^4) *`
`(4 + 4*q + 4*q^2 + 3*q^3 + 2*q^4 + q^5) / (q^7 * (1 + q)^3 * (1 + q + q^2))`. -/
theorem qStarlike_norm_toeplitz_two_three_lt_of_coeff_two_eq_zero {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsQStarlike q f)
    (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSeqSymmToeplitzDet f 2 3‖ <
      8 * (4 + 4 * q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4) *
        (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) /
          (q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2)) := by
  have ha₂_lt := qStarlike_norm_taylorCoeffZero_two_lt hq hf
  have ha₃_lt := qStarlike_norm_taylorCoeffZero_three_lt hq hf
  have ha₄_lt := qStarlike_norm_taylorCoeffZero_four_lt hq hf
  have hH := qStarlike_norm_taylorSeqHankelDet_two_two_lt_of_coeff_two_eq_zero hq hf ha₂
  have h1q : 0 < 1 + q := by linarith [hq.1]
  have hq3 : 0 < 1 + q + q ^ 2 := by nlinarith [hq.1]
  have hsq2 : ‖taylorCoeffZero f 2‖ ^ 2 < 4 / q ^ 2 := by
    have h := pow_lt_pow_left₀ ha₂_lt (norm_nonneg _) two_ne_zero
    linarith [show (2 / q) ^ 2 = 4 / q ^ 2 by ring]
  have hsq3 : ‖taylorCoeffZero f 3‖ ^ 2 < 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) := by
    have h := pow_lt_pow_left₀ ha₃_lt (norm_nonneg _) two_ne_zero
    linarith [show ((4 + 2 * q) / (q ^ 2 * (1 + q))) ^ 2 =
      4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) by rw [div_pow, mul_pow]; ring]
  have hfac1 : ‖taylorCoeffZero f 2 - taylorCoeffZero f 4‖ <
      2 * (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) /
        (q ^ 3 * (1 + q + q ^ 2) * (1 + q)) := by
    have hid1 : 2 / q + 2 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 3 * (1 + q + q ^ 2) * (1 + q)) =
        2 * (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) /
          (q ^ 3 * (1 + q + q ^ 2) * (1 + q)) := by
      field_simp [hq.1.ne', h1q.ne', hq3.ne']; ring
    have h := (norm_sub_le _ _).trans_lt (add_lt_add ha₂_lt ha₄_lt)
    linarith
  have hfac2 : ‖taylorCoeffZero f 2 ^ 2 - 2 * taylorCoeffZero f 3 ^ 2 +
      taylorCoeffZero f 2 * taylorCoeffZero f 4‖ <
      4 * (4 + 4 * q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4) / (q ^ 4 * (1 + q) ^ 2) := by
    have hid2 : 4 / q ^ 2 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) + 4 / (q ^ 2 * (1 + q) ^ 2) =
        4 * (4 + 4 * q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4) / (q ^ 4 * (1 + q) ^ 2) := by
      field_simp [hq.1.ne', h1q.ne']; ring
    have hsplit : taylorCoeffZero f 2 ^ 2 - 2 * taylorCoeffZero f 3 ^ 2 +
        taylorCoeffZero f 2 * taylorCoeffZero f 4 =
        taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2 + taylorSeqHankelDet f 2 2 := by
      rw [taylorSeqHankelDet_two_two]; ring
    have htri : ‖taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2 + taylorSeqHankelDet f 2 2‖ ≤
        ‖taylorCoeffZero f 2‖ ^ 2 + ‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorSeqHankelDet f 2 2‖ := by
      calc
        ‖taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2 + taylorSeqHankelDet f 2 2‖
            ≤ ‖taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2‖ +
                ‖taylorSeqHankelDet f 2 2‖ := norm_add_le _ _
        _ ≤ ‖taylorCoeffZero f 2 ^ 2‖ + ‖taylorCoeffZero f 3 ^ 2‖ +
              ‖taylorSeqHankelDet f 2 2‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖taylorCoeffZero f 2‖ ^ 2 + ‖taylorCoeffZero f 3‖ ^ 2 +
              ‖taylorSeqHankelDet f 2 2‖ := by rw [norm_pow, norm_pow]
    rw [hsplit]
    linarith
  have hprod := mul_lt_mul'' hfac1 hfac2 (norm_nonneg _) (norm_nonneg _)
  have hid3 :
      (2 * (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) /
          (q ^ 3 * (1 + q + q ^ 2) * (1 + q))) *
        (4 * (4 + 4 * q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4) / (q ^ 4 * (1 + q) ^ 2)) =
      8 * (4 + 4 * q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4) *
        (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) /
          (q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2)) := by
    field_simp [hq.1.ne', h1q.ne', hq3.ne']; ring
  rw [taylorSeqSymmToeplitzDet_two_three, norm_mul]
  linarith

/-- **Theorem 4.5 (`\label{T2}`, $a_2 \ne 0$ and general $S_q^*$ bound, strict inequality).** Every
`f ∈ IsQStarlike q` (`q ∈ Set.Ioo 0 1`) satisfies
`‖taylorSeqSymmToeplitzDet f 2 3‖ < 8 * (4 + 4*q + 4*q^2 + 3*q^3 + 2*q^4 + q^5) *`
`(4 + 8*q + 12*q^2 + 9*q^3 + 5*q^4 + 3*q^5 + q^6) / (q^7 * (1 + q)^3 * (1 + q + q^2)^2)`. -/
theorem qStarlike_norm_toeplitz_two_three_lt_of_coeff_two_ne_zero {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqSymmToeplitzDet f 2 3‖ <
      8 * (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) *
        (4 + 8 * q + 12 * q ^ 2 + 9 * q ^ 3 + 5 * q ^ 4 + 3 * q ^ 5 + q ^ 6) /
          (q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2) ^ 2) := by
  have ha₂_lt := qStarlike_norm_taylorCoeffZero_two_lt hq hf
  have ha₃_lt := qStarlike_norm_taylorCoeffZero_three_lt hq hf
  have ha₄_lt := qStarlike_norm_taylorCoeffZero_four_lt hq hf
  have hH := qStarlike_norm_taylorSeqHankelDet_two_two_lt hq hf
  have h1q : 0 < 1 + q := by linarith [hq.1]
  have hq3 : 0 < 1 + q + q ^ 2 := by nlinarith [hq.1]
  have hsq2 : ‖taylorCoeffZero f 2‖ ^ 2 < 4 / q ^ 2 := by
    have h := pow_lt_pow_left₀ ha₂_lt (norm_nonneg _) two_ne_zero
    linarith [show (2 / q) ^ 2 = 4 / q ^ 2 by ring]
  have hsq3 : ‖taylorCoeffZero f 3‖ ^ 2 < 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) := by
    have h := pow_lt_pow_left₀ ha₃_lt (norm_nonneg _) two_ne_zero
    linarith [show ((4 + 2 * q) / (q ^ 2 * (1 + q))) ^ 2 =
      4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) by rw [div_pow, mul_pow]; ring]
  have hfac1 : ‖taylorCoeffZero f 2 - taylorCoeffZero f 4‖ <
      2 * (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) /
        (q ^ 3 * (1 + q + q ^ 2) * (1 + q)) := by
    have hid1 : 2 / q + 2 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 3 * (1 + q + q ^ 2) * (1 + q)) =
        2 * (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) /
          (q ^ 3 * (1 + q + q ^ 2) * (1 + q)) := by
      field_simp [hq.1.ne', h1q.ne', hq3.ne']; ring
    have h := (norm_sub_le _ _).trans_lt (add_lt_add ha₂_lt ha₄_lt)
    linarith
  have hfac2 : ‖taylorCoeffZero f 2 ^ 2 - 2 * taylorCoeffZero f 3 ^ 2 +
      taylorCoeffZero f 2 * taylorCoeffZero f 4‖ <
      4 * (4 + 8 * q + 12 * q ^ 2 + 9 * q ^ 3 + 5 * q ^ 4 + 3 * q ^ 5 + q ^ 6) /
        (q ^ 4 * (1 + q) ^ 2 * (1 + q + q ^ 2)) := by
    have hid2 : 4 / q ^ 2 + 4 * (2 + q) ^ 2 / (q ^ 4 * (1 + q) ^ 2) +
          4 * (2 + q) / (q ^ 2 * (1 + q) ^ 2 * (1 + q + q ^ 2)) =
        4 * (4 + 8 * q + 12 * q ^ 2 + 9 * q ^ 3 + 5 * q ^ 4 + 3 * q ^ 5 + q ^ 6) /
          (q ^ 4 * (1 + q) ^ 2 * (1 + q + q ^ 2)) := by
      field_simp [hq.1.ne', h1q.ne', hq3.ne']; ring
    have hsplit : taylorCoeffZero f 2 ^ 2 - 2 * taylorCoeffZero f 3 ^ 2 +
        taylorCoeffZero f 2 * taylorCoeffZero f 4 =
        taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2 + taylorSeqHankelDet f 2 2 := by
      rw [taylorSeqHankelDet_two_two]; ring
    have htri : ‖taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2 + taylorSeqHankelDet f 2 2‖ ≤
        ‖taylorCoeffZero f 2‖ ^ 2 + ‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorSeqHankelDet f 2 2‖ := by
      calc
        ‖taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2 + taylorSeqHankelDet f 2 2‖
            ≤ ‖taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2‖ +
                ‖taylorSeqHankelDet f 2 2‖ := norm_add_le _ _
        _ ≤ ‖taylorCoeffZero f 2 ^ 2‖ + ‖taylorCoeffZero f 3 ^ 2‖ +
              ‖taylorSeqHankelDet f 2 2‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖taylorCoeffZero f 2‖ ^ 2 + ‖taylorCoeffZero f 3‖ ^ 2 +
              ‖taylorSeqHankelDet f 2 2‖ := by rw [norm_pow, norm_pow]
    rw [hsplit]
    linarith
  have hprod := mul_lt_mul'' hfac1 hfac2 (norm_nonneg _) (norm_nonneg _)
  have hid3 :
      (2 * (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) /
          (q ^ 3 * (1 + q + q ^ 2) * (1 + q))) *
        (4 * (4 + 8 * q + 12 * q ^ 2 + 9 * q ^ 3 + 5 * q ^ 4 + 3 * q ^ 5 + q ^ 6) /
          (q ^ 4 * (1 + q) ^ 2 * (1 + q + q ^ 2))) =
      8 * (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) *
        (4 + 8 * q + 12 * q ^ 2 + 9 * q ^ 3 + 5 * q ^ 4 + 3 * q ^ 5 + q ^ 6) /
          (q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2) ^ 2) := by
    field_simp [hq.1.ne', h1q.ne', hq3.ne']; ring
  rw [taylorSeqSymmToeplitzDet_two_three, norm_mul]
  linarith

/-- **Theorem 4.5 (`\label{T2}`, $a_2 = 0$ case).** -/
theorem qStarlike_norm_toeplitz_two_three_le_of_coeff_two_eq_zero {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsQStarlike q f)
    (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSeqSymmToeplitzDet f 2 3‖ ≤
      8 * (4 + 4 * q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4) *
        (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) /
          (q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2)) :=
  (qStarlike_norm_toeplitz_two_three_lt_of_coeff_two_eq_zero hq hf ha₂).le

/-- **Theorem 4.5 (`\label{T2}`, $a_2 \ne 0$ and general $S_q^*$ bound).** -/
theorem qStarlike_norm_toeplitz_two_three_le_of_coeff_two_ne_zero {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorSeqSymmToeplitzDet f 2 3‖ ≤
      8 * (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) *
        (4 + 8 * q + 12 * q ^ 2 + 9 * q ^ 3 + 5 * q ^ 4 + 3 * q ^ 5 + q ^ 6) /
          (q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2) ^ 2) :=
  (qStarlike_norm_toeplitz_two_three_lt_of_coeff_two_ne_zero hq hf).le

/-- **Non-attainment of Theorem 4.5 on $S_q^*$.** Neither the $a_2 = 0$ bound nor the general
$a_2 \ne 0$ bound for `‖taylorSeqSymmToeplitzDet f 2 3‖` is attained in `IsQStarlike q`. -/
theorem not_exists_isQStarlike_norm_toeplitz_two_three_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧ taylorCoeffZero f 2 = 0 ∧
      ‖taylorSeqSymmToeplitzDet f 2 3‖ =
        8 * (4 + 4 * q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4) *
          (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) /
            (q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2))) ∧
    (¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧
      ‖taylorSeqSymmToeplitzDet f 2 3‖ =
        8 * (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) *
          (4 + 8 * q + 12 * q ^ 2 + 9 * q ^ 3 + 5 * q ^ 4 + 3 * q ^ 5 + q ^ 6) /
            (q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2) ^ 2)) :=
  ⟨by rintro ⟨f, hf, ha₂, heq⟩
      exact (qStarlike_norm_toeplitz_two_three_lt_of_coeff_two_eq_zero hq hf ha₂).ne heq,
   by rintro ⟨f, hf, heq⟩
      exact (qStarlike_norm_toeplitz_two_three_lt_of_coeff_two_ne_zero hq hf).ne heq⟩

/-- **Remark 9 ($q \to 1^-$ limits for $T_1^{(3)}$ and $T_2^{(3)}$).** As `q → 1⁻`, the
$T_1^{(3)}$ bound converges to `24` and both branches of the $T_2^{(3)}$ bound converge to `84`.
-/
theorem tendsto_qStarlike_toeplitz_three_bounds_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ 1 + 8 / q ^ 2 + 4 * (3 * q ^ 2 + 8 * q + 4) / (q ^ 4 * (1 + q) ^ 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (24 : ℝ)) ∧
    Tendsto (fun q : ℝ ↦ 8 * (4 + 4 * q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4) *
        (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) /
          (q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2)))
      (𝓝[<] (1 : ℝ)) (𝓝 (84 : ℝ)) ∧
    Tendsto (fun q : ℝ ↦ 8 * (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) *
        (4 + 8 * q + 12 * q ^ 2 + 9 * q ^ 3 + 5 * q ^ 4 + 3 * q ^ 5 + q ^ 6) /
          (q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2) ^ 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (84 : ℝ)) := by
  have h1 : ContinuousAt (fun q : ℝ ↦ 1 + 8 / q ^ 2 +
      4 * (3 * q ^ 2 + 8 * q + 4) / (q ^ 4 * (1 + q) ^ 2)) 1 :=
    (continuousAt_const.add (continuousAt_const.div (continuousAt_id.pow 2) (by norm_num))).add
      ((continuousAt_const.mul (((continuousAt_const.mul (continuousAt_id.pow 2)).add
        (continuousAt_const.mul continuousAt_id)).add continuousAt_const)).div
        ((continuousAt_id.pow 4).mul ((continuousAt_const.add continuousAt_id).pow 2))
        (by norm_num))
  have h2 : ContinuousAt (fun q : ℝ ↦ 8 * (4 + 4 * q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4) *
      (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) /
        (q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2))) 1 := by
    have hp1 : ContinuousAt (fun q : ℝ ↦ 4 + 4 * q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4) 1 := by
      fun_prop
    have hp2 : ContinuousAt (fun q : ℝ ↦ 4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) 1 :=
      by fun_prop
    have hd : ContinuousAt (fun q : ℝ ↦ q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2)) 1 := by fun_prop
    exact ((continuousAt_const.mul hp1).mul hp2).div hd (by norm_num)
  have h3 : ContinuousAt (fun q : ℝ ↦ 8 * (4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) *
      (4 + 8 * q + 12 * q ^ 2 + 9 * q ^ 3 + 5 * q ^ 4 + 3 * q ^ 5 + q ^ 6) /
        (q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2) ^ 2)) 1 := by
    have hp1 : ContinuousAt (fun q : ℝ ↦ 4 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5) 1 :=
      by fun_prop
    have hp2 : ContinuousAt
        (fun q : ℝ ↦ 4 + 8 * q + 12 * q ^ 2 + 9 * q ^ 3 + 5 * q ^ 4 + 3 * q ^ 5 + q ^ 6) 1 := by
      fun_prop
    have hd : ContinuousAt (fun q : ℝ ↦ q ^ 7 * (1 + q) ^ 3 * (1 + q + q ^ 2) ^ 2) 1 := by fun_prop
    exact ((continuousAt_const.mul hp1).mul hp2).div hd (by norm_num)
  exact ⟨by convert h1.tendsto.mono_left nhdsWithin_le_nhds; norm_num,
    by convert h2.tendsto.mono_left nhdsWithin_le_nhds; norm_num,
    by convert h3.tendsto.mono_left nhdsWithin_le_nhds; norm_num⟩

/-- **Non-degenerate intended-domain witness check for Section 4.** For every `q ∈ Set.Ioo 0 1`,
`qKoebeFun q` is a genuine non-identity `q`-starlike function with
`taylorCoeffZero (qKoebeFun q) 2 ≠ 0`, and `qOddStarlikeFun q` is a genuine non-identity
`q`-starlike function with `taylorCoeffZero (qOddStarlikeFun q) 2 = 0` and
`taylorCoeffZero (qOddStarlikeFun q) 3 ≠ 0`. -/
theorem exists_qStarlike_hankel_toeplitz_witnesses {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (IsQStarlike q (qKoebeFun q) ∧ taylorCoeffZero (qKoebeFun q) 2 ≠ 0) ∧
    (IsQStarlike q (qOddStarlikeFun q) ∧ taylorCoeffZero (qOddStarlikeFun q) 2 = 0 ∧
      taylorCoeffZero (qOddStarlikeFun q) 3 ≠ 0) :=
  ⟨⟨isQStarlike_qKoebeFun hq, taylorCoeffZero_qKoebeFun_two_ne_zero hq⟩,
   ⟨isQStarlike_qOddStarlikeFun hq, taylorCoeffZero_qOddStarlikeFun_two hq,
    taylorCoeffZero_qOddStarlikeFun_three_ne_zero hq⟩⟩

end ToeplitzDeterminants

end Papers.arxiv_2508_03223
