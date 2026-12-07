module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen Oussi, "New type degenerate Simsek
   numbers and related aspects", arXiv:2508.11720 (v2), https://arxiv.org/abs/2508.11720v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2508_11720.Numbers

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# New Type Degenerate Simsek Numbers: Explicit Tables, Parameter Curves, and Sign Discrepancy

This module formalizes Subsection 2.1 (Tables 1--3 and Figures 1--2) of Lahcen Oussi,
*"New type degenerate Simsek numbers and related aspects"* (`arXiv:2508.11720v2`), over
arbitrary commutative $\mathbb{Q}$-algebras $R$, $\mathbb{Q}$, and $\mathbb{Q}[X]$.

## Main declarations

- `degSimsek_two_right`, `degSimsek_three_right`, `degSimsek_four_right`,
  `degSimsek_five_right`, `degSimsek_three_left_five_right`, `degSimsek_three_left_six_right`:
  closed-form polynomial/exponential evaluations of $y_{1, \alpha}^*(n, k; \lambda)$ for
  columns $k = 2, 3, 4, 5$ and row $n = 3$ at $k = 5, 6$ over any commutative
  $\mathbb{Q}$-algebra $R$.
- `unsignedDegSimsek`, `unsignedDegSimsek_def`, `unsignedDegSimsek_eq_degSimsek_neg`:
  unsigned-Stirling variant $\widetilde{y}_{1, \alpha}^*(n, k; \lambda)$ and its exact
  sign-inversion identity $\widetilde{y}_{1, \alpha}^*(n, k; \lambda) =
  y_{1, -\alpha}^*(n, k; \lambda)$.
- `reportedTable1`, `reportedTable2`, `reportedTable3`, `repairedTable1`, `repairedTable2`,
  `repairedTable3`, `reportedTable1_eq_degSimsek_neg`, `reportedTable2_eq_degSimsek_neg`,
  `reportedTable3_eq_degSimsek_neg`, `degSimsek_table1_entry`, `degSimsek_table2_entry`,
  `degSimsek_table3_entry`, `not_forall_reportedTable1_eq_degSimsek`,
  `not_forall_reportedTable2_eq_degSimsek`, `not_forall_reportedTable3_eq_degSimsek`:
  complete 25-entry formalization ($0 \le n, k \le 4$) of Tables 1--3, exact repaired formulas
  for $y_{1, \alpha}^*(n, k; 1)$, $y_{1, 1}^*(n, k; \lambda)$, and $y_{1, 1}^*(n, k; 1)$, and
  explicit counterexamples refuting the reported tables for $+\alpha$.
- `degSimsek_three_right_alpha_one`, `degSimsek_three_right_alpha_two`,
  `degSimsek_three_right_lambda_one`, `degSimsek_three_right_lambda_two`,
  `degSimsek_three_right_half`, `degSimsek_three_right_three`,
  `degSimsek_three_left_eq`, `unsignedDegSimsek_three_left_eq`,
  `fig1Values`, `fig1UnsignedValues`, `fig1_panel_curves_eq`,
  `fig2Values`, `fig2UnsignedValues`, `fig2_panel_curves_eq`,
  `fig1b_sign_discrepancy`, `fig2b_sign_discrepancy`:
  exact parameter-curve formulas and 7-point evaluations ($0 \le n \le 6$ at $k = 3$ and
  $0 \le k \le 6$ at $n = 3$) for Figures 1--2, together with sign-discrepancy witnesses.
- `exists_degSimsek_tables_witness`: non-vacuity and separation witness on $\mathbb{Q}$ and
  $\mathbb{Q}[X]$.

## Source correspondence

- `arXiv:2508.11720v2`, Subsection 2.1:
  - Table 1 (`\label{tab:alphafree_lambda1}`, $y_{1, \alpha}^*(n, k; 1)$ for $0 \le n, k \le 4$):
    `reportedTable1`, `repairedTable1`, `reportedTable1_eq_degSimsek_neg`,
    `degSimsek_table1_entry`, `not_forall_reportedTable1_eq_degSimsek`.
  - Table 2 (`\label{tab:alpha1_lambdafree}`, $y_{1, 1}^*(n, k; \lambda)$ for $0 \le n, k \le 4$):
    `reportedTable2`, `repairedTable2`, `reportedTable2_eq_degSimsek_neg`,
    `degSimsek_table2_entry`, `not_forall_reportedTable2_eq_degSimsek`.
  - Table 3 (`\label{tab:alpha1_lambda1}`, $y_{1, 1}^*(n, k; 1)$ for $0 \le n, k \le 4$):
    `reportedTable3`, `repairedTable3`, `reportedTable3_eq_degSimsek_neg`,
    `degSimsek_table3_entry`, `not_forall_reportedTable3_eq_degSimsek`.
  - Figure 1 (`4comparison_panel_k3.png`, $k = 3$ and $0 \le n \le 6$):
    `degSimsek_three_right`, `degSimsek_three_right_alpha_one`,
    `degSimsek_three_right_alpha_two`, `degSimsek_three_right_lambda_one`,
    `degSimsek_three_right_lambda_two`, `fig1Values`, `fig1UnsignedValues`,
    `fig1_panel_curves_eq`, `fig1b_sign_discrepancy`.
  - Figure 2 (`4comparison_panel_n3.png`, $n = 3$ and $0 \le k \le 6$):
    `degSimsek_three_left_five_right`, `degSimsek_three_left_six_right`,
    `degSimsek_three_left_eq`, `unsignedDegSimsek_three_left_eq`,
    `fig2Values`, `fig2UnsignedValues`, `fig2_panel_curves_eq`, `fig2b_sign_discrepancy`.

## Formalization Notes

- In `arXiv:2508.11720v2` (Subsection 2.1, Tables 1--3 and Figures 1--2), the numerical tables
  and plots evaluate the unsigned-Stirling sum `unsignedDegSimsek` (using $|s(k, l)|$ in place
  of the signed Stirling numbers of the first kind $s(k, l) = (-1)^{k - l} |s(k, l)|$), which
  agrees with `degSimsek n k (-α) lam` rather than `degSimsek n k α lam`
  (`unsignedDegSimsek_eq_degSimsek_neg`). This is refuted for Tables 1--3 at
  $(n, k, \alpha, \lambda) = (0, 2, 1, 1)$ (reported $3 \neq 1$) and causes sign discrepancies
  in the comparative plots, such as $y_{1, 3}^*(1, 3; 1) = -1 < 0$ (plotted as $11$),
  $y_{1, 3}^*(3, 3; 1) = -3 < 0$ (plotted as $27$), $y_{1, 1}^*(3, 5; 1) = -13 / 60 < 0$
  (plotted as $909 / 20$), and $y_{1, 2}^*(3, 6; 1) = -17 / 5 < 0$ (plotted as $5159 / 15$).
-/

@[expose] public section

namespace Papers.arxiv_2508_11720

open Finset Polynomial

/-! ### 1. Closed-form column and row evaluations -/

section ClosedForms

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma sum_choose_mul_pow_eq (n : ℕ) (c : R) :
    ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * c ^ l = (c + 1) ^ n := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [one_pow, mul_one, mul_comm]

omit [Algebra ℚ R] in
private lemma sum_choose_mul_const_pow (n : ℕ) (a c : R) :
    ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * (a * c ^ l) = a * (c + 1) ^ n := by
  calc
    ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * (a * c ^ l)
      = a * ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * c ^ l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
    _ = a * (c + 1) ^ n := by rw [sum_choose_mul_pow_eq]

omit [Algebra ℚ R] in
private lemma sum_choose_mul_const (n : ℕ) (a : R) :
    ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * a = a * (2 : R) ^ n := by
  have h := sum_choose_mul_const_pow n a (1 : R)
  norm_num at h
  exact h

omit [Algebra ℚ R] in
private lemma sum_choose_mul_const_ite_zero (n : ℕ) (a : R) :
    ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R) * (a * (if l = 0 then (1 : R) else 0)) = a := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro l _ hl0
    simp [hl0]
  · simp

private lemma algebraMap_rat_mul (p q : ℚ) :
    algebraMap ℚ R p * algebraMap ℚ R q = algebraMap ℚ R (p * q) :=
  (map_mul (algebraMap ℚ R) p q).symm

omit [Algebra ℚ R] in
private lemma factor_rec_step (a b u v w z : R) :
    a * (u * (b * v) + w * (b * z)) = (a * b) * (u * v + w * z) := by
  ring

/-- Closed-form evaluation of `degSimsek` at $k = 2$:
$y_{1, \alpha}^*(n, 2; \lambda) = \frac{1}{2} \bigl(\lambda^2 2^n + (2 - \alpha)\lambda
+ (1 - \alpha)\delta_{n, 0}\bigr)$. -/
theorem degSimsek_two_right (n : ℕ) (α lam : R) :
    degSimsek n 2 α lam =
      algebraMap ℚ R (1 / 2) *
        (lam ^ 2 * (2 : R) ^ n + (2 - α) * lam +
          (1 - α) * (if n = 0 then 1 else 0)) := by
  rw [degSimsek_succ_right n 1 α lam]
  have hsum :
      ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * degSimsek l 1 α lam =
        1 + lam * (2 : R) ^ n := by
    have h1 : ∀ l, (n.choose l : R) * degSimsek l 1 α lam =
        (n.choose l : R) * (1 * (if l = 0 then (1 : R) else 0)) +
          (n.choose l : R) * lam := fun l ↦ by
      rw [degSimsek_one_right]; ring
    simp_rw [h1, Finset.sum_add_distrib, sum_choose_mul_const_ite_zero, sum_choose_mul_const]
  rw [hsum, degSimsek_one_right]
  norm_num
  split_ifs <;> ring

/-- Closed-form evaluation of `degSimsek` at $k = 3$:
$y_{1, \alpha}^*(n, 3; \lambda) = \frac{1}{6} \bigl(\lambda^3 3^n
+ 3(1 - \alpha)\lambda^2 2^n + (2\alpha^2 - 6\alpha + 3)\lambda
+ (1 - \alpha)(1 - 2\alpha)\delta_{n, 0}\bigr)$. -/
theorem degSimsek_three_right (n : ℕ) (α lam : R) :
    degSimsek n 3 α lam =
      algebraMap ℚ R (1 / 6) *
        (lam ^ 3 * (3 : R) ^ n + 3 * (1 - α) * lam ^ 2 * (2 : R) ^ n +
          (2 * α ^ 2 - 6 * α + 3) * lam +
          (1 - α) * (1 - 2 * α) * (if n = 0 then 1 else 0)) := by
  rw [degSimsek_succ_right n 2 α lam]
  have hsum :
      ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * degSimsek l 2 α lam =
        algebraMap ℚ R (1 / 2) *
          (lam ^ 2 * (3 : R) ^ n + (2 - α) * lam * (2 : R) ^ n + (1 - α)) := by
    have h2 : ∀ l, (n.choose l : R) * degSimsek l 2 α lam =
        algebraMap ℚ R (1 / 2) *
          ((n.choose l : R) * (lam ^ 2 * (2 : R) ^ l) +
            (n.choose l : R) * ((2 - α) * lam) +
            (n.choose l : R) * ((1 - α) * (if l = 0 then (1 : R) else 0))) := fun l ↦ by
      rw [degSimsek_two_right]; ring
    simp_rw [h2, ← Finset.mul_sum, Finset.sum_add_distrib, sum_choose_mul_const_pow,
      sum_choose_mul_const, sum_choose_mul_const_ite_zero]
    norm_num
  rw [hsum, degSimsek_two_right, factor_rec_step]
  have hq : algebraMap ℚ R ((2 + 1 : ℕ) : ℚ)⁻¹ * algebraMap ℚ R (1 / 2) =
      algebraMap ℚ R (1 / 6) := by
    rw [algebraMap_rat_mul]; norm_num
  rw [hq]
  ring

/-- Closed-form evaluation of `degSimsek` at $k = 4$:
$y_{1, \alpha}^*(n, 4; \lambda) = \frac{1}{24} \bigl(\lambda^4 4^n
+ 2(2 - 3\alpha)\lambda^3 3^n + (11\alpha^2 - 18\alpha + 6)\lambda^2 2^n
+ (-6\alpha^3 + 22\alpha^2 - 18\alpha + 4)\lambda
+ (1 - \alpha)(1 - 2\alpha)(1 - 3\alpha)\delta_{n, 0}\bigr)$. -/
theorem degSimsek_four_right (n : ℕ) (α lam : R) :
    degSimsek n 4 α lam =
      algebraMap ℚ R (1 / 24) *
        (lam ^ 4 * (4 : R) ^ n + 2 * (2 - 3 * α) * lam ^ 3 * (3 : R) ^ n +
          (11 * α ^ 2 - 18 * α + 6) * lam ^ 2 * (2 : R) ^ n +
          (-6 * α ^ 3 + 22 * α ^ 2 - 18 * α + 4) * lam +
          (1 - α) * (1 - 2 * α) * (1 - 3 * α) * (if n = 0 then 1 else 0)) := by
  rw [degSimsek_succ_right n 3 α lam]
  have hsum :
      ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * degSimsek l 3 α lam =
        algebraMap ℚ R (1 / 6) *
          (lam ^ 3 * (4 : R) ^ n + 3 * (1 - α) * lam ^ 2 * (3 : R) ^ n +
            (2 * α ^ 2 - 6 * α + 3) * lam * (2 : R) ^ n +
            (1 - α) * (1 - 2 * α)) := by
    have h3 : ∀ l, (n.choose l : R) * degSimsek l 3 α lam =
        algebraMap ℚ R (1 / 6) *
          ((n.choose l : R) * (lam ^ 3 * (3 : R) ^ l) +
            (n.choose l : R) * (3 * (1 - α) * lam ^ 2 * (2 : R) ^ l) +
            (n.choose l : R) * ((2 * α ^ 2 - 6 * α + 3) * lam) +
            (n.choose l : R) * ((1 - α) * (1 - 2 * α) *
              (if l = 0 then (1 : R) else 0))) := fun l ↦ by
      rw [degSimsek_three_right]; ring
    simp_rw [h3, ← Finset.mul_sum, Finset.sum_add_distrib, sum_choose_mul_const_pow,
      sum_choose_mul_const, sum_choose_mul_const_ite_zero]
    norm_num
  rw [hsum, degSimsek_three_right, factor_rec_step]
  have hq : algebraMap ℚ R ((3 + 1 : ℕ) : ℚ)⁻¹ * algebraMap ℚ R (1 / 6) =
      algebraMap ℚ R (1 / 24) := by
    rw [algebraMap_rat_mul]; norm_num
  rw [hq]
  ring

/-- Closed-form evaluation of `degSimsek` at $k = 5$. -/
theorem degSimsek_five_right (n : ℕ) (α lam : R) :
    degSimsek n 5 α lam =
      algebraMap ℚ R (1 / 120) *
        (lam ^ 5 * (5 : R) ^ n + 5 * (1 - 2 * α) * lam ^ 4 * (4 : R) ^ n +
          5 * (7 * α ^ 2 - 8 * α + 2) * lam ^ 3 * (3 : R) ^ n +
          5 * (-10 * α ^ 3 + 21 * α ^ 2 - 12 * α + 2) * lam ^ 2 * (2 : R) ^ n +
          (24 * α ^ 4 - 100 * α ^ 3 + 105 * α ^ 2 - 40 * α + 5) * lam +
          (1 - α) * (1 - 2 * α) * (1 - 3 * α) * (1 - 4 * α) *
            (if n = 0 then 1 else 0)) := by
  rw [degSimsek_succ_right n 4 α lam]
  have hsum :
      ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * degSimsek l 4 α lam =
        algebraMap ℚ R (1 / 24) *
          (lam ^ 4 * (5 : R) ^ n + 2 * (2 - 3 * α) * lam ^ 3 * (4 : R) ^ n +
            (11 * α ^ 2 - 18 * α + 6) * lam ^ 2 * (3 : R) ^ n +
            (-6 * α ^ 3 + 22 * α ^ 2 - 18 * α + 4) * lam * (2 : R) ^ n +
            (1 - α) * (1 - 2 * α) * (1 - 3 * α)) := by
    have h4 : ∀ l, (n.choose l : R) * degSimsek l 4 α lam =
        algebraMap ℚ R (1 / 24) *
          ((n.choose l : R) * (lam ^ 4 * (4 : R) ^ l) +
            (n.choose l : R) * (2 * (2 - 3 * α) * lam ^ 3 * (3 : R) ^ l) +
            (n.choose l : R) * ((11 * α ^ 2 - 18 * α + 6) * lam ^ 2 * (2 : R) ^ l) +
            (n.choose l : R) * ((-6 * α ^ 3 + 22 * α ^ 2 - 18 * α + 4) * lam) +
            (n.choose l : R) * ((1 - α) * (1 - 2 * α) * (1 - 3 * α) *
              (if l = 0 then (1 : R) else 0))) := fun l ↦ by
      rw [degSimsek_four_right]; ring
    simp_rw [h4, ← Finset.mul_sum, Finset.sum_add_distrib, sum_choose_mul_const_pow,
      sum_choose_mul_const, sum_choose_mul_const_ite_zero]
    norm_num
  rw [hsum, degSimsek_four_right, factor_rec_step]
  have hq : algebraMap ℚ R ((4 + 1 : ℕ) : ℚ)⁻¹ * algebraMap ℚ R (1 / 24) =
      algebraMap ℚ R (1 / 120) := by
    rw [algebraMap_rat_mul]; norm_num
  rw [hq]
  ring

/-- Closed-form polynomial evaluation of `degSimsek 3 5 α lam`. -/
theorem degSimsek_three_left_five_right (α lam : R) :
    degSimsek 3 5 α lam =
      algebraMap ℚ R (1 / 120) *
        (125 * lam ^ 5 + (320 - 640 * α) * lam ^ 4 +
          (945 * α ^ 2 - 1080 * α + 270) * lam ^ 3 +
          (-400 * α ^ 3 + 840 * α ^ 2 - 480 * α + 80) * lam ^ 2 +
          (24 * α ^ 4 - 100 * α ^ 3 + 105 * α ^ 2 - 40 * α + 5) * lam) := by
  rw [degSimsek_five_right]
  norm_num
  ring

/-- Closed-form polynomial evaluation of `degSimsek 3 6 α lam`. -/
theorem degSimsek_three_left_six_right (α lam : R) :
    degSimsek 3 6 α lam =
      algebraMap ℚ R (1 / 720) *
        (216 * lam ^ 6 + (750 - 1875 * α) * lam ^ 5 +
          (5440 * α ^ 2 - 4800 * α + 960) * lam ^ 4 +
          (-6075 * α ^ 3 + 9180 * α ^ 2 - 4050 * α + 540) * lam ^ 3 +
          (2192 * α ^ 4 - 5400 * α ^ 3 + 4080 * α ^ 2 - 1200 * α + 120) * lam ^ 2 +
          (-120 * α ^ 5 + 548 * α ^ 4 - 675 * α ^ 3 + 340 * α ^ 2 - 75 * α + 6) * lam) := by
  rw [degSimsek_succ_right 3 5 α lam, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [degSimsek_five_right]
  have hq : algebraMap ℚ R (1 / 6) * algebraMap ℚ R (1 / 120) =
      algebraMap ℚ R (1 / 720) := by
    rw [algebraMap_rat_mul]; norm_num
  have hfactor : ∀ a b x0 x1 x2 x3 y : R,
      a * (lam * (b * x0 + 3 * (b * x1) + 3 * (b * x2) + b * x3) + y * (b * x3)) =
        (a * b) * (lam * (x0 + 3 * x1 + 3 * x2 + x3) + y * x3) := fun _ _ _ _ _ _ _ ↦ by ring
  norm_num
  rw [hfactor, hq]
  ring

end ClosedForms

/-! ### 2. Unsigned-Stirling table formula and sign-inversion identity -/

section UnsignedStirlingVariant

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Unsigned-Stirling variant of the new type degenerate Simsek numbers:
$\widetilde{y}_{1, \alpha}^*(n, k; \lambda) = \frac{1}{k!} \sum_{l=0}^{k} \sum_{j=0}^{l}
\binom{l}{j} \alpha^{k - l} \genfrac{[}{]}{0pt}{}{k}{l} \lambda^j j^n$,
obtained by replacing signed Stirling numbers $s(k, l)$ with unsigned Stirling numbers
$|s(k, l)|$. -/
def unsignedDegSimsek (n k : ℕ) (α lam : R) : R :=
  algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
    ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
      (l.choose j : R) * α ^ (k - l) * (Nat.stirlingFirst k l : R) *
        lam ^ j * (j : R) ^ n

/-- Definitional unfolding of `unsignedDegSimsek`. -/
theorem unsignedDegSimsek_def (n k : ℕ) (α lam : R) :
    unsignedDegSimsek n k α lam =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
          (l.choose j : R) * α ^ (k - l) * (Nat.stirlingFirst k l : R) *
            lam ^ j * (j : R) ^ n :=
  rfl

/-- Sign-inversion identity: replacing signed Stirling numbers $s(k, l)$ by unsigned Stirling
numbers $|s(k, l)|$ is equivalent to negating $\alpha$, i.e.,
$\widetilde{y}_{1, \alpha}^*(n, k; \lambda) = y_{1, -\alpha}^*(n, k; \lambda)$. -/
theorem unsignedDegSimsek_eq_degSimsek_neg (n k : ℕ) (α lam : R) :
    unsignedDegSimsek n k α lam = degSimsek n k (-α) lam := by
  rw [unsignedDegSimsek_def, degSimsek_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : (Nat.signedStirlingFirst k l : R) =
      (-1 : R) ^ (k - l) * (Nat.stirlingFirst k l : R) := by
    have h := congrArg (Int.cast : ℤ → R) (Nat.signedStirlingFirst_def k l)
    simpa using h
  rw [hs, neg_eq_neg_one_mul, mul_pow]
  have hone : (-1 : R) ^ (k - l) * (-1 : R) ^ (k - l) = 1 := by
    rw [← mul_pow]; norm_num
  calc
    (l.choose j : R) * α ^ (k - l) * (Nat.stirlingFirst k l : R) * lam ^ j * (j : R) ^ n
      = (l.choose j : R) * ((-1 : R) ^ (k - l) * (-1 : R) ^ (k - l)) *
          α ^ (k - l) * (Nat.stirlingFirst k l : R) * lam ^ j * (j : R) ^ n := by
          rw [hone, mul_one]
    _ = (l.choose j : R) * ((-1 : R) ^ (k - l) * α ^ (k - l)) *
          ((-1 : R) ^ (k - l) * (Nat.stirlingFirst k l : R)) * lam ^ j * (j : R) ^ n := by
          ring

/-- Closed-form evaluation of `unsignedDegSimsek` at $k = 0$. -/
@[simp, grind =]
theorem unsignedDegSimsek_zero_right (n : ℕ) (α lam : R) :
    unsignedDegSimsek n 0 α lam = if n = 0 then 1 else 0 := by
  rw [unsignedDegSimsek_eq_degSimsek_neg, degSimsek_zero_right]

/-- Closed-form evaluation of `unsignedDegSimsek` at $k = 1$. -/
@[simp, grind =]
theorem unsignedDegSimsek_one_right (n : ℕ) (α lam : R) :
    unsignedDegSimsek n 1 α lam = (if n = 0 then 1 else 0) + lam := by
  rw [unsignedDegSimsek_eq_degSimsek_neg, degSimsek_one_right]

/-- Closed-form evaluation of `unsignedDegSimsek` at $k = 2$. -/
theorem unsignedDegSimsek_two_right (n : ℕ) (α lam : R) :
    unsignedDegSimsek n 2 α lam =
      algebraMap ℚ R (1 / 2) *
        (lam ^ 2 * (2 : R) ^ n + (2 + α) * lam +
          (1 + α) * (if n = 0 then 1 else 0)) := by
  rw [unsignedDegSimsek_eq_degSimsek_neg, degSimsek_two_right]; ring

/-- Closed-form evaluation of `unsignedDegSimsek` at $k = 3$. -/
theorem unsignedDegSimsek_three_right (n : ℕ) (α lam : R) :
    unsignedDegSimsek n 3 α lam =
      algebraMap ℚ R (1 / 6) *
        (lam ^ 3 * (3 : R) ^ n + 3 * (1 + α) * lam ^ 2 * (2 : R) ^ n +
          (2 * α ^ 2 + 6 * α + 3) * lam +
          (1 + α) * (1 + 2 * α) * (if n = 0 then 1 else 0)) := by
  rw [unsignedDegSimsek_eq_degSimsek_neg, degSimsek_three_right]; ring

/-- Closed-form evaluation of `unsignedDegSimsek` at $k = 4$. -/
theorem unsignedDegSimsek_four_right (n : ℕ) (α lam : R) :
    unsignedDegSimsek n 4 α lam =
      algebraMap ℚ R (1 / 24) *
        (lam ^ 4 * (4 : R) ^ n + 2 * (2 + 3 * α) * lam ^ 3 * (3 : R) ^ n +
          (11 * α ^ 2 + 18 * α + 6) * lam ^ 2 * (2 : R) ^ n +
          (6 * α ^ 3 + 22 * α ^ 2 + 18 * α + 4) * lam +
          (1 + α) * (1 + 2 * α) * (1 + 3 * α) * (if n = 0 then 1 else 0)) := by
  rw [unsignedDegSimsek_eq_degSimsek_neg, degSimsek_four_right]; ring

/-- Closed-form polynomial evaluation of `unsignedDegSimsek 3 5 α lam`. -/
theorem unsignedDegSimsek_three_left_five_right (α lam : R) :
    unsignedDegSimsek 3 5 α lam =
      algebraMap ℚ R (1 / 120) *
        (125 * lam ^ 5 + (320 + 640 * α) * lam ^ 4 +
          (945 * α ^ 2 + 1080 * α + 270) * lam ^ 3 +
          (400 * α ^ 3 + 840 * α ^ 2 + 480 * α + 80) * lam ^ 2 +
          (24 * α ^ 4 + 100 * α ^ 3 + 105 * α ^ 2 + 40 * α + 5) * lam) := by
  rw [unsignedDegSimsek_eq_degSimsek_neg, degSimsek_three_left_five_right]; ring

/-- Closed-form polynomial evaluation of `unsignedDegSimsek 3 6 α lam`. -/
theorem unsignedDegSimsek_three_left_six_right (α lam : R) :
    unsignedDegSimsek 3 6 α lam =
      algebraMap ℚ R (1 / 720) *
        (216 * lam ^ 6 + (750 + 1875 * α) * lam ^ 5 +
          (5440 * α ^ 2 + 4800 * α + 960) * lam ^ 4 +
          (6075 * α ^ 3 + 9180 * α ^ 2 + 4050 * α + 540) * lam ^ 3 +
          (2192 * α ^ 4 + 5400 * α ^ 3 + 4080 * α ^ 2 + 1200 * α + 120) * lam ^ 2 +
          (120 * α ^ 5 + 548 * α ^ 4 + 675 * α ^ 3 + 340 * α ^ 2 + 75 * α + 6) * lam) := by
  rw [unsignedDegSimsek_eq_degSimsek_neg, degSimsek_three_left_six_right]; ring

end UnsignedStirlingVariant

/-! ### 3. Complete 25-entry tables (reported and repaired) and counterexamples -/

section Tables25

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- All 25 reported entries ($0 \le n, k \le 4$) at $\lambda = 1$ with free parameter $\alpha$,
encoded verbatim from the paper's first numerical table. -/
def reportedTable1 (n k : ℕ) (α : R) : R :=
  match n with
  | 0 => match k with
    | 0 => 1 | 1 => 2 | 2 => α + 2
    | 3 => algebraMap ℚ R (1 / 3) * (2 * α ^ 2 + 6 * α + 4)
    | 4 => algebraMap ℚ R (1 / 6) * (3 * α ^ 3 + 11 * α ^ 2 + 12 * α + 4) | _ => 0
  | 1 => match k with
    | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (α + 4)
    | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 + 6 * α + 6)
    | 4 => algebraMap ℚ R (1 / 12) * (3 * α ^ 3 + 22 * α ^ 2 + 36 * α + 16) | _ => 0
  | 2 => match k with
    | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (α + 6)
    | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 + 9 * α + 12)
    | 4 => algebraMap ℚ R (1 / 12) * (3 * α ^ 3 + 33 * α ^ 2 + 72 * α + 40) | _ => 0
  | 3 => match k with
    | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (α + 10)
    | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 + 15 * α + 27)
    | 4 => algebraMap ℚ R (1 / 12) * (3 * α ^ 3 + 55 * α ^ 2 + 162 * α + 112) | _ => 0
  | 4 => match k with
    | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (α + 18)
    | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 + 27 * α + 66)
    | 4 => algebraMap ℚ R (1 / 12) * (3 * α ^ 3 + 99 * α ^ 2 + 396 * α + 340) | _ => 0
  | _ => 0

/-- Definitional unfolding of `reportedTable1`. -/
theorem reportedTable1_def (n k : ℕ) (α : R) :
    reportedTable1 n k α =
      match n with
      | 0 => match k with
        | 0 => 1 | 1 => 2 | 2 => α + 2
        | 3 => algebraMap ℚ R (1 / 3) * (2 * α ^ 2 + 6 * α + 4)
        | 4 => algebraMap ℚ R (1 / 6) * (3 * α ^ 3 + 11 * α ^ 2 + 12 * α + 4) | _ => 0
      | 1 => match k with
        | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (α + 4)
        | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 + 6 * α + 6)
        | 4 => algebraMap ℚ R (1 / 12) * (3 * α ^ 3 + 22 * α ^ 2 + 36 * α + 16) | _ => 0
      | 2 => match k with
        | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (α + 6)
        | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 + 9 * α + 12)
        | 4 => algebraMap ℚ R (1 / 12) * (3 * α ^ 3 + 33 * α ^ 2 + 72 * α + 40) | _ => 0
      | 3 => match k with
        | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (α + 10)
        | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 + 15 * α + 27)
        | 4 => algebraMap ℚ R (1 / 12) * (3 * α ^ 3 + 55 * α ^ 2 + 162 * α + 112) | _ => 0
      | 4 => match k with
        | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (α + 18)
        | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 + 27 * α + 66)
        | 4 => algebraMap ℚ R (1 / 12) * (3 * α ^ 3 + 99 * α ^ 2 + 396 * α + 340) | _ => 0
      | _ => 0 :=
  rfl

/-- All 25 reported entries ($0 \le n, k \le 4$) at $\alpha = 1$ with free parameter $\lambda$,
encoded verbatim from the paper's second numerical table. -/
def reportedTable2 (n k : ℕ) (lam : R) : R :=
  match n with
  | 0 => match k with
    | 0 => 1 | 1 => lam + 1 | 2 => algebraMap ℚ R (1 / 2) * (lam ^ 2 + 3 * lam + 2)
    | 3 => algebraMap ℚ R (1 / 6) * (lam ^ 3 + 6 * lam ^ 2 + 11 * lam + 6)
    | 4 => algebraMap ℚ R (1 / 24) * (lam ^ 4 + 10 * lam ^ 3 + 35 * lam ^ 2 + 50 * lam + 24)
    | _ => 0
  | 1 => match k with
    | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (2 * lam ^ 2 + 3 * lam)
    | 3 => algebraMap ℚ R (1 / 6) * (3 * lam ^ 3 + 12 * lam ^ 2 + 11 * lam)
    | 4 => algebraMap ℚ R (1 / 12) * (2 * lam ^ 4 + 15 * lam ^ 3 + 35 * lam ^ 2 + 25 * lam)
    | _ => 0
  | 2 => match k with
    | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (4 * lam ^ 2 + 3 * lam)
    | 3 => algebraMap ℚ R (1 / 6) * (9 * lam ^ 3 + 24 * lam ^ 2 + 11 * lam)
    | 4 => algebraMap ℚ R (1 / 12) * (8 * lam ^ 4 + 45 * lam ^ 3 + 70 * lam ^ 2 + 25 * lam)
    | _ => 0
  | 3 => match k with
    | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (8 * lam ^ 2 + 3 * lam)
    | 3 => algebraMap ℚ R (1 / 6) * (27 * lam ^ 3 + 48 * lam ^ 2 + 11 * lam)
    | 4 => algebraMap ℚ R (1 / 12) * (32 * lam ^ 4 + 135 * lam ^ 3 + 140 * lam ^ 2 + 25 * lam)
    | _ => 0
  | 4 => match k with
    | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (16 * lam ^ 2 + 3 * lam)
    | 3 => algebraMap ℚ R (1 / 6) * (81 * lam ^ 3 + 96 * lam ^ 2 + 11 * lam)
    | 4 => algebraMap ℚ R (1 / 12) * (128 * lam ^ 4 + 405 * lam ^ 3 + 280 * lam ^ 2 + 25 * lam)
    | _ => 0
  | _ => 0

/-- Definitional unfolding of `reportedTable2`. -/
theorem reportedTable2_def (n k : ℕ) (lam : R) :
    reportedTable2 n k lam =
      match n with
      | 0 => match k with
        | 0 => 1 | 1 => lam + 1 | 2 => algebraMap ℚ R (1 / 2) * (lam ^ 2 + 3 * lam + 2)
        | 3 => algebraMap ℚ R (1 / 6) * (lam ^ 3 + 6 * lam ^ 2 + 11 * lam + 6)
        | 4 => algebraMap ℚ R (1 / 24) * (lam ^ 4 + 10 * lam ^ 3 + 35 * lam ^ 2 + 50 * lam + 24)
        | _ => 0
      | 1 => match k with
        | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (2 * lam ^ 2 + 3 * lam)
        | 3 => algebraMap ℚ R (1 / 6) * (3 * lam ^ 3 + 12 * lam ^ 2 + 11 * lam)
        | 4 => algebraMap ℚ R (1 / 12) * (2 * lam ^ 4 + 15 * lam ^ 3 + 35 * lam ^ 2 + 25 * lam)
        | _ => 0
      | 2 => match k with
        | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (4 * lam ^ 2 + 3 * lam)
        | 3 => algebraMap ℚ R (1 / 6) * (9 * lam ^ 3 + 24 * lam ^ 2 + 11 * lam)
        | 4 => algebraMap ℚ R (1 / 12) * (8 * lam ^ 4 + 45 * lam ^ 3 + 70 * lam ^ 2 + 25 * lam)
        | _ => 0
      | 3 => match k with
        | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (8 * lam ^ 2 + 3 * lam)
        | 3 => algebraMap ℚ R (1 / 6) * (27 * lam ^ 3 + 48 * lam ^ 2 + 11 * lam)
        | 4 => algebraMap ℚ R (1 / 12) * (32 * lam ^ 4 + 135 * lam ^ 3 + 140 * lam ^ 2 + 25 * lam)
        | _ => 0
      | 4 => match k with
        | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (16 * lam ^ 2 + 3 * lam)
        | 3 => algebraMap ℚ R (1 / 6) * (81 * lam ^ 3 + 96 * lam ^ 2 + 11 * lam)
        | 4 => algebraMap ℚ R (1 / 12) * (128 * lam ^ 4 + 405 * lam ^ 3 + 280 * lam ^ 2 + 25 * lam)
        | _ => 0
      | _ => 0 :=
  rfl

/-- All 25 reported rational entries ($0 \le n, k \le 4$) at $(\alpha, \lambda) = (1, 1)$,
encoded verbatim from the paper's third numerical table. -/
def reportedTable3 (n k : ℕ) : ℚ :=
  match n with
  | 0 => match k with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | _ => 0
  | 1 => match k with | 0 => 0 | 1 => 1 | 2 => 5 / 2 | 3 => 13 / 3 | 4 => 77 / 12 | _ => 0
  | 2 => match k with | 0 => 0 | 1 => 1 | 2 => 7 / 2 | 3 => 22 / 3 | 4 => 37 / 3 | _ => 0
  | 3 => match k with | 0 => 0 | 1 => 1 | 2 => 11 / 2 | 3 => 43 / 3 | 4 => 83 / 3 | _ => 0
  | 4 => match k with | 0 => 0 | 1 => 1 | 2 => 19 / 2 | 3 => 94 / 3 | 4 => 419 / 6 | _ => 0
  | _ => 0

/-- Definitional unfolding of `reportedTable3`. -/
theorem reportedTable3_def (n k : ℕ) :
    reportedTable3 n k =
      match n with
      | 0 => match k with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | _ => 0
      | 1 => match k with | 0 => 0 | 1 => 1 | 2 => 5 / 2 | 3 => 13 / 3 | 4 => 77 / 12 | _ => 0
      | 2 => match k with | 0 => 0 | 1 => 1 | 2 => 7 / 2 | 3 => 22 / 3 | 4 => 37 / 3 | _ => 0
      | 3 => match k with | 0 => 0 | 1 => 1 | 2 => 11 / 2 | 3 => 43 / 3 | 4 => 83 / 3 | _ => 0
      | 4 => match k with | 0 => 0 | 1 => 1 | 2 => 19 / 2 | 3 => 94 / 3 | 4 => 419 / 6 | _ => 0
      | _ => 0 :=
  rfl

/-- Exact 25-entry table for $y_{1, \alpha}^*(n, k; 1)$ ($0 \le n, k \le 4$) under the signed
definition `degSimsek`. -/
def repairedTable1 (n k : ℕ) (α : R) : R :=
  match n with
  | 0 => match k with
    | 0 => 1 | 1 => 2 | 2 => 2 - α
    | 3 => algebraMap ℚ R (1 / 3) * (2 * α ^ 2 - 6 * α + 4)
    | 4 => algebraMap ℚ R (1 / 6) * (-3 * α ^ 3 + 11 * α ^ 2 - 12 * α + 4) | _ => 0
  | 1 => match k with
    | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (4 - α)
    | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 - 6 * α + 6)
    | 4 => algebraMap ℚ R (1 / 12) * (-3 * α ^ 3 + 22 * α ^ 2 - 36 * α + 16) | _ => 0
  | 2 => match k with
    | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (6 - α)
    | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 - 9 * α + 12)
    | 4 => algebraMap ℚ R (1 / 12) * (-3 * α ^ 3 + 33 * α ^ 2 - 72 * α + 40) | _ => 0
  | 3 => match k with
    | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (10 - α)
    | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 - 15 * α + 27)
    | 4 => algebraMap ℚ R (1 / 12) * (-3 * α ^ 3 + 55 * α ^ 2 - 162 * α + 112) | _ => 0
  | 4 => match k with
    | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (18 - α)
    | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 - 27 * α + 66)
    | 4 => algebraMap ℚ R (1 / 12) * (-3 * α ^ 3 + 99 * α ^ 2 - 396 * α + 340) | _ => 0
  | _ => 0

/-- Definitional unfolding of `repairedTable1`. -/
theorem repairedTable1_def (n k : ℕ) (α : R) :
    repairedTable1 n k α =
      match n with
      | 0 => match k with
        | 0 => 1 | 1 => 2 | 2 => 2 - α
        | 3 => algebraMap ℚ R (1 / 3) * (2 * α ^ 2 - 6 * α + 4)
        | 4 => algebraMap ℚ R (1 / 6) * (-3 * α ^ 3 + 11 * α ^ 2 - 12 * α + 4) | _ => 0
      | 1 => match k with
        | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (4 - α)
        | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 - 6 * α + 6)
        | 4 => algebraMap ℚ R (1 / 12) * (-3 * α ^ 3 + 22 * α ^ 2 - 36 * α + 16) | _ => 0
      | 2 => match k with
        | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (6 - α)
        | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 - 9 * α + 12)
        | 4 => algebraMap ℚ R (1 / 12) * (-3 * α ^ 3 + 33 * α ^ 2 - 72 * α + 40) | _ => 0
      | 3 => match k with
        | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (10 - α)
        | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 - 15 * α + 27)
        | 4 => algebraMap ℚ R (1 / 12) * (-3 * α ^ 3 + 55 * α ^ 2 - 162 * α + 112) | _ => 0
      | 4 => match k with
        | 0 => 0 | 1 => 1 | 2 => algebraMap ℚ R (1 / 2) * (18 - α)
        | 3 => algebraMap ℚ R (1 / 3) * (α ^ 2 - 27 * α + 66)
        | 4 => algebraMap ℚ R (1 / 12) * (-3 * α ^ 3 + 99 * α ^ 2 - 396 * α + 340) | _ => 0
      | _ => 0 :=
  rfl

/-- Exact 25-entry table for $y_{1, 1}^*(n, k; \lambda)$ ($0 \le n, k \le 4$) under the signed
definition `degSimsek`. -/
def repairedTable2 (n k : ℕ) (lam : R) : R :=
  match n with
  | 0 => match k with
    | 0 => 1 | 1 => lam + 1 | 2 => algebraMap ℚ R (1 / 2) * (lam ^ 2 + lam)
    | 3 => algebraMap ℚ R (1 / 6) * (lam ^ 3 - lam)
    | 4 => algebraMap ℚ R (1 / 24) * (lam ^ 4 - 2 * lam ^ 3 - lam ^ 2 + 2 * lam) | _ => 0
  | 1 => match k with
    | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (2 * lam ^ 2 + lam)
    | 3 => algebraMap ℚ R (1 / 6) * (3 * lam ^ 3 - lam)
    | 4 => algebraMap ℚ R (1 / 12) * (2 * lam ^ 4 - 3 * lam ^ 3 - lam ^ 2 + lam) | _ => 0
  | 2 => match k with
    | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (4 * lam ^ 2 + lam)
    | 3 => algebraMap ℚ R (1 / 6) * (9 * lam ^ 3 - lam)
    | 4 => algebraMap ℚ R (1 / 12) * (8 * lam ^ 4 - 9 * lam ^ 3 - 2 * lam ^ 2 + lam) | _ => 0
  | 3 => match k with
    | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (8 * lam ^ 2 + lam)
    | 3 => algebraMap ℚ R (1 / 6) * (27 * lam ^ 3 - lam)
    | 4 => algebraMap ℚ R (1 / 12) * (32 * lam ^ 4 - 27 * lam ^ 3 - 4 * lam ^ 2 + lam) | _ => 0
  | 4 => match k with
    | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (16 * lam ^ 2 + lam)
    | 3 => algebraMap ℚ R (1 / 6) * (81 * lam ^ 3 - lam)
    | 4 => algebraMap ℚ R (1 / 12) * (128 * lam ^ 4 - 81 * lam ^ 3 - 8 * lam ^ 2 + lam) | _ => 0
  | _ => 0

/-- Definitional unfolding of `repairedTable2`. -/
theorem repairedTable2_def (n k : ℕ) (lam : R) :
    repairedTable2 n k lam =
      match n with
      | 0 => match k with
        | 0 => 1 | 1 => lam + 1 | 2 => algebraMap ℚ R (1 / 2) * (lam ^ 2 + lam)
        | 3 => algebraMap ℚ R (1 / 6) * (lam ^ 3 - lam)
        | 4 => algebraMap ℚ R (1 / 24) * (lam ^ 4 - 2 * lam ^ 3 - lam ^ 2 + 2 * lam) | _ => 0
      | 1 => match k with
        | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (2 * lam ^ 2 + lam)
        | 3 => algebraMap ℚ R (1 / 6) * (3 * lam ^ 3 - lam)
        | 4 => algebraMap ℚ R (1 / 12) * (2 * lam ^ 4 - 3 * lam ^ 3 - lam ^ 2 + lam) | _ => 0
      | 2 => match k with
        | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (4 * lam ^ 2 + lam)
        | 3 => algebraMap ℚ R (1 / 6) * (9 * lam ^ 3 - lam)
        | 4 => algebraMap ℚ R (1 / 12) * (8 * lam ^ 4 - 9 * lam ^ 3 - 2 * lam ^ 2 + lam) | _ => 0
      | 3 => match k with
        | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (8 * lam ^ 2 + lam)
        | 3 => algebraMap ℚ R (1 / 6) * (27 * lam ^ 3 - lam)
        | 4 => algebraMap ℚ R (1 / 12) * (32 * lam ^ 4 - 27 * lam ^ 3 - 4 * lam ^ 2 + lam) | _ => 0
      | 4 => match k with
        | 0 => 0 | 1 => lam | 2 => algebraMap ℚ R (1 / 2) * (16 * lam ^ 2 + lam)
        | 3 => algebraMap ℚ R (1 / 6) * (81 * lam ^ 3 - lam)
        | 4 => algebraMap ℚ R (1 / 12) * (128 * lam ^ 4 - 81 * lam ^ 3 - 8 * lam ^ 2 + lam)
        | _ => 0
      | _ => 0 :=
  rfl

/-- Exact 25-entry rational table for $y_{1, 1}^*(n, k; 1)$ ($0 \le n, k \le 4$) under the signed
definition `degSimsek`. -/
def repairedTable3 (n k : ℕ) : ℚ :=
  match n with
  | 0 => match k with | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 0 | _ => 0
  | 1 => match k with | 0 => 0 | 1 => 1 | 2 => 3 / 2 | 3 => 1 / 3 | 4 => -1 / 12 | _ => 0
  | 2 => match k with | 0 => 0 | 1 => 1 | 2 => 5 / 2 | 3 => 4 / 3 | 4 => -1 / 6 | _ => 0
  | 3 => match k with | 0 => 0 | 1 => 1 | 2 => 9 / 2 | 3 => 13 / 3 | 4 => 1 / 6 | _ => 0
  | 4 => match k with | 0 => 0 | 1 => 1 | 2 => 17 / 2 | 3 => 40 / 3 | 4 => 10 / 3 | _ => 0
  | _ => 0

/-- Definitional unfolding of `repairedTable3`. -/
theorem repairedTable3_def (n k : ℕ) :
    repairedTable3 n k =
      match n with
      | 0 => match k with | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 0 | _ => 0
      | 1 => match k with | 0 => 0 | 1 => 1 | 2 => 3 / 2 | 3 => 1 / 3 | 4 => -1 / 12 | _ => 0
      | 2 => match k with | 0 => 0 | 1 => 1 | 2 => 5 / 2 | 3 => 4 / 3 | 4 => -1 / 6 | _ => 0
      | 3 => match k with | 0 => 0 | 1 => 1 | 2 => 9 / 2 | 3 => 13 / 3 | 4 => 1 / 6 | _ => 0
      | 4 => match k with | 0 => 0 | 1 => 1 | 2 => 17 / 2 | 3 => 40 / 3 | 4 => 10 / 3 | _ => 0
      | _ => 0 :=
  rfl

private lemma forall_le_four_iff (P : ℕ → Prop) :
    (∀ n ≤ 4, P n) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
  refine ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide)⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3, h4⟩ n hn
  rcases n with _ | _ | _ | _ | _ | n
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · omega

private lemma algebraMap_one_third :
    algebraMap ℚ R (1 / 3) = algebraMap ℚ R (1 / 6) * 2 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, algebraMap_rat_mul]; norm_num

private lemma algebraMap_one_sixth :
    algebraMap ℚ R (1 / 6) = algebraMap ℚ R (1 / 24) * 4 := by
  rw [← map_ofNat (algebraMap ℚ R) 4, algebraMap_rat_mul]; norm_num

private lemma algebraMap_one_twelfth :
    algebraMap ℚ R (1 / 12) = algebraMap ℚ R (1 / 24) * 2 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, algebraMap_rat_mul]; norm_num

private lemma one_eq_half_mul_two :
    (1 : R) = algebraMap ℚ R (1 / 2) * 2 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, algebraMap_rat_mul]; norm_num

/-- Exhaustive 25-entry correspondence for the first numerical table: for all $0 \le n, k \le 4$,
`reportedTable1 n k α = degSimsek n k (-α) 1`. -/
theorem reportedTable1_eq_degSimsek_neg (α : R) :
    ∀ n ≤ 4, ∀ k ≤ 4, reportedTable1 n k α = degSimsek n k (-α) 1 := by
  rw [forall_le_four_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [forall_le_four_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [reportedTable1_def, degSimsek_zero_right]
      · rw [reportedTable1_def, degSimsek_one_right]; norm_num
      · rw [reportedTable1_def, degSimsek_two_right]
        have h02 : α + 2 = algebraMap ℚ R (1 / 2) * (2 * α + 4) := by
          rw [← one_mul (α + 2), one_eq_half_mul_two]
          ring
        rw [h02]
        norm_num; ring
      · rw [reportedTable1_def, degSimsek_three_right, algebraMap_one_third]
        norm_num; ring
      · rw [reportedTable1_def, degSimsek_four_right, algebraMap_one_sixth, algebraMap_one_twelfth]
        norm_num; ring

/-- Exhaustive 25-entry unsigned-Stirling correspondence for the first numerical table: for all
$0 \le n, k \le 4$, `reportedTable1 n k α = unsignedDegSimsek n k α 1`. -/
theorem reportedTable1_eq_unsignedDegSimsek (α : R) :
    ∀ n ≤ 4, ∀ k ≤ 4, reportedTable1 n k α = unsignedDegSimsek n k α 1 := by
  intro n hn k hk
  rw [unsignedDegSimsek_eq_degSimsek_neg]
  exact reportedTable1_eq_degSimsek_neg α n hn k hk

/-- Exhaustive 25-entry correspondence for the second numerical table: for all $0 \le n, k \le 4$,
`reportedTable2 n k lam = degSimsek n k (-1) lam`. -/
theorem reportedTable2_eq_degSimsek_neg (lam : R) :
    ∀ n ≤ 4, ∀ k ≤ 4, reportedTable2 n k lam = degSimsek n k (-1) lam := by
  rw [forall_le_four_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [forall_le_four_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [reportedTable2_def, degSimsek_zero_right]
    · rw [reportedTable2_def, degSimsek_one_right]; norm_num; ring
    · rw [reportedTable2_def, degSimsek_two_right]; norm_num
    · rw [reportedTable2_def, degSimsek_three_right]; norm_num
    · rw [reportedTable2_def, degSimsek_four_right]; norm_num
  all_goals
    rw [forall_le_four_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [reportedTable2_def, degSimsek_zero_right]
    · rw [reportedTable2_def, degSimsek_one_right]; norm_num
    · rw [reportedTable2_def, degSimsek_two_right]; norm_num; ring
    · rw [reportedTable2_def, degSimsek_three_right]; norm_num; ring
    · rw [reportedTable2_def, degSimsek_four_right, algebraMap_one_twelfth]; norm_num; ring

/-- Exhaustive 25-entry unsigned-Stirling correspondence for the second numerical table: for all
$0 \le n, k \le 4$, `reportedTable2 n k lam = unsignedDegSimsek n k 1 lam`. -/
theorem reportedTable2_eq_unsignedDegSimsek (lam : R) :
    ∀ n ≤ 4, ∀ k ≤ 4, reportedTable2 n k lam = unsignedDegSimsek n k 1 lam := by
  intro n hn k hk
  rw [unsignedDegSimsek_eq_degSimsek_neg]
  exact reportedTable2_eq_degSimsek_neg lam n hn k hk

private lemma algebraMap_reportedTable3_eq_reportedTable1 :
    ∀ n ≤ 4, ∀ k ≤ 4, algebraMap ℚ R (reportedTable3 n k) = reportedTable1 n k (1 : R) := by
  have hrat : ∀ n ≤ 4, ∀ k ≤ 4, reportedTable3 n k = reportedTable1 n k (1 : ℚ) := by
    rw [forall_le_four_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [forall_le_four_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
          · rw [reportedTable3_def, reportedTable1_def]; norm_num
  have hmap : ∀ n ≤ 4, ∀ k ≤ 4,
      algebraMap ℚ R (reportedTable1 n k (1 : ℚ)) = reportedTable1 n k (1 : R) := by
    rw [forall_le_four_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [forall_le_four_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [reportedTable1_def, map_ofNat]
  intro n hn k hk
  rw [← hmap n hn k hk, congrArg (algebraMap ℚ R) (hrat n hn k hk)]

/-- Exhaustive 25-entry correspondence for the third numerical table over any commutative
$\mathbb{Q}$-algebra $R$: for all $0 \le n, k \le 4$,
`algebraMap ℚ R (reportedTable3 n k) = degSimsek n k (-1) 1`. -/
theorem reportedTable3_eq_degSimsek_neg :
    ∀ n ≤ 4, ∀ k ≤ 4, algebraMap ℚ R (reportedTable3 n k) = degSimsek n k (-1) 1 := by
  intro n hn k hk
  rw [algebraMap_reportedTable3_eq_reportedTable1 n hn k hk]
  exact reportedTable1_eq_degSimsek_neg (1 : R) n hn k hk

/-- Exhaustive 25-entry unsigned-Stirling correspondence for the third numerical table: for all
$0 \le n, k \le 4$, `algebraMap ℚ R (reportedTable3 n k) = unsignedDegSimsek n k 1 1`. -/
theorem reportedTable3_eq_unsignedDegSimsek :
    ∀ n ≤ 4, ∀ k ≤ 4, algebraMap ℚ R (reportedTable3 n k) = unsignedDegSimsek n k 1 1 := by
  intro n hn k hk
  rw [unsignedDegSimsek_eq_degSimsek_neg]
  exact reportedTable3_eq_degSimsek_neg n hn k hk

/-- Rational 25-entry correspondence for the third numerical table: for all $0 \le n, k \le 4$,
`reportedTable3 n k = degSimsek n k (-1 : ℚ) 1`. -/
theorem reportedTable3_rat_eq_degSimsek_neg :
    ∀ n ≤ 4, ∀ k ≤ 4, reportedTable3 n k = degSimsek n k (-1 : ℚ) 1 :=
  reportedTable3_eq_degSimsek_neg (R := ℚ)

/-- Exact repaired formula for the first numerical table: for all $0 \le n, k \le 4$,
`degSimsek n k α 1 = reportedTable1 n k (-α)`. -/
theorem degSimsek_table1_entry (α : R) :
    ∀ n ≤ 4, ∀ k ≤ 4, degSimsek n k α 1 = reportedTable1 n k (-α) := by
  intro n hn k hk
  have h := reportedTable1_eq_degSimsek_neg (-α) n hn k hk
  rw [neg_neg] at h
  exact h.symm

/-- Exact repaired polynomial table identity for the first numerical table: for all
$0 \le n, k \le 4$, `degSimsek n k α 1 = repairedTable1 n k α`. -/
theorem degSimsek_table1_repaired_entry (α : R) :
    ∀ n ≤ 4, ∀ k ≤ 4, degSimsek n k α 1 = repairedTable1 n k α := by
  have hrep : ∀ n ≤ 4, ∀ k ≤ 4, repairedTable1 n k α = reportedTable1 n k (-α) := by
    rw [forall_le_four_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [forall_le_four_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rfl
        · rfl
        · simp only [repairedTable1_def, reportedTable1_def]; ring
        · simp only [repairedTable1_def, reportedTable1_def]; ring
        · simp only [repairedTable1_def, reportedTable1_def]; ring
  intro n hn k hk
  rw [hrep n hn k hk]
  exact degSimsek_table1_entry α n hn k hk

/-- Exact repaired formula for the second numerical table: for all $0 \le n, k \le 4$,
`degSimsek n k 1 lam = repairedTable2 n k lam`. -/
theorem degSimsek_table2_entry (lam : R) :
    ∀ n ≤ 4, ∀ k ≤ 4, degSimsek n k 1 lam = repairedTable2 n k lam := by
  rw [forall_le_four_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [forall_le_four_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [degSimsek_zero_right, repairedTable2_def]
    · rw [degSimsek_one_right, repairedTable2_def]; norm_num; ring
    · rw [degSimsek_two_right, repairedTable2_def]; norm_num
    · rw [degSimsek_three_right, repairedTable2_def]; norm_num; ring
    · rw [degSimsek_four_right, repairedTable2_def]; norm_num; ring
  all_goals
    rw [forall_le_four_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [degSimsek_zero_right, repairedTable2_def]
    · rw [degSimsek_one_right, repairedTable2_def]; norm_num
    · rw [degSimsek_two_right, repairedTable2_def]; norm_num; ring
    · rw [degSimsek_three_right, repairedTable2_def]; norm_num; ring
    · rw [degSimsek_four_right, repairedTable2_def, algebraMap_one_twelfth]; norm_num; ring

/-- Exact repaired formula for the third numerical table over any commutative
$\mathbb{Q}$-algebra $R$: for all $0 \le n, k \le 4$,
`degSimsek n k (1 : R) 1 = algebraMap ℚ R (repairedTable3 n k)`. -/
theorem degSimsek_table3_entry :
    ∀ n ≤ 4, ∀ k ≤ 4, degSimsek n k (1 : R) 1 = algebraMap ℚ R (repairedTable3 n k) := by
  have hrat : ∀ n ≤ 4, ∀ k ≤ 4, repairedTable2 n k (1 : ℚ) = repairedTable3 n k := by
    rw [forall_le_four_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [forall_le_four_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
          · rw [repairedTable2_def, repairedTable3_def]; norm_num
  have hmap : ∀ n ≤ 4, ∀ k ≤ 4,
      algebraMap ℚ R (repairedTable2 n k (1 : ℚ)) = repairedTable2 n k (1 : R) := by
    rw [forall_le_four_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [forall_le_four_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [repairedTable2_def, map_ofNat]
  intro n hn k hk
  rw [degSimsek_table2_entry (1 : R) n hn k hk, ← hmap n hn k hk,
    congrArg (algebraMap ℚ R) (hrat n hn k hk)]

/-- Exact rational repaired formula for the third numerical table: for all $0 \le n, k \le 4$,
`degSimsek n k (1 : ℚ) 1 = repairedTable3 n k`. -/
theorem degSimsek_table3_rat_entry :
    ∀ n ≤ 4, ∀ k ≤ 4, degSimsek n k (1 : ℚ) 1 = repairedTable3 n k :=
  degSimsek_table3_entry (R := ℚ)

/-- Counterexample refuting the reported first numerical table under the signed definition
`degSimsek`: at $(n, k, \alpha) = (0, 2, 1)$, `reportedTable1 0 2 1 = 3 ≠ 1 = degSimsek 0 2 1 1`.
-/
theorem not_forall_reportedTable1_eq_degSimsek :
    ¬ (∀ n ≤ 4, ∀ k ≤ 4, ∀ α : ℚ, reportedTable1 n k α = degSimsek n k α 1) := by
  intro h
  have h02 := h 0 (by decide) 2 (by decide) 1
  have hlhs : reportedTable1 0 2 (1 : ℚ) = 3 := by
    rw [reportedTable1_def]; norm_num
  have hrhs : degSimsek 0 2 (1 : ℚ) 1 = 1 := by
    rw [degSimsek_two_right]; norm_num
  rw [hlhs, hrhs] at h02
  norm_num at h02

/-- Counterexample refuting the reported second numerical table under the signed definition
`degSimsek`: at $(n, k, \lambda) = (0, 2, 1)$,
`reportedTable2 0 2 1 = 3 ≠ 1 = degSimsek 0 2 1 1`. -/
theorem not_forall_reportedTable2_eq_degSimsek :
    ¬ (∀ n ≤ 4, ∀ k ≤ 4, ∀ lam : ℚ, reportedTable2 n k lam = degSimsek n k 1 lam) := by
  intro h
  have h02 := h 0 (by decide) 2 (by decide) 1
  have hlhs : reportedTable2 0 2 (1 : ℚ) = 3 := by
    rw [reportedTable2_def]; norm_num
  have hrhs : degSimsek 0 2 (1 : ℚ) 1 = 1 := by
    rw [degSimsek_two_right]; norm_num
  rw [hlhs, hrhs] at h02
  norm_num at h02

/-- Counterexample refuting the reported third numerical table under the signed definition
`degSimsek`: at $(n, k) = (0, 2)$, `reportedTable3 0 2 = 3 ≠ 1 = degSimsek 0 2 1 1`. -/
theorem not_forall_reportedTable3_eq_degSimsek :
    ¬ (∀ n ≤ 4, ∀ k ≤ 4, reportedTable3 n k = degSimsek n k (1 : ℚ) 1) := by
  intro h
  have h02 := h 0 (by decide) 2 (by decide)
  have hlhs : reportedTable3 0 2 = 3 := by
    rw [reportedTable3_def]; norm_num
  have hrhs : degSimsek 0 2 (1 : ℚ) 1 = 1 := by
    rw [degSimsek_two_right]; norm_num
  rw [hlhs, hrhs] at h02
  norm_num at h02

end Tables25

/-! ### 4. Parameter curves and sign discrepancies for the comparative panels -/

section FiguresAndDiscrepancies

section AlgebraicCurves

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Closed-form curve for $k = 3$ and $\alpha = 1$:
$y_{1, 1}^*(n, 3; \lambda) = \frac{1}{6}(\lambda^3 3^n - \lambda)$. -/
theorem degSimsek_three_right_alpha_one (n : ℕ) (lam : R) :
    degSimsek n 3 1 lam = algebraMap ℚ R (1 / 6) * (lam ^ 3 * (3 : R) ^ n - lam) := by
  rw [degSimsek_three_right]; ring

/-- Unsigned-Stirling curve for $k = 3$ and $\alpha = 1$:
$\widetilde{y}_{1, 1}^*(n, 3; \lambda) = \frac{1}{6}(\lambda^3 3^n + 6\lambda^2 2^n + 11\lambda
+ 6\delta_{n, 0})$. -/
theorem unsignedDegSimsek_three_right_alpha_one (n : ℕ) (lam : R) :
    unsignedDegSimsek n 3 1 lam =
      algebraMap ℚ R (1 / 6) *
        (lam ^ 3 * (3 : R) ^ n + 6 * lam ^ 2 * (2 : R) ^ n + 11 * lam +
          6 * (if n = 0 then 1 else 0)) := by
  rw [unsignedDegSimsek_three_right]; ring

/-- Closed-form curve for $k = 3$ and $\alpha = 2$:
$y_{1, 2}^*(n, 3; \lambda) = \frac{1}{6}(\lambda^3 3^n - 3\lambda^2 2^n - \lambda
+ 3\delta_{n, 0})$. -/
theorem degSimsek_three_right_alpha_two (n : ℕ) (lam : R) :
    degSimsek n 3 2 lam =
      algebraMap ℚ R (1 / 6) *
        (lam ^ 3 * (3 : R) ^ n - 3 * lam ^ 2 * (2 : R) ^ n - lam +
          3 * (if n = 0 then 1 else 0)) := by
  rw [degSimsek_three_right]; ring

/-- Unsigned-Stirling curve for $k = 3$ and $\alpha = 2$:
$\widetilde{y}_{1, 2}^*(n, 3; \lambda) = \frac{1}{6}(\lambda^3 3^n + 9\lambda^2 2^n + 23\lambda
+ 15\delta_{n, 0})$. -/
theorem unsignedDegSimsek_three_right_alpha_two (n : ℕ) (lam : R) :
    unsignedDegSimsek n 3 2 lam =
      algebraMap ℚ R (1 / 6) *
        (lam ^ 3 * (3 : R) ^ n + 9 * lam ^ 2 * (2 : R) ^ n + 23 * lam +
          15 * (if n = 0 then 1 else 0)) := by
  rw [unsignedDegSimsek_three_right]; ring

/-- Closed-form curve for $k = 3$ and $\lambda = 1$. -/
theorem degSimsek_three_right_lambda_one (n : ℕ) (α : R) :
    degSimsek n 3 α 1 =
      algebraMap ℚ R (1 / 6) *
        ((3 : R) ^ n + 3 * (1 - α) * (2 : R) ^ n + (2 * α ^ 2 - 6 * α + 3) +
          (1 - α) * (1 - 2 * α) * (if n = 0 then 1 else 0)) := by
  rw [degSimsek_three_right]; ring

/-- Unsigned-Stirling curve for $k = 3$ and $\lambda = 1$. -/
theorem unsignedDegSimsek_three_right_lambda_one (n : ℕ) (α : R) :
    unsignedDegSimsek n 3 α 1 =
      algebraMap ℚ R (1 / 6) *
        ((3 : R) ^ n + 3 * (1 + α) * (2 : R) ^ n + (2 * α ^ 2 + 6 * α + 3) +
          (1 + α) * (1 + 2 * α) * (if n = 0 then 1 else 0)) := by
  rw [unsignedDegSimsek_three_right]; ring

/-- Closed-form curve for $k = 3$ and $\lambda = 2$. -/
theorem degSimsek_three_right_lambda_two (n : ℕ) (α : R) :
    degSimsek n 3 α 2 =
      algebraMap ℚ R (1 / 6) *
        (8 * (3 : R) ^ n + 12 * (1 - α) * (2 : R) ^ n + 2 * (2 * α ^ 2 - 6 * α + 3) +
          (1 - α) * (1 - 2 * α) * (if n = 0 then 1 else 0)) := by
  rw [degSimsek_three_right]; ring

/-- Unsigned-Stirling curve for $k = 3$ and $\lambda = 2$. -/
theorem unsignedDegSimsek_three_right_lambda_two (n : ℕ) (α : R) :
    unsignedDegSimsek n 3 α 2 =
      algebraMap ℚ R (1 / 6) *
        (8 * (3 : R) ^ n + 12 * (1 + α) * (2 : R) ^ n + 2 * (2 * α ^ 2 + 6 * α + 3) +
          (1 + α) * (1 + 2 * α) * (if n = 0 then 1 else 0)) := by
  rw [unsignedDegSimsek_three_right]; ring

private lemma two_mul_algebraMap_half :
    (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, algebraMap_rat_mul]; norm_num

private lemma algebraMap_sixth_eq_twelfth :
    algebraMap ℚ R (1 / 6) = algebraMap ℚ R (1 / 12) * 2 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, algebraMap_rat_mul]; norm_num

/-- Closed-form curve for $k = 3$ and $\alpha = 1 / 2$. -/
theorem degSimsek_three_right_half (n : ℕ) (lam : R) :
    degSimsek n 3 (algebraMap ℚ R (1 / 2)) lam =
      algebraMap ℚ R (1 / 12) * (2 * lam ^ 3 * (3 : R) ^ n + 3 * lam ^ 2 * (2 : R) ^ n + lam) := by
  rw [degSimsek_three_right, algebraMap_sixth_eq_twelfth]
  set h : R := algebraMap ℚ R (1 / 2)
  have h2 : 2 * h = 1 := two_mul_algebraMap_half
  have h4 : 4 * h ^ 2 = 1 := by
    calc 4 * h ^ 2 = (2 * h) ^ 2 := by ring
      _ = 1 := by rw [h2, one_pow]
  calc
    algebraMap ℚ R (1 / 12) * 2 *
        (lam ^ 3 * (3 : R) ^ n + 3 * (1 - h) * lam ^ 2 * (2 : R) ^ n +
          (2 * h ^ 2 - 6 * h + 3) * lam + (1 - h) * (1 - 2 * h) * (if n = 0 then 1 else 0))
      = algebraMap ℚ R (1 / 12) *
          (2 * lam ^ 3 * (3 : R) ^ n + 3 * (2 - 2 * h) * lam ^ 2 * (2 : R) ^ n +
            (4 * h ^ 2 - 6 * (2 * h) + 6) * lam +
            2 * (1 - h) * (1 - 2 * h) * (if n = 0 then 1 else 0)) := by ring
    _ = algebraMap ℚ R (1 / 12) *
          (2 * lam ^ 3 * (3 : R) ^ n + 3 * lam ^ 2 * (2 : R) ^ n + lam) := by
          rw [h2, h4]; ring

/-- Unsigned-Stirling curve for $k = 3$ and $\alpha = 1 / 2$. -/
theorem unsignedDegSimsek_three_right_half (n : ℕ) (lam : R) :
    unsignedDegSimsek n 3 (algebraMap ℚ R (1 / 2)) lam =
      algebraMap ℚ R (1 / 12) *
        (2 * lam ^ 3 * (3 : R) ^ n + 9 * lam ^ 2 * (2 : R) ^ n + 13 * lam +
          6 * (if n = 0 then 1 else 0)) := by
  rw [unsignedDegSimsek_three_right, algebraMap_sixth_eq_twelfth]
  set h : R := algebraMap ℚ R (1 / 2)
  have h2 : 2 * h = 1 := two_mul_algebraMap_half
  have h4 : 4 * h ^ 2 = 1 := by
    calc 4 * h ^ 2 = (2 * h) ^ 2 := by ring
      _ = 1 := by rw [h2, one_pow]
  calc
    algebraMap ℚ R (1 / 12) * 2 *
        (lam ^ 3 * (3 : R) ^ n + 3 * (1 + h) * lam ^ 2 * (2 : R) ^ n +
          (2 * h ^ 2 + 6 * h + 3) * lam + (1 + h) * (1 + 2 * h) * (if n = 0 then 1 else 0))
      = algebraMap ℚ R (1 / 12) *
          (2 * lam ^ 3 * (3 : R) ^ n + 3 * (2 + 2 * h) * lam ^ 2 * (2 : R) ^ n +
            (4 * h ^ 2 + 6 * (2 * h) + 6) * lam +
            (2 + 2 * h) * (1 + 2 * h) * (if n = 0 then 1 else 0)) := by ring
    _ = algebraMap ℚ R (1 / 12) *
          (2 * lam ^ 3 * (3 : R) ^ n + 9 * lam ^ 2 * (2 : R) ^ n + 13 * lam +
            6 * (if n = 0 then 1 else 0)) := by
          rw [h2, h4]; ring

/-- Closed-form curve for $k = 3$ and $\alpha = 3$. -/
theorem degSimsek_three_right_three (n : ℕ) (lam : R) :
    degSimsek n 3 3 lam =
      algebraMap ℚ R (1 / 6) *
        (lam ^ 3 * (3 : R) ^ n - 6 * lam ^ 2 * (2 : R) ^ n + 3 * lam +
          10 * (if n = 0 then 1 else 0)) := by
  rw [degSimsek_three_right]; ring

/-- Unsigned-Stirling curve for $k = 3$ and $\alpha = 3$. -/
theorem unsignedDegSimsek_three_right_three (n : ℕ) (lam : R) :
    unsignedDegSimsek n 3 3 lam =
      algebraMap ℚ R (1 / 6) *
        (lam ^ 3 * (3 : R) ^ n + 12 * lam ^ 2 * (2 : R) ^ n + 39 * lam +
          28 * (if n = 0 then 1 else 0)) := by
  rw [unsignedDegSimsek_three_right]; ring

/-- Closed-form polynomial evaluation of `degSimsek 3 k α lam` for all $0 \le k \le 6$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem degSimsek_three_left_eq (α lam : R) :
    ∀ k ≤ 6, degSimsek 3 k α lam =
      match k with
      | 0 => 0
      | 1 => lam
      | 2 => algebraMap ℚ R (1 / 2) * (8 * lam ^ 2 + (2 - α) * lam)
      | 3 => algebraMap ℚ R (1 / 6) *
          (27 * lam ^ 3 + 24 * (1 - α) * lam ^ 2 + (2 * α ^ 2 - 6 * α + 3) * lam)
      | 4 => algebraMap ℚ R (1 / 24) *
          (64 * lam ^ 4 + 54 * (2 - 3 * α) * lam ^ 3 +
            8 * (11 * α ^ 2 - 18 * α + 6) * lam ^ 2 +
            (-6 * α ^ 3 + 22 * α ^ 2 - 18 * α + 4) * lam)
      | 5 => algebraMap ℚ R (1 / 120) *
          (125 * lam ^ 5 + (320 - 640 * α) * lam ^ 4 +
            (945 * α ^ 2 - 1080 * α + 270) * lam ^ 3 +
            (-400 * α ^ 3 + 840 * α ^ 2 - 480 * α + 80) * lam ^ 2 +
            (24 * α ^ 4 - 100 * α ^ 3 + 105 * α ^ 2 - 40 * α + 5) * lam)
      | 6 => algebraMap ℚ R (1 / 720) *
          (216 * lam ^ 6 + (750 - 1875 * α) * lam ^ 5 +
            (5440 * α ^ 2 - 4800 * α + 960) * lam ^ 4 +
            (-6075 * α ^ 3 + 9180 * α ^ 2 - 4050 * α + 540) * lam ^ 3 +
            (2192 * α ^ 4 - 5400 * α ^ 3 + 4080 * α ^ 2 - 1200 * α + 120) * lam ^ 2 +
            (-120 * α ^ 5 + 548 * α ^ 4 - 675 * α ^ 3 + 340 * α ^ 2 - 75 * α + 6) * lam)
      | _ => 0 := by
  intro k hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · simp [degSimsek_zero_right]
  · simp [degSimsek_one_right]
  · rw [degSimsek_two_right]; norm_num; ring
  · rw [degSimsek_three_right]; norm_num; ring
  · rw [degSimsek_four_right]; norm_num; ring
  · exact degSimsek_three_left_five_right α lam
  · exact degSimsek_three_left_six_right α lam
  · omega

/-- Closed-form polynomial evaluation of `unsignedDegSimsek 3 k α lam` for all $0 \le k \le 6$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem unsignedDegSimsek_three_left_eq (α lam : R) :
    ∀ k ≤ 6, unsignedDegSimsek 3 k α lam =
      match k with
      | 0 => 0
      | 1 => lam
      | 2 => algebraMap ℚ R (1 / 2) * (8 * lam ^ 2 + (2 + α) * lam)
      | 3 => algebraMap ℚ R (1 / 6) *
          (27 * lam ^ 3 + 24 * (1 + α) * lam ^ 2 + (2 * α ^ 2 + 6 * α + 3) * lam)
      | 4 => algebraMap ℚ R (1 / 24) *
          (64 * lam ^ 4 + 54 * (2 + 3 * α) * lam ^ 3 +
            8 * (11 * α ^ 2 + 18 * α + 6) * lam ^ 2 +
            (6 * α ^ 3 + 22 * α ^ 2 + 18 * α + 4) * lam)
      | 5 => algebraMap ℚ R (1 / 120) *
          (125 * lam ^ 5 + (320 + 640 * α) * lam ^ 4 +
            (945 * α ^ 2 + 1080 * α + 270) * lam ^ 3 +
            (400 * α ^ 3 + 840 * α ^ 2 + 480 * α + 80) * lam ^ 2 +
            (24 * α ^ 4 + 100 * α ^ 3 + 105 * α ^ 2 + 40 * α + 5) * lam)
      | 6 => algebraMap ℚ R (1 / 720) *
          (216 * lam ^ 6 + (750 + 1875 * α) * lam ^ 5 +
            (5440 * α ^ 2 + 4800 * α + 960) * lam ^ 4 +
            (6075 * α ^ 3 + 9180 * α ^ 2 + 4050 * α + 540) * lam ^ 3 +
            (2192 * α ^ 4 + 5400 * α ^ 3 + 4080 * α ^ 2 + 1200 * α + 120) * lam ^ 2 +
            (120 * α ^ 5 + 548 * α ^ 4 + 675 * α ^ 3 + 340 * α ^ 2 + 75 * α + 6) * lam)
      | _ => 0 := by
  intro k hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · simp
  · simp
  · rw [unsignedDegSimsek_two_right]; norm_num; ring
  · rw [unsignedDegSimsek_three_right]; norm_num; ring
  · rw [unsignedDegSimsek_four_right]; norm_num; ring
  · exact unsignedDegSimsek_three_left_five_right α lam
  · exact unsignedDegSimsek_three_left_six_right α lam
  · omega

end AlgebraicCurves

section RationalPanels

/-- List of exact signed values `[degSimsek 0 3 α lam, ..., degSimsek 6 3 α lam]` over $\mathbb{Q}$
for $k = 3$ and $0 \le n \le 6$. -/
def fig1Values (α lam : ℚ) : List ℚ :=
  (List.range 7).map fun n ↦ degSimsek n 3 α lam

/-- Definitional unfolding of `fig1Values`. -/
theorem fig1Values_def (α lam : ℚ) :
    fig1Values α lam = (List.range 7).map fun n ↦ degSimsek n 3 α lam :=
  rfl

/-- List of exact unsigned-Stirling values
`[unsignedDegSimsek 0 3 α lam, ..., unsignedDegSimsek 6 3 α lam]` over $\mathbb{Q}$ for $k = 3$
and $0 \le n \le 6$. -/
def fig1UnsignedValues (α lam : ℚ) : List ℚ :=
  (List.range 7).map fun n ↦ unsignedDegSimsek n 3 α lam

/-- Definitional unfolding of `fig1UnsignedValues`. -/
theorem fig1UnsignedValues_def (α lam : ℚ) :
    fig1UnsignedValues α lam = (List.range 7).map fun n ↦ unsignedDegSimsek n 3 α lam :=
  rfl

/-- List of exact signed values `[degSimsek 3 0 α lam, ..., degSimsek 3 6 α lam]` over $\mathbb{Q}$
for $n = 3$ and $0 \le k \le 6$. -/
def fig2Values (α lam : ℚ) : List ℚ :=
  (List.range 7).map fun k ↦ degSimsek 3 k α lam

/-- Definitional unfolding of `fig2Values`. -/
theorem fig2Values_def (α lam : ℚ) :
    fig2Values α lam = (List.range 7).map fun k ↦ degSimsek 3 k α lam :=
  rfl

/-- List of exact unsigned-Stirling values
`[unsignedDegSimsek 3 0 α lam, ..., unsignedDegSimsek 3 6 α lam]` over $\mathbb{Q}$ for $n = 3$
and $0 \le k \le 6$. -/
def fig2UnsignedValues (α lam : ℚ) : List ℚ :=
  (List.range 7).map fun k ↦ unsignedDegSimsek 3 k α lam

/-- Definitional unfolding of `fig2UnsignedValues`. -/
theorem fig2UnsignedValues_def (α lam : ℚ) :
    fig2UnsignedValues α lam = (List.range 7).map fun k ↦ unsignedDegSimsek 3 k α lam :=
  rfl

private lemma fig1Values_eval (α lam : ℚ) :
    fig1Values α lam =
      [degSimsek 0 3 α lam, degSimsek 1 3 α lam, degSimsek 2 3 α lam,
        degSimsek 3 3 α lam, degSimsek 4 3 α lam, degSimsek 5 3 α lam,
        degSimsek 6 3 α lam] :=
  rfl

private lemma fig1UnsignedValues_eval (α lam : ℚ) :
    fig1UnsignedValues α lam =
      [unsignedDegSimsek 0 3 α lam, unsignedDegSimsek 1 3 α lam, unsignedDegSimsek 2 3 α lam,
        unsignedDegSimsek 3 3 α lam, unsignedDegSimsek 4 3 α lam, unsignedDegSimsek 5 3 α lam,
        unsignedDegSimsek 6 3 α lam] :=
  rfl

private lemma fig2Values_eval (α lam : ℚ) :
    fig2Values α lam =
      [degSimsek 3 0 α lam, degSimsek 3 1 α lam, degSimsek 3 2 α lam,
        degSimsek 3 3 α lam, degSimsek 3 4 α lam, degSimsek 3 5 α lam,
        degSimsek 3 6 α lam] :=
  rfl

private lemma fig2UnsignedValues_eval (α lam : ℚ) :
    fig2UnsignedValues α lam =
      [unsignedDegSimsek 3 0 α lam, unsignedDegSimsek 3 1 α lam, unsignedDegSimsek 3 2 α lam,
        unsignedDegSimsek 3 3 α lam, unsignedDegSimsek 3 4 α lam, unsignedDegSimsek 3 5 α lam,
        unsignedDegSimsek 3 6 α lam] :=
  rfl

/-- Exact 7-point rational curve values ($0 \le n \le 6$) for all 12 parameter pairs
$(\alpha, \lambda)$ in the fixed-$k = 3$ comparative panels, under both `degSimsek` and
`unsignedDegSimsek`. -/
theorem fig1_panel_curves_eq :
    (fig1Values 1 1 = [0, 1 / 3, 4 / 3, 13 / 3, 40 / 3, 121 / 3, 364 / 3] ∧
     fig1UnsignedValues 1 1 = [4, 13 / 3, 22 / 3, 43 / 3, 94 / 3, 223 / 3, 562 / 3]) ∧
    (fig1Values 1 2 = [1, 11 / 3, 35 / 3, 107 / 3, 323 / 3, 971 / 3, 2915 / 3] ∧
     fig1UnsignedValues 1 2 = [10, 47 / 3, 95 / 3, 215 / 3, 527 / 3, 1367 / 3, 3695 / 3]) ∧
    (fig1Values 1 3 = [4, 13, 40, 121, 364, 1093, 3280] ∧
     fig1UnsignedValues 1 3 = [20, 37, 82, 199, 514, 1387, 3862]) ∧
    (fig1Values 1 4 = [10, 94 / 3, 286 / 3, 862 / 3, 2590 / 3, 7774 / 3, 23326 / 3] ∧
     fig1UnsignedValues 1 4 = [35, 214 / 3, 502 / 3, 1270 / 3, 3382 / 3, 9334 / 3, 26422 / 3]) ∧
    (fig1Values 2 1 = [0, -2 / 3, -2 / 3, 1 / 3, 16 / 3, 73 / 3, 268 / 3] ∧
     fig1UnsignedValues 2 1 = [8, 22 / 3, 34 / 3, 61 / 3, 124 / 3, 277 / 3, 664 / 3]) ∧
    (fig1Values 2 2 = [-1 / 2, -1 / 3, 11 / 3, 59 / 3, 227 / 3, 779 / 3, 2531 / 3] ∧
     fig1UnsignedValues 2 2 = [35 / 2, 71 / 3, 131 / 3, 275 / 3, 635 / 3, 1571 / 3, 4091 / 3]) ∧
    (fig1Values 2 3 = [0, 4, 22, 85, 292, 949, 2992] ∧
     fig1UnsignedValues 2 3 = [32, 52, 106, 241, 592, 1537, 4156]) ∧
    (fig1Values 2 4 = [5 / 2, 46 / 3, 190 / 3, 670 / 3, 2206 / 3, 7006 / 3, 21790 / 3] ∧
     fig1UnsignedValues 2 4 =
       [105 / 2, 286 / 3, 622 / 3, 1486 / 3, 3790 / 3, 10126 / 3, 27982 / 3]) ∧
    (fig1Values (1 / 2) 1 = [1 / 2, 13 / 12, 31 / 12, 79 / 12, 211 / 12, 583 / 12, 1651 / 12] ∧
     fig1UnsignedValues (1 / 2) 1 =
       [5 / 2, 37 / 12, 67 / 12, 139 / 12, 319 / 12, 787 / 12, 2047 / 12]) ∧
    (fig1Values 3 1 = [4 / 3, -1, -2, -3, -2, 9, 58] ∧
     fig1UnsignedValues 3 1 = [40 / 3, 11, 16, 27, 52, 111, 256]) ∧
    (fig1Values (1 / 2) 2 = [5 / 2, 37 / 6, 97 / 6, 265 / 6, 745 / 6, 2137 / 6, 6217 / 6] ∧
     fig1UnsignedValues (1 / 2) 2 =
       [7, 73 / 6, 157 / 6, 373 / 6, 949 / 6, 2533 / 6, 6997 / 6]) ∧
    (fig1Values 3 2 = [0, -3, -3, 5, 45, 197, 717] ∧
     fig1UnsignedValues 3 2 = [27, 33, 57, 113, 249, 593, 1497]) := by
  simp only [fig1Values_eval, fig1UnsignedValues_eval, degSimsek_three_right,
    unsignedDegSimsek_three_right]
  norm_num

/-- Exact 7-point rational curve values ($0 \le k \le 6$) for all 12 parameter pairs
$(\alpha, \lambda)$ in the fixed-$n = 3$ comparative panels, under both `degSimsek` and
`unsignedDegSimsek`. -/
theorem fig2_panel_curves_eq :
    (fig2Values 1 1 = [0, 1, 9 / 2, 13 / 3, 1 / 6, -13 / 60, 17 / 120] ∧
     fig2UnsignedValues 1 1 = [0, 1, 11 / 2, 43 / 3, 83 / 3, 909 / 20, 8107 / 120]) ∧
    (fig2Values 1 2 = [0, 2, 17, 107 / 3, 47 / 2, 9 / 10, -5 / 6] ∧
     fig2UnsignedValues 1 2 = [0, 2, 19, 215 / 3, 367 / 2, 3789 / 10, 2047 / 3]) ∧
    (fig2Values 1 3 = [0, 3, 75 / 2, 121, 305 / 2, 1407 / 20, 53 / 40] ∧
     fig2UnsignedValues 1 3 = [0, 3, 81 / 2, 199, 631, 31187 / 20, 131143 / 40]) ∧
    (fig2Values 1 4 = [0, 4, 66, 862 / 3, 1601 / 3, 6917 / 15, 786 / 5] ∧
     fig2UnsignedValues 1 4 = [0, 4, 70, 1270 / 3, 4793 / 3, 22939 / 5, 165103 / 15]) ∧
    (fig2Values 2 1 = [0, 1, 4, 1 / 3, -4 / 3, 11 / 5, -17 / 5] ∧
     fig2UnsignedValues 2 1 = [0, 1, 6, 61 / 3, 170 / 3, 2153 / 15, 5159 / 15]) ∧
    (fig2Values 2 2 = [0, 2, 16, 59 / 3, -10, 123 / 20, -11 / 3] ∧
     fig2UnsignedValues 2 2 = [0, 2, 20, 275 / 3, 316, 18843 / 20, 15451 / 6]) ∧
    (fig2Values 2 3 = [0, 3, 36, 85, 16, -127 / 5, 151 / 5] ∧
     fig2UnsignedValues 2 3 = [0, 3, 42, 241, 982, 16713 / 5, 50961 / 5]) ∧
    (fig2Values 2 4 = [0, 4, 64, 670 / 3, 548 / 3, -717 / 10, 518 / 15] ∧
     fig2UnsignedValues 2 4 = [0, 4, 72, 1486 / 3, 6968 / 3, 265849 / 30, 446083 / 15]) ∧
    (fig2Values (1 / 2) 1 = [0, 1, 19 / 4, 79 / 12, 355 / 96, 61 / 80, 1 / 960] ∧
     fig2UnsignedValues (1 / 2) 1 =
       [0, 1, 21 / 4, 139 / 12, 1657 / 96, 4913 / 240, 6687 / 320]) ∧
    (fig2Values 3 1 = [0, 1, 7 / 2, -3, 10 / 3, -233 / 60, 149 / 40] ∧
     fig2UnsignedValues 3 1 = [0, 1, 13 / 2, 27, 587 / 6, 19987 / 60, 43839 / 40]) ∧
    (fig2Values (1 / 2) 2 = [0, 2, 35 / 2, 265 / 6, 821 / 16, 2487 / 80, 1855 / 192] ∧
     fig2UnsignedValues (1 / 2) 2 =
       [0, 2, 37 / 2, 373 / 6, 2095 / 16, 16707 / 80, 53069 / 192]) ∧
    (fig2Values 3 2 = [0, 2, 15, 5, -33 / 2, 369 / 10, -81] ∧
     fig2UnsignedValues 3 2 = [0, 2, 21, 113, 975 / 2, 18909 / 10, 13797 / 2]) := by
  simp only [fig2Values_eval, fig2UnsignedValues_eval,
    degSimsek_zero_right, degSimsek_one_right, degSimsek_two_right,
    degSimsek_three_right, degSimsek_four_right,
    degSimsek_three_left_five_right, degSimsek_three_left_six_right,
    unsignedDegSimsek_zero_right, unsignedDegSimsek_one_right, unsignedDegSimsek_two_right,
    unsignedDegSimsek_three_right, unsignedDegSimsek_four_right,
    unsignedDegSimsek_three_left_five_right, unsignedDegSimsek_three_left_six_right]
  norm_num

/-- Sign discrepancy on the fixed-$k = 3, \lambda = 1$ panel: at $\alpha = 3$, the signed
numbers `degSimsek 1 3 3 1 = -1 < 0` and `degSimsek 3 3 3 1 = -3 < 0` are negative, whereas
`unsignedDegSimsek 1 3 3 1 = 11` and `unsignedDegSimsek 3 3 3 1 = 27` are positive. -/
theorem fig1b_sign_discrepancy :
    degSimsek 1 3 (3 : ℚ) 1 = -1 ∧
    degSimsek 1 3 (3 : ℚ) 1 < 0 ∧
    unsignedDegSimsek 1 3 (3 : ℚ) 1 = 11 ∧
    degSimsek 3 3 (3 : ℚ) 1 = -3 ∧
    degSimsek 3 3 (3 : ℚ) 1 < 0 ∧
    unsignedDegSimsek 3 3 (3 : ℚ) 1 = 27 := by
  simp only [degSimsek_three_right, unsignedDegSimsek_three_right]
  norm_num

/-- Sign discrepancy on the fixed-$n = 3, \lambda = 1$ panel: at $(k, \alpha) = (3, 3)$, $(5, 1)$,
and $(6, 2)$, `degSimsek` takes negative values ($-3$, $-13 / 60$, $-17 / 5$), whereas
`unsignedDegSimsek` takes positive values ($27$, $909 / 20$, $5159 / 15$), and at
$(k, \alpha) = (6, 1)$ `degSimsek 3 6 1 1 = 17 / 120` differs from
`unsignedDegSimsek 3 6 1 1 = 8107 / 120`. -/
theorem fig2b_sign_discrepancy :
    degSimsek 3 3 (3 : ℚ) 1 = -3 ∧
    degSimsek 3 3 (3 : ℚ) 1 < 0 ∧
    unsignedDegSimsek 3 3 (3 : ℚ) 1 = 27 ∧
    degSimsek 3 5 (1 : ℚ) 1 = -13 / 60 ∧
    degSimsek 3 5 (1 : ℚ) 1 < 0 ∧
    unsignedDegSimsek 3 5 (1 : ℚ) 1 = 909 / 20 ∧
    degSimsek 3 6 (2 : ℚ) 1 = -17 / 5 ∧
    degSimsek 3 6 (2 : ℚ) 1 < 0 ∧
    unsignedDegSimsek 3 6 (2 : ℚ) 1 = 5159 / 15 ∧
    degSimsek 3 6 (1 : ℚ) 1 = 17 / 120 ∧
    unsignedDegSimsek 3 6 (1 : ℚ) 1 = 8107 / 120 := by
  simp only [degSimsek_three_right, unsignedDegSimsek_three_right,
    degSimsek_three_left_five_right, unsignedDegSimsek_three_left_five_right,
    degSimsek_three_left_six_right, unsignedDegSimsek_three_left_six_right]
  norm_num

end RationalPanels

end FiguresAndDiscrepancies

/-! ### 5. Non-vacuity and separation witness -/

section Witness

/-- Non-vacuity and sign-separation witness on $\mathbb{Q}$ and $\mathbb{Q}[X]$: exhibits
nontriviality of $\mathbb{Q}$ and $\mathbb{Q}[X]$, exact polynomial evaluations and separation
in $\mathbb{Q}[X]$, and concrete rational evaluations and sign separation in $\mathbb{Q}$. -/
theorem exists_degSimsek_tables_witness :
    Nontrivial ℚ ∧ Nontrivial ℚ[X] ∧
      degSimsek 1 2 (Polynomial.X : ℚ[X]) 1 =
        algebraMap ℚ ℚ[X] (1 / 2) * (4 - Polynomial.X) ∧
      reportedTable1 1 2 (Polynomial.X : ℚ[X]) =
        algebraMap ℚ ℚ[X] (1 / 2) * (Polynomial.X + 4) ∧
      reportedTable1 1 2 (Polynomial.X : ℚ[X]) ≠
        degSimsek 1 2 (Polynomial.X : ℚ[X]) 1 ∧
      degSimsek 0 2 (1 : ℚ[X]) (Polynomial.X : ℚ[X]) =
        algebraMap ℚ ℚ[X] (1 / 2) * (Polynomial.X ^ 2 + Polynomial.X) ∧
      degSimsek 4 4 (1 : ℚ) 1 = 10 / 3 ∧
      reportedTable3 4 4 = 419 / 6 ∧
      degSimsek 3 5 (1 : ℚ) 1 = -13 / 60 ∧
      unsignedDegSimsek 3 5 (1 : ℚ) 1 = 909 / 20 := by
  have hpoly1 : degSimsek 1 2 (Polynomial.X : ℚ[X]) 1 =
      algebraMap ℚ ℚ[X] (1 / 2) * (4 - Polynomial.X) := by
    rw [degSimsek_two_right]
    norm_num
    ring
  have hrep1 : reportedTable1 1 2 (Polynomial.X : ℚ[X]) =
      algebraMap ℚ ℚ[X] (1 / 2) * (Polynomial.X + 4) := rfl
  have hsep_poly : reportedTable1 1 2 (Polynomial.X : ℚ[X]) ≠
      degSimsek 1 2 (Polynomial.X : ℚ[X]) 1 := by
    intro heq
    rw [hrep1, hpoly1] at heq
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 1) heq
    simp [Polynomial.algebraMap_eq] at hc
    norm_num at hc
  have hpoly2 : degSimsek 0 2 (1 : ℚ[X]) (Polynomial.X : ℚ[X]) =
      algebraMap ℚ ℚ[X] (1 / 2) * (Polynomial.X ^ 2 + Polynomial.X) := by
    rw [degSimsek_two_right]
    norm_num
  have htab3 : reportedTable3 4 4 = 419 / 6 := rfl
  refine ⟨inferInstance, inferInstance, hpoly1, hrep1, hsep_poly, hpoly2, ?_, htab3, ?_, ?_⟩
  · rw [degSimsek_four_right]
    norm_num
  · rw [degSimsek_three_left_five_right]
    norm_num
  · rw [unsignedDegSimsek_three_left_five_right]
    norm_num

end Witness

end Papers.arxiv_2508_11720
