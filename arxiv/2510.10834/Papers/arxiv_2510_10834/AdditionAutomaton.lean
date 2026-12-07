module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "The Tribonacci constant
   and finite automata", arXiv:2510.10834 (v2), https://arxiv.org/abs/2510.10834v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10834.AtomicAutomata
public import Papers.arxiv_2510_10834.KroneckerSign

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tribonacci Addition Pisot Carry Automaton and Section 4 Büchi Reductions

This module formalizes the Pisot carry finite automaton for Tribonacci addition and the Section 4
first-order Büchi reductions of Jeffrey Shallit, *The Tribonacci constant and finite automata*
(`arXiv:2510.10834v2`):

1. **Pisot carry automaton for Tribonacci addition** (`addCarryStep`, `carryLpsi`, `carryLalpha`,
   `tribAddDFA`, `isTribonacciRecognizable_add`):
   - the 3-step integer carry recurrence `addCarryStep` and its exact MSB-first invariant
     `addCarryStep_foldl_invariant`,
   - Pisot expansion along $\psi > 1$ (`carryLpsi`) and contraction along $|\alpha| < 3 / 4$
     (`carryLalpha`), showing that every prefix carry on a zero-sum path lies in $[-20, 20]^3$,
   - the explicit finite-state DFA `tribAddDFA` over `Fin 3 → Bool` recognizing
     `tribTupleLanguage {v : Fin 3 → ℕ | v 0 + v 1 = v 2}`.
2. **Section 4 reductions between $a(n)$, $b(n)$, and $c(n)$**
   (`isTribonacciRecognizable_succ`, `isTribonacciRecognizable_add_two`,
   `IsTribonacciAutomatic.isTribonacciAutomatic_cSeq_of_bSeq`,
   `IsTribonacciSynchronized.isTribonacciAutomatic_bSeq`):
   - shift and recoding: if $b(n)$ is Tribonacci-automatic, then $c(n)$ is Tribonacci-automatic,
   - Büchi reduction: if $a(n) = \lfloor \psi n \rfloor$ is Tribonacci-synchronized, then $b(n)$
     (and hence $c(n)$) is Tribonacci-automatic.

## Source correspondence

* `trib2.tex`, Section 3 (lines 134–159), Section 4
  (lines 177–193), and Section 5 (lines 284–304, `arXiv:2510.10834v2`).
-/

public section

namespace Papers.arxiv_2510_10834

/-! ### 1. Pisot Carry Automaton for Tribonacci Addition (`tribAddDFA`) -/

/-- Signed digit combination $a_0 + a_1 - a_2 \in \{-1, 0, 1, 2\}$ of a 3-track input symbol
$a \in \{\mathrm{false}, \mathrm{true}\}^3$. -/
def addDigitDelta (a : Fin 3 → Bool) : ℤ :=
  (if a 0 then 1 else 0) + (if a 1 then 1 else 0) - (if a 2 then 1 else 0)

private lemma abs_addDigitDelta_le_two (a : Fin 3 → Bool) :
    |(addDigitDelta a : ℝ)| ≤ 2 := by
  unfold addDigitDelta
  cases a 0 <;> cases a 1 <;> cases a 2 <;> norm_num

private lemma norm_addDigitDelta_complex_le_two (a : Fin 3 → Bool) :
    ‖(addDigitDelta a : ℂ)‖ ≤ 2 := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  exact abs_addDigitDelta_le_two a

/-- One-step MSB-first integer carry transition for Tribonacci addition:
$(c_2, c_1, c_0) \mapsto (c_2 + c_1 + a_0 + a_1 - a_2,\, c_2 + c_0,\, c_2)$. -/
def addCarryStep (c : ℤ × ℤ × ℤ) (a : Fin 3 → Bool) : ℤ × ℤ × ℤ :=
  (c.1 + c.2.1 + addDigitDelta a, c.1 + c.2.2, c.1)

/-- **Fundamental invariant of the Tribonacci addition carry recurrence**:
For any initial carry triple $c = (c_2, c_1, c_0) \in \mathbb{Z}^3$ and any 3-track word
$w \in (\{0, 1\}^3)^*$ of length $m$, the carry $c' = w.\mathrm{foldl}(\mathrm{addCarryStep}, c)$
satisfies
$c'_2 + c'_1 = c_2 T_{m+2} + c_1 T_{m+1} + c_0 T_m +
  \mathrm{eval}(w_0) + \mathrm{eval}(w_1) - \mathrm{eval}(w_2)$. -/
theorem addCarryStep_foldl_invariant (c : ℤ × ℤ × ℤ) (w : List (Fin 3 → Bool)) :
    (w.foldl addCarryStep c).1 + (w.foldl addCarryStep c).2.1 =
      c.1 * (tribonacci (w.length + 2) : ℤ) +
        c.2.1 * (tribonacci (w.length + 1) : ℤ) +
        c.2.2 * (tribonacci w.length : ℤ) +
        (evalTribTuple w 0 : ℤ) + (evalTribTuple w 1 : ℤ) - (evalTribTuple w 2 : ℤ) := by
  induction w generalizing c with
  | nil =>
    simp [evalTribTuple_apply, evalTribWord_def, List.tribVal_nil]
  | cons a u ih =>
    rw [List.foldl_cons, ih (addCarryStep c a)]
    simp only [addCarryStep, addDigitDelta, List.length_cons, evalTribTuple_apply, evalTribWord_def,
      List.map_cons, List.tribVal_cons, List.length_map]
    have hrec : (tribonacci (u.length + 1 + 2) : ℤ) =
        (tribonacci (u.length + 2) : ℤ) + (tribonacci (u.length + 1) : ℤ) +
          (tribonacci u.length : ℤ) := by
      exact_mod_cast tribonacci_add_three u.length
    have hbit (b : Bool) :
        (if b then ((u.length + 2).trib : ℤ) else 0) =
          (if b then (1 : ℤ) else 0) * (tribonacci (u.length + 2) : ℤ) := by
      cases b <;> simp [tribonacci_def]
    push_cast
    rw [hbit (a 0), hbit (a 1), hbit (a 2)]
    linear_combination -c.1 * hrec

/-- Special case of `addCarryStep_foldl_invariant` from the zero carry $(0, 0, 0)$. -/
theorem addCarryStep_foldl_zero_eq (w : List (Fin 3 → Bool)) :
    (w.foldl addCarryStep (0, 0, 0)).1 + (w.foldl addCarryStep (0, 0, 0)).2.1 =
      (evalTribTuple w 0 : ℤ) + (evalTribTuple w 1 : ℤ) - (evalTribTuple w 2 : ℤ) := by
  simpa using addCarryStep_foldl_invariant (0, 0, 0) w

/-- Dominant Pisot functional $L_\psi(c_2, c_1, c_0) = c_2 \psi^2 + c_1 \psi + c_0 \in \mathbb{R}$
on integer carry triples. -/
noncomputable def carryLpsi (c : ℤ × ℤ × ℤ) : ℝ :=
  (c.1 : ℝ) * psi ^ 2 + (c.2.1 : ℝ) * psi + (c.2.2 : ℝ)

/-- Conjugate complex functional $L_\alpha(c_2, c_1, c_0) = c_2 \alpha^2 + c_1 \alpha + c_0 \in
\mathbb{C}$ on integer carry triples. -/
noncomputable def carryLalpha (c : ℤ × ℤ × ℤ) : ℂ :=
  (c.1 : ℂ) * alpha ^ 2 + (c.2.1 : ℂ) * alpha + (c.2.2 : ℂ)

/-- Multiplicative step identity for `carryLpsi`:
$L_\psi(\mathrm{addCarryStep}(c, a)) = \psi L_\psi(c) + (a_0 + a_1 - a_2)\psi^2$. -/
theorem carryLpsi_addCarryStep (c : ℤ × ℤ × ℤ) (a : Fin 3 → Bool) :
    carryLpsi (addCarryStep c a) =
      psi * carryLpsi c + (addDigitDelta a : ℝ) * psi ^ 2 := by
  unfold carryLpsi addCarryStep
  push_cast
  linear_combination -(c.1 : ℝ) * psi_cubed_sub

/-- Multiplicative step identity for `carryLalpha`:
$L_\alpha(\mathrm{addCarryStep}(c, a)) = \alpha L_\alpha(c) + (a_0 + a_1 - a_2)\alpha^2$. -/
theorem carryLalpha_addCarryStep (c : ℤ × ℤ × ℤ) (a : Fin 3 → Bool) :
    carryLalpha (addCarryStep c a) =
      alpha * carryLalpha c + (addDigitDelta a : ℂ) * alpha ^ 2 := by
  unfold carryLalpha addCarryStep
  push_cast
  linear_combination -(c.1 : ℂ) * alpha_cubed_sub

/-- **Forward contraction of `carryLalpha`**: since $|\alpha| < 3 / 4$ and
$|a_0 + a_1 - a_2| \le 2$, the closed ball $\|L_\alpha(c)\| \le 5$ is invariant under
`addCarryStep`. -/
theorem norm_carryLalpha_addCarryStep_le_five {c : ℤ × ℤ × ℤ} (hc : ‖carryLalpha c‖ ≤ 5)
    (a : Fin 3 → Bool) :
    ‖carryLalpha (addCarryStep c a)‖ ≤ 5 := by
  rw [carryLalpha_addCarryStep]
  have htri :
      ‖alpha * carryLalpha c + (addDigitDelta a : ℂ) * alpha ^ 2‖ ≤
        ‖alpha‖ * ‖carryLalpha c‖ + ‖(addDigitDelta a : ℂ)‖ * ‖alpha‖ ^ 2 := by
    calc
      ‖alpha * carryLalpha c + (addDigitDelta a : ℂ) * alpha ^ 2‖ ≤
          ‖alpha * carryLalpha c‖ + ‖(addDigitDelta a : ℂ) * alpha ^ 2‖ :=
        norm_add_le _ _
      _ = ‖alpha‖ * ‖carryLalpha c‖ + ‖(addDigitDelta a : ℂ)‖ * ‖alpha‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow]
  have ha : ‖alpha‖ ≤ 3 / 4 := norm_alpha_lt_three_fourths.le
  have ha_nn : 0 ≤ ‖alpha‖ := norm_nonneg alpha
  have hd : ‖(addDigitDelta a : ℂ)‖ ≤ 2 := norm_addDigitDelta_complex_le_two a
  have hsq : ‖alpha‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- For any carry $c$ with $\|L_\alpha(c)\| \le 5$ and any word $w$, the folded carry satisfies
$\|L_\alpha(w.\mathrm{foldl}(\mathrm{addCarryStep}, c))\| \le 5$. -/
theorem norm_carryLalpha_foldl_le_five {c : ℤ × ℤ × ℤ} (hc : ‖carryLalpha c‖ ≤ 5)
    (w : List (Fin 3 → Bool)) :
    ‖carryLalpha (w.foldl addCarryStep c)‖ ≤ 5 := by
  induction w generalizing c with
  | nil => exact hc
  | cons a u ih => exact ih (norm_carryLalpha_addCarryStep_le_five hc a)

/-- **Forward Pisot trap for `carryLpsi`**: since $\psi > 1.83928$ and $\psi < 1.83929$, any carry
$c$ with $|L_\psi(c)| > 9$ satisfies $|L_\psi(\mathrm{addCarryStep}(c, a))| > 9$. -/
theorem nine_lt_abs_carryLpsi_addCarryStep {c : ℤ × ℤ × ℤ} (hc : 9 < |carryLpsi c|)
    (a : Fin 3 → Bool) :
    9 < |carryLpsi (addCarryStep c a)| := by
  rw [carryLpsi_addCarryStep]
  have htri :
      |psi * carryLpsi c| - |(addDigitDelta a : ℝ) * psi ^ 2| ≤
        |psi * carryLpsi c + (addDigitDelta a : ℝ) * psi ^ 2| := by
    have := abs_sub_abs_le_abs_sub (psi * carryLpsi c) (-(addDigitDelta a : ℝ) * psi ^ 2)
    simpa [sub_neg_eq_add, abs_neg] using this
  have h1 : |psi * carryLpsi c| = psi * |carryLpsi c| := by
    rw [abs_mul, abs_of_pos psi_pos]
  have h2 : |(addDigitDelta a : ℝ) * psi ^ 2| ≤ 2 * psi ^ 2 := by
    rw [abs_mul, abs_of_pos (pow_pos psi_pos 2)]
    exact mul_le_mul_of_nonneg_right (abs_addDigitDelta_le_two a) (sq_nonneg psi)
  have hpsi1 := psi_gt_183928
  have hpsi2 := psi_lt_183929
  nlinarith

/-- If $|L_\psi(c)| > 9$, then $|L_\psi(w.\mathrm{foldl}(\mathrm{addCarryStep}, c))| > 9$ for every
continuation word $w$. -/
theorem nine_lt_abs_carryLpsi_foldl {c : ℤ × ℤ × ℤ} (hc : 9 < |carryLpsi c|)
    (w : List (Fin 3 → Bool)) :
    9 < |carryLpsi (w.foldl addCarryStep c)| := by
  induction w generalizing c with
  | nil => exact hc
  | cons a u ih => exact ih (nine_lt_abs_carryLpsi_addCarryStep hc a)

/-- **Binet relation on carry triples**:
$c_2 + c_1 = \mathrm{Re}(c_1) L_\psi(c) + 2 \mathrm{Re}(c_2 L_\alpha(c))$. -/
theorem carry_sum_eq_binet (c : ℤ × ℤ × ℤ) :
    (c.1 : ℝ) + (c.2.1 : ℝ) =
      c1.re * carryLpsi c + 2 * (c2 * carryLalpha c).re := by
  have hb0 := tribonacci_binet_real 0
  have hb1 := tribonacci_binet_real 1
  have hb2 := tribonacci_binet_real 2
  simp only [tribonacci_zero, tribonacci_one, tribonacci_two, Nat.cast_zero, Nat.cast_one,
    pow_zero, pow_one, mul_one] at hb0 hb1 hb2
  have hre :
      (c2 * carryLalpha c).re =
        (c.1 : ℝ) * (c2 * alpha ^ 2).re +
          (c.2.1 : ℝ) * (c2 * alpha).re + (c.2.2 : ℝ) * c2.re := by
    unfold carryLalpha
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im]
    ring
  unfold carryLpsi
  linear_combination (c.1 : ℝ) * hb2 + (c.2.1 : ℝ) * hb1 + (c.2.2 : ℝ) * hb0 - 2 * hre

private lemma c1_re_gt_33_div_100 : (33 : ℝ) / 100 < c1.re := by
  rw [c1_re_eq]
  have h1 := psi_gt_183928
  have h2 := psi_lt_183929
  have hden : 0 < 3 * psi ^ 2 - 2 * psi - 1 := by nlinarith
  rw [lt_div_iff₀ hden]
  nlinarith

private lemma norm_c2_lt_28_div_100 : ‖c2‖ < (28 : ℝ) / 100 := by
  have hprod : ‖c2‖ * ‖(psi : ℂ) - alpha‖ < 61 / 100 := by
    simpa [norm_mul] using norm_c2_mul_psi_sub_alpha_lt
  have hre_le : ((psi : ℂ) - alpha).re ≤ ‖(psi : ℂ) - alpha‖ :=
    Complex.re_le_norm ((psi : ℂ) - alpha)
  have hre_val : (9 : ℝ) / 4 < ((psi : ℂ) - alpha).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, alpha_re]
    linarith [psi_gt_183928]
  have hnorm_nn : 0 ≤ ‖c2‖ := norm_nonneg c2
  nlinarith

/-- Any carry triple $c$ satisfying the acceptance condition $c_2 + c_1 = 0$ and the contraction
bound $\|L_\alpha(c)\| \le 5$ satisfies $|L_\psi(c)| \le 9$. -/
theorem abs_carryLpsi_le_nine_of_add_eq_zero {c : ℤ × ℤ × ℤ}
    (hsum : c.1 + c.2.1 = 0) (ha : ‖carryLalpha c‖ ≤ 5) :
    |carryLpsi c| ≤ 9 := by
  have hsum_r : (c.1 : ℝ) + (c.2.1 : ℝ) = 0 := by exact_mod_cast hsum
  have hbinet := carry_sum_eq_binet c
  rw [hsum_r] at hbinet
  have hprod : |c1.re * carryLpsi c| = 2 * |(c2 * carryLalpha c).re| := by
    have h1 : c1.re * carryLpsi c = -(2 * (c2 * carryLalpha c).re) := by linarith
    rw [h1, abs_neg, abs_mul, abs_of_pos zero_lt_two]
  rw [abs_mul, abs_of_pos c1_re_pos] at hprod
  have hre_le : |(c2 * carryLalpha c).re| ≤ ‖c2‖ * ‖carryLalpha c‖ := by
    simpa [norm_mul] using Complex.abs_re_le_norm (c2 * carryLalpha c)
  have hc1 := c1_re_gt_33_div_100
  have hc2 := norm_c2_lt_28_div_100
  have habs_nn : 0 ≤ |carryLpsi c| := abs_nonneg _
  have hnorm_nn : 0 ≤ ‖carryLalpha c‖ := norm_nonneg _
  nlinarith

private lemma alpha_sq_re : (alpha ^ 2).re = (-psi ^ 2 + 3) / 2 := by
  have h := congrArg Complex.re alpha_quad_eq_zero
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, alpha_re, Complex.zero_re] at h
  linear_combination h

private lemma alpha_sq_im : (alpha ^ 2).im = -(psi - 1) * alpha.im := by
  have h := congrArg Complex.im alpha_quad_eq_zero
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im] at h
  linarith

private lemma carryLalpha_re (c : ℤ × ℤ × ℤ) :
    (carryLalpha c).re =
      (c.1 : ℝ) * ((-psi ^ 2 + 3) / 2) +
        (c.2.1 : ℝ) * (-(psi - 1) / 2) + (c.2.2 : ℝ) := by
  unfold carryLalpha
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, alpha_sq_re, alpha_re]

private lemma carryLalpha_im (c : ℤ × ℤ × ℤ) :
    (carryLalpha c).im = ((c.2.1 : ℝ) - (psi - 1) * (c.1 : ℝ)) * alpha.im := by
  unfold carryLalpha
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, alpha_sq_im]
  ring

private lemma three_fifths_lt_abs_alpha_im : (3 : ℝ) / 5 < |alpha.im| := by
  rw [alpha_im, neg_div, abs_neg, abs_of_pos (div_pos tribDiscSqrt_pos zero_lt_two)]
  have hsq : (6 / 5 : ℝ) ^ 2 < tribDiscSqrt ^ 2 := by
    rw [tribDiscSqrt_sq]
    have h1 := psi_gt_183928
    have h2 := psi_lt_183929
    nlinarith
  have hlt : (6 : ℝ) / 5 < tribDiscSqrt := by
    nlinarith [tribDiscSqrt_pos]
  linarith

/-- **Coordinate box bound for non-trapped carries**:
Every integer carry triple $c = (c_2, c_1, c_0) \in \mathbb{Z}^3$ with $|L_\psi(c)| \le 9$ and
$\|L_\alpha(c)\| \le 5$ satisfies $|c_2| \le 20$, $|c_1| \le 20$, and $|c_0| \le 20$. -/
theorem abs_carry_coords_le_twenty {c : ℤ × ℤ × ℤ}
    (hpsi : |carryLpsi c| ≤ 9) (halpha : ‖carryLalpha c‖ ≤ 5) :
    |c.1| ≤ 20 ∧ |c.2.1| ≤ 20 ∧ |c.2.2| ≤ 20 := by
  have hre_abs : |(carryLalpha c).re| ≤ 5 :=
    (Complex.abs_re_le_norm (carryLalpha c)).trans halpha
  have him_abs : |(carryLalpha c).im| ≤ 5 :=
    (Complex.abs_im_le_norm (carryLalpha c)).trans halpha
  have him_eq :
      |(carryLalpha c).im| =
        |(c.2.1 : ℝ) - (psi - 1) * (c.1 : ℝ)| * |alpha.im| := by
    rw [carryLalpha_im, abs_mul]
  have haim := three_fifths_lt_abs_alpha_im
  have hdiff_nn : 0 ≤ |(c.2.1 : ℝ) - (psi - 1) * (c.1 : ℝ)| := abs_nonneg _
  have hdiff_le : |(c.2.1 : ℝ) - (psi - 1) * (c.1 : ℝ)| ≤ 25 / 3 := by
    nlinarith
  have hc1_id :
      (3 * psi ^ 2 - 2 * psi - 1) * (c.1 : ℝ) =
        carryLpsi c - (carryLalpha c).re -
          ((3 * psi - 1) / 2) * ((c.2.1 : ℝ) - (psi - 1) * (c.1 : ℝ)) := by
    unfold carryLpsi
    rw [carryLalpha_re]
    ring
  have hpsi1 := psi_gt_183928
  have hpsi2 := psi_lt_183929
  have hcoeff1 : 5 < 3 * psi ^ 2 - 2 * psi - 1 := by nlinarith
  have hcoeff2_pos : 0 < (3 * psi - 1) / 2 := by linarith
  have hcoeff2_lt : (3 * psi - 1) / 2 < 23 / 10 := by linarith
  have hc1_abs : |(3 * psi ^ 2 - 2 * psi - 1) * (c.1 : ℝ)| ≤ 199 / 6 := by
    rw [hc1_id]
    have h1 := abs_sub (carryLpsi c - (carryLalpha c).re)
      (((3 * psi - 1) / 2) * ((c.2.1 : ℝ) - (psi - 1) * (c.1 : ℝ)))
    have h2 := abs_sub (carryLpsi c) (carryLalpha c).re
    rw [abs_mul, abs_of_pos hcoeff2_pos] at h1
    nlinarith
  rw [abs_mul, abs_of_pos (by linarith : 0 < 3 * psi ^ 2 - 2 * psi - 1)] at hc1_abs
  have hc1_lt : |(c.1 : ℝ)| < 7 := by
    have : 0 ≤ |(c.1 : ℝ)| := abs_nonneg _
    nlinarith
  have hc21_lt : |(c.2.1 : ℝ)| < 16 := by
    have hid : (c.2.1 : ℝ) =
        (psi - 1) * (c.1 : ℝ) + ((c.2.1 : ℝ) - (psi - 1) * (c.1 : ℝ)) := by ring
    have htri := abs_add_le ((psi - 1) * (c.1 : ℝ)) ((c.2.1 : ℝ) - (psi - 1) * (c.1 : ℝ))
    have hpsi_sub : 0 < psi - 1 := sub_pos.mpr one_lt_psi
    rw [← hid, abs_mul, abs_of_pos hpsi_sub] at htri
    have : 0 ≤ |(c.1 : ℝ)| := abs_nonneg _
    nlinarith
  have hc22_lt : |(c.2.2 : ℝ)| < 20 := by
    have hid : (c.2.2 : ℝ) =
        (carryLalpha c).re +
          ((psi ^ 2 - 3) / 2) * (c.1 : ℝ) + ((psi - 1) / 2) * (c.2.1 : ℝ) := by
      linarith [carryLalpha_re c]
    have htri1 := abs_add_le ((carryLalpha c).re + ((psi ^ 2 - 3) / 2) * (c.1 : ℝ))
      (((psi - 1) / 2) * (c.2.1 : ℝ))
    have htri2 := abs_add_le (carryLalpha c).re (((psi ^ 2 - 3) / 2) * (c.1 : ℝ))
    rw [← hid] at htri1
    have hp1 : 0 < (psi ^ 2 - 3) / 2 := by nlinarith
    have hp1_lt : (psi ^ 2 - 3) / 2 < 1 / 5 := by nlinarith
    have hp2 : 0 < (psi - 1) / 2 := by linarith
    have hp2_lt : (psi - 1) / 2 < 1 / 2 := by linarith
    rw [abs_mul, abs_of_pos hp1] at htri2
    rw [abs_mul, abs_of_pos hp2] at htri1
    have : 0 ≤ |(c.1 : ℝ)| := abs_nonneg _
    have : 0 ≤ |(c.2.1 : ℝ)| := abs_nonneg _
    nlinarith
  have h1 : ((|c.1| : ℤ) : ℝ) ≤ ((20 : ℤ) : ℝ) := by
    rw [Int.cast_abs]; push_cast; linarith
  have h2 : ((|c.2.1| : ℤ) : ℝ) ≤ ((20 : ℤ) : ℝ) := by
    rw [Int.cast_abs]; push_cast; linarith
  have h3 : ((|c.2.2| : ℤ) : ℝ) ≤ ((20 : ℤ) : ℝ) := by
    rw [Int.cast_abs]; push_cast; linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- Finite state space of the Tribonacci addition carry automaton: either an integer carry triple
in $[-20, 20]^3$ encoded in `Fin 41 × Fin 41 × Fin 41`, or the rejecting trap state `none`. -/
abbrev AddCarryState : Type := Option (Fin 41 × Fin 41 × Fin 41)

/-- Decodes a finite state `q : Fin 41 × Fin 41 × Fin 41` into an integer carry triple in
$[-20, 20]^3$. -/
def decodeCarry (q : Fin 41 × Fin 41 × Fin 41) : ℤ × ℤ × ℤ :=
  ((q.1.val : ℤ) - 20, (q.2.1.val : ℤ) - 20, (q.2.2.val : ℤ) - 20)

/-- Encodes an integer carry triple $c \in \mathbb{Z}^3$ into `AddCarryState`, mapping triples in
$[-20, 20]^3$ to `some q` and all triples outside $[-20, 20]^3$ to `none`. -/
def encodeCarry (c : ℤ × ℤ × ℤ) : AddCarryState :=
  if h : |c.1| ≤ 20 ∧ |c.2.1| ≤ 20 ∧ |c.2.2| ≤ 20 then
    some (⟨(c.1 + 20).toNat, by have := abs_le.mp h.1; omega⟩,
          ⟨(c.2.1 + 20).toNat, by have := abs_le.mp h.2.1; omega⟩,
          ⟨(c.2.2 + 20).toNat, by have := abs_le.mp h.2.2; omega⟩)
  else
    none

private lemma encodeCarry_eq_some_of_box {c : ℤ × ℤ × ℤ}
    (h : |c.1| ≤ 20 ∧ |c.2.1| ≤ 20 ∧ |c.2.2| ≤ 20) :
    ∃ q : Fin 41 × Fin 41 × Fin 41, encodeCarry c = some q ∧ decodeCarry q = c := by
  refine ⟨(⟨(c.1 + 20).toNat, by have := abs_le.mp h.1; omega⟩,
           ⟨(c.2.1 + 20).toNat, by have := abs_le.mp h.2.1; omega⟩,
           ⟨(c.2.2 + 20).toNat, by have := abs_le.mp h.2.2; omega⟩),
          by simp [encodeCarry, h], ?_⟩
  have h1 := abs_le.mp h.1
  have h2 := abs_le.mp h.2.1
  have h3 := abs_le.mp h.2.2
  ext <;> dsimp [decodeCarry] <;> omega

private lemma decodeCarry_of_encodeCarry_eq_some {c : ℤ × ℤ × ℤ}
    {q : Fin 41 × Fin 41 × Fin 41} (hq : encodeCarry c = some q) :
    decodeCarry q = c := by
  have h : |c.1| ≤ 20 ∧ |c.2.1| ≤ 20 ∧ |c.2.2| ≤ 20 := by
    by_contra hnot
    simp [encodeCarry, hnot] at hq
  obtain ⟨q', hq', hdec⟩ := encodeCarry_eq_some_of_box h
  have heq : q' = q := Option.some.inj (hq'.symm.trans hq)
  rwa [← heq]

/-- Raw finite-state carry DFA for Tribonacci addition over `Fin 3 → Bool`. -/
def rawTribAddDFA : DFA (Fin 3 → Bool) AddCarryState where
  step
    | none, _ => none
    | some q, a => encodeCarry (addCarryStep (decodeCarry q) a)
  start := encodeCarry (0, 0, 0)
  accept := {s : AddCarryState | ∃ q, s = some q ∧ (decodeCarry q).1 + (decodeCarry q).2.1 = 0}

@[simp]
private lemma rawTribAddDFA_step_none (a : Fin 3 → Bool) :
    rawTribAddDFA.step none a = none := rfl

@[simp]
private lemma rawTribAddDFA_step_some (q : Fin 41 × Fin 41 × Fin 41) (a : Fin 3 → Bool) :
    rawTribAddDFA.step (some q) a = encodeCarry (addCarryStep (decodeCarry q) a) := rfl

private lemma rawTribAddDFA_evalFrom_none (w : List (Fin 3 → Bool)) :
    rawTribAddDFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a u ih => simpa [DFA.evalFrom_cons] using ih

private lemma decodeCarry_of_rawTribAddDFA_evalFrom_eq_some (c : ℤ × ℤ × ℤ)
    (w : List (Fin 3 → Bool)) {q : Fin 41 × Fin 41 × Fin 41}
    (h : rawTribAddDFA.evalFrom (encodeCarry c) w = some q) :
    decodeCarry q = w.foldl addCarryStep c := by
  induction w generalizing c with
  | nil => exact decodeCarry_of_encodeCarry_eq_some h
  | cons a u ih =>
    rcases hbox : encodeCarry c with _ | q₀
    · rw [hbox, DFA.evalFrom_cons, rawTribAddDFA_step_none, rawTribAddDFA_evalFrom_none] at h
      cases h
    · have hdec₀ : decodeCarry q₀ = c := decodeCarry_of_encodeCarry_eq_some hbox
      rw [hbox, DFA.evalFrom_cons, rawTribAddDFA_step_some, hdec₀] at h
      exact ih (addCarryStep c a) h

private lemma rawTribAddDFA_evalFrom_eq_some_of_bounds (c : ℤ × ℤ × ℤ)
    (w : List (Fin 3 → Bool)) (halpha : ‖carryLalpha c‖ ≤ 5)
    (hpsi_end : |carryLpsi (w.foldl addCarryStep c)| ≤ 9) :
    ∃ q : Fin 41 × Fin 41 × Fin 41,
      rawTribAddDFA.evalFrom (encodeCarry c) w = some q ∧
        decodeCarry q = w.foldl addCarryStep c := by
  induction w generalizing c with
  | nil =>
    simp only [List.foldl_nil] at hpsi_end ⊢
    exact encodeCarry_eq_some_of_box (abs_carry_coords_le_twenty hpsi_end halpha)
  | cons a u ih =>
    have hpsi_c : |carryLpsi c| ≤ 9 := by
      by_contra hgt
      push Not at hgt
      have htrap := nine_lt_abs_carryLpsi_foldl hgt (a :: u)
      linarith
    obtain ⟨q₀, hq₀, hdec₀⟩ :=
      encodeCarry_eq_some_of_box (abs_carry_coords_le_twenty hpsi_c halpha)
    rw [hq₀, DFA.evalFrom_cons, rawTribAddDFA_step_some, hdec₀]
    exact ih (addCarryStep c a) (norm_carryLalpha_addCarryStep_le_five halpha a) hpsi_end

private lemma rawTribAddDFA_mem_accepts_iff (w : List (Fin 3 → Bool)) :
    w ∈ rawTribAddDFA.accepts ↔
      evalTribTuple w 0 + evalTribTuple w 1 = evalTribTuple w 2 := by
  rw [DFA.mem_accepts]
  change (∃ q, rawTribAddDFA.evalFrom (encodeCarry (0, 0, 0)) w = some q ∧
    (decodeCarry q).1 + (decodeCarry q).2.1 = 0) ↔
    evalTribTuple w 0 + evalTribTuple w 1 = evalTribTuple w 2
  have hinv := addCarryStep_foldl_zero_eq w
  constructor
  · rintro ⟨q, heval, hsum⟩
    have hdec := decodeCarry_of_rawTribAddDFA_evalFrom_eq_some (0, 0, 0) w heval
    rw [hdec, hinv] at hsum
    omega
  · intro heq
    have hsum :
        (w.foldl addCarryStep (0, 0, 0)).1 + (w.foldl addCarryStep (0, 0, 0)).2.1 = 0 := by
      rw [hinv]; omega
    have ha0 : ‖carryLalpha (0, 0, 0)‖ ≤ 5 := by unfold carryLalpha; simp
    have ha_end : ‖carryLalpha (w.foldl addCarryStep (0, 0, 0))‖ ≤ 5 :=
      norm_carryLalpha_foldl_le_five ha0 w
    have hpsi_end : |carryLpsi (w.foldl addCarryStep (0, 0, 0))| ≤ 9 :=
      abs_carryLpsi_le_nine_of_add_eq_zero hsum ha_end
    obtain ⟨q, heval, hdec⟩ :=
      rawTribAddDFA_evalFrom_eq_some_of_bounds (0, 0, 0) w ha0 hpsi_end
    exact ⟨q, heval, by rwa [hdec]⟩

/-- Explicit finite-state DFA recognizing
`tribTupleLanguage {v : Fin 3 → ℕ | v 0 + v 1 = v 2}`. -/
def tribAddDFA : DFA (Fin 3 → Bool) (AddCarryState × (Fin 3 → Fin 4)) :=
  rawTribAddDFA.prodInter (tribTupleValidDFA 3)

/-- `tribAddDFA` accepts precisely the componentwise valid 3-track words whose evaluated components
$(x, y, z)$ satisfy $x + y = z$. -/
@[simp]
theorem tribAddDFA_accepts :
    tribAddDFA.accepts = tribTupleLanguage {v : Fin 3 → ℕ | v 0 + v 1 = v 2} := by
  ext w
  rw [tribAddDFA, DFA.mem_prodInter_accepts_iff, rawTribAddDFA_mem_accepts_iff,
    tribTupleValidDFA_accepts, mem_tribTupleLanguage_iff, and_comm]
  rfl

/-- **Tribonacci addition is recognizable by a finite automaton**:
The relation $\{(x, y, z) \in \mathbb{N}^3 \mid x + y = z\}$ is Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_add :
    IsTribonacciRecognizable {v : Fin 3 → ℕ | v 0 + v 1 = v 2} := by
  rw [isTribonacciRecognizable_def]
  exact ⟨AddCarryState × (Fin 3 → Fin 4), inferInstance, tribAddDFA, tribAddDFA_accepts⟩

/-! ### 2. Derived Recognizability Lemmas and Section 4 Reductions -/

/-- The successor relation $\{(x, y) \in \mathbb{N}^2 \mid x + 1 = y\}$ is
Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_succ :
    IsTribonacciRecognizable {v : Fin 2 → ℕ | v 0 + 1 = v 1} := by
  have h1 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 0 + x 2 = x 1} :=
    isTribonacciRecognizable_add.comap ![0, 2, 1]
  have h2 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 2 = 1} :=
    isTribonacciRecognizable_one.comap ![2]
  have hex := (h1.inter h2).ex
  convert hex using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨1, ?_, ?_⟩
    · simpa [Fin.snoc] using h
    · simp [Fin.snoc]
  · rintro ⟨y, hadd, hy⟩
    have hy1 : y = 1 := by simpa [Fin.snoc] using hy
    subst hy1
    simpa [Fin.snoc] using hadd

/-- The step-$2$ relation $\{(x, y) \in \mathbb{N}^2 \mid x + 2 = y\}$ is
Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_add_two :
    IsTribonacciRecognizable {v : Fin 2 → ℕ | v 0 + 2 = v 1} := by
  have h1 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 0 + 1 = x 2} :=
    isTribonacciRecognizable_succ.comap ![0, 2]
  have h2 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 2 + 1 = x 1} :=
    isTribonacciRecognizable_succ.comap ![2, 1]
  have hex := (h1.inter h2).ex
  convert hex using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨v 0 + 1, ?_, ?_⟩
    · simp [Fin.snoc]
    · have : (v 0 + 1) + 1 = v 1 := by omega
      simpa [Fin.snoc] using this
  · rintro ⟨y, hy1, hy2⟩
    have h0 : v 0 + 1 = y := by simpa [Fin.snoc] using hy1
    have h1' : y + 1 = v 1 := by simpa [Fin.snoc] using hy2
    omega

/-- Post-composing a Tribonacci-automatic sequence with any output map preserves
`IsTribonacciAutomatic`. -/
theorem IsTribonacciAutomatic.map {Δ₁ Δ₂ : Type*} {s : ℕ → Δ₁}
    (hs : IsTribonacciAutomatic s) (f : Δ₁ → Δ₂) :
    IsTribonacciAutomatic (fun n ↦ f (s n)) := by
  rw [isTribonacciAutomatic_def] at hs ⊢
  obtain ⟨σ, hσ, M, hM⟩ := hs
  exact ⟨σ, hσ, M.mapOutput f, fun n ↦ by simp [hM n]⟩

/-- Equivalence of `IsTribonacciAutomatic` between the $\mathbb{N}$-valued sequence `bNatSeq` and
the $\mathbb{Z}$-valued sequence `bSeq`. -/
theorem isTribonacciAutomatic_bNatSeq_iff_bSeq :
    IsTribonacciAutomatic bNatSeq ↔ IsTribonacciAutomatic bSeq := by
  constructor
  · intro h
    simpa [natCast_bNatSeq] using h.map (fun k : ℕ ↦ (k : ℤ))
  · intro h
    convert h.map Int.toNat using 1
    funext n
    exact bNatSeq_def n

/-- Equivalence of `IsTribonacciAutomatic` between the $\mathbb{N}$-valued sequence `cNatSeq` and
the $\mathbb{Z}$-valued sequence `cSeq`. -/
theorem isTribonacciAutomatic_cNatSeq_iff_cSeq :
    IsTribonacciAutomatic cNatSeq ↔ IsTribonacciAutomatic cSeq := by
  constructor
  · intro h
    simpa [natCast_cNatSeq] using h.map (fun k : ℕ ↦ (k : ℤ))
  · intro h
    convert h.map Int.toNat using 1
    funext n
    exact cNatSeq_def n

/-- **Shift and recoding reduction from $b(n)$ to $c(n)$** (Section 4, lines 188–191 of
`arXiv:2510.10834v2`):
Since $c(0) = 1$ and $c(m + 1) = b(m) + 1$, if $(b(n))_{n \ge 0}$ is Tribonacci-automatic then
$(c(n))_{n \ge 0}$ is Tribonacci-automatic. -/
theorem IsTribonacciAutomatic.isTribonacciAutomatic_cSeq_of_bSeq
    (hb : IsTribonacciAutomatic bSeq) :
    IsTribonacciAutomatic cSeq := by
  refine isTribonacciAutomatic_of_two_valued_of_isTribonacciRecognizable cSeq_eq_one_or_two ?_
  have hsucc : IsTribonacciRecognizable {x : Fin 2 → ℕ | x 1 + 1 = x 0} :=
    isTribonacciRecognizable_succ.comap ![1, 0]
  have hbfib : IsTribonacciRecognizable {x : Fin 2 → ℕ | bSeq (x 1) = 0} :=
    (hb.isTribonacciRecognizable_fiber 0).comap ![1]
  have hex : IsTribonacciRecognizable {v : Fin 1 → ℕ | ∃ m : ℕ, m + 1 = v 0 ∧ bSeq m = 0} := by
    convert (hsucc.inter hbfib).ex using 1
    ext v
    simp [Fin.snoc]
  have hunion := isTribonacciRecognizable_zero.union hex
  convert hunion using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  rcases eq_zero_or_pos (v 0) with h0 | hpos
  · simp [h0, cSeq_zero]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hm, cSeq_add_one_eq_bSeq_add_one]
    constructor
    · intro hc
      exact Or.inr ⟨m, rfl, by omega⟩
    · rintro (h0 | ⟨m', hm', hb0⟩)
      · omega
      · have : m' = m := by omega
        subst this
        omega

/-- Natural-number form of the shift/recoding reduction from `bNatSeq` to `cNatSeq`. -/
theorem IsTribonacciAutomatic.isTribonacciAutomatic_cNatSeq_of_bNatSeq
    (hb : IsTribonacciAutomatic bNatSeq) :
    IsTribonacciAutomatic cNatSeq :=
  isTribonacciAutomatic_cNatSeq_iff_cSeq.mpr
    ((isTribonacciAutomatic_bNatSeq_iff_bSeq.mp hb).isTribonacciAutomatic_cSeq_of_bSeq)

/-- **First-order Büchi reduction from $a(n) = \lfloor \psi n \rfloor$ to $b(n)$** (Section 4,
lines 177–185 of `arXiv:2510.10834v2`):
If $a(n) = \lfloor \psi n \rfloor$ is Tribonacci-synchronized, then translating the first-order
formula $\exists y, z\, (y = a(n + 2) \wedge z = a(n + 1) \wedge y = z + 2)$ shows that $b(n)$
is Tribonacci-automatic. -/
theorem IsTribonacciSynchronized.isTribonacciAutomatic_bSeq
    (ha : IsTribonacciSynchronized aNatSeq) :
    IsTribonacciAutomatic bSeq := by
  have ha' : IsTribonacciRecognizable {v : Fin 2 → ℕ | v 1 = aNatSeq (v 0)} := by
    rwa [isTribonacciSynchronized_def] at ha
  have hval : ∀ n : ℕ, bSeq n = 1 ∨ bSeq n = 0 := fun n ↦ (bSeq_eq_zero_or_one n).symm
  refine isTribonacciAutomatic_of_two_valued_of_isTribonacciRecognizable hval ?_
  have ha1 : IsTribonacciRecognizable {v : Fin 2 → ℕ | v 1 = aNatSeq (v 0 + 1)} := by
    have h1 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 0 + 1 = x 2} :=
      isTribonacciRecognizable_succ.comap ![0, 2]
    have h2 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 1 = aNatSeq (x 2)} :=
      ha'.comap ![2, 1]
    convert (h1.inter h2).ex using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨v 0 + 1, by simp [Fin.snoc], by simpa [Fin.snoc] using h⟩
    · rintro ⟨m, hm1, hm2⟩
      have hm : v 0 + 1 = m := by simpa [Fin.snoc] using hm1
      subst hm
      simpa [Fin.snoc] using hm2
  have ha2 : IsTribonacciRecognizable {v : Fin 2 → ℕ | v 1 = aNatSeq (v 0 + 2)} := by
    have h1 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 0 + 2 = x 2} :=
      isTribonacciRecognizable_add_two.comap ![0, 2]
    have h2 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 1 = aNatSeq (x 2)} :=
      ha'.comap ![2, 1]
    convert (h1.inter h2).ex using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨v 0 + 2, by simp [Fin.snoc], by simpa [Fin.snoc] using h⟩
    · rintro ⟨m, hm1, hm2⟩
      have hm : v 0 + 2 = m := by simpa [Fin.snoc] using hm1
      subst hm
      simpa [Fin.snoc] using hm2
  have ha1_add2 : IsTribonacciRecognizable {v : Fin 2 → ℕ | aNatSeq (v 0 + 1) + 2 = v 1} := by
    have h1 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 2 = aNatSeq (x 0 + 1)} :=
      ha1.comap ![0, 2]
    have h2 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 2 + 2 = x 1} :=
      isTribonacciRecognizable_add_two.comap ![2, 1]
    convert (h1.inter h2).ex using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨aNatSeq (v 0 + 1), by simp [Fin.snoc], by simpa [Fin.snoc] using h⟩
    · rintro ⟨z, hz1, hz2⟩
      have hz : z = aNatSeq (v 0 + 1) := by simpa [Fin.snoc] using hz1
      subst hz
      simpa [Fin.snoc] using hz2
  convert (ha2.inter ha1_add2).ex using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, bSeq_eq_one_iff_aSeq]
  constructor
  · intro h
    have hnat : aNatSeq (v 0 + 2) = aNatSeq (v 0 + 1) + 2 := by
      have hcast : (aNatSeq (v 0 + 2) : ℤ) = (aNatSeq (v 0 + 1) : ℤ) + 2 := by
        simpa [natCast_aNatSeq] using h
      omega
    exact ⟨aNatSeq (v 0 + 2), by simp [Fin.snoc], by simpa [Fin.snoc] using hnat.symm⟩
  · rintro ⟨y, hy1, hy2⟩
    have h1 : y = aNatSeq (v 0 + 2) := by simpa [Fin.snoc] using hy1
    have h2 : aNatSeq (v 0 + 1) + 2 = y := by simpa [Fin.snoc] using hy2
    have hnat : aNatSeq (v 0 + 2) = aNatSeq (v 0 + 1) + 2 := by omega
    have hcast := congrArg (Nat.cast : ℕ → ℤ) hnat
    simpa [natCast_aNatSeq] using hcast

/-- Natural-number form of the Büchi reduction from `aNatSeq` synchronized to `bNatSeq`
automatic. -/
theorem IsTribonacciSynchronized.isTribonacciAutomatic_bNatSeq
    (ha : IsTribonacciSynchronized aNatSeq) :
    IsTribonacciAutomatic bNatSeq :=
  isTribonacciAutomatic_bNatSeq_iff_bSeq.mpr ha.isTribonacciAutomatic_bSeq

/-- Combined Section 4 reduction: if `aNatSeq` is Tribonacci-synchronized, then `cSeq` is
Tribonacci-automatic. -/
theorem IsTribonacciSynchronized.isTribonacciAutomatic_cSeq
    (ha : IsTribonacciSynchronized aNatSeq) :
    IsTribonacciAutomatic cSeq :=
  ha.isTribonacciAutomatic_bSeq.isTribonacciAutomatic_cSeq_of_bSeq

end Papers.arxiv_2510_10834
