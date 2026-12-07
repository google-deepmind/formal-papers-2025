module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, "A Note on Exact State
   Visit Probabilities in Two-State Markov Chains", arXiv:2502.03073 (v2),
   https://arxiv.org/abs/2502.03073. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Form State Visit Probability Sums for Two-State Markov Chains

Algebraic and combinatorial closed-form formulas under standard Lean axioms for the state-visit
probability expressions of Mohammad Taha Shah, *A Note on Exact State Visit Probabilities in
Two-State Markov Chains* (`arXiv:2502.03073v2`,
`ArticleTemplate.tex`).

Given initial state probabilities $(p_0, p_1)$ and transition probabilities
$(p_{00}, p_{01}, p_{10}, p_{11})$ between states $S_0$ and $S_1$, this module defines the
summation upper limits $c_1(k, N)$, $c_2(k, N)$, $c_3(k, N)$, the interior endpoint-resolved
binomial sums $X$, $Y$, $L$, $M$, the conditional visit-probability functions
$\mathbb{P}_1(k, N \mid S_1)$ and $\mathbb{P}_2(k, N \mid S_0)$, and the unconditional closed-form
expression $\mathbb{P}(N_1 = k \mid N)$, together with midpoint regime characterizations,
$N = n + 1$ transition-horizon bridges, nonnegativity, small-$N$ specializations, state-swap
duality ($S_0 \leftrightarrow S_1$, $k \leftrightarrow N - k$), and the $k = 4, N = 8$ path
enumeration expansion.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2502_03073`:

- **Summation upper limits $c_1, c_2, c_3$ and midpoint regimes**:
  - `visitSumBoundOne`, `visitSumBoundTwo`, `visitSumBoundThree`.
  - `visitSumBoundOne_eq_left_of_lt_half`, `visitSumBoundOne_eq_right_of_half_le`,
    `visitSumBoundTwo_eq_left_of_lt_half`, `visitSumBoundTwo_eq_right_of_half_le`,
    `visitSumBoundThree_eq_left_of_lt_half_even`, `visitSumBoundThree_eq_right_of_half_le_even`,
    `visitSumBoundThree_eq_right_of_half_le`, `visitSumBoundThree_two_mul`,
    `visitSumBoundThree_two_mul_discrepancy`, `visitSumBoundThree_four_eight`.
- **Interior endpoint-resolved binomial sums $X, Y, L, M$**:
  - `condVisitSumX`, `condVisitSumY`, `condVisitSumL`, `condVisitSumM`.
  - `condVisitSumX_succ`, `condVisitSumY_succ`, `condVisitSumL_succ`, `condVisitSumM_succ`.
- **Conditional and unconditional closed-form visit probability functions**:
  - `condVisitProbOne`, `condVisitProbZero`, `exactVisitProb`.
  - Nonnegativity (`condVisitProbOne_nonneg`, `condVisitProbZero_nonneg`,
    `exactVisitProb_nonneg`), small-$N$ closed forms (`exactVisitProb_zero_one`,
    `exactVisitProb_one_one`, `condVisitProbOne_one_two`, `condVisitProbZero_one_two`,
    `exactVisitProb_zero_two`, `exactVisitProb_one_two`, `exactVisitProb_two_two`), and
    state-swap duality (`condVisitSumL_eq_condVisitSumX_swap`,
    `condVisitSumM_eq_condVisitSumY_swap`, `condVisitProbZero_eq_condVisitProbOne_swap`,
    `exactVisitProb_swap`).
- **Worked $k = 4, N = 8$ expansion**:
  - `visitSumBoundOne_four_eight`, `condVisitSumX_four_eight_eq`,
    `condVisitSumX_four_eight_half_ne_printed`, `condVisitSumX_four_eight_asymmetric_ne_printed`.

## Source correspondence

- `ArticleTemplate.tex` (`arXiv:2502.03073v2`):
  - Section 2 (`N = 2, k = 1` illustration, line 103):
    `condVisitProbOne_one_two`, `condVisitProbZero_one_two`, `exactVisitProb_one_two`.
  - `\label{th:main_th}`, `\label{eq:eq_B}` (lines 107–135):
    `visitSumBoundOne`, `visitSumBoundTwo`, `visitSumBoundThree`, `condVisitProbOne`,
    `condVisitProbZero`, `exactVisitProb`.
  - `\label{eq:eq_1}`, `\label{eq:eq_2}` and proof midpoint discussion (lines 140–162):
    `condVisitSumX`, `condVisitSumY`, `condVisitSumL`, `condVisitSumM`, and the midpoint regime
    lemmas for $c_1, c_2, c_3$.
  - Section 3 and Figure 2 (`\label{fig:fig_2}`, lines 165–230):
    `visitSumBoundOne_four_eight`, `condVisitSumX_four_eight_eq`.

## Formalization Notes

Two localized statement and typographical discrepancies in `arXiv:2502.03073v2` are recorded here
with repaired formulas and explicit counterexample witnesses:

1. **Even-midpoint threshold for $c_3(k, N)$ (Proof of `\label{th:main_th}`, line 162)**:
   The proof prose writes that when $k < (N + 1) / 2$, one has
   $c_3(k, N) = \min(k, N - k - 1) = k$. For even $N = 2k$ with $k \ge 1$, the strict inequality
   $k < (2k + 1) / 2$ holds, yet $c_3(k, 2k) = \min(k, k - 1) = k - 1 \ne k$ (for instance
   $c_3(4, 8) = 3 \ne 4$; see `visitSumBoundThree_two_mul_discrepancy` and
   `visitSumBoundThree_four_eight`). The sharp threshold for $c_3(k, N)$ is
   $k < N / 2$ versus $N / 2 \le k$
   (`visitSumBoundThree_eq_left_of_lt_half_even`, `visitSumBoundThree_eq_right_of_half_le_even`).
   Note that at $N = 2k$ the $j = k$ summand of $M$ contains
   $\binom{N - k - 1}{j} = \binom{k - 1}{k} = 0$, so the formula `\label{eq:eq_B}` itself is
   unaffected.
2. **Printed right-hand side of `\label{eq:eq_3}` (Section 3, lines 219–221)**:
   For $k = 4, N = 8$, the displayed expansion writes $3 p_{01} p_{11}^2$ in place of
   $3 p_{01} p_{00}^2$ ($j = 2$), $3 p_{01}^2 p_{11}$ in place of $3 p_{01}^2 p_{00}$ ($j = 3$),
   and $p_{10}^4 \times p_{01}$ in place of $p_{10}^4 \times p_{01}^3$ ($j = 4$), whereas the path
   table in Figure 2 lists the exact monomials. The repaired identity is
   proved in `condVisitSumX_four_eight_eq`, and interior stochastic witnesses separating the true
   sum from the printed right-hand side are given in `condVisitSumX_four_eight_half_ne_printed` and
   `condVisitSumX_four_eight_asymmetric_ne_printed`.
-/

@[expose] public section

namespace Papers.arxiv_2502_03073

/-! ### 1. Summation upper limits $c_1(k, N)$, $c_2(k, N)$, $c_3(k, N)$ -/

section SumBounds

/-- First summation upper limit $c_1(k, N) = \min(k, N - k)$ bounding transition-run counts when the
initial and final states of the $N$-visit trajectory are opposite. -/
def visitSumBoundOne (k N : ℕ) : ℕ :=
  min k (N - k)

/-- Function-level definitional equation for `ProbabilityTheory.visitSumBoundOne`. -/
lemma visitSumBoundOne_def : visitSumBoundOne = fun k N ↦ min k (N - k) := rfl

@[simp, grind =]
lemma visitSumBoundOne_apply (k N : ℕ) : visitSumBoundOne k N = min k (N - k) := rfl

/-- Second summation upper limit $c_2(k, N) = \min(k - 1, N - k)$ bounding transition-run counts
when both the initial and final states equal $S_1$. -/
def visitSumBoundTwo (k N : ℕ) : ℕ :=
  min (k - 1) (N - k)

/-- Function-level definitional equation for `ProbabilityTheory.visitSumBoundTwo`. -/
lemma visitSumBoundTwo_def : visitSumBoundTwo = fun k N ↦ min (k - 1) (N - k) := rfl

@[simp, grind =]
lemma visitSumBoundTwo_apply (k N : ℕ) : visitSumBoundTwo k N = min (k - 1) (N - k) := rfl

/-- Third summation upper limit $c_3(k, N) = \min(k, N - k - 1)$ bounding transition-run counts
when both the initial and final states equal $S_0$. -/
def visitSumBoundThree (k N : ℕ) : ℕ :=
  min k (N - k - 1)

/-- Function-level definitional equation for `ProbabilityTheory.visitSumBoundThree`. -/
lemma visitSumBoundThree_def : visitSumBoundThree = fun k N ↦ min k (N - k - 1) := rfl

@[simp, grind =]
lemma visitSumBoundThree_apply (k N : ℕ) : visitSumBoundThree k N = min k (N - k - 1) := rfl

private lemma two_mul_lt_succ_of_lt_half {k N : ℕ} (h : (k : ℝ) < ((N : ℝ) + 1) / 2) :
    2 * k < N + 1 := by
  have hmul : (k : ℝ) * 2 < (N : ℝ) + 1 := (lt_div_iff₀ zero_lt_two).mp h
  have hcast : ((2 * k : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_add, mul_comm] using hmul
  exact Nat.cast_lt.mp hcast

private lemma succ_le_two_mul_of_half_le {k N : ℕ} (h : ((N : ℝ) + 1) / 2 ≤ (k : ℝ)) :
    N + 1 ≤ 2 * k := by
  have hmul : (N : ℝ) + 1 ≤ (k : ℝ) * 2 := (div_le_iff₀ zero_lt_two).mp h
  have hcast : ((N + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_add, mul_comm] using hmul
  exact Nat.cast_le.mp hcast

/-- Below the midpoint $(N + 1) / 2$, the upper limit $c_1(k, N) = \min(k, N - k)$ equals $k$. -/
theorem visitSumBoundOne_eq_left_of_lt_half {k N : ℕ} (h : (k : ℝ) < ((N : ℝ) + 1) / 2) :
    visitSumBoundOne k N = k := by
  have hk : 2 * k < N + 1 := two_mul_lt_succ_of_lt_half h
  rw [visitSumBoundOne_apply, min_eq_left]
  omega

/-- At or above $(N + 1) / 2$, the upper limit $c_1(k, N) = \min(k, N - k)$ equals $N - k$. -/
theorem visitSumBoundOne_eq_right_of_half_le {k N : ℕ} (h : ((N : ℝ) + 1) / 2 ≤ (k : ℝ)) :
    visitSumBoundOne k N = N - k := by
  have hk : N + 1 ≤ 2 * k := succ_le_two_mul_of_half_le h
  rw [visitSumBoundOne_apply, min_eq_right]
  omega

/-- Below $(N + 1) / 2$, the upper limit $c_2(k, N) = \min(k - 1, N - k)$ equals $k - 1$. -/
theorem visitSumBoundTwo_eq_left_of_lt_half {k N : ℕ} (h : (k : ℝ) < ((N : ℝ) + 1) / 2) :
    visitSumBoundTwo k N = k - 1 := by
  have hk : 2 * k < N + 1 := two_mul_lt_succ_of_lt_half h
  rw [visitSumBoundTwo_apply, min_eq_left]
  omega

/-- At or above $(N + 1) / 2$, the upper limit $c_2(k, N) = \min(k - 1, N - k)$ equals $N - k$. -/
theorem visitSumBoundTwo_eq_right_of_half_le {k N : ℕ} (h : ((N : ℝ) + 1) / 2 ≤ (k : ℝ)) :
    visitSumBoundTwo k N = N - k := by
  have hk : N + 1 ≤ 2 * k := succ_le_two_mul_of_half_le h
  rw [visitSumBoundTwo_apply, min_eq_right]
  omega

/-- Strictly below $N / 2$, the upper limit $c_3(k, N) = \min(k, N - k - 1)$ equals $k$. -/
theorem visitSumBoundThree_eq_left_of_lt_half_even {k N : ℕ} (h : (k : ℝ) < (N : ℝ) / 2) :
    visitSumBoundThree k N = k := by
  have hmul : (k : ℝ) * 2 < (N : ℝ) := (lt_div_iff₀ zero_lt_two).mp h
  have hcast : ((2 * k : ℕ) : ℝ) < (N : ℝ) := by
    simpa [Nat.cast_mul, mul_comm] using hmul
  have hk : 2 * k < N := Nat.cast_lt.mp hcast
  rw [visitSumBoundThree_apply, min_eq_left]
  omega

/-- At or above $N / 2$, the upper limit $c_3(k, N) = \min(k, N - k - 1)$ equals $N - k - 1$. -/
theorem visitSumBoundThree_eq_right_of_half_le_even {k N : ℕ} (h : (N : ℝ) / 2 ≤ (k : ℝ)) :
    visitSumBoundThree k N = N - k - 1 := by
  have hmul : (N : ℝ) ≤ (k : ℝ) * 2 := (div_le_iff₀ zero_lt_two).mp h
  have hcast : (N : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, mul_comm] using hmul
  have hk : N ≤ 2 * k := Nat.cast_le.mp hcast
  rw [visitSumBoundThree_apply, min_eq_right]
  omega

/-- At or above $(N + 1) / 2$, the upper limit $c_3(k, N)$ equals $N - k - 1$. -/
theorem visitSumBoundThree_eq_right_of_half_le {k N : ℕ} (h : ((N : ℝ) + 1) / 2 ≤ (k : ℝ)) :
    visitSumBoundThree k N = N - k - 1 := by
  have hk : N + 1 ≤ 2 * k := succ_le_two_mul_of_half_le h
  rw [visitSumBoundThree_apply, min_eq_right]
  omega

/-- At the even midpoint $N = 2k$, the upper limit $c_3(k, 2k)$ equals $k - 1$. -/
theorem visitSumBoundThree_two_mul (k : ℕ) : visitSumBoundThree k (2 * k) = k - 1 := by
  rw [visitSumBoundThree_apply, min_eq_right] <;> omega

/-- For every $k \ge 1$, the even-horizon pair $(k, 2k)$ satisfies $k < (2k + 1) / 2$ while
$c_3(k, 2k) = k - 1 \ne k$. -/
theorem visitSumBoundThree_two_mul_discrepancy {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) < ((2 * k : ℕ) + 1 : ℝ) / 2) ∧ visitSumBoundThree k (2 * k) ≠ k := by
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ zero_lt_two]
    have hlt : 2 * k < 2 * k + 1 := Nat.lt_succ_self (2 * k)
    have hcast : ((2 * k : ℕ) : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    simp [Nat.cast_add, Nat.cast_mul, mul_comm] at hcast ⊢
  · rw [visitSumBoundThree_two_mul]
    omega

/-- At $(k, N) = (4, 8)$, the third summation upper limit evaluates to $c_3(4, 8) = 3$. -/
theorem visitSumBoundThree_four_eight : visitSumBoundThree 4 8 = 3 := by
  decide

end SumBounds

/-! ### 2. Interior endpoint-resolved summations $X, Y, L, M$ -/

section InteriorSums

/-- Interior binomial sum $X$ summing path weights of length $N$ starting at $S_1$, ending at $S_0$,
and visiting $S_1$ exactly $k$ times across $j$ runs in $S_1$ and $j$ runs in $S_0$. -/
def condVisitSumX (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (visitSumBoundOne k N),
    ((k - 1).choose (j - 1) : ℝ) * p₁₁ ^ (k - j) * p₁₀ ^ j *
      ((N - k - 1).choose (j - 1) : ℝ) * p₀₁ ^ (j - 1) * p₀₀ ^ (N - k - j)

/-- Definitional expansion of `ProbabilityTheory.condVisitSumX`. -/
lemma condVisitSumX_def (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) :
    condVisitSumX p₀₀ p₀₁ p₁₀ p₁₁ k N =
      ∑ j ∈ Finset.Icc 1 (visitSumBoundOne k N),
        ((k - 1).choose (j - 1) : ℝ) * p₁₁ ^ (k - j) * p₁₀ ^ j *
          ((N - k - 1).choose (j - 1) : ℝ) * p₀₁ ^ (j - 1) * p₀₀ ^ (N - k - j) := rfl

/-- Interior binomial sum $Y$ summing path weights of length $N$ starting at $S_1$, ending at $S_1$,
and visiting $S_1$ exactly $k$ times across $j + 1$ runs in $S_1$ and $j$ runs in $S_0$. -/
def condVisitSumY (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (visitSumBoundTwo k N),
    ((k - 1).choose j : ℝ) * p₁₁ ^ (k - j - 1) * p₁₀ ^ j *
      ((N - k - 1).choose (j - 1) : ℝ) * p₀₁ ^ j * p₀₀ ^ (N - k - j)

/-- Definitional expansion of `ProbabilityTheory.condVisitSumY`. -/
lemma condVisitSumY_def (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) :
    condVisitSumY p₀₀ p₀₁ p₁₀ p₁₁ k N =
      ∑ j ∈ Finset.Icc 1 (visitSumBoundTwo k N),
        ((k - 1).choose j : ℝ) * p₁₁ ^ (k - j - 1) * p₁₀ ^ j *
          ((N - k - 1).choose (j - 1) : ℝ) * p₀₁ ^ j * p₀₀ ^ (N - k - j) := rfl

/-- Interior binomial sum $L$ summing path weights of length $N$ starting at $S_0$, ending at $S_1$,
and visiting $S_1$ exactly $k$ times across $j$ runs in $S_0$ and $j$ runs in $S_1$. -/
def condVisitSumL (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (visitSumBoundOne k N),
    ((k - 1).choose (j - 1) : ℝ) * p₁₁ ^ (k - j) * p₁₀ ^ (j - 1) *
      ((N - k - 1).choose (j - 1) : ℝ) * p₀₁ ^ j * p₀₀ ^ (N - k - j)

/-- Definitional expansion of `ProbabilityTheory.condVisitSumL`. -/
lemma condVisitSumL_def (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) :
    condVisitSumL p₀₀ p₀₁ p₁₀ p₁₁ k N =
      ∑ j ∈ Finset.Icc 1 (visitSumBoundOne k N),
        ((k - 1).choose (j - 1) : ℝ) * p₁₁ ^ (k - j) * p₁₀ ^ (j - 1) *
          ((N - k - 1).choose (j - 1) : ℝ) * p₀₁ ^ j * p₀₀ ^ (N - k - j) := rfl

/-- Interior binomial sum $M$ summing path weights of length $N$ starting at $S_0$, ending at $S_0$,
and visiting $S_1$ exactly $k$ times across $j + 1$ runs in $S_0$ and $j$ runs in $S_1$. -/
def condVisitSumM (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (visitSumBoundThree k N),
    ((k - 1).choose (j - 1) : ℝ) * p₁₁ ^ (k - j) * p₁₀ ^ j *
      ((N - k - 1).choose j : ℝ) * p₀₁ ^ j * p₀₀ ^ (N - k - j - 1)

/-- Definitional expansion of `ProbabilityTheory.condVisitSumM`. -/
lemma condVisitSumM_def (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) :
    condVisitSumM p₀₀ p₀₁ p₁₀ p₁₁ k N =
      ∑ j ∈ Finset.Icc 1 (visitSumBoundThree k N),
        ((k - 1).choose (j - 1) : ℝ) * p₁₁ ^ (k - j) * p₁₀ ^ j *
          ((N - k - 1).choose j : ℝ) * p₀₁ ^ j * p₀₀ ^ (N - k - j - 1) := rfl

/-- Horizon-$n + 1$ expansion of `ProbabilityTheory.condVisitSumX` eliminating the outer $- 1$ shift
in $(N - k - 1)$. -/
theorem condVisitSumX_succ (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k n : ℕ) :
    condVisitSumX p₀₀ p₀₁ p₁₀ p₁₁ k (n + 1) =
      ∑ j ∈ Finset.Icc 1 (min k (n + 1 - k)),
        ((k - 1).choose (j - 1) : ℝ) * p₁₁ ^ (k - j) * p₁₀ ^ j *
          ((n - k).choose (j - 1) : ℝ) * p₀₁ ^ (j - 1) * p₀₀ ^ (n + 1 - k - j) := by
  have hsub : n + 1 - k - 1 = n - k := by omega
  rw [condVisitSumX_def, visitSumBoundOne_apply, hsub]

/-- Horizon-$n + 1$ expansion of `ProbabilityTheory.condVisitSumY` eliminating the outer $- 1$ shift
in $(N - k - 1)$. -/
theorem condVisitSumY_succ (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k n : ℕ) :
    condVisitSumY p₀₀ p₀₁ p₁₀ p₁₁ k (n + 1) =
      ∑ j ∈ Finset.Icc 1 (min (k - 1) (n + 1 - k)),
        ((k - 1).choose j : ℝ) * p₁₁ ^ (k - j - 1) * p₁₀ ^ j *
          ((n - k).choose (j - 1) : ℝ) * p₀₁ ^ j * p₀₀ ^ (n + 1 - k - j) := by
  have hsub : n + 1 - k - 1 = n - k := by omega
  rw [condVisitSumY_def, visitSumBoundTwo_apply, hsub]

/-- Horizon-$n + 1$ expansion of `ProbabilityTheory.condVisitSumL` eliminating the outer $- 1$ shift
in $(N - k - 1)$. -/
theorem condVisitSumL_succ (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k n : ℕ) :
    condVisitSumL p₀₀ p₀₁ p₁₀ p₁₁ k (n + 1) =
      ∑ j ∈ Finset.Icc 1 (min k (n + 1 - k)),
        ((k - 1).choose (j - 1) : ℝ) * p₁₁ ^ (k - j) * p₁₀ ^ (j - 1) *
          ((n - k).choose (j - 1) : ℝ) * p₀₁ ^ j * p₀₀ ^ (n + 1 - k - j) := by
  have hsub : n + 1 - k - 1 = n - k := by omega
  rw [condVisitSumL_def, visitSumBoundOne_apply, hsub]

/-- Horizon-$n + 1$ expansion of `ProbabilityTheory.condVisitSumM` simplifying both $c_3(k, n + 1)$
and $(n + 1 - k - j - 1)$. -/
theorem condVisitSumM_succ (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k n : ℕ) :
    condVisitSumM p₀₀ p₀₁ p₁₀ p₁₁ k (n + 1) =
      ∑ j ∈ Finset.Icc 1 (min k (n - k)),
        ((k - 1).choose (j - 1) : ℝ) * p₁₁ ^ (k - j) * p₁₀ ^ j *
          ((n - k).choose j : ℝ) * p₀₁ ^ j * p₀₀ ^ (n - k - j) := by
  have hsub : n + 1 - k - 1 = n - k := by omega
  rw [condVisitSumM_def, visitSumBoundThree_apply, hsub]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : n + 1 - k - j - 1 = n - k - j := by omega
  rw [hj]

end InteriorSums

/-! ### 3. Conditional and unconditional closed-form visit probability functions -/

section VisitProbabilities

/-- Closed-form conditional visit probability $\mathbb{P}_1(k, N \mid S_1)$ of visiting state $S_1$
exactly $k$ times across a trajectory of $N$ state observations starting in $S_1$. -/
def condVisitProbOne (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) : ℝ :=
  if k = 0 then 0
  else if k < N then condVisitSumX p₀₀ p₀₁ p₁₀ p₁₁ k N + condVisitSumY p₀₀ p₀₁ p₁₀ p₁₁ k N
  else if k = N then p₁₁ ^ (N - 1)
  else 0

/-- Definitional expansion of `ProbabilityTheory.condVisitProbOne`. -/
lemma condVisitProbOne_def (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) :
    condVisitProbOne p₀₀ p₀₁ p₁₀ p₁₁ k N =
      if k = 0 then 0
      else if k < N then condVisitSumX p₀₀ p₀₁ p₁₀ p₁₁ k N + condVisitSumY p₀₀ p₀₁ p₁₀ p₁₁ k N
      else if k = N then p₁₁ ^ (N - 1)
      else 0 := rfl

@[simp, grind =]
lemma condVisitProbOne_zero (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (N : ℕ) :
    condVisitProbOne p₀₀ p₀₁ p₁₀ p₁₁ 0 N = 0 := rfl

@[simp, grind =]
lemma condVisitProbOne_of_pos_of_lt {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} {k N : ℕ} (hk : 0 < k) (hkN : k < N) :
    condVisitProbOne p₀₀ p₀₁ p₁₀ p₁₁ k N =
      condVisitSumX p₀₀ p₀₁ p₁₀ p₁₁ k N + condVisitSumY p₀₀ p₀₁ p₁₀ p₁₁ k N := by
  rw [condVisitProbOne_def, ite_eq_right hk.ne', ite_eq_left hkN]

@[simp, grind =]
lemma condVisitProbOne_self {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    condVisitProbOne p₀₀ p₀₁ p₁₀ p₁₁ N N = p₁₁ ^ (N - 1) := by
  have hne : N ≠ 0 := by omega
  rw [condVisitProbOne_def, ite_eq_right hne, ite_eq_right (lt_irrefl N), ite_eq_left rfl]

@[simp, grind =]
lemma condVisitProbOne_of_gt {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} {k N : ℕ} (hkN : N < k) :
    condVisitProbOne p₀₀ p₀₁ p₁₀ p₁₁ k N = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hnotlt : ¬ k < N := by omega
  have hne : k ≠ N := by omega
  rw [condVisitProbOne_def, ite_eq_right hk0, ite_eq_right hnotlt, ite_eq_right hne]

/-- Closed-form conditional visit probability $\mathbb{P}_2(k, N \mid S_0)$ of visiting state $S_1$
exactly $k$ times across a trajectory of $N$ state observations starting in $S_0$. -/
def condVisitProbZero (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) : ℝ :=
  if k = 0 then p₀₀ ^ (N - 1)
  else if k < N then condVisitSumL p₀₀ p₀₁ p₁₀ p₁₁ k N + condVisitSumM p₀₀ p₀₁ p₁₀ p₁₁ k N
  else 0

/-- Definitional expansion of `ProbabilityTheory.condVisitProbZero`. -/
lemma condVisitProbZero_def (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) :
    condVisitProbZero p₀₀ p₀₁ p₁₀ p₁₁ k N =
      if k = 0 then p₀₀ ^ (N - 1)
      else if k < N then condVisitSumL p₀₀ p₀₁ p₁₀ p₁₁ k N + condVisitSumM p₀₀ p₀₁ p₁₀ p₁₁ k N
      else 0 := rfl

@[simp, grind =]
lemma condVisitProbZero_zero (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (N : ℕ) :
    condVisitProbZero p₀₀ p₀₁ p₁₀ p₁₁ 0 N = p₀₀ ^ (N - 1) := rfl

@[simp, grind =]
lemma condVisitProbZero_of_pos_of_lt {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} {k N : ℕ} (hk : 0 < k) (hkN : k < N) :
    condVisitProbZero p₀₀ p₀₁ p₁₀ p₁₁ k N =
      condVisitSumL p₀₀ p₀₁ p₁₀ p₁₁ k N + condVisitSumM p₀₀ p₀₁ p₁₀ p₁₁ k N := by
  rw [condVisitProbZero_def, ite_eq_right hk.ne', ite_eq_left hkN]

@[simp, grind =]
lemma condVisitProbZero_self {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    condVisitProbZero p₀₀ p₀₁ p₁₀ p₁₁ N N = 0 := by
  have hne : N ≠ 0 := by omega
  rw [condVisitProbZero_def, ite_eq_right hne, ite_eq_right (lt_irrefl N)]

@[simp, grind =]
lemma condVisitProbZero_of_gt {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} {k N : ℕ} (hkN : N < k) :
    condVisitProbZero p₀₀ p₀₁ p₁₀ p₁₁ k N = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hnotlt : ¬ k < N := by omega
  rw [condVisitProbZero_def, ite_eq_right hk0, ite_eq_right hnotlt]

/-- Closed-form unconditional probability $\mathbb{P}(N_1 = k \mid N)$ of visiting state $S_1$
exactly $k$ times across $N$ state observations under initial weights $(p_0, p_1)$. -/
def exactVisitProb (p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) : ℝ :=
  p₁ * condVisitProbOne p₀₀ p₀₁ p₁₀ p₁₁ k N + p₀ * condVisitProbZero p₀₀ p₀₁ p₁₀ p₁₁ k N

/-- Function-level definitional equation for `ProbabilityTheory.exactVisitProb`. -/
lemma exactVisitProb_def :
    exactVisitProb = fun p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ k N ↦
      p₁ * condVisitProbOne p₀₀ p₀₁ p₁₀ p₁₁ k N + p₀ * condVisitProbZero p₀₀ p₀₁ p₁₀ p₁₁ k N := rfl

@[simp, grind =]
lemma exactVisitProb_apply (p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (k N : ℕ) :
    exactVisitProb p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ k N =
      p₁ * condVisitProbOne p₀₀ p₀₁ p₁₀ p₁₁ k N + p₀ * condVisitProbZero p₀₀ p₀₁ p₁₀ p₁₁ k N := rfl

/-! #### Nonnegativity -/

private lemma binomTerm_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (c₁ c₂ e₁ e₂ e₃ e₄ : ℕ) :
    0 ≤ (c₁ : ℝ) * a ^ e₁ * b ^ e₂ * (c₂ : ℝ) * c ^ e₃ * d ^ e₄ :=
  mul_nonneg
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg c₁) (pow_nonneg ha e₁)) (pow_nonneg hb e₂))
        (Nat.cast_nonneg c₂))
      (pow_nonneg hc e₃))
    (pow_nonneg hd e₄)

/-- Nonnegativity of the interior sum $X$ for nonnegative transition weights. -/
theorem condVisitSumX_nonneg {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} (hp₀₀ : 0 ≤ p₀₀) (hp₀₁ : 0 ≤ p₀₁)
    (hp₁₀ : 0 ≤ p₁₀) (hp₁₁ : 0 ≤ p₁₁) (k N : ℕ) :
    0 ≤ condVisitSumX p₀₀ p₀₁ p₁₀ p₁₁ k N :=
  Finset.sum_nonneg fun _ _ ↦ binomTerm_nonneg hp₁₁ hp₁₀ hp₀₁ hp₀₀ _ _ _ _ _ _

/-- Nonnegativity of the interior sum $Y$ for nonnegative transition weights. -/
theorem condVisitSumY_nonneg {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} (hp₀₀ : 0 ≤ p₀₀) (hp₀₁ : 0 ≤ p₀₁)
    (hp₁₀ : 0 ≤ p₁₀) (hp₁₁ : 0 ≤ p₁₁) (k N : ℕ) :
    0 ≤ condVisitSumY p₀₀ p₀₁ p₁₀ p₁₁ k N :=
  Finset.sum_nonneg fun _ _ ↦ binomTerm_nonneg hp₁₁ hp₁₀ hp₀₁ hp₀₀ _ _ _ _ _ _

/-- Nonnegativity of the interior sum $L$ for nonnegative transition weights. -/
theorem condVisitSumL_nonneg {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} (hp₀₀ : 0 ≤ p₀₀) (hp₀₁ : 0 ≤ p₀₁)
    (hp₁₀ : 0 ≤ p₁₀) (hp₁₁ : 0 ≤ p₁₁) (k N : ℕ) :
    0 ≤ condVisitSumL p₀₀ p₀₁ p₁₀ p₁₁ k N :=
  Finset.sum_nonneg fun _ _ ↦ binomTerm_nonneg hp₁₁ hp₁₀ hp₀₁ hp₀₀ _ _ _ _ _ _

/-- Nonnegativity of the interior sum $M$ for nonnegative transition weights. -/
theorem condVisitSumM_nonneg {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} (hp₀₀ : 0 ≤ p₀₀) (hp₀₁ : 0 ≤ p₀₁)
    (hp₁₀ : 0 ≤ p₁₀) (hp₁₁ : 0 ≤ p₁₁) (k N : ℕ) :
    0 ≤ condVisitSumM p₀₀ p₀₁ p₁₀ p₁₁ k N :=
  Finset.sum_nonneg fun _ _ ↦ binomTerm_nonneg hp₁₁ hp₁₀ hp₀₁ hp₀₀ _ _ _ _ _ _

/-- Nonnegativity of $\mathbb{P}_1(k, N \mid S_1)$ for nonnegative transition weights. -/
theorem condVisitProbOne_nonneg {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} (hp₀₀ : 0 ≤ p₀₀) (hp₀₁ : 0 ≤ p₀₁)
    (hp₁₀ : 0 ≤ p₁₀) (hp₁₁ : 0 ≤ p₁₁) (k N : ℕ) :
    0 ≤ condVisitProbOne p₀₀ p₀₁ p₁₀ p₁₁ k N := by
  rw [condVisitProbOne_def]
  split_ifs
  · exact le_rfl
  · exact add_nonneg (condVisitSumX_nonneg hp₀₀ hp₀₁ hp₁₀ hp₁₁ k N)
      (condVisitSumY_nonneg hp₀₀ hp₀₁ hp₁₀ hp₁₁ k N)
  · exact pow_nonneg hp₁₁ (N - 1)
  · exact le_rfl

/-- Nonnegativity of $\mathbb{P}_2(k, N \mid S_0)$ for nonnegative transition weights. -/
theorem condVisitProbZero_nonneg {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} (hp₀₀ : 0 ≤ p₀₀) (hp₀₁ : 0 ≤ p₀₁)
    (hp₁₀ : 0 ≤ p₁₀) (hp₁₁ : 0 ≤ p₁₁) (k N : ℕ) :
    0 ≤ condVisitProbZero p₀₀ p₀₁ p₁₀ p₁₁ k N := by
  rw [condVisitProbZero_def]
  split_ifs
  · exact pow_nonneg hp₀₀ (N - 1)
  · exact add_nonneg (condVisitSumL_nonneg hp₀₀ hp₀₁ hp₁₀ hp₁₁ k N)
      (condVisitSumM_nonneg hp₀₀ hp₀₁ hp₁₀ hp₁₁ k N)
  · exact le_rfl

/-- Nonnegativity of $\mathbb{P}(N_1 = k \mid N)$ for nonnegative initial and transition weights. -/
theorem exactVisitProb_nonneg {p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₀₀ : 0 ≤ p₀₀) (hp₀₁ : 0 ≤ p₀₁) (hp₁₀ : 0 ≤ p₁₀) (hp₁₁ : 0 ≤ p₁₁) (k N : ℕ) :
    0 ≤ exactVisitProb p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ k N :=
  add_nonneg (mul_nonneg hp₁ (condVisitProbOne_nonneg hp₀₀ hp₀₁ hp₁₀ hp₁₁ k N))
    (mul_nonneg hp₀ (condVisitProbZero_nonneg hp₀₀ hp₀₁ hp₁₀ hp₁₁ k N))

/-! #### Boundary and small-$N$ closed forms -/

/-- Zero visits to $S_1$ across $N$ steps reduces to $p_0 p_{00}^{N - 1}$. -/
theorem exactVisitProb_zero (p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) (N : ℕ) :
    exactVisitProb p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ 0 N = p₀ * p₀₀ ^ (N - 1) := by
  simp

/-- Visiting $S_1$ at all $N \ge 1$ steps reduces to $p_1 p_{11}^{N - 1}$. -/
theorem exactVisitProb_self (p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    exactVisitProb p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ N N = p₁ * p₁₁ ^ (N - 1) := by
  simp [hN]

/-- Visiting $S_1$ strictly more than $N$ times across $N$ steps has weight zero. -/
theorem exactVisitProb_of_gt (p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) {k N : ℕ} (hkN : N < k) :
    exactVisitProb p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ k N = 0 := by
  simp [hkN]

/-- For $N = 1$ observation, the closed-form weight of $k = 0$ visits to $S_1$ is $p_0$. -/
theorem exactVisitProb_zero_one (p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) :
    exactVisitProb p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ 0 1 = p₀ := by
  simp

/-- For $N = 1$ observation, the closed-form weight of $k = 1$ visit to $S_1$ is $p_1$. -/
theorem exactVisitProb_one_one (p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) :
    exactVisitProb p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ 1 1 = p₁ := by
  simp

/-- For $N = 2$ observations starting at $S_1$, visiting $S_1$ once requires the transition
$S_1 \to S_0$, giving $p_{10}$. -/
theorem condVisitProbOne_one_two (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) :
    condVisitProbOne p₀₀ p₀₁ p₁₀ p₁₁ 1 2 = p₁₀ := by
  rw [condVisitProbOne_of_pos_of_lt Nat.zero_lt_one (by decide), condVisitSumX_def,
    condVisitSumY_def]
  simp

/-- For $N = 2$ observations starting at $S_0$, visiting $S_1$ once requires the transition
$S_0 \to S_1$, giving $p_{01}$. -/
theorem condVisitProbZero_one_two (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) :
    condVisitProbZero p₀₀ p₀₁ p₁₀ p₁₁ 1 2 = p₀₁ := by
  rw [condVisitProbZero_of_pos_of_lt Nat.zero_lt_one (by decide), condVisitSumL_def,
    condVisitSumM_def]
  simp

/-- For $N = 2$ observations, $k = 0$ visits to $S_1$ evaluates to $p_0 p_{00}$. -/
theorem exactVisitProb_zero_two (p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) :
    exactVisitProb p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ 0 2 = p₀ * p₀₀ := by
  simp

/-- For $N = 2$ observations, $k = 1$ visit to $S_1$ evaluates to $p_1 p_{10} + p_0 p_{01}$. -/
theorem exactVisitProb_one_two (p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) :
    exactVisitProb p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ 1 2 = p₁ * p₁₀ + p₀ * p₀₁ := by
  rw [exactVisitProb_apply, condVisitProbOne_one_two, condVisitProbZero_one_two]

/-- For $N = 2$ observations, $k = 2$ visits to $S_1$ evaluates to $p_1 p_{11}$. -/
theorem exactVisitProb_two_two (p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) :
    exactVisitProb p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ 2 2 = p₁ * p₁₁ := by
  simp

/-! #### State-swap duality ($S_0 \leftrightarrow S_1$, $k \leftrightarrow N - k$) -/

/-- State-swap duality between the opposite-endpoint interior sums $L$ and $X$: for $0 < k < N$,
relabeling $S_0 \leftrightarrow S_1$ and replacing $k$ by $N - k$ transforms $L$ into $X$. -/
theorem condVisitSumL_eq_condVisitSumX_swap {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} {k N : ℕ}
    (hk0 : 0 < k) (hkN : k < N) :
    condVisitSumL p₀₀ p₀₁ p₁₀ p₁₁ k N = condVisitSumX p₁₁ p₁₀ p₀₁ p₀₀ (N - k) N := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN
  have hsub₁ : k' + 1 + 1 + m - (k' + 1) = m + 1 := by omega
  have hsub₂ : k' + 1 + 1 + m - (m + 1) = k' + 1 := by omega
  rw [condVisitSumL_def, condVisitSumX_def, visitSumBoundOne_apply, visitSumBoundOne_apply,
    hsub₁, hsub₂, Nat.min_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- State-swap duality between the same-endpoint interior sums $M$ and $Y$: for $0 < k < N$,
relabeling $S_0 \leftrightarrow S_1$ and replacing $k$ by $N - k$ transforms $M$ into $Y$. -/
theorem condVisitSumM_eq_condVisitSumY_swap {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} {k N : ℕ}
    (hk0 : 0 < k) (hkN : k < N) :
    condVisitSumM p₀₀ p₀₁ p₁₀ p₁₁ k N = condVisitSumY p₁₁ p₁₀ p₀₁ p₀₀ (N - k) N := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN
  have hsub₁ : k' + 1 + 1 + m - (k' + 1) = m + 1 := by omega
  have hsub₂ : k' + 1 + 1 + m - (m + 1) = k' + 1 := by omega
  rw [condVisitSumM_def, condVisitSumY_def, visitSumBoundThree_apply, visitSumBoundTwo_apply,
    hsub₁, hsub₂, Nat.min_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- State-swap duality between $\mathbb{P}_2(k, N \mid S_0)$ and
$\mathbb{P}_1(N - k, N \mid S_1)$ for $1 \le N$ and $k \le N$ upon exchanging the roles of states
$S_0$ and $S_1$. -/
theorem condVisitProbZero_eq_condVisitProbOne_swap {p₀₀ p₀₁ p₁₀ p₁₁ : ℝ} {k N : ℕ}
    (hN : 1 ≤ N) (hk : k ≤ N) :
    condVisitProbZero p₀₀ p₀₁ p₁₀ p₁₁ k N = condVisitProbOne p₁₁ p₁₀ p₀₁ p₀₀ (N - k) N := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp [hN]
  · rcases eq_or_lt_of_le hk with rfl | hkN
    · simp [hN]
    · have hsub0 : 0 < N - k := by omega
      have hsubN : N - k < N := by omega
      rw [condVisitProbZero_of_pos_of_lt hk0 hkN, condVisitProbOne_of_pos_of_lt hsub0 hsubN,
        condVisitSumL_eq_condVisitSumX_swap hk0 hkN, condVisitSumM_eq_condVisitSumY_swap hk0 hkN]

/-- Unconditional state-swap duality: for $1 \le N$ and $k \le N$, visiting $S_1$ exactly $k$ times
equals visiting the opposite state $N - k$ times after swapping $(p_0, p_{00}, p_{01})$ with
$(p_1, p_{11}, p_{10})$. -/
theorem exactVisitProb_swap (p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) {k N : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    exactVisitProb p₀ p₁ p₀₀ p₀₁ p₁₀ p₁₁ k N =
      exactVisitProb p₁ p₀ p₁₁ p₁₀ p₀₁ p₀₀ (N - k) N := by
  have hsub_le : N - k ≤ N := Nat.sub_le N k
  have hsub_sub : N - (N - k) = k := Nat.sub_sub_self hk
  have h₁ : condVisitProbZero p₀₀ p₀₁ p₁₀ p₁₁ k N =
      condVisitProbOne p₁₁ p₁₀ p₀₁ p₀₀ (N - k) N :=
    condVisitProbZero_eq_condVisitProbOne_swap hN hk
  have h₂ : condVisitProbZero p₁₁ p₁₀ p₀₁ p₀₀ (N - k) N =
      condVisitProbOne p₀₀ p₀₁ p₁₀ p₁₁ k N := by
    simpa [hsub_sub] using
      (condVisitProbZero_eq_condVisitProbOne_swap (p₀₀ := p₁₁) (p₀₁ := p₁₀) (p₁₀ := p₀₁)
        (p₁₁ := p₀₀) hN hsub_le)
  rw [exactVisitProb_apply, exactVisitProb_apply, h₁, h₂, add_comm]

end VisitProbabilities

/-! ### 4. Worked $k = 4, N = 8$ expansion and printed-equation witnesses -/

section ExampleFourEight

/-- At $(k, N) = (4, 8)$, the first summation upper limit evaluates to $c_1(4, 8) = 4$. -/
theorem visitSumBoundOne_four_eight : visitSumBoundOne 4 8 = 4 := by
  decide

/-- Exact four-term expansion of `ProbabilityTheory.condVisitSumX` at $(k, N) = (4, 8)$ across
$j = 1, 2, 3, 4$ transition runs. -/
theorem condVisitSumX_four_eight_eq (p₀₀ p₀₁ p₁₀ p₁₁ : ℝ) :
    condVisitSumX p₀₀ p₀₁ p₁₀ p₁₁ 4 8 =
      p₁₁ ^ 3 * p₁₀ * p₀₀ ^ 3 +
        (3 * p₁₁ ^ 2 * p₁₀ ^ 2) * (3 * p₀₁ * p₀₀ ^ 2) +
        (3 * p₁₁ * p₁₀ ^ 3) * (3 * p₀₁ ^ 2 * p₀₀) +
        p₁₀ ^ 4 * p₀₁ ^ 3 := by
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  rw [condVisitSumX_def, visitSumBoundOne_four_eight, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  norm_num [Nat.choose]
  ring

/-- At uniform interior transition probabilities $p_{00} = p_{01} = p_{10} = p_{11} = 1 / 2$, the
sum $X(4, 8)$ equals $5 / 32 = 20 / 128$, differing from the value $23 / 128$ produced when the
$j = 4$ factor $p_{01}^3$ is written as $p_{01}$. -/
theorem condVisitSumX_four_eight_half_ne_printed :
    condVisitSumX (1 / 2) (1 / 2) (1 / 2) (1 / 2) 4 8 = 5 / 32 ∧
      condVisitSumX (1 / 2) (1 / 2) (1 / 2) (1 / 2) 4 8 ≠
        (1 / 2 : ℝ) ^ 3 * (1 / 2) * (1 / 2) ^ 3 +
          (3 * (1 / 2) ^ 2 * (1 / 2) ^ 2) * (3 * (1 / 2) * (1 / 2) ^ 2) +
          (3 * (1 / 2) * (1 / 2) ^ 3) * (3 * (1 / 2) ^ 2 * (1 / 2)) +
          (1 / 2) ^ 4 * (1 / 2) := by
  rw [condVisitSumX_four_eight_eq]
  norm_num

/-- At asymmetric interior stochastic transition probabilities
$(p_{00}, p_{01}, p_{10}, p_{11}) = (1 / 4, 3 / 4, 1 / 2, 1 / 2)$, the sum $X(4, 8)$ equals
$17 / 128$, differing from the value $319 / 1024$ of the unedited four-term display where $p_{11}$
replaces $p_{00}$ in the $j = 2, 3$ factors and $p_{01}$ replaces $p_{01}^3$ at $j = 4$. -/
theorem condVisitSumX_four_eight_asymmetric_ne_printed :
    condVisitSumX (1 / 4) (3 / 4) (1 / 2) (1 / 2) 4 8 = 17 / 128 ∧
      condVisitSumX (1 / 4) (3 / 4) (1 / 2) (1 / 2) 4 8 ≠
        (1 / 2 : ℝ) ^ 3 * (1 / 2) * (1 / 4) ^ 3 +
          (3 * (1 / 2) ^ 2 * (1 / 2) ^ 2) * (3 * (3 / 4) * (1 / 2) ^ 2) +
          (3 * (1 / 2) * (1 / 2) ^ 3) * (3 * (3 / 4) ^ 2 * (1 / 2)) +
          (1 / 2) ^ 4 * (3 / 4) := by
  rw [condVisitSumX_four_eight_eq]
  norm_num

end ExampleFourEight

end Papers.arxiv_2502_03073
