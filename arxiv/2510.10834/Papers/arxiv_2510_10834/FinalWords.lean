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

public import PaperLib.Combinatorics.Words.TribonacciWord
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2510_10834.AdditionAutomaton
public import Papers.arxiv_2510_10834.KroneckerSign

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: OEIS A352719/A352748, Sign Periodicity Contrast, and Tribonacci Word Zero Positions

This module formalizes Section 6 ("Final words", lines 307–341) of Jeffrey Shallit,
*The Tribonacci constant and finite automata* (`arXiv:2510.10834v2`):

1. **OEIS A352719 and A352748** (`oeisA352719`, `oeisA352748`, `one_mem_oeisA352719`,
   `two_mem_oeisA352748`, `three_mem_oeisA352719`, `four_mem_oeisA352719`, `five_mem_oeisA352748`,
   `six_mem_oeisA352719`, `oeisA352719_disjoint_oeisA352748`, `oeisA352719_union_oeisA352748`,
   `oeisA352719_infinite`, `oeisA352748_infinite`):
   disjoint infinite partition of $\{n \in \mathbb{N} \mid n \ge 1\}$ by the sign of
   $T_n - \psi T_{n-1}$.
2. **Fibonacci vs. Tribonacci sign periodicity and Erratum 3 (`trib2.tex:317`)**
   (`fib_succ_sub_goldenRatio_mul_fib`, `fib_sign_periodic`,
   `not_eventually_periodic_tribonacci_sign`, `not_periodic_tribonacci_sign`,
   `erratum_trib_sub_goldenRatio_pos`, `erratum_trib_sub_goldenRatio_eventually_periodic`):
   - $F_{n+1} - \varphi F_n = (-\varphi^{-1})^n$ has period-$2$ sign;
   - $T_{n+1} - \psi T_n$ does not have eventually periodic sign for any period $d \ge 1$;
   - Counterexample to the literal typo $\varphi$ for $\psi$ in `trib2.tex:317`:
     $T_{n+1} - \varphi T_n > 0$ for all $n \ge 2$, so its sign is eventually constant (period $1$).
3. **The Tribonacci word ${\bf TR}$ and zero positions $A_n$ (`List.tribZeroPos`)**
   (`isTribonacciAutomatic_tribWord`, `isTribonacciSynchronized_tribShift`,
   `isTribonacciSynchronized_tribZeroPos`, `dekking_shallit_sloane_lower`,
   `dekking_shallit_sloane_upper`, `dekking_shallit_sloane_bounds`,
   `dekking_shallit_sloane_bounds_nat`, `dekking_shallit_sloane_bounds_beatty`):
   - reusing the canonical shared carriers `List.tribWord`, `List.tribWordDFAO`,
     `List.tribZeroPos`, and `Nat.tribShiftDFA` from
     `PaperLib.Combinatorics.Words.TribonacciWord`,
   - proof that ${\bf TR} = \mathrm{List.tribWord}$ is Tribonacci-automatic and that
     $n \mapsto A_n = \mathrm{List.tribZeroPos}\, n$ is Tribonacci-synchronized,
   - self-contained proof of the Dekking–Shallit–Sloane approximation
     $\lfloor \psi n \rfloor - 1 \le A_n \le \lfloor \psi n \rfloor + 1$ for all $n \in \mathbb{N}$.

## Source correspondence

* `trib2.tex`, Section 6 (lines 307–341, `arXiv:2510.10834v2`).
-/

public section

namespace Papers.arxiv_2510_10834

/-! ### 1. OEIS A352719 / A352748 -/

/-- The set of positive integers $n \ge 1$ such that $T_n - \psi T_{n-1} > 0$, corresponding to
OEIS sequence A352719 (Section 6, lines 310–313 of `arXiv:2510.10834v2`). -/
def oeisA352719 : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ 0 < (tribonacci n : ℝ) - psi * (tribonacci (n - 1) : ℝ)}

/-- The set of positive integers $n \ge 1$ such that $T_n - \psi T_{n-1} < 0$, corresponding to
OEIS sequence A352748 (Section 6, lines 310–313 of `arXiv:2510.10834v2`). -/
def oeisA352748 : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (tribonacci n : ℝ) - psi * (tribonacci (n - 1) : ℝ) < 0}

theorem mem_oeisA352719_iff {n : ℕ} :
    n ∈ oeisA352719 ↔ 1 ≤ n ∧ 0 < (tribonacci n : ℝ) - psi * (tribonacci (n - 1) : ℝ) := by rfl

theorem mem_oeisA352748_iff {n : ℕ} :
    n ∈ oeisA352748 ↔ 1 ≤ n ∧ (tribonacci n : ℝ) - psi * (tribonacci (n - 1) : ℝ) < 0 := by rfl

/-- Exact sign relation $T_{n+1} - \psi T_n = -\mathrm{tribResidual}(n)$. -/
theorem tribonacci_succ_sub_psi_mul_tribonacci (n : ℕ) :
    (tribonacci (n + 1) : ℝ) - psi * (tribonacci n : ℝ) = -tribResidual n := by
  linarith [psi_mul_tribonacci_sub_succ n]

/-- Characterization of $n + 1 \in \mathrm{oeisA352719}$ in terms of `tribResidual n`:
$n + 1 \in \mathrm{oeisA352719} \iff \mathrm{tribResidual}(n) < 0$. -/
theorem mem_oeisA352719_succ_iff (n : ℕ) :
    n + 1 ∈ oeisA352719 ↔ tribResidual n < 0 := by
  simp only [mem_oeisA352719_iff, Nat.le_add_left, true_and, Nat.add_sub_cancel,
    tribonacci_succ_sub_psi_mul_tribonacci, neg_pos]

/-- Characterization of $n + 1 \in \mathrm{oeisA352748}$ in terms of `tribResidual n`:
$n + 1 \in \mathrm{oeisA352748} \iff 0 < \mathrm{tribResidual}(n)$. -/
theorem mem_oeisA352748_succ_iff (n : ℕ) :
    n + 1 ∈ oeisA352748 ↔ 0 < tribResidual n := by
  simp only [mem_oeisA352748_iff, Nat.le_add_left, true_and, Nat.add_sub_cancel,
    tribonacci_succ_sub_psi_mul_tribonacci, neg_lt_zero]

/-- For $n \ge 5$, $n + 1 \in \mathrm{oeisA352719} \iff c(T_n) = 2$. -/
theorem mem_oeisA352719_succ_iff_cSeq_eq_two {n : ℕ} (hn : 5 ≤ n) :
    n + 1 ∈ oeisA352719 ↔ cSeq (tribonacci n) = 2 := by
  rw [mem_oeisA352719_succ_iff, cSeq_tribonacci_eq_two_iff hn]

/-- For $n \ge 5$, $n + 1 \in \mathrm{oeisA352748} \iff c(T_n) = 1$. -/
theorem mem_oeisA352748_succ_iff_cSeq_eq_one {n : ℕ} (hn : 5 ≤ n) :
    n + 1 ∈ oeisA352748 ↔ cSeq (tribonacci n) = 1 := by
  rw [mem_oeisA352748_succ_iff, cSeq_tribonacci_eq_one_iff hn]

/-- $1 \in \mathrm{oeisA352719}$ since $T_1 - \psi T_0 = 1 > 0$. -/
theorem one_mem_oeisA352719 : 1 ∈ oeisA352719 := by
  simp [mem_oeisA352719_iff]

/-- $2 \in \mathrm{oeisA352748}$ since $T_2 - \psi T_1 = 1 - \psi < 0$. -/
theorem two_mem_oeisA352748 : 2 ∈ oeisA352748 := by
  rw [mem_oeisA352748_iff]
  refine ⟨by decide, ?_⟩
  rw [show (2 - 1 : ℕ) = 1 from rfl, tribonacci_two, tribonacci_one]
  push_cast
  linarith [one_lt_psi]

/-- $3 \in \mathrm{oeisA352719}$ since $T_3 - \psi T_2 = 2 - \psi > 0$. -/
theorem three_mem_oeisA352719 : 3 ∈ oeisA352719 := by
  rw [mem_oeisA352719_iff]
  refine ⟨by decide, ?_⟩
  rw [show (3 - 1 : ℕ) = 2 from rfl, tribonacci_three, tribonacci_two]
  push_cast
  linarith [psi_lt_two]

/-- $4 \in \mathrm{oeisA352719}$ since $T_4 - \psi T_3 = 4 - 2\psi > 0$. -/
theorem four_mem_oeisA352719 : 4 ∈ oeisA352719 := by
  rw [mem_oeisA352719_iff]
  refine ⟨by decide, ?_⟩
  rw [show (4 - 1 : ℕ) = 3 from rfl, tribonacci_four, tribonacci_three]
  push_cast
  linarith [psi_lt_two]

/-- $5 \in \mathrm{oeisA352748}$ since $T_5 - \psi T_4 = 7 - 4\psi < 0$. -/
theorem five_mem_oeisA352748 : 5 ∈ oeisA352748 := by
  rw [mem_oeisA352748_iff]
  refine ⟨by decide, ?_⟩
  rw [show (5 - 1 : ℕ) = 4 from rfl, tribonacci_five, tribonacci_four]
  push_cast
  linarith [psi_gt_183928]

/-- $6 \in \mathrm{oeisA352719}$ since $T_6 - \psi T_5 = 13 - 7\psi > 0$. -/
theorem six_mem_oeisA352719 : 6 ∈ oeisA352719 := by
  rw [mem_oeisA352719_iff]
  refine ⟨by decide, ?_⟩
  rw [show (6 - 1 : ℕ) = 5 from rfl, tribonacci_six, tribonacci_five]
  push_cast
  linarith [psi_lt_183929]

/-- The OEIS sets `oeisA352719` and `oeisA352748` are disjoint. -/
theorem oeisA352719_disjoint_oeisA352748 : Disjoint oeisA352719 oeisA352748 := by
  rw [Set.disjoint_left]
  intro n h1 h2
  rw [mem_oeisA352719_iff] at h1
  rw [mem_oeisA352748_iff] at h2
  linarith

/-- Since $\psi$ is irrational, $T_n - \psi T_{n-1} \ne 0$ for all $n \ge 1$, so `oeisA352719` and
`oeisA352748` partition $\{n \in \mathbb{N} \mid n \ge 1\}$. -/
theorem oeisA352719_union_oeisA352748 :
    oeisA352719 ∪ oeisA352748 = {n : ℕ | 1 ≤ n} := by
  ext n
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · exact (mem_oeisA352719_iff.mp h).1
    · exact (mem_oeisA352748_iff.mp h).1
  · intro hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rcases m with _ | k
    · exact Or.inl one_mem_oeisA352719
    · rw [mem_oeisA352719_succ_iff, mem_oeisA352748_succ_iff]
      exact lt_or_gt_of_ne (tribResidual_ne_zero (by omega))

/-- The OEIS set `oeisA352719` ($T_n - \psi T_{n-1} > 0$) is infinite. -/
theorem oeisA352719_infinite : oeisA352719.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨m, hm, hm5, hne⟩ := exists_cSeq_tribonacci_ne_add (d := 1) le_rfl (max n 5)
  have hmn : n ≤ m := le_trans (le_max_left n 5) hm
  rcases cSeq_eq_one_or_two (tribonacci m) with hm1 | hm2
  · have hm1_2 : cSeq (tribonacci (m + 1)) = 2 := by
      rcases cSeq_eq_one_or_two (tribonacci (m + 1)) with h | h <;> omega
    refine ⟨m + 1 + 1, ?_, by omega⟩
    exact (mem_oeisA352719_succ_iff_cSeq_eq_two (by omega)).mpr hm1_2
  · refine ⟨m + 1, ?_, by omega⟩
    exact (mem_oeisA352719_succ_iff_cSeq_eq_two hm5).mpr hm2

/-- The OEIS set `oeisA352748` ($T_n - \psi T_{n-1} < 0$) is infinite. -/
theorem oeisA352748_infinite : oeisA352748.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨m, hm, hm5, hne⟩ := exists_cSeq_tribonacci_ne_add (d := 1) le_rfl (max n 5)
  have hmn : n ≤ m := le_trans (le_max_left n 5) hm
  rcases cSeq_eq_one_or_two (tribonacci m) with hm1 | hm2
  · refine ⟨m + 1, ?_, by omega⟩
    exact (mem_oeisA352748_succ_iff_cSeq_eq_one hm5).mpr hm1
  · have hm1_1 : cSeq (tribonacci (m + 1)) = 1 := by
      rcases cSeq_eq_one_or_two (tribonacci (m + 1)) with h | h <;> omega
    refine ⟨m + 1 + 1, ?_, by omega⟩
    exact (mem_oeisA352748_succ_iff_cSeq_eq_one (by omega)).mpr hm1_1

/-! ### 2. Fibonacci vs. Tribonacci Sign Periodicity and Source Erratum 3 (`trib2.tex:317`) -/

/-- **Fibonacci Binet residual identity** (Section 6, line 316 of `arXiv:2510.10834v2`):
$F_{n+1} - \varphi F_n = (-\varphi^{-1})^n$. -/
theorem fib_succ_sub_goldenRatio_mul_fib (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) - Real.goldenRatio * (Nat.fib n : ℝ) =
      (-Real.goldenRatio⁻¹) ^ n := by
  rw [Real.fib_succ_sub_goldenRatio_mul_fib, Real.inv_goldenRatio, neg_neg]

/-- For every $n \in \mathbb{N}$, $F_{n+1} - \varphi F_n \ne 0$. -/
theorem fib_succ_sub_goldenRatio_mul_fib_ne_zero (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) - Real.goldenRatio * (Nat.fib n : ℝ) ≠ 0 := by
  rw [fib_succ_sub_goldenRatio_mul_fib]
  exact pow_ne_zero n (neg_ne_zero.mpr (inv_ne_zero Real.goldenRatio_ne_zero))

/-- **Alternating sign of the Fibonacci residual**:
$F_{n+1} - \varphi F_n > 0 \iff \mathrm{Even}\, n$. -/
theorem fib_succ_sub_goldenRatio_mul_fib_pos_iff (n : ℕ) :
    0 < (Nat.fib (n + 1) : ℝ) - Real.goldenRatio * (Nat.fib n : ℝ) ↔ Even n := by
  rw [fib_succ_sub_goldenRatio_mul_fib]
  have hpos : 0 < (Real.goldenRatio⁻¹) ^ n :=
    pow_pos (inv_pos.mpr Real.goldenRatio_pos) n
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_pow]
    exact ⟨fun _ ↦ he, fun _ ↦ hpos⟩
  · rw [ho.neg_pow]
    have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
    exact ⟨fun h ↦ False.elim (by linarith), fun h ↦ False.elim (hnot h)⟩

/-- $F_{n+1} - \varphi F_n < 0 \iff \mathrm{Odd}\, n$. -/
theorem fib_succ_sub_goldenRatio_mul_fib_neg_iff (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) - Real.goldenRatio * (Nat.fib n : ℝ) < 0 ↔ Odd n := by
  rw [fib_succ_sub_goldenRatio_mul_fib]
  have hpos : 0 < (Real.goldenRatio⁻¹) ^ n :=
    pow_pos (inv_pos.mpr Real.goldenRatio_pos) n
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_pow]
    have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr he
    exact ⟨fun h ↦ False.elim (by linarith), fun h ↦ False.elim (hnot h)⟩
  · rw [ho.neg_pow]
    exact ⟨fun _ ↦ ho, fun _ ↦ neg_neg_of_pos hpos⟩

/-- **Period-$2$ periodicity of the Fibonacci residual sign** (Section 6, line 316). -/
theorem fib_sign_periodic (n : ℕ) :
    (0 < (Nat.fib (n + 2 + 1) : ℝ) - Real.goldenRatio * (Nat.fib (n + 2) : ℝ)) ↔
      (0 < (Nat.fib (n + 1) : ℝ) - Real.goldenRatio * (Nat.fib n : ℝ)) := by
  rw [fib_succ_sub_goldenRatio_mul_fib_pos_iff, fib_succ_sub_goldenRatio_mul_fib_pos_iff,
    Nat.even_add]
  exact ⟨fun h ↦ h.mpr ⟨1, rfl⟩, fun h ↦ iff_of_true h ⟨1, rfl⟩⟩

/-- For $n \ge 5$, $T_{n+1} - \psi T_n > 0 \iff c(T_n) = 2$. -/
theorem tribonacci_succ_sub_psi_mul_pos_iff_cSeq_eq_two {n : ℕ} (hn : 5 ≤ n) :
    0 < (tribonacci (n + 1) : ℝ) - psi * (tribonacci n : ℝ) ↔
      cSeq (tribonacci n) = 2 := by
  rw [tribonacci_succ_sub_psi_mul_tribonacci, neg_pos, ← cSeq_tribonacci_eq_two_iff hn]

/-- For $n \ge 5$, $T_{n+1} - \psi T_n < 0 \iff c(T_n) = 1$. -/
theorem tribonacci_succ_sub_psi_mul_neg_iff_cSeq_eq_one {n : ℕ} (hn : 5 ≤ n) :
    (tribonacci (n + 1) : ℝ) - psi * (tribonacci n : ℝ) < 0 ↔
      cSeq (tribonacci n) = 1 := by
  rw [tribonacci_succ_sub_psi_mul_tribonacci, neg_lt_zero, ← cSeq_tribonacci_eq_one_iff hn]

/-- **Non-periodicity of the Tribonacci residual sign** (Section 6, lines 315–317 of
`arXiv:2510.10834v2`, repairing the $\varphi/\psi$ typo on line 317):
the sign of $T_{n+1} - \psi T_n$ is not eventually periodic for any period $d \ge 1$. -/
theorem not_eventually_periodic_tribonacci_sign {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ N : ℕ, ∀ m ≥ N,
      (0 < (tribonacci (m + d + 1) : ℝ) - psi * (tribonacci (m + d) : ℝ)) ↔
        (0 < (tribonacci (m + 1) : ℝ) - psi * (tribonacci m : ℝ)) := by
  rintro ⟨N, hN⟩
  obtain ⟨m, hmN, hm5, hne⟩ := exists_cSeq_tribonacci_ne_add hd N
  have hiff := hN m hmN
  rw [tribonacci_succ_sub_psi_mul_pos_iff_cSeq_eq_two (by omega),
    tribonacci_succ_sub_psi_mul_pos_iff_cSeq_eq_two hm5] at hiff
  rcases cSeq_eq_one_or_two (tribonacci m) with hm1 | hm2 <;>
    rcases cSeq_eq_one_or_two (tribonacci (m + d)) with hmd1 | hmd2 <;>
    omega

/-- In particular, the sign of $T_{n+1} - \psi T_n$ is not periodic for any period $d \ge 1$. -/
theorem not_periodic_tribonacci_sign {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∀ m : ℕ,
      (0 < (tribonacci (m + d + 1) : ℝ) - psi * (tribonacci (m + d) : ℝ)) ↔
        (0 < (tribonacci (m + 1) : ℝ) - psi * (tribonacci m : ℝ)) :=
  fun h ↦ not_eventually_periodic_tribonacci_sign hd ⟨0, fun m _ ↦ h m⟩

private lemma goldenRatio_lt_seven_fourths : Real.goldenRatio < (7 : ℝ) / 4 := by
  rw [Real.goldenRatio]
  have hsq : Real.sqrt 5 < (5 : ℝ) / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- **Source Erratum 3 (`trib2.tex:317`, `arXiv:2510.10834v2`)**:
Line 317 prints "the sign of $T_{n+1} - \varphi T_n$ is not periodic" with the golden ratio
$\varphi$ instead of the Tribonacci constant $\psi$. In fact, $T_{n+1} - \varphi T_n > 0$ for
every $n \ge 2$. -/
theorem erratum_trib_sub_goldenRatio_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (tribonacci (n + 1) : ℝ) - Real.goldenRatio * (tribonacci n : ℝ) := by
  have hphi : Real.goldenRatio < (7 : ℝ) / 4 := goldenRatio_lt_seven_fourths
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | rfl | hk5
    · rw [tribonacci_three, tribonacci_two]; push_cast; linarith
    · rw [tribonacci_four, tribonacci_three]; push_cast; linarith
    · rw [tribonacci_five, tribonacci_four]; push_cast; linarith
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      have h0 := ih m (by omega) (by omega)
      have h1 := ih (m + 1) (by omega) (by omega)
      have h2 := ih (m + 2) (by omega) (by omega)
      have hrec1 : (tribonacci (m + 3) : ℝ) =
          (tribonacci (m + 2) : ℝ) + (tribonacci (m + 1) : ℝ) + (tribonacci m : ℝ) := by
        exact_mod_cast tribonacci_add_three m
      have hrec2 : (tribonacci (m + 3 + 1) : ℝ) =
          (tribonacci (m + 2 + 1) : ℝ) + (tribonacci (m + 1 + 1) : ℝ) +
            (tribonacci (m + 1) : ℝ) := by
        exact_mod_cast tribonacci_add_three (m + 1)
      rw [show m + 1 + 1 = m + 2 by omega] at h1 hrec2
      rw [show m + 2 + 1 = m + 3 by omega] at h2 hrec2
      have hsum :
          (tribonacci (m + 3 + 1) : ℝ) - Real.goldenRatio * (tribonacci (m + 3) : ℝ) =
            ((tribonacci (m + 1) : ℝ) - Real.goldenRatio * (tribonacci m : ℝ)) +
              ((tribonacci (m + 2) : ℝ) - Real.goldenRatio * (tribonacci (m + 1) : ℝ)) +
              ((tribonacci (m + 3) : ℝ) - Real.goldenRatio * (tribonacci (m + 2) : ℝ)) := by
        rw [hrec2, hrec1]
        ring
      linarith

/-- Consequently, the sign of $T_{n+1} - \varphi T_n$ (as literally printed on `trib2.tex:317`) IS
eventually periodic (constant $+1$ for all $n \ge 2$, period $1$). -/
theorem erratum_trib_sub_goldenRatio_eventually_periodic (d : ℕ) :
    ∀ m ≥ 2,
      (0 < (tribonacci (m + d + 1) : ℝ) - Real.goldenRatio * (tribonacci (m + d) : ℝ)) ↔
        (0 < (tribonacci (m + 1) : ℝ) - Real.goldenRatio * (tribonacci m : ℝ)) := fun m hm ↦
  iff_of_true (erratum_trib_sub_goldenRatio_pos (by omega))
    (erratum_trib_sub_goldenRatio_pos hm)

/-! ### 3. Tribonacci Word Zero Positions $A_n$ (`List.tribZeroPos`) and
Dekking–Shallit–Sloane Bounds (`trib2.tex:322–335`) -/

/-- The Tribonacci shift function `Nat.tribShift` is Tribonacci-synchronized, witnessed directly
by the $3$-state DFA `Nat.tribShiftDFA` from `PaperLib.Combinatorics.Words.TribonacciWord`. -/
theorem isTribonacciSynchronized_tribShift :
    IsTribonacciSynchronized Nat.tribShift := by
  rw [isTribonacciSynchronized_def, isTribonacciRecognizable_def]
  let f : (Fin 2 → Bool) → Bool × Bool := fun a ↦ (a 0, a 1)
  refine ⟨Fin 3 × (Fin 2 → Fin 4), inferInstance,
    (Nat.tribShiftDFA.comap f).prodInter (tribTupleValidDFA 2), ?_⟩
  ext w
  have hzip : w.map f = (w.map (· 0)).zip (w.map (· 1)) := by
    induction w with
    | nil => rfl
    | cons a u ih => simp [f, ih]
  have hcomap : w ∈ (Nat.tribShiftDFA.comap f).accepts ↔ w.map f ∈ Nat.tribShiftDFA.accepts := by
    rw [DFA.mem_accepts, DFA.eval_comap, DFA.comap_accept, ← DFA.mem_accepts]
  rw [DFA.mem_prodInter_accepts_iff, hcomap, hzip, tribTupleValidDFA_accepts,
    mem_tribTupleLanguage_iff]
  change (w.map (· 0)).zip (w.map (· 1)) ∈ Nat.tribShiftDFA.accepts ∧ IsTribTupleValid w ↔
    IsTribTupleValid w ∧ evalTribTuple w 1 = Nat.tribShift (evalTribTuple w 0)
  constructor
  · rintro ⟨hacc, hval⟩
    refine ⟨hval, ?_⟩
    rw [evalTribTuple_apply, evalTribTuple_apply, evalTribWord_def, evalTribWord_def]
    exact (Nat.zip_mem_accepts_tribShiftDFA_iff (by simp)
      (isTribTupleValid_iff.mp hval 0) (isTribTupleValid_iff.mp hval 1)).mp hacc
  · rintro ⟨hval, heq⟩
    refine ⟨?_, hval⟩
    rw [evalTribTuple_apply, evalTribTuple_apply, evalTribWord_def, evalTribWord_def] at heq
    exact (Nat.zip_mem_accepts_tribShiftDFA_iff (by simp)
      (isTribTupleValid_iff.mp hval 0) (isTribTupleValid_iff.mp hval 1)).mpr heq

/-- **Tribonacci-synchronizability of $A_n = \mathrm{List.tribZeroPos}\, n$** (Section 6,
lines 322–329 of `arXiv:2510.10834v2`):
the sequence $A_n$ recording the $1$-indexed position of the $n$'th occurrence of $0$ in the
infinite Tribonacci word ${\bf TR} = 0102010\cdots$ (`List.tribWord`) is Tribonacci-synchronized. -/
theorem isTribonacciSynchronized_tribZeroPos :
    IsTribonacciSynchronized List.tribZeroPos := by
  have hshift : IsTribonacciRecognizable {v : Fin 2 → ℕ | v 1 = Nat.tribShift (v 0)} := by
    have h := isTribonacciSynchronized_tribShift
    rwa [isTribonacciSynchronized_def] at h
  have h00 : IsTribonacciRecognizable {v : Fin 2 → ℕ | v 0 = 0 ∧ v 1 = 0} :=
    (isTribonacciRecognizable_zero.comap ![0]).inter (isTribonacciRecognizable_zero.comap ![1])
  have hshift_succ : IsTribonacciRecognizable {v : Fin 2 → ℕ | v 1 = Nat.tribShift (v 0) + 1} := by
    have h1 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 2 = Nat.tribShift (x 0)} :=
      hshift.comap ![0, 2]
    have h2 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 2 + 1 = x 1} :=
      isTribonacciRecognizable_succ.comap ![2, 1]
    convert (h1.inter h2).ex using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨Nat.tribShift (v 0), by simp [Fin.snoc], by simpa [Fin.snoc] using h.symm⟩
    · rintro ⟨y, hy1, hy2⟩
      have hy : y = Nat.tribShift (v 0) := by simpa [Fin.snoc] using hy1
      subst hy
      simpa [Fin.snoc] using hy2.symm
  have hpos :
      IsTribonacciRecognizable
        {v : Fin 2 → ℕ | ∃ m : ℕ, m + 1 = v 0 ∧ v 1 = Nat.tribShift m + 1} := by
    have h1 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 2 + 1 = x 0} :=
      isTribonacciRecognizable_succ.comap ![2, 0]
    have h2 : IsTribonacciRecognizable {x : Fin 3 → ℕ | x 1 = Nat.tribShift (x 2) + 1} :=
      hshift_succ.comap ![2, 1]
    convert (h1.inter h2).ex using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact exists_congr fun m ↦ by simp [Fin.snoc]
  rw [isTribonacciSynchronized_def]
  convert h00.union hpos using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union, List.tribZeroPos_eq_tribShift]
  rcases eq_zero_or_pos (v 0) with hv0 | hvpos
  · simp [hv0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hvpos.ne'
    rw [hm]
    constructor
    · intro h
      right
      refine ⟨m, rfl, ?_⟩
      simpa using h
    · rintro (⟨h0, _⟩ | ⟨m', hm', h⟩)
      · omega
      · have : m' = m := by omega
        subst this
        simpa using h

/-- The infinite Tribonacci word ${\bf TR} = 0102010\cdots$ (`List.tribWord`) is
Tribonacci-automatic, witnessed directly by the $4$-state DFAO `List.tribWordDFAO` from
`PaperLib.Combinatorics.Words.TribonacciWord`. -/
theorem isTribonacciAutomatic_tribWord : IsTribonacciAutomatic List.tribWord := by
  rw [isTribonacciAutomatic_def]
  exact ⟨Fin 4, inferInstance, List.tribWordDFAO, List.tribWordDFAO_output_eval_tribRep⟩

/-! #### Dekking–Shallit–Sloane Bounds (`trib2.tex:332`) -/

private noncomputable def tailGeom (n : ℕ) : ℝ :=
  if n ≤ 6 then 0
  else (122 / 26 : ℝ) * ((74 / 100 : ℝ) ^ 8 - (74 / 100 : ℝ) ^ (n + 2))

private lemma tailGeom_succ (n : ℕ) :
    tailGeom (n + 1) =
      tailGeom n + if 6 ≤ n then (122 / 100 : ℝ) * (74 / 100 : ℝ) ^ (n + 2) else 0 := by
  unfold tailGeom
  by_cases hn6 : n < 6
  · have h1 : n + 1 ≤ 6 := by omega
    have h2 : n ≤ 6 := by omega
    have h3 : ¬ 6 ≤ n := by omega
    simp [h1, h2, h3]
  · rcases eq_or_lt_of_le (not_lt.mp hn6) with rfl | hgt
    · simp only [show ¬ (6 + 1 ≤ 6) by omega, ↓reduceIte, show (6 : ℕ) ≤ 6 by omega,
        zero_add]
      ring
    · have h1 : ¬ n + 1 ≤ 6 := by omega
      have h2 : ¬ n ≤ 6 := by omega
      have h3 : 6 ≤ n := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]
      ring

private lemma tailGeom_le (n : ℕ) : tailGeom n ≤ (122 / 26 : ℝ) * (74 / 100 : ℝ) ^ 8 := by
  unfold tailGeom
  split_ifs
  · positivity
  · have hnn : 0 ≤ (74 / 100 : ℝ) ^ (n + 2) := by positivity
    nlinarith

private noncomputable def posStepCap (m : ℕ) : ℝ :=
  if m = 2 then 36 / 100
  else if m = 5 then 15 / 100
  else if 6 ≤ m then (122 / 100 : ℝ) * (74 / 100 : ℝ) ^ (m + 2)
  else 0

private noncomputable def negStepCap (m : ℕ) : ℝ :=
  if m = 0 then 17 / 100
  else if m = 1 then 33 / 100
  else if m = 3 then 13 / 100
  else if m = 4 then 10 / 100
  else if 6 ≤ m then (122 / 100 : ℝ) * (74 / 100 : ℝ) ^ (m + 2)
  else 0

private noncomputable def posSumCap : ℕ → ℝ
  | 0 => 0
  | m + 1 => posSumCap m + posStepCap m

private noncomputable def negSumCap : ℕ → ℝ
  | 0 => 0
  | m + 1 => negSumCap m + negStepCap m

private lemma posStepCap_nonneg (m : ℕ) : 0 ≤ posStepCap m := by
  unfold posStepCap; split_ifs <;> positivity

private lemma negStepCap_nonneg (m : ℕ) : 0 ≤ negStepCap m := by
  unfold negStepCap; split_ifs <;> positivity

private lemma tribResidual_le_posStepCap (m : ℕ) :
    tribResidual (m + 2) ≤ posStepCap m := by
  have h1 := psi_gt_183928
  have h2 := psi_lt_183929
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ 6 ≤ m by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | hm6
  · have hr := psi_mul_tribonacci_sub_succ 2
    rw [tribonacci_two, tribonacci_three] at hr; push_cast at hr
    simp only [posStepCap, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 5 by decide,
      show ¬ 6 ≤ (0 : ℕ) by decide, ↓reduceIte]; linarith
  · have hr := psi_mul_tribonacci_sub_succ 3
    rw [tribonacci_three, tribonacci_four] at hr; push_cast at hr
    simp only [posStepCap, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 5 by decide,
      show ¬ 6 ≤ (1 : ℕ) by decide, ↓reduceIte]; linarith
  · have hr := psi_mul_tribonacci_sub_succ 4
    rw [tribonacci_four, tribonacci_five] at hr; push_cast at hr
    simp only [posStepCap, ↓reduceIte]; linarith
  · have hr := psi_mul_tribonacci_sub_succ 5
    rw [tribonacci_five, tribonacci_six] at hr; push_cast at hr
    simp only [posStepCap, show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 5 by decide,
      show ¬ 6 ≤ (3 : ℕ) by decide, ↓reduceIte]; linarith
  · have hr := psi_mul_tribonacci_sub_succ 6
    rw [tribonacci_six, tribonacci_seven] at hr; push_cast at hr
    simp only [posStepCap, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 5 by decide,
      show ¬ 6 ≤ (4 : ℕ) by decide, ↓reduceIte]; linarith
  · have hr := psi_mul_tribonacci_sub_succ 7
    rw [tribonacci_seven, tribonacci_eight] at hr; push_cast at hr
    simp only [posStepCap, show (5 : ℕ) ≠ 2 by decide, ↓reduceIte]; linarith
  · simp only [posStepCap, show m ≠ 2 by omega, show m ≠ 5 by omega, hm6, ↓reduceIte]
    have habs := (abs_le.mp (abs_tribResidual_le (m + 2))).2
    have hpow : ‖alpha‖ ^ (m + 2) ≤ (74 / 100 : ℝ) ^ (m + 2) :=
      pow_le_pow_left₀ norm_alpha_pos.le norm_alpha_lt_74_div_100.le (m + 2)
    have hc2 : ‖c2 * ((psi : ℂ) - alpha)‖ ≤ 61 / 100 := norm_c2_mul_psi_sub_alpha_lt.le
    have hnn : 0 ≤ ‖alpha‖ ^ (m + 2) := pow_nonneg norm_alpha_pos.le (m + 2)
    nlinarith [norm_c2_mul_psi_sub_alpha_pos]

private lemma neg_tribResidual_le_negStepCap (m : ℕ) :
    -tribResidual (m + 2) ≤ negStepCap m := by
  have h1 := psi_gt_183928
  have h2 := psi_lt_183929
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ 6 ≤ m by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | hm6
  · have hr := psi_mul_tribonacci_sub_succ 2
    rw [tribonacci_two, tribonacci_three] at hr; push_cast at hr
    simp only [negStepCap, ↓reduceIte]; linarith
  · have hr := psi_mul_tribonacci_sub_succ 3
    rw [tribonacci_three, tribonacci_four] at hr; push_cast at hr
    simp only [negStepCap, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; linarith
  · have hr := psi_mul_tribonacci_sub_succ 4
    rw [tribonacci_four, tribonacci_five] at hr; push_cast at hr
    simp only [negStepCap, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide,
      show ¬ 6 ≤ (2 : ℕ) by decide, ↓reduceIte]; linarith
  · have hr := psi_mul_tribonacci_sub_succ 5
    rw [tribonacci_five, tribonacci_six] at hr; push_cast at hr
    simp only [negStepCap, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      ↓reduceIte]; linarith
  · have hr := psi_mul_tribonacci_sub_succ 6
    rw [tribonacci_six, tribonacci_seven] at hr; push_cast at hr
    simp only [negStepCap, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]; linarith
  · have hr := psi_mul_tribonacci_sub_succ 7
    rw [tribonacci_seven, tribonacci_eight] at hr; push_cast at hr
    simp only [negStepCap, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
      show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
      show ¬ 6 ≤ (5 : ℕ) by decide, ↓reduceIte]; linarith
  · simp only [negStepCap, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 3 by omega,
      show m ≠ 4 by omega, hm6, ↓reduceIte]
    have habs := (abs_le.mp (abs_tribResidual_le (m + 2))).1
    have hpow : ‖alpha‖ ^ (m + 2) ≤ (74 / 100 : ℝ) ^ (m + 2) :=
      pow_le_pow_left₀ norm_alpha_pos.le norm_alpha_lt_74_div_100.le (m + 2)
    have hc2 : ‖c2 * ((psi : ℂ) - alpha)‖ ≤ 61 / 100 := norm_c2_mul_psi_sub_alpha_lt.le
    have hnn : 0 ≤ ‖alpha‖ ^ (m + 2) := pow_nonneg norm_alpha_pos.le (m + 2)
    nlinarith [norm_c2_mul_psi_sub_alpha_pos]

private lemma posSumCap_le (n : ℕ) : posSumCap n ≤ 51 / 100 + tailGeom n := by
  induction n with
  | zero => simp [posSumCap, tailGeom]; norm_num
  | succ m ih =>
    rw [posSumCap, tailGeom_succ]
    by_cases hm6 : 6 ≤ m
    · simp only [posStepCap, show m ≠ 2 by omega, show m ≠ 5 by omega, hm6, ↓reduceIte] at ⊢
      linarith
    · rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [posSumCap, posStepCap, tailGeom] <;> norm_num

private lemma negSumCap_le (n : ℕ) : negSumCap n ≤ 73 / 100 + tailGeom n := by
  induction n with
  | zero => simp [negSumCap, tailGeom]; norm_num
  | succ m ih =>
    rw [negSumCap, tailGeom_succ]
    by_cases hm6 : 6 ≤ m
    · simp only [negStepCap, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 3 by omega,
        show m ≠ 4 by omega, hm6, ↓reduceIte] at ⊢
      linarith
    · rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [negSumCap, negStepCap, tailGeom] <;> norm_num

private lemma word_shift_residual_bounds (w : List Bool) :
    -negSumCap w.length ≤ psi * (w.tribVal : ℝ) - ((w ++ [false]).tribVal : ℝ) ∧
      psi * (w.tribVal : ℝ) - ((w ++ [false]).tribVal : ℝ) ≤ posSumCap w.length := by
  induction w with
  | nil =>
    simp [posSumCap, negSumCap, List.tribVal_nil]
  | cons b u ih =>
    rw [List.length_cons, posSumCap, negSumCap, List.cons_append, List.tribVal_cons,
      List.tribVal_cons, List.length_append, List.length_singleton]
    have hstep := psi_mul_tribonacci_sub_succ (u.length + 2)
    rw [tribonacci_def, tribonacci_def] at hstep
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ⟨by linarith [ih.1, negStepCap_nonneg u.length],
        by linarith [ih.2, posStepCap_nonneg u.length]⟩
    · simp only [↓reduceIte, Nat.cast_add]
      have hpos := tribResidual_le_posStepCap u.length
      have hneg := neg_tribResidual_le_negStepCap u.length
      have hlen : u.length + 1 + 2 = (u.length + 2) + 1 := by omega
      rw [hlen]
      exact ⟨by linarith [ih.1, hstep, hneg], by linarith [ih.2, hstep, hpos]⟩

/-- **Dekking–Shallit–Sloane lower bound (`trib2.tex:332`)**:
for every $n \in \mathbb{N}$, $\lfloor \psi n \rfloor - 1 \le A_n$, where
$A_n = \mathrm{List.tribZeroPos}\, n$ is the $1$-indexed position of the $n$'th $0$
in ${\bf TR}$. -/
theorem dekking_shallit_sloane_lower (n : ℕ) :
    aSeq n - 1 ≤ (List.tribZeroPos n : ℤ) := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp [aSeq_zero]
  · set w : List Bool := (n - 1).tribRep
    have hw : w.No111 := Nat.no111_tribRep (n - 1)
    have hval : w.tribVal = n - 1 := Nat.tribVal_tribRep (n - 1)
    have hshift : (w ++ [false]).tribVal = Nat.tribShift (n - 1) := by
      rw [← hval]
      exact (Nat.tribShift_tribVal_of_no111 hw).symm
    have hA : List.tribZeroPos n = Nat.tribShift (n - 1) + 1 := by
      rw [List.tribZeroPos_eq_tribShift]
      simp [hn.ne']
    have hres := (word_shift_residual_bounds w).2
    have hcap : posSumCap w.length ≤ 51 / 100 + (122 / 26 : ℝ) * (74 / 100 : ℝ) ^ 8 := by
      linarith [posSumCap_le w.length, tailGeom_le w.length]
    rw [hval, hshift] at hres
    have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcast_sub] at hres
    have htail : (51 / 100 : ℝ) + (122 / 26 : ℝ) * (74 / 100 : ℝ) ^ 8 < 94 / 100 := by norm_num
    have hpsi := psi_lt_183929
    have hlt : psi * (n : ℝ) < (List.tribZeroPos n : ℝ) + 2 := by
      rw [hA]
      push_cast
      linarith
    have hfl : (aSeq n : ℝ) ≤ psi * (n : ℝ) := by
      rw [aSeq_def]
      exact Int.floor_le (psi * (n : ℝ))
    have hlt_int : (aSeq n : ℝ) < (((List.tribZeroPos n : ℤ) + 2 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hlt_z : aSeq n < (List.tribZeroPos n : ℤ) + 2 := by exact_mod_cast hlt_int
    omega

/-- **Dekking–Shallit–Sloane upper bound (`trib2.tex:332`)**:
for every $n \in \mathbb{N}$, $A_n \le \lfloor \psi n \rfloor + 1$. -/
theorem dekking_shallit_sloane_upper (n : ℕ) :
    (List.tribZeroPos n : ℤ) ≤ aSeq n + 1 := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp [aSeq_zero]
  · set w : List Bool := (n - 1).tribRep
    have hw : w.No111 := Nat.no111_tribRep (n - 1)
    have hval : w.tribVal = n - 1 := Nat.tribVal_tribRep (n - 1)
    have hshift : (w ++ [false]).tribVal = Nat.tribShift (n - 1) := by
      rw [← hval]
      exact (Nat.tribShift_tribVal_of_no111 hw).symm
    have hA : List.tribZeroPos n = Nat.tribShift (n - 1) + 1 := by
      rw [List.tribZeroPos_eq_tribShift]
      simp [hn.ne']
    have hres := (word_shift_residual_bounds w).1
    have hcap : negSumCap w.length ≤ 73 / 100 + (122 / 26 : ℝ) * (74 / 100 : ℝ) ^ 8 := by
      linarith [negSumCap_le w.length, tailGeom_le w.length]
    rw [hval, hshift] at hres
    have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcast_sub] at hres
    have htail : (73 / 100 : ℝ) + (122 / 26 : ℝ) * (74 / 100 : ℝ) ^ 8 < 116 / 100 := by norm_num
    have hpsi := psi_gt_183928
    have hle : (((List.tribZeroPos n : ℤ) - 1 : ℤ) : ℝ) ≤ psi * (n : ℝ) := by
      rw [hA]
      push_cast
      linarith
    have hle_z : (List.tribZeroPos n : ℤ) - 1 ≤ aSeq n := by
      rw [aSeq_def]
      exact Int.le_floor.mpr hle
    omega

/-- **Dekking–Shallit–Sloane approximation theorem (Section 6, line 332 of
`arXiv:2510.10834v2`)**:
for every $n \in \mathbb{N}$,
$\lfloor \psi n \rfloor - 1 \le A_n \le \lfloor \psi n \rfloor + 1$. -/
theorem dekking_shallit_sloane_bounds (n : ℕ) :
    aSeq n - 1 ≤ (List.tribZeroPos n : ℤ) ∧ (List.tribZeroPos n : ℤ) ≤ aSeq n + 1 :=
  ⟨dekking_shallit_sloane_lower n, dekking_shallit_sloane_upper n⟩

/-- Natural-number form of the Dekking–Shallit–Sloane approximation for `aNatSeq`. -/
theorem dekking_shallit_sloane_bounds_nat (n : ℕ) :
    aNatSeq n - 1 ≤ List.tribZeroPos n ∧ List.tribZeroPos n ≤ aNatSeq n + 1 := by
  have h := dekking_shallit_sloane_bounds n
  rw [← natCast_aNatSeq n] at h
  omega

/-- Beatty-sequence form of the Dekking–Shallit–Sloane approximation linking
`Beatty.natSeq psi n` directly to `List.tribZeroPos n`:
$\lfloor \psi n \rfloor - 1 \le A_n \le \lfloor \psi n \rfloor + 1$ for every $n \in \mathbb{N}$. -/
theorem dekking_shallit_sloane_bounds_beatty (n : ℕ) :
    (Beatty.natSeq psi n : ℤ) - 1 ≤ (List.tribZeroPos n : ℤ) ∧
      (List.tribZeroPos n : ℤ) ≤ (Beatty.natSeq psi n : ℤ) + 1 := by
  rw [← aNatSeq_eq_beattyNatSeq n, natCast_aNatSeq n]
  exact dekking_shallit_sloane_bounds n

end Papers.arxiv_2510_10834
