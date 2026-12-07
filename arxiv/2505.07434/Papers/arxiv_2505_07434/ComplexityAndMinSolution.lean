module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Viglietta, Yasuyuki Kachi,
   "Efficient Lifting of Discrete Logarithms Modulo Prime Powers", arXiv:2505.07434,
   https://arxiv.org/abs/2505.07434v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giovanni Viglietta and Yasuyuki Kachi,
"Efficient Lifting of Discrete Logarithms Modulo Prime Powers", arXiv:2505.07434 (v2),
https://arxiv.org/abs/2505.07434v2. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, algorithms, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07434.BachComparison
public import Papers.arxiv_2505_07434.Correctness

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worst-Case Modular-Multiplication Bounds and Minimal-Solution Characterization

End-to-end worst-case modular-multiplication complexity theorems for Listings 1 and 3 and exact
minimal-solution characterizations for Section 5 of Giovanni Viglietta and Yasuyuki Kachi,
*Efficient Lifting of Discrete Logarithms Modulo Prime Powers* (`arXiv:2505.07434v2`), formalized
in Lean under standard Lean axioms.

This module connects the exact execution counters (`discreteLogLiftMulCount` and
`discreteLogLiftOptMulCount`) defined in `Algorithm.lean` to the Section 4 worst-case bounds and
the asymptotic big-$O$ comparisons in `BachComparison.lean`, and proves the Section 5 theorems
characterizing the full solution set modulo $\mathrm{ord}_{p^k}(a)$ and proving that the returned
exponent is the minimum nonnegative discrete logarithm modulo $p^k$ both when
$\mathrm{ord}_p(a) = p - 1$ (for `discreteLogLift` / `discreteLogLiftOpt`) and unconditionally (for
`discreteLogLiftOrder` / `discreteLogLiftOptOrder`).

## Main declarations

- **Worst-case modular-multiplication bounds (Abstract, Section 4, Section 5)**:
  - `prelimMulCount_le`: `prelimMulCount p s z ≤ 4 * Nat.clog 2 p` whenever `2 ≤ p` and
    `0 < s ≤ p`.
  - `liftStepCost_le`, `liftStepCostOpt_le`: per-iteration modular-multiplication bounds across
    the linear, quadratic, and exponentiation regimes.
  - `liftLoopMulCount_le`: worst-case loop bound
    `2 * liftLoopMulCount p k m b' g c e v r ≤ k * (4 * Nat.clog 2 p + 3)` when `1 ≤ r`
    (Section 4, line 386).
  - `liftLoopOptMulCount_le`: worst-case optimized loop bound
    `liftLoopOptMulCount p k m b' g c e v r ≤ k * (Nat.clog 2 p + 2)` when `1 ≤ r`
    (`\label{e:new2}`, line 447).
  - `discreteLogLiftMulCount_le`: end-to-end worst-case bound for Listing 1 (Section 4, line 386).
  - `discreteLogLiftOptMulCount_le`: end-to-end worst-case bound
    `discreteLogLiftOptMulCount a z b p k ≤ k * (Nat.clog 2 p + 2) + 4 * Nat.clog 2 p` for
    Listing 3 (Abstract line 74, Section 4 `\label{e:new2}`, Section 5 line 461).
  - `discreteLogLiftOptMulCount_none_le`: early-exit bound `≤ 4 * Nat.clog 2 p` when no solution
    exists (Section 4, lines 387, 453).
  - `discreteLogLiftOptMulCount_overhead_isBigO_log`: asymptotic big-$O$ overhead bound
    `O(Real.log p)` matching `k * (⌈log₂ p⌉ + 2) + O(log p)`.
- **Section 5 solution periodicity and minimal-solution theorems**:
  - `pow_modEq_add_mul_orderOf`, `solutionSet_empty_or_infinite`: periodicity modulo
    `orderOf (a : ZMod (p ^ k))` and empty-or-infinite dichotomy (Section 5, line 456).
  - `discreteLogLiftOrder_lt_orderOf`, `discreteLogLiftOrder_isLeast`,
    `discreteLogLiftOptOrder_isLeast`: the Section 5 `orderOf (a : ZMod p)` variants return a
    value strictly below `orderOf (a : ZMod (p ^ k))`, hence the minimum nonnegative solution.
  - `discreteLogLift_isLeast_quotient`: `discreteLogLift` expresses its output as
    `(p - 1) * y + z % (p - 1)` with minimal nonnegative `y` (Section 5, line 458).
  - `discreteLogLift_eq_order_of_orderOf_eq_sub_one`,
    `discreteLogLift_isLeast_of_orderOf_eq_sub_one`,
    `discreteLogLiftOpt_isLeast_of_orderOf_eq_sub_one`: when `orderOf (a : ZMod p) = p - 1`,
    Listings 1 and 3 themselves return the minimum nonnegative solution modulo `p ^ k`.

## Source correspondence

- Abstract (`line 74`), Section 4 (`\label{s:4}`, `lines 371–387`,
  `lines 445–453`), and Section 5 (`lines 460–462`):
  `prelimMulCount_le`, `liftStepCost_le`, `liftStepCostOpt_le`, `liftLoopMulCount_le`,
  `liftLoopOptMulCount_le`, `discreteLogLiftMulCount_le`, `discreteLogLiftOptMulCount_le`,
  `discreteLogLiftOptMulCount_none_le`, `discreteLogLiftOptMulCount_overhead_isBigO_log`.
- Section 5 (`\label{s:5}`, `lines 456–459`):
  `pow_modEq_add_mul_orderOf`, `solutionSet_empty_or_infinite`,
  `discreteLogLiftOrder_lt_orderOf`, `discreteLogLiftOrder_isLeast`,
  `discreteLogLiftOptOrder_isLeast`, `discreteLogLift_isLeast_quotient`,
  `discreteLogLift_eq_order_of_orderOf_eq_sub_one`,
  `discreteLogLift_isLeast_of_orderOf_eq_sub_one`,
  `discreteLogLiftOpt_isLeast_of_orderOf_eq_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_07434

open ZMod

/-! ### Preliminary and per-step modular-multiplication bounds -/

/-- Whenever `2 ≤ p` and `0 < s ≤ p`, the preliminary modular-multiplication count modulo `p ^ k`
(`c0` and `e0`) is at most `4 * Nat.clog 2 p`. -/
theorem prelimMulCount_le {p s : ℕ} (hp2 : 2 ≤ p) (hs_pos : 0 < s) (hs : s ≤ p) (z : ℕ) :
    prelimMulCount p s z ≤ 4 * Nat.clog 2 p := by
  rw [prelimMulCount_def]
  have hz_le : z % s ≤ p := (le_of_lt (Nat.mod_lt z hs_pos)).trans hs
  have h1 : powMulCount (z % s) ≤ 2 * Nat.clog 2 p :=
    (powMulCount_le_two_mul_clog (z % s)).trans
      (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 hz_le))
  have he_le : (if p = 2 then 2 else s) ≤ p := by
    split_ifs <;> omega
  have h2 : powMulCount (if p = 2 then 2 else s) ≤ 2 * Nat.clog 2 p :=
    (powMulCount_le_two_mul_clog _).trans (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 he_le))
  omega

private lemma powMulCount_pair_add_one_le {p d : ℕ} (hp2 : 2 ≤ p) (hd : d < p) :
    powMulCount d + powMulCount (p - d) + 1 ≤ 4 * Nat.clog 2 p := by
  rcases eq_or_lt_of_le hp2 with rfl | hp3
  · have hc2 : Nat.clog 2 2 = 1 := by decide
    have hp2_val : powMulCount 2 = 1 := by
      rw [powMulCount_of_two_le le_rfl]
      simp only [Nat.div_self Nat.zero_lt_two, powMulCount_one, Nat.mod_self]
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · simp only [powMulCount_zero, Nat.sub_zero, hp2_val, hc2]
      omega
    · simp only [powMulCount_one, Nat.reduceSub, hc2]
      omega
  · have hclog2 : 2 ≤ Nat.clog 2 p :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ 1 < p)
    have hhalf : ∀ x, x ≤ p / 2 → powMulCount x + 1 ≤ 2 * Nat.clog 2 p := by
      intro x hx
      rcases lt_or_ge x 2 with hx2 | hx2
      · obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
        · simp only [powMulCount_zero]; omega
        · simp only [powMulCount_one]; omega
      · have hlog_x : Nat.log 2 x ≤ Nat.log 2 (p / 2) := Nat.log_mono_right hx
        have hlog_p : Nat.log 2 p = Nat.log 2 (p / 2) + 1 :=
          Nat.log_of_one_lt_of_le Nat.one_lt_two (by omega)
        have hle_clog : Nat.log 2 p ≤ Nat.clog 2 p := Nat.log_le_clog 2 p
        have hmul_x := powMulCount_le_two_mul_log x
        omega
    have hbig : ∀ y, y ≤ p → powMulCount y ≤ 2 * Nat.clog 2 p := fun y hy ↦
      (powMulCount_le_two_mul_clog y).trans (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 hy))
    rcases le_or_gt d (p / 2) with hd_lo | hd_hi
    · have h1 := hhalf d hd_lo
      have h2 := hbig (p - d) (Nat.sub_le p d)
      omega
    · have h1 := hbig d (le_of_lt hd)
      have h2 := hhalf (p - d) (by omega)
      omega

/-- Per-iteration modular-multiplication bound for `liftLoop`: `2` in the linear truncation regime
`k ≤ r + r`, and at most `4 * Nat.clog 2 p + 1` otherwise when `2 ≤ p` and `d < p`. -/
theorem liftStepCost_le {p k d r : ℕ} (hp2 : 2 ≤ p) (hd : d < p) :
    liftStepCost p k d r ≤ if k ≤ r + r then 2 else 4 * Nat.clog 2 p + 1 := by
  rw [liftStepCost_def]
  split_ifs with h2r
  · exact le_rfl
  · have hpair := powMulCount_pair_add_one_le hp2 hd
    omega

/-- Per-iteration modular-multiplication bound for `liftLoopOpt`: `2` when `k ≤ 2 * r`, `3` when
`2 * r < k ≤ 3 * r`, and at most `3 * Nat.clog 2 p + 1` when `3 * r < k` (for `2 ≤ p`, `d ≤ p`). -/
theorem liftStepCostOpt_le {p k d r : ℕ} (hp2 : 2 ≤ p) (hd : d ≤ p) :
    liftStepCostOpt p k d r ≤
      if k ≤ r + r then 2
      else if k ≤ r + r + r then 3
      else 3 * Nat.clog 2 p + 1 := by
  rw [liftStepCostOpt_def]
  split_ifs with h2r h3r
  · exact le_rfl
  · exact le_rfl
  · exact Nat.add_le_add_right (powDualMulCount_default_le_three_mul_clog hd hp2) 1

/-! ### Range-sum counting for the basic and optimized main loops -/

private def basicRegimeCost (p k i : ℕ) : ℕ :=
  if k ≤ i + i then 2 else 4 * Nat.clog 2 p + 1

private def optRegimeCost (p k i : ℕ) : ℕ :=
  if k ≤ i + i then 2
  else if k ≤ i + i + i then 3
  else 3 * Nat.clog 2 p + 1

private lemma liftLoopMulCount_le_sum {p : ℕ} (hp2 : 2 ≤ p) (k : ℕ)
    (m b' g c e v : ℤ) (r : ℕ) :
    liftLoopMulCount p k m b' g c e v r ≤
      ∑ i ∈ Finset.Ico r k, basicRegimeCost p k i := by
  generalize hn : k - r = n
  induction n using Nat.strong_induction_on generalizing c e v r with
  | ind n ih =>
    by_cases hcond : b' ≠ c ∧ r < k
    · rcases hcond with ⟨hbc, hrk⟩
      rw [liftLoopMulCount_step p k m b' g c e v r hbc hrk]
      dsimp only
      have hd_lt : liftDigit p b' c v g < p := liftDigit_lt (by omega) b' c v g
      have hstep : liftStepCost p k (liftDigit p b' c v g) r ≤ basicRegimeCost p k r :=
        liftStepCost_le hp2 hd_lt
      have hlt : k - (r + 1) < n := by omega
      have hrec := ih (k - (r + 1)) hlt
        ((c * (liftStepPair p k m e (liftDigit p b' c v g) r).1) % m)
        (liftStepPair p k m e (liftDigit p b' c v g) r).2
        (v * (p : ℤ)) (r + 1) rfl
      have hico :
          ∑ i ∈ Finset.Ico r k, basicRegimeCost p k i =
            basicRegimeCost p k r + ∑ i ∈ Finset.Ico (r + 1) k, basicRegimeCost p k i := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hrk, add_comm]
      rw [hico]
      exact Nat.add_le_add hstep hrec
    · rw [liftLoopMulCount_stop p k m b' g c e v r hcond]
      exact Nat.zero_le _

private lemma liftLoopOptMulCount_le_sum {p : ℕ} (hp2 : 2 ≤ p) (k : ℕ)
    (m b' g c e v : ℤ) (r : ℕ) :
    liftLoopOptMulCount p k m b' g c e v r ≤
      ∑ i ∈ Finset.Ico r k, optRegimeCost p k i := by
  generalize hn : k - r = n
  induction n using Nat.strong_induction_on generalizing c e v r with
  | ind n ih =>
    by_cases hcond : b' ≠ c ∧ r < k
    · rcases hcond with ⟨hbc, hrk⟩
      rw [liftLoopOptMulCount_step p k m b' g c e v r hbc hrk]
      dsimp only
      have hd_le : liftDigit p b' c v g ≤ p := le_of_lt (liftDigit_lt (by omega) b' c v g)
      have hstep : liftStepCostOpt p k (liftDigit p b' c v g) r ≤ optRegimeCost p k r :=
        liftStepCostOpt_le hp2 hd_le
      have hlt : k - (r + 1) < n := by omega
      have hrec := ih (k - (r + 1)) hlt
        ((c * (liftStepPairOpt p k m e (liftDigit p b' c v g) r).1) % m)
        (liftStepPairOpt p k m e (liftDigit p b' c v g) r).2
        (v * (p : ℤ)) (r + 1) rfl
      have hico :
          ∑ i ∈ Finset.Ico r k, optRegimeCost p k i =
            optRegimeCost p k r + ∑ i ∈ Finset.Ico (r + 1) k, optRegimeCost p k i := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hrk, add_comm]
      rw [hico]
      exact Nat.add_le_add hstep hrec
    · rw [liftLoopOptMulCount_stop p k m b' g c e v r hcond]
      exact Nat.zero_le _

private lemma sum_basicRegimeCost_Ico_one_le (p k : ℕ) :
    2 * (∑ i ∈ Finset.Ico 1 k, basicRegimeCost p k i) ≤ k * (4 * Nat.clog 2 p + 3) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  · set mid := (k + 1) / 2
    have h1_mid : 1 ≤ mid := by omega
    have hmid_k : mid ≤ k := by omega
    have hsplit :
        (∑ i ∈ Finset.Ico 1 k, basicRegimeCost p k i) =
          (∑ i ∈ Finset.Ico 1 mid, basicRegimeCost p k i) +
            (∑ i ∈ Finset.Ico mid k, basicRegimeCost p k i) :=
      (Finset.sum_Ico_consecutive _ h1_mid hmid_k).symm
    have hsum1 :
        (∑ i ∈ Finset.Ico 1 mid, basicRegimeCost p k i) =
          (mid - 1) * (4 * Nat.clog 2 p + 1) := by
      have hcongr : ∀ i ∈ Finset.Ico 1 mid, basicRegimeCost p k i = 4 * Nat.clog 2 p + 1 := by
        intro i hi
        have hi_lt : i < mid := (Finset.mem_Ico.mp hi).2
        rw [basicRegimeCost, ite_eq_right (by omega : ¬ k ≤ i + i)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hsum2 :
        (∑ i ∈ Finset.Ico mid k, basicRegimeCost p k i) = (k - mid) * 2 := by
      have hcongr : ∀ i ∈ Finset.Ico mid k, basicRegimeCost p k i = 2 := by
        intro i hi
        have hi_ge : mid ≤ i := (Finset.mem_Ico.mp hi).1
        rw [basicRegimeCost, ite_eq_left (by omega : k ≤ i + i)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hmid_sub : mid - 1 ≤ k / 2 := by omega
    have hmul_c : (mid - 1) * (4 * Nat.clog 2 p) ≤ (k / 2) * (4 * Nat.clog 2 p) :=
      Nat.mul_le_mul_right _ hmid_sub
    have h2div : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
    have hclog_term : 2 * ((mid - 1) * (4 * Nat.clog 2 p)) ≤ k * (4 * Nat.clog 2 p) := by
      calc
        2 * ((mid - 1) * (4 * Nat.clog 2 p))
            ≤ 2 * ((k / 2) * (4 * Nat.clog 2 p)) := Nat.mul_le_mul_left 2 hmul_c
        _ = (2 * (k / 2)) * (4 * Nat.clog 2 p) := by ring
        _ ≤ k * (4 * Nat.clog 2 p) := Nat.mul_le_mul_right _ h2div
    have hconst_term : 2 * ((mid - 1) + (k - mid) * 2) ≤ 3 * k := by omega
    rw [hsplit, hsum1, hsum2]
    calc
      2 * ((mid - 1) * (4 * Nat.clog 2 p + 1) + (k - mid) * 2)
          = 2 * ((mid - 1) * (4 * Nat.clog 2 p)) + 2 * ((mid - 1) + (k - mid) * 2) := by ring
      _ ≤ k * (4 * Nat.clog 2 p) + 3 * k := Nat.add_le_add hclog_term hconst_term
      _ = k * (4 * Nat.clog 2 p + 3) := by ring

private lemma sum_optRegimeCost_Ico_one_le (p k : ℕ) :
    ∑ i ∈ Finset.Ico 1 k, optRegimeCost p k i ≤ k * (Nat.clog 2 p + 2) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  · set t1 := max 1 ((k + 2) / 3)
    set t2 := (k + 1) / 2
    have h1_t1 : 1 ≤ t1 := le_max_left _ _
    have ht1_t2 : t1 ≤ t2 := by omega
    have ht2_k : t2 ≤ k := by omega
    have hsplit :
        (∑ i ∈ Finset.Ico 1 k, optRegimeCost p k i) =
          (∑ i ∈ Finset.Ico 1 t1, optRegimeCost p k i) +
            (∑ i ∈ Finset.Ico t1 t2, optRegimeCost p k i) +
              (∑ i ∈ Finset.Ico t2 k, optRegimeCost p k i) := by
      rw [Finset.sum_Ico_consecutive _ h1_t1 ht1_t2,
        Finset.sum_Ico_consecutive _ (h1_t1.trans ht1_t2) ht2_k]
    have hs1 :
        (∑ i ∈ Finset.Ico 1 t1, optRegimeCost p k i) =
          (t1 - 1) * (3 * Nat.clog 2 p + 1) := by
      have hcongr : ∀ i ∈ Finset.Ico 1 t1, optRegimeCost p k i = 3 * Nat.clog 2 p + 1 := by
        intro i hi
        have hi_lt : i < t1 := (Finset.mem_Ico.mp hi).2
        have hlt_div : i < (k + 2) / 3 := by omega
        rw [optRegimeCost, ite_eq_right (by omega : ¬ k ≤ i + i),
          ite_eq_right (by omega : ¬ k ≤ i + i + i)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hs2 :
        (∑ i ∈ Finset.Ico t1 t2, optRegimeCost p k i) = (t2 - t1) * 3 := by
      have hcongr : ∀ i ∈ Finset.Ico t1 t2, optRegimeCost p k i = 3 := by
        intro i hi
        have hi_ge : t1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hi_lt : i < t2 := (Finset.mem_Ico.mp hi).2
        have hge_div : (k + 2) / 3 ≤ i := (le_max_right _ _).trans hi_ge
        rw [optRegimeCost, ite_eq_right (by omega : ¬ k ≤ i + i),
          ite_eq_left (by omega : k ≤ i + i + i)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hs3 :
        (∑ i ∈ Finset.Ico t2 k, optRegimeCost p k i) = (k - t2) * 2 := by
      have hcongr : ∀ i ∈ Finset.Ico t2 k, optRegimeCost p k i = 2 := by
        intro i hi
        have hi_ge : t2 ≤ i := (Finset.mem_Ico.mp hi).1
        rw [optRegimeCost, ite_eq_left (by omega : k ≤ i + i)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have ht1_sub : t1 - 1 ≤ k / 3 := by omega
    have hclog_le : (t1 - 1) * (3 * Nat.clog 2 p) ≤ k * Nat.clog 2 p := by
      calc
        (t1 - 1) * (3 * Nat.clog 2 p)
            ≤ (k / 3) * (3 * Nat.clog 2 p) := Nat.mul_le_mul_right _ ht1_sub
        _ = (3 * (k / 3)) * Nat.clog 2 p := by ring
        _ ≤ k * Nat.clog 2 p := Nat.mul_le_mul_right _ (Nat.mul_div_le k 3)
    have hlin_le : (t1 - 1) + (t2 - t1) * 3 + (k - t2) * 2 ≤ 2 * k := by omega
    rw [hsplit, hs1, hs2, hs3]
    calc
      (t1 - 1) * (3 * Nat.clog 2 p + 1) + (t2 - t1) * 3 + (k - t2) * 2
          = (t1 - 1) * (3 * Nat.clog 2 p) + ((t1 - 1) + (t2 - t1) * 3 + (k - t2) * 2) := by ring
      _ ≤ k * Nat.clog 2 p + 2 * k := Nat.add_le_add hclog_le hlin_le
      _ = k * (Nat.clog 2 p + 2) := by ring

/-- Worst-case modular-multiplication bound for the basic lifting loop `liftLoop`: whenever
`2 ≤ p` and `1 ≤ r`, `2 * liftLoopMulCount p k m b' g c e v r ≤ k * (4 * Nat.clog 2 p + 3)`. -/
theorem liftLoopMulCount_le {p : ℕ} (hp2 : 2 ≤ p) (k : ℕ) (m b' g c e v : ℤ)
    {r : ℕ} (hr1 : 1 ≤ r) :
    2 * liftLoopMulCount p k m b' g c e v r ≤ k * (4 * Nat.clog 2 p + 3) := by
  have hsub : Finset.Ico r k ⊆ Finset.Ico 1 k := Finset.Ico_subset_Ico_left hr1
  have hle_sum := (liftLoopMulCount_le_sum hp2 k m b' g c e v r).trans
    (Finset.sum_le_sum_of_subset hsub)
  exact (Nat.mul_le_mul_left 2 hle_sum).trans (sum_basicRegimeCost_Ico_one_le p k)

/-- Worst-case modular-multiplication bound for the optimized lifting loop `liftLoopOpt`: whenever
`2 ≤ p` and `1 ≤ r`, `liftLoopOptMulCount p k m b' g c e v r ≤ k * (Nat.clog 2 p + 2)`. -/
theorem liftLoopOptMulCount_le {p : ℕ} (hp2 : 2 ≤ p) (k : ℕ) (m b' g c e v : ℤ)
    {r : ℕ} (hr1 : 1 ≤ r) :
    liftLoopOptMulCount p k m b' g c e v r ≤ k * (Nat.clog 2 p + 2) := by
  have hsub : Finset.Ico r k ⊆ Finset.Ico 1 k := Finset.Ico_subset_Ico_left hr1
  exact (liftLoopOptMulCount_le_sum hp2 k m b' g c e v r).trans
    ((Finset.sum_le_sum_of_subset hsub).trans (sum_optRegimeCost_Ico_one_le p k))

/-! ### End-to-end worst-case complexity theorems for Listings 1 and 3 -/

private lemma init_r_ge_one {p k s : ℕ} {a : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (ha : ¬ (p : ℤ) ∣ a) (hd_dvd : orderOf (a : ZMod p) ∣ s) :
    1 ≤ (valuationLoop p k
      (((if p = 2 then (a % (p : ℤ) ^ k) ^ 2 % (p : ℤ) ^ k
         else (a % (p : ℤ) ^ k) ^ s % (p : ℤ) ^ k) - 1)) 0).2 := by
  set m : ℤ := (p : ℤ) ^ k
  set a' : ℤ := a % m
  set e0 : ℤ := if p = 2 then (a' ^ 2) % m else (a' ^ s) % m
  have hp_dvd_m : (p : ℤ) ∣ m := by simpa only [pow_one] using pow_dvd_pow (p : ℤ) hk
  have ha'_p : a' ≡ a [ZMOD (p : ℤ)] := (Int.mod_modEq a m).of_dvd hp_dvd_m
  have he0_p : e0 ≡ 1 [ZMOD (p : ℤ)] := by
    by_cases hp2 : p = 2
    · have he0_eq : e0 = (a' ^ 2) % m := ite_eq_left hp2
      have h1 : e0 ≡ a ^ 2 [ZMOD (p : ℤ)] := by
        rw [he0_eq]
        exact ((Int.mod_modEq _ m).of_dvd hp_dvd_m).trans (ha'_p.pow 2)
      have hflt : a ^ 1 ≡ 1 [ZMOD (p : ℤ)] := by
        simpa only [hp2] using pow_prime_sub_one_modEq_one hp ha
      have hsq : a ^ 2 ≡ 1 [ZMOD (p : ℤ)] := by
        simpa only [← pow_mul, one_pow] using hflt.pow 2
      exact h1.trans hsq
    · have he0_eq : e0 = (a' ^ s) % m := ite_eq_right hp2
      have h1 : e0 ≡ a ^ s [ZMOD (p : ℤ)] := by
        rw [he0_eq]
        exact ((Int.mod_modEq _ m).of_dvd hp_dvd_m).trans (ha'_p.pow s)
      exact h1.trans ((orderOf_intCast_dvd_iff_modEq a).mp hd_dvd)
  have h1_le : ((1 : ℕ) : ℕ∞) ≤ emultiplicity (p : ℤ) (e0 - 1) :=
    pow_dvd_iff_le_emultiplicity.mp (by simpa only [pow_one] using he0_p.symm.dvd)
  have hmin := valuationLoop_r_eq_min_emultiplicity hp k (e0 - 1)
  have hle : ((1 : ℕ) : ℕ∞) ≤ ((valuationLoop p k (e0 - 1) 0).2 : ℕ∞) := by
    rw [hmin]
    exact le_min h1_le (Nat.cast_le.mpr hk)
  exact Nat.cast_le.mp hle

/-- End-to-end worst-case modular-multiplication bound for `discreteLogLift`: for any prime `p`
and `¬ (p : ℤ) ∣ a`,
`2 * discreteLogLiftMulCount a z b p k ≤ k * (4 * Nat.clog 2 p + 3) + 8 * Nat.clog 2 p`. -/
theorem discreteLogLiftMulCount_le {p k z : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) :
    2 * discreteLogLiftMulCount a z b p k ≤
      k * (4 * Nat.clog 2 p + 3) + 8 * Nat.clog 2 p := by
  have hprelim : prelimMulCount p (p - 1) z ≤ 4 * Nat.clog 2 p :=
    prelimMulCount_le hp.two_le (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_le p 1) z
  rw [discreteLogLiftMulCount_def, discreteLogLiftMulCountCore_def]
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  set e0 : ℤ :=
    if p = 2 then (a % (p : ℤ) ^ k) ^ 2 % (p : ℤ) ^ k
    else (a % (p : ℤ) ^ k) ^ (p - 1) % (p : ℤ) ^ k
  set r : ℕ := (valuationLoop p k (e0 - 1) 0).2
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · split_ifs
    · omega
    · rw [liftLoopMulCount_stop _ _ _ _ _ _ _ _ _ (by omega), add_zero]
      omega
    · rw [liftLoopMulCount_stop _ _ _ _ _ _ _ _ _ (by omega), add_zero]
      omega
  · have hr1 : 1 ≤ r := init_r_ge_one hp hk ha (orderOf_intCast_prime_dvd_sub_one hp ha)
    split_ifs
    · omega
    · have h1 : 2 * prelimMulCount p (p - 1) z ≤ 8 * Nat.clog 2 p := by omega
      rw [mul_add, add_comm (k * _)]
      exact Nat.add_le_add h1 (liftLoopMulCount_le hp.two_le k _ _ _ _ _ _ hr1)
    · have h1 : 2 * prelimMulCount p (p - 1) z ≤ 8 * Nat.clog 2 p := by omega
      rw [mul_add, add_comm (k * _)]
      exact Nat.add_le_add h1 (liftLoopMulCount_le hp.two_le k _ _ _ _ _ _ hr1)

/-- End-to-end worst-case modular-multiplication bound for `discreteLogLiftOpt`: for any prime `p`
and `¬ (p : ℤ) ∣ a`,
`discreteLogLiftOptMulCount a z b p k ≤ k * (Nat.clog 2 p + 2) + 4 * Nat.clog 2 p`. -/
theorem discreteLogLiftOptMulCount_le {p k z : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) :
    discreteLogLiftOptMulCount a z b p k ≤ k * (Nat.clog 2 p + 2) + 4 * Nat.clog 2 p := by
  have hprelim : prelimMulCount p (p - 1) z ≤ 4 * Nat.clog 2 p :=
    prelimMulCount_le hp.two_le (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_le p 1) z
  rw [discreteLogLiftOptMulCount_def, discreteLogLiftMulCountCore_def]
  dsimp only
  simp only [↓reduceIte]
  set e0 : ℤ :=
    if p = 2 then (a % (p : ℤ) ^ k) ^ 2 % (p : ℤ) ^ k
    else (a % (p : ℤ) ^ k) ^ (p - 1) % (p : ℤ) ^ k
  set r : ℕ := (valuationLoop p k (e0 - 1) 0).2
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · split_ifs
    · omega
    · rw [liftLoopOptMulCount_stop _ _ _ _ _ _ _ _ _ (by omega), add_zero]
      omega
    · rw [liftLoopOptMulCount_stop _ _ _ _ _ _ _ _ _ (by omega), add_zero]
      omega
  · have hr1 : 1 ≤ r := init_r_ge_one hp hk ha (orderOf_intCast_prime_dvd_sub_one hp ha)
    split_ifs
    · omega
    · rw [add_comm (k * _)]
      exact Nat.add_le_add hprelim (liftLoopOptMulCount_le hp.two_le k _ _ _ _ _ _ hr1)
    · rw [add_comm (k * _)]
      exact Nat.add_le_add hprelim (liftLoopOptMulCount_le hp.two_le k _ _ _ _ _ _ hr1)

/-- Early-exit bound for `discreteLogLiftOpt`: whenever `discreteLogLiftOpt a z b p k = none`,
the main loop is skipped entirely and `discreteLogLiftOptMulCount a z b p k ≤ 4 * Nat.clog 2 p`. -/
theorem discreteLogLiftOptMulCount_none_le {p k z : ℕ} {a b : ℤ}
    (hp : p.Prime) (hnone : discreteLogLiftOpt a z b p k = none) :
    discreteLogLiftOptMulCount a z b p k ≤ 4 * Nat.clog 2 p := by
  have hprelim : prelimMulCount p (p - 1) z ≤ 4 * Nat.clog 2 p :=
    prelimMulCount_le hp.two_le (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_le p 1) z
  rw [discreteLogLiftOpt_def, discreteLogLiftCore_def] at hnone
  rw [discreteLogLiftOptMulCount_def, discreteLogLiftMulCountCore_def]
  dsimp only at hnone ⊢
  simp only [↓reduceIte] at hnone ⊢
  set e0 : ℤ :=
    if p = 2 then (a % (p : ℤ) ^ k) ^ 2 % (p : ℤ) ^ k
    else (a % (p : ℤ) ^ k) ^ (p - 1) % (p : ℤ) ^ k
  set r : ℕ := (valuationLoop p k (e0 - 1) 0).2
  split_ifs at hnone ⊢
  · exact hprelim

/-- Asymptotic form of the optimized complexity bound: there exists `R : ℕ → ℝ` with
`R =O[Filter.atTop] (fun p ↦ Real.log p)` such that for every prime `p`, `¬ (p : ℤ) ∣ a`, and
all `z, b, k`,
`(discreteLogLiftOptMulCount a z b p k : ℝ) ≤ (k : ℝ) * ((Nat.clog 2 p : ℝ) + 2) + R p`. -/
theorem discreteLogLiftOptMulCount_overhead_isBigO_log :
    ∃ R : ℕ → ℝ,
      R =O[Filter.atTop] (fun p : ℕ ↦ Real.log (p : ℝ)) ∧
      ∀ (p k z : ℕ) (a b : ℤ), p.Prime → ¬ (p : ℤ) ∣ a →
        (discreteLogLiftOptMulCount a z b p k : ℝ) ≤
          (k : ℝ) * ((Nat.clog 2 p : ℝ) + 2) + R p := by
  refine ⟨fun p ↦ (4 * Nat.clog 2 p : ℝ), four_mul_clog_isBigO_log, ?_⟩
  intro p k z a b hp ha
  have hnat := discreteLogLiftOptMulCount_le (k := k) (z := z) (b := b) hp ha
  have hreal : (discreteLogLiftOptMulCount a z b p k : ℝ) ≤
      ((k * (Nat.clog 2 p + 2) + 4 * Nat.clog 2 p : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

/-! ### Section 5 solution periodicity and minimal-solution theorems -/

/-- Periodicity of solutions modulo `p ^ k`: if `a ^ x ≡ b [ZMOD p ^ k]`, then
`a ^ (x + n * orderOf (a : ZMod (p ^ k))) ≡ b [ZMOD p ^ k]` for every `n : ℕ`. -/
theorem pow_modEq_add_mul_orderOf {p k x : ℕ} {a b : ℤ}
    (hx : a ^ x ≡ b [ZMOD (p : ℤ) ^ k]) (n : ℕ) :
    a ^ (x + n * orderOf (a : ZMod (p ^ k))) ≡ b [ZMOD (p : ℤ) ^ k] := by
  have hord : a ^ orderOf (a : ZMod (p ^ k)) ≡ 1 [ZMOD (p : ℤ) ^ k] := by
    simpa only [Nat.cast_pow] using (orderOf_intCast_dvd_iff_modEq (m := p ^ k) a).mp dvd_rfl
  rw [pow_add, mul_comm n, pow_mul]
  simpa only [one_pow, mul_one] using hx.mul (hord.pow n)

/-- Solution-set dichotomy: for a prime `p`, `¬ (p : ℤ) ∣ a`, and any `k, b`, the set
`{x : ℕ | a ^ x ≡ b [ZMOD (p : ℤ) ^ k]}` is either empty or infinite. -/
theorem solutionSet_empty_or_infinite {p k : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) :
    {x : ℕ | a ^ x ≡ b [ZMOD (p : ℤ) ^ k]} = ∅ ∨
      {x : ℕ | a ^ x ≡ b [ZMOD (p : ℤ) ^ k]}.Infinite := by
  by_cases hne : ∃ x : ℕ, a ^ x ≡ b [ZMOD (p : ℤ) ^ k]
  · right
    obtain ⟨x0, hx0⟩ := hne
    have hcop : IsCoprime a ((p ^ k : ℕ) : ℤ) := by
      rw [Nat.cast_pow]
      exact (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).pow_left).symm
    have hord_pos : 0 < orderOf (a : ZMod (p ^ k)) :=
      orderOf_intCast_pos (Nat.one_le_pow k p hp.pos) hcop
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ x0 + n * orderOf (a : ZMod (p ^ k))) ?_ ?_
    · intro n1 n2 heq
      dsimp only at heq
      have hmul : n1 * orderOf (a : ZMod (p ^ k)) = n2 * orderOf (a : ZMod (p ^ k)) := by omega
      exact Nat.eq_of_mul_eq_mul_right hord_pos hmul
    · intro n
      exact pow_modEq_add_mul_orderOf hx0 n
  · left
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hx ↦ hne ⟨x, hx⟩

private lemma exact_val_of_loop_lt {p k : ℕ} {e0 t : ℤ}
    (hp : p.Prime) (he0_mod : e0 ≡ t [ZMOD (p : ℤ) ^ k])
    (hlt : (valuationLoop p k (e0 - 1) 0).2 < k) :
    (p : ℤ) ^ (valuationLoop p k (e0 - 1) 0).2 ∣ t - 1 ∧
      ¬ (p : ℤ) ^ ((valuationLoop p k (e0 - 1) 0).2 + 1) ∣ t - 1 := by
  set r := (valuationLoop p k (e0 - 1) 0).2
  have hr_le : r ≤ k := le_of_lt hlt
  have hmul : (p : ℤ) ^ r * (valuationLoop p k (e0 - 1) 0).1 = e0 - 1 := by
    simpa only [Nat.sub_zero] using valuationLoop_mul p k (e0 - 1) 0
  have hdvd_e0 : (p : ℤ) ^ r ∣ e0 - 1 := ⟨_, hmul.symm⟩
  have hndvd_e0 : ¬ (p : ℤ) ^ (r + 1) ∣ e0 - 1 := by
    intro hd
    rw [← hmul, pow_succ] at hd
    have hne : (p : ℤ) ^ r ≠ 0 := pow_ne_zero r (Int.natCast_ne_zero.mpr hp.ne_zero)
    exact valuationLoop_not_dvd_of_lt p k (e0 - 1) 0 hlt (Int.dvd_of_mul_dvd_mul_left hne hd)
  refine ⟨?_, ?_⟩
  · have hdiff : (p : ℤ) ^ r ∣ t - e0 := (he0_mod.of_dvd (pow_dvd_pow (p : ℤ) hr_le)).dvd
    simpa only [sub_add_sub_cancel] using dvd_add hdiff hdvd_e0
  · intro hd
    have hdiff : (p : ℤ) ^ (r + 1) ∣ e0 - t :=
      (he0_mod.of_dvd (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hlt))).symm.dvd
    exact hndvd_e0 (by simpa only [sub_add_sub_cancel] using dvd_add hdiff hd)

/-- The order-parameterized lifting algorithm `discreteLogLiftOrder` always returns an exponent
strictly smaller than `orderOf (a : ZMod (p ^ k))` for every `1 ≤ k`. -/
theorem discreteLogLiftOrder_lt_orderOf {p k z x : ℕ} {a b : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)])
    (hx : discreteLogLiftOrder a z b p k = some x) :
    x < orderOf (a : ZMod (p ^ k)) := by
  set d := orderOf (a : ZMod p)
  have hd_pos : 0 < d := orderOf_intCast_prime_pos hp ha
  have hd_le : d ≤ p - 1 := orderOf_intCast_prime_le_sub_one hp ha
  have hpd : ¬ p ∣ d := fun h ↦ absurd (Nat.le_of_dvd hd_pos h) (by omega)
  have hp2_d : p = 2 → d = 1 := fun hp2 ↦ by omega
  have hspec := discreteLogLiftCore_spec false k hp ha hz hd_pos dvd_rfl hpd hp2_d
  rw [discreteLogLiftOrder_def] at hx
  obtain ⟨hsound, y, hx_eq, hy_lt⟩ := hspec.2.2 x hx
  set m : ℤ := (p : ℤ) ^ k
  set a' : ℤ := a % m
  set e0 : ℤ := if p = 2 then (a' ^ 2) % m else (a' ^ d) % m
  set r : ℕ := (valuationLoop p k (e0 - 1) 0).2
  have hr_le : r ≤ k := valuationLoop_r_le p k (e0 - 1) (Nat.zero_le k)
  have hr1 : 1 ≤ r := init_r_ge_one hp hk ha dvd_rfl
  by_cases hp2 : p = 2
  · subst hp2
    have hd1 : d = 1 := hp2_d rfl
    have hzx : x = y := by rw [hx_eq, hd1, one_mul, Nat.mod_one, add_zero]
    rw [hzx]
    have he0_eq2 : e0 = (a' ^ 2) % m := ite_eq_left rfl
    have hy_lt' : y < 2 * 2 ^ (k - r) := by
      dsimp only at hy_lt
      have hr_eq : r = (valuationLoop 2 k ((a' ^ 2) % m - 1) 0).2 := by rw [← he0_eq2]
      rw [hr_eq]
      simpa only [ite_true] using hy_lt
    have he0_mod : e0 ≡ a ^ 2 [ZMOD (2 : ℤ) ^ k] := by
      have he0_eq : e0 = (a' ^ 2) % m := ite_eq_left rfl
      rw [he0_eq]
      exact (Int.mod_modEq _ m).trans ((Int.mod_modEq a m).pow 2)
    rcases eq_or_lt_of_le hr_le with hrk | hr_lt
    · have ha2_k : a ^ 2 ≡ 1 [ZMOD (2 : ℤ) ^ k] := by
        have hmul : (2 : ℤ) ^ k * (valuationLoop 2 k (e0 - 1) 0).1 = e0 - 1 := by
          have := valuationLoop_mul 2 k (e0 - 1) 0
          rw [Nat.sub_zero] at this
          simpa only [r, hrk, Nat.cast_ofNat] using this
        have he0_1 : e0 ≡ 1 [ZMOD (2 : ℤ) ^ k] := Int.modEq_iff_dvd.mpr
          ⟨-(valuationLoop 2 k (e0 - 1) 0).1, by linarith⟩
        exact he0_mod.symm.trans he0_1
      have hord_dvd : orderOf (a : ZMod (2 ^ k)) ∣ 2 :=
        (orderOf_intCast_dvd_iff_modEq a).mpr
          (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using ha2_k)
      have hcop : IsCoprime a ((2 ^ k : ℕ) : ℤ) := by
        rw [Nat.cast_pow]
        exact (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).pow_left).symm
      have hord_pos : 0 < orderOf (a : ZMod (2 ^ k)) :=
        orderOf_intCast_pos (Nat.one_le_pow k 2 hp.pos) hcop
      have hord_cases : orderOf (a : ZMod (2 ^ k)) = 1 ∨ orderOf (a : ZMod (2 ^ k)) = 2 := by
        have hle2 := Nat.le_of_dvd (by decide) hord_dvd
        omega
      rcases hord_cases with hord1 | hord2
      · have ha1 : a ≡ 1 [ZMOD (2 : ℤ) ^ k] := by
          have h1dvd : orderOf (a : ZMod (2 ^ k)) ∣ 1 := by rw [hord1]
          have h := (orderOf_intCast_dvd_iff_modEq (m := 2 ^ k) a).mp h1dvd
          simpa only [pow_one, Nat.cast_pow, Nat.cast_ofNat] using h
        have hb1 : b ≡ 1 [ZMOD (2 : ℤ) ^ k] := by
          have hax : a ^ x ≡ 1 [ZMOD (2 : ℤ) ^ k] := by
            simpa only [one_pow] using ha1.pow x
          exact hsound.symm.trans hax
        have hb'_c0 : (b % m - (a' ^ (z % d)) % m) % (2 : ℤ) ^ r = 0 := by
          rw [hd1, Nat.mod_one, pow_zero]
          refine Int.emod_eq_zero_of_dvd ?_
          have hb_m : b % m ≡ 1 [ZMOD (2 : ℤ) ^ k] := (Int.mod_modEq b m).trans hb1
          have h1_m : (1 : ℤ) % m ≡ 1 [ZMOD (2 : ℤ) ^ k] := Int.mod_modEq 1 m
          simpa only [hrk] using (h1_m.trans hb_m.symm).dvd
        have hx0 : x = 0 := by
          rw [discreteLogLiftCore_def] at hx
          dsimp only at hx
          have hbranch : ¬ (b % m - a' ^ (z % d) % m) % ((2 : ℕ) : ℤ) ^ r ≠ 0 := by
            push Not
            simpa only [Nat.cast_ofNat] using hb'_c0
          change (if (b % m - a' ^ (z % d) % m) % ((2 : ℕ) : ℤ) ^ r ≠ 0 then _ else _) =
            some x at hx
          rw [ite_eq_right hbranch] at hx
          simp only [Bool.false_eq_true, ↓reduceIte] at hx
          have hrv2 : (valuationLoop 2 k ((a % (2 : ℤ) ^ k) ^ 2 % (2 : ℤ) ^ k - 1) 0).2 = k := by
            have hrk' : (valuationLoop 2 k (e0 - 1) 0).2 = k := hrk
            rw [he0_eq2] at hrk'
            simpa only [a', m, Nat.cast_ofNat] using hrk'
          have hstop_cond :
              ¬ (b % ((2 : ℕ) : ℤ) ^ k ≠ (a % ((2 : ℕ) : ℤ) ^ k) ^ (z % d) % ((2 : ℕ) : ℤ) ^ k ∧
                (valuationLoop 2 k
                  ((a % ((2 : ℕ) : ℤ) ^ k) ^ 2 % ((2 : ℕ) : ℤ) ^ k - 1) 0).2 < k) := by
            intro h
            have hlt := h.2
            norm_num at hlt
            omega
          rw [liftLoop_stop 2 k _ _ _ _ _ _ 0 _ 2 hstop_cond] at hx
          rw [Option.some.injEq] at hx
          rw [← hx]
          change d * 0 + z % d = 0
          rw [hd1, mul_zero, Nat.mod_one]
        rw [← hzx, hx0, hord1]
        exact Nat.zero_lt_one
      · rw [hord2]
        rw [hrk, Nat.sub_self, pow_zero, mul_one] at hy_lt'
        exact hy_lt'
    · obtain ⟨hdvd, hndvd⟩ := exact_val_of_loop_lt hp he0_mod hr_lt
      have hord_eq : orderOf (a : ZMod (2 ^ k)) = 2 ^ (k - r + 1) :=
        orderOf_intCast_two_pow_eq ha hr1 hr_lt hdvd hndvd
      rw [hord_eq, pow_succ']
      exact hy_lt'
  · have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have he0_eq : e0 = (a' ^ d) % m := ite_eq_right hp2
    have hy_lt' : y < p ^ (k - r) := by
      dsimp only at hy_lt
      have hr_eq : r = (valuationLoop p k ((a' ^ d) % m - 1) 0).2 := by rw [← he0_eq]
      rw [hr_eq]
      simpa only [ite_eq_right hp2, one_mul] using hy_lt
    have he0_mod : e0 ≡ a ^ d [ZMOD (p : ℤ) ^ k] := by
      have he0_eq : e0 = (a' ^ d) % m := ite_eq_right hp2
      rw [he0_eq]
      exact (Int.mod_modEq _ m).trans ((Int.mod_modEq a m).pow d)
    have hz_lt : z % d < d := Nat.mod_lt z hd_pos
    rcases eq_or_lt_of_le hr_le with hrk | hr_lt
    · have had_k : a ^ d ≡ 1 [ZMOD (p : ℤ) ^ k] := by
        have hmul : (p : ℤ) ^ k * (valuationLoop p k (e0 - 1) 0).1 = e0 - 1 := by
          have := valuationLoop_mul p k (e0 - 1) 0
          rw [Nat.sub_zero] at this
          simpa only [r, hrk, Nat.cast_ofNat] using this
        have he0_1 : e0 ≡ 1 [ZMOD (p : ℤ) ^ k] := Int.modEq_iff_dvd.mpr
          ⟨-(valuationLoop p k (e0 - 1) 0).1, by linarith⟩
        exact he0_mod.symm.trans he0_1
      have hord_eq : orderOf (a : ZMod (p ^ k)) = d :=
        orderOf_intCast_prime_pow_eq_of_pow_modEq_one hp hk ha hd_pos hpd had_k
      have hy0 : y = 0 := by
        rw [hrk, Nat.sub_self, pow_zero] at hy_lt'
        omega
      rw [hord_eq, hx_eq, hy0, mul_zero, zero_add]
      exact hz_lt
    · obtain ⟨hdvd, hndvd⟩ := exact_val_of_loop_lt hp he0_mod hr_lt
      have hord_eq : orderOf (a : ZMod (p ^ k)) = d * p ^ (k - r) :=
        orderOf_intCast_odd_prime_pow_eq hp hp_odd ha hr1 hr_lt hdvd hndvd
      rw [hord_eq, hx_eq]
      have hy_le : y + 1 ≤ p ^ (k - r) := hy_lt'
      nlinarith

/-- Any solution `x < orderOf (a : ZMod (p ^ k))` to `a ^ x ≡ b [ZMOD p ^ k]` is the minimum
nonnegative solution. -/
private lemma isLeast_of_lt_orderOf {p k x : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a)
    (hx_mod : a ^ x ≡ b [ZMOD (p : ℤ) ^ k])
    (hx_lt : x < orderOf (a : ZMod (p ^ k))) :
    IsLeast {x' : ℕ | a ^ x' ≡ b [ZMOD (p : ℤ) ^ k]} x := by
  refine ⟨hx_mod, fun x' hx' ↦ ?_⟩
  have hcop : IsCoprime a ((p ^ k : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).pow_left).symm
  have hmod : x ≡ x' [MOD orderOf (a : ZMod (p ^ k))] :=
    (pow_modEq_pow_iff_modEq_orderOf (Nat.one_le_pow k p hp.pos) hcop x x').mp
      (by simpa only [Nat.cast_pow] using hx_mod.trans hx'.symm)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx_lt] at hmod
  rw [hmod]
  exact Nat.mod_le x' _

/-- Minimality of `discreteLogLiftOrder`: for `1 ≤ k`, every `some x` returned by
`discreteLogLiftOrder` is the minimum nonnegative solution to `a ^ x ≡ b [ZMOD p ^ k]`. -/
theorem discreteLogLiftOrder_isLeast {p k z x : ℕ} {a b : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)])
    (hx : discreteLogLiftOrder a z b p k = some x) :
    IsLeast {x' : ℕ | a ^ x' ≡ b [ZMOD (p : ℤ) ^ k]} x :=
  isLeast_of_lt_orderOf hp ha
    ((discreteLogLiftOrder_correct hp ha hz).2 x hx)
    (discreteLogLiftOrder_lt_orderOf hp hk ha hz hx)

/-- Minimality of `discreteLogLiftOptOrder`: for `1 ≤ k`, every `some x` returned by
`discreteLogLiftOptOrder` is the minimum nonnegative solution to `a ^ x ≡ b [ZMOD p ^ k]`. -/
theorem discreteLogLiftOptOrder_isLeast {p k z x : ℕ} {a b : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)])
    (hx : discreteLogLiftOptOrder a z b p k = some x) :
    IsLeast {x' : ℕ | a ^ x' ≡ b [ZMOD (p : ℤ) ^ k]} x := by
  rw [discreteLogLiftOptOrder_eq_discreteLogLiftOrder hp ha hz] at hx
  exact discreteLogLiftOrder_isLeast hp hk ha hz hx

/-- When `orderOf (a : ZMod p) = p - 1`, `discreteLogLift` coincides identically with
`discreteLogLiftOrder`. -/
theorem discreteLogLift_eq_order_of_orderOf_eq_sub_one {p k z : ℕ} {a b : ℤ}
    (hprim : orderOf (a : ZMod p) = p - 1) :
    discreteLogLift a z b p k = discreteLogLiftOrder a z b p k := by
  rw [discreteLogLift_def, discreteLogLiftOrder_def, hprim]

/-- Minimality of `discreteLogLift` for primitive roots modulo `p`: if `1 ≤ k` and
`orderOf (a : ZMod p) = p - 1`, then any `some x` returned by `discreteLogLift` is the minimum
nonnegative solution modulo `p ^ k`. -/
theorem discreteLogLift_isLeast_of_orderOf_eq_sub_one {p k z x : ℕ} {a b : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)])
    (hprim : orderOf (a : ZMod p) = p - 1)
    (hx : discreteLogLift a z b p k = some x) :
    IsLeast {x' : ℕ | a ^ x' ≡ b [ZMOD (p : ℤ) ^ k]} x := by
  rw [discreteLogLift_eq_order_of_orderOf_eq_sub_one hprim] at hx
  exact discreteLogLiftOrder_isLeast hp hk ha hz hx

/-- Minimality of `discreteLogLiftOpt` for primitive roots modulo `p`: if `1 ≤ k` and
`orderOf (a : ZMod p) = p - 1`, then any `some x` returned by `discreteLogLiftOpt` is the minimum
nonnegative solution modulo `p ^ k`. -/
theorem discreteLogLiftOpt_isLeast_of_orderOf_eq_sub_one {p k z x : ℕ} {a b : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)])
    (hprim : orderOf (a : ZMod p) = p - 1)
    (hx : discreteLogLiftOpt a z b p k = some x) :
    IsLeast {x' : ℕ | a ^ x' ≡ b [ZMOD (p : ℤ) ^ k]} x := by
  rw [discreteLogLiftOpt_eq_discreteLogLift hp ha hz] at hx
  exact discreteLogLift_isLeast_of_orderOf_eq_sub_one hp hk ha hz hprim hx

/-- Quotient minimality of `discreteLogLift` for arbitrary `a`: whenever
`discreteLogLift a z b p k = some x`, there exists `y : ℕ` with `x = (p - 1) * y + z % (p - 1)`
such that `y` is the smallest nonnegative integer solving
`a ^ ((p - 1) * y + z % (p - 1)) ≡ b [ZMOD p ^ k]`. -/
theorem discreteLogLift_isLeast_quotient {p k z x : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)])
    (hx : discreteLogLift a z b p k = some x) :
    ∃ y : ℕ, x = (p - 1) * y + z % (p - 1) ∧
      IsLeast {y' : ℕ | a ^ ((p - 1) * y' + z % (p - 1)) ≡ b [ZMOD (p : ℤ) ^ k]} y := by
  have hs_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hd_dvd : orderOf (a : ZMod p) ∣ p - 1 := orderOf_intCast_prime_dvd_sub_one hp ha
  have hps : ¬ p ∣ p - 1 := fun h ↦ absurd (Nat.le_of_dvd hs_pos h) (by omega)
  have hp2_s : p = 2 → p - 1 = 1 := fun h ↦ by omega
  have hspec := discreteLogLiftCore_spec false k hp ha hz hs_pos hd_dvd hps hp2_s
  rw [discreteLogLift_def] at hx
  obtain ⟨hsound, y, hx_eq, hy_lt⟩ := hspec.2.2 x hx
  have hy_mem : a ^ ((p - 1) * y + z % (p - 1)) ≡ b [ZMOD (p : ℤ) ^ k] := by rwa [← hx_eq]
  refine ⟨y, hx_eq, hy_mem, fun y' hy' ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · rw [discreteLogLiftCore_def] at hx
    dsimp only at hx
    set h0 : ℤ :=
      (if p = 2 then (a % (p : ℤ) ^ 0) ^ 2 % (p : ℤ) ^ 0
       else (a % (p : ℤ) ^ 0) ^ (p - 1) % (p : ℤ) ^ 0) - 1
    have hval0 : valuationLoop p 0 h0 0 = (h0, 0) := valuationLoop_of_ge p h0 le_rfl
    rw [hval0] at hx
    simp only [pow_zero, Int.emod_one, sub_self, ne_eq, not_true_eq_false, ↓reduceIte,
      Bool.false_eq_true] at hx
    rw [liftLoop_stop p 0 1 0 _ 0 _ 1 0 0 _ (by omega), mul_zero, zero_add,
      Option.some.injEq] at hx
    have hmul0 : (p - 1) * y = 0 := by omega
    have hy0 : y = 0 := (mul_eq_zero.mp hmul0).resolve_left hs_pos.ne'
    omega
  · by_cases hp2 : p = 2
    · subst hp2
      have hord2 : orderOf (a : ZMod 2) = 2 - 1 := by
        have h1 := orderOf_intCast_prime_pos hp ha
        have h2 := orderOf_intCast_prime_le_sub_one hp ha
        omega
      have hleast := discreteLogLift_isLeast_of_orderOf_eq_sub_one hp hk ha hz hord2
        (by rw [discreteLogLift_def]; exact hx)
      have hyx : x = y := by
        simpa only [Nat.reduceSub, one_mul, Nat.mod_one, add_zero] using hx_eq
      have hy'x : a ^ y' ≡ b [ZMOD ((2 : ℕ) : ℤ) ^ k] := by
        simpa only [Set.mem_ofPred_eq, Nat.reduceSub, one_mul, Nat.mod_one, add_zero] using hy'
      rw [← hyx]
      exact hleast.2 hy'x
    · have hp_odd : Odd p := hp.odd_of_ne_two hp2
      set m : ℤ := (p : ℤ) ^ k
      set e0 : ℤ := ((a % m) ^ (p - 1)) % m
      set r : ℕ := (valuationLoop p k (e0 - 1) 0).2
      have hy_lt' : y < p ^ (k - r) := by
        dsimp only at hy_lt
        simpa only [ite_eq_right hp2, one_mul] using hy_lt
      have hr_le : r ≤ k := valuationLoop_r_le p k (e0 - 1) (Nat.zero_le k)
      have hr1 : 1 ≤ r := by
        have h0 := init_r_ge_one hp hk ha hd_dvd
        simpa only [ite_eq_right hp2] using h0
      rcases eq_or_lt_of_le hr_le with hrk | hr_lt
      · rw [hrk, Nat.sub_self, pow_zero] at hy_lt'
        omega
      · have he0_mod : e0 ≡ a ^ (p - 1) [ZMOD (p : ℤ) ^ k] :=
          (Int.mod_modEq _ m).trans ((Int.mod_modEq a m).pow (p - 1))
        obtain ⟨hdvd_s, hndvd_s⟩ := exact_val_of_loop_lt hp he0_mod hr_lt
        have hval_ad : emultiplicity (p : ℤ) (a ^ orderOf (a : ZMod p) - 1) = (r : ℕ∞) := by
          rw [← emultiplicity_pow_sub_one_eq hp hd_dvd hps]
          exact emultiplicity_eq_coe.mpr ⟨hdvd_s, hndvd_s⟩
        obtain ⟨hdvd_ad, hndvd_ad⟩ := emultiplicity_eq_coe.mp hval_ad
        have hord_pk : orderOf (a : ZMod (p ^ k)) = orderOf (a : ZMod p) * p ^ (k - r) :=
          orderOf_intCast_odd_prime_pow_eq hp hp_odd ha hr1 hr_lt hdvd_ad hndvd_ad
        have hcop_apk : IsCoprime a ((p ^ k : ℕ) : ℤ) := by
          rw [Nat.cast_pow]
          exact (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).pow_left).symm
        have hmod_ord :
            (p - 1) * y + z % (p - 1) ≡ (p - 1) * y' + z % (p - 1)
              [MOD orderOf (a : ZMod (p ^ k))] :=
          (pow_modEq_pow_iff_modEq_orderOf (Nat.one_le_pow k p hp.pos) hcop_apk _ _).mp
            (by simpa only [Nat.cast_pow] using (hx_eq ▸ hsound).trans hy'.symm)
        have hmod_pr :
            (p - 1) * y + z % (p - 1) ≡ (p - 1) * y' + z % (p - 1) [MOD p ^ (k - r)] := by
          rw [hord_pk] at hmod_ord
          exact hmod_ord.of_dvd (dvd_mul_left _ _)
        have hsy := Nat.ModEq.add_right_cancel' (z % (p - 1)) hmod_pr
        have hcop_sp : Nat.Coprime (p - 1) (p ^ (k - r)) :=
          ((hp.coprime_iff_not_dvd.mpr hps).symm).pow_right (k - r)
        have hy_mod := Nat.ModEq.cancel_left_of_coprime hcop_sp.symm hsy
        rw [Nat.ModEq, Nat.mod_eq_of_lt hy_lt'] at hy_mod
        rw [hy_mod]
        exact Nat.mod_le y' _

end Papers.arxiv_2505_07434
