module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mircea Merca, Ken Ono, and Wei-Lun Tsai,
"Do perfect powers repel partition numbers?", arXiv:2501.03754v2,
https://arxiv.org/abs/2501.03754v2. Original paper copyright (c) 2025 Mircea Merca, Ken Ono,
and Wei-Lun Tsai, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Partition.SunConjecture

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_2501_03754.PartitionValues

/-!
# Prime-Power Shifts of Squares and Partial Confirmation of Sun's Conjecture

This module formalizes the section *Sun's Conjecture* of Mircea Merca, Ken Ono, and Wei-Lun Tsai,
*Do perfect powers repel partition numbers?* (`arXiv:2501.03754v2`), establishing the special index
set $S$ of partition numbers representable as $x^2 + \ell^a$, its exclusion of $k$-th powers for
$k \ge 3$ via the Bennett–Siksek prime-power gap classification, the conditional reduction of all
exponents $k > 1$ to `Nat.Partition.SunSquareConjecture`, and the worked finite classifications up
to $n = 20$:

1. **Prime-power-shifted square representability and the special set $S$** (proved in Lean with
   standard axioms):
   `Papers.arxiv_2501_03754.IsSqAddSmallPrimePow` characterizes natural numbers $m = x^2 + \ell^a$
   with $x \in \mathbb{Z}$, $2 \le \ell < 100$ prime, $a \ge 1$, and $\ell \nmid x$ (equivalently
   over $\mathbb{N}$ with $x \ge 1$, `Papers.arxiv_2501_03754.isSqAddSmallPrimePow_iff_nat`). The
   special index set `Papers.arxiv_2501_03754.primePowerGapSet` matches $S$ verbatim
   (`Papers.arxiv_2501_03754.mem_primePowerGapSet_iff`) and satisfies $p(n) \ge 3$ and $n \ge 3$
   for every $n \in S$.
2. **Exclusion of $k$-th powers on $S$ and reduction to squares** (using the Bennett–Siksek
   megatheorem `PaperLib.Nat.bennett_siksek_prime_power_gap` via
   `PaperLib.Int.exists_mem_bennettSiksekPowerValues_of_sq_add_prime_pow_eq_pow`, together with
   `Papers.arxiv_2501_03754.card_partition_notMem_bennettSiksekPowerValues`):
   - `Papers.arxiv_2501_03754.card_partition_ne_pow_of_mem_primePowerGapSet` (and its natural-base
     form `Papers.arxiv_2501_03754.card_partition_ne_nat_pow_of_mem_primePowerGapSet`) proves that
     for every $n \in S$ and $k \ge 3$, $p(n) \ne y^k$ for all $y \in \mathbb{Z}$.
   - `Papers.arxiv_2501_03754.card_partition_ne_pow_of_sunSquareConjecture` (together with the
     pointwise form `Papers.arxiv_2501_03754.card_partition_ne_pow_of_mem_primePowerGapSet_of_ne_sq`
     and bundled conjunction
     `Papers.arxiv_2501_03754.primePowerGapSet_not_pow_and_sunSquareConjecture`) proves that
     assuming `Nat.Partition.SunSquareConjecture`, $p(n) \ne y^k$ for all $n \in S$, $k > 1$, and
     $y \in \mathbb{Z}$.
3. **Worked example on $3 \le n \le 15$ and missed values up to $183$** (computable decision
   procedure and set identities proved under standard Lean axioms; power exclusion using
   `PaperLib.Nat.bennett_siksek_prime_power_gap`):
   `Papers.arxiv_2501_03754.instDecidablePredIsSqAddSmallPrimePow` equips `IsSqAddSmallPrimePow`
   with a verified structural decision procedure, proving the exact ten missed positive integers
   $\{1, 2, 37, 64, 121, 136, 139, 156, 165, 166\}$ in $[1, 176]$ and $[1, 183]$, the explicit
   eight-interval union on $[1, 183]$, the inclusion $\{3, \dots, 15\} \subseteq S$, and
   $p(n) \ne y^k$ for $3 \le n \le 15$ and $k \ge 3$.
4. **Missed indices in $[1, 20]$ and Diophantine non-solvability for $\{2, 231, 490\}$** (proved in
   standard Lean axioms):
   `Papers.arxiv_2501_03754.filter_notMem_primePowerGapSet_Icc_two_twenty` and
   `Papers.arxiv_2501_03754.filter_notMem_primePowerGapSet_Icc_one_twenty` show that among
   $2 \le n \le 20$ (respectively $1 \le n \le 20$), the indices outside $S$ are precisely
   $\{2, 16, 19\}$ (respectively $\{1, 2, 16, 19\}$), and
   `Papers.arxiv_2501_03754.not_exists_sq_add_prime_pow_mem_two_231_490` proves there are no
   positive integer solutions to $x^2 + \ell^a \in \{2, 231, 490\}$ with $\ell \le 100$ prime and
   $\ell \nmid x$.

## Main declarations

- `Papers.arxiv_2501_03754.IsSqAddSmallPrimePow`,
  `Papers.arxiv_2501_03754.isSqAddSmallPrimePow_def`,
  `Papers.arxiv_2501_03754.isSqAddSmallPrimePow_iff_nat`,
  `Papers.arxiv_2501_03754.three_le_of_isSqAddSmallPrimePow`,
  `Papers.arxiv_2501_03754.checkSqAddSmallPrimePow`,
  `Papers.arxiv_2501_03754.isSqAddSmallPrimePow_iff_checkSqAddSmallPrimePow`,
  `Papers.arxiv_2501_03754.checkSqAddSmallPrimePow_eq_true_iff`,
  `Papers.arxiv_2501_03754.instDecidablePredIsSqAddSmallPrimePow`
- `Papers.arxiv_2501_03754.primePowerGapSet`, `Papers.arxiv_2501_03754.primePowerGapSet_def`,
  `Papers.arxiv_2501_03754.mem_primePowerGapSet_iff`,
  `Papers.arxiv_2501_03754.mem_primePowerGapSet_iff_isSqAddSmallPrimePow`,
  `Papers.arxiv_2501_03754.instDecidablePredMemPrimePowerGapSet`,
  `Papers.arxiv_2501_03754.three_le_card_partition_of_mem_primePowerGapSet`,
  `Papers.arxiv_2501_03754.three_le_of_mem_primePowerGapSet`
- `Papers.arxiv_2501_03754.card_partition_ne_pow_of_mem_primePowerGapSet`,
  `Papers.arxiv_2501_03754.card_partition_ne_nat_pow_of_mem_primePowerGapSet`,
  `Papers.arxiv_2501_03754.card_partition_ne_pow_of_mem_primePowerGapSet_of_ne_sq`,
  `Papers.arxiv_2501_03754.card_partition_ne_pow_of_sunSquareConjecture`,
  `Papers.arxiv_2501_03754.primePowerGapSet_not_pow_and_sunSquareConjecture`
- `Papers.arxiv_2501_03754.missed_isSqAddSmallPrimePow_Icc_183`,
  `Papers.arxiv_2501_03754.missed_isSqAddSmallPrimePow_Icc_176`,
  `Papers.arxiv_2501_03754.filter_isSqAddSmallPrimePow_Icc_183`,
  `Papers.arxiv_2501_03754.mem_primePowerGapSet_of_mem_Icc_three_fifteen`,
  `Papers.arxiv_2501_03754.card_partition_ne_pow_of_mem_Icc_three_fifteen`
- `Papers.arxiv_2501_03754.filter_notMem_primePowerGapSet_Icc_one_twenty`,
  `Papers.arxiv_2501_03754.filter_notMem_primePowerGapSet_Icc_two_twenty`,
  `Papers.arxiv_2501_03754.mem_primePowerGapSet_of_mem_Icc_three_twenty`,
  `Papers.arxiv_2501_03754.not_exists_sq_add_prime_pow_mem_two_231_490`

## Source correspondence

Source file: `main.tex` (`arXiv:2501.03754v2`, Section *Sun's Conjecture*, lines 294–357):
- Definition of the special set $S$ (lines 302–304):
  `Papers.arxiv_2501_03754.IsSqAddSmallPrimePow`,
  `Papers.arxiv_2501_03754.isSqAddSmallPrimePow_def`,
  `Papers.arxiv_2501_03754.isSqAddSmallPrimePow_iff_nat`,
  `Papers.arxiv_2501_03754.three_le_of_isSqAddSmallPrimePow`,
  `Papers.arxiv_2501_03754.primePowerGapSet`, `Papers.arxiv_2501_03754.primePowerGapSet_def`,
  `Papers.arxiv_2501_03754.mem_primePowerGapSet_iff`,
  `Papers.arxiv_2501_03754.mem_primePowerGapSet_iff_isSqAddSmallPrimePow`,
  `Papers.arxiv_2501_03754.three_le_card_partition_of_mem_primePowerGapSet`,
  `Papers.arxiv_2501_03754.three_le_of_mem_primePowerGapSet`.
- Theorem 1(1)–(2) and proof (lines 306–330):
  `Papers.arxiv_2501_03754.card_partition_ne_pow_of_mem_primePowerGapSet`,
  `Papers.arxiv_2501_03754.card_partition_ne_nat_pow_of_mem_primePowerGapSet`,
  `Papers.arxiv_2501_03754.card_partition_ne_pow_of_mem_primePowerGapSet_of_ne_sq`,
  `Papers.arxiv_2501_03754.card_partition_ne_pow_of_sunSquareConjecture`,
  `Papers.arxiv_2501_03754.primePowerGapSet_not_pow_and_sunSquareConjecture`.
- Worked Example on $p(3), \dots, p(15) = 176$ and numbers of the form $x^2 + \ell^a$ up to $183$
  (lines 332–348):
  `Papers.arxiv_2501_03754.missed_isSqAddSmallPrimePow_Icc_183`,
  `Papers.arxiv_2501_03754.missed_isSqAddSmallPrimePow_Icc_176`,
  `Papers.arxiv_2501_03754.filter_isSqAddSmallPrimePow_Icc_183`,
  `Papers.arxiv_2501_03754.mem_primePowerGapSet_of_mem_Icc_three_fifteen`,
  `Papers.arxiv_2501_03754.card_partition_ne_pow_of_mem_Icc_three_fifteen`.
- Remark on $p(2) = 2$, $p(16) = 231$, and $p(19) = 490$ among the first $20$ partition numbers
  (lines 350–356):
  `Papers.arxiv_2501_03754.filter_notMem_primePowerGapSet_Icc_one_twenty`,
  `Papers.arxiv_2501_03754.filter_notMem_primePowerGapSet_Icc_two_twenty`,
  `Papers.arxiv_2501_03754.mem_primePowerGapSet_of_mem_Icc_three_twenty`,
  `Papers.arxiv_2501_03754.not_exists_sq_add_prime_pow_mem_two_231_490`.

## Formalization Notes

None.
-/

public section

open Nat.Partition

namespace Papers.arxiv_2501_03754

/-! ### 1. Prime-Power Shifts of Squares and the Special Index Set $S$ -/

/-- A natural number $m$ satisfies `IsSqAddSmallPrimePow m` when $m = x^2 + \ell^a$ for some
integer $x \in \mathbb{Z}$, some prime $2 \le \ell < 100$ not dividing $x$, and some exponent
$a \ge 1$. -/
def IsSqAddSmallPrimePow (m : ℕ) : Prop :=
  ∃ (x : ℤ) (ℓ a : ℕ),
    2 ≤ ℓ ∧ ℓ < 100 ∧ ℓ.Prime ∧ 1 ≤ a ∧ ¬ (ℓ : ℤ) ∣ x ∧ (m : ℤ) = x ^ 2 + (ℓ : ℤ) ^ a

/-- Definitional unfolding of `Papers.arxiv_2501_03754.IsSqAddSmallPrimePow`. -/
theorem isSqAddSmallPrimePow_def (m : ℕ) :
    IsSqAddSmallPrimePow m =
      (∃ (x : ℤ) (ℓ a : ℕ),
        2 ≤ ℓ ∧ ℓ < 100 ∧ ℓ.Prime ∧ 1 ≤ a ∧ ¬ (ℓ : ℤ) ∣ x ∧ (m : ℤ) = x ^ 2 + (ℓ : ℤ) ^ a) := by
  rfl

/-- Natural-number characterization of `Papers.arxiv_2501_03754.IsSqAddSmallPrimePow`: $m$ has the
form $x^2 + \ell^a$ over $\mathbb{Z}$ with $2 \le \ell < 100$ prime, $a \ge 1$, and $\ell \nmid x$
if and only if $m = x^2 + \ell^a$ for positive integers $x, a \ge 1$ and a prime $\ell < 100$ with
$\ell \nmid x$. -/
@[simp, grind =]
theorem isSqAddSmallPrimePow_iff_nat {m : ℕ} :
    IsSqAddSmallPrimePow m ↔
      ∃ x ℓ a : ℕ, 1 ≤ x ∧ ℓ.Prime ∧ ℓ < 100 ∧ 1 ≤ a ∧ ¬ ℓ ∣ x ∧ m = x ^ 2 + ℓ ^ a := by
  rw [isSqAddSmallPrimePow_def]
  constructor
  · rintro ⟨x, ℓ, a, _, hℓ100, hℓ, ha, hndvd, heq⟩
    have hx0 : x ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero (ℓ : ℤ))
    have hx_pos : 1 ≤ x.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hx0)
    have hndvd_nat : ¬ ℓ ∣ x.natAbs := fun hd ↦ hndvd (Int.natCast_dvd.mpr hd)
    have hm_eq : m = x.natAbs ^ 2 + ℓ ^ a := by
      apply Int.ofNat_inj.mp
      rw [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq, Nat.cast_pow, heq]
    exact ⟨x.natAbs, ℓ, a, hx_pos, hℓ, hℓ100, ha, hndvd_nat, hm_eq⟩
  · rintro ⟨x, ℓ, a, _, hℓ, hℓ100, ha, hndvd, rfl⟩
    refine ⟨(x : ℤ), ℓ, a, hℓ.two_le, hℓ100, hℓ, ha, ?_, ?_⟩
    · exact fun hd ↦ hndvd (Int.ofNat_dvd.mp hd)
    · push_cast
      rfl

/-- Every integer satisfying `IsSqAddSmallPrimePow` is at least $1^2 + 2^1 = 3$. -/
theorem three_le_of_isSqAddSmallPrimePow {m : ℕ} (hm : IsSqAddSmallPrimePow m) : 3 ≤ m := by
  obtain ⟨x, ℓ, a, hx, hℓ, _, ha, _, rfl⟩ := isSqAddSmallPrimePow_iff_nat.mp hm
  have hx2 : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x hx
  have hℓa : 2 ≤ ℓ ^ a := le_trans hℓ.two_le (Nat.le_self_pow (by omega) ℓ)
  omega

/-- The special set $S$ of natural numbers $n$ whose partition number $p(n)$ admits a
representation $p(n) = x^2 + \ell^a$ with $x \in \mathbb{Z}$, $2 \le \ell < 100$ prime,
$a \ge 1$, and $\ell \nmid x$. -/
def primePowerGapSet : Set ℕ :=
  {n : ℕ | ∃ (x : ℤ) (ℓ a : ℕ),
    2 ≤ ℓ ∧ ℓ < 100 ∧ ℓ.Prime ∧ 1 ≤ a ∧ ¬ (ℓ : ℤ) ∣ x ∧
      (Fintype.card n.Partition : ℤ) = x ^ 2 + (ℓ : ℤ) ^ a}

/-- Definitional unfolding of `Papers.arxiv_2501_03754.primePowerGapSet`. -/
theorem primePowerGapSet_def :
    primePowerGapSet =
      {n : ℕ | ∃ (x : ℤ) (ℓ a : ℕ),
        2 ≤ ℓ ∧ ℓ < 100 ∧ ℓ.Prime ∧ 1 ≤ a ∧ ¬ (ℓ : ℤ) ∣ x ∧
          (Fintype.card n.Partition : ℤ) = x ^ 2 + (ℓ : ℤ) ^ a} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2501_03754.primePowerGapSet`. -/
@[simp, grind =]
theorem mem_primePowerGapSet_iff {n : ℕ} :
    n ∈ primePowerGapSet ↔
      ∃ (x : ℤ) (ℓ a : ℕ),
        2 ≤ ℓ ∧ ℓ < 100 ∧ ℓ.Prime ∧ 1 ≤ a ∧ ¬ (ℓ : ℤ) ∣ x ∧
          (Fintype.card n.Partition : ℤ) = x ^ 2 + (ℓ : ℤ) ^ a := by
  rw [primePowerGapSet_def]
  rfl

/-- Equivalence between `n ∈ primePowerGapSet` and
`IsSqAddSmallPrimePow (Fintype.card n.Partition)`. -/
theorem mem_primePowerGapSet_iff_isSqAddSmallPrimePow {n : ℕ} :
    n ∈ primePowerGapSet ↔ IsSqAddSmallPrimePow (Fintype.card n.Partition) := by
  rw [mem_primePowerGapSet_iff, isSqAddSmallPrimePow_def]

/-- For every $n \in$ `primePowerGapSet`, the partition number $p(n)$ satisfies $3 \le p(n)$. -/
theorem three_le_card_partition_of_mem_primePowerGapSet {n : ℕ} (hn : n ∈ primePowerGapSet) :
    3 ≤ Fintype.card n.Partition :=
  three_le_of_isSqAddSmallPrimePow (mem_primePowerGapSet_iff_isSqAddSmallPrimePow.mp hn)

/-- Every element $n \in$ `primePowerGapSet` satisfies $3 \le n$ (and hence $n > 1$). -/
theorem three_le_of_mem_primePowerGapSet {n : ℕ} (hn : n ∈ primePowerGapSet) : 3 ≤ n := by
  by_contra! hlt
  have h3 := three_le_card_partition_of_mem_primePowerGapSet hn
  interval_cases n
  · rw [card_partition_zero] at h3
    omega
  · rw [card_partition_one] at h3
    omega
  · rw [card_partition_succ_eq_add_unitlessCount 1, card_partition_one,
      unitlessCount_values_le_ten.1] at h3
    omega

/-! ### 2. Exclusion of Perfect Powers on $S$ and Reduction to Squares -/

/-- For every $n \in$ `primePowerGapSet` and every exponent $k \ge 3$, the partition number $p(n)$
is never a $k$-th power $y^k$ of an integer $y \in \mathbb{Z}$. -/
theorem card_partition_ne_pow_of_mem_primePowerGapSet
    {n k : ℕ} (hn : n ∈ primePowerGapSet) (hk : 3 ≤ k) (y : ℤ) :
    (Fintype.card n.Partition : ℤ) ≠ y ^ k := by
  intro heq
  obtain ⟨x, ℓ, a, _, hℓ100, hℓ, ha, hndvd, hrep⟩ := mem_primePowerGapSet_iff.mp hn
  obtain ⟨m, hm, hym⟩ :=
    PaperLib.Int.exists_mem_bennettSiksekPowerValues_of_sq_add_prime_pow_eq_pow
      hℓ hℓ100 ha hk hndvd (hrep.symm.trans heq)
  have hcard : Fintype.card n.Partition = m := Int.ofNat_inj.mp (heq.trans hym)
  exact card_partition_notMem_bennettSiksekPowerValues n (hcard ▸ hm)

/-- Natural-number base form of
`Papers.arxiv_2501_03754.card_partition_ne_pow_of_mem_primePowerGapSet`: for every
$n \in$ `primePowerGapSet` and $k \ge 3$, $p(n) \ne y^k$ for all $y \in \mathbb{N}$. -/
theorem card_partition_ne_nat_pow_of_mem_primePowerGapSet
    {n k : ℕ} (hn : n ∈ primePowerGapSet) (hk : 3 ≤ k) (y : ℕ) :
    Fintype.card n.Partition ≠ y ^ k := by
  intro heq
  exact card_partition_ne_pow_of_mem_primePowerGapSet hn hk (y : ℤ) (by exact_mod_cast heq)

/-- Pointwise square-to-power reduction on `primePowerGapSet`: if $n \in$ `primePowerGapSet` and
$p(n)$ is not an integer square, then $p(n)$ is not a $k$-th power $y^k$ for any $k > 1$ and
$y \in \mathbb{Z}$. -/
theorem card_partition_ne_pow_of_mem_primePowerGapSet_of_ne_sq
    {n k : ℕ} (hn : n ∈ primePowerGapSet)
    (hsq : ∀ y : ℤ, (Fintype.card n.Partition : ℤ) ≠ y ^ 2)
    (hk : 1 < k) (y : ℤ) :
    (Fintype.card n.Partition : ℤ) ≠ y ^ k := by
  rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
  · exact hsq y
  · exact card_partition_ne_pow_of_mem_primePowerGapSet hn (by omega) y

/-- Conditional on `Nat.Partition.SunSquareConjecture`, for every $n \in$ `primePowerGapSet` and
every exponent $k > 1$, the partition number $p(n)$ is never an integer $k$-th power $y^k$. -/
theorem card_partition_ne_pow_of_sunSquareConjecture
    (hsq : SunSquareConjecture) {n k : ℕ} (hn : n ∈ primePowerGapSet)
    (hk : 1 < k) (y : ℤ) :
    (Fintype.card n.Partition : ℤ) ≠ y ^ k := by
  have hn_gt_one : 1 < n :=
    lt_of_lt_of_le (by decide : 1 < 3) (three_le_of_mem_primePowerGapSet hn)
  exact card_partition_ne_pow_of_mem_primePowerGapSet_of_ne_sq
    hn (sunSquareConjecture_iff.mp hsq n hn_gt_one) hk y

/-- Bundled form of the perfect-power exclusion on `primePowerGapSet`: for every
$n \in$ `primePowerGapSet`, (1) $p(n)$ is not a $k$-th power for any $k \ge 3$, and (2)
`SunSquareConjecture` implies $p(n)$ is not a $k$-th power for any $k > 1$. -/
theorem primePowerGapSet_not_pow_and_sunSquareConjecture {n : ℕ} (hn : n ∈ primePowerGapSet) :
    (∀ k : ℕ, 3 ≤ k → ∀ y : ℤ, (Fintype.card n.Partition : ℤ) ≠ y ^ k) ∧
      (SunSquareConjecture →
        ∀ k : ℕ, 1 < k → ∀ y : ℤ, (Fintype.card n.Partition : ℤ) ≠ y ^ k) :=
  ⟨fun _ hk y ↦ card_partition_ne_pow_of_mem_primePowerGapSet hn hk y,
   fun hsq _ hk y ↦ card_partition_ne_pow_of_sunSquareConjecture hsq hn hk y⟩

/-! ### 3. Computable Decision Procedure and Worked Example up to $p(15) = 176$ and $183$ -/

private def smallPrimesUnder100 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma mem_smallPrimesUnder100_of_sieve :
    ∀ n : Fin 100,
      (2 ≤ n.1 ∧ (n.1 = 2 ∨ n.1 = 3 ∨ n.1 = 5 ∨ n.1 = 7 ∨
        (n.1 % 2 ≠ 0 ∧ n.1 % 3 ≠ 0 ∧ n.1 % 5 ≠ 0 ∧ n.1 % 7 ≠ 0))) →
      n.1 ∈ smallPrimesUnder100 := by
  decide

private lemma mem_smallPrimesUnder100_iff {ℓ : ℕ} :
    ℓ ∈ smallPrimesUnder100 ↔ ℓ.Prime ∧ ℓ < 100 := by
  constructor
  · intro h
    simp only [smallPrimesUnder100, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · rintro ⟨hℓ, h100⟩
    refine mem_smallPrimesUnder100_of_sieve ⟨ℓ, h100⟩ ⟨hℓ.two_le, ?_⟩
    by_cases h2 : ℓ % 2 = 0
    · exact Or.inl ((Nat.Prime.dvd_iff_eq hℓ (by decide)).mp (Nat.dvd_of_mod_eq_zero h2))
    · by_cases h3 : ℓ % 3 = 0
      · exact Or.inr (Or.inl
          ((Nat.Prime.dvd_iff_eq hℓ (by decide)).mp (Nat.dvd_of_mod_eq_zero h3)))
      · by_cases h5 : ℓ % 5 = 0
        · exact Or.inr (Or.inr (Or.inl
            ((Nat.Prime.dvd_iff_eq hℓ (by decide)).mp (Nat.dvd_of_mod_eq_zero h5))))
        · by_cases h7 : ℓ % 7 = 0
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              ((Nat.Prime.dvd_iff_eq hℓ (by decide)).mp (Nat.dvd_of_mod_eq_zero h7)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h3, h5, h7⟩)))

private def isPowAux (b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d => if d == 1 then true else (d % b == 0) && isPowAux b k (d / b)

private lemma exists_pow_of_isPowAux {b fuel d : ℕ} (h : isPowAux b fuel d = true) :
    ∃ r : ℕ, d = b ^ r := by
  induction fuel generalizing d with
  | zero => simp [isPowAux] at h
  | succ k ih =>
    simp only [isPowAux] at h
    by_cases hd1 : d = 1
    · exact ⟨0, by simp [hd1]⟩
    · have hd_beq : (d == 1) = false := beq_false_of_ne hd1
      simp only [hd_beq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨r, hr⟩ := ih h.2
      have hdvd : b ∣ d := Nat.dvd_of_mod_eq_zero h.1
      exact ⟨r + 1, by rw [pow_succ', ← hr, Nat.mul_div_cancel' hdvd]⟩

private lemma isPowAux_pow {b a fuel : ℕ} (hb : 2 ≤ b) (hfuel : a < fuel) :
    isPowAux b fuel (b ^ a) = true := by
  induction a generalizing fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ k => simp [isPowAux]
  | succ a ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have hpow_ge : 2 ≤ b ^ (a + 1) :=
        le_trans hb (Nat.le_self_pow (Nat.succ_ne_zero a) b)
      have hbeq : (b ^ (a + 1) == 1) = false := beq_false_of_ne (by omega)
      have hmod : b ^ (a + 1) % b = 0 := by
        rw [pow_succ, Nat.mul_mod_left]
      have hdiv : b ^ (a + 1) / b = b ^ a := by
        rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
      simp only [isPowAux, hbeq, Bool.false_eq_true, ↓reduceIte, hmod, beq_self_eq_true,
        Bool.true_and, hdiv]
      exact ih (by omega)

private def checkSqShiftAt (m x : ℕ) : Bool :=
  let d := m - x * x
  smallPrimesUnder100.any fun ℓ ↦ (d % ℓ == 0) && (x % ℓ != 0) && isPowAux ℓ d d

private def existsSqShift (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    if m < x * x + 2 then false
    else checkSqShiftAt m x || existsSqShift m fuel (x + 1)

private lemma existsSqShift_iff {m fuel x : ℕ} (hinv : m + 1 ≤ fuel + x) :
    existsSqShift m fuel x = true ↔
      ∃ y : ℕ, x ≤ y ∧ y * y + 2 ≤ m ∧ checkSqShiftAt m y = true := by
  induction fuel generalizing x with
  | zero =>
    simp only [Nat.zero_add] at hinv
    simp only [existsSqShift, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro y hxy hy_le _
    have hxx : x ≤ x * x := Nat.le_mul_self x
    have hyy : x * x ≤ y * y := Nat.mul_le_mul hxy hxy
    omega
  | succ k ih =>
    simp only [existsSqShift]
    split_ifs with hlt
    · simp only [false_iff, not_exists, not_and]
      intro y hxy hy_le _
      have hyy : x * x ≤ y * y := Nat.mul_le_mul hxy hxy
      omega
    · rw [Bool.or_eq_true, ih (x := x + 1) (by omega)]
      constructor
      · rintro (hx_chk | ⟨y, hy1, hy_le, hy_chk⟩)
        · exact ⟨x, le_rfl, by omega, hx_chk⟩
        · exact ⟨y, by omega, hy_le, hy_chk⟩
      · rintro ⟨y, hxy, hy_le, hy_chk⟩
        rcases eq_or_lt_of_le hxy with rfl | hlt_y
        · exact Or.inl hy_chk
        · exact Or.inr ⟨y, by omega, hy_le, hy_chk⟩

/-- Structural boolean decision function testing whether $m$ admits a representation
$m = x^2 + \ell^a$ with $x \ge 1$, $\ell < 100$ prime, $a \ge 1$, and $\ell \nmid x$. -/
def checkSqAddSmallPrimePow (m : ℕ) : Bool :=
  existsSqShift m m 1

/-- Equivalence between `Papers.arxiv_2501_03754.IsSqAddSmallPrimePow` and
`Papers.arxiv_2501_03754.checkSqAddSmallPrimePow`. -/
theorem isSqAddSmallPrimePow_iff_checkSqAddSmallPrimePow {m : ℕ} :
    IsSqAddSmallPrimePow m ↔ checkSqAddSmallPrimePow m = true := by
  rw [isSqAddSmallPrimePow_iff_nat, checkSqAddSmallPrimePow, existsSqShift_iff le_rfl]
  constructor
  · rintro ⟨x, ℓ, a, hx, hℓ, hℓ100, ha, hndvd, rfl⟩
    have hℓ2 : 2 ≤ ℓ := hℓ.two_le
    have hpow2 : 2 ≤ ℓ ^ a := le_trans hℓ2 (Nat.le_self_pow (by omega) ℓ)
    refine ⟨x, hx, by rw [← sq]; omega, ?_⟩
    simp only [checkSqShiftAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    have hd_eq : x ^ 2 + ℓ ^ a - x * x = ℓ ^ a := by rw [← sq]; omega
    refine ⟨ℓ, mem_smallPrimesUnder100_iff.mpr ⟨hℓ, hℓ100⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [hd_eq]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self ℓ (by omega))
    · exact fun hmod ↦ hndvd (Nat.dvd_of_mod_eq_zero hmod)
    · rw [hd_eq]
      exact isPowAux_pow hℓ2 (Nat.lt_pow_self hℓ.one_lt)
  · rintro ⟨x, hx, hx_le, hchk⟩
    simp only [checkSqShiftAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
      ne_eq] at hchk
    obtain ⟨ℓ, hℓ_mem, ⟨⟨_, hx_mod⟩, hpow⟩⟩ := hchk
    obtain ⟨hℓ, hℓ100⟩ := mem_smallPrimesUnder100_iff.mp hℓ_mem
    obtain ⟨a, hd_eq⟩ := exists_pow_of_isPowAux hpow
    have hd2 : 2 ≤ m - x * x := by omega
    have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · simp only [pow_zero] at hd_eq
        omega
      · exact hpos
    have hndvd : ¬ ℓ ∣ x := fun hdvd ↦ hx_mod (Nat.mod_eq_zero_of_dvd hdvd)
    have hm_eq : m = x ^ 2 + ℓ ^ a := by
      rw [sq, ← hd_eq]
      omega
    exact ⟨x, ℓ, a, hx, hℓ, hℓ100, ha, hndvd, hm_eq⟩

/-- Simp characterization of `Papers.arxiv_2501_03754.checkSqAddSmallPrimePow m = true`. -/
@[simp, grind =]
theorem checkSqAddSmallPrimePow_eq_true_iff {m : ℕ} :
    checkSqAddSmallPrimePow m = true ↔ IsSqAddSmallPrimePow m :=
  isSqAddSmallPrimePow_iff_checkSqAddSmallPrimePow.symm

/-- Computable decision procedure for `Papers.arxiv_2501_03754.IsSqAddSmallPrimePow`. -/
scoped instance instDecidablePredIsSqAddSmallPrimePow : DecidablePred IsSqAddSmallPrimePow :=
  fun m ↦ decidable_of_iff (checkSqAddSmallPrimePow m = true)
    isSqAddSmallPrimePow_iff_checkSqAddSmallPrimePow.symm

/-- Computable decision procedure for membership in
`Papers.arxiv_2501_03754.primePowerGapSet`. -/
scoped instance instDecidablePredMemPrimePowerGapSet : DecidablePred (· ∈ primePowerGapSet) :=
  fun n ↦ decidable_of_iff (IsSqAddSmallPrimePow (Fintype.card n.Partition))
    mem_primePowerGapSet_iff_isSqAddSmallPrimePow.symm

/-- Among the positive integers $1 \le m \le 183$, the values not representable in the form
$x^2 + \ell^a$ ($x \in \mathbb{Z}$, $2 \le \ell < 100$ prime, $a \ge 1$, $\ell \nmid x$) are
precisely $\{1, 2, 37, 64, 121, 136, 139, 156, 165, 166\}$. -/
theorem missed_isSqAddSmallPrimePow_Icc_183 :
    {m ∈ Finset.Icc 1 183 | ¬ IsSqAddSmallPrimePow m} =
      {1, 2, 37, 64, 121, 136, 139, 156, 165, 166} := by
  have hcongr :
      {m ∈ Finset.Icc 1 183 | ¬ IsSqAddSmallPrimePow m} =
        {m ∈ Finset.Icc 1 183 | !existsSqShift m m 1} := by
    refine Finset.filter_congr fun m _ ↦ ?_
    rw [isSqAddSmallPrimePow_iff_checkSqAddSmallPrimePow, checkSqAddSmallPrimePow]
    simp
  rw [hcongr]
  decide

/-- Among the positive integers not exceeding $p(15) = 176$, the values missed by
`Papers.arxiv_2501_03754.IsSqAddSmallPrimePow` are precisely
$\{1, 2, 37, 64, 121, 136, 139, 156, 165, 166\}$. -/
theorem missed_isSqAddSmallPrimePow_Icc_176 :
    {m ∈ Finset.Icc 1 176 | ¬ IsSqAddSmallPrimePow m} =
      {1, 2, 37, 64, 121, 136, 139, 156, 165, 166} := by
  have hfilter :
      {m ∈ Finset.Icc 1 176 | ¬ IsSqAddSmallPrimePow m} =
        ({m ∈ Finset.Icc 1 183 | ¬ IsSqAddSmallPrimePow m}).filter (· ≤ 176) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hIcc : (1 ≤ m ∧ m ≤ 176) ↔ (1 ≤ m ∧ m ≤ 183) ∧ m ≤ 176 := by omega
    tauto
  rw [hfilter, missed_isSqAddSmallPrimePow_Icc_183]
  ext m
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Ordered decomposition of the positive integers $1 \le m \le 183$ satisfying
`Papers.arxiv_2501_03754.IsSqAddSmallPrimePow` into eight contiguous intervals:
$[3, 36] \cup [38, 63] \cup [65, 120] \cup [122, 135] \cup [137, 138] \cup [140, 155]
\cup [157, 164] \cup [167, 183]$. -/
theorem filter_isSqAddSmallPrimePow_Icc_183 :
    {m ∈ Finset.Icc 1 183 | IsSqAddSmallPrimePow m} =
      Finset.Icc 3 36 ∪ Finset.Icc 38 63 ∪ Finset.Icc 65 120 ∪ Finset.Icc 122 135 ∪
        Finset.Icc 137 138 ∪ Finset.Icc 140 155 ∪ Finset.Icc 157 164 ∪ Finset.Icc 167 183 := by
  have hsdiff :
      {m ∈ Finset.Icc 1 183 | IsSqAddSmallPrimePow m} =
        Finset.Icc 1 183 \ {m ∈ Finset.Icc 1 183 | ¬ IsSqAddSmallPrimePow m} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hsdiff, missed_isSqAddSmallPrimePow_Icc_183]
  ext m
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_union]
  omega

private def smallPartList21 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627]

private lemma card_partition_eq_smallPartList21_getD {n : ℕ} (hn : n < 21) :
    Fintype.card n.Partition = smallPartList21.getD n 0 := by
  have h := congrArg (fun l : List ℕ ↦ l.getD n 0) card_partition_small_table
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn,
    Option.map_some, Option.getD_some, smallPartList21] using h

private lemma smallPartList21_mem_Icc_and_notMem_missed :
    ∀ n ∈ Finset.Icc 3 15,
      smallPartList21.getD n 0 ∈ Finset.Icc 1 176 ∧
        smallPartList21.getD n 0 ∉
          ({1, 2, 37, 64, 121, 136, 139, 156, 165, 166} : Finset ℕ) := by
  decide

/-- Every integer $n$ in the range $3 \le n \le 15$ belongs to
`Papers.arxiv_2501_03754.primePowerGapSet` (since $p(3) = 3, p(4) = 5, \dots, p(15) = 176$ avoid
the ten missed values up to $176$). -/
theorem mem_primePowerGapSet_of_mem_Icc_three_fifteen {n : ℕ} (hn : n ∈ Finset.Icc 3 15) :
    n ∈ primePowerGapSet := by
  obtain ⟨hIcc, hnot⟩ := smallPartList21_mem_Icc_and_notMem_missed n hn
  have hn21 : n < 21 := by
    rw [Finset.mem_Icc] at hn
    omega
  rw [mem_primePowerGapSet_iff_isSqAddSmallPrimePow, card_partition_eq_smallPartList21_getD hn21]
  by_contra hmiss
  have hmem : smallPartList21.getD n 0 ∈ {m ∈ Finset.Icc 1 176 | ¬ IsSqAddSmallPrimePow m} :=
    Finset.mem_filter.mpr ⟨hIcc, hmiss⟩
  rw [missed_isSqAddSmallPrimePow_Icc_176] at hmem
  exact hnot hmem

/-- None of the partition numbers $p(3), p(4), \dots, p(15) = 176$ is a $k$-th power $y^k$ of an
integer $y \in \mathbb{Z}$ for any exponent $k \ge 3$. -/
theorem card_partition_ne_pow_of_mem_Icc_three_fifteen
    {n k : ℕ} (hn : n ∈ Finset.Icc 3 15) (hk : 3 ≤ k) (y : ℤ) :
    (Fintype.card n.Partition : ℤ) ≠ y ^ k :=
  card_partition_ne_pow_of_mem_primePowerGapSet (mem_primePowerGapSet_of_mem_Icc_three_fifteen hn)
    hk y

/-! ### 4. Missed Indices Among the First $20$ Partition Numbers -/

/-- Among the indices $1 \le n \le 20$, those outside `Papers.arxiv_2501_03754.primePowerGapSet`
are precisely $\{1, 2, 16, 19\}$ (corresponding to $p(1) = 1$, $p(2) = 2$, $p(16) = 231$, and
$p(19) = 490$). -/
theorem filter_notMem_primePowerGapSet_Icc_one_twenty :
    {n ∈ Finset.Icc 1 20 | n ∉ primePowerGapSet} = {1, 2, 16, 19} := by
  have hcongr :
      {n ∈ Finset.Icc 1 20 | n ∉ primePowerGapSet} =
        {n ∈ Finset.Icc 1 20 | !existsSqShift (smallPartList21.getD n 0)
          (smallPartList21.getD n 0) 1} := by
    refine Finset.filter_congr fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [mem_primePowerGapSet_iff_isSqAddSmallPrimePow,
      card_partition_eq_smallPartList21_getD (by omega),
      isSqAddSmallPrimePow_iff_checkSqAddSmallPrimePow, checkSqAddSmallPrimePow]
    simp
  rw [hcongr]
  decide

/-- Among the indices $2 \le n \le 20$, those outside `Papers.arxiv_2501_03754.primePowerGapSet`
are precisely $\{2, 16, 19\}$ (corresponding to $p(2) = 2$, $p(16) = 231$, and $p(19) = 490$). -/
theorem filter_notMem_primePowerGapSet_Icc_two_twenty :
    {n ∈ Finset.Icc 2 20 | n ∉ primePowerGapSet} = {2, 16, 19} := by
  have hsub :
      {n ∈ Finset.Icc 2 20 | n ∉ primePowerGapSet} =
        ({n ∈ Finset.Icc 1 20 | n ∉ primePowerGapSet}).filter (2 ≤ ·) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hIcc : (2 ≤ n ∧ n ≤ 20) ↔ (1 ≤ n ∧ n ≤ 20) ∧ 2 ≤ n := by omega
    tauto
  rw [hsub, filter_notMem_primePowerGapSet_Icc_one_twenty]
  ext n
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Every index $3 \le n \le 20$ other than $n = 16$ and $n = 19$ belongs to
`Papers.arxiv_2501_03754.primePowerGapSet`. -/
theorem mem_primePowerGapSet_of_mem_Icc_three_twenty
    {n : ℕ} (hn : n ∈ Finset.Icc 3 20) (h16 : n ≠ 16) (h19 : n ≠ 19) :
    n ∈ primePowerGapSet := by
  by_contra hnot
  rw [Finset.mem_Icc] at hn
  have hmem : n ∈ {k ∈ Finset.Icc 2 20 | k ∉ primePowerGapSet} :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn.2⟩, hnot⟩
  rw [filter_notMem_primePowerGapSet_Icc_two_twenty] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  omega

private lemma checkSqAddSmallPrimePow_two_231_490 :
    existsSqShift 2 2 1 = false ∧
      existsSqShift 231 231 1 = false ∧
      existsSqShift 490 490 1 = false := by
  decide

/-- There are no positive integer solutions $(x, \ell, a)$ with $x \ge 1$, $a \ge 1$, $\ell \le 100$
prime, and $\ell \nmid x$ to $x^2 + \ell^a \in \{2, 231, 490\}$. -/
theorem not_exists_sq_add_prime_pow_mem_two_231_490 :
    ¬ ∃ x ℓ a : ℕ, 1 ≤ x ∧ 1 ≤ a ∧ ℓ.Prime ∧ ℓ ≤ 100 ∧ ¬ ℓ ∣ x ∧
      x ^ 2 + ℓ ^ a ∈ ({2, 231, 490} : Finset ℕ) := by
  rintro ⟨x, ℓ, a, hx, ha, hℓ, hℓ100, hndvd, hmem⟩
  have hℓ_lt : ℓ < 100 := by
    rcases eq_or_lt_of_le hℓ100 with rfl | hlt
    · exact absurd hℓ (by norm_num)
    · exact hlt
  have hm : IsSqAddSmallPrimePow (x ^ 2 + ℓ ^ a) :=
    isSqAddSmallPrimePow_iff_nat.mpr ⟨x, ℓ, a, hx, hℓ, hℓ_lt, ha, hndvd, rfl⟩
  rw [isSqAddSmallPrimePow_iff_checkSqAddSmallPrimePow, checkSqAddSmallPrimePow] at hm
  obtain ⟨h2, h231, h490⟩ := checkSqAddSmallPrimePow_two_231_490
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h_eq | h_eq | h_eq <;> rw [h_eq] at hm
  · exact Bool.false_ne_true (h2.symm.trans hm)
  · exact Bool.false_ne_true (h231.symm.trans hm)
  · exact Bool.false_ne_true (h490.symm.trans hm)

end Papers.arxiv_2501_03754
