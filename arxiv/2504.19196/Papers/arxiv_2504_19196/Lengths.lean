module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarosh Adenwalla, "On a Generalisation of a
   Function of Ron Graham's", arXiv:2504.19196 (v2), https://arxiv.org/abs/2504.19196v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2504_19196.Defs
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic
import Papers.arxiv_2504_19196.Appendix

/-!
# Sequence Lengths of Generalized Graham Functions

This module formalizes the sequence-length functions $L(A)$, $L'(A)$, $T_m(n)$, and $T'_m(n)$ for
the generalized Graham function $g_m(n)$ studied by Sarosh Adenwalla (`arXiv:2504.19196v2`), proved
under standard Lean axioms.

For a corresponding sequence $A$ of $g_m(n)$, its length $L(A)$ is the total number of terms in $A$
counting multiplicity, while its distinct length $L'(A)$ is the number of distinct integers
appearing in $A$. Minimizing $L(A)$ and $L'(A)$ over all corresponding sequences for $g_m(n)$
defines $T_m(n)$ and $T'_m(n)$. This module establishes their basic inequalities, divisibility
monotonicity, complete characterizations of $T'_m(n) = 1$ and the attainable pairs $(T_m(n), 1)$ in
terms of prime-factorization exponent greatest common divisors, concrete and infinite families with
$T'_m(n) = 2$ and $T_m(n) = 2$, and the finiteness conjecture for $T_m(n) = T'_m(n) = 2$.

## Main declarations

- `Papers.arxiv_2504_19196.seqLength` and `Papers.arxiv_2504_19196.distinctSeqLength`: total
  length $L(A)$ and distinct length $L'(A)$ of a sequence $A$.
- `Papers.arxiv_2504_19196.minSeqLength` and `Papers.arxiv_2504_19196.minDistinctSeqLength`:
  minimal length $T_m(n)$ and minimal distinct length $T'_m(n)$ over corresponding sequences for
  $g_m(n)$, together with `minSeqLength_two_eq_minDistinctSeqLength_two` ($T_2(n) = T'_2(n)$) and
  `minDistinctSeqLength_le_minSeqLength` ($T'_m(n) \le T_m(n)$).
- `Papers.arxiv_2504_19196.minDistinctSeqLength_le_of_dvd_of_g_eq`: divisibility monotonicity
  $l \mid m \wedge g_l(n) = g_m(n) \implies T'_m(n) \le T'_l(n)$.
- `Papers.arxiv_2504_19196.minDistinctSeqLength_eq_one_iff`: characterization
  $T'_m(n) = 1 \iff g_m(n) = n$.
- `Papers.arxiv_2504_19196.exponentGcd`: greatest common divisor $d = \gcd(e_1, \dots, e_s)$ of
  prime-factorization exponents, with `exponentGcd_prod_prime_pow` and `exponentGcd_pow`.
- `Papers.arxiv_2504_19196.minSeqLength_eq_and_minDistinctSeqLength_eq_one_iff`,
  `Papers.arxiv_2504_19196.exists_minDistinctSeqLength_eq_one_and_minSeqLength_eq_iff`,
  `Papers.arxiv_2504_19196.minDistinctSeqLength_eq_one_and_minSeqLength_eq_iff`, and
  `Papers.arxiv_2504_19196.infinite_minDistinctSeqLength_eq_one_and_minSeqLength_eq`: exact
  characterizations and infinitude of $n$ with $T'_m(n) = 1$ and $T_m(n) = r$.
- `Papers.arxiv_2504_19196.minSeqLength_and_minDistinctSeqLength_examples`,
  `Papers.arxiv_2504_19196.minDistinctSeqLength_mul_eq_two`, and
  `Papers.arxiv_2504_19196.minDistinctSeqLength_mul_examples`: concrete values and infinite
  exponent families attaining $T'_m(n) = 2$ and $T_m(n) = 2$.
- `Papers.arxiv_2504_19196.FiniteLengthTwoConjecture`,
  `Papers.arxiv_2504_19196.minSeqLength_eq_two_iff`, and
  `Papers.arxiv_2504_19196.finiteLengthTwoConjecture_iff_not_pow`: finiteness conjecture for
  $\{n \mid T_m(n) = T'_m(n) = 2\}$ and its reformulation excluding $(m / 2)$-th powers.

## Source correspondence

- Section 6, Definitions (lines 525–534): `seqLength`, `distinctSeqLength`, `minSeqLength`,
  `minDistinctSeqLength`, `minSeqLength_two_eq_minDistinctSeqLength_two`.
- Section 6, Observation 6.2 (`\label{lemma:clear}`, line 538):
  `minDistinctSeqLength_le_minSeqLength`.
- Section 6, Lemma 6.3 (`\label{lemma:T bound}`, line 542):
  `minDistinctSeqLength_le_of_dvd_of_g_eq`.
- Section 6, Lemma 6.4 (`\label{lemma:prime1}`, line 552): `minDistinctSeqLength_eq_one_iff`.
- Section 6, Lemma 6.5 (`\label{lemma:prime2}`, line 561): `exponentGcd`,
  `exponentGcd_prod_prime_pow`, `minSeqLength_eq_and_minDistinctSeqLength_eq_one_iff`.
- Section 6, Lemma 6.6 (`\label{lemma:prime3}`, lines 572–581) and inline remark (line 585):
  `exists_minDistinctSeqLength_eq_one_and_minSeqLength_eq_iff`,
  `minDistinctSeqLength_eq_one_and_minSeqLength_eq_iff`,
  `infinite_minDistinctSeqLength_eq_one_and_minSeqLength_eq`, `minSeqLength_pow_self`,
  `minSeqLength_pow_half_of_even`, `minSeqLength_pow_half_eq_two_iff`,
  `not_forall_minSeqLength_pow_half_eq_two`.
- Section 6, Lemma 6.7 (`\label{lemma:18}`, line 587): `minDistinctSeqLength_five_eighteen`,
  `minDistinctSeqLength_eleven_fortyEight`, `minSeqLength_three_two`,
  `minDistinctSeqLength_three_two`, `minSeqLength_five_four`, `minDistinctSeqLength_five_four`,
  `minSeqLength_three_twelve`, `minDistinctSeqLength_three_twelve`,
  `minSeqLength_and_minDistinctSeqLength_examples`.
- Section 6, Lemma 6.8 (`\label{lemma:k}`, line 612): `minDistinctSeqLength_mul_eq_two`.
- Section 6, Corollary 6.9 (line 619): `minDistinctSeqLength_five_mul_eighteen`,
  `minDistinctSeqLength_eleven_mul_fortyEight`, `minDistinctSeqLength_three_mul_two`,
  `minDistinctSeqLength_five_mul_odd_four`, `minDistinctSeqLength_three_mul_twelve`,
  `minDistinctSeqLength_mul_examples`.
- Section 6, Conjecture 6.10 and equivalence remark (lines 646–653): `FiniteLengthTwoConjecture`,
  `minSeqLength_eq_two_iff`, `exists_eq_pow_div_two_of_minSeqLength_eq_two`,
  `minSeqLength_and_minDistinctSeqLength_eq_two_iff`, `finiteLengthTwoConjecture_iff_not_pow`.

## Formalization Notes

- In Section 6 (`arXiv:2504.19196v2`, `main.tex`, line 585), the inline remark states that for even
  $m \ge 4$ and $x \in \mathbb{N}$, $T_m(x^{m / 2}) = 2$. Whenever $x = y^2$ is a square (for
  example, $m = 4$ and $x = 4$, `not_forall_minSeqLength_pow_half_eq_two`), $x^{m / 2} = y^m$ is
  already an $m$-th power and therefore satisfies $T_m(x^{m / 2}) = 1$ (`minSeqLength_pow_self`).
  The sharp characterization $T_m(x^{m / 2}) = 2 \iff \neg \exists y,\; x = y^2$ is proved as
  `minSeqLength_pow_half_eq_two_iff`.
-/

public section

namespace Papers.arxiv_2504_19196

/-! ### Sequence lengths $L(A)$, $L'(A)$, $T_m(n)$, and $T'_m(n)$ -/

/-- Total length $L(A)$ of a sequence $A$, counting multiplicity. -/
def seqLength (A : List ℕ) : ℕ :=
  A.length

/-- Definitional unfolding of `seqLength`. -/
theorem seqLength_def (A : List ℕ) : seqLength A = A.length := by rfl

/-- Evaluation of `seqLength` as `List.length`. -/
@[simp, grind =]
theorem seqLength_eq (A : List ℕ) : seqLength A = A.length := by rfl

/-- Distinct length $L'(A)$ of a sequence $A$: the number of distinct integers appearing in $A$. -/
def distinctSeqLength (A : List ℕ) : ℕ :=
  A.toFinset.card

/-- Definitional unfolding of `distinctSeqLength`. -/
theorem distinctSeqLength_def (A : List ℕ) : distinctSeqLength A = A.toFinset.card := by rfl

/-- Evaluation of `distinctSeqLength` as the cardinality of `A.toFinset`. -/
@[simp, grind =]
theorem distinctSeqLength_eq (A : List ℕ) : distinctSeqLength A = A.toFinset.card := by rfl

/-- For every sequence $A$, its distinct length is at most its total length: $L'(A) \le L(A)$. -/
theorem distinctSeqLength_le_seqLength (A : List ℕ) : distinctSeqLength A ≤ seqLength A :=
  List.toFinset_card_le A

/-- Minimum total length $T_m(n) = \min_{A \in C_m(n)} L(A)$ over all corresponding sequences $A$
for $g_m(n)$. -/
noncomputable def minSeqLength (m n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : List ℕ, IsCorrespondingSeq m n A ∧ seqLength A = k}

/-- Definitional unfolding of `minSeqLength`. -/
theorem minSeqLength_def (m n : ℕ) :
    minSeqLength m n = sInf {k : ℕ | ∃ A : List ℕ, IsCorrespondingSeq m n A ∧ seqLength A = k} := by
  rfl

/-- Minimum distinct length $T'_m(n) = \min_{A \in C_m(n)} L'(A)$ over all corresponding sequences
$A$ for $g_m(n)$. -/
noncomputable def minDistinctSeqLength (m n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : List ℕ, IsCorrespondingSeq m n A ∧ distinctSeqLength A = k}

/-- Definitional unfolding of `minDistinctSeqLength`. -/
theorem minDistinctSeqLength_def (m n : ℕ) :
    minDistinctSeqLength m n =
      sInf {k : ℕ | ∃ A : List ℕ, IsCorrespondingSeq m n A ∧ distinctSeqLength A = k} := by
  rfl

private theorem sInf_corresponding_eq_zero_of_lt_two {m n : ℕ} (hm : m < 2)
    (f : List ℕ → ℕ) :
    sInf {k : ℕ | ∃ A : List ℕ, IsCorrespondingSeq m n A ∧ f A = k} = 0 := by
  have hempty : {k : ℕ | ∃ A : List ℕ, IsCorrespondingSeq m n A ∧ f A = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro A hA
    have := hA.isMProductSeq.two_le
    omega
  rw [hempty, Nat.sInf_empty]

/-- Degenerate value $T_0(n) = 0$ when no $0$-product sequence exists. -/
@[simp]
theorem minSeqLength_zero (n : ℕ) : minSeqLength 0 n = 0 :=
  sInf_corresponding_eq_zero_of_lt_two (by decide) seqLength

/-- Degenerate value $T'_0(n) = 0$ when no $0$-product sequence exists. -/
@[simp]
theorem minDistinctSeqLength_zero (n : ℕ) : minDistinctSeqLength 0 n = 0 :=
  sInf_corresponding_eq_zero_of_lt_two (by decide) distinctSeqLength

/-- Degenerate value $T_1(n) = 0$ when no $1$-product sequence exists. -/
@[simp]
theorem minSeqLength_one (n : ℕ) : minSeqLength 1 n = 0 :=
  sInf_corresponding_eq_zero_of_lt_two (by decide) seqLength

/-- Degenerate value $T'_1(n) = 0$ when no $1$-product sequence exists. -/
@[simp]
theorem minDistinctSeqLength_one (n : ℕ) : minDistinctSeqLength 1 n = 0 :=
  sInf_corresponding_eq_zero_of_lt_two (by decide) distinctSeqLength

/-- For every $m \ge 2$ and $n \in \mathbb{N}$, there exists a corresponding sequence for $g_m(n)$
attaining the minimum total length $T_m(n)$. -/
theorem exists_isCorrespondingSeq_seqLength_eq {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ∃ A : List ℕ, IsCorrespondingSeq m n A ∧ seqLength A = minSeqLength m n := by
  obtain ⟨A, hA⟩ := exists_isCorrespondingSeq hm n
  exact Nat.sInf_mem (s := {k : ℕ | ∃ B : List ℕ, IsCorrespondingSeq m n B ∧ seqLength B = k})
    ⟨seqLength A, A, hA, rfl⟩

/-- For every $m \ge 2$ and $n \in \mathbb{N}$, there exists a corresponding sequence for $g_m(n)$
attaining the minimum distinct length $T'_m(n)$. -/
theorem exists_isCorrespondingSeq_distinctSeqLength_eq {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ∃ A : List ℕ, IsCorrespondingSeq m n A ∧ distinctSeqLength A = minDistinctSeqLength m n := by
  obtain ⟨A, hA⟩ := exists_isCorrespondingSeq hm n
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ B : List ℕ, IsCorrespondingSeq m n B ∧ distinctSeqLength B = k})
    ⟨distinctSeqLength A, A, hA, rfl⟩

/-- Any corresponding sequence $A$ for $g_m(n)$ satisfies $T_m(n) \le L(A)$. -/
theorem minSeqLength_le_of_isCorrespondingSeq {m n : ℕ} {A : List ℕ}
    (hA : IsCorrespondingSeq m n A) : minSeqLength m n ≤ seqLength A :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- Any corresponding sequence $A$ for $g_m(n)$ satisfies $T'_m(n) \le L'(A)$. -/
theorem minDistinctSeqLength_le_of_isCorrespondingSeq {m n : ℕ} {A : List ℕ}
    (hA : IsCorrespondingSeq m n A) : minDistinctSeqLength m n ≤ distinctSeqLength A :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- Lower-bound characterization for $T_m(n)$ when $m \ge 2$. -/
theorem le_minSeqLength_iff {m n k : ℕ} (hm : 2 ≤ m) :
    k ≤ minSeqLength m n ↔ ∀ A : List ℕ, IsCorrespondingSeq m n A → k ≤ seqLength A := by
  refine ⟨fun hk A hA ↦ le_trans hk (minSeqLength_le_of_isCorrespondingSeq hA), fun hall ↦ ?_⟩
  obtain ⟨A, hA, hlen⟩ := exists_isCorrespondingSeq_seqLength_eq hm n
  exact hlen ▸ hall A hA

/-- Lower-bound characterization for $T'_m(n)$ when $m \ge 2$. -/
theorem le_minDistinctSeqLength_iff {m n k : ℕ} (hm : 2 ≤ m) :
    k ≤ minDistinctSeqLength m n ↔
      ∀ A : List ℕ, IsCorrespondingSeq m n A → k ≤ distinctSeqLength A := by
  refine ⟨fun hk A hA ↦ le_trans hk (minDistinctSeqLength_le_of_isCorrespondingSeq hA),
    fun hall ↦ ?_⟩
  obtain ⟨A, hA, hlen⟩ := exists_isCorrespondingSeq_distinctSeqLength_eq hm n
  exact hlen ▸ hall A hA

/-- For every $m \ge 2$ and $n \in \mathbb{N}$, $1 \le T'_m(n)$. -/
theorem one_le_minDistinctSeqLength {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    1 ≤ minDistinctSeqLength m n := by
  obtain ⟨A, hA, hlen⟩ := exists_isCorrespondingSeq_distinctSeqLength_eq hm n
  rw [← hlen, distinctSeqLength_eq]
  exact Finset.card_pos.mpr ⟨n, List.mem_toFinset.mpr hA.head_mem⟩

/-- For every $m \ge 2$ and $n \in \mathbb{N}$, $1 \le T_m(n)$. -/
theorem one_le_minSeqLength {m : ℕ} (hm : 2 ≤ m) (n : ℕ) : 1 ≤ minSeqLength m n := by
  obtain ⟨A, hA, hlen⟩ := exists_isCorrespondingSeq_seqLength_eq hm n
  rw [← hlen, seqLength_eq]
  exact List.length_pos_of_ne_nil hA.isMProductSeq.ne_nil

/-- For $m = 2$, every $2$-product sequence has distinct terms, so $T_2(n) = T'_2(n)$ for all
$n \in \mathbb{N}$. -/
theorem minSeqLength_two_eq_minDistinctSeqLength_two (n : ℕ) :
    minSeqLength 2 n = minDistinctSeqLength 2 n := by
  rw [minSeqLength_def, minDistinctSeqLength_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun A ↦ and_congr_right fun hA ↦ ?_
  have hnd : A.Nodup := List.nodup_iff_count_le_one.mpr fun w ↦ hA.isMProductSeq.count_le w
  rw [seqLength_eq, distinctSeqLength_eq, List.toFinset_card_of_nodup hnd]

/-- For all $m \ge 2$ and $n \in \mathbb{N}$, the minimum distinct length is at most the minimum
total length: $T'_m(n) \le T_m(n)$. -/
theorem minDistinctSeqLength_le_minSeqLength {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    minDistinctSeqLength m n ≤ minSeqLength m n := by
  obtain ⟨A, hA, hlen⟩ := exists_isCorrespondingSeq_seqLength_eq hm n
  calc
    minDistinctSeqLength m n ≤ distinctSeqLength A :=
      minDistinctSeqLength_le_of_isCorrespondingSeq hA
    _ ≤ seqLength A := distinctSeqLength_le_seqLength A
    _ = minSeqLength m n := hlen

/-- Divisibility monotonicity for minimum distinct length: if $2 \le l$, $2 \le m$, $l \mid m$,
and $g_l(n) = g_m(n)$, then $T'_m(n) \le T'_l(n)$. -/
theorem minDistinctSeqLength_le_of_dvd_of_g_eq {l m n : ℕ} (hl : 2 ≤ l) (hm : 2 ≤ m)
    (hdvd : l ∣ m) (hg : g l n = g m n) :
    minDistinctSeqLength m n ≤ minDistinctSeqLength l n := by
  obtain ⟨A, hA, hlen⟩ := exists_isCorrespondingSeq_distinctSeqLength_eq hl n
  have hm_pos : 0 < m := by omega
  have hq_pos : 1 ≤ m / l := Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) (by omega)
  let B := A.flatMap fun x ↦ List.replicate (m / l) x
  have hB_prod : IsMProductSeq m B := isMProductSeq_flatMap_replicate hA.isMProductSeq hdvd hm_pos
  have hB_head : B.head? = some n := by
    rw [head?_flatMap_replicate hq_pos, hA.head?]
  have hB_last : B.getLast? = some (g m n) := by
    rw [getLast?_flatMap_replicate hq_pos, hA.getLast?, hg]
  have hB_corr : IsCorrespondingSeq m n B := isCorrespondingSeq_iff.mpr ⟨hB_prod, hB_head, hB_last⟩
  calc
    minDistinctSeqLength m n ≤ distinctSeqLength B :=
      minDistinctSeqLength_le_of_isCorrespondingSeq hB_corr
    _ = distinctSeqLength A := by
      rw [distinctSeqLength_eq, distinctSeqLength_eq, toFinset_flatMap_replicate hq_pos]
    _ = minDistinctSeqLength l n := hlen

/-! ### Characterization of $T'_m(n) = 1$ and prime-factorization exponent GCD -/

private theorem eq_replicate_of_isCorrespondingSeq_of_g_eq {m n : ℕ} {A : List ℕ}
    (hA : IsCorrespondingSeq m n A) (hg : g m n = n) :
    A = List.replicate A.length n := by
  refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ ?_⟩
  have hb := hA.bounds_of_mem hx
  omega

/-- For $m \ge 2$ and $n \in \mathbb{N}$, $T'_m(n) = 1$ if and only if $g_m(n) = n$. -/
theorem minDistinctSeqLength_eq_one_iff {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    minDistinctSeqLength m n = 1 ↔ g m n = n := by
  constructor
  · intro h1
    obtain ⟨A, hA, hlen⟩ := exists_isCorrespondingSeq_distinctSeqLength_eq hm n
    rw [h1, distinctSeqLength_eq, Finset.card_eq_one] at hlen
    obtain ⟨a, ha⟩ := hlen
    have hn_mem : n ∈ A.toFinset := List.mem_toFinset.mpr hA.head_mem
    have hg_mem : g m n ∈ A.toFinset := List.mem_toFinset.mpr hA.getLast_mem
    rw [ha, Finset.mem_singleton] at hn_mem hg_mem
    exact hg_mem.trans hn_mem.symm
  · intro hg
    apply le_antisymm _ (one_le_minDistinctSeqLength hm n)
    obtain ⟨A, hA⟩ := exists_isCorrespondingSeq hm n
    have hfin : A.toFinset = {n} := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hA.head_mem⟩
      have hb := hA.bounds_of_mem hx
      omega
    calc
      minDistinctSeqLength m n ≤ distinctSeqLength A :=
        minDistinctSeqLength_le_of_isCorrespondingSeq hA
      _ = 1 := by rw [distinctSeqLength_eq, hfin, Finset.card_singleton]

/-- For every $m \ge 2$, $T'_m(0) = 1$. -/
theorem minDistinctSeqLength_zero_right {m : ℕ} (hm : 2 ≤ m) :
    minDistinctSeqLength m 0 = 1 :=
  (minDistinctSeqLength_eq_one_iff hm 0).mpr (g_zero hm)

/-- For every $m \ge 2$, $T'_m(1) = 1$. -/
theorem minDistinctSeqLength_one_right {m : ℕ} (hm : 2 ≤ m) :
    minDistinctSeqLength m 1 = 1 :=
  (minDistinctSeqLength_eq_one_iff hm 1).mpr (g_one hm)

/-- Greatest common divisor $d = \gcd(e_1, \dots, e_s)$ of the exponents in the prime factorization
$n = \prod_{i=1}^s p_i^{e_i}$ of $n$ (equal to $0$ when $n \in \{0, 1\}$, since the set of prime
divisors is empty). -/
def exponentGcd (n : ℕ) : ℕ :=
  n.primeFactors.gcd n.factorization

/-- Definitional unfolding of `exponentGcd`. -/
theorem exponentGcd_def (n : ℕ) : exponentGcd n = n.primeFactors.gcd n.factorization := by rfl

/-- At $n = 0$, the prime-factorization exponent GCD is $0$. -/
@[simp]
theorem exponentGcd_zero : exponentGcd 0 = 0 := by
  simp [exponentGcd]

/-- At $n = 1$, the prime-factorization exponent GCD is $0$. -/
@[simp]
theorem exponentGcd_one : exponentGcd 1 = 0 := by
  simp [exponentGcd]

/-- For a prime $p$ and positive exponent $e \ge 1$, the exponent GCD of $p^e$ is $e$. -/
theorem exponentGcd_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    exponentGcd (p ^ e) = e := by
  rw [exponentGcd_def, Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.gcd_singleton,
    hp.factorization_pow, Finsupp.single_eq_same, normalize_eq]

/-- For a finite product $n = \prod_{i \in S} p_i^{e_i}$ of powers of pairwise distinct primes with
positive exponents $e_i \ge 1$, `exponentGcd` equals $\gcd_{i \in S} e_i$. -/
theorem exponentGcd_prod_prime_pow {ι : Type*} (S : Finset ι) (p e : ι → ℕ)
    (hp : ∀ i ∈ S, (p i).Prime)
    (hdist : (S : Set ι).Pairwise fun i j ↦ p i ≠ p j)
    (he : ∀ i ∈ S, 1 ≤ e i) :
    exponentGcd (∏ i ∈ S, p i ^ e i) = S.gcd e := by
  let n := ∏ i ∈ S, p i ^ e i
  have hfac_ne : ∀ i ∈ S, p i ^ e i ≠ 0 := fun i hi ↦ pow_ne_zero (e i) (hp i hi).ne_zero
  have hn_ne : n ≠ 0 := Finset.prod_ne_zero_iff.mpr hfac_ne
  have hval : ∀ i ∈ S, n.factorization (p i) = e i := by
    classical
    intro i hi
    have hfact_eq : n.factorization = ∑ j ∈ S, (p j ^ e j).factorization :=
      Nat.factorization_prod hfac_ne
    have hsum_apply : ∀ T : Finset ι,
        (∑ j ∈ T, (p j ^ e j).factorization) (p i) =
          ∑ j ∈ T, (p j ^ e j).factorization (p i) := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hfact_eq, hsum_apply S]
    have hsum : ∑ j ∈ S, (p j ^ e j).factorization (p i) =
        ∑ j ∈ S, if j = i then e i else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(hp j hj).factorization_pow]
      by_cases hji : j = i
      · subst hji
        simp
      · have hp_ne : p j ≠ p i := hdist hj hi hji
        rw [ite_eq_right hji, Finsupp.single_eq_of_ne hp_ne.symm]
    rw [hsum, Finset.sum_ite_eq' S i, ite_eq_left hi]
  have hpf : n.primeFactors = S.image p := by
    ext q
    rw [Nat.mem_primeFactors_of_ne_zero hn_ne, Finset.mem_image]
    constructor
    · rintro ⟨hq, hdvd⟩
      have hex : ∀ T : Finset ι, q ∣ ∏ i ∈ T, p i ^ e i → ∃ i ∈ T, q ∣ p i ^ e i := by
        classical
        intro T
        induction T using Finset.induction with
        | empty => intro h1; exact absurd h1 hq.not_dvd_one
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          intro hmul
          rcases hq.dvd_mul.mp hmul with hqa | hqs
          · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
          · obtain ⟨i, hi, hqi⟩ := ih hqs
            exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
      obtain ⟨i, hi, hqi⟩ := hex S hdvd
      have hqp : q = p i := (Nat.prime_dvd_prime_iff_eq hq (hp i hi)).mp (hq.dvd_of_dvd_pow hqi)
      exact ⟨i, hi, hqp.symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨hp i hi, dvd_trans ?_ (Finset.dvd_prod_of_mem (fun j ↦ p j ^ e j) hi)⟩
      exact dvd_pow_self (p i) (by have := he i hi; omega)
  change n.primeFactors.gcd n.factorization = S.gcd e
  rw [hpf, Finset.gcd_image]
  exact Finset.gcd_congr rfl fun i hi ↦ hval i hi

/-- Scaling property of `exponentGcd` under positive powers: $\mathrm{exponentGcd}(n^k) =
k \cdot \mathrm{exponentGcd}(n)$ for $k \ge 1$. -/
theorem exponentGcd_pow {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    exponentGcd (n ^ k) = k * exponentGcd n := by
  rw [exponentGcd_def, exponentGcd_def, Nat.primeFactors_pow n (by omega)]
  have hcongr : (n.primeFactors.gcd fun p ↦ (n ^ k).factorization p) =
      n.primeFactors.gcd fun p ↦ k * n.factorization p := by
    refine Finset.gcd_congr rfl fun p _ ↦ ?_
    simp [Nat.factorization_pow]
  rw [hcongr, Finset.gcd_mul_left, normalize_eq]

private theorem exponentGcd_dvd_factorization (n p : ℕ) :
    exponentGcd n ∣ n.factorization p := by
  by_cases hp : p ∈ n.primeFactors
  · exact Finset.gcd_dvd hp
  · have hnot : p ∉ n.factorization.support := by rwa [Nat.support_factorization]
    rw [Finsupp.notMem_support_iff.mp hnot]
    exact dvd_zero _

/-- For $d \ge 1$ and $n \in \mathbb{N}$, $d$ divides `exponentGcd n` if and only if $n$ is a
$d$-th power. -/
theorem dvd_exponentGcd_iff_exists_eq_pow {n d : ℕ} (hd : 1 ≤ d) :
    d ∣ exponentGcd n ↔ ∃ k : ℕ, n = k ^ d := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [exponentGcd_zero, dvd_zero, true_iff]
    exact ⟨0, (zero_pow (by omega)).symm⟩
  constructor
  · intro hdvd
    refine ⟨Nat.floorRoot d n, ?_⟩
    have hk_ne : Nat.floorRoot d n ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by omega, hn0⟩
    apply Nat.factorization_inj hn0 (pow_ne_zero d hk_ne)
    ext p
    rw [Nat.factorization_pow, Nat.factorization_floorRoot, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.floorDiv_apply, smul_eq_mul]
    exact (Nat.mul_div_cancel' (dvd_trans hdvd (exponentGcd_dvd_factorization n p))).symm
  · rintro ⟨k, rfl⟩
    have hk0 : k ≠ 0 := fun h ↦ hn0 (by simp [h, zero_pow (by omega : d ≠ 0)])
    rw [exponentGcd_def]
    refine Finset.dvd_gcd fun p _ ↦ ?_
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right d (k.factorization p)

/-- Fixed-point characterization in terms of `exponentGcd`: for $m \ge 2$ and $n \in \mathbb{N}$,
$g_m(n) = n$ if and only if $\gcd(\mathrm{exponentGcd}(n), m) > 1$. -/
theorem g_eq_self_iff_one_lt_gcd_exponentGcd {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    g m n = n ↔ 1 < Nat.gcd (exponentGcd n) m := by
  rw [g_eq_self_iff hm n]
  constructor
  · rintro ⟨k, d, rfl, hgcd⟩
    rcases eq_or_ne d 0 with rfl | hd0
    · simp only [pow_zero, exponentGcd_one, Nat.gcd_zero_left]
      omega
    · have hd_dvd : d ∣ exponentGcd (k ^ d) :=
        (dvd_exponentGcd_iff_exists_eq_pow (Nat.pos_of_ne_zero hd0)).mpr ⟨k, rfl⟩
      have hgcd_dvd : Nat.gcd d m ∣ Nat.gcd (exponentGcd (k ^ d)) m :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left d m) hd_dvd) (Nat.gcd_dvd_right d m)
      have hpos : 0 < Nat.gcd (exponentGcd (k ^ d)) m := Nat.gcd_pos_of_pos_right _ (by omega)
      exact lt_of_lt_of_le hgcd (Nat.le_of_dvd hpos hgcd_dvd)
  · intro hgcd
    let g₀ := Nat.gcd (exponentGcd n) m
    have hg₀_gt : 1 < g₀ := hgcd
    obtain ⟨k, hk⟩ :=
      (dvd_exponentGcd_iff_exists_eq_pow (by omega : 1 ≤ g₀)).mp
        (Nat.gcd_dvd_left (exponentGcd n) m)
    exact ⟨k, g₀, hk, by rwa [Nat.gcd_eq_left (Nat.gcd_dvd_right (exponentGcd n) m)]⟩

private theorem exists_pow_eq_pow_iff_div_gcd_dvd {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (n : ℕ) :
    (∃ R : ℕ, n ^ r = R ^ m) ↔ m / Nat.gcd (exponentGcd n) m ∣ r := by
  have hpow_iff : (∃ R : ℕ, n ^ r = R ^ m) ↔ m ∣ r * exponentGcd n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [zero_pow (by omega : r ≠ 0), exponentGcd_zero, mul_zero, dvd_zero, iff_true]
      exact ⟨0, (zero_pow (by omega)).symm⟩
    · constructor
      · rintro ⟨R, hR⟩
        have hmul_eq : r * exponentGcd n =
            n.primeFactors.gcd fun p ↦ r * n.factorization p := by
          rw [Finset.gcd_mul_left, normalize_eq, exponentGcd_def]
        rw [hmul_eq]
        refine Finset.dvd_gcd fun p _ ↦ ?_
        have hfp : (n ^ r).factorization p = (R ^ m).factorization p :=
          congrArg (fun x : ℕ ↦ x.factorization p) hR
        rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.coe_smul, Finsupp.coe_smul,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hfp
        exact ⟨R.factorization p, hfp⟩
      · intro hdvd
        have hnr_ne : n ^ r ≠ 0 := pow_ne_zero r hn0
        refine ⟨Nat.floorRoot m (n ^ r), ?_⟩
        have hR_ne : Nat.floorRoot m (n ^ r) ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by omega, hnr_ne⟩
        apply Nat.factorization_inj hnr_ne (pow_ne_zero m hR_ne)
        ext p
        have hmp : m ∣ (n ^ r).factorization p := by
          rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact dvd_trans hdvd (mul_dvd_mul_left r (exponentGcd_dvd_factorization n p))
        conv_rhs =>
          rw [Nat.factorization_pow, Nat.factorization_floorRoot, Finsupp.coe_smul,
            Pi.smul_apply, Finsupp.floorDiv_apply, smul_eq_mul]
        exact (Nat.mul_div_cancel' hmp).symm
  rw [hpow_iff]
  let g₀ := Nat.gcd (exponentGcd n) m
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_right _ hm
  have hm_eq : m / g₀ * g₀ = m := Nat.div_mul_cancel (Nat.gcd_dvd_right (exponentGcd n) m)
  have hd_eq : exponentGcd n / g₀ * g₀ = exponentGcd n :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left (exponentGcd n) m)
  have hcop : Nat.Coprime (m / g₀) (exponentGcd n / g₀) :=
    (Nat.coprime_div_gcd_div_gcd hg₀_pos).symm
  constructor
  · intro hm_dvd
    have hmul_dvd : m / g₀ * g₀ ∣ r * (exponentGcd n / g₀) * g₀ := by
      rw [hm_eq, mul_assoc, hd_eq]
      exact hm_dvd
    exact hcop.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_right hg₀_pos.ne').mp hmul_dvd)
  · intro hdiv_dvd
    rw [← hm_eq, ← hd_eq, ← mul_assoc]
    exact mul_dvd_mul_right (dvd_mul_of_dvd_left hdiv_dvd _) g₀

private theorem isCorrespondingSeq_replicate_of_g_eq_self {m n r : ℕ}
    (hg : g m n = n) (hr_pos : 1 ≤ r) (hr_lt : r < m)
    (hpow : ∃ R : ℕ, n ^ r = R ^ m) :
    IsCorrespondingSeq m n (List.replicate r n) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr_pos
  have hhead : (List.replicate (r' + 1) n).head? = some n := by simp [List.replicate_succ]
  have hlast : (List.replicate (r' + 1) n).getLast? = some (g m n) := by
    rw [hg, List.getLast?_eq_getLast_of_ne_nil (by simp)]
    exact congrArg some (List.getLast_replicate_succ ..)
  have hprod_seq : IsMProductSeq m (List.replicate (r' + 1) n) := by
    refine isMProductSeq_iff.mpr ⟨by simp, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_,
      fun w ↦ ?_⟩
    · simpa [List.prod_replicate] using hpow
    · have hle : (List.replicate (r' + 1) n).count w ≤ (List.replicate (r' + 1) n).length :=
        List.count_le_length
      rw [List.length_replicate] at hle
      omega
  exact isCorrespondingSeq_iff.mpr ⟨hprod_seq, hhead, hlast⟩

/-- Characterization of $T'_m(n) = 1$ and $T_m(n)$ via `exponentGcd`: for $m \ge 2$ and
$n \in \mathbb{N}$ with $d = \mathrm{exponentGcd}(n)$, we have
$T_m(n) = m / \gcd(d, m)$ and $T'_m(n) = 1$ if and only if $\gcd(d, m) > 1$. -/
theorem minSeqLength_eq_and_minDistinctSeqLength_eq_one_iff {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (minSeqLength m n = m / Nat.gcd (exponentGcd n) m ∧ minDistinctSeqLength m n = 1) ↔
      1 < Nat.gcd (exponentGcd n) m := by
  constructor
  · rintro ⟨hT, hT'⟩
    have hg : g m n = n := (minDistinctSeqLength_eq_one_iff hm n).mp hT'
    obtain ⟨A, hA, hlen⟩ := exists_isCorrespondingSeq_seqLength_eq hm n
    have hrep : A = List.replicate A.length n := eq_replicate_of_isCorrespondingSeq_of_g_eq hA hg
    have hlt_m : A.length < m := by
      have hc := hA.isMProductSeq.count_lt n
      rwa [hrep, List.count_replicate_self] at hc
    rw [seqLength_eq, hT] at hlen
    have hdiv_lt : m / Nat.gcd (exponentGcd n) m < m := hlen ▸ hlt_m
    have hgcd_pos : 0 < Nat.gcd (exponentGcd n) m := Nat.gcd_pos_of_pos_right _ (by omega)
    by_contra hle
    have hgcd_eq : Nat.gcd (exponentGcd n) m = 1 := by omega
    rw [hgcd_eq, Nat.div_one] at hdiv_lt
    exact lt_irrefl m hdiv_lt
  · intro hgcd
    have hg : g m n = n := (g_eq_self_iff_one_lt_gcd_exponentGcd hm n).mpr hgcd
    have hT' : minDistinctSeqLength m n = 1 := (minDistinctSeqLength_eq_one_iff hm n).mpr hg
    refine ⟨?_, hT'⟩
    let r₀ := m / Nat.gcd (exponentGcd n) m
    have hr₀_pos : 1 ≤ r₀ :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ m)) (by omega)
    have hr₀_lt : r₀ < m := Nat.div_lt_self (by omega) hgcd
    apply le_antisymm
    · have hpow : ∃ R : ℕ, n ^ r₀ = R ^ m :=
        (exists_pow_eq_pow_iff_div_gcd_dvd (by omega) hr₀_pos n).mpr dvd_rfl
      have hcorr := isCorrespondingSeq_replicate_of_g_eq_self hg hr₀_pos hr₀_lt hpow
      simpa [r₀] using minSeqLength_le_of_isCorrespondingSeq hcorr
    · rw [le_minSeqLength_iff hm]
      intro A hA
      have hrep : A = List.replicate A.length n := eq_replicate_of_isCorrespondingSeq_of_g_eq hA hg
      have hlen_pos : 1 ≤ A.length := List.length_pos_of_ne_nil hA.isMProductSeq.ne_nil
      have hpow : ∃ R : ℕ, n ^ A.length = R ^ m := by
        obtain ⟨R, hR⟩ := hA.isMProductSeq.exists_prod_eq_pow
        have hprod_eq : A.prod = n ^ A.length := by
          conv_lhs => rw [hrep]
          exact List.prod_replicate A.length n
        exact ⟨R, hprod_eq ▸ hR⟩
      have hdvd : r₀ ∣ A.length :=
        (exists_pow_eq_pow_iff_div_gcd_dvd (by omega) hlen_pos n).mp hpow
      rw [seqLength_eq]
      exact Nat.le_of_dvd hlen_pos hdvd

/-- For every $m \ge 2$, $T_m(0) = 1$. -/
theorem minSeqLength_zero_right {m : ℕ} (hm : 2 ≤ m) : minSeqLength m 0 = 1 := by
  have hgcd : 1 < Nat.gcd (exponentGcd 0) m := by
    rw [exponentGcd_zero, Nat.gcd_zero_left]; exact hm
  have h := (minSeqLength_eq_and_minDistinctSeqLength_eq_one_iff hm 0).mpr hgcd
  rw [exponentGcd_zero, Nat.gcd_zero_left, Nat.div_self (by omega)] at h
  exact h.1

/-- For every $m \ge 2$, $T_m(1) = 1$. -/
theorem minSeqLength_one_right {m : ℕ} (hm : 2 ≤ m) : minSeqLength m 1 = 1 := by
  have hgcd : 1 < Nat.gcd (exponentGcd 1) m := by
    rw [exponentGcd_one, Nat.gcd_zero_left]; exact hm
  have h := (minSeqLength_eq_and_minDistinctSeqLength_eq_one_iff hm 1).mpr hgcd
  rw [exponentGcd_one, Nat.gcd_zero_left, Nat.div_self (by omega)] at h
  exact h.1

/-- Exact characterization of all $n$ satisfying $T'_m(n) = 1$ and $T_m(n) = r$ when $m \ge 2$,
$r \mid m$, and $r < m$: these are precisely the integers with
$\gcd(\mathrm{exponentGcd}(n), m) = m / r$. -/
theorem minDistinctSeqLength_eq_one_and_minSeqLength_eq_iff {m r : ℕ}
    (hm : 2 ≤ m) (hr : r ∣ m) (hlt : r < m) (n : ℕ) :
    (minDistinctSeqLength m n = 1 ∧ minSeqLength m n = r) ↔
      Nat.gcd (exponentGcd n) m = m / r := by
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr (by omega)
  have hrm : r * (m / r) = m := Nat.mul_div_cancel' hr
  have hdiv_gt_one : 1 < m / r := by
    by_contra hle
    have : r * (m / r) ≤ r * 1 := Nat.mul_le_mul_left r (by omega)
    omega
  constructor
  · rintro ⟨hT', hT⟩
    have hg : g m n = n := (minDistinctSeqLength_eq_one_iff hm n).mp hT'
    have hgcd_gt : 1 < Nat.gcd (exponentGcd n) m :=
      (g_eq_self_iff_one_lt_gcd_exponentGcd hm n).mp hg
    have hT_eq : minSeqLength m n = m / Nat.gcd (exponentGcd n) m :=
      ((minSeqLength_eq_and_minDistinctSeqLength_eq_one_iff hm n).mpr hgcd_gt).1
    have hdiv_eq : m / Nat.gcd (exponentGcd n) m = r := hT_eq.symm.trans hT
    have hmul_gcd : r * Nat.gcd (exponentGcd n) m = r * (m / r) := by
      calc
        r * Nat.gcd (exponentGcd n) m =
            (m / Nat.gcd (exponentGcd n) m) * Nat.gcd (exponentGcd n) m := by rw [hdiv_eq]
        _ = m := Nat.div_mul_cancel (Nat.gcd_dvd_right (exponentGcd n) m)
        _ = r * (m / r) := hrm.symm
    exact Nat.eq_of_mul_eq_mul_left hr_pos hmul_gcd
  · intro hgcd_eq
    have hgcd_gt : 1 < Nat.gcd (exponentGcd n) m := hgcd_eq ▸ hdiv_gt_one
    obtain ⟨hT, hT'⟩ := (minSeqLength_eq_and_minDistinctSeqLength_eq_one_iff hm n).mpr hgcd_gt
    refine ⟨hT', ?_⟩
    rw [hT, hgcd_eq, Nat.div_div_self hr (by omega)]

/-- For $m \ge 2$ and every proper divisor $r \mid m$ with $r < m$, there exist infinitely many
$n \in \mathbb{N}$ such that $T'_m(n) = 1$ and $T_m(n) = r$. -/
theorem infinite_minDistinctSeqLength_eq_one_and_minSeqLength_eq {m r : ℕ}
    (hm : 2 ≤ m) (hr : r ∣ m) (hlt : r < m) :
    {n : ℕ | minDistinctSeqLength m n = 1 ∧ minSeqLength m n = r}.Infinite := by
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr (by omega)
  let d₀ := m / r
  have hd₀_dvd : d₀ ∣ m := ⟨r, (Nat.mul_div_cancel' hr).symm.trans (mul_comm r d₀)⟩
  have hd₀_pos : 1 ≤ d₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hr) hr_pos
  intro hfin
  let N := hfin.toFinset.sup id
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have hmem : p ^ d₀ ∈ {n : ℕ | minDistinctSeqLength m n = 1 ∧ minSeqLength m n = r} := by
    rw [Set.mem_ofPred_eq, minDistinctSeqLength_eq_one_and_minSeqLength_eq_iff hm hr hlt]
    rw [exponentGcd_prime_pow hp hd₀_pos, Nat.gcd_eq_left hd₀_dvd]
  have hle_N : p ^ d₀ ≤ N := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
  have hgt_N : N + 1 ≤ p ^ d₀ :=
    le_trans hpN (by simpa using Nat.pow_le_pow_right hp.pos hd₀_pos)
  omega

/-- For $m \ge 2$ and $r \in \mathbb{N}$, there exists $n \in \mathbb{N}$ satisfying $T'_m(n) = 1$
and $T_m(n) = r$ if and only if $r \mid m$ and $r < m$. -/
theorem exists_minDistinctSeqLength_eq_one_and_minSeqLength_eq_iff {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    (∃ n : ℕ, minDistinctSeqLength m n = 1 ∧ minSeqLength m n = r) ↔ r ∣ m ∧ r < m := by
  constructor
  · rintro ⟨n, hT', hT⟩
    have hg : g m n = n := (minDistinctSeqLength_eq_one_iff hm n).mp hT'
    have hgcd_gt : 1 < Nat.gcd (exponentGcd n) m :=
      (g_eq_self_iff_one_lt_gcd_exponentGcd hm n).mp hg
    have hT_eq : minSeqLength m n = m / Nat.gcd (exponentGcd n) m :=
      ((minSeqLength_eq_and_minDistinctSeqLength_eq_one_iff hm n).mpr hgcd_gt).1
    subst r
    rw [hT_eq]
    refine ⟨⟨Nat.gcd (exponentGcd n) m,
      (Nat.div_mul_cancel (Nat.gcd_dvd_right (exponentGcd n) m)).symm⟩,
      Nat.div_lt_self (by omega) hgcd_gt⟩
  · rintro ⟨hr, hlt⟩
    exact (infinite_minDistinctSeqLength_eq_one_and_minSeqLength_eq hm hr hlt).nonempty

/-- Every $m$-th power $x^m$ ($m \ge 2$) has minimal corresponding-sequence length
$T_m(x^m) = 1$. -/
theorem minSeqLength_pow_self {m : ℕ} (hm : 2 ≤ m) (x : ℕ) :
    minSeqLength m (x ^ m) = 1 := by
  have hgcd_eq : Nat.gcd (exponentGcd (x ^ m)) m = m := by
    rw [exponentGcd_pow (by omega : 1 ≤ m) x]
    exact Nat.gcd_eq_right (dvd_mul_right m (exponentGcd x))
  have hgcd : 1 < Nat.gcd (exponentGcd (x ^ m)) m := by omega
  have h := (minSeqLength_eq_and_minDistinctSeqLength_eq_one_iff hm (x ^ m)).mpr hgcd
  rw [hgcd_eq, Nat.div_self (by omega)] at h
  exact h.1

/-- For even $m \ge 4$ and any non-square $x \in \mathbb{N}$, the $(m / 2)$-th power $x^{m / 2}$
satisfies $T_m(x^{m / 2}) = 2$ and $T'_m(x^{m / 2}) = 1$. -/
theorem minSeqLength_pow_half_of_even {m x : ℕ} (hm : 4 ≤ m) (h2 : 2 ∣ m)
    (hx : ¬ ∃ y : ℕ, x = y ^ 2) :
    minSeqLength m (x ^ (m / 2)) = 2 ∧ minDistinctSeqLength m (x ^ (m / 2)) = 1 := by
  have hnot_dvd : ¬ 2 ∣ exponentGcd x := fun hd ↦
    hx ((dvd_exponentGcd_iff_exists_eq_pow (by decide : 1 ≤ 2)).mp hd)
  have hcop : Nat.Coprime (exponentGcd x) 2 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot_dvd |>.symm
  let q := m / 2
  have hq_pos : 1 ≤ q := by omega
  have hm_eq : q * 2 = m := Nat.div_mul_cancel h2
  have hgcd : Nat.gcd (exponentGcd (x ^ q)) m = q := by
    calc
      Nat.gcd (exponentGcd (x ^ q)) m = Nat.gcd (q * exponentGcd x) (q * 2) := by
        rw [exponentGcd_pow hq_pos x, hm_eq]
      _ = q * Nat.gcd (exponentGcd x) 2 := Nat.gcd_mul_left q (exponentGcd x) 2
      _ = q := by rw [hcop.gcd_eq_one, mul_one]
  have hpair :=
    (minDistinctSeqLength_eq_one_and_minSeqLength_eq_iff (by omega : 2 ≤ m) h2 (by omega)
      (x ^ q)).mpr hgcd
  exact ⟨hpair.2, hpair.1⟩

/-- Complete characterization of $T_m(x^{m / 2}) = 2$ for even $m \ge 4$: for every $x \in
\mathbb{N}$, $T_m(x^{m / 2}) = 2$ holds if and only if $x$ is not a square. -/
theorem minSeqLength_pow_half_eq_two_iff {m : ℕ} (hm : 4 ≤ m) (h2 : 2 ∣ m) (x : ℕ) :
    minSeqLength m (x ^ (m / 2)) = 2 ↔ ¬ ∃ y : ℕ, x = y ^ 2 := by
  refine ⟨fun hlen ↦ ?_, fun hx ↦ (minSeqLength_pow_half_of_even hm h2 hx).1⟩
  rintro ⟨y, rfl⟩
  have hpow : (y ^ 2) ^ (m / 2) = y ^ m := by
    rw [← pow_mul, Nat.mul_div_cancel' h2]
  have h1 : minSeqLength m (y ^ m) = 1 := minSeqLength_pow_self (by omega : 2 ≤ m) y
  rw [hpow, h1] at hlen
  omega

/-- Counterexample to the unrestricted equality $T_m(x^{m / 2}) = 2$ for even $m \ge 4$ and
$x \ge 2$, witnessed at $m = 4$ and $x = 4$, where $4^{4 / 2} = 2^4$ has $T_4(4^{4 / 2}) = 1$. -/
theorem not_forall_minSeqLength_pow_half_eq_two :
    ¬ ∀ m ≥ 4, 2 ∣ m → ∀ x ≥ 2, minSeqLength m (x ^ (m / 2)) = 2 := by
  intro hall
  have h4 := hall 4 (by decide) (by decide) 4 (by decide)
  have heq : (4 : ℕ) ^ (4 / 2) = 2 ^ 4 := by decide
  rw [heq, minSeqLength_pow_self (by decide : 2 ≤ 4) 2] at h4
  omega

/-! ### Concrete length-two values and infinite exponent families -/

private theorem minDistinctSeqLength_eq_two_of_isCorrespondingSeq {m n : ℕ} {A : List ℕ}
    (hm : 2 ≤ m) (hcorr : IsCorrespondingSeq m n A) (hcard : distinctSeqLength A = 2)
    (hne : g m n ≠ n) :
    minDistinctSeqLength m n = 2 := by
  have hle : minDistinctSeqLength m n ≤ 2 :=
    hcard ▸ minDistinctSeqLength_le_of_isCorrespondingSeq hcorr
  have hge : 1 ≤ minDistinctSeqLength m n := one_le_minDistinctSeqLength hm n
  have hne1 : minDistinctSeqLength m n ≠ 1 :=
    mt (minDistinctSeqLength_eq_one_iff hm n).mp hne
  omega

private theorem minSeqLength_and_minDistinctSeqLength_eq_two_of_pair {m n a b : ℕ}
    (hm : 2 ≤ m) (hcorr : IsCorrespondingSeq m n [a, b]) (hne : g m n ≠ n) :
    minSeqLength m n = 2 ∧ minDistinctSeqLength m n = 2 := by
  have hle_seq : minSeqLength m n ≤ 2 :=
    minSeqLength_le_of_isCorrespondingSeq hcorr
  have hle_dist : minDistinctSeqLength m n ≤ minSeqLength m n :=
    minDistinctSeqLength_le_minSeqLength hm n
  have hge_dist : 1 ≤ minDistinctSeqLength m n := one_le_minDistinctSeqLength hm n
  have hne1 : minDistinctSeqLength m n ≠ 1 :=
    mt (minDistinctSeqLength_eq_one_iff hm n).mp hne
  omega

/-- Exact value $T'_5(18) = 2$, witnessed by the corresponding sequence $18^{\{2\}}, 24$. -/
theorem minDistinctSeqLength_five_eighteen : minDistinctSeqLength 5 18 = 2 :=
  minDistinctSeqLength_eq_two_of_isCorrespondingSeq (by decide) isCorrespondingSeq_five_eighteen
    (by decide) (by rw [g_eighteen_of_five_dvd (by decide) (by decide)]; decide)

/-- Exact value $T'_{11}(48) = 2$, witnessed by the corresponding sequence
$48^{\{2\}}, 54^{\{3\}}$. -/
theorem minDistinctSeqLength_eleven_fortyEight : minDistinctSeqLength 11 48 = 2 :=
  minDistinctSeqLength_eq_two_of_isCorrespondingSeq (by decide)
    isCorrespondingSeq_eleven_fortyEight (by decide)
    (by rw [g_fortyEight_of_eleven_dvd (by decide) (by decide)]; decide)

/-- Exact value $T_3(2) = 2$, witnessed by the corresponding sequence $2, 4$. -/
theorem minSeqLength_three_two : minSeqLength 3 2 = 2 :=
  (minSeqLength_and_minDistinctSeqLength_eq_two_of_pair (by decide) isCorrespondingSeq_three_two
    (by rw [g_two_of_gt_two (by decide)]; decide)).1

/-- Exact value $T'_3(2) = 2$, witnessed by the corresponding sequence $2, 4$. -/
theorem minDistinctSeqLength_three_two : minDistinctSeqLength 3 2 = 2 :=
  (minSeqLength_and_minDistinctSeqLength_eq_two_of_pair (by decide) isCorrespondingSeq_three_two
    (by rw [g_two_of_gt_two (by decide)]; decide)).2

/-- Exact value $T_5(4) = 2$, witnessed by the corresponding sequence $4, 8$. -/
theorem minSeqLength_five_four : minSeqLength 5 4 = 2 :=
  (minSeqLength_and_minDistinctSeqLength_eq_two_of_pair (by decide) isCorrespondingSeq_five_four
    (by rw [g_four_of_odd_gt_three (by decide) (by decide)]; decide)).1

/-- Exact value $T'_5(4) = 2$, witnessed by the corresponding sequence $4, 8$. -/
theorem minDistinctSeqLength_five_four : minDistinctSeqLength 5 4 = 2 :=
  (minSeqLength_and_minDistinctSeqLength_eq_two_of_pair (by decide) isCorrespondingSeq_five_four
    (by rw [g_four_of_odd_gt_three (by decide) (by decide)]; decide)).2

/-- Exact value $T_3(12) = 2$, witnessed by the corresponding sequence $12, 18$. -/
theorem minSeqLength_three_twelve : minSeqLength 3 12 = 2 :=
  (minSeqLength_and_minDistinctSeqLength_eq_two_of_pair (by decide) isCorrespondingSeq_three_twelve
    (by rw [g_twelve_of_ne (by decide) (by decide) (by decide) (by decide)]; decide)).1

/-- Exact value $T'_3(12) = 2$, witnessed by the corresponding sequence $12, 18$. -/
theorem minDistinctSeqLength_three_twelve : minDistinctSeqLength 3 12 = 2 :=
  (minSeqLength_and_minDistinctSeqLength_eq_two_of_pair (by decide) isCorrespondingSeq_three_twelve
    (by rw [g_twelve_of_ne (by decide) (by decide) (by decide) (by decide)]; decide)).2

/-- Summary of concrete length-two evaluations: $T'_5(18) = 2$, $T'_{11}(48) = 2$,
$T_3(2) = T'_3(2) = 2$, $T_5(4) = T'_5(4) = 2$, and $T_3(12) = T'_3(12) = 2$. -/
theorem minSeqLength_and_minDistinctSeqLength_examples :
    minDistinctSeqLength 5 18 = 2 ∧
      minDistinctSeqLength 11 48 = 2 ∧
      (minSeqLength 3 2 = 2 ∧ minDistinctSeqLength 3 2 = 2) ∧
      (minSeqLength 5 4 = 2 ∧ minDistinctSeqLength 5 4 = 2) ∧
      (minSeqLength 3 12 = 2 ∧ minDistinctSeqLength 3 12 = 2) :=
  ⟨minDistinctSeqLength_five_eighteen,
    minDistinctSeqLength_eleven_fortyEight,
    ⟨minSeqLength_three_two, minDistinctSeqLength_three_two⟩,
    ⟨minSeqLength_five_four, minDistinctSeqLength_five_four⟩,
    ⟨minSeqLength_three_twelve, minDistinctSeqLength_three_twelve⟩⟩

/-- Persistence of $T' = 2$ under exponent multiples: for $m \ge 2$ and $k \ge 1$, if
$g_m(n) = g_{k m}(n) \ne n$ and $T'_m(n) = 2$, then $T'_{k m}(n) = 2$. -/
theorem minDistinctSeqLength_mul_eq_two {m n k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hg : g m n = g (k * m) n) (hne : g (k * m) n ≠ n)
    (hT : minDistinctSeqLength m n = 2) :
    minDistinctSeqLength (k * m) n = 2 := by
  have hkm : 2 ≤ k * m := le_trans (by omega : 2 ≤ 1 * m) (Nat.mul_le_mul_right m hk)
  have hle : minDistinctSeqLength (k * m) n ≤ 2 :=
    hT ▸ minDistinctSeqLength_le_of_dvd_of_g_eq hm hkm (dvd_mul_left m k) hg
  have hge : 1 ≤ minDistinctSeqLength (k * m) n := one_le_minDistinctSeqLength hkm n
  have hne1 : minDistinctSeqLength (k * m) n ≠ 1 :=
    mt (minDistinctSeqLength_eq_one_iff hkm n).mp hne
  omega

private theorem minDistinctSeqLength_mul_right_eq_two {m n k s : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hgm : g m n = s) (hgmk : g (m * k) n = s) (hsne : s ≠ n)
    (hT : minDistinctSeqLength m n = 2) :
    minDistinctSeqLength (m * k) n = 2 := by
  rw [mul_comm]
  exact minDistinctSeqLength_mul_eq_two hm hk
    (hgm.trans ((mul_comm k m ▸ hgmk).symm)) (by rwa [mul_comm, hgmk]) hT

/-- For every $k \ge 1$, $T'_{5 k}(18) = 2$. -/
theorem minDistinctSeqLength_five_mul_eighteen {k : ℕ} (hk : 1 ≤ k) :
    minDistinctSeqLength (5 * k) 18 = 2 :=
  minDistinctSeqLength_mul_right_eq_two (by decide) hk
    (g_eighteen_of_five_dvd (by decide) (by decide))
    (g_eighteen_of_five_dvd (by omega) (dvd_mul_right 5 k))
    (by decide) minDistinctSeqLength_five_eighteen

/-- For every $k \ge 1$, $T'_{11 k}(48) = 2$. -/
theorem minDistinctSeqLength_eleven_mul_fortyEight {k : ℕ} (hk : 1 ≤ k) :
    minDistinctSeqLength (11 * k) 48 = 2 :=
  minDistinctSeqLength_mul_right_eq_two (by decide) hk
    (g_fortyEight_of_eleven_dvd (by decide) (by decide))
    (g_fortyEight_of_eleven_dvd (by omega) (dvd_mul_right 11 k))
    (by decide) minDistinctSeqLength_eleven_fortyEight

/-- For every $k \ge 1$, $T'_{3 k}(2) = 2$. -/
theorem minDistinctSeqLength_three_mul_two {k : ℕ} (hk : 1 ≤ k) :
    minDistinctSeqLength (3 * k) 2 = 2 :=
  minDistinctSeqLength_mul_right_eq_two (by decide) hk
    (g_two_of_gt_two (by decide)) (g_two_of_gt_two (by omega))
    (by decide) minDistinctSeqLength_three_two

/-- For every $k \ge 1$, $T'_{5 (2 k - 1)}(4) = 2$. -/
theorem minDistinctSeqLength_five_mul_odd_four {k : ℕ} (hk : 1 ≤ k) :
    minDistinctSeqLength (5 * (2 * k - 1)) 4 = 2 :=
  minDistinctSeqLength_mul_right_eq_two (by decide) (by omega)
    (g_four_of_odd_gt_three (by decide) (by decide))
    (g_four_of_odd_gt_three (by omega) (by omega))
    (by decide) minDistinctSeqLength_five_four

/-- For every $k \ge 1$, $T'_{3 k}(12) = 2$. -/
theorem minDistinctSeqLength_three_mul_twelve {k : ℕ} (hk : 1 ≤ k) :
    minDistinctSeqLength (3 * k) 12 = 2 :=
  minDistinctSeqLength_mul_right_eq_two (by decide) hk
    (g_twelve_of_ne (by decide) (by decide) (by decide) (by decide))
    (g_twelve_of_ne (by omega) (by omega) (by omega) (by omega))
    (by decide) minDistinctSeqLength_three_twelve

/-- Combined family of exponents attaining minimum distinct length $2$ for every $k \ge 1$:
$T'_{5 k}(18) = 2$, $T'_{11 k}(48) = 2$, $T'_{3 k}(2) = 2$, $T'_{5 (2 k - 1)}(4) = 2$, and
$T'_{3 k}(12) = 2$. -/
theorem minDistinctSeqLength_mul_examples {k : ℕ} (hk : 1 ≤ k) :
    minDistinctSeqLength (5 * k) 18 = 2 ∧
      minDistinctSeqLength (11 * k) 48 = 2 ∧
      minDistinctSeqLength (3 * k) 2 = 2 ∧
      minDistinctSeqLength (5 * (2 * k - 1)) 4 = 2 ∧
      minDistinctSeqLength (3 * k) 12 = 2 :=
  ⟨minDistinctSeqLength_five_mul_eighteen hk,
    minDistinctSeqLength_eleven_mul_fortyEight hk,
    minDistinctSeqLength_three_mul_two hk,
    minDistinctSeqLength_five_mul_odd_four hk,
    minDistinctSeqLength_three_mul_twelve hk⟩

/-! ### Finiteness conjecture for $T_m(n) = T'_m(n) = 2$ -/

/-- Adenwalla's finiteness conjecture (`arXiv:2504.19196v2`): for each integer $m \ge 2$, there
are only finitely many $n \in \mathbb{N}$ such that $T_m(n) = T'_m(n) = 2$. -/
def FiniteLengthTwoConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m → {n : ℕ | minSeqLength m n = 2 ∧ minDistinctSeqLength m n = 2}.Finite

/-- Definitional unfolding of `FiniteLengthTwoConjecture`. -/
theorem finiteLengthTwoConjecture_def :
    FiniteLengthTwoConjecture =
      (∀ m : ℕ, 2 ≤ m → {n : ℕ | minSeqLength m n = 2 ∧ minDistinctSeqLength m n = 2}.Finite) := by
  rfl

/-- Logical characterization of `FiniteLengthTwoConjecture`. -/
@[simp, grind =]
theorem finiteLengthTwoConjecture_iff :
    FiniteLengthTwoConjecture ↔
      ∀ m : ℕ, 2 ≤ m → {n : ℕ | minSeqLength m n = 2 ∧ minDistinctSeqLength m n = 2}.Finite := by
  rfl

/-- Dichotomy for $T_m(n) = 2$ when $m \ge 2$: $T_m(n) = 2$ holds if and only if either
$T_m(n) = T'_m(n) = 2$, or $m$ is even, $T'_m(n) = 1$, and
$\gcd(\mathrm{exponentGcd}(n), m) = m / 2$. -/
theorem minSeqLength_eq_two_iff {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    minSeqLength m n = 2 ↔
      (minSeqLength m n = 2 ∧ minDistinctSeqLength m n = 2) ∨
        (2 ∣ m ∧ minDistinctSeqLength m n = 1 ∧ Nat.gcd (exponentGcd n) m = m / 2) := by
  constructor
  · intro hT
    have hge : 1 ≤ minDistinctSeqLength m n := one_le_minDistinctSeqLength hm n
    have hle : minDistinctSeqLength m n ≤ 2 := hT ▸ minDistinctSeqLength_le_minSeqLength hm n
    rcases (by omega : minDistinctSeqLength m n = 2 ∨ minDistinctSeqLength m n = 1) with h2 | h1
    · exact Or.inl ⟨hT, h2⟩
    · obtain ⟨hdiv, hlt⟩ :=
        (exists_minDistinctSeqLength_eq_one_and_minSeqLength_eq_iff hm 2).mp ⟨n, h1, hT⟩
      have hgcd :=
        (minDistinctSeqLength_eq_one_and_minSeqLength_eq_iff hm hdiv hlt n).mp ⟨h1, hT⟩
      exact Or.inr ⟨hdiv, h1, hgcd⟩
  · rintro (⟨hT, -⟩ | ⟨hdiv, h1, hgcd⟩)
    · exact hT
    · have hg : g m n = n := (minDistinctSeqLength_eq_one_iff hm n).mp h1
      have hgcd_gt : 1 < Nat.gcd (exponentGcd n) m :=
        (g_eq_self_iff_one_lt_gcd_exponentGcd hm n).mp hg
      have hm_gt : 2 < m := by
        have hdiv_gt : 1 < m / 2 := hgcd ▸ hgcd_gt
        have hm_eq : 2 * (m / 2) = m := Nat.mul_div_cancel' hdiv
        omega
      exact ((minDistinctSeqLength_eq_one_and_minSeqLength_eq_iff hm hdiv hm_gt n).mpr hgcd).2

/-- Every $n \in \mathbb{N}$ satisfying $T_m(n) = 2$ and $T'_m(n) \ne 2$ ($m \ge 2$) occurs only
for even $m > 2$ and is an $(m / 2)$-th power. -/
theorem exists_eq_pow_div_two_of_minSeqLength_eq_two {m n : ℕ} (hm : 2 ≤ m)
    (hT : minSeqLength m n = 2) (hT' : minDistinctSeqLength m n ≠ 2) :
    2 ∣ m ∧ 2 < m ∧ ∃ k : ℕ, n = k ^ (m / 2) := by
  rcases (minSeqLength_eq_two_iff hm n).mp hT with ⟨-, h2⟩ | ⟨hdiv, h1, hgcd⟩
  · exact absurd h2 hT'
  · have hg : g m n = n := (minDistinctSeqLength_eq_one_iff hm n).mp h1
    have hgcd_gt : 1 < Nat.gcd (exponentGcd n) m :=
      (g_eq_self_iff_one_lt_gcd_exponentGcd hm n).mp hg
    have hdiv_gt : 1 < m / 2 := hgcd ▸ hgcd_gt
    have hm_gt : 2 < m := by
      have hm_eq : 2 * (m / 2) = m := Nat.mul_div_cancel' hdiv
      omega
    have hdvd_exp : m / 2 ∣ exponentGcd n := hgcd ▸ Nat.gcd_dvd_left (exponentGcd n) m
    obtain ⟨k, hk⟩ := (dvd_exponentGcd_iff_exists_eq_pow (by omega : 1 ≤ m / 2)).mp hdvd_exp
    exact ⟨hdiv, hm_gt, k, hk⟩

/-- For $m \ge 2$ and $n \in \mathbb{N}$, $T_m(n) = T'_m(n) = 2$ holds if and only if $T_m(n) = 2$
and $n$ is not an $(m / 2)$-th power for even $m > 2$. -/
theorem minSeqLength_and_minDistinctSeqLength_eq_two_iff {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (minSeqLength m n = 2 ∧ minDistinctSeqLength m n = 2) ↔
      (minSeqLength m n = 2 ∧ ¬ (2 ∣ m ∧ 2 < m ∧ ∃ k : ℕ, n = k ^ (m / 2))) := by
  constructor
  · rintro ⟨hT, hT'⟩
    refine ⟨hT, ?_⟩
    rintro ⟨hdiv, hm_gt, k, rfl⟩
    have hm_eq : 2 * (m / 2) = m := Nat.mul_div_cancel' hdiv
    have hdvd : m / 2 ∣ m := ⟨2, hm_eq.symm.trans (mul_comm 2 (m / 2))⟩
    have hgcd : 1 < Nat.gcd (m / 2) m := by
      rw [Nat.gcd_eq_left hdvd]
      omega
    have hg : g m (k ^ (m / 2)) = k ^ (m / 2) :=
      (g_eq_self_iff hm (k ^ (m / 2))).mpr ⟨k, m / 2, rfl, hgcd⟩
    have h1 : minDistinctSeqLength m (k ^ (m / 2)) = 1 :=
      (minDistinctSeqLength_eq_one_iff hm (k ^ (m / 2))).mpr hg
    omega
  · rintro ⟨hT, hnot⟩
    refine ⟨hT, ?_⟩
    by_contra hne2
    exact hnot (exists_eq_pow_div_two_of_minSeqLength_eq_two hm hT hne2)

/-- Equivalence of `FiniteLengthTwoConjecture` with the finiteness, for each $m \ge 2$, of all
$n \in \mathbb{N}$ satisfying $T_m(n) = 2$ that are not $(m / 2)$-th powers when $m > 2$ is
even. -/
theorem finiteLengthTwoConjecture_iff_not_pow :
    FiniteLengthTwoConjecture ↔
      ∀ m : ℕ, 2 ≤ m →
        {n : ℕ | minSeqLength m n = 2 ∧ ¬ (2 ∣ m ∧ 2 < m ∧ ∃ k : ℕ, n = k ^ (m / 2))}.Finite := by
  rw [finiteLengthTwoConjecture_iff]
  refine forall₂_congr fun m hm ↦ ?_
  have hset :
      {n : ℕ | minSeqLength m n = 2 ∧ minDistinctSeqLength m n = 2} =
        {n : ℕ | minSeqLength m n = 2 ∧ ¬ (2 ∣ m ∧ 2 < m ∧ ∃ k : ℕ, n = k ^ (m / 2))} := by
    ext n
    exact minSeqLength_and_minDistinctSeqLength_eq_two_iff hm n
  rw [hset]

end Papers.arxiv_2504_19196
