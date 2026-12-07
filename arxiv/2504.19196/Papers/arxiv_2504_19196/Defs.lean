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

public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Tactic

/-!
# Preliminaries and Foundational Properties of Generalized Graham Functions

This module formalizes the foundational definitions, sequence operations, and prime-valuation tools
for the generalized Graham function $g_m(n)$ studied by Sarosh Adenwalla (`arXiv:2504.19196v2`),
proved under standard Lean axioms.

For an exponent $m \ge 2$ and a non-negative integer $n \in \mathbb{N}$, an $m$-product sequence is
a non-empty non-decreasing sequence $a_1 \le a_2 \le \dots \le a_t$ of non-negative integers whose
product is an $m$-th power and in which no integer appears more than $m - 1$ times. The function
$g_m(n)$ is the smallest integer $s$ such that there exists an $m$-product sequence starting at $n$
and ending at $s$.

## Main declarations

- `Papers.arxiv_2504_19196.ExactPrimePowDvd`: exact prime-power divisibility $p^k \parallel T$.
- `Papers.arxiv_2504_19196.IsMProductSeq`: the $m$-product sequence predicate on `List ℕ`.
- `Papers.arxiv_2504_19196.buildSeq`: run-length sequence constructor
  $a_1^{\{r_1\}}, \dots, a_k^{\{r_k\}}$ together with the prime-valuation $m$-th power criterion
  `exists_prod_eq_pow_iff_forall_prime_dvd_sum` and `isMProductSeq_buildSeq_of_dvd`.
- `Papers.arxiv_2504_19196.g` and `Papers.arxiv_2504_19196.IsCorrespondingSeq`: the generalized
  Graham function $g_m(n)$ and its corresponding sequences.
- `Papers.arxiv_2504_19196.g_eq_self_iff`: characterization of fixed points $g_m(n) = n$ as powers
  $n = k^d$ with $\gcd(d, m) > 1$.
- `Papers.arxiv_2504_19196.exists_isCorrespondingSeq_not_pow`: existence of a corresponding
  sequence free of $m$-th powers whenever $n$ is not an $m$-th power.
- `Papers.arxiv_2504_19196.mulSeq`, `Papers.arxiv_2504_19196.sqSeq`, and
  `Papers.arxiv_2504_19196.iterMulSeq`: modulo-$m$ sequence multiplication $A \cdot B$, squaring
  $B^2$, and iterated multiplication $A \cdot B^k$, together with commutativity, associativity, and
  endpoint multiplicity formulas.
- `Papers.arxiv_2504_19196.exists_distinct_and_add_prime_le_of_min_dvd`,
  `Papers.arxiv_2504_19196.add_prime_le_g`, `Papers.arxiv_2504_19196.two_mul_le_g_of_prime`,
  and `Papers.arxiv_2504_19196.g_le_g_of_dvd`: prime-divisibility lower bounds and divisibility
  monotonicity $l \mid m \implies g_m(n) \le g_l(n)$.

## Source correspondence

- Section 2, Preliminaries (line 78): `ExactPrimePowDvd` ($p^k \parallel T$).
- Section 2, Definition 2.1 (line 82): `IsMProductSeq`.
- Section 2, Definition 2.2 (lines 85–91): `g`, `IsCorrespondingSeq`, `exists_isCorrespondingSeq`,
  `g_le_of_isMProductSeq`.
- Section 2, line 88 and Section 7, Appendix (lines 666–671): `buildSeq`,
  `exists_prod_eq_pow_iff_forall_prime_dvd_sum`, `isMProductSeq_buildSeq_of_dvd`,
  `dvd_sum_count_mul_factorization_of_subset`.
- Section 2, Lemma 2.3 (`\label{lemma:m-th power}`, line 97): `g_eq_self_iff`, `g_zero`, `g_one`,
  `g_pow_self`.
- Section 2, Lemma 2.4 (`\label{lemma:not m-th power}`, line 106):
  `exists_isCorrespondingSeq_not_pow`.
- Section 2, Lemma 2.5 (`\label{lemma:product}`, line 115), Definition 2.6 (line 131), and
  Corollary 2.7 (`\label{lemma:k product}`, line 139): `mulSeq`, `sqSeq`, `iterMulSeq`,
  `isMProductSeq_mulSeq_of_head_lt_of_getLast_eq`,
  `exists_isMProductSeq_of_head_lt_of_getLast_eq`, `isMProductSeq_iterMulSeq`, and left-endpoint
  dual `isMProductSeq_iterMulSeq_of_pos_head_eq_of_getLast_lt` (used in Section 5, Lemma 5.4).
- Section 4, Lemma 4.1 (`\label{lemma:p}`, line 194):
  `exists_distinct_and_add_prime_le_of_min_dvd`.
- Section 4, Corollary 4.2 (`\label{lemma:n+p}`, line 203): `add_prime_le_g`.
- Section 4, Corollary 4.3 (`\label{lemma:2p}`, line 210): `two_mul_le_g_of_prime`.
- Section 4, Lemma 4.9 (`\label{lemma:divisible}`, line 299): `g_le_g_of_dvd`.
-/

public section

namespace Papers.arxiv_2504_19196

/-! ### Exact prime-power divisibility -/

/-- Exact prime-power divisibility $p^k \parallel T$: $p^k$ divides $T$ and $p^{k+1}$ does not
divide $T$. -/
def ExactPrimePowDvd (p k T : ℕ) : Prop :=
  p ^ k ∣ T ∧ ¬ p ^ (k + 1) ∣ T

/-- Definitional unfolding of `ExactPrimePowDvd`. -/
theorem exactPrimePowDvd_def (p k T : ℕ) :
    ExactPrimePowDvd p k T = (p ^ k ∣ T ∧ ¬ p ^ (k + 1) ∣ T) := by rfl

/-- Logical characterization of `ExactPrimePowDvd`. -/
@[simp, grind =]
theorem exactPrimePowDvd_iff {p k T : ℕ} :
    ExactPrimePowDvd p k T ↔ p ^ k ∣ T ∧ ¬ p ^ (k + 1) ∣ T := by rfl

/-- If $p^k \parallel T$, then $p^k \mid T$. -/
theorem ExactPrimePowDvd.dvd {p k T : ℕ} (h : ExactPrimePowDvd p k T) : p ^ k ∣ T := h.1

/-- If $p^k \parallel T$, then $p^{k+1} \nmid T$. -/
theorem ExactPrimePowDvd.not_pow_succ_dvd {p k T : ℕ} (h : ExactPrimePowDvd p k T) :
    ¬ p ^ (k + 1) ∣ T := h.2

/-- Any integer $T$ satisfying $p^k \parallel T$ is nonzero. -/
theorem ExactPrimePowDvd.ne_zero {p k T : ℕ} (h : ExactPrimePowDvd p k T) : T ≠ 0 := by
  rintro rfl; exact h.2 (dvd_zero _)

/-- For a prime $p$ and nonzero $T$, $p^k \parallel T$ holds if and only if the $p$-adic valuation
of $T$ equals $k$. -/
theorem exactPrimePowDvd_iff_factorization {p k T : ℕ} (hp : p.Prime) (hT : T ≠ 0) :
    ExactPrimePowDvd p k T ↔ T.factorization p = k := by
  rw [exactPrimePowDvd_iff, hp.pow_dvd_iff_le_factorization hT, hp.pow_dvd_iff_le_factorization hT]
  omega

/-- If $p$ is prime and $p^k \parallel T$, then the $p$-adic valuation of $T$ equals $k$. -/
theorem ExactPrimePowDvd.factorization_eq {p k T : ℕ} (hp : p.Prime) (h : ExactPrimePowDvd p k T) :
    T.factorization p = k :=
  (exactPrimePowDvd_iff_factorization hp h.ne_zero).mp h

/-- For a prime $p$ and nonzero $T$, $p^{v_p(T)} \parallel T$. -/
theorem exactPrimePowDvd_factorization {p T : ℕ} (hp : p.Prime) (hT : T ≠ 0) :
    ExactPrimePowDvd p (T.factorization p) T :=
  (exactPrimePowDvd_iff_factorization hp hT).mpr rfl

/-- If $p$ is prime and $p^k \parallel T$, then $T / p^k$ is coprime to $p$ and
$(T / p^k) p^k = T$. -/
theorem ExactPrimePowDvd.coprime_div {p k T : ℕ} (hp : p.Prime) (h : ExactPrimePowDvd p k T) :
    Nat.Coprime (T / p ^ k) p ∧ T / p ^ k * p ^ k = T := by
  have hmul : T / p ^ k * p ^ k = T := Nat.div_mul_cancel h.dvd
  refine ⟨Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun ⟨q, hq⟩ ↦ ?_), hmul⟩
  exact h.not_pow_succ_dvd ⟨q, by linear_combination -hmul + hq * p ^ k⟩

/-- If $p$ is prime and $\gcd(r, p) = 1$, then $p^k \parallel r p^k$. -/
theorem exactPrimePowDvd_mul_prime_pow {p k r : ℕ} (hp : p.Prime) (hcop : Nat.Coprime r p) :
    ExactPrimePowDvd p k (r * p ^ k) := by
  have hr : r ≠ 0 := by rintro rfl; exact hp.ne_one (by simpa using hcop)
  have hne : r * p ^ k ≠ 0 := mul_ne_zero hr (pow_ne_zero k hp.ne_zero)
  rw [exactPrimePowDvd_iff_factorization hp hne,
    Nat.factorization_mul hr (pow_ne_zero k hp.ne_zero), Finsupp.coe_add, Pi.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop.symm), zero_add]

/-! ### $m$-product sequences -/

/-- A non-empty non-decreasing sequence $A$ of natural numbers is an $m$-product sequence if its
product is an $m$-th power and every natural number appears at most $m - 1$ times in $A$. -/
def IsMProductSeq (m : ℕ) (A : List ℕ) : Prop :=
  A ≠ [] ∧ A.Pairwise (· ≤ ·) ∧ (∃ R : ℕ, A.prod = R ^ m) ∧ ∀ w : ℕ, A.count w ≤ m - 1

/-- Definitional unfolding of `IsMProductSeq`. -/
theorem isMProductSeq_def (m : ℕ) (A : List ℕ) :
    IsMProductSeq m A =
      (A ≠ [] ∧ A.Pairwise (· ≤ ·) ∧ (∃ R : ℕ, A.prod = R ^ m) ∧ ∀ w : ℕ, A.count w ≤ m - 1) := by
  rfl

/-- Logical characterization of `IsMProductSeq`. -/
@[simp, grind =]
theorem isMProductSeq_iff {m : ℕ} {A : List ℕ} :
    IsMProductSeq m A ↔
      A ≠ [] ∧ A.Pairwise (· ≤ ·) ∧ (∃ R : ℕ, A.prod = R ^ m) ∧ ∀ w : ℕ, A.count w ≤ m - 1 := by
  rfl

/-- An $m$-product sequence is non-empty. -/
theorem IsMProductSeq.ne_nil {m : ℕ} {A : List ℕ} (hA : IsMProductSeq m A) : A ≠ [] := hA.1

/-- An $m$-product sequence is sorted in non-decreasing order. -/
theorem IsMProductSeq.pairwise {m : ℕ} {A : List ℕ} (hA : IsMProductSeq m A) :
    A.Pairwise (· ≤ ·) := hA.2.1

/-- The product of an $m$-product sequence is an $m$-th power. -/
theorem IsMProductSeq.exists_prod_eq_pow {m : ℕ} {A : List ℕ} (hA : IsMProductSeq m A) :
    ∃ R : ℕ, A.prod = R ^ m := hA.2.2.1

/-- Every integer appears at most $m - 1$ times in an $m$-product sequence. -/
theorem IsMProductSeq.count_le {m : ℕ} {A : List ℕ} (hA : IsMProductSeq m A) (w : ℕ) :
    A.count w ≤ m - 1 := hA.2.2.2 w

/-- The existence of an $m$-product sequence forces $2 \le m$. -/
theorem IsMProductSeq.two_le {m : ℕ} {A : List ℕ} (hA : IsMProductSeq m A) : 2 ≤ m := by
  obtain ⟨a, tail, rfl⟩ := List.exists_cons_of_ne_nil hA.ne_nil
  have hc : 1 ≤ (a :: tail).count a := List.count_pos_iff.mpr (List.mem_cons_self ..)
  have hle := hA.count_le a
  omega

/-- Every integer appears strictly fewer than $m$ times in an $m$-product sequence. -/
theorem IsMProductSeq.count_lt {m : ℕ} {A : List ℕ} (hA : IsMProductSeq m A) (w : ℕ) :
    A.count w < m := by
  have := hA.two_le; have := hA.count_le w; omega

private theorem head_le_of_pairwise_le {a x : ℕ} {A : List ℕ}
    (hpw : A.Pairwise (· ≤ ·)) (hhead : A.head? = some a) (hx : x ∈ A) : a ≤ x := by
  cases A with
  | nil => simp at hhead
  | cons b tail =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst b
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_rfl
    · exact List.rel_of_pairwise_cons hpw hmem

private theorem le_getLast_of_pairwise_le {b x : ℕ} {A : List ℕ}
    (hpw : A.Pairwise (· ≤ ·)) (hlast : A.getLast? = some b) (hx : x ∈ A) : x ≤ b := by
  induction A generalizing x with
  | nil => simp at hlast
  | cons c tail ih =>
    cases tail with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      simp only [List.mem_singleton] at hx; omega
    | cons d rest =>
      have hlast' : (d :: rest).getLast? = some b := by simpa using hlast
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (List.rel_of_pairwise_cons hpw (List.mem_cons_self ..))
          (ih hpw.of_cons hlast' (List.mem_cons_self ..))
      · exact ih hpw.of_cons hlast' hmem

/-- Every member of an $m$-product sequence is at least its first element. -/
theorem IsMProductSeq.head_le_of_mem {m a x : ℕ} {A : List ℕ} (hA : IsMProductSeq m A)
    (hhead : A.head? = some a) (hx : x ∈ A) : a ≤ x :=
  head_le_of_pairwise_le hA.pairwise hhead hx

/-- Every member of an $m$-product sequence is at most its last element. -/
theorem IsMProductSeq.le_getLast_of_mem {m b x : ℕ} {A : List ℕ} (hA : IsMProductSeq m A)
    (hlast : A.getLast? = some b) (hx : x ∈ A) : x ≤ b :=
  le_getLast_of_pairwise_le hA.pairwise hlast hx

/-- Every member of an $m$-product sequence lies between its first and last elements. -/
theorem IsMProductSeq.bounds_of_mem {m a b x : ℕ} {A : List ℕ} (hA : IsMProductSeq m A)
    (hhead : A.head? = some a) (hlast : A.getLast? = some b) (hx : x ∈ A) :
    a ≤ x ∧ x ≤ b :=
  ⟨hA.head_le_of_mem hhead hx, hA.le_getLast_of_mem hlast hx⟩

/-- In an $m$-product sequence, the first element is at most the last element. -/
theorem IsMProductSeq.head_le_getLast {m a b : ℕ} {A : List ℕ} (hA : IsMProductSeq m A)
    (hhead : A.head? = some a) (hlast : A.getLast? = some b) : a ≤ b :=
  hA.le_getLast_of_mem hlast (List.mem_of_mem_head? hhead)

/-- Multiplicity bounds $1 \le \mathrm{count}_A(a) \le m - 1$ for the first element of an
$m$-product sequence. -/
theorem IsMProductSeq.count_bounds_of_head? {m a : ℕ} {A : List ℕ} (hA : IsMProductSeq m A)
    (hhead : A.head? = some a) : 1 ≤ A.count a ∧ A.count a ≤ m - 1 :=
  ⟨List.count_pos_iff.mpr (List.mem_of_mem_head? hhead), hA.count_le a⟩

/-- Multiplicity bounds $1 \le \mathrm{count}_A(b) \le m - 1$ for the last element of an
$m$-product sequence. -/
theorem IsMProductSeq.count_bounds_of_getLast? {m b : ℕ} {A : List ℕ} (hA : IsMProductSeq m A)
    (hlast : A.getLast? = some b) : 1 ≤ A.count b ∧ A.count b ≤ m - 1 :=
  ⟨List.count_pos_iff.mpr (List.mem_of_getLast? hlast), hA.count_le b⟩

/-- If the first element of an $m$-product sequence is positive, then every element is positive. -/
theorem IsMProductSeq.pos_of_head?_pos {m a x : ℕ} {A : List ℕ} (hA : IsMProductSeq m A)
    (hhead : A.head? = some a) (ha : 0 < a) (hx : x ∈ A) : 0 < x :=
  lt_of_lt_of_le ha (hA.head_le_of_mem hhead hx)

/-- If the first element of an $m$-product sequence is positive, then its product is positive. -/
theorem IsMProductSeq.prod_pos_of_head?_pos {m a : ℕ} {A : List ℕ} (hA : IsMProductSeq m A)
    (hhead : A.head? = some a) (ha : 0 < a) : 0 < A.prod :=
  List.prod_pos fun _ hx ↦ hA.pos_of_head?_pos hhead ha hx

/-! ### Run-length constructor `buildSeq` and prime-valuation criterion -/

/-- Run-length constructor building the sequence $a_1^{\{r_1\}}, \dots, a_k^{\{r_k\}}$ from a list
of `(value, multiplicity)` pairs. Pairs with multiplicity `0` contribute no elements. -/
def buildSeq (terms : List (ℕ × ℕ)) : List ℕ :=
  terms.flatMap fun p ↦ List.replicate p.2 p.1

/-- Definitional unfolding of `buildSeq`. -/
theorem buildSeq_def (terms : List (ℕ × ℕ)) :
    buildSeq terms = terms.flatMap fun p ↦ List.replicate p.2 p.1 := by rfl

/-- `buildSeq` on the empty list is empty. -/
@[simp]
theorem buildSeq_nil : buildSeq [] = [] := by rfl

/-- `buildSeq` on a cons prepends `p.2` copies of `p.1`. -/
@[simp]
theorem buildSeq_cons (p : ℕ × ℕ) (terms : List (ℕ × ℕ)) :
    buildSeq (p :: terms) = List.replicate p.2 p.1 ++ buildSeq terms := by rfl

/-- `buildSeq` distributes over list concatenation. -/
@[simp]
theorem buildSeq_append (t₁ t₂ : List (ℕ × ℕ)) :
    buildSeq (t₁ ++ t₂) = buildSeq t₁ ++ buildSeq t₂ := by simp [buildSeq]

/-- `buildSeq` on a singleton pair is `List.replicate`. -/
theorem buildSeq_singleton (p : ℕ × ℕ) : buildSeq [p] = List.replicate p.2 p.1 := by simp [buildSeq]

/-- Product of `buildSeq terms` as the product of `p.1 ^ p.2`. -/
@[simp]
theorem prod_buildSeq (terms : List (ℕ × ℕ)) :
    (buildSeq terms).prod = (terms.map fun p ↦ p.1 ^ p.2).prod := by
  induction terms with
  | nil => rfl
  | cons p rest ih => simp [ih]

/-- Length of `buildSeq terms` as the sum of multiplicities. -/
@[simp]
theorem length_buildSeq (terms : List (ℕ × ℕ)) :
    (buildSeq terms).length = (terms.map Prod.snd).sum := by
  induction terms with
  | nil => rfl
  | cons p rest ih => simp [ih]

/-- Membership characterization for `buildSeq`. -/
theorem mem_buildSeq_iff {terms : List (ℕ × ℕ)} {x : ℕ} :
    x ∈ buildSeq terms ↔ ∃ p ∈ terms, 0 < p.2 ∧ p.1 = x := by
  simp only [buildSeq, List.mem_flatMap, List.mem_replicate, Nat.pos_iff_ne_zero]
  exact ⟨fun ⟨p, hp, hne, h⟩ ↦ ⟨p, hp, hne, h.symm⟩, fun ⟨p, hp, hne, h⟩ ↦ ⟨p, hp, hne, h.symm⟩⟩

/-- Count of an integer `x` in `buildSeq terms`. -/
theorem count_buildSeq (terms : List (ℕ × ℕ)) (x : ℕ) :
    (buildSeq terms).count x = (terms.map fun p ↦ if p.1 = x then p.2 else 0).sum := by
  induction terms with
  | nil => rfl
  | cons p rest ih =>
    rw [buildSeq_cons, List.count_append, List.count_replicate, ih, List.map_cons, List.sum_cons]
    by_cases h : p.1 = x <;> simp [h]

/-- When the first entries of `terms` are strictly increasing, each pair `(a, r) ∈ terms` appears
with exact count `r` in `buildSeq terms`. -/
theorem count_buildSeq_of_pairwise_lt {terms : List (ℕ × ℕ)}
    (hpw : (terms.map Prod.fst).Pairwise (· < ·)) {p : ℕ × ℕ} (hp : p ∈ terms) :
    (buildSeq terms).count p.1 = p.2 := by
  induction terms with
  | nil => simp at hp
  | cons q rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at hpw
    rw [buildSeq_cons, List.count_append, List.count_replicate]
    rcases List.mem_cons.mp hp with rfl | hmem
    · have hnotmem : p.1 ∉ buildSeq rest := by
        rw [mem_buildSeq_iff]; rintro ⟨q', hq', _, hfst⟩
        have := hpw.1 q'.1 (List.mem_map_of_mem hq'); omega
      simp [List.count_eq_zero.mpr hnotmem]
    · have hne : q.1 ≠ p.1 := Nat.ne_of_lt (hpw.1 p.1 (List.mem_map_of_mem hmem))
      simp [hne, ih hpw.2 hmem]

/-- When the first entries of `terms` are strictly increasing and all multiplicities are at most
`k`, every integer appears at most `k` times in `buildSeq terms`. -/
theorem count_buildSeq_le_of_pairwise_lt {terms : List (ℕ × ℕ)} {k : ℕ}
    (hpw : (terms.map Prod.fst).Pairwise (· < ·)) (hle : ∀ p ∈ terms, p.2 ≤ k) (x : ℕ) :
    (buildSeq terms).count x ≤ k := by
  by_cases hx : x ∈ buildSeq terms
  · obtain ⟨p, hp, _, rfl⟩ := mem_buildSeq_iff.mp hx
    rw [count_buildSeq_of_pairwise_lt hpw hp]; exact hle p hp
  · rw [List.count_eq_zero.mpr hx]; exact Nat.zero_le k

/-- Set of distinct elements of `buildSeq terms` as the first entries with positive multiplicity. -/
theorem toFinset_buildSeq (terms : List (ℕ × ℕ)) :
    (buildSeq terms).toFinset =
      ((terms.filter fun p ↦ decide (0 < p.2)).map Prod.fst).toFinset := by
  ext x; simp [mem_buildSeq_iff]

/-- When all multiplicities in `terms` are positive, `(buildSeq terms).toFinset` is the finset of
first components. -/
theorem toFinset_buildSeq_of_pos {terms : List (ℕ × ℕ)} (hpos : ∀ p ∈ terms, 0 < p.2) :
    (buildSeq terms).toFinset = (terms.map Prod.fst).toFinset := by
  rw [toFinset_buildSeq]; congr 2; rw [List.filter_eq_self]; intro p hp; simp [hpos p hp]

/-- First element of `buildSeq terms` when the first pair has positive multiplicity. -/
theorem head?_buildSeq {terms : List (ℕ × ℕ)} {n r₁ : ℕ}
    (hhead : terms.head? = some (n, r₁)) (hr₁ : 1 ≤ r₁) :
    (buildSeq terms).head? = some n := by
  cases terms with
  | nil => simp at hhead
  | cons p rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst p
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr₁
    simp [List.replicate_succ]

/-- Last element of `buildSeq terms` when the last pair has positive multiplicity. -/
theorem getLast?_buildSeq {terms : List (ℕ × ℕ)} {s rₖ : ℕ}
    (hlast : terms.getLast? = some (s, rₖ)) (hrₖ : 1 ≤ rₖ) :
    (buildSeq terms).getLast? = some s := by
  induction terms with
  | nil => simp at hlast
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst p
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hrₖ
      rw [buildSeq_singleton, List.getLast?_eq_getLast_of_ne_nil (by simp)]
      exact congrArg some (List.getLast_replicate_succ ..)
    | cons q tail =>
      have ih' := ih (by simpa using hlast)
      have hne : buildSeq (q :: tail) ≠ [] := by intro hnil; rw [hnil] at ih'; simp at ih'
      rw [buildSeq_cons, List.getLast?_append_of_ne_nil _ hne]; exact ih'

/-- If the first components of `terms` are strictly increasing, then `buildSeq terms` is sorted in
non-decreasing order. -/
theorem pairwise_le_buildSeq {terms : List (ℕ × ℕ)}
    (hpw : (terms.map Prod.fst).Pairwise (· < ·)) :
    (buildSeq terms).Pairwise (· ≤ ·) := by
  induction terms with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at hpw
    rw [buildSeq_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hpw.2, fun a ha b hb ↦ ?_⟩
    have ha_eq : a = p.1 := (List.mem_replicate.mp ha).2
    obtain ⟨q, hq, _, rfl⟩ := mem_buildSeq_iff.mp hb
    have hlt : p.1 < q.1 := hpw.1 q.1 (List.mem_map_of_mem hq)
    omega

/-- Factorization of the product of a list of positive natural numbers. -/
theorem factorization_prod_of_pos {A : List ℕ} (hpos : ∀ x ∈ A, 0 < x) (p : ℕ) :
    A.prod.factorization p = (A.map fun x ↦ x.factorization p).sum := by
  induction A with
  | nil => simp
  | cons a rest ih =>
    have ha : a ≠ 0 := (hpos a (List.mem_cons_self ..)).ne'
    have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    rw [List.prod_cons, Nat.factorization_mul ha (List.prod_pos hrest_pos).ne', Finsupp.coe_add,
      Pi.add_apply, List.map_cons, List.sum_cons, ih hrest_pos]

/-- Prime-valuation criterion for $m$-th powers: for $m > 0$ and a list $A$ of positive integers,
$\prod_{x \in A} x$ is an $m$-th power if and only if $m$ divides $\sum_{x \in A} v_p(x)$ for every
prime $p$. -/
theorem exists_prod_eq_pow_iff_forall_prime_dvd_sum {m : ℕ} (hm : 0 < m) {A : List ℕ}
    (hpos : ∀ x ∈ A, 0 < x) :
    (∃ R : ℕ, A.prod = R ^ m) ↔ ∀ p : ℕ, p.Prime → m ∣ (A.map fun x ↦ x.factorization p).sum := by
  have hP_ne : A.prod ≠ 0 := (List.prod_pos hpos).ne'
  constructor
  · rintro ⟨R, hR⟩ p -
    rw [← factorization_prod_of_pos hpos p, hR, Nat.factorization_pow, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right m (R.factorization p)
  · intro hdvd
    refine ⟨Nat.floorRoot m A.prod, ?_⟩
    have hR_ne : Nat.floorRoot m A.prod ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨hm.ne', hP_ne⟩
    apply Nat.factorization_inj hP_ne (pow_ne_zero m hR_ne)
    ext p
    by_cases hp : p.Prime
    · rw [Nat.factorization_pow, Nat.factorization_floorRoot, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.floorDiv_apply, smul_eq_mul]
      have hmp : m ∣ A.prod.factorization p := by
        rw [factorization_prod_of_pos hpos p]; exact hdvd p hp
      exact (Nat.mul_div_cancel' hmp).symm
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Constructor for `IsMProductSeq` on `buildSeq` given an explicit $m$-th power product. -/
theorem isMProductSeq_buildSeq_of_prod_eq_pow {m n r₁ s rₖ : ℕ} {terms : List (ℕ × ℕ)}
    (hpw : (terms.map Prod.fst).Pairwise (· < ·))
    (hmult : ∀ p ∈ terms, p.2 ≤ m - 1)
    (hhead : terms.head? = some (n, r₁)) (hr₁ : 1 ≤ r₁)
    (hlast : terms.getLast? = some (s, rₖ)) (hrₖ : 1 ≤ rₖ)
    (hprod : ∃ R : ℕ, (terms.map fun p ↦ p.1 ^ p.2).prod = R ^ m) :
    IsMProductSeq m (buildSeq terms) ∧
      (buildSeq terms).head? = some n ∧
      (buildSeq terms).getLast? = some s := by
  have hh : (buildSeq terms).head? = some n := head?_buildSeq hhead hr₁
  have hl : (buildSeq terms).getLast? = some s := getLast?_buildSeq hlast hrₖ
  have hne : buildSeq terms ≠ [] := by intro hnil; rw [hnil] at hh; simp at hh
  refine ⟨⟨hne, pairwise_le_buildSeq hpw, ?_, count_buildSeq_le_of_pairwise_lt hpw hmult⟩, hh, hl⟩
  simpa [prod_buildSeq] using hprod

private theorem sum_map_factorization_buildSeq (terms : List (ℕ × ℕ)) (q : ℕ) :
    ((buildSeq terms).map fun x ↦ x.factorization q).sum =
      (terms.map fun p ↦ p.2 * p.1.factorization q).sum := by
  induction terms with
  | nil => rfl
  | cons p rest ih => simp [buildSeq_cons, ih]

/-- Prime-valuation constructor for `IsMProductSeq` on `buildSeq`: if $2 \le m$, the first
components are positive and strictly increasing, all multiplicities are at most $m - 1$, the first
and last multiplicities are positive, and $m$ divides $\sum_i r_i v_q(a_i)$ for every prime $q$,
then `buildSeq terms` is an $m$-product sequence starting at $n$ and ending at $s$. -/
theorem isMProductSeq_buildSeq_of_dvd {m n r₁ s rₖ : ℕ} {terms : List (ℕ × ℕ)}
    (hm : 2 ≤ m)
    (hpw : (terms.map Prod.fst).Pairwise (· < ·))
    (hterms : ∀ p ∈ terms, 0 < p.1 ∧ p.2 ≤ m - 1)
    (hhead : terms.head? = some (n, r₁)) (hr₁ : 1 ≤ r₁)
    (hlast : terms.getLast? = some (s, rₖ)) (hrₖ : 1 ≤ rₖ)
    (hdvd : ∀ q : ℕ, q.Prime → m ∣ (terms.map fun p ↦ p.2 * p.1.factorization q).sum) :
    IsMProductSeq m (buildSeq terms) ∧
      (buildSeq terms).head? = some n ∧
      (buildSeq terms).getLast? = some s := by
  have hpos : ∀ x ∈ buildSeq terms, 0 < x := by
    intro x hx; obtain ⟨p, hp, _, rfl⟩ := mem_buildSeq_iff.mp hx; exact (hterms p hp).1
  have hpow : ∃ R : ℕ, (buildSeq terms).prod = R ^ m := by
    rw [exists_prod_eq_pow_iff_forall_prime_dvd_sum (by omega) hpos]
    intro q hq; rw [sum_map_factorization_buildSeq]; exact hdvd q hq
  rw [prod_buildSeq] at hpow
  exact isMProductSeq_buildSeq_of_prod_eq_pow hpw (fun p hp ↦ (hterms p hp).2) hhead hr₁ hlast
    hrₖ hpow

/-- Finite-prime reduction for `isMProductSeq_buildSeq_of_dvd`: it suffices to check divisibility
by $m$ at primes in a finite list $P$ containing all prime divisors of the positive entries in
`terms`. -/
theorem forall_prime_dvd_sum_of_dvd_mem {m : ℕ} {terms : List (ℕ × ℕ)} {P : List ℕ}
    (hcov : ∀ p ∈ terms, ∀ q : ℕ, q.Prime → q ∣ p.1 → q ∈ P)
    (hP : ∀ q ∈ P, m ∣ (terms.map fun p ↦ p.2 * p.1.factorization q).sum) :
    ∀ q : ℕ, q.Prime → m ∣ (terms.map fun p ↦ p.2 * p.1.factorization q).sum := by
  intro q hq
  by_cases hmem : q ∈ P
  · exact hP q hmem
  · have hzero : (terms.map fun p ↦ p.2 * p.1.factorization q).sum = 0 := by
      apply List.sum_eq_zero; intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      simp [Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hmem (hcov p hp q hq hd)]
    rw [hzero]; exact dvd_zero m

private theorem sum_map_eq_sum_count_mul_of_subset {A U : List ℕ} (f : ℕ → ℕ)
    (hnd : U.Nodup) (hsub : ∀ x ∈ A, x ∈ U) :
    (A.map f).sum = (U.map fun x ↦ A.count x * f x).sum := by
  induction A with
  | nil => simp
  | cons a rest ih =>
    have haU : a ∈ U := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ rest, x ∈ U := fun x hx ↦ hsub x (List.mem_cons_of_mem a hx)
    rw [List.map_cons, List.sum_cons, ih hsub']
    clear ih hsub hsub'
    induction U with
    | nil => simp at haU
    | cons u us ihU =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp haU with rfl | hmem
      · have hzero : (us.map fun x ↦ (a :: rest).count x * f x).sum =
            (us.map fun x ↦ rest.count x * f x).sum := by
          congr 1; apply List.map_congr_left; intro x hx
          have hne : a ≠ x := fun h ↦ hnd.1 (h ▸ hx)
          simp [hne]
        rw [List.count_cons_self, hzero]; ring
      · have hne : a ≠ u := fun h ↦ hnd.1 (h ▸ hmem)
        have hcu : (a :: rest).count u = rest.count u := by simp [hne]
        rw [hcu, ← ihU hnd.2 hmem]; ring

/-- Necessary prime-valuation condition on multiplicities: if $A$ is an $m$-product sequence of
positive integers whose elements all lie in a duplicate-free list $U$, then for every prime $q$,
$m$ divides $\sum_{u \in U} \mathrm{count}_A(u) \cdot v_q(u)$. -/
theorem dvd_sum_count_mul_factorization_of_subset {m : ℕ} {A U : List ℕ}
    (hA : IsMProductSeq m A) (hpos : ∀ x ∈ A, 0 < x)
    (hnd : U.Nodup) (hsub : ∀ x ∈ A, x ∈ U) {q : ℕ} (hq : q.Prime) :
    m ∣ (U.map fun x ↦ A.count x * x.factorization q).sum := by
  have hm : 0 < m := by have := hA.two_le; omega
  have hdvd := (exists_prod_eq_pow_iff_forall_prime_dvd_sum hm hpos).mp hA.exists_prod_eq_pow q hq
  rwa [sum_map_eq_sum_count_mul_of_subset (fun x ↦ x.factorization q) hnd hsub] at hdvd

/-! ### Generalized Graham function $g_m(n)$ and corresponding sequences -/

/-- For every $m \ge 2$ and $n \in \mathbb{N}$, there exists an $m$-product sequence starting at
$n$. -/
theorem exists_isMProductSeq_starting_at {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ∃ s : ℕ, ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some n ∧ A.getLast? = some s := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨0, [0], ⟨by simp, by simp, ⟨0, by simp [zero_pow (by omega : m ≠ 0)]⟩, fun w ↦ ?_⟩,
      rfl, rfl⟩
    have hle : ([0] : List ℕ).count w ≤ ([0] : List ℕ).length := List.count_le_length
    simp only [List.length_singleton] at hle; omega
  · refine ⟨n * 2 ^ m, buildSeq [(n, m - 1), (n * 2 ^ m, 1)], ?_⟩
    apply isMProductSeq_buildSeq_of_prod_eq_pow
    · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
      exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hn) (Nat.one_lt_two_pow (by omega))
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega
    · rfl
    · omega
    · rfl
    · exact le_rfl
    · refine ⟨2 * n, ?_⟩
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, mul_one]
      calc
        n ^ (m - 1) * (n * 2 ^ m) = n ^ (m - 1 + 1) * 2 ^ m := by rw [pow_succ]; ring
        _ = (2 * n) ^ m := by rw [Nat.sub_add_cancel (by omega), mul_comm (n ^ m), ← mul_pow]

/-- The generalized Graham function $g_m(n)$: the least natural number $s$ such that there exists
an $m$-product sequence starting at $n$ and ending at $s$. -/
noncomputable def g (m n : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some n ∧ A.getLast? = some s}

/-- Definitional unfolding of `g`. -/
theorem g_def (m n : ℕ) :
    g m n =
      sInf {s : ℕ | ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some n ∧ A.getLast? = some s} := by
  rfl

/-- A corresponding sequence for $g_m(n)$ is an $m$-product sequence starting at $n$ and ending at
$g_m(n)$. -/
def IsCorrespondingSeq (m n : ℕ) (A : List ℕ) : Prop :=
  IsMProductSeq m A ∧ A.head? = some n ∧ A.getLast? = some (g m n)

/-- Definitional unfolding of `IsCorrespondingSeq`. -/
theorem isCorrespondingSeq_def (m n : ℕ) (A : List ℕ) :
    IsCorrespondingSeq m n A =
      (IsMProductSeq m A ∧ A.head? = some n ∧ A.getLast? = some (g m n)) := by rfl

/-- Logical characterization of `IsCorrespondingSeq`. -/
@[simp, grind =]
theorem isCorrespondingSeq_iff {m n : ℕ} {A : List ℕ} :
    IsCorrespondingSeq m n A ↔
      IsMProductSeq m A ∧ A.head? = some n ∧ A.getLast? = some (g m n) := by rfl

/-- Underlying `IsMProductSeq` of a corresponding sequence. -/
theorem IsCorrespondingSeq.isMProductSeq {m n : ℕ} {A : List ℕ} (h : IsCorrespondingSeq m n A) :
    IsMProductSeq m A := h.1

/-- First element of a corresponding sequence for $g_m(n)$. -/
theorem IsCorrespondingSeq.head? {m n : ℕ} {A : List ℕ} (h : IsCorrespondingSeq m n A) :
    A.head? = some n := h.2.1

/-- Last element of a corresponding sequence for $g_m(n)$. -/
theorem IsCorrespondingSeq.getLast? {m n : ℕ} {A : List ℕ} (h : IsCorrespondingSeq m n A) :
    A.getLast? = some (g m n) := h.2.2

/-- $n$ belongs to any corresponding sequence for $g_m(n)$. -/
theorem IsCorrespondingSeq.head_mem {m n : ℕ} {A : List ℕ} (h : IsCorrespondingSeq m n A) :
    n ∈ A := List.mem_of_mem_head? h.head?

/-- $g_m(n)$ belongs to any corresponding sequence for $g_m(n)$. -/
theorem IsCorrespondingSeq.getLast_mem {m n : ℕ} {A : List ℕ} (h : IsCorrespondingSeq m n A) :
    g m n ∈ A := List.mem_of_getLast? h.getLast?

/-- Every term of a corresponding sequence for $g_m(n)$ lies in $[n, g_m(n)]$. -/
theorem IsCorrespondingSeq.bounds_of_mem {m n x : ℕ} {A : List ℕ} (h : IsCorrespondingSeq m n A)
    (hx : x ∈ A) : n ≤ x ∧ x ≤ g m n :=
  h.isMProductSeq.bounds_of_mem h.head? h.getLast? hx

/-- If $n > 0$, every term of a corresponding sequence for $g_m(n)$ is positive. -/
theorem IsCorrespondingSeq.pos_of_pos {m n : ℕ} {A : List ℕ} (h : IsCorrespondingSeq m n A)
    (hn : 0 < n) : ∀ x ∈ A, 0 < x := by
  intro x hx; exact h.isMProductSeq.pos_of_head?_pos h.head? hn hx

/-- For $m \ge 2$ and every $n \in \mathbb{N}$, there exists a corresponding sequence for
$g_m(n)$. -/
theorem exists_isCorrespondingSeq {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ∃ A : List ℕ, IsCorrespondingSeq m n A := by
  obtain ⟨s, hs⟩ := exists_isMProductSeq_starting_at hm n
  exact Nat.sInf_mem (s := {s | ∃ A, IsMProductSeq m A ∧ A.head? = some n ∧ A.getLast? = some s})
    ⟨s, hs⟩

/-- Any $m$-product sequence starting at $n$ and ending at $s$ yields the upper bound
$g_m(n) \le s$. -/
theorem g_le_of_isMProductSeq {m n s : ℕ} {A : List ℕ} (hA : IsMProductSeq m A)
    (hhead : A.head? = some n) (hlast : A.getLast? = some s) : g m n ≤ s :=
  Nat.sInf_le ⟨A, hA, hhead, hlast⟩

/-- No $m$-product sequence starting at $n$ can end at a value strictly smaller than $g_m(n)$. -/
theorem not_exists_isMProductSeq_of_lt_g {m n s : ℕ} (hs : s < g m n) :
    ¬ ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some n ∧ A.getLast? = some s := by
  rintro ⟨A, hA, hhead, hlast⟩
  exact not_le_of_gt hs (g_le_of_isMProductSeq hA hhead hlast)

/-- For $m \ge 2$, $s < g_m(n)$ if and only if no $m$-product sequence starting at $n$ ends at any
$t \le s$. -/
theorem lt_g_iff_not_exists_isMProductSeq {m n s : ℕ} (hm : 2 ≤ m) :
    s < g m n ↔
      ¬ ∃ t ≤ s, ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some n ∧ A.getLast? = some t := by
  constructor
  · rintro hs ⟨t, hts, A, hA, hhead, hlast⟩
    exact not_le_of_gt (lt_of_le_of_lt hts hs) (g_le_of_isMProductSeq hA hhead hlast)
  · intro hnot; by_contra hge
    obtain ⟨A, hA, hhead, hlast⟩ := exists_isCorrespondingSeq hm n
    exact hnot ⟨g m n, Nat.le_of_not_lt hge, A, hA, hhead, hlast⟩

/-- Lower-bound characterization for $g_m(n)$ when $m \ge 2$. -/
theorem le_g_iff {m n s : ℕ} (hm : 2 ≤ m) :
    s ≤ g m n ↔
      ∀ t : ℕ, ∀ A : List ℕ,
        IsMProductSeq m A → A.head? = some n → A.getLast? = some t → s ≤ t := by
  refine ⟨fun hs t A hA hh hl ↦ le_trans hs (g_le_of_isMProductSeq hA hh hl), fun hall ↦ ?_⟩
  obtain ⟨A, hA, hh, hl⟩ := exists_isCorrespondingSeq hm n
  exact hall (g m n) A hA hh hl

/-- Exact value characterization for $g_m(n)$ when $m \ge 2$. -/
theorem g_eq_iff {m n s : ℕ} (hm : 2 ≤ m) :
    g m n = s ↔
      (∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some n ∧ A.getLast? = some s) ∧
        ∀ t < s, ¬ ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some n ∧ A.getLast? = some t := by
  constructor
  · rintro rfl
    exact ⟨exists_isCorrespondingSeq hm n, fun t ht ↦ not_exists_isMProductSeq_of_lt_g ht⟩
  · rintro ⟨⟨A, hA, hhead, hlast⟩, hmin⟩
    rcases lt_or_eq_of_le (g_le_of_isMProductSeq hA hhead hlast) with hlt | heq
    · exact absurd (exists_isCorrespondingSeq hm n) (hmin (g m n) hlt)
    · exact heq

/-- For $m \ge 2$ and every $n \in \mathbb{N}$, $n \le g_m(n)$. -/
theorem le_g {m : ℕ} (hm : 2 ≤ m) (n : ℕ) : n ≤ g m n := by
  obtain ⟨A, hA, hhead, hlast⟩ := exists_isCorrespondingSeq hm n
  exact hA.head_le_getLast hhead hlast

/-- For $m \ge 2$, $g_m(0) = 0$. -/
@[simp]
theorem g_zero {m : ℕ} (hm : 2 ≤ m) : g m 0 = 0 := by
  have h0 : IsMProductSeq m [0] := by
    refine ⟨by simp, by simp, ⟨0, by simp [zero_pow (by omega : m ≠ 0)]⟩, fun w ↦ ?_⟩
    have hle : ([0] : List ℕ).count w ≤ ([0] : List ℕ).length := List.count_le_length
    simp only [List.length_singleton] at hle; omega
  exact Nat.eq_zero_of_le_zero (g_le_of_isMProductSeq h0 rfl rfl)

/-- For $m \ge 2$, $g_m(n) = 0$ if and only if $n = 0$. -/
theorem g_eq_zero_iff {m n : ℕ} (hm : 2 ≤ m) : g m n = 0 ↔ n = 0 :=
  ⟨fun hg ↦ by have := le_g hm n; omega, fun h ↦ h ▸ g_zero hm⟩

/-- For $m \ge 2$, $g_m(1) = 1$. -/
@[simp]
theorem g_one {m : ℕ} (hm : 2 ≤ m) : g m 1 = 1 := by
  have h1 : IsMProductSeq m [1] := by
    refine ⟨by simp, by simp, ⟨1, by simp⟩, fun w ↦ ?_⟩
    have hle : ([1] : List ℕ).count w ≤ ([1] : List ℕ).length := List.count_le_length
    simp only [List.length_singleton] at hle; omega
  exact le_antisymm (g_le_of_isMProductSeq h1 rfl rfl) (le_g hm 1)

/-! ### Fixed points of $g_m$ and $m$-th power removal -/

/-- For $m \ge 2$ and $n \in \mathbb{N}$, $g_m(n) = n$ if and only if $n = k^d$ for some
$k, d \in \mathbb{N}$ with $\gcd(d, m) > 1$. -/
theorem g_eq_self_iff {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    g m n = n ↔ ∃ k d : ℕ, n = k ^ d ∧ 1 < Nat.gcd d m := by
  constructor
  · intro hgn
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, m, by simp [zero_pow (by omega : m ≠ 0)], by rw [Nat.gcd_self]; omega⟩
    rcases eq_or_ne n 1 with rfl | hn1
    · exact ⟨1, m, by simp, by rw [Nat.gcd_self]; omega⟩
    obtain ⟨A, hA, hhead, hlast⟩ := exists_isCorrespondingSeq hm n
    rw [hgn] at hlast
    have hall : ∀ x ∈ A, x = n := fun x hx ↦ by have := hA.bounds_of_mem hhead hlast hx; omega
    let j := A.length
    have hj_pos : 0 < j := List.length_pos_of_ne_nil hA.ne_nil
    have hA_rep : A = List.replicate j n := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hj_lt : j < m := by
      have hc := hA.count_lt n; rwa [hA_rep, List.count_replicate_self] at hc
    obtain ⟨R, hR⟩ := hA.exists_prod_eq_pow
    rw [hA_rep, List.prod_replicate] at hR
    have hR_ne : R ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega : m ≠ 0)] at hR; exact pow_ne_zero j hn0 hR
    let g₁ := Nat.gcd j m
    have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left m hj_pos
    have hg₁_le_j : g₁ ≤ j := Nat.gcd_le_left m hj_pos
    have hg₁_dvd_j : g₁ ∣ j := Nat.gcd_dvd_left j m
    have hg₁_dvd_m : g₁ ∣ m := Nat.gcd_dvd_right j m
    let d := m / g₁
    have hm_eq : g₁ * d = m := Nat.mul_div_cancel' hg₁_dvd_m
    have hd_gt_one : 1 < d := by
      by_contra hle; have := Nat.mul_le_mul_left g₁ (by omega : d ≤ 1); omega
    have hd_dvd_m : d ∣ m := ⟨g₁, by rw [← hm_eq, mul_comm]⟩
    refine ⟨Nat.floorRoot d n, d, ?_, by rwa [Nat.gcd_eq_left hd_dvd_m]⟩
    have hk_ne : Nat.floorRoot d n ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by omega, hn0⟩
    apply Nat.factorization_inj hn0 (pow_ne_zero d hk_ne)
    ext p
    by_cases hp : p.Prime
    · rw [Nat.factorization_pow, Nat.factorization_floorRoot, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.floorDiv_apply, smul_eq_mul]
      have hf_eq : j * n.factorization p = m * R.factorization p := by
        simpa [Nat.factorization_pow] using congrArg (fun x : ℕ ↦ x.factorization p) hR
      have hj_eq : j / g₁ * g₁ = j := Nat.div_mul_cancel hg₁_dvd_j
      have hmul_eq : (j / g₁ * n.factorization p) * g₁ = (d * R.factorization p) * g₁ := by
        calc
          (j / g₁ * n.factorization p) * g₁ = (j / g₁ * g₁) * n.factorization p := by ring
          _ = m * R.factorization p := by rw [hj_eq, hf_eq]
          _ = (d * R.factorization p) * g₁ := by rw [← hm_eq]; ring
      have hdiv_eq := Nat.eq_of_mul_eq_mul_right hg₁_pos hmul_eq
      have hcop : Nat.Coprime d (j / g₁) := (Nat.coprime_div_gcd_div_gcd hg₁_pos).symm
      have hd_dvd_vp : d ∣ n.factorization p :=
        hcop.dvd_of_dvd_mul_left ⟨R.factorization p, by rw [hdiv_eq]⟩
      exact (Nat.mul_div_cancel' hd_dvd_vp).symm
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · rintro ⟨k, d, rfl, hgcd⟩
    let g₀ := Nat.gcd d m
    have hg₀_dvd_d : g₀ ∣ d := Nat.gcd_dvd_left d m
    have hg₀_dvd_m : g₀ ∣ m := Nat.gcd_dvd_right d m
    let r := m / g₀
    have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (by omega) hg₀_dvd_m) (by omega)
    have hr_lt : r < m := Nat.div_lt_self (by omega) hgcd
    let A := List.replicate r (k ^ d)
    obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le' hr_pos
    have hhead : A.head? = some (k ^ d) := by simp [A, hr', List.replicate_succ]
    have hlast : A.getLast? = some (k ^ d) := by
      simp only [A, hr']
      rw [List.getLast?_eq_getLast_of_ne_nil (by simp)]
      exact congrArg some (List.getLast_replicate_succ ..)
    have hA : IsMProductSeq m A := by
      refine ⟨by simp [A, hr'], List.pairwise_replicate.mpr (Or.inr le_rfl), ?_, fun w ↦ ?_⟩
      · refine ⟨k ^ (d / g₀), ?_⟩
        rw [List.prod_replicate, ← pow_mul, ← pow_mul]; congr 1
        have hd_eq : d / g₀ * g₀ = d := Nat.div_mul_cancel hg₀_dvd_d
        have hm_eq : r * g₀ = m := Nat.div_mul_cancel hg₀_dvd_m
        calc
          d * r = (d / g₀ * g₀) * r := by rw [hd_eq]
          _ = (d / g₀) * (r * g₀) := by ring
          _ = d / g₀ * m := by rw [hm_eq]
      · have hle : A.count w ≤ A.length := List.count_le_length
        rw [List.length_replicate] at hle; omega
    exact le_antisymm (g_le_of_isMProductSeq hA hhead hlast) (le_g hm (k ^ d))

/-- For $m \ge 2$ and every $k \in \mathbb{N}$, $g_m(k^m) = k^m$. -/
theorem g_pow_self {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : g m (k ^ m) = k ^ m :=
  (g_eq_self_iff hm (k ^ m)).mpr ⟨k, m, rfl, by rw [Nat.gcd_self]; omega⟩

private theorem prod_filter_mul_not {L : List ℕ} (p : ℕ → Bool) :
    (L.filter p).prod * (L.filter fun x ↦ !p x).prod = L.prod := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.filter_cons, List.filter_cons, List.prod_cons]
    cases hpa : p a <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true,
      ↓reduceIte, List.prod_cons]
    · linear_combination a * ih
    · linear_combination a * ih

private theorem exists_prod_eq_pow_of_forall_mem {m : ℕ} {B : List ℕ}
    (hB : ∀ x ∈ B, ∃ k : ℕ, x = k ^ m) : ∃ T : ℕ, B.prod = T ^ m := by
  induction B with
  | nil => exact ⟨1, by simp⟩
  | cons b rest ih =>
    obtain ⟨k, rfl⟩ := hB b (List.mem_cons_self ..)
    obtain ⟨T, hT⟩ := ih (fun x hx ↦ hB x (List.mem_cons_of_mem _ hx))
    exact ⟨k * T, by rw [List.prod_cons, hT, mul_pow]⟩

/-- For every $m \ge 2$ and every $n$ that is not an $m$-th power, there exists a corresponding
sequence for $g_m(n)$ containing no $m$-th powers. -/
theorem exists_isCorrespondingSeq_not_pow {m : ℕ} (hm : 2 ≤ m) {n : ℕ}
    (hn : ¬ ∃ k : ℕ, n = k ^ m) :
    ∃ A : List ℕ, IsCorrespondingSeq m n A ∧ ∀ x ∈ A, ¬ ∃ k : ℕ, x = k ^ m := by
  classical
  have hn0 : 0 < n := by
    rcases eq_or_ne n 0 with rfl | hne
    · exact absurd ⟨0, (zero_pow (by omega : m ≠ 0)).symm⟩ hn
    · exact Nat.pos_of_ne_zero hne
  obtain ⟨A, hA⟩ := exists_isCorrespondingSeq hm n
  have hpos : ∀ x ∈ A, 0 < x := hA.pos_of_pos hn0
  let p : ℕ → Bool := fun x ↦ decide (¬ ∃ k : ℕ, x = k ^ m)
  let A' := A.filter p
  let B := A.filter fun x ↦ !p x
  have hA'_not_pow : ∀ x ∈ A', ¬ ∃ k : ℕ, x = k ^ m := fun x hx ↦ by
    simpa [p] using (List.mem_filter.mp hx).2
  have hA'_head : A'.head? = some n := by
    obtain ⟨a, tail, hAeq⟩ := List.exists_cons_of_ne_nil hA.isMProductSeq.ne_nil
    have ha : a = n := by have hh := hA.head?; rw [hAeq] at hh; simpa using hh
    have hpn : p n = true := decide_eq_true hn
    simp [A', hAeq, ha, hpn]
  have hA'_ne : A' ≠ [] := by intro hnil; rw [hnil] at hA'_head; simp at hA'_head
  have hB_pow : ∀ x ∈ B, ∃ k : ℕ, x = k ^ m := fun x hx ↦ by
    simpa [p] using (List.mem_filter.mp hx).2
  obtain ⟨T, hT⟩ := exists_prod_eq_pow_of_forall_mem hB_pow
  have hB_pos : 0 < B.prod := List.prod_pos fun x hx ↦ hpos x (List.mem_of_mem_filter hx)
  have hTm_pos : 0 < T ^ m := hT ▸ hB_pos
  obtain ⟨R, hR⟩ := hA.isMProductSeq.exists_prod_eq_pow
  have hmul : A'.prod * T ^ m = R ^ m := by rw [← hT, prod_filter_mul_not p, hR]
  have hTdvdR : T ∣ R := by
    have hpow_dvd : T ^ m ∣ R ^ m := ⟨A'.prod, by rw [← hmul, mul_comm]⟩
    rwa [Nat.pow_dvd_iff_dvd_floorRoot, Nat.floorRoot_pow_self (by omega)] at hpow_dvd
  obtain ⟨k, rfl⟩ := hTdvdR
  have hk_pow : A'.prod = k ^ m := by
    apply Nat.eq_of_mul_eq_mul_right hTm_pos
    rw [hmul, mul_comm T k, mul_pow]
  have hA'_prod_seq : IsMProductSeq m A' :=
    ⟨hA'_ne, hA.isMProductSeq.pairwise.filter _, ⟨k, hk_pow⟩, fun w ↦
      le_trans (List.Sublist.count_le w List.filter_sublist) (hA.isMProductSeq.count_le w)⟩
  let s' := A'.getLast hA'_ne
  have hs' : A'.getLast? = some s' := List.getLast?_eq_getLast_of_ne_nil hA'_ne
  have hs'_mem_A : s' ∈ A := List.mem_of_mem_filter (List.getLast_mem hA'_ne)
  have hs'_eq : s' = g m n :=
    le_antisymm ((hA.bounds_of_mem hs'_mem_A).2) (g_le_of_isMProductSeq hA'_prod_seq hA'_head hs')
  rw [hs'_eq] at hs'
  exact ⟨A', ⟨hA'_prod_seq, hA'_head, hs'⟩, hA'_not_pow⟩

/-! ### Sequence product $A \cdot B$ and iterated sequence product $A \cdot B^k$ -/

/-- Modulo-$m$ product $A \cdot B$ of two sequences, formed by sorting the multiset in which each
element $x$ appears $(\mathrm{count}_A(x) + \mathrm{count}_B(x)) \bmod m$ times. -/
def mulSeq (m : ℕ) (A B : List ℕ) : List ℕ :=
  (((A ++ B).toFinset.val).bind fun x ↦
    Multiset.replicate ((A.count x + B.count x) % m) x).sort (· ≤ ·)

/-- Square $B^2 = B \cdot B$ under modulo-$m$ sequence multiplication. -/
abbrev sqSeq (m : ℕ) (B : List ℕ) : List ℕ := mulSeq m B B

/-- Iterated modulo-$m$ sequence product $A \cdot B^k$. -/
def iterMulSeq (m : ℕ) (A B : List ℕ) : ℕ → List ℕ
  | 0 => A
  | k + 1 => mulSeq m (iterMulSeq m A B k) B

/-- Definitional unfolding of `mulSeq`. -/
theorem mulSeq_def (m : ℕ) (A B : List ℕ) :
    mulSeq m A B =
      (((A ++ B).toFinset.val).bind fun x ↦
        Multiset.replicate ((A.count x + B.count x) % m) x).sort (· ≤ ·) := by rfl

/-- Zero-fold iterated product is `A`. -/
@[simp]
theorem iterMulSeq_zero (m : ℕ) (A B : List ℕ) : iterMulSeq m A B 0 = A := by rfl

/-- `(k + 1)`-fold iterated product multiplies the `k`-fold product on the right by `B`. -/
@[simp]
theorem iterMulSeq_succ (m : ℕ) (A B : List ℕ) (k : ℕ) :
    iterMulSeq m A B (k + 1) = mulSeq m (iterMulSeq m A B k) B := by rfl

/-- `mulSeq m A B` is always sorted in non-decreasing order. -/
theorem pairwise_le_mulSeq (m : ℕ) (A B : List ℕ) : (mulSeq m A B).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ (· ≤ ·)

private theorem eq_of_pairwise_le_of_count_eq {L₁ L₂ : List ℕ}
    (h₁ : L₁.Pairwise (· ≤ ·)) (h₂ : L₂.Pairwise (· ≤ ·))
    (hc : ∀ x : ℕ, L₁.count x = L₂.count x) : L₁ = L₂ :=
  (List.perm_iff_count.mpr hc).eq_of_pairwise' h₁ h₂

/-- Multiplicity of any integer `x` in `mulSeq m A B`. -/
@[simp]
theorem count_mulSeq (m : ℕ) (A B : List ℕ) (x : ℕ) :
    (mulSeq m A B).count x = (A.count x + B.count x) % m := by
  let S : Finset ℕ := (A ++ B).toFinset
  let f : ℕ → ℕ := fun y ↦ (A.count y + B.count y) % m
  change ((S.val.bind fun y ↦ Multiset.replicate (f y) y).sort (· ≤ ·)).count x = f x
  rw [← Multiset.coe_count, Multiset.sort_eq, Multiset.count_bind]
  change (∑ y ∈ S, Multiset.count x (Multiset.replicate (f y) y)) = f x
  simp_rw [Multiset.count_replicate]
  rw [Finset.sum_ite_eq']
  split_ifs with hx
  · rfl
  · simp only [S, List.mem_toFinset, List.mem_append, not_or] at hx
    simp [f, List.count_eq_zero.mpr hx.1, List.count_eq_zero.mpr hx.2]

/-- Membership characterization for `mulSeq m A B`. -/
theorem mem_mulSeq_iff {m : ℕ} {A B : List ℕ} {x : ℕ} :
    x ∈ mulSeq m A B ↔ (A.count x + B.count x) % m ≠ 0 := by
  rw [← List.count_pos_iff, count_mulSeq, Nat.pos_iff_ne_zero]

/-- Every member of `mulSeq m A B` belongs to `A` or `B`. -/
theorem mem_or_mem_of_mem_mulSeq {m : ℕ} {A B : List ℕ} {x : ℕ} (hx : x ∈ mulSeq m A B) :
    x ∈ A ∨ x ∈ B := by
  rw [mem_mulSeq_iff] at hx; by_contra hnor; rw [not_or] at hnor
  rw [List.count_eq_zero.mpr hnor.1, List.count_eq_zero.mpr hnor.2] at hx; simp at hx

/-- Commutativity of `mulSeq`: $A \cdot B = B \cdot A$. -/
theorem mulSeq_comm (m : ℕ) (A B : List ℕ) : mulSeq m A B = mulSeq m B A := by
  apply eq_of_pairwise_le_of_count_eq (pairwise_le_mulSeq m A B) (pairwise_le_mulSeq m B A)
  intro x; simp [add_comm]

/-- Associativity of `mulSeq`: $(A \cdot B) \cdot C = A \cdot (B \cdot C)$. -/
theorem mulSeq_assoc (m : ℕ) (A B C : List ℕ) :
    mulSeq m (mulSeq m A B) C = mulSeq m A (mulSeq m B C) := by
  apply eq_of_pairwise_le_of_count_eq (pairwise_le_mulSeq ..) (pairwise_le_mulSeq ..)
  intro x
  rw [count_mulSeq, count_mulSeq, count_mulSeq, count_mulSeq, Nat.mod_add_mod, Nat.add_mod_mod,
    add_assoc]

/-- Associativity for squaring: $(A \cdot B) \cdot B = A \cdot B^2$. -/
theorem mulSeq_assoc_sq (m : ℕ) (A B : List ℕ) :
    mulSeq m (mulSeq m A B) B = mulSeq m A (sqSeq m B) :=
  mulSeq_assoc m A B B

/-- Multiplicity of any integer `x` in the iterated product `iterMulSeq m A B k` when `A` is an
$m$-product sequence. -/
theorem count_iterMulSeq {m : ℕ} {A : List ℕ} (hA : IsMProductSeq m A) (B : List ℕ) (k x : ℕ) :
    (iterMulSeq m A B k).count x = (A.count x + k * B.count x) % m := by
  induction k with
  | zero =>
    simp only [iterMulSeq_zero, zero_mul, add_zero]
    exact (Nat.mod_eq_of_lt (hA.count_lt x)).symm
  | succ k ih =>
    rw [iterMulSeq_succ, count_mulSeq, ih, Nat.mod_add_mod]; congr 1; ring

private theorem prod_eq_finset_prod_pow_count {L : List ℕ} {S : Finset ℕ}
    (hsub : ∀ x ∈ L, x ∈ S) : L.prod = ∏ x ∈ S, x ^ L.count x := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ha : a ∈ S := hsub a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x ∈ S := fun x hx ↦ hsub x (List.mem_cons_of_mem a hx)
    have herase : ∏ x ∈ S.erase a, x ^ rest.count x = ∏ x ∈ S.erase a, x ^ (a :: rest).count x := by
      apply Finset.prod_congr rfl; intro x hx
      have hne : a ≠ x := (Finset.ne_of_mem_erase hx).symm
      simp [hne]
    rw [List.prod_cons, ih hrest, ← Finset.mul_prod_erase S _ ha, ← mul_assoc, ← pow_succ',
      ← List.count_cons_self, herase,
      Finset.mul_prod_erase S (fun x ↦ x ^ (a :: rest).count x) ha]

/-- General closure of $m$-product sequences under `mulSeq`: if `A` and `B` are $m$-product
sequences such that `mulSeq m A B` is non-empty and either all elements of `A` and `B` are positive
or `0` remains in `mulSeq m A B`, then `mulSeq m A B` is an $m$-product sequence. -/
theorem isMProductSeq_mulSeq {m : ℕ} {A B : List ℕ}
    (hA : IsMProductSeq m A) (hB : IsMProductSeq m B)
    (hne : ∃ x : ℕ, (A.count x + B.count x) % m ≠ 0)
    (hzero : (∀ x ∈ A, 0 < x) ∧ (∀ x ∈ B, 0 < x) ∨ (A.count 0 + B.count 0) % m ≠ 0) :
    IsMProductSeq m (mulSeq m A B) := by
  have hm : 2 ≤ m := hA.two_le
  have hne_nil : mulSeq m A B ≠ [] := by
    obtain ⟨x, hx⟩ := hne; exact List.ne_nil_of_mem (mem_mulSeq_iff.mpr hx)
  have hcnt : ∀ w : ℕ, (mulSeq m A B).count w ≤ m - 1 := fun w ↦ by
    rw [count_mulSeq]; have := Nat.mod_lt (A.count w + B.count w) (by omega : 0 < m); omega
  refine ⟨hne_nil, pairwise_le_mulSeq m A B, ?_, hcnt⟩
  rcases hzero with ⟨hApos, hBpos⟩ | h0
  · let S : Finset ℕ := (A ++ B).toFinset
    have hS_pos : ∀ x ∈ S, 0 < x := by
      intro x hx; simp only [S, List.mem_toFinset, List.mem_append] at hx
      exact hx.elim (hApos x) (hBpos x)
    have hA_sub : ∀ x ∈ A, x ∈ S := fun x hx ↦ List.mem_toFinset.mpr (List.mem_append_left B hx)
    have hB_sub : ∀ x ∈ B, x ∈ S := fun x hx ↦ List.mem_toFinset.mpr (List.mem_append_right A hx)
    have hC_sub : ∀ x ∈ mulSeq m A B, x ∈ S := fun x hx ↦
      (mem_or_mem_of_mem_mulSeq hx).elim (hA_sub x) (hB_sub x)
    let Q : ℕ := ∏ x ∈ S, x ^ ((A.count x + B.count x) / m)
    have hQm_pos : 0 < Q ^ m := pow_pos (Finset.prod_pos fun x hx ↦ pow_pos (hS_pos x hx) _) m
    have hprod_id : A.prod * B.prod = Q ^ m * (mulSeq m A B).prod := by
      rw [prod_eq_finset_prod_pow_count hA_sub, prod_eq_finset_prod_pow_count hB_sub,
        prod_eq_finset_prod_pow_count hC_sub, ← Finset.prod_mul_distrib, ← Finset.prod_pow,
        ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; rintro x -
      rw [count_mulSeq, ← pow_add, ← pow_mul, mul_comm _ m, ← pow_add, Nat.div_add_mod]
    obtain ⟨R₁, hR₁⟩ := hA.exists_prod_eq_pow
    obtain ⟨R₂, hR₂⟩ := hB.exists_prod_eq_pow
    have hR_eq : (R₁ * R₂) ^ m = Q ^ m * (mulSeq m A B).prod := by
      rw [mul_pow, ← hR₁, ← hR₂, hprod_id]
    have hQdvd : Q ∣ R₁ * R₂ := by
      have hpow_dvd : Q ^ m ∣ (R₁ * R₂) ^ m := ⟨(mulSeq m A B).prod, hR_eq⟩
      rwa [Nat.pow_dvd_iff_dvd_floorRoot, Nat.floorRoot_pow_self (by omega)] at hpow_dvd
    obtain ⟨K, hK⟩ := hQdvd
    exact ⟨K, Nat.eq_of_mul_eq_mul_left hQm_pos (by rw [← hR_eq, hK, mul_pow])⟩
  · exact ⟨0, by rw [zero_pow (by omega : m ≠ 0)]; exact List.prod_eq_zero (mem_mulSeq_iff.mpr h0)⟩

private theorem head?_eq_of_pairwise_le_of_mem_of_forall_le {a : ℕ} {L : List ℕ}
    (hpw : L.Pairwise (· ≤ ·)) (hmem : a ∈ L) (hle : ∀ x ∈ L, a ≤ x) :
    L.head? = some a := by
  cases L with
  | nil => simp at hmem
  | cons c rest =>
    simp only [List.head?_cons, Option.some.injEq]
    exact le_antisymm (head_le_of_pairwise_le hpw rfl hmem) (hle c (List.mem_cons_self ..))

private theorem getLast?_eq_of_pairwise_le_of_mem_of_forall_le {b : ℕ} {L : List ℕ}
    (hpw : L.Pairwise (· ≤ ·)) (hmem : b ∈ L) (hle : ∀ x ∈ L, x ≤ b) :
    L.getLast? = some b := by
  have hne : L ≠ [] := List.ne_nil_of_mem hmem
  have hc := List.getLast?_eq_getLast_of_ne_nil hne
  rw [hc, Option.some.injEq]
  exact le_antisymm (hle _ (List.getLast_mem hne)) (le_getLast_of_pairwise_le hpw hc hmem)

/-- Explicit form of the sequence-product theorem on `mulSeq m A B`: if $A$ and $B$ are $m$-product
sequences with $a_1 < b_1$ and $a_t = b_{t'}$, then $C = A \cdot B$ is an $m$-product sequence
starting at $a_1$ with multiplicity $\mathrm{count}_A(a_1)$, ending at some $c_r \le a_t$, and
containing $a_t$ with multiplicity $(\mathrm{count}_A(a_t) + \mathrm{count}_B(a_t)) \bmod m$. -/
theorem isMProductSeq_mulSeq_of_head_lt_of_getLast_eq {m a₁ b₁ a_t : ℕ} {A B : List ℕ}
    (hA : IsMProductSeq m A) (hB : IsMProductSeq m B)
    (ha₁ : A.head? = some a₁) (hb₁ : B.head? = some b₁) (hab₁ : a₁ < b₁)
    (ha_t : A.getLast? = some a_t) (hb_t : B.getLast? = some a_t) :
    IsMProductSeq m (mulSeq m A B) ∧
      (mulSeq m A B).head? = some a₁ ∧
      (∃ c_r : ℕ, (mulSeq m A B).getLast? = some c_r ∧ c_r ≤ a_t) ∧
      (mulSeq m A B).count a₁ = A.count a₁ ∧
      (mulSeq m A B).count a_t = (A.count a_t + B.count a_t) % m := by
  have hB_cnt_a₁ : B.count a₁ = 0 :=
    List.count_eq_zero.mpr fun hmem ↦ not_le_of_gt hab₁ (hB.head_le_of_mem hb₁ hmem)
  have hA_cnt_a₁_pos : 1 ≤ A.count a₁ := (hA.count_bounds_of_head? ha₁).1
  have hA_cnt_a₁_lt : A.count a₁ < m := hA.count_lt a₁
  have hC_cnt_a₁ : (mulSeq m A B).count a₁ = A.count a₁ := by
    rw [count_mulSeq, hB_cnt_a₁, add_zero, Nat.mod_eq_of_lt hA_cnt_a₁_lt]
  have ha₁_mod : (A.count a₁ + B.count a₁) % m ≠ 0 := by
    rw [hB_cnt_a₁, add_zero, Nat.mod_eq_of_lt hA_cnt_a₁_lt]; omega
  have hzero : (∀ x ∈ A, 0 < x) ∧ (∀ x ∈ B, 0 < x) ∨ (A.count 0 + B.count 0) % m ≠ 0 := by
    rcases eq_or_ne a₁ 0 with rfl | ha₁_ne
    · exact Or.inr ha₁_mod
    · exact Or.inl ⟨fun x hx ↦ hA.pos_of_head?_pos ha₁ (by omega) hx,
        fun x hx ↦ hB.pos_of_head?_pos hb₁ (by omega) hx⟩
  have hC : IsMProductSeq m (mulSeq m A B) := isMProductSeq_mulSeq hA hB ⟨a₁, ha₁_mod⟩ hzero
  have hbounds : ∀ x ∈ mulSeq m A B, a₁ ≤ x ∧ x ≤ a_t := fun x hx ↦ by
    rcases mem_or_mem_of_mem_mulSeq hx with hxA | hxB
    · exact hA.bounds_of_mem ha₁ ha_t hxA
    · have hb := hB.bounds_of_mem hb₁ hb_t hxB; omega
  have hC_head : (mulSeq m A B).head? = some a₁ :=
    head?_eq_of_pairwise_le_of_mem_of_forall_le hC.pairwise (mem_mulSeq_iff.mpr ha₁_mod)
      fun x hx ↦ (hbounds x hx).1
  let c_r := (mulSeq m A B).getLast hC.ne_nil
  exact ⟨hC, hC_head, ⟨c_r, List.getLast?_eq_getLast_of_ne_nil hC.ne_nil,
    (hbounds c_r (List.getLast_mem hC.ne_nil)).2⟩, hC_cnt_a₁, count_mulSeq m A B a_t⟩

/-- Existential form of the sequence-product theorem: given two $m$-product sequences $A$ and $B$
with $a_1 < b_1$ and $a_t = b_{t'}$, there exists an $m$-product sequence $C$ starting at $a_1$
with $\mathrm{count}_C(a_1) = \mathrm{count}_A(a_1)$, ending at some $c_r \le a_t$, and satisfying
$\mathrm{count}_C(a_t) = (\mathrm{count}_A(a_t) + \mathrm{count}_B(a_t)) \bmod m$. -/
theorem exists_isMProductSeq_of_head_lt_of_getLast_eq {m a₁ b₁ a_t : ℕ} {A B : List ℕ}
    (hA : IsMProductSeq m A) (hB : IsMProductSeq m B)
    (ha₁ : A.head? = some a₁) (hb₁ : B.head? = some b₁) (hab₁ : a₁ < b₁)
    (ha_t : A.getLast? = some a_t) (hb_t : B.getLast? = some a_t) :
    ∃ C : List ℕ,
      IsMProductSeq m C ∧
        C.head? = some a₁ ∧
        (∃ c_r : ℕ, C.getLast? = some c_r ∧ c_r ≤ a_t) ∧
        C.count a₁ = A.count a₁ ∧
        C.count a_t = (A.count a_t + B.count a_t) % m :=
  ⟨mulSeq m A B, isMProductSeq_mulSeq_of_head_lt_of_getLast_eq hA hB ha₁ hb₁ hab₁ ha_t hb_t⟩

/-- Iterated sequence-product theorem for $D = A \cdot B^k$: under the hypotheses $a_1 < b_1$ and
$a_t = b_{t'}$, $D$ is an $m$-product sequence starting at $a_1$ with multiplicity
$\mathrm{count}_A(a_1)$, ending at some $d_r \le a_t$, and containing $a_t$ with multiplicity
$(\mathrm{count}_A(a_t) + k \cdot \mathrm{count}_B(a_t)) \bmod m$. -/
theorem isMProductSeq_iterMulSeq {m a₁ b₁ a_t : ℕ} {A B : List ℕ}
    (hA : IsMProductSeq m A) (hB : IsMProductSeq m B)
    (ha₁ : A.head? = some a₁) (hb₁ : B.head? = some b₁) (hab₁ : a₁ < b₁)
    (ha_t : A.getLast? = some a_t) (hb_t : B.getLast? = some a_t) (k : ℕ) :
    IsMProductSeq m (iterMulSeq m A B k) ∧
      (iterMulSeq m A B k).head? = some a₁ ∧
      (∃ d_r : ℕ, (iterMulSeq m A B k).getLast? = some d_r ∧ d_r ≤ a_t) ∧
      (iterMulSeq m A B k).count a₁ = A.count a₁ ∧
      (iterMulSeq m A B k).count a_t = (A.count a_t + k * B.count a_t) % m := by
  have hB_cnt_a₁ : B.count a₁ = 0 :=
    List.count_eq_zero.mpr fun hmem ↦ not_le_of_gt hab₁ (hB.head_le_of_mem hb₁ hmem)
  have hA_cnt_a₁_pos : 1 ≤ A.count a₁ := (hA.count_bounds_of_head? ha₁).1
  have hA_cnt_a₁_lt : A.count a₁ < m := hA.count_lt a₁
  suffices hinv : ∀ n : ℕ,
      IsMProductSeq m (iterMulSeq m A B n) ∧
        (iterMulSeq m A B n).head? = some a₁ ∧
        (∀ x ∈ iterMulSeq m A B n, x ≤ a_t) ∧
        (iterMulSeq m A B n).count a₁ = A.count a₁ by
    obtain ⟨hD, hD_head, hD_le, hD_cnt⟩ := hinv k
    let d_r := (iterMulSeq m A B k).getLast hD.ne_nil
    exact ⟨hD, hD_head, ⟨d_r, List.getLast?_eq_getLast_of_ne_nil hD.ne_nil,
      hD_le d_r (List.getLast_mem hD.ne_nil)⟩, hD_cnt, count_iterMulSeq hA B k a_t⟩
  intro n
  induction n with
  | zero => exact ⟨hA, ha₁, fun x hx ↦ hA.le_getLast_of_mem ha_t hx, rfl⟩
  | succ n ih =>
    obtain ⟨hD, hD_head, hD_le, hD_cnt⟩ := ih
    rw [iterMulSeq_succ]
    have ha₁_mod : ((iterMulSeq m A B n).count a₁ + B.count a₁) % m ≠ 0 := by
      rw [hD_cnt, hB_cnt_a₁, add_zero, Nat.mod_eq_of_lt hA_cnt_a₁_lt]; omega
    have hzero : (∀ x ∈ iterMulSeq m A B n, 0 < x) ∧ (∀ x ∈ B, 0 < x) ∨
        ((iterMulSeq m A B n).count 0 + B.count 0) % m ≠ 0 := by
      rcases eq_or_ne a₁ 0 with rfl | ha₁_ne
      · exact Or.inr ha₁_mod
      · exact Or.inl ⟨fun x hx ↦ hD.pos_of_head?_pos hD_head (by omega) hx,
          fun x hx ↦ hB.pos_of_head?_pos hb₁ (by omega) hx⟩
    have hD' := isMProductSeq_mulSeq hD hB ⟨a₁, ha₁_mod⟩ hzero
    have hbounds : ∀ x ∈ mulSeq m (iterMulSeq m A B n) B, a₁ ≤ x ∧ x ≤ a_t := fun x hx ↦ by
      rcases mem_or_mem_of_mem_mulSeq hx with hxD | hxB
      · exact ⟨hD.head_le_of_mem hD_head hxD, hD_le x hxD⟩
      · have hb := hB.bounds_of_mem hb₁ hb_t hxB; omega
    refine ⟨hD', head?_eq_of_pairwise_le_of_mem_of_forall_le hD'.pairwise
      (mem_mulSeq_iff.mpr ha₁_mod) (fun x hx ↦ (hbounds x hx).1), fun x hx ↦ (hbounds x hx).2, ?_⟩
    rw [count_mulSeq, hD_cnt, hB_cnt_a₁, add_zero, Nat.mod_eq_of_lt hA_cnt_a₁_lt]

/-- Left-endpoint dual of `isMProductSeq_iterMulSeq`: if $A$ and $B$ are $m$-product sequences both
starting at $a_1 > 0$ and ending at $a_t$ and $b_{t'}$ with $b_{t'} < a_t$, then $D = A \cdot B^k$
is an $m$-product sequence ending at $a_t$ with multiplicity $\mathrm{count}_A(a_t)$, starting at
some $d_1 \ge a_1$, and containing $a_1$ with multiplicity
$(\mathrm{count}_A(a_1) + k \cdot \mathrm{count}_B(a_1)) \bmod m$. -/
theorem isMProductSeq_iterMulSeq_of_pos_head_eq_of_getLast_lt {m a₁ a_t b_t : ℕ} {A B : List ℕ}
    (hA : IsMProductSeq m A) (hB : IsMProductSeq m B)
    (ha₁ : A.head? = some a₁) (hb₁ : B.head? = some a₁) (ha₁_pos : 0 < a₁)
    (ha_t : A.getLast? = some a_t) (hb_t : B.getLast? = some b_t) (hbt_lt : b_t < a_t) (k : ℕ) :
    IsMProductSeq m (iterMulSeq m A B k) ∧
      (iterMulSeq m A B k).getLast? = some a_t ∧
      (∃ d₁ : ℕ, (iterMulSeq m A B k).head? = some d₁ ∧ a₁ ≤ d₁) ∧
      (iterMulSeq m A B k).count a_t = A.count a_t ∧
      (iterMulSeq m A B k).count a₁ = (A.count a₁ + k * B.count a₁) % m := by
  have hB_cnt_at : B.count a_t = 0 :=
    List.count_eq_zero.mpr fun hmem ↦ not_le_of_gt hbt_lt (hB.le_getLast_of_mem hb_t hmem)
  have hA_cnt_at_pos : 1 ≤ A.count a_t := (hA.count_bounds_of_getLast? ha_t).1
  have hA_cnt_at_lt : A.count a_t < m := hA.count_lt a_t
  suffices hinv : ∀ n : ℕ,
      IsMProductSeq m (iterMulSeq m A B n) ∧
        (iterMulSeq m A B n).getLast? = some a_t ∧
        (∀ x ∈ iterMulSeq m A B n, a₁ ≤ x) ∧
        (iterMulSeq m A B n).count a_t = A.count a_t by
    obtain ⟨hD, hD_last, hD_ge, hD_cnt⟩ := hinv k
    obtain ⟨d₁, _, hd₁_eq⟩ := List.exists_cons_of_ne_nil hD.ne_nil
    have hd₁ : (iterMulSeq m A B k).head? = some d₁ := by simp [hd₁_eq]
    exact ⟨hD, hD_last, ⟨d₁, hd₁, hD_ge d₁ (List.mem_of_mem_head? hd₁)⟩, hD_cnt,
      count_iterMulSeq hA B k a₁⟩
  intro n
  induction n with
  | zero => exact ⟨hA, ha_t, fun x hx ↦ hA.head_le_of_mem ha₁ hx, rfl⟩
  | succ n ih =>
    obtain ⟨hD, hD_last, hD_ge, hD_cnt⟩ := ih
    rw [iterMulSeq_succ]
    have hat_mod : ((iterMulSeq m A B n).count a_t + B.count a_t) % m ≠ 0 := by
      rw [hD_cnt, hB_cnt_at, add_zero, Nat.mod_eq_of_lt hA_cnt_at_lt]; omega
    have hD_pos : ∀ x ∈ iterMulSeq m A B n, 0 < x := fun x hx ↦ lt_of_lt_of_le ha₁_pos (hD_ge x hx)
    have hB_pos : ∀ x ∈ B, 0 < x := fun x hx ↦ hB.pos_of_head?_pos hb₁ ha₁_pos hx
    have hD' := isMProductSeq_mulSeq hD hB ⟨a_t, hat_mod⟩ (Or.inl ⟨hD_pos, hB_pos⟩)
    have hbounds : ∀ x ∈ mulSeq m (iterMulSeq m A B n) B, a₁ ≤ x ∧ x ≤ a_t := fun x hx ↦ by
      rcases mem_or_mem_of_mem_mulSeq hx with hxD | hxB
      · exact ⟨hD_ge x hxD, hD.le_getLast_of_mem hD_last hxD⟩
      · have hb := hB.bounds_of_mem hb₁ hb_t hxB; omega
    refine ⟨hD', getLast?_eq_of_pairwise_le_of_mem_of_forall_le hD'.pairwise
      (mem_mulSeq_iff.mpr hat_mod) (fun x hx ↦ (hbounds x hx).2), fun x hx ↦ (hbounds x hx).1, ?_⟩
    rw [count_mulSeq, hD_cnt, hB_cnt_at, add_zero, Nat.mod_eq_of_lt hA_cnt_at_lt]

/-! ### Prime-divisibility lower bounds and divisibility monotonicity -/

private theorem sum_map_eq_count_mul_add_filter_ne {L : List ℕ} (f : ℕ → ℕ) (x₀ : ℕ) :
    (L.map f).sum = L.count x₀ * f x₀ + ((L.filter fun x ↦ x != x₀).map f).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons, List.count_cons]
    by_cases h : a = x₀
    · subst h; simp; ring
    · have hbne : (a != x₀) = true := bne_iff_ne.mpr h
      simp [hbne, h]; ring

/-- If $k p^j$ is the smallest multiple of a prime $p$ in an $m$-product sequence $A$ ($m \ge 2$,
$\gcd(k, p) = 1$, $\gcd(j, m) = 1$), then $A$ contains a distinct term $r p^s$ with
$\gcd(r, p) = 1$ and $m \nmid s$. -/
theorem exists_distinct_mul_prime_pow_of_min_dvd {m p k j : ℕ} {A : List ℕ}
    (hm : 2 ≤ m) (hp : p.Prime) (hA : IsMProductSeq m A)
    (hk : Nat.Coprime k p) (hjm : Nat.Coprime j m)
    (hmem : k * p ^ j ∈ A) (hmin : ∀ x ∈ A, p ∣ x → k * p ^ j ≤ x) :
    ∃ r s : ℕ, r * p ^ s ∈ A ∧ r * p ^ s ≠ k * p ^ j ∧ Nat.Coprime r p ∧ ¬ m ∣ s := by
  have hk_ne : k ≠ 0 := by rintro rfl; exact hp.ne_one (by simpa using hk)
  have hkp_pos : 0 < k * p ^ j := mul_pos (Nat.pos_of_ne_zero hk_ne) (pow_pos hp.pos j)
  have hpos : ∀ x ∈ A, 0 < x := fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · exfalso; have := hmin 0 hx (dvd_zero p); omega
    · exact Nat.pos_of_ne_zero hx0
  have hdvd_sum : m ∣ (A.map fun x ↦ x.factorization p).sum :=
    (exists_prod_eq_pow_iff_forall_prime_dvd_sum (by omega) hpos).mp hA.exists_prod_eq_pow p hp
  by_contra hnone; push Not at hnone
  let x₀ := k * p ^ j
  have hx₀_fact : x₀.factorization p = j :=
    (exactPrimePowDvd_mul_prime_pow hp hk).factorization_eq hp
  have hrest_dvd : m ∣ ((A.filter fun x ↦ x != x₀).map fun x ↦ x.factorization p).sum := by
    apply List.dvd_sum; intro y hy
    obtain ⟨x, hx_filt, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hx_mem, hx_bne⟩ := List.mem_filter.mp hx_filt
    have hx_ne_x₀ : x ≠ x₀ := bne_iff_ne.mp hx_bne
    have hx_ne_zero : x ≠ 0 := (hpos x hx_mem).ne'
    have hcop_div := (exactPrimePowDvd_factorization hp hx_ne_zero).coprime_div hp
    exact hnone (x / p ^ x.factorization p) (x.factorization p)
      (hcop_div.2.symm ▸ hx_mem) (hcop_div.2.symm ▸ hx_ne_x₀) hcop_div.1
  rw [sum_map_eq_count_mul_add_filter_ne (fun x ↦ x.factorization p) x₀, hx₀_fact] at hdvd_sum
  have hdvd_mul : m ∣ A.count x₀ * j := (Nat.dvd_add_iff_left hrest_dvd).mpr hdvd_sum
  have hm_dvd_cnt : m ∣ A.count x₀ := by
    rw [mul_comm] at hdvd_mul; exact hjm.symm.dvd_of_dvd_mul_left hdvd_mul
  have hcnt_pos : 1 ≤ A.count x₀ := List.count_pos_iff.mpr hmem
  have hm_le_cnt : m ≤ A.count x₀ := Nat.le_of_dvd (by omega) hm_dvd_cnt
  have hcnt_le : A.count x₀ ≤ m - 1 := hA.count_le x₀
  omega

/-- Ergonomic multiple-of-$p$ witness version: if $k p^j$ is the smallest multiple of a prime $p$
in an $m$-product sequence $A$ ($m \ge 2$, $\gcd(k, p) = 1$, $j \ge 1$, $\gcd(j, m) = 1$), then $A$
contains a distinct term $r p^s$ with $\gcd(r, p) = 1$, $m \nmid s$, $p \mid r p^s$, and
$k p^j + p \le r p^s$. -/
theorem exists_gt_dvd_of_min_dvd {m p k j : ℕ} {A : List ℕ}
    (hm : 2 ≤ m) (hp : p.Prime) (hA : IsMProductSeq m A)
    (hk : Nat.Coprime k p) (hj : 1 ≤ j) (hjm : Nat.Coprime j m)
    (hmem : k * p ^ j ∈ A) (hmin : ∀ x ∈ A, p ∣ x → k * p ^ j ≤ x) :
    ∃ x ∈ A, p ∣ x ∧ k * p ^ j + p ≤ x := by
  obtain ⟨r, s, hrs_mem, hrs_ne, -, hs_ndvd⟩ :=
    exists_distinct_mul_prime_pow_of_min_dvd hm hp hA hk hjm hmem hmin
  have hs_pos : 1 ≤ s := by
    rcases eq_or_ne s 0 with rfl | hs0
    · exact absurd (dvd_zero m) hs_ndvd
    · omega
  have hp_dvd_rs : p ∣ r * p ^ s := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) r
  have hp_dvd_kpj : p ∣ k * p ^ j := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) k
  have hlt : k * p ^ j < r * p ^ s :=
    lt_of_le_of_ne (hmin (r * p ^ s) hrs_mem hp_dvd_rs) hrs_ne.symm
  have ⟨u, hu⟩ := hp_dvd_kpj
  have ⟨v, hv⟩ := hp_dvd_rs
  have huv : u < v := (Nat.mul_lt_mul_left hp.pos).mp (by rwa [hu, hv] at hlt)
  refine ⟨r * p ^ s, hrs_mem, hp_dvd_rs, ?_⟩
  rw [hu, hv]
  calc
    p * u + p = p * (u + 1) := by ring
    _ ≤ p * v := Nat.mul_le_mul_left p huv

/-- Prime-divisibility lower bound on $m$-product sequences: if $k p^j$ is the smallest multiple of
a prime $p$ appearing in an $m$-product sequence $A$ ($m \ge 2$, $\gcd(k, p) = 1$, $j \ge 1$,
$\gcd(j, m) = 1$), then $A$ contains a distinct term $r p^s$ with $\gcd(r, p) = 1$ and $m \nmid s$,
and the largest term $a_t$ of $A$ satisfies $k p^j + p \le a_t$. -/
theorem exists_distinct_and_add_prime_le_of_min_dvd {m p k j a_t : ℕ} {A : List ℕ}
    (hm : 2 ≤ m) (hp : p.Prime) (hA : IsMProductSeq m A)
    (hk : Nat.Coprime k p) (hj : 1 ≤ j) (hjm : Nat.Coprime j m)
    (hmem : k * p ^ j ∈ A) (hmin : ∀ x ∈ A, p ∣ x → k * p ^ j ≤ x)
    (hlast : A.getLast? = some a_t) :
    (∃ r s : ℕ, r * p ^ s ∈ A ∧ r * p ^ s ≠ k * p ^ j ∧ Nat.Coprime r p ∧ ¬ m ∣ s) ∧
      k * p ^ j + p ≤ a_t := by
  refine ⟨exists_distinct_mul_prime_pow_of_min_dvd hm hp hA hk hjm hmem hmin, ?_⟩
  obtain ⟨x, hx_mem, -, hx_ge⟩ := exists_gt_dvd_of_min_dvd hm hp hA hk hj hjm hmem hmin
  exact le_trans hx_ge (hA.le_getLast_of_mem hlast hx_mem)

/-- If $p$ is prime, $p^j \parallel n$ with $j \ge 1$, and $\gcd(j, m) = 1$ ($m \ge 2$), then
$n + p \le g_m(n)$. -/
theorem add_prime_le_g {m p j n : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (hj : 1 ≤ j)
    (hcop : Nat.Coprime j m) (hpn : ExactPrimePowDvd p j n) : n + p ≤ g m n := by
  obtain ⟨A, hA, hhead, hlast⟩ := exists_isCorrespondingSeq hm n
  obtain ⟨hk_cop, hk_eq⟩ := hpn.coprime_div hp
  have hmem : n / p ^ j * p ^ j ∈ A := hk_eq.symm ▸ List.mem_of_mem_head? hhead
  have hmin : ∀ x ∈ A, p ∣ x → n / p ^ j * p ^ j ≤ x := fun x hx _ ↦
    hk_eq.symm ▸ hA.head_le_of_mem hhead hx
  have hres := exists_distinct_and_add_prime_le_of_min_dvd hm hp hA hk_cop hj hcop hmem hmin hlast
  simpa [hk_eq] using hres.2

/-- For every $m \ge 2$ and every prime $p$, $2 p \le g_m(p)$. -/
theorem two_mul_le_g_of_prime {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime) : 2 * p ≤ g m p := by
  have hexact : ExactPrimePowDvd p 1 p := by
    simpa using exactPrimePowDvd_mul_prime_pow (k := 1) hp (Nat.coprime_one_left p)
  have hle := add_prime_le_g hm hp le_rfl (Nat.coprime_one_left m) hexact
  omega

private theorem pairwise_le_flatMap_replicate (q : ℕ) {L : List ℕ} (hpw : L.Pairwise (· ≤ ·)) :
    (L.flatMap fun x ↦ List.replicate q x).Pairwise (· ≤ ·) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hpw.2, fun u hu v hv ↦ ?_⟩
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hu
    obtain ⟨y, hy, hv_rep⟩ := List.mem_flatMap.mp hv
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hv_rep
    exact hpw.1 v hy

/-- Multiplicity-scaling operation: repeating each term of an $l$-product sequence $m / l$ times
when $l \mid m$ and $m > 0$ produces an $m$-product sequence with the same endpoints and distinct
elements. -/
theorem isMProductSeq_flatMap_replicate {l m : ℕ} {A : List ℕ}
    (hA : IsMProductSeq l A) (hdvd : l ∣ m) (hm : 0 < m) :
    IsMProductSeq m (A.flatMap fun x ↦ List.replicate (m / l) x) := by
  have hl : 2 ≤ l := hA.two_le
  let q := m / l
  have hlq : l * q = m := Nat.mul_div_cancel' hdvd
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
  have hne : (A.flatMap fun x ↦ List.replicate q x) ≠ [] := by
    obtain ⟨a, tail, rfl⟩ := List.exists_cons_of_ne_nil hA.ne_nil
    obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le' hq_pos
    simp [hq', List.replicate_succ]
  have hprod : ∃ R : ℕ, (A.flatMap fun x ↦ List.replicate q x).prod = R ^ m := by
    obtain ⟨R, hR⟩ := hA.exists_prod_eq_pow
    have hprod_pow : ∀ L : List ℕ, (L.flatMap fun x ↦ List.replicate q x).prod = L.prod ^ q := by
      intro L; induction L with | nil => simp | cons a rest ih => simp [ih, mul_pow]
    exact ⟨R, by rw [hprod_pow A, hR, ← pow_mul, hlq]⟩
  have hcnt : ∀ w : ℕ, (A.flatMap fun x ↦ List.replicate q x).count w ≤ m - 1 := by
    intro w
    have hcnt_mul : ∀ L : List ℕ,
        (L.flatMap fun x ↦ List.replicate q x).count w = q * L.count w := by
      intro L
      induction L with
      | nil => simp
      | cons a rest ih =>
        rw [List.flatMap_cons, List.count_append, List.count_replicate, ih, List.count_cons]
        by_cases h : a = w
        · subst h; simp; ring
        · simp [beq_false_of_ne h]
    rw [hcnt_mul A]
    have hle : q * A.count w ≤ q * (l - 1) := Nat.mul_le_mul_left q (hA.count_le w)
    have hmul : q * (l - 1) = m - q := by
      rw [Nat.mul_sub_left_distrib, mul_comm q l, hlq, mul_one]
    omega
  exact ⟨hne, pairwise_le_flatMap_replicate q hA.pairwise, hprod, hcnt⟩

/-- First element of `A.flatMap (List.replicate q ·)` for $q \ge 1$. -/
theorem head?_flatMap_replicate {q : ℕ} (hq : 1 ≤ q) (A : List ℕ) :
    (A.flatMap fun x ↦ List.replicate q x).head? = A.head? := by
  cases A with
  | nil => rfl
  | cons a rest => obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq; simp [List.replicate_succ]

/-- Last element of `A.flatMap (List.replicate q ·)` for $q \ge 1$. -/
theorem getLast?_flatMap_replicate {q : ℕ} (hq : 1 ≤ q) (A : List ℕ) :
    (A.flatMap fun x ↦ List.replicate q x).getLast? = A.getLast? := by
  induction A with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getLast?_singleton]
      rw [List.getLast?_eq_getLast_of_ne_nil (by simp)]
      exact congrArg some (List.getLast_replicate_succ ..)
    | cons b tail =>
      obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le' hq
      have hne : ((b :: tail).flatMap fun x ↦ List.replicate q x) ≠ [] := by
        simp [hq', List.replicate_succ]
      rw [List.flatMap_cons, List.getLast?_append_of_ne_nil _ hne, ih]; simp

/-- Distinct elements of `A.flatMap (List.replicate q ·)` for $q \ge 1$. -/
theorem toFinset_flatMap_replicate {q : ℕ} (hq : 1 ≤ q) (A : List ℕ) :
    (A.flatMap fun x ↦ List.replicate q x).toFinset = A.toFinset := by
  ext x; simp [Nat.ne_of_gt hq]

/-- Divisibility monotonicity of the generalized Graham function: if $l \ge 2$ and $l \mid m$,
then $g_m(n) \le g_l(n)$ for all $n \in \mathbb{N}$. -/
theorem g_le_g_of_dvd {l m : ℕ} (hl : 2 ≤ l) (hdvd : l ∣ m) (n : ℕ) : g m n ≤ g l n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hempty :
        {s : ℕ | ∃ A : List ℕ, IsMProductSeq 0 A ∧ A.head? = some n ∧ A.getLast? = some s} =
          ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro A hA; have := hA.two_le; omega
    rw [g_def, hempty, Nat.sInf_empty]
    exact Nat.zero_le _
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hq_pos : 1 ≤ m / l := Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) (by omega)
    obtain ⟨A, hA, hhead, hlast⟩ := exists_isCorrespondingSeq hl n
    have hB := isMProductSeq_flatMap_replicate hA hdvd hm_pos
    have hB_head : (A.flatMap fun x ↦ List.replicate (m / l) x).head? = some n := by
      rw [head?_flatMap_replicate hq_pos, hhead]
    have hB_last : (A.flatMap fun x ↦ List.replicate (m / l) x).getLast? = some (g l n) := by
      rw [getLast?_flatMap_replicate hq_pos, hlast]
    exact g_le_of_isMProductSeq hB hB_head hB_last

end Papers.arxiv_2504_19196
