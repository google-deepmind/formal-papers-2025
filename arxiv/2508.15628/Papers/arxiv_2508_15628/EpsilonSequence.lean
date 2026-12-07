module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Guimarães,
   "Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra:
   a survey", arXiv:2508.15628, https://arxiv.org/abs/2508.15628. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval

import Mathlib.Data.Int.Cast.Lemmas

/-!
# Dyadic Sign Sequence for Type-4 Grassmann Automorphisms

This module formalizes the dyadic even-index set $I \subseteq \mathbb{N}_+$ and the associated sign
sequence $(\epsilon_i)_{i \in \mathbb{N}_+}$ in $\mathbb{Z}^\times$ (together with its canonical
ring-valued image `epsilonVal R i`) used by Fideles–Gomes–Grishkov–Guimarães and Guimarães to
construct order-two automorphisms of type 4 on the infinite-dimensional Grassmann algebra. We
establish computable membership in $I$, prove the explicit initial values $\epsilon_1, \dots,
\epsilon_7$, establish the dyadic parity recurrences for odd indices, and prove by elementary
induction that $\prod_{k=1}^{2n+1} \epsilon_k = -\epsilon_n$ for every $n \in \mathbb{N}_+$.

## Main declarations

- `Papers.arxiv_2508_15628.epsIndexSet`, `Papers.arxiv_2508_15628.epsIndexSet_def`,
  `Papers.arxiv_2508_15628.mem_epsIndexSet_iff`,
  `Papers.arxiv_2508_15628.mem_epsIndexSet_two_mul_iff`, `Papers.arxiv_2508_15628.epsCond`,
  `Papers.arxiv_2508_15628.epsCond_eq_div_two`,
  `Papers.arxiv_2508_15628.instDecidableMemEpsIndexSet`: the dyadic even index set $I = \{2n \in
  \mathbb{N}_+ \mid n > 1,\ \exists m \in \mathbb{N}_+,\ 2^m \le n < 2^m + 2^{m-1}\}$ and its
  decidability structure.
- `Papers.arxiv_2508_15628.epsilonSign`, `Papers.arxiv_2508_15628.epsilonSign_def`,
  `Papers.arxiv_2508_15628.epsilonSign_even`, `Papers.arxiv_2508_15628.epsilonSign_odd`,
  `Papers.arxiv_2508_15628.epsilonSign_sq`: the unit sign sequence $\epsilon : \mathbb{N}_+ \to
  \mathbb{Z}^\times$.
- `Papers.arxiv_2508_15628.epsilonVal`, `Papers.arxiv_2508_15628.epsilonVal_def`,
  `Papers.arxiv_2508_15628.epsilonVal_sq`, `Papers.arxiv_2508_15628.epsilonVal_eq_pm_one`:
  canonical image of $\epsilon_i$ in any ring `R`.
- `Papers.arxiv_2508_15628.remark_epsilon_values`,
  `Papers.arxiv_2508_15628.remark_epsilonVal_values`: explicit values $\epsilon_1 = 1$,
  $\epsilon_2 = 1$, $\epsilon_3 = -1$, $\epsilon_4 = 1$, $\epsilon_5 = 1$, $\epsilon_6 = 1$,
  $\epsilon_7 = -1$.
- `Papers.arxiv_2508_15628.epsilonSign_four_mul_add_one`,
  `Papers.arxiv_2508_15628.epsilonSign_four_mul_add_three`: dyadic parity recurrences for odd
  indices.
- `Papers.arxiv_2508_15628.prod_epsilonSign_eq_neg`,
  `Papers.arxiv_2508_15628.list_prod_epsilonSign_eq_neg`,
  `Papers.arxiv_2508_15628.prod_epsilonVal_eq_neg`,
  `Papers.arxiv_2508_15628.list_prod_epsilonVal_eq_neg`: the prefix product identity
  $\prod_{k=1}^{2n+1} \epsilon_k = -\epsilon_n$ for all $n \in \mathbb{N}_+$.

## Source correspondence

- `Automorphism_and_gradings_-_a_survey.tex` (`arXiv:2508.15628`):
  Section 3.4, Definition 11 and Lemma 13.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15628

/-! ### Dyadic even-index set and decidability -/

/-- The dyadic subset $I \subseteq \mathbb{N}_+$ consisting of all even positive integers $2n$ with
$n > 1$ such that $2^m \le n < 2^m + 2^{m-1}$ for some $m \in \mathbb{N}_+$. -/
@[expose] def epsIndexSet : Set ℕ+ :=
  {k : ℕ+ | ∃ n : ℕ+, 1 < (n : ℕ) ∧ (k : ℕ) = 2 * (n : ℕ) ∧
    ∃ m : ℕ+, 2 ^ (m : ℕ) ≤ (n : ℕ) ∧ (n : ℕ) < 2 ^ (m : ℕ) + 2 ^ ((m : ℕ) - 1)}

/-- Definitional unfolding of `epsIndexSet`. -/
theorem epsIndexSet_def :
    epsIndexSet =
      {k : ℕ+ | ∃ n : ℕ+, 1 < (n : ℕ) ∧ (k : ℕ) = 2 * (n : ℕ) ∧
        ∃ m : ℕ+, 2 ^ (m : ℕ) ≤ (n : ℕ) ∧ (n : ℕ) < 2 ^ (m : ℕ) + 2 ^ ((m : ℕ) - 1)} :=
  rfl

/-- Membership characterization for `epsIndexSet`. -/
@[grind =]
theorem mem_epsIndexSet_iff {k : ℕ+} :
    k ∈ epsIndexSet ↔
      ∃ n : ℕ+, 1 < (n : ℕ) ∧ (k : ℕ) = 2 * (n : ℕ) ∧
        ∃ m : ℕ+, 2 ^ (m : ℕ) ≤ (n : ℕ) ∧ (n : ℕ) < 2 ^ (m : ℕ) + 2 ^ ((m : ℕ) - 1) :=
  Iff.rfl

/-- Every element of `epsIndexSet` has even underlying natural number. -/
theorem even_of_mem_epsIndexSet {k : ℕ+} (hk : k ∈ epsIndexSet) : Even (k : ℕ) := by
  obtain ⟨n, _, hkn, _⟩ := hk
  exact ⟨(n : ℕ), by omega⟩

/-- Odd positive integers do not belong to `epsIndexSet`. -/
theorem notMem_epsIndexSet_of_odd {k : ℕ+} (hk : Odd (k : ℕ)) : k ∉ epsIndexSet :=
  fun h ↦ Nat.not_even_iff_odd.mpr hk (even_of_mem_epsIndexSet h)

/-- Characterization of membership of an even positive integer `2 * n` in `epsIndexSet`. -/
@[grind =]
theorem mem_epsIndexSet_two_mul_iff {n : ℕ+} :
    2 * n ∈ epsIndexSet ↔
      1 < (n : ℕ) ∧
        ∃ m : ℕ+, 2 ^ (m : ℕ) ≤ (n : ℕ) ∧ (n : ℕ) < 2 ^ (m : ℕ) + 2 ^ ((m : ℕ) - 1) := by
  rw [mem_epsIndexSet_iff]
  constructor
  · rintro ⟨n', hn', heq, hm⟩
    have hnn' : n = n' := PNat.eq (by change 2 * (n : ℕ) = 2 * (n' : ℕ) at heq; omega)
    subst hnn'
    exact ⟨hn', hm⟩
  · rintro ⟨hn, hm⟩
    exact ⟨n, hn, rfl, hm⟩

/-- Kernel-reducible Boolean decision procedure testing whether a natural number `n` satisfies
`1 < n` and `2 ^ m ≤ n < 2 ^ m + 2 ^ (m - 1)` for some positive integer `m`. -/
@[expose] def epsCond (n : ℕ) : Bool :=
  decide (1 < n) && (List.range n).any fun m ↦
    decide (1 ≤ m ∧ 2 ^ m ≤ n ∧ n < 2 ^ m + 2 ^ (m - 1))

/-- Definitional unfolding of `epsCond`. -/
theorem epsCond_def (n : ℕ) :
    epsCond n = (decide (1 < n) && (List.range n).any fun m ↦
      decide (1 ≤ m ∧ 2 ^ m ≤ n ∧ n < 2 ^ m + 2 ^ (m - 1))) :=
  rfl

private lemma one_lt_of_two_pow_le {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 ^ m ≤ n) : 1 < n := by
  have h2 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  omega

/-- Equivalence between `epsCond n = true` and the dyadic interval condition over `ℕ+`. -/
theorem epsCond_eq_true_iff {n : ℕ} :
    epsCond n = true ↔
      1 < n ∧ ∃ m : ℕ+, 2 ^ (m : ℕ) ≤ n ∧ n < 2 ^ (m : ℕ) + 2 ^ ((m : ℕ) - 1) := by
  rw [epsCond_def, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨m, _, hdec⟩
    rw [decide_eq_true_eq] at hdec
    obtain ⟨hm1, hle, hlt⟩ := hdec
    exact ⟨⟨m, hm1⟩, hle, hlt⟩
  · rintro ⟨m, hle, hlt⟩
    refine ⟨(m : ℕ), List.mem_range.mpr (lt_of_lt_of_le Nat.lt_two_pow_self hle), ?_⟩
    rw [decide_eq_true_eq]
    exact ⟨m.pos, hle, hlt⟩

/-- Simplified characterization of `epsCond n = true` over `ℕ`, omitting the redundant `1 < n`
guard since `1 ≤ m` and `2 ^ m ≤ n` already imply `2 ≤ n`. -/
theorem epsCond_eq_true_iff_exists_nat {n : ℕ} :
    epsCond n = true ↔ ∃ m : ℕ, 1 ≤ m ∧ 2 ^ m ≤ n ∧ n < 2 ^ m + 2 ^ (m - 1) := by
  rw [epsCond_eq_true_iff]
  constructor
  · rintro ⟨_, m, hle, hlt⟩
    exact ⟨(m : ℕ), m.pos, hle, hlt⟩
  · rintro ⟨m, hm, hle, hlt⟩
    exact ⟨one_lt_of_two_pow_le hm hle, ⟨m, hm⟩, hle, hlt⟩

/-- Dyadic halving invariance of `epsCond`: for every natural number `b ≥ 3`,
`epsCond b = epsCond (b / 2)`. -/
theorem epsCond_eq_div_two {b : ℕ} (hb : 3 ≤ b) :
    epsCond b = epsCond (b / 2) := by
  apply Bool.eq_iff_iff.mpr
  rw [epsCond_eq_true_iff_exists_nat, epsCond_eq_true_iff_exists_nat]
  constructor
  · rintro ⟨m, hm, hle, hlt⟩
    have hm2 : 2 ≤ m := by
      by_contra hlt2
      have hm1 : m = 1 := by omega
      subst hm1
      change b < 3 at hlt
      omega
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    refine ⟨r + 1, by omega, ?_, ?_⟩
    · change 2 ^ r * 2 * 2 ≤ b at hle
      change 2 ^ r * 2 ≤ b / 2
      omega
    · change b < 2 ^ r * 2 * 2 + 2 ^ r * 2 at hlt
      change b / 2 < 2 ^ r * 2 + 2 ^ r
      omega
  · rintro ⟨m', hm', hle, hlt⟩
    obtain ⟨r, rfl⟩ : ∃ r, m' = r + 1 := ⟨m' - 1, by omega⟩
    refine ⟨r + 2, by omega, ?_, ?_⟩
    · change 2 ^ r * 2 ≤ b / 2 at hle
      change 2 ^ r * 2 * 2 ≤ b
      omega
    · change b / 2 < 2 ^ r * 2 + 2 ^ r at hlt
      change b < 2 ^ r * 2 * 2 + 2 ^ r * 2
      omega

/-- For `n : ℕ+`, `2 * n ∈ epsIndexSet` holds if and only if `epsCond (n : ℕ) = true`. -/
theorem mem_epsIndexSet_two_mul_iff_epsCond {n : ℕ+} :
    2 * n ∈ epsIndexSet ↔ epsCond (n : ℕ) = true := by
  rw [mem_epsIndexSet_two_mul_iff, epsCond_eq_true_iff]

/-- Characterization of `k ∈ epsIndexSet` in terms of parity and `epsCond`. -/
theorem mem_epsIndexSet_iff_epsCond {k : ℕ+} :
    k ∈ epsIndexSet ↔ Even (k : ℕ) ∧ epsCond ((k : ℕ) / 2) = true := by
  constructor
  · intro hk
    have hev : Even (k : ℕ) := even_of_mem_epsIndexSet hk
    obtain ⟨n, hn, hkn, hm⟩ := hk
    have hdiv : (k : ℕ) / 2 = (n : ℕ) := by omega
    rw [hdiv, epsCond_eq_true_iff]
    exact ⟨hev, hn, hm⟩
  · rintro ⟨hev, hcond⟩
    have hpos : 0 < (k : ℕ) / 2 := by
      have hkpos := k.pos
      obtain ⟨r, hr⟩ := hev
      omega
    let half : ℕ+ := Nat.toPNat ((k : ℕ) / 2) hpos
    have hk_eq : k = 2 * half := by
      apply PNat.eq
      change (k : ℕ) = 2 * ((k : ℕ) / 2)
      exact (Nat.two_mul_div_two_of_even hev).symm
    rw [hk_eq, mem_epsIndexSet_two_mul_iff_epsCond]
    exact hcond

/-- Computable decidability of membership in `epsIndexSet`. -/
instance instDecidableMemEpsIndexSet : DecidablePred (· ∈ epsIndexSet) :=
  fun k ↦ decidable_of_iff (Even (k : ℕ) ∧ epsCond ((k : ℕ) / 2) = true)
    mem_epsIndexSet_iff_epsCond.symm

/-! ### The unit sign sequence `epsilonSign` and ring-valued `epsilonVal` -/

/-- The dyadic sign sequence $\epsilon : \mathbb{N}_+ \to \mathbb{Z}^\times$ defined by
$\epsilon_{2n} = 1$, $\epsilon_{2n-1} = -1$ if $2n \in I$, and $\epsilon_{2n-1} = 1$ if
$2n \notin I$. -/
@[expose] def epsilonSign (i : ℕ+) : ℤˣ :=
  if Even (i : ℕ) then 1 else if i + 1 ∈ epsIndexSet then -1 else 1

/-- Definitional unfolding of `epsilonSign`. -/
theorem epsilonSign_def (i : ℕ+) :
    epsilonSign i = if Even (i : ℕ) then 1 else if i + 1 ∈ epsIndexSet then -1 else 1 :=
  rfl

/-- Single-branch characterization of `epsilonSign i`: since `i + 1` is odd whenever `i` is even,
`epsilonSign i` equals `-1` if `i + 1 ∈ epsIndexSet` and `1` otherwise. -/
theorem epsilonSign_eq_ite (i : ℕ+) :
    epsilonSign i = if i + 1 ∈ epsIndexSet then -1 else 1 := by
  rw [epsilonSign_def]
  split_ifs with hev hmem
  · exfalso
    have hodd : Odd ((i + 1 : ℕ+) : ℕ) := hev.add_one
    exact notMem_epsIndexSet_of_odd hodd hmem
  · rfl
  · rfl
  · rfl

/-- Kernel-reducible Boolean evaluation formula for `epsilonSign i`. -/
theorem epsilonSign_eq_of_epsCond (i : ℕ+) :
    epsilonSign i =
      if (i : ℕ) % 2 == 0 then 1 else if epsCond (((i : ℕ) + 1) / 2) then -1 else 1 := by
  rw [epsilonSign_def]
  by_cases hev : Even (i : ℕ)
  · have hmod : ((i : ℕ) % 2 == 0) = true := beq_iff_eq.mpr (Nat.even_iff.mp hev)
    rw [ite_eq_left hev, hmod]
    rfl
  · have hmod : ((i : ℕ) % 2 == 0) = false :=
      Bool.eq_false_iff.mpr fun h ↦ hev (Nat.even_iff.mpr (beq_iff_eq.mp h))
    rw [ite_eq_right hev, hmod]
    have hev1 : Even ((i + 1 : ℕ+) : ℕ) := Nat.even_add_one.mpr hev
    have hmem : i + 1 ∈ epsIndexSet ↔ epsCond (((i : ℕ) + 1) / 2) = true := by
      rw [mem_epsIndexSet_iff_epsCond]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hev1, h⟩⟩
    by_cases hc : epsCond (((i : ℕ) + 1) / 2) = true
    · rw [ite_eq_left (hmem.mpr hc), hc]
      rfl
    · rw [ite_eq_right (mt hmem.mp hc)]
      have hcf : epsCond (((i : ℕ) + 1) / 2) = false := Bool.eq_false_iff.mpr hc
      rw [hcf]
      rfl

/-- At any index `i : ℕ+` with `Even (i : ℕ)`, `epsilonSign i = 1`. -/
theorem epsilonSign_of_even {i : ℕ+} (hi : Even (i : ℕ)) : epsilonSign i = 1 :=
  ite_eq_left hi

/-- At any index `i : ℕ+` with `Odd (i : ℕ)`, `epsilonSign i` is `-1` if `i + 1 ∈ epsIndexSet` and
`1` otherwise. -/
theorem epsilonSign_of_odd {i : ℕ+} (_hi : Odd (i : ℕ)) :
    epsilonSign i = if i + 1 ∈ epsIndexSet then -1 else 1 :=
  epsilonSign_eq_ite i

@[simp, grind =]
theorem epsilonSign_two_mul (n : ℕ+) : epsilonSign (2 * n) = 1 :=
  epsilonSign_of_even (even_two_mul (n : ℕ))

/-- At any even positive integer `2 * n`, `epsilonSign ⟨2 * n, h⟩ = 1`. -/
theorem epsilonSign_even (n : ℕ) (h : 0 < 2 * n) : epsilonSign ⟨2 * n, h⟩ = 1 :=
  epsilonSign_of_even (even_two_mul n)

/-- At any odd positive integer `2 * n - 1` (`n : ℕ+`), `epsilonSign ⟨2 * n - 1, h⟩` equals `-1`
if `2 * n ∈ epsIndexSet` and `1` otherwise. -/
theorem epsilonSign_odd (n : ℕ+) (h : 0 < 2 * (n : ℕ) - 1) :
    epsilonSign ⟨2 * (n : ℕ) - 1, h⟩ = if 2 * n ∈ epsIndexSet then -1 else 1 := by
  change epsilonSign (Nat.toPNat (2 * (n : ℕ) - 1) h) = _
  rw [epsilonSign_eq_ite]
  have hadd : Nat.toPNat (2 * (n : ℕ) - 1) h + 1 = 2 * n := by
    apply PNat.eq
    change (2 * (n : ℕ) - 1) + 1 = 2 * (n : ℕ)
    have hn := n.pos
    omega
  rw [hadd]

/-- If `2 * n ∈ epsIndexSet`, then `epsilonSign ⟨2 * n - 1, h⟩ = -1`. -/
theorem epsilonSign_odd_of_mem {n : ℕ+} (h : 0 < 2 * (n : ℕ) - 1) (hn : 2 * n ∈ epsIndexSet) :
    epsilonSign ⟨2 * (n : ℕ) - 1, h⟩ = -1 :=
  (epsilonSign_odd n h).trans (ite_eq_left hn)

/-- If `2 * n ∉ epsIndexSet`, then `epsilonSign ⟨2 * n - 1, h⟩ = 1`. -/
theorem epsilonSign_odd_of_notMem {n : ℕ+} (h : 0 < 2 * (n : ℕ) - 1) (hn : 2 * n ∉ epsIndexSet) :
    epsilonSign ⟨2 * (n : ℕ) - 1, h⟩ = 1 :=
  (epsilonSign_odd n h).trans (ite_eq_right hn)

/-- Every term `epsilonSign i` is either `1` or `-1`. -/
theorem epsilonSign_eq_one_or_neg_one (i : ℕ+) : epsilonSign i = 1 ∨ epsilonSign i = -1 :=
  Int.units_eq_one_or (epsilonSign i)

/-- Every term `epsilonSign i` squares to `1` in `ℤˣ`. -/
@[grind =]
theorem epsilonSign_sq (i : ℕ+) : epsilonSign i ^ 2 = 1 := by
  rcases epsilonSign_eq_one_or_neg_one i with h | h <;> rw [h] <;> exact Units.ext rfl

@[grind =]
theorem epsilonSign_mul_self (i : ℕ+) : epsilonSign i * epsilonSign i = 1 := by
  rcases epsilonSign_eq_one_or_neg_one i with h | h <;> rw [h] <;> exact Units.ext rfl

@[grind =]
theorem epsilonSign_inv (i : ℕ+) : (epsilonSign i)⁻¹ = epsilonSign i := by
  rcases epsilonSign_eq_one_or_neg_one i with h | h <;> rw [h] <;> exact Units.ext rfl

/-- Canonical image of the sign `epsilonSign i` in any ring `R`. -/
@[expose] def epsilonVal (R : Type*) [Ring R] (i : ℕ+) : R :=
  ((epsilonSign i : ℤ) : R)

/-- Definitional unfolding of `epsilonVal`. -/
theorem epsilonVal_def (R : Type*) [Ring R] (i : ℕ+) :
    epsilonVal R i = ((epsilonSign i : ℤ) : R) :=
  rfl

section RingValued

variable (R : Type*) [Ring R]

/-- At any index `i : ℕ+` with `Even (i : ℕ)`, `epsilonVal R i = 1`. -/
theorem epsilonVal_of_even {i : ℕ+} (hi : Even (i : ℕ)) : epsilonVal R i = 1 := by
  rw [epsilonVal_def, epsilonSign_of_even hi, Units.val_one, Int.cast_one]

@[simp, grind =]
theorem epsilonVal_two_mul (n : ℕ+) : epsilonVal R (2 * n) = 1 :=
  epsilonVal_of_even R (even_two_mul (n : ℕ))

/-- At any even positive integer `2 * n`, `epsilonVal R ⟨2 * n, h⟩ = 1`. -/
theorem epsilonVal_even (n : ℕ) (h : 0 < 2 * n) : epsilonVal R ⟨2 * n, h⟩ = 1 :=
  epsilonVal_of_even R (even_two_mul n)

/-- At any odd positive integer `2 * n - 1` (`n : ℕ+`), `epsilonVal R ⟨2 * n - 1, h⟩` equals `-1`
if `2 * n ∈ epsIndexSet` and `1` otherwise. -/
theorem epsilonVal_odd (n : ℕ+) (h : 0 < 2 * (n : ℕ) - 1) :
    epsilonVal R ⟨2 * (n : ℕ) - 1, h⟩ = if 2 * n ∈ epsIndexSet then -1 else 1 := by
  change epsilonVal R (Nat.toPNat (2 * (n : ℕ) - 1) h) = _
  rw [epsilonVal_def]
  have hs : epsilonSign (Nat.toPNat (2 * (n : ℕ) - 1) h) =
      if 2 * n ∈ epsIndexSet then -1 else 1 := epsilonSign_odd n h
  rw [hs]
  split_ifs <;> simp

/-- Every term `epsilonVal R i` in a ring `R` is either `1` or `-1`. -/
theorem epsilonVal_eq_pm_one (i : ℕ+) : epsilonVal R i = 1 ∨ epsilonVal R i = -1 := by
  rw [epsilonVal_def]
  rcases epsilonSign_eq_one_or_neg_one i with h | h <;> simp [h]

/-- Every term `epsilonVal R i` in a ring `R` squares to `1`. -/
@[simp, grind =]
theorem epsilonVal_sq (i : ℕ+) : epsilonVal R i ^ 2 = 1 := by
  rcases epsilonVal_eq_pm_one R i with h | h <;> simp [h]

@[simp, grind =]
theorem epsilonVal_mul_self (i : ℕ+) : epsilonVal R i * epsilonVal R i = 1 := by
  rcases epsilonVal_eq_pm_one R i with h | h <;> simp [h]

/-- Scalar multiplication by `epsilonVal R i` on any `R`-module coincides with `ℤ`-scalar
multiplication by `(epsilonSign i : ℤ)`. -/
theorem epsilonVal_smul_eq_zsmul {M : Type*} [AddCommGroup M] [Module R M] (i : ℕ+) (x : M) :
    epsilonVal R i • x = (epsilonSign i : ℤ) • x := by
  rw [epsilonVal_def]
  rcases epsilonSign_eq_one_or_neg_one i with h | h <;> simp [h]

end RingValued

@[simp, grind =]
theorem map_epsilonVal {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (i : ℕ+) : f (epsilonVal R i) = epsilonVal S i := by
  rw [epsilonVal_def, epsilonVal_def, map_intCast]

/-! ### Explicit initial values $\epsilon_1, \dots, \epsilon_7$ -/

@[simp, grind =]
theorem epsilonSign_one : epsilonSign 1 = 1 := by
  rw [epsilonSign_eq_of_epsCond]; rfl

@[simp, grind =]
theorem epsilonSign_two : epsilonSign 2 = 1 := by
  rw [epsilonSign_eq_of_epsCond]; rfl

@[simp, grind =]
theorem epsilonSign_three : epsilonSign 3 = -1 := by
  rw [epsilonSign_eq_of_epsCond]; rfl

@[simp, grind =]
theorem epsilonSign_four : epsilonSign 4 = 1 := by
  rw [epsilonSign_eq_of_epsCond]; rfl

@[simp, grind =]
theorem epsilonSign_five : epsilonSign 5 = 1 := by
  rw [epsilonSign_eq_of_epsCond]; rfl

@[simp, grind =]
theorem epsilonSign_six : epsilonSign 6 = 1 := by
  rw [epsilonSign_eq_of_epsCond]; rfl

@[simp, grind =]
theorem epsilonSign_seven : epsilonSign 7 = -1 := by
  rw [epsilonSign_eq_of_epsCond]; rfl

/-- Explicit values of $\epsilon_1, \dots, \epsilon_7$ in $\mathbb{Z}^\times$:
$\epsilon_1 = 1$, $\epsilon_2 = 1$, $\epsilon_3 = -1$, $\epsilon_4 = 1$, $\epsilon_5 = 1$,
$\epsilon_6 = 1$, and $\epsilon_7 = -1$. -/
theorem remark_epsilon_values :
    epsilonSign 1 = 1 ∧ epsilonSign 2 = 1 ∧ epsilonSign 3 = -1 ∧ epsilonSign 4 = 1 ∧
      epsilonSign 5 = 1 ∧ epsilonSign 6 = 1 ∧ epsilonSign 7 = -1 :=
  ⟨epsilonSign_one, epsilonSign_two, epsilonSign_three, epsilonSign_four,
    epsilonSign_five, epsilonSign_six, epsilonSign_seven⟩

section InitialValuesRing

variable (R : Type*) [Ring R]

@[simp, grind =]
theorem epsilonVal_one : epsilonVal R 1 = 1 := by simp [epsilonVal_def]

@[simp, grind =]
theorem epsilonVal_two : epsilonVal R 2 = 1 := by simp [epsilonVal_def]

@[simp, grind =]
theorem epsilonVal_three : epsilonVal R 3 = -1 := by simp [epsilonVal_def]

@[simp, grind =]
theorem epsilonVal_four : epsilonVal R 4 = 1 := by simp [epsilonVal_def]

@[simp, grind =]
theorem epsilonVal_five : epsilonVal R 5 = 1 := by simp [epsilonVal_def]

@[simp, grind =]
theorem epsilonVal_six : epsilonVal R 6 = 1 := by simp [epsilonVal_def]

@[simp, grind =]
theorem epsilonVal_seven : epsilonVal R 7 = -1 := by simp [epsilonVal_def]

/-- Explicit values of `epsilonVal R 1` through `epsilonVal R 7` in any ring `R`. -/
theorem remark_epsilonVal_values :
    epsilonVal R 1 = 1 ∧ epsilonVal R 2 = 1 ∧ epsilonVal R 3 = -1 ∧ epsilonVal R 4 = 1 ∧
      epsilonVal R 5 = 1 ∧ epsilonVal R 6 = 1 ∧ epsilonVal R 7 = -1 :=
  ⟨epsilonVal_one R, epsilonVal_two R, epsilonVal_three R, epsilonVal_four R,
    epsilonVal_five R, epsilonVal_six R, epsilonVal_seven R⟩

end InitialValuesRing

/-! ### Dyadic parity recurrences and prefix product identity -/

private lemma epsilonSign_succPNat_two_mul (k : ℕ) :
    epsilonSign (2 * k).succPNat = if epsCond (k + 1) then -1 else 1 := by
  rw [epsilonSign_eq_of_epsCond, Nat.succPNat_coe]
  have hmod : ((2 * k + 1) % 2 == 0) = false :=
    Bool.eq_false_iff.mpr fun h ↦ by
      have h0 : (2 * k + 1) % 2 = 0 := beq_iff_eq.mp h
      omega
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hmod, hdiv]
  rfl

private lemma epsilonSign_succPNat_four_mul_add_four (j : ℕ) :
    epsilonSign (4 * j + 4).succPNat = epsilonSign (2 * j).succPNat := by
  have hlhs : (4 * j + 4).succPNat = (2 * (2 * j + 2)).succPNat :=
    congrArg Nat.succPNat (by omega)
  rw [hlhs, epsilonSign_succPNat_two_mul, epsilonSign_succPNat_two_mul]
  have hcond : epsCond (2 * j + 2 + 1) = epsCond (j + 1) := by
    rw [epsCond_eq_div_two (by omega)]
    exact congrArg epsCond (by omega)
  rw [hcond]

private lemma epsilonSign_succPNat_four_mul_add_six (j : ℕ) :
    epsilonSign (4 * j + 6).succPNat = epsilonSign (2 * j + 2).succPNat := by
  have hlhs : (4 * j + 6).succPNat = (2 * (2 * j + 3)).succPNat :=
    congrArg Nat.succPNat (by omega)
  have hrhs : (2 * j + 2).succPNat = (2 * (j + 1)).succPNat :=
    congrArg Nat.succPNat (by omega)
  rw [hlhs, hrhs, epsilonSign_succPNat_two_mul, epsilonSign_succPNat_two_mul]
  have hcond : epsCond (2 * j + 3 + 1) = epsCond (j + 1 + 1) := by
    rw [epsCond_eq_div_two (by omega)]
    exact congrArg epsCond (by omega)
  rw [hcond]

/-- First dyadic parity recurrence for `epsilonSign`: for every `k : ℕ+`,
$\epsilon_{4k+1} = \epsilon_{2k-1}$. -/
theorem epsilonSign_four_mul_add_one (k : ℕ+) (h : 0 < 2 * (k : ℕ) - 1) :
    epsilonSign ⟨4 * (k : ℕ) + 1, Nat.succ_pos _⟩ = epsilonSign ⟨2 * (k : ℕ) - 1, h⟩ := by
  change epsilonSign (4 * (k : ℕ)).succPNat = epsilonSign (Nat.toPNat (2 * (k : ℕ) - 1) h)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (k : ℕ) = j + 1 := ⟨(k : ℕ) - 1, by have := k.pos; omega⟩
  have hlhs : (4 * (k : ℕ)).succPNat = (4 * j + 4).succPNat :=
    congrArg Nat.succPNat (by omega)
  have hrhs : Nat.toPNat (2 * (k : ℕ) - 1) h = (2 * j).succPNat := by
    apply PNat.eq
    change 2 * (k : ℕ) - 1 = 2 * j + 1
    omega
  rw [hlhs, hrhs, epsilonSign_succPNat_four_mul_add_four]

/-- Second dyadic parity recurrence for `epsilonSign`: for every `k : ℕ+`,
$\epsilon_{4k+3} = \epsilon_{2k+1}$. -/
theorem epsilonSign_four_mul_add_three (k : ℕ+) :
    epsilonSign ⟨4 * (k : ℕ) + 3, Nat.succ_pos _⟩ =
      epsilonSign ⟨2 * (k : ℕ) + 1, Nat.succ_pos _⟩ := by
  change epsilonSign (4 * (k : ℕ) + 2).succPNat = epsilonSign (2 * (k : ℕ)).succPNat
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (k : ℕ) = j + 1 := ⟨(k : ℕ) - 1, by have := k.pos; omega⟩
  have hlhs : (4 * (k : ℕ) + 2).succPNat = (4 * j + 6).succPNat :=
    congrArg Nat.succPNat (by omega)
  have hrhs : (2 * (k : ℕ)).succPNat = (2 * j + 2).succPNat :=
    congrArg Nat.succPNat (by omega)
  rw [hlhs, hrhs, epsilonSign_succPNat_four_mul_add_six]

private lemma list_range_prod_succPNat_aux (m : ℕ) :
    ((List.range (2 * m + 3)).map (fun k ↦ epsilonSign k.succPNat)).prod =
      -epsilonSign m.succPNat := by
  induction m with
  | zero =>
    change epsilonSign 1 * (epsilonSign 2 * (epsilonSign 3 * 1)) = -epsilonSign 1
    rw [epsilonSign_one, epsilonSign_two, epsilonSign_three]
    exact Units.ext rfl
  | succ m ih =>
    have hlen : 2 * (m + 1) + 3 = (2 * m + 3) + 1 + 1 := by omega
    rw [hlen, List.range_succ, List.range_succ, List.map_append, List.map_append,
      List.prod_append, List.prod_append, List.map_singleton, List.map_singleton,
      List.prod_singleton, List.prod_singleton, ih]
    have heven : epsilonSign (2 * m + 3).succPNat = 1 :=
      epsilonSign_of_even ⟨m + 2, by change 2 * m + 3 + 1 = (m + 2) + (m + 2); omega⟩
    rw [heven, mul_one]
    have hodd_idx : (2 * m + 3 + 1).succPNat = (2 * m + 4).succPNat :=
      congrArg Nat.succPNat (by omega)
    rw [hodd_idx]
    rcases m.even_or_odd' with ⟨j, rfl | rfl⟩
    · have h1 : (2 * (2 * j) + 4).succPNat = (4 * j + 4).succPNat :=
        congrArg Nat.succPNat (by omega)
      have hev_rhs : epsilonSign (2 * j + 1).succPNat = 1 :=
        epsilonSign_of_even ⟨j + 1, by change 2 * j + 1 + 1 = (j + 1) + (j + 1); omega⟩
      rw [h1, epsilonSign_succPNat_four_mul_add_four, hev_rhs, neg_mul, epsilonSign_mul_self]
    · have hev_lhs : epsilonSign (2 * j + 1).succPNat = 1 :=
        epsilonSign_of_even ⟨j + 1, by change 2 * j + 1 + 1 = (j + 1) + (j + 1); omega⟩
      have h2 : (2 * (2 * j + 1) + 4).succPNat = (4 * j + 6).succPNat :=
        congrArg Nat.succPNat (by omega)
      have h3 : (2 * j + 1 + 1).succPNat = (2 * j + 2).succPNat :=
        congrArg Nat.succPNat (by omega)
      rw [hev_lhs, h2, h3, epsilonSign_succPNat_four_mul_add_six, neg_mul, one_mul]

/-- Ordered `List.range` prefix product identity: for every $n \in \mathbb{N}_+$,
$\epsilon_1 \epsilon_2 \cdots \epsilon_{2n+1} = -\epsilon_n$. -/
theorem list_range_prod_epsilonSign_eq_neg (n : ℕ+) :
    ((List.range (2 * (n : ℕ) + 1)).map (fun k ↦ epsilonSign ⟨k + 1, Nat.succ_pos k⟩)).prod =
      -epsilonSign n := by
  change ((List.range (2 * (n : ℕ) + 1)).map (fun k ↦ epsilonSign k.succPNat)).prod =
    -epsilonSign n
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (n : ℕ) = m + 1 := ⟨(n : ℕ) - 1, by have := n.pos; omega⟩
  have hn : n = m.succPNat := PNat.eq hm
  have hlen : 2 * (n : ℕ) + 1 = 2 * m + 3 := by omega
  rw [hlen, hn]
  exact list_range_prod_succPNat_aux m

private lemma list_map_finRange_eq_map_range {α : Type*} (m : ℕ) (f : ℕ → α) :
    (List.finRange m).map (fun i : Fin m ↦ f i.1) = (List.range m).map f := by
  ext idx a
  simp [List.getElem?_eq_some_iff]

/-- Ordered `List.finRange` prefix product identity: for every $n \in \mathbb{N}_+$,
$\epsilon_1 \epsilon_2 \cdots \epsilon_{2n+1} = -\epsilon_n$. -/
theorem list_prod_epsilonSign_eq_neg (n : ℕ+) :
    ((List.finRange (2 * (n : ℕ) + 1)).map (fun i ↦ epsilonSign ⟨i.1 + 1, Nat.succ_pos i.1⟩)).prod =
      -epsilonSign n := by
  change ((List.finRange (2 * (n : ℕ) + 1)).map (fun i ↦ epsilonSign i.1.succPNat)).prod =
    -epsilonSign n
  rw [list_map_finRange_eq_map_range (2 * (n : ℕ) + 1) (fun k ↦ epsilonSign k.succPNat)]
  exact list_range_prod_epsilonSign_eq_neg n

private lemma finset_prod_range_eq_list_prod {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∏ k ∈ Finset.range m, f k) = ((List.range m).map f).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, List.range_succ, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]

/-- `Finset.range` prefix product identity: for every $n \in \mathbb{N}_+$,
$\prod_{k=0}^{2n} \epsilon_{k+1} = -\epsilon_n$. -/
theorem prod_range_epsilonSign_eq_neg (n : ℕ+) :
    (∏ k ∈ Finset.range (2 * (n : ℕ) + 1), epsilonSign ⟨k + 1, Nat.succ_pos k⟩) =
      -epsilonSign n := by
  change (∏ k ∈ Finset.range (2 * (n : ℕ) + 1), epsilonSign k.succPNat) = -epsilonSign n
  rw [finset_prod_range_eq_list_prod]
  exact list_range_prod_epsilonSign_eq_neg n

private lemma finset_prod_Icc_pnat_eq_prod_range {M : Type*} [CommMonoid M] (m : ℕ) (hm : 0 < m)
    (f : ℕ+ → M) :
    (∏ k ∈ Finset.Icc (1 : ℕ+) (Nat.toPNat m hm), f k) =
      ∏ k ∈ Finset.range m, f k.succPNat := by
  let emb : ℕ ↪ ℕ+ :=
    ⟨Nat.succPNat, Nat.succPNat_injective⟩
  have hmap : (Finset.range m).map emb = Finset.Icc (1 : ℕ+) (Nat.toPNat m hm) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [← PNat.coe_le_coe, ← PNat.coe_le_coe]
      change 1 ≤ k + 1 ∧ k + 1 ≤ m
      omega
    · rintro ⟨_, hx⟩
      have hxle : (x : ℕ) ≤ m := (PNat.coe_le_coe x (Nat.toPNat m hm)).mpr hx
      have hxpos : 0 < (x : ℕ) := x.pos
      exact ⟨(x : ℕ) - 1, by omega, PNat.eq (by change ((x : ℕ) - 1) + 1 = (x : ℕ); omega)⟩
  rw [← hmap, Finset.prod_map]
  rfl

/-- Prefix product identity over `Finset.Icc (1 : ℕ+) ⟨2 * n + 1, _⟩`: for every
$n \in \mathbb{N}_+$, $\prod_{k=1}^{2n+1} \epsilon_k = -\epsilon_n$. -/
theorem prod_epsilonSign_eq_neg (n : ℕ+) :
    (∏ k ∈ Finset.Icc (1 : ℕ+) ⟨2 * (n : ℕ) + 1, Nat.succ_pos _⟩, epsilonSign k) =
      -epsilonSign n := by
  change (∏ k ∈ Finset.Icc (1 : ℕ+) (Nat.toPNat (2 * (n : ℕ) + 1) (Nat.succ_pos _)),
      epsilonSign k) = -epsilonSign n
  rw [finset_prod_Icc_pnat_eq_prod_range]
  exact prod_range_epsilonSign_eq_neg n

/-- Prefix product identity over `Finset.Icc 1 (2 * n + 1)` in `ℕ+`: for every
$n \in \mathbb{N}_+$, $\prod_{k=1}^{2n+1} \epsilon_k = -\epsilon_n$. -/
theorem prod_Icc_two_mul_add_one_epsilonSign (n : ℕ+) :
    (∏ k ∈ Finset.Icc 1 (2 * n + 1), epsilonSign k) = -epsilonSign n :=
  prod_epsilonSign_eq_neg n

private def intUnitsToRingMonoidHom (R : Type*) [Ring R] : ℤˣ →* R :=
  (Int.castRingHom R).toMonoidHom.comp (Units.coeHom ℤ)

private lemma intUnitsToRingMonoidHom_epsilonSign (R : Type*) [Ring R] (i : ℕ+) :
    intUnitsToRingMonoidHom R (epsilonSign i) = epsilonVal R i :=
  rfl

private lemma intUnitsToRingMonoidHom_neg (R : Type*) [Ring R] (u : ℤˣ) :
    intUnitsToRingMonoidHom R (-u) = -intUnitsToRingMonoidHom R u := by
  change (((-u : ℤˣ) : ℤ) : R) = -((u : ℤ) : R)
  rw [Units.val_neg, Int.cast_neg]

/-- Ordered `List.range` prefix product identity for `epsilonVal R` in any ring `R`: for every
$n \in \mathbb{N}_+$, $\epsilon_1 \epsilon_2 \cdots \epsilon_{2n+1} = -\epsilon_n$. -/
theorem list_range_prod_epsilonVal_eq_neg (R : Type*) [Ring R] (n : ℕ+) :
    ((List.range (2 * (n : ℕ) + 1)).map (fun k ↦ epsilonVal R ⟨k + 1, Nat.succ_pos k⟩)).prod =
      -epsilonVal R n := by
  change ((List.range (2 * (n : ℕ) + 1)).map (fun k ↦ epsilonVal R k.succPNat)).prod =
    -epsilonVal R n
  have h := congrArg (intUnitsToRingMonoidHom R) (list_range_prod_epsilonSign_eq_neg n)
  change intUnitsToRingMonoidHom R
      ((List.range (2 * (n : ℕ) + 1)).map (fun k ↦ epsilonSign k.succPNat)).prod =
    intUnitsToRingMonoidHom R (-epsilonSign n) at h
  rw [map_list_prod, List.map_map, intUnitsToRingMonoidHom_neg,
    intUnitsToRingMonoidHom_epsilonSign] at h
  exact h

/-- Ordered `List.finRange` prefix product identity for `epsilonVal R` in any ring `R`: for every
$n \in \mathbb{N}_+$, $\epsilon_1 \epsilon_2 \cdots \epsilon_{2n+1} = -\epsilon_n$. -/
theorem list_prod_epsilonVal_eq_neg (R : Type*) [Ring R] (n : ℕ+) :
    ((List.finRange (2 * (n : ℕ) + 1)).map
      (fun i ↦ epsilonVal R ⟨i.1 + 1, Nat.succ_pos i.1⟩)).prod = -epsilonVal R n := by
  change ((List.finRange (2 * (n : ℕ) + 1)).map (fun i ↦ epsilonVal R i.1.succPNat)).prod =
    -epsilonVal R n
  rw [list_map_finRange_eq_map_range (2 * (n : ℕ) + 1) (fun k ↦ epsilonVal R k.succPNat)]
  exact list_range_prod_epsilonVal_eq_neg R n

/-- `Finset.range` prefix product identity for `epsilonVal R` in any commutative ring `R`. -/
theorem prod_range_epsilonVal_eq_neg (R : Type*) [CommRing R] (n : ℕ+) :
    (∏ k ∈ Finset.range (2 * (n : ℕ) + 1), epsilonVal R ⟨k + 1, Nat.succ_pos k⟩) =
      -epsilonVal R n := by
  change (∏ k ∈ Finset.range (2 * (n : ℕ) + 1), epsilonVal R k.succPNat) = -epsilonVal R n
  rw [finset_prod_range_eq_list_prod]
  exact list_range_prod_epsilonVal_eq_neg R n

/-- Prefix product identity for `epsilonVal R` over `Finset.Icc (1 : ℕ+) ⟨2 * n + 1, _⟩` in any
commutative ring `R`: for every $n \in \mathbb{N}_+$,
$\prod_{k=1}^{2n+1} \epsilon_k = -\epsilon_n$. -/
theorem prod_epsilonVal_eq_neg (R : Type*) [CommRing R] (n : ℕ+) :
    (∏ k ∈ Finset.Icc (1 : ℕ+) ⟨2 * (n : ℕ) + 1, Nat.succ_pos _⟩, epsilonVal R k) =
      -epsilonVal R n := by
  change (∏ k ∈ Finset.Icc (1 : ℕ+) (Nat.toPNat (2 * (n : ℕ) + 1) (Nat.succ_pos _)),
      epsilonVal R k) = -epsilonVal R n
  rw [finset_prod_Icc_pnat_eq_prod_range]
  exact prod_range_epsilonVal_eq_neg R n

/-- Prefix product identity for `epsilonVal R` over `Finset.Icc 1 (2 * n + 1)` in any commutative
ring `R`: for every $n \in \mathbb{N}_+$, $\prod_{k=1}^{2n+1} \epsilon_k = -\epsilon_n$. -/
theorem prod_Icc_two_mul_add_one_epsilonVal (R : Type*) [CommRing R] (n : ℕ+) :
    (∏ k ∈ Finset.Icc 1 (2 * n + 1), epsilonVal R k) = -epsilonVal R n :=
  prod_epsilonVal_eq_neg R n

end Papers.arxiv_2508_15628
