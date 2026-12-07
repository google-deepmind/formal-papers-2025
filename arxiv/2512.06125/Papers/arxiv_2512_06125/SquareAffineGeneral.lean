module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josimar da Silva Rocha,
   "Classification of Associative Algebras Satisfying Quadratic Polynomial Identities",
   arXiv:2512.06125 (v1, 2025-12-05), https://arxiv.org/abs/2512.06125v1 (extended version of
   Asian Research Journal of Mathematics 21(6): 109-125, 2025, doi:10.9734/arjom/2025/v21i6947).
   Original paper copyright (c) 2025 Josimar da Silva Rocha, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author or licensor is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Associative Algebras Satisfying $X^2 = aX + b$ ($a, b \in K^*$) in Characteristic $\neq 2$

This module formalizes Section 4, Theorems 4.2 and 4.3 (`polypos.tex`, lines 719–932 and
954–1016) of Josimar da Silva Rocha, *Classification of Associative Algebras Satisfying Quadratic
Polynomial Identities* (`arXiv:2512.06125v1`), under standard Lean axioms:

1. **Scalar determination $(a, b) = (2, -1)$**: Over a field $K$ of characteristic $\neq 2$, if a
   nontrivial unital associative $K$-algebra $A$ contains elements $x_1, \dots, x_m$ ($m > 0$)
   whose multiplicative semigroup closure $S = \langle x_1, \dots, x_m \rangle$ satisfies
   $X^2 = aX + b$ with $a, b \in K^*$, then either $(a, b) = (2, -1)$ or every generator equals
   $1_A$ with $a + b = 1$ (`eq_two_and_neg_one_or_all_eq_one_of_semigroup_sq_eq_affine`). In
   particular, whenever at least one generator differs from $1_A$ (for $m = 2$, whenever
   $x \neq 1 \vee y \neq 1$), we obtain $a = 2$ and $b = -1$
   (`eq_two_and_neg_one_of_semigroup_sq_eq_affine_of_exists_ne_one`,
   `eq_two_and_neg_one_of_pair_semigroup_sq_eq_affine`).
2. **Quadratic and cubic word-reduction identities**: When $X^2 = 2X - 1$ holds on $S$ in
   characteristic $\neq 2$, every $u, v, w \in S$ satisfy $u v u = u + 2v - 2$,
   $u v + v u = 2u + 2v - 2$, and $u v w = 1 - u - v - w + u v + u w + v w$
   (`mul_self_mul_eq_of_sq_eq_two_mul_sub_one`, `mul_add_mul_comm_of_sq_eq_two_mul_sub_one`,
   `mul_three_eq_of_sq_eq_two_mul_sub_one`), together with the explicit bilinear multiplication
   law on $(1, x, y, x y)$ (`affine_four_basis_mul_expansion`).
3. **Spanning sets, finite-dimensionality, and sharp dimension bounds**: For $m = 2$,
   $\{1, x, y, x y\}$ spans $A$ and $\dim_K(A) \le 4$, with linear independence and $\dim_K(A) = 4$
   holding if and only if $(1, x, y, x y)$ is linearly independent
   (`span_four_eq_top_and_finrank_le_four_of_pair_sq_eq_two_mul_sub_one`,
   `thm42_affine_pair_classification`). For general $m$, $\{1\} \cup \{x_i\} \cup \{x_j x_k :
   j < k\}$ spans $A$ and $\dim_K(A) \le (m^2 + m + 2)/2$, with equality if and only if this family
   is linearly independent
   (`span_pairs_eq_top_and_finrank_le_of_sq_eq_two_mul_sub_one`,
   `thm43_affine_fin_classification`).

## Main declarations

- `Papers.arxiv_2512_06125.eq_two_and_neg_one_or_all_eq_one_of_semigroup_sq_eq_affine`
- `Papers.arxiv_2512_06125.eq_two_and_neg_one_of_semigroup_sq_eq_affine_of_exists_ne_one`
- `Papers.arxiv_2512_06125.eq_two_and_neg_one_of_pair_semigroup_sq_eq_affine`
- `Papers.arxiv_2512_06125.mul_self_mul_eq_of_sq_eq_two_mul_sub_one`
- `Papers.arxiv_2512_06125.mul_add_mul_comm_of_sq_eq_two_mul_sub_one`
- `Papers.arxiv_2512_06125.mul_three_eq_of_sq_eq_two_mul_sub_one`
- `Papers.arxiv_2512_06125.affine_four_basis_mul_expansion`
- `Papers.arxiv_2512_06125.AffineBasisIdx`, `Papers.arxiv_2512_06125.card_affineBasisIdx`,
  `Papers.arxiv_2512_06125.affineSpanFamily`, `Papers.arxiv_2512_06125.affineSpanFamily_def`
- `Papers.arxiv_2512_06125.span_four_eq_top_and_finrank_le_four_of_pair_sq_eq_two_mul_sub_one`
- `Papers.arxiv_2512_06125.span_pairs_eq_top_and_finrank_le_of_sq_eq_two_mul_sub_one`
- `Papers.arxiv_2512_06125.thm42_affine_pair_classification`
- `Papers.arxiv_2512_06125.thm43_affine_fin_classification`

## Source correspondence

- Source document: `polypos.tex` (`arXiv:2512.06125v1`, Section 4,
  Theorems 4.2 and 4.3, lines 719–932 and 954–1016).
- Theorem 4.2 (lines 719–932, Eqs. (19)–(37)):
  `eq_two_and_neg_one_of_pair_semigroup_sq_eq_affine`,
  `mul_self_mul_eq_of_sq_eq_two_mul_sub_one`, `mul_add_mul_comm_of_sq_eq_two_mul_sub_one`,
  `affine_four_basis_mul_expansion`,
  `span_four_eq_top_and_finrank_le_four_of_pair_sq_eq_two_mul_sub_one`, and
  `thm42_affine_pair_classification`.
- Theorem 4.3 (lines 954–1016, Eqs. (38)–(44)):
  `eq_two_and_neg_one_of_semigroup_sq_eq_affine_of_exists_ne_one`,
  `mul_three_eq_of_sq_eq_two_mul_sub_one`, `AffineBasisIdx`, `card_affineBasisIdx`,
  `affineSpanFamily`, `span_pairs_eq_top_and_finrank_le_of_sq_eq_two_mul_sub_one`, and
  `thm43_affine_fin_classification`.

## Formalization Notes

- **Scalar edge case and quotient dimension bound in Theorems 4.2 and 4.3 (`polypos.tex`,
  lines 719–727 and 954–1016)**:
  1. Part (i) ($a = 2, b = -1$) requires at least one generator $x_i \neq 1_A$ (equating
     coefficients of $X$ and $1$ in Eq. (21) assumes $X \notin K \cdot 1$); when all
     generators equal $1_A$, $S = \{1_A\}$ satisfies $X^2 = aX + b$ for any $a, b \in K^*$ with
     $a + b = 1$.
  2. Parts (ii) and (iii) hold as spanning and upper-bound statements ($\dim_K(A) \le 4$ for
     $m = 2$, and $\dim_K(A) \le (m^2 + m + 2)/2$ in general), with linear independence and
     equality holding on the universal quotient (and on the concrete matrix algebras of Theorem 4.2
     and Example 4.1), whereas proper quotients can have strictly smaller dimension.
  3. In Eq. (44) (`polypos.tex`, line 1007), the triple product identity is printed as
     $xyz = 1 - x - y - z + xy + xz + yx$ rather than $xyz = 1 - x - y - z + xy + xz + yz$
     (due to a transcription typo from Eq. (42) at line 993 to line 1000).
-/

public section

namespace Papers.arxiv_2512_06125

private lemma two_ne_zero_of_ringChar_ne_two {K : Type*} [Field K] (hchar : ringChar K ≠ 2) :
    (2 : K) ≠ 0 := by
  intro h2
  have hcast : ((2 : ℕ) : K) = 0 := by simpa using h2
  rcases (Nat.dvd_prime Nat.prime_two).mp ((ringChar.spec K 2).mp hcast) with h1 | h2'
  · exact CharP.ringChar_ne_one h1
  · exact hchar h2'

private lemma smul_right_inj_of_nontrivial {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Nontrivial A] {c : K} (hc : c • (1 : A) = 0) : c = 0 := by
  by_contra hc0
  have h1 : (1 : A) = 0 := by
    calc (1 : A) = c⁻¹ • (c • (1 : A)) := (inv_smul_smul₀ hc0 1).symm
      _ = 0 := by rw [hc, smul_zero]
  exact zero_ne_one h1.symm

private lemma eq_of_smul_one_eq_smul_one {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Nontrivial A] {r s : K} (h : r • (1 : A) = s • (1 : A)) : r = s := by
  have hsub : (r - s) • (1 : A) = 0 := by
    rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp (smul_right_inj_of_nontrivial hsub)

private lemma eq_two_and_neg_one_or_eq_one_of_pow_sq_eq_affine {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A] (hchar : ringChar K ≠ 2) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (x : A) (hx : x ^ 2 = a • x + algebraMap K A b)
    (hx2 : (x ^ 2) ^ 2 = a • (x ^ 2) + algebraMap K A b)
    (hx3 : (x ^ 3) ^ 2 = a • (x ^ 3) + algebraMap K A b) :
    (a = 2 ∧ b = -1) ∨ (x = 1 ∧ a + b = 1) := by
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have hx' : x ^ 2 = a • x + b • (1 : A) := by
    simpa [Algebra.algebraMap_eq_smul_one] using hx
  have hx2' : (x ^ 2) ^ 2 = a • (x ^ 2) + b • (1 : A) := by
    simpa [Algebra.algebraMap_eq_smul_one] using hx2
  have hx3' : (x ^ 3) ^ 2 = a • (x ^ 3) + b • (1 : A) := by
    simpa [Algebra.algebraMap_eq_smul_one] using hx3
  by_cases hdep : ∃ c : K, x = c • (1 : A)
  · obtain ⟨c, rfl⟩ := hdep
    have hpow : ∀ n : ℕ, (c • (1 : A)) ^ n = (c ^ n) • (1 : A) := fun n ↦ by
      rw [← Algebra.algebraMap_eq_smul_one, ← map_pow, Algebra.algebraMap_eq_smul_one]
    have hc2 : c ^ 2 = a * c + b := by
      have h := hx'
      rw [hpow 2, smul_smul, ← add_smul] at h
      exact eq_of_smul_one_eq_smul_one h
    have hc4 : c ^ 4 = a * c ^ 2 + b := by
      have h := hx2'
      rw [← pow_mul, hpow 4, hpow 2, smul_smul, ← add_smul] at h
      exact eq_of_smul_one_eq_smul_one h
    have hc6 : c ^ 6 = a * c ^ 3 + b := by
      have h := hx3'
      rw [← pow_mul, hpow 6, hpow 3, smul_smul, ← add_smul] at h
      exact eq_of_smul_one_eq_smul_one h
    by_cases hc1 : c = 1
    · subst hc1
      exact Or.inr ⟨one_smul K 1, by linear_combination -hc2⟩
    by_cases hc0 : c = 0
    · subst hc0
      exfalso
      apply hb
      simpa using hc2.symm
    by_cases hcm1 : c = -1
    · subst hcm1
      exfalso
      have h2a : (2 : K) * a = 0 := by linear_combination hc2 - hc4
      exact mul_ne_zero h2K ha h2a
    exfalso
    have hdiff : c * (c - 1) * (c * (c + 1) - a) = 0 := by linear_combination hc4 - hc2
    have hsub1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
    have hadd1 : c + 1 ≠ 0 := fun h ↦ hcm1 (eq_neg_of_add_eq_zero_left h)
    have ha_eq : a = c * (c + 1) := by
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · rcases mul_eq_zero.mp h1 with h0 | h1'
        · exact absurd h0 hc0
        · exact absurd h1' hsub1
      · exact (sub_eq_zero.mp h2).symm
    have hb_eq : b = -c ^ 3 := by
      calc b = c ^ 2 - a * c := by linear_combination -hc2
        _ = c ^ 2 - (c * (c + 1)) * c := by rw [ha_eq]
        _ = -c ^ 3 := by ring
    have h6_fact : c ^ 3 * (c - 1) ^ 2 * (c + 1) = 0 := by
      calc c ^ 3 * (c - 1) ^ 2 * (c + 1)
        _ = c ^ 6 - (a * c ^ 3 + b) := by rw [ha_eq, hb_eq]; ring
        _ = 0 := sub_eq_zero.mpr hc6
    rcases mul_eq_zero.mp h6_fact with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | h1'
      · exact pow_ne_zero 3 hc0 h0
      · exact pow_ne_zero 2 hsub1 h1'
    · exact hadd1 h2
  · have hcomp8 : (x ^ 2) ^ 2 = (a ^ 3 + 2 * a * b) • x + (a ^ 2 * b + b ^ 2) • (1 : A) := by
      calc (x ^ 2) ^ 2 = (a • x + b • (1 : A)) * (a • x + b • (1 : A)) := by rw [hx', sq]
        _ = (a * a) • (x * x) + (a * b) • (x * 1) + (b * a) • (1 * x) +
              (b * b) • ((1 : A) * 1) := by
              rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
                smul_mul_assoc, mul_smul_comm, smul_smul,
                smul_mul_assoc, mul_smul_comm, smul_smul,
                smul_mul_assoc, mul_smul_comm, smul_smul]
              module
        _ = (a * a) • x ^ 2 + (a * b) • x + (b * a) • x + (b * b) • (1 : A) := by
              rw [← sq (1 : A), one_pow, mul_one, one_mul, ← sq x]
        _ = (a * a) • (a • x + b • (1 : A)) + (a * b) • x + (b * a) • x +
              (b * b) • (1 : A) := by
              rw [hx']
        _ = (a ^ 3 + 2 * a * b) • x + (a ^ 2 * b + b ^ 2) • (1 : A) := by
              simp only [smul_add, smul_smul]
              module
    have hcomp9 : (x ^ 2) ^ 2 = (a ^ 2) • x + (a * b + b) • (1 : A) := by
      calc (x ^ 2) ^ 2 = a • (a • x + b • (1 : A)) + b • (1 : A) := by rw [hx2', hx']
        _ = (a ^ 2) • x + (a * b + b) • (1 : A) := by
              simp only [smul_add, smul_smul]
              module
    set p : K := a ^ 3 + 2 * a * b - a ^ 2
    set q : K := a ^ 2 * b + b ^ 2 - a * b - b
    have hlin : p • x + q • (1 : A) = 0 := by
      have hdiff : ((a ^ 3 + 2 * a * b) • x + (a ^ 2 * b + b ^ 2) • (1 : A)) -
          ((a ^ 2) • x + (a * b + b) • (1 : A)) = 0 :=
        sub_eq_zero.mpr (hcomp8.symm.trans hcomp9)
      calc p • x + q • (1 : A)
        _ = ((a ^ 3 + 2 * a * b) • x + (a ^ 2 * b + b ^ 2) • (1 : A)) -
              ((a ^ 2) • x + (a * b + b) • (1 : A)) := by
              dsimp [p, q]
              module
        _ = 0 := hdiff
    have hp0 : p = 0 := by
      by_contra hp
      apply hdep
      refine ⟨-p⁻¹ * q, ?_⟩
      have hpx : p • x = -(q • (1 : A)) := eq_neg_of_add_eq_zero_left hlin
      calc x = p⁻¹ • (p • x) := (inv_smul_smul₀ hp x).symm
        _ = p⁻¹ • (-(q • (1 : A))) := by rw [hpx]
        _ = (-p⁻¹ * q) • (1 : A) := by module
    have hq0 : q = 0 := by
      rw [hp0, zero_smul, zero_add] at hlin
      exact smul_right_inj_of_nontrivial hlin
    have hp_fac : a * (a ^ 2 + 2 * b - a) = 0 := by
      calc a * (a ^ 2 + 2 * b - a) = p := by dsimp [p]; ring
        _ = 0 := hp0
    have hq_fac : b * (a ^ 2 + b - a - 1) = 0 := by
      calc b * (a ^ 2 + b - a - 1) = q := by dsimp [q]; ring
        _ = 0 := hq0
    have heq1 : a ^ 2 + 2 * b - a = 0 := (mul_eq_zero.mp hp_fac).resolve_left ha
    have heq2 : a ^ 2 + b - a - 1 = 0 := (mul_eq_zero.mp hq_fac).resolve_left hb
    have hb_eq : b = -1 := by linear_combination heq1 - heq2
    have ha_fac : (a - 2) * (a + 1) = 0 := by linear_combination heq2 - hb_eq
    rcases mul_eq_zero.mp ha_fac with ha2 | ham1
    · exact Or.inl ⟨sub_eq_zero.mp ha2, hb_eq⟩
    · have ha_eq : a = -1 := eq_neg_of_add_eq_zero_left ham1
      have hx_neg : x ^ 2 = -x - 1 := by
        rw [hx', ha_eq, hb_eq]
        simp [sub_eq_add_neg]
      have hx3_one : x ^ 3 = 1 := by
        calc x ^ 3 = x ^ 2 * x := by rw [pow_succ]
          _ = (-x - 1) * x := by rw [hx_neg]
          _ = -x ^ 2 - x := by rw [sub_mul, one_mul, neg_mul, sq]
          _ = -(-x - 1) - x := by rw [hx_neg]
          _ = 1 := by abel
      have h1_eq : (1 : A) = -1 - 1 := by
        have h := hx3'
        rw [hx3_one, one_pow, ha_eq, hb_eq] at h
        simpa [sub_eq_add_neg] using h
      have h3_one : (3 : K) • (1 : A) = 0 := by
        have h3 : (1 : A) + 1 + 1 = 0 := by
          calc (1 : A) + 1 + 1 = (-1 - 1) + 1 + 1 := by rw [← h1_eq]
            _ = 0 := by abel
        calc (3 : K) • (1 : A) = ((2 : K) + 1) • (1 : A) := by norm_num
          _ = (2 : K) • (1 : A) + 1 • (1 : A) := add_smul 2 1 1
          _ = (1 : A) + 1 + 1 := by rw [two_smul, one_smul]
          _ = 0 := h3
      have h3K : ((3 : ℕ) : K) = 0 := by
        simpa using smul_right_inj_of_nontrivial h3_one
      have ha_two : a = 2 := by
        have h30 : (3 : K) = 0 := by simpa using h3K
        calc a = -1 := ha_eq
          _ = 2 - 3 := by norm_num
          _ = 2 := by rw [h30, sub_zero]
      exact Or.inl ⟨ha_two, hb_eq⟩

/-! ### Part 1: Scalar determination $(a, b) = (2, -1)$ -/

/-- Over a field $K$ of characteristic $\neq 2$, if a nontrivial unital associative $K$-algebra $A$
contains $m > 0$ elements $x_1, \dots, x_m$ whose multiplicative semigroup closure
$S = \langle x_1, \dots, x_m \rangle$ satisfies $X^2 = aX + b$ with $a, b \in K^*$, then either
$a = 2$ and $b = -1$, or every generator $x_i = 1_A$ with $a + b = 1$. -/
theorem eq_two_and_neg_one_or_all_eq_one_of_semigroup_sq_eq_affine {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A] (hchar : ringChar K ≠ 2) {m : ℕ} (hm : 0 < m) (x : Fin m → A)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsq : ∀ X ∈ Subsemigroup.closure (Set.range x), X ^ 2 = a • X + algebraMap K A b) :
    (a = 2 ∧ b = -1) ∨ ((∀ i : Fin m, x i = 1) ∧ a + b = 1) := by
  by_cases hall : ∀ i : Fin m, x i = 1
  · let i₀ : Fin m := ⟨0, hm⟩
    have hi₀_mem : x i₀ ∈ Subsemigroup.closure (Set.range x) :=
      Subsemigroup.subset_closure ⟨i₀, rfl⟩
    have h1 := hsq (x i₀) hi₀_mem
    have h1' : (1 : K) • (1 : A) = (a + b) • (1 : A) := by
      calc (1 : K) • (1 : A) = x i₀ ^ 2 := by rw [hall i₀, one_pow, one_smul]
        _ = a • x i₀ + algebraMap K A b := h1
        _ = (a + b) • (1 : A) := by
              rw [hall i₀, Algebra.algebraMap_eq_smul_one, add_smul]
    exact Or.inr ⟨hall, (eq_of_smul_one_eq_smul_one h1').symm⟩
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    let S := Subsemigroup.closure (Set.range x)
    have hxi : x i ∈ S := Subsemigroup.subset_closure ⟨i, rfl⟩
    have hxi2 : x i ^ 2 ∈ S := by rw [sq]; exact mul_mem hxi hxi
    have hxi3 : x i ^ 3 ∈ S := by rw [pow_three]; exact mul_mem hxi (mul_mem hxi hxi)
    rcases eq_two_and_neg_one_or_eq_one_of_pow_sq_eq_affine hchar ha hb (x i)
      (hsq (x i) hxi) (hsq (x i ^ 2) hxi2) (hsq (x i ^ 3) hxi3) with h | ⟨h1, _⟩
    · exact Or.inl h
    · exact absurd h1 hi

/-- Over a field $K$ of characteristic $\neq 2$, if a nontrivial unital associative $K$-algebra $A$
contains elements $x_1, \dots, x_m$, not all equal to $1_A$, whose multiplicative semigroup
closure $S = \langle x_1, \dots, x_m \rangle$ satisfies $X^2 = aX + b$ with $a, b \in K^*$, then
$a = 2$ and $b = -1$. -/
theorem eq_two_and_neg_one_of_semigroup_sq_eq_affine_of_exists_ne_one {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Nontrivial A] (hchar : ringChar K ≠ 2) {m : ℕ} (x : Fin m → A)
    (hdiff : ∃ i : Fin m, x i ≠ 1) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsq : ∀ X ∈ Subsemigroup.closure (Set.range x), X ^ 2 = a • X + algebraMap K A b) :
    a = 2 ∧ b = -1 := by
  obtain ⟨i₀, hi₀⟩ := hdiff
  have hm : 0 < m := Fin.pos i₀
  rcases eq_two_and_neg_one_or_all_eq_one_of_semigroup_sq_eq_affine hchar hm x ha hb hsq with
    h | ⟨hall, _⟩
  · exact h
  · exact absurd (hall i₀) hi₀

/-- Two-generator specialization of scalar determination: over a field $K$ of characteristic
$\neq 2$, if $x, y$ in a nontrivial unital associative $K$-algebra $A$ are not both $1_A$ and
every $X \in \langle x, y \rangle$ satisfies $X^2 = aX + b$ with $a, b \in K^*$, then $a = 2$ and
$b = -1$. -/
theorem eq_two_and_neg_one_of_pair_semigroup_sq_eq_affine {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A] (hchar : ringChar K ≠ 2) (x y : A) (hxy : x ≠ 1 ∨ y ≠ 1)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsq : ∀ X ∈ Subsemigroup.closure ({x, y} : Set A), X ^ 2 = a • X + algebraMap K A b) :
    a = 2 ∧ b = -1 := by
  have hrange : Set.range ![x, y] = ({x, y} : Set A) := by
    ext z; simp [or_comm]
  have hdiff : ∃ i : Fin 2, (![x, y] : Fin 2 → A) i ≠ 1 := by
    rcases hxy with hx | hy
    · exact ⟨0, hx⟩
    · exact ⟨1, hy⟩
  exact eq_two_and_neg_one_of_semigroup_sq_eq_affine_of_exists_ne_one hchar ![x, y] hdiff ha hb
    (hrange.symm ▸ hsq)

/-! ### Part 2: Quadratic and cubic word-reduction identities for $X^2 = 2X - 1$ -/

/-- When $X^2 = 2X - 1$ holds in characteristic $\neq 2$, any two elements $u, v$ whose
products $u, v, u v, u^2 v$ satisfy $X^2 = 2X - 1$ obey $v u v = u + 2v - 2$. -/
theorem mul_self_mul_eq_of_sq_eq_two_mul_sub_one {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hchar : ringChar K ≠ 2) (u v : A) (hu : u ^ 2 = (2 : K) • u - 1)
    (hv : v ^ 2 = (2 : K) • v - 1) (huv : (u * v) ^ 2 = (2 : K) • (u * v) - 1)
    (hu2v : (u ^ 2 * v) ^ 2 = (2 : K) • (u ^ 2 * v) - 1) :
    v * u * v = u + (2 : K) • v - 2 := by
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have h2one : (2 : A) = (2 : K) • (1 : A) := by rw [two_smul, one_add_one_eq_two]
  have hu2v_eq : u ^ 2 * v = (2 : K) • (u * v) - v := by
    calc u ^ 2 * v = ((2 : K) • u - 1) * v := by rw [hu]
      _ = (2 : K) • (u * v) - v := by rw [sub_mul, smul_mul_assoc, one_mul]
  have h1 : (u ^ 2 * v) ^ 2 = (4 : K) • (u * v) - (2 : K) • v - 1 := by
    calc (u ^ 2 * v) ^ 2 = (2 : K) • ((2 : K) • (u * v) - v) - 1 := by rw [hu2v, hu2v_eq]
      _ = (4 : K) • (u * v) - (2 : K) • v - 1 := by module
  have h2 : (u ^ 2 * v) ^ 2 = (4 : K) • (u * v) - (4 : K) • (1 : A) +
      (2 : K) • u - (2 : K) • (v * u * v) + (2 : K) • v - 1 := by
    calc (u ^ 2 * v) ^ 2 = ((2 : K) • (u * v) - v) * ((2 : K) • (u * v) - v) := by
          rw [hu2v_eq, sq]
      _ = ((2 : K) • (u * v)) * ((2 : K) • (u * v)) - ((2 : K) • (u * v)) * v -
            v * ((2 : K) • (u * v)) + v * v := by
            rw [sub_mul, mul_sub, mul_sub]
            abel
      _ = (4 : K) • (u * v) ^ 2 - (2 : K) • (u * v ^ 2) - (2 : K) • (v * u * v) + v ^ 2 := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq (u * v),
              smul_mul_assoc, mul_assoc u v v, ← sq v,
              mul_smul_comm, mul_assoc v u v]
            module
      _ = (4 : K) • ((2 : K) • (u * v) - 1) - (2 : K) • (u * ((2 : K) • v - 1)) -
            (2 : K) • (v * u * v) + ((2 : K) • v - 1) := by
            rw [huv, hv]
      _ = (4 : K) • (u * v) - (4 : K) • (1 : A) +
            (2 : K) • u - (2 : K) • (v * u * v) + (2 : K) • v - 1 := by
            rw [mul_sub, mul_smul_comm, mul_one]
            module
  have heq := h1.symm.trans h2
  have hdouble : (2 : K) • (v * u * v) = (2 : K) • (u + (2 : K) • v - 2) := by
    rw [h2one]
    calc (2 : K) • (v * u * v)
      _ = ((4 : K) • (u * v) - (2 : K) • v - 1) -
            ((4 : K) • (u * v) - (4 : K) • (1 : A) + (2 : K) • u -
              (2 : K) • (v * u * v) + (2 : K) • v - 1) +
            ((2 : K) • u + (4 : K) • v - (4 : K) • (1 : A)) := by module
      _ = ((4 : K) • (u * v) - (4 : K) • (1 : A) + (2 : K) • u -
            (2 : K) • (v * u * v) + (2 : K) • v - 1) -
            ((4 : K) • (u * v) - (4 : K) • (1 : A) + (2 : K) • u -
              (2 : K) • (v * u * v) + (2 : K) • v - 1) +
            ((2 : K) • u + (4 : K) • v - (4 : K) • (1 : A)) := by rw [heq]
      _ = (2 : K) • (u + (2 : K) • v - (2 : K) • (1 : A)) := by module
  calc v * u * v = (2 : K)⁻¹ • ((2 : K) • (v * u * v)) := (inv_smul_smul₀ h2K _).symm
    _ = (2 : K)⁻¹ • ((2 : K) • (u + (2 : K) • v - 2)) := by rw [hdouble]
    _ = u + (2 : K) • v - 2 := inv_smul_smul₀ h2K _

/-- When $X^2 = 2X - 1$ holds in characteristic $\neq 2$, any two elements $u, v$ whose
products $u, v, u v, u^2 v$ satisfy $X^2 = 2X - 1$ obey $u v + v u = 2u + 2v - 2$. -/
theorem mul_add_mul_comm_of_sq_eq_two_mul_sub_one {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hchar : ringChar K ≠ 2) (u v : A) (hu : u ^ 2 = (2 : K) • u - 1)
    (hv : v ^ 2 = (2 : K) • v - 1) (huv : (u * v) ^ 2 = (2 : K) • (u * v) - 1)
    (hu2v : (u ^ 2 * v) ^ 2 = (2 : K) • (u ^ 2 * v) - 1) :
    u * v + v * u = (2 : K) • u + (2 : K) • v - 2 := by
  have hvuv : v * u * v = u + (2 : K) • v - 2 :=
    mul_self_mul_eq_of_sq_eq_two_mul_sub_one hchar u v hu hv huv hu2v
  have h2one : (2 : A) = (2 : K) • (1 : A) := by rw [two_smul, one_add_one_eq_two]
  have h1 : v ^ 2 * u * v = v * u + (2 : K) • v - 2 := by
    calc v ^ 2 * u * v = v * (v * u * v) := by rw [sq, mul_assoc v v u, mul_assoc v (v * u) v]
      _ = v * (u + (2 : K) • v - 2) := by rw [hvuv]
      _ = v * u + (2 : K) • v ^ 2 - v * 2 := by
            rw [mul_sub, mul_add, mul_smul_comm, sq]
      _ = v * u + (2 : K) • ((2 : K) • v - 1) - (2 : K) • v := by
            rw [hv, show v * 2 = (2 : K) • v by rw [h2one, mul_smul_comm, mul_one]]
      _ = v * u + (2 : K) • v - 2 := by rw [h2one]; module
  have h2 : v ^ 2 * u * v = (2 : K) • u + (4 : K) • v - 4 - u * v := by
    calc v ^ 2 * u * v = ((2 : K) • v - 1) * (u * v) := by rw [hv, mul_assoc]
      _ = (2 : K) • (v * u * v) - u * v := by rw [sub_mul, smul_mul_assoc, mul_assoc, one_mul]
      _ = (2 : K) • (u + (2 : K) • v - 2) - u * v := by rw [hvuv]
      _ = (2 : K) • u + (4 : K) • v - 4 - u * v := by
            have h4 : (4 : A) = (4 : K) • (1 : A) := by
              rw [show (4 : A) = 2 + 2 by norm_num, h2one]; module
            rw [h2one, h4]; module
  have heq := h1.symm.trans h2
  have h4 : (4 : A) = (4 : K) • (1 : A) := by
    rw [show (4 : A) = 2 + 2 by norm_num, h2one]; module
  rw [h2one, h4] at heq
  rw [h2one]
  calc u * v + v * u
    _ = (v * u + (2 : K) • v - (2 : K) • (1 : A)) + u * v -
          (2 : K) • v + (2 : K) • (1 : A) := by module
    _ = ((2 : K) • u + (4 : K) • v - (4 : K) • (1 : A) - u * v) + u * v -
          (2 : K) • v + (2 : K) • (1 : A) := by rw [heq]
    _ = (2 : K) • u + (2 : K) • v - (2 : K) • (1 : A) := by module

/-- Triple-product reduction identity (Eq. (44), `polypos.tex`, line 1007): when
$X^2 = 2X - 1$ holds in characteristic $\neq 2$, any three elements $u, v, w$ satisfying the
pairwise anticommutator relation $a b + b a = 2a + 2b - 2$ for $(v, w)$, $(u, w)$, and $(u v, w)$
satisfy $u v w = 1 - u - v - w + u v + u w + v w$. -/
theorem mul_three_eq_of_sq_eq_two_mul_sub_one {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hchar : ringChar K ≠ 2) (u v w : A)
    (hvw : v * w + w * v = (2 : K) • v + (2 : K) • w - 2)
    (huw : u * w + w * u = (2 : K) • u + (2 : K) • w - 2)
    (huvw : (u * v) * w + w * (u * v) = (2 : K) • (u * v) + (2 : K) • w - 2) :
    u * v * w = 1 - u - v - w + u * v + u * w + v * w := by
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have h2one : (2 : A) = (2 : K) • (1 : A) := by rw [two_smul, one_add_one_eq_two]
  have h_wuv : w * (u * v) = (2 : K) • (u * v) + (2 : K) • w - 2 - u * v * w :=
    eq_sub_of_add_eq' huvw
  have h_wv : w * v = (2 : K) • v + (2 : K) • w - 2 - v * w := eq_sub_of_add_eq' hvw
  have h_vw : v * w = (2 : K) • v + (2 : K) • w - 2 - w * v := eq_sub_of_add_eq hvw
  have h_uw : u * w = (2 : K) • u + (2 : K) • w - 2 - w * u := eq_sub_of_add_eq huw
  have h1 : u * v * w = 4 - (2 : K) • u - (2 : K) • v - (4 : K) • w +
      (2 : K) • (u * w) + (2 : K) • (v * w) + w * (u * v) := by
    have h4 : (4 : A) = (4 : K) • (1 : A) := by
      rw [show (4 : A) = 2 + 2 by norm_num, h2one]; module
    calc u * v * w = u * (v * w) := mul_assoc u v w
      _ = u * ((2 : K) • v + (2 : K) • w - 2 - w * v) := by rw [h_vw]
      _ = (2 : K) • (u * v) + (2 : K) • (u * w) - (2 : K) • u - (u * w) * v := by
            rw [mul_sub, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, mul_assoc]
            have hu2 : u * 2 = (2 : K) • u := by rw [h2one, mul_smul_comm, mul_one]
            rw [hu2]
      _ = (2 : K) • (u * v) + (2 : K) • (u * w) - (2 : K) • u -
            ((2 : K) • u + (2 : K) • w - 2 - w * u) * v := by rw [h_uw]
      _ = -(2 : K) • u + (2 : K) • v + (2 : K) • (u * w) -
            (2 : K) • (w * v) + w * (u * v) := by
            rw [sub_mul, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
            have h2v : (2 : A) * v = (2 : K) • v := by rw [h2one, smul_mul_assoc, one_mul]
            rw [h2v]
            module
      _ = -(2 : K) • u + (2 : K) • v + (2 : K) • (u * w) -
            (2 : K) • ((2 : K) • v + (2 : K) • w - 2 - v * w) + w * (u * v) := by rw [h_wv]
      _ = 4 - (2 : K) • u - (2 : K) • v - (4 : K) • w +
            (2 : K) • (u * w) + (2 : K) • (v * w) + w * (u * v) := by
            rw [h4, h2one]; module
  rw [h_wuv] at h1
  have hdouble : (2 : K) • (u * v * w) =
      (2 : K) • (1 - u - v - w + u * v + u * w + v * w) := by
    have h4 : (4 : A) = (4 : K) • (1 : A) := by
      rw [show (4 : A) = 2 + 2 by norm_num, h2one]; module
    rw [h4, h2one] at h1
    have hsum : u * v * w + u * v * w =
        (2 : K) • (1 : A) - (2 : K) • u - (2 : K) • v - (2 : K) • w +
          (2 : K) • (u * v) + (2 : K) • (u * w) + (2 : K) • (v * w) := by
      calc u * v * w + u * v * w
        _ = ((4 : K) • (1 : A) - (2 : K) • u - (2 : K) • v - (4 : K) • w +
              (2 : K) • (u * w) + (2 : K) • (v * w) +
              ((2 : K) • (u * v) + (2 : K) • w - (2 : K) • (1 : A) - u * v * w)) +
              u * v * w := by rw [← h1]
        _ = (2 : K) • (1 : A) - (2 : K) • u - (2 : K) • v - (2 : K) • w +
              (2 : K) • (u * v) + (2 : K) • (u * w) + (2 : K) • (v * w) := by module
    rw [← two_smul K] at hsum
    rw [hsum]; module
  calc u * v * w = (2 : K)⁻¹ • ((2 : K) • (u * v * w)) := (inv_smul_smul₀ h2K _).symm
    _ = (2 : K)⁻¹ • ((2 : K) • (1 - u - v - w + u * v + u * w + v * w)) := by rw [hdouble]
    _ = 1 - u - v - w + u * v + u * w + v * w := inv_smul_smul₀ h2K _

/-- Explicit bilinear multiplication law on $K$-linear combinations of $(1, x, y, x y)$ in
Theorem 4.2 (`polypos.tex`, lines 924–931). -/
theorem affine_four_basis_mul_expansion {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (x y : A) (hx : x ^ 2 = (2 : K) • x - 1) (hy : y ^ 2 = (2 : K) • y - 1)
    (hxy : (x * y) ^ 2 = (2 : K) • (x * y) - 1)
    (hyx : y * x = (2 : K) • x + (2 : K) • y - 2 - x * y)
    (α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ : K) :
    (α₁ • (1 : A) + α₂ • x + α₃ • y + α₄ • (x * y)) *
        (β₁ • (1 : A) + β₂ • x + β₃ • y + β₄ • (x * y)) =
      (α₁ * β₁ - α₂ * β₂ - 2 * α₃ * β₂ - α₃ * β₃ -
          2 * α₃ * β₄ - 2 * α₄ * β₂ - α₄ * β₄) • (1 : A) +
        (α₁ * β₂ + α₂ * β₁ + 2 * α₃ * β₂ + 2 * α₂ * β₂ +
          α₃ * β₄ + 2 * α₄ * β₂ - α₄ * β₃) • x +
        (α₁ * β₃ - α₂ * β₄ + 2 * α₃ * β₂ + α₃ * β₁ +
          2 * α₃ * β₃ + 2 * α₃ * β₄ + α₄ * β₂) • y +
        (α₁ * β₄ + α₂ * β₃ + 2 * α₂ * β₄ - α₃ * β₂ +
          α₄ * β₁ + 2 * α₄ * β₃ + 2 * α₄ * β₄) • (x * y) := by
  have h2one : (2 : A) = (2 : K) • (1 : A) := by rw [two_smul, one_add_one_eq_two]
  have hx2 : x * x = (2 : K) • x - 1 := by rw [← sq, hx]
  have hy2 : y * y = (2 : K) • y - 1 := by rw [← sq, hy]
  have hxy2 : (x * y) * (x * y) = (2 : K) • (x * y) - 1 := by rw [← sq, hxy]
  have hx_xy : x * (x * y) = (2 : K) • (x * y) - y := by
    calc x * (x * y) = (x * x) * y := (mul_assoc x x y).symm
      _ = ((2 : K) • x - 1) * y := by rw [hx2]
      _ = (2 : K) • (x * y) - y := by rw [sub_mul, smul_mul_assoc, one_mul]
  have hxy_x : (x * y) * x = (2 : K) • x + y - 2 := by
    calc (x * y) * x = x * (y * x) := mul_assoc x y x
      _ = x * ((2 : K) • x + (2 : K) • y - 2 - x * y) := by rw [hyx]
      _ = (2 : K) • (x * x) + (2 : K) • (x * y) - (2 : K) • x - x * (x * y) := by
            rw [mul_sub, mul_sub, mul_add, mul_smul_comm, mul_smul_comm]
            have hx2' : x * 2 = (2 : K) • x := by rw [h2one, mul_smul_comm, mul_one]
            rw [hx2']
      _ = (2 : K) • ((2 : K) • x - 1) + (2 : K) • (x * y) - (2 : K) • x -
            ((2 : K) • (x * y) - y) := by rw [hx2, hx_xy]
      _ = (2 : K) • x + y - 2 := by rw [h2one]; module
  have hxy_y : (x * y) * y = (2 : K) • (x * y) - x := by
    calc (x * y) * y = x * (y * y) := mul_assoc x y y
      _ = x * ((2 : K) • y - 1) := by rw [hy2]
      _ = (2 : K) • (x * y) - x := by rw [mul_sub, mul_smul_comm, mul_one]
  have hy_xy : y * (x * y) = x + (2 : K) • y - 2 := by
    calc y * (x * y) = (y * x) * y := (mul_assoc y x y).symm
      _ = ((2 : K) • x + (2 : K) • y - 2 - x * y) * y := by rw [hyx]
      _ = (2 : K) • (x * y) + (2 : K) • (y * y) - (2 : K) • y - (x * y) * y := by
            rw [sub_mul, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc]
            have h2y : (2 : A) * y = (2 : K) • y := by rw [h2one, smul_mul_assoc, one_mul]
            rw [h2y]
      _ = (2 : K) • (x * y) + (2 : K) • ((2 : K) • y - 1) - (2 : K) • y -
            ((2 : K) • (x * y) - x) := by rw [hy2, hxy_y]
      _ = x + (2 : K) • y - 2 := by rw [h2one]; module
  have hyx' : y * x = (2 : K) • x + (2 : K) • y - (2 : K) • (1 : A) - x * y := by
    simpa [h2one] using hyx
  have hxy_x' : (x * y) * x = (2 : K) • x + y - (2 : K) • (1 : A) := by
    simpa [h2one] using hxy_x
  have hy_xy' : y * (x * y) = x + (2 : K) • y - (2 : K) • (1 : A) := by
    simpa [h2one] using hy_xy
  calc (α₁ • (1 : A) + α₂ • x + α₃ • y + α₄ • (x * y)) *
        (β₁ • (1 : A) + β₂ • x + β₃ • y + β₄ • (x * y))
    _ = (α₁ * β₁) • (1 : A) + (α₁ * β₂) • x + (α₁ * β₃) • y + (α₁ * β₄) • (x * y) +
          ((α₂ * β₁) • x + (α₂ * β₂) • (x * x) + (α₂ * β₃) • (x * y) + (α₂ * β₄) • (x * (x * y))) +
          ((α₃ * β₁) • y + (α₃ * β₂) • (y * x) + (α₃ * β₃) • (y * y) + (α₃ * β₄) • (y * (x * y))) +
          ((α₄ * β₁) • (x * y) + (α₄ * β₂) • ((x * y) * x) + (α₄ * β₃) • ((x * y) * y) +
            (α₄ * β₄) • ((x * y) * (x * y))) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          module
    _ = (α₁ * β₁ - α₂ * β₂ - 2 * α₃ * β₂ - α₃ * β₃ -
          2 * α₃ * β₄ - 2 * α₄ * β₂ - α₄ * β₄) • (1 : A) +
          (α₁ * β₂ + α₂ * β₁ + 2 * α₃ * β₂ + 2 * α₂ * β₂ +
            α₃ * β₄ + 2 * α₄ * β₂ - α₄ * β₃) • x +
          (α₁ * β₃ - α₂ * β₄ + 2 * α₃ * β₂ + α₃ * β₁ +
            2 * α₃ * β₃ + 2 * α₃ * β₄ + α₄ * β₂) • y +
          (α₁ * β₄ + α₂ * β₃ + 2 * α₂ * β₄ - α₃ * β₂ +
            α₄ * β₁ + 2 * α₄ * β₃ + 2 * α₄ * β₄) • (x * y) := by
          rw [hx2, hy2, hxy2, hx_xy, hyx', hy_xy', hxy_x', hxy_y]
          module

/-! ### Part 3: Spanning families, finite-dimensionality, and dimension bounds -/

/-- Index type for the spanning family $\{1\} \cup \{x_i\} \cup \{x_j x_k : j < k\}$ on $m$
generators. -/
abbrev AffineBasisIdx (m : ℕ) : Type :=
  Unit ⊕ Fin m ⊕ {p : Fin m × Fin m // p.1 < p.2}

private lemma card_strict_lt_fin_prod (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m * (m - 1) / 2 := by
  rw [Fintype.card_subtype]
  let U : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2
  let V : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.2 < p.1
  let D : Finset (Fin m × Fin m) := Finset.univ.image fun i : Fin m ↦ (i, i)
  have hswap : V.card = U.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) fun p hp ↦ ⟨p.swap, ?_, Prod.swap_swap p⟩
    · simp only [U, V, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · simp only [U, V, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
  have hdisjUV : Disjoint U V := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [U, V, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hdisjUVD : Disjoint (U ∪ V) D := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [U, V, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image] at hp1 hp2
    obtain ⟨i, rfl⟩ := hp2
    exact lt_irrefl i (hp1.elim id id)
  have hunion : (U ∪ V) ∪ D = Finset.univ := by
    ext ⟨i, j⟩
    simp only [U, V, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq, iff_true]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl (Or.inl hij)
    · exact Or.inr ⟨i, rfl, rfl⟩
    · exact Or.inl (Or.inr hji)
  have hcardD : D.card = m := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_fin]
  have hcardAll : ((U ∪ V) ∪ D).card = m * m := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisjUVD, Finset.card_union_of_disjoint hdisjUV,
    hswap, hcardD] at hcardAll
  have hm_mul : m * m = m * (m - 1) + m := by
    cases m with
    | zero => rfl
    | succ n => simp [Nat.mul_succ, Nat.succ_mul]
  change U.card = m * (m - 1) / 2
  omega

/-- Cardinality of `AffineBasisIdx m` is $(m^2 + m + 2) / 2$. -/
theorem card_affineBasisIdx (m : ℕ) :
    Fintype.card (AffineBasisIdx m) = (m ^ 2 + m + 2) / 2 := by
  simp only [AffineBasisIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
    card_strict_lt_fin_prod]
  have hsq : m ^ 2 + m = m * (m - 1) + 2 * m := by
    cases m with
    | zero => rfl
    | succ n => simp [sq]; ring
  omega

/-- The spanning family $\{1\} \cup \{x_i\} \cup \{x_j x_k : j < k\}$ in an associative ring $A$. -/
@[expose]
def affineSpanFamily {A : Type*} [Ring A] {m : ℕ} (x : Fin m → A) : AffineBasisIdx m → A
  | Sum.inl () => 1
  | Sum.inr (Sum.inl i) => x i
  | Sum.inr (Sum.inr p) => x p.1.1 * x p.1.2

/-- Unfolding equation for `affineSpanFamily`. -/
theorem affineSpanFamily_def {A : Type*} [Ring A] {m : ℕ} (x : Fin m → A) :
    affineSpanFamily x = fun idx ↦ match idx with
      | Sum.inl () => 1
      | Sum.inr (Sum.inl i) => x i
      | Sum.inr (Sum.inr p) => x p.1.1 * x p.1.2 := rfl

/-- Evaluation of `affineSpanFamily` at `Sum.inl ()`. -/
@[simp] theorem affineSpanFamily_inl {A : Type*} [Ring A] {m : ℕ} (x : Fin m → A) :
    affineSpanFamily x (Sum.inl ()) = 1 := rfl

/-- Evaluation of `affineSpanFamily` at `Sum.inr (Sum.inl i)`. -/
@[simp] theorem affineSpanFamily_inr_inl {A : Type*} [Ring A] {m : ℕ} (x : Fin m → A) (i : Fin m) :
    affineSpanFamily x (Sum.inr (Sum.inl i)) = x i := rfl

/-- Evaluation of `affineSpanFamily` at `Sum.inr (Sum.inr p)`. -/
@[simp] theorem affineSpanFamily_inr_inr {A : Type*} [Ring A] {m : ℕ} (x : Fin m → A)
    (p : {p : Fin m × Fin m // p.1 < p.2}) :
    affineSpanFamily x (Sum.inr (Sum.inr p)) = x p.1.1 * x p.1.2 := rfl

/-- Over a field $K$ of characteristic $\neq 2$, if a unital associative $K$-algebra $A$ is
generated by $x_1, \dots, x_m$ whose multiplicative semigroup closure
$S = \langle x_1, \dots, x_m \rangle$ satisfies $X^2 = 2X - 1$, then `affineSpanFamily x` spans
$A$, $A$ is finite-dimensional over $K$ with $\dim_K(A) \le (m^2 + m + 2)/2$, and
`affineSpanFamily x` is linearly independent if and only if $\dim_K(A) = (m^2 + m + 2)/2$. -/
theorem span_pairs_eq_top_and_finrank_le_of_sq_eq_two_mul_sub_one {K A : Type*} [Field K]
    [Ring A] [Algebra K A] (hchar : ringChar K ≠ 2) {m : ℕ} (x : Fin m → A)
    (hgen : Algebra.adjoin K (Set.range x) = ⊤)
    (hsq : ∀ X ∈ Subsemigroup.closure (Set.range x), X ^ 2 = (2 : K) • X - 1) :
    Submodule.span K (Set.range (affineSpanFamily x)) = ⊤ ∧
      Module.Finite K A ∧
      Module.finrank K A ≤ (m ^ 2 + m + 2) / 2 ∧
      (LinearIndependent K (affineSpanFamily x) ↔ Module.finrank K A = (m ^ 2 + m + 2) / 2) := by
  let S := Subsemigroup.closure (Set.range x)
  have hxS : ∀ i : Fin m, x i ∈ S := fun i ↦ Subsemigroup.subset_closure ⟨i, rfl⟩
  have hcomm_pair : ∀ u ∈ S, ∀ v ∈ S, u * v + v * u = (2 : K) • u + (2 : K) • v - 2 := by
    intro u hu v hv
    have hu2 : u ^ 2 ∈ S := by rw [sq]; exact mul_mem hu hu
    exact mul_add_mul_comm_of_sq_eq_two_mul_sub_one hchar u v
      (hsq u hu) (hsq v hv) (hsq (u * v) (mul_mem hu hv)) (hsq (u ^ 2 * v) (mul_mem hu2 hv))
  let M : Submodule K A := Submodule.span K (Set.range (affineSpanFamily x))
  have h1M : (1 : A) ∈ M := Submodule.subset_span ⟨Sum.inl (), rfl⟩
  have hxM : ∀ i : Fin m, x i ∈ M := fun i ↦ Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩
  have hpairM : ∀ i j : Fin m, x i * x j ∈ M := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Submodule.subset_span ⟨Sum.inr (Sum.inr ⟨(i, j), hij⟩), rfl⟩
    · rw [← sq, hsq (x i) (hxS i)]
      exact sub_mem (Submodule.smul_mem M 2 (hxM i)) h1M
    · have hc := hcomm_pair (x j) (hxS j) (x i) (hxS i)
      have heq : x i * x j = (2 : K) • x j + (2 : K) • x i - 2 - x j * x i :=
        eq_sub_of_add_eq' hc
      rw [heq]
      have h2M : (2 : A) ∈ M := by rw [← one_add_one_eq_two]; exact add_mem h1M h1M
      exact sub_mem (sub_mem (add_mem (Submodule.smul_mem M 2 (hxM j))
        (Submodule.smul_mem M 2 (hxM i))) h2M)
        (Submodule.subset_span ⟨Sum.inr (Sum.inr ⟨(j, i), hji⟩), rfl⟩)
  have hleft_gen : ∀ (r : Fin m) {b : A}, b ∈ M → x r * b ∈ M := fun r {b} hb ↦ by
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨idx, rfl⟩ := hy
      rcases idx with ⟨⟩ | i | ⟨⟨j, k⟩, hjk⟩
      · rw [affineSpanFamily_inl, mul_one]; exact hxM r
      · rw [affineSpanFamily_inr_inl]; exact hpairM r i
      · rw [affineSpanFamily_inr_inr, ← mul_assoc]
        have h3 := mul_three_eq_of_sq_eq_two_mul_sub_one hchar (x r) (x j) (x k)
          (hcomm_pair (x j) (hxS j) (x k) (hxS k))
          (hcomm_pair (x r) (hxS r) (x k) (hxS k))
          (hcomm_pair (x r * x j) (mul_mem (hxS r) (hxS j)) (x k) (hxS k))
        rw [h3]
        exact add_mem (add_mem (add_mem (sub_mem (sub_mem (sub_mem h1M (hxM r)) (hxM j)) (hxM k))
          (hpairM r j)) (hpairM r k)) (hpairM j k)
    | zero => rw [mul_zero]; exact M.zero_mem
    | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact M.add_mem ih1 ih2
    | smul c _ _ ih => rw [mul_smul_comm]; exact M.smul_mem c ih
  have hleft_mon : ∀ {w : A}, w ∈ Submonoid.closure (Set.range x) →
      ∀ {b : A}, b ∈ M → w * b ∈ M := fun {w} hw ↦ by
    induction hw using Submonoid.closure_induction with
    | mem _ hz => obtain ⟨r, rfl⟩ := hz; exact fun hb ↦ hleft_gen r hb
    | one => intro b hb; rwa [one_mul]
    | mul _ _ _ _ ih1 ih2 => intro b hb; rw [mul_assoc]; exact ih1 (ih2 hb)
  have hspan : M = ⊤ := by
    refine top_unique ?_
    have hadj : (Algebra.adjoin K (Set.range x)).toSubmodule = ⊤ := by
      rw [hgen, Algebra.top_toSubmodule]
    rw [← hadj, Algebra.adjoin_eq_span]
    refine Submodule.span_le.mpr fun w hw ↦ ?_
    have hw1 := hleft_mon hw h1M
    rwa [mul_one] at hw1
  have hfin : Module.Finite K A :=
    Module.Finite.of_fg_top (hspan ▸ Submodule.fg_span (Set.finite_range _))
  have hle : Module.finrank K A ≤ (m ^ 2 + m + 2) / 2 := by
    rw [← card_affineBasisIdx m]
    exact finrank_le_of_span_eq_top hspan
  have hiff : LinearIndependent K (affineSpanFamily x) ↔
      Module.finrank K A = (m ^ 2 + m + 2) / 2 := by
    refine ⟨fun hli ↦ ?_, fun hdim ↦ ?_⟩
    · have h : Module.finrank K (Submodule.span K (Set.range (affineSpanFamily x))) =
          Fintype.card (AffineBasisIdx m) := finrank_span_eq_card hli
      change Module.finrank K M = Fintype.card (AffineBasisIdx m) at h
      rw [hspan, finrank_top, card_affineBasisIdx] at h
      exact h
    · exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge
        ((card_affineBasisIdx m).trans hdim.symm)
  exact ⟨hspan, hfin, hle, hiff⟩

/-- Two-generator specialization of spanning and dimension bounds: over a field $K$ of
characteristic $\neq 2$, if $A$ is generated by $\{x, y\}$ whose multiplicative semigroup closure
$S = \langle x, y \rangle$ satisfies $X^2 = 2X - 1$, then $\{1, x, y, x y\}$ spans $A$, $A$ is
finite-dimensional over $K$ with $\dim_K(A) \le 4$, and $(1, x, y, x y)$ is linearly independent
if and only if $\dim_K(A) = 4$. -/
theorem span_four_eq_top_and_finrank_le_four_of_pair_sq_eq_two_mul_sub_one
    {K A : Type*} [Field K] [Ring A] [Algebra K A] (hchar : ringChar K ≠ 2) (x y : A)
    (hgen : Algebra.adjoin K ({x, y} : Set A) = ⊤)
    (hsq : ∀ X ∈ Subsemigroup.closure ({x, y} : Set A), X ^ 2 = (2 : K) • X - 1) :
    Submodule.span K (Set.range (![1, x, y, x * y] : Fin 4 → A)) = ⊤ ∧
      Module.Finite K A ∧
      Module.finrank K A ≤ 4 ∧
      (LinearIndependent K (![1, x, y, x * y] : Fin 4 → A) ↔ Module.finrank K A = 4) := by
  have hrange : Set.range ![x, y] = ({x, y} : Set A) := by
    ext z; simp [or_comm]
  obtain ⟨hspan, hfin, hle, hiff⟩ :=
    span_pairs_eq_top_and_finrank_le_of_sq_eq_two_mul_sub_one hchar ![x, y]
      (hrange.symm ▸ hgen) (hrange.symm ▸ hsq)
  let e : Fin 4 ≃ AffineBasisIdx 2 :=
    { toFun := ![Sum.inl (), Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1),
        Sum.inr (Sum.inr ⟨(0, 1), by decide⟩)]
      invFun := fun idx ↦ match idx with
        | Sum.inl () => 0
        | Sum.inr (Sum.inl i) => if i = 0 then 1 else 2
        | Sum.inr (Sum.inr _) => 3
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun idx ↦ by
        rcases idx with ⟨⟩ | i | ⟨⟨j, k⟩, hjk⟩
        · rfl
        · fin_cases i <;> rfl
        · rcases j with ⟨j, hj⟩
          rcases k with ⟨k, hk⟩
          have hjk' : j < k := hjk
          have hj0 : j = 0 := by omega
          have hk1 : k = 1 := by omega
          subst hj0 hk1
          rfl }
  have hcomp : affineSpanFamily (![x, y] : Fin 2 → A) ∘ e = ![1, x, y, x * y] := by
    ext k; fin_cases k <;> rfl
  have hcomp' : (![1, x, y, x * y] : Fin 4 → A) ∘ e.symm =
      affineSpanFamily (![x, y] : Fin 2 → A) := by
    ext idx
    have hk := congr_fun hcomp (e.symm idx)
    simpa using hk.symm
  have hrange_eq : Set.range (![1, x, y, x * y] : Fin 4 → A) =
      Set.range (affineSpanFamily (![x, y] : Fin 2 → A)) := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨e k, by rw [← hcomp]; rfl⟩
    · rintro ⟨idx, rfl⟩
      exact ⟨e.symm idx, by
        have hk := congr_fun hcomp (e.symm idx)
        simpa using hk.symm⟩
  have hli_iff : LinearIndependent K (![1, x, y, x * y] : Fin 4 → A) ↔
      LinearIndependent K (affineSpanFamily (![x, y] : Fin 2 → A)) := by
    refine ⟨fun hli ↦ ?_, fun hli ↦ ?_⟩
    · rw [← hcomp']
      exact hli.comp e.symm e.symm.injective
    · rw [← hcomp]
      exact hli.comp e e.injective
  refine ⟨?_, hfin, by simpa using hle, hli_iff.trans (by simpa using hiff)⟩
  rw [hrange_eq, hspan]

/-! ### Part 4: Combined classifications for Theorems 4.2 and 4.3 -/

/-- Combined Theorem 4.2 classification: over a field $K$ of characteristic $\neq 2$, if a
nontrivial unital associative $K$-algebra $A$ is generated by $\{x, y\}$ (not both $1_A$) whose
multiplicative semigroup closure $S = \langle x, y \rangle$ satisfies $X^2 = aX + b$ with
$a, b \in K^*$, then $a = 2$, $b = -1$, $\{1, x, y, x y\}$ spans $A$, $A$ is finite-dimensional
over $K$ with $\dim_K(A) \le 4$, and $(1, x, y, x y)$ is a $K$-basis if and only if
$\dim_K(A) = 4$. -/
theorem thm42_affine_pair_classification {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Nontrivial A] (hchar : ringChar K ≠ 2) (x y : A) (hxy : x ≠ 1 ∨ y ≠ 1)
    (hgen : Algebra.adjoin K ({x, y} : Set A) = ⊤) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsq : ∀ X ∈ Subsemigroup.closure ({x, y} : Set A), X ^ 2 = a • X + algebraMap K A b) :
    a = 2 ∧ b = -1 ∧
      Submodule.span K (Set.range (![1, x, y, x * y] : Fin 4 → A)) = ⊤ ∧
      Module.Finite K A ∧
      Module.finrank K A ≤ 4 ∧
      (LinearIndependent K (![1, x, y, x * y] : Fin 4 → A) ↔ Module.finrank K A = 4) := by
  obtain ⟨rfl, rfl⟩ := eq_two_and_neg_one_of_pair_semigroup_sq_eq_affine hchar x y hxy ha hb hsq
  have hsq' : ∀ X ∈ Subsemigroup.closure ({x, y} : Set A), X ^ 2 = (2 : K) • X - 1 := by
    intro X hX
    simpa [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg] using hsq X hX
  obtain ⟨hspan, hfin, hle, hiff⟩ :=
    span_four_eq_top_and_finrank_le_four_of_pair_sq_eq_two_mul_sub_one
      hchar x y hgen hsq'
  exact ⟨rfl, rfl, hspan, hfin, hle, hiff⟩

/-- Combined Theorem 4.3 classification: over a field $K$ of characteristic $\neq 2$, if a
nontrivial unital associative $K$-algebra $A$ is generated by $x_1, \dots, x_m$ (not all equal to
$1_A$) whose multiplicative semigroup closure $S = \langle x_1, \dots, x_m \rangle$ satisfies
$X^2 = aX + b$ with $a, b \in K^*$, then $a = 2$, $b = -1$, `affineSpanFamily x` spans $A$, $A$
is finite-dimensional over $K$ with $\dim_K(A) \le (m^2 + m + 2)/2$, and `affineSpanFamily x` is
a $K$-basis if and only if $\dim_K(A) = (m^2 + m + 2)/2$. -/
theorem thm43_affine_fin_classification {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Nontrivial A] (hchar : ringChar K ≠ 2) {m : ℕ} (x : Fin m → A)
    (hdiff : ∃ i : Fin m, x i ≠ 1) (hgen : Algebra.adjoin K (Set.range x) = ⊤)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsq : ∀ X ∈ Subsemigroup.closure (Set.range x), X ^ 2 = a • X + algebraMap K A b) :
    a = 2 ∧ b = -1 ∧
      Submodule.span K (Set.range (affineSpanFamily x)) = ⊤ ∧
      Module.Finite K A ∧
      Module.finrank K A ≤ (m ^ 2 + m + 2) / 2 ∧
      (LinearIndependent K (affineSpanFamily x) ↔ Module.finrank K A = (m ^ 2 + m + 2) / 2) := by
  obtain ⟨rfl, rfl⟩ :=
    eq_two_and_neg_one_of_semigroup_sq_eq_affine_of_exists_ne_one hchar x hdiff ha hb hsq
  have hsq' : ∀ X ∈ Subsemigroup.closure (Set.range x), X ^ 2 = (2 : K) • X - 1 := by
    intro X hX
    simpa [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg] using hsq X hX
  obtain ⟨hspan, hfin, hle, hiff⟩ :=
    span_pairs_eq_top_and_finrank_le_of_sq_eq_two_mul_sub_one hchar x hgen hsq'
  exact ⟨rfl, rfl, hspan, hfin, hle, hiff⟩

end Papers.arxiv_2512_06125
