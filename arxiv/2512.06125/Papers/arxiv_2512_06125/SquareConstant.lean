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

public import PaperLib.RingTheory.NonUnitalSubring.Idealizer
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Associative Algebras Satisfying Quadratic Constant Identities $X^2 = k$

This module formalizes the nil-index and nilpotency-index definitions from Section 1 and the
classification of finitely generated associative algebras satisfying constant-square identities
$X^2 = k$ ($k \in K$) from Section 2 of Josimar da Silva Rocha, *Classification of Associative
Algebras Satisfying Quadratic Polynomial Identities* (`arXiv:2512.06125v1`), proved under
standard Lean axioms:

1. **Nil-index and nilpotency-index predicates**: `Papers.arxiv_2512_06125.IsNilOfIndex` and
   `Papers.arxiv_2512_06125.IsNilpotentOfIndex` for associative non-unital rings, using
   right-associated tuple products `NonUnitalSubring.tupleProd` and multiplicative powers
   `NonUnitalSubring.powSucc`, together with low-index characterizations and the implication
   `Papers.arxiv_2512_06125.IsNilpotentOfIndex.isNilOfIndex`.
2. **Restriction to $k \in \{0, 1\}$**: if a nonempty family of generators in a nontrivial unital
   $K$-algebra generates a multiplicative semigroup $S$ in which $X^2 = k$ for all $X \in S$, then
   $k = 0$ or $k = 1$ (`Papers.arxiv_2512_06125.eq_zero_or_one_of_semigroup_sq_eq_const`).
3. **Algebras satisfying $X^2 = 0$ in characteristic $\neq 2$**: anticommutativity $x y = -y x$,
   vanishing of all triple products $x (y z) = 0$, nilpotency of index $3$, finite-dimensionality,
   and the sharp upper bound $\dim_K(A) \le m(m+1)/2$ on $m$ generators
   (`Papers.arxiv_2512_06125.isNilpotentOfIndex_three_and_finrank_le_of_mul_self_eq_zero`),
   accompanied by the explicit $3$-dimensional $2$-generator subalgebra of $M_4(K)$
   (`Papers.arxiv_2512_06125.ex21Subalgebra`) realizing nilpotency index $3$ and dimension $3$.
4. **Algebras satisfying $X^2 = 0$ in characteristic $2$**: commutativity, nilpotency of index
   $m + 1$, finite-dimensionality, and the upper bound $\dim_K(A) \le 2^m - 1$
   (`mul_comm_and_isNilpotentOfIndex_succ_and_finrank_le_of_char_two_mul_self_eq_zero`),
   with sharpness at $m = 2$ witnessed over $\mathbb{F}_2$
   (`ex21Subalgebra_zmod_two_sharpness`).
5. **Unital algebras whose generating semigroup satisfies $X^2 = 1$**: commutativity,
   finite-dimensionality, and the upper bound $\dim_K(A) \le 2^m$
   (`mul_comm_and_finrank_le_two_pow_of_semigroup_sq_eq_one`), exact
   realization of $\dim_K(A) = 2^m$ on the group algebra $K[(\mathbb{Z}/2\mathbb{Z})^m]$
   (`finrank_monoidAlgebra_zmod_two_pow`), a $2$-generator quotient
   counterexample $\mathbb{Q} \times \mathbb{Q}$ of dimension $2 < 2^2$
   (`sqEqOneCounterexample_disproof`), and the $4$-dimensional
   $2$-generator matrix subalgebra of $M_4(K)$ (`ex22Subalgebra`).

## Main declarations

- `IsNilOfIndex`, `IsNilpotentOfIndex`, `isNilpotentOfIndex_succ_iff_tupleProd`,
  `IsNilpotentOfIndex.isNilOfIndex`
- `eq_zero_or_one_of_semigroup_sq_eq_const`
- `mul_anticomm_of_mul_self_eq_zero`, `mul_three_eq_zero_of_mul_self_eq_zero`,
  `isNilpotentOfIndex_three_and_finrank_le_of_mul_self_eq_zero`
- `ex21GenX`, `ex21GenY`, `ex21Subalgebra`, `mul_self_eq_zero_ex21Subalgebra`,
  `isNilpotentOfIndex_three_ex21Subalgebra`, `not_isNilpotentOfIndex_two_ex21Subalgebra`,
  `ex21Basis`, `finrank_ex21Subalgebra`, `mem_ex21Subalgebra_iff`
- `ex21Subalgebra_zmod_two_sharpness`,
  `mul_comm_and_isNilpotentOfIndex_succ_and_finrank_le_of_char_two_mul_self_eq_zero`
- `mul_comm_and_finrank_le_two_pow_of_semigroup_sq_eq_one`, `sqEqOneUnivGen`,
  `adjoin_sqEqOneUnivGen_eq_top`, `sq_eq_one_of_mem_closure_sqEqOneUnivGen`,
  `finrank_monoidAlgebra_zmod_two_pow`, `sqEqOneCounterexampleGen`,
  `sqEqOneCounterexample_disproof`
- `ex22GenX`, `ex22GenY`, `ex22Subalgebra`, `sq_eq_one_of_mem_closure_ex22`,
  `toNonUnitalSubalgebra_ex22Subalgebra`, `ex22Basis`, `finrank_ex22Subalgebra`,
  `mem_ex22Subalgebra_iff`, `ex22_mul_expansion`

## Source correspondence

- Source document: `polypos.tex` (`arXiv:2512.06125v1`,
  Section 1 lines 312–313 and Section 2 lines 324–489).
- Section 1 nil-index and nilpotency-index definitions (lines 312–313):
  `IsNilOfIndex`, `IsNilpotentOfIndex`, `IsNilpotentOfIndex.isNilOfIndex`.
- Lemma 2.1 (lines 329–335): `eq_zero_or_one_of_semigroup_sq_eq_const`
  (making explicit the standing assumptions $0 < m$ and `[Nontrivial A]` so the generating
  semigroup is nonempty and `algebraMap K A` is injective).
- Theorem 2.1 (lines 343–378):
  `mul_anticomm_of_mul_self_eq_zero`, `mul_three_eq_zero_of_mul_self_eq_zero`,
  `isNilpotentOfIndex_three_and_finrank_le_of_mul_self_eq_zero`.
  Following the matrix subalgebra construction of Example 2.1 and GAP's `Algebra(K, gens)`,
  Section 2.1 is formalized for associative non-unital $K$-algebras generated via
  `NonUnitalAlgebra.adjoin`.
- Example 2.1 (`polypos.tex`, lines 381–420): `ex21GenX`, `ex21GenY`, `ex21Subalgebra`,
  `mul_self_eq_zero_ex21Subalgebra`, `isNilpotentOfIndex_three_ex21Subalgebra`,
  `not_isNilpotentOfIndex_two_ex21Subalgebra`, `ex21Basis`, `finrank_ex21Subalgebra`,
  `mem_ex21Subalgebra_iff`.
- Theorem 2.2 (lines 423–432):
  `mul_comm_and_isNilpotentOfIndex_succ_and_finrank_le_of_char_two_mul_self_eq_zero`,
  `ex21Subalgebra_zmod_two_sharpness`.
- Theorem 2.3 (lines 440–450):
  `Papers.arxiv_2512_06125.mul_comm_and_finrank_le_two_pow_of_semigroup_sq_eq_one`,
  `Papers.arxiv_2512_06125.sqEqOneUnivGen`,
  `Papers.arxiv_2512_06125.adjoin_sqEqOneUnivGen_eq_top`,
  `Papers.arxiv_2512_06125.sq_eq_one_of_mem_closure_sqEqOneUnivGen`,
  `Papers.arxiv_2512_06125.finrank_monoidAlgebra_zmod_two_pow`,
  `Papers.arxiv_2512_06125.sqEqOneCounterexampleGen`,
  `Papers.arxiv_2512_06125.sqEqOneCounterexample_disproof`.
- Example 2.2 (`polypos.tex`, lines 454–488): `Papers.arxiv_2512_06125.ex22GenX`,
  `Papers.arxiv_2512_06125.ex22GenY`, `Papers.arxiv_2512_06125.ex22Subalgebra`,
  `Papers.arxiv_2512_06125.sq_eq_one_of_mem_closure_ex22`,
  `Papers.arxiv_2512_06125.toNonUnitalSubalgebra_ex22Subalgebra`,
  `Papers.arxiv_2512_06125.ex22Basis`, `Papers.arxiv_2512_06125.finrank_ex22Subalgebra`,
  `Papers.arxiv_2512_06125.mem_ex22Subalgebra_iff`,
  `Papers.arxiv_2512_06125.ex22_mul_expansion`.

## Formalization Notes

- **Non-degeneracy hypotheses in Lemma 2.1 (`polypos.tex`, lines 329–335)**:
  `Papers.arxiv_2512_06125.eq_zero_or_one_of_semigroup_sq_eq_const` makes explicit the tacit
  standing assumptions `0 < m` (so the generating semigroup $S$ is nonempty) and `[Nontrivial A]`
  (so `algebraMap K A` is injective). When $m = 0$ (empty generating semigroup) or $A = \{0\}$,
  $X^2 = k \cdot 1_A$ holds for every $k \in K$, e.g. $k = 2$
  (`Papers.arxiv_2512_06125.eq_zero_or_one_empty_gen_counterexample`,
  `Papers.arxiv_2512_06125.eq_zero_or_one_subsingleton_counterexample`).
- **Statement discrepancy in Theorem 2.3 (`polypos.tex`, lines 440–450)**: An arbitrary
  associative $K$-algebra $A$ generated by a multiplicative semigroup
  $S = \langle x_1, \dots, x_m \rangle$ satisfying $X^2 = 1$ for all $X \in S$ need not be
  isomorphic to the universal quotient $K[(\mathbb{Z}/2\mathbb{Z})^m]$ and therefore satisfies
  the dimension bound $\dim_K(A) \le 2^m$ rather than $\dim_K(A) = 2^m$ in general. Exact
  equality $\dim_K(A) = 2^m$ holds for the universal group algebra
  `MonoidAlgebra K (Multiplicative (Fin m → ZMod 2))`, whereas for $m = 2$ the commutative
  $\mathbb{Q}$-algebra $\mathbb{Q} \times \mathbb{Q}$ with distinct non-scalar generators
  $x_1 = (1, -1)$ and $x_2 = (-1, 1)$ satisfies all hypotheses (generating $\mathbb{Q} \times
  \mathbb{Q}$ both as a unital and as a non-unital $\mathbb{Q}$-algebra) while
  $\dim_{\mathbb{Q}}(\mathbb{Q} \times \mathbb{Q}) = 2 \neq 2^2$
  (`Papers.arxiv_2512_06125.sqEqOneCounterexample_disproof`).
-/

public section

namespace Papers.arxiv_2512_06125

/-! ### Nil-index and nilpotency-index predicates for non-unital rings -/

/-- An associative non-unital ring $A$ is nil of index $n$ if $n > 0$ and the $n$-fold product of
every element $a \in A$ vanishes. -/
@[expose]
def IsNilOfIndex (n : ℕ) (A : Type*) [NonUnitalRing A] : Prop :=
  0 < n ∧ ∀ a : A, NonUnitalSubring.tupleProd (n := n - 1) (fun _ ↦ a) = 0

/-- Unfolding equation for `IsNilOfIndex`. -/
theorem isNilOfIndex_def (n : ℕ) (A : Type*) [NonUnitalRing A] :
    IsNilOfIndex n A =
      (0 < n ∧ ∀ a : A, NonUnitalSubring.tupleProd (n := n - 1) (fun _ ↦ a) = 0) := rfl

/-- An associative non-unital ring $A$ is nilpotent of index $m$ if $m > 0$ and its $m$-th
multiplicative power $(\top : \mathrm{NonUnitalSubring}\ A)^{\langle m \rangle}$ vanishes. -/
@[expose]
def IsNilpotentOfIndex (m : ℕ) (A : Type*) [NonUnitalRing A] : Prop :=
  0 < m ∧ (⊤ : NonUnitalSubring A).powSucc (m - 1) = ⊥

/-- Unfolding equation for `IsNilpotentOfIndex`. -/
theorem isNilpotentOfIndex_def (m : ℕ) (A : Type*) [NonUnitalRing A] :
    IsNilpotentOfIndex m A = (0 < m ∧ (⊤ : NonUnitalSubring A).powSucc (m - 1) = ⊥) := rfl

section NilCharacterizations
variable {A : Type*} [NonUnitalRing A]

/-- Characterization of `IsNilOfIndex` in terms of positivity of $n$ and
vanishing of constant $n$-tuple products. -/
@[grind =] theorem isNilOfIndex_iff {n : ℕ} :
    IsNilOfIndex n A ↔
      0 < n ∧ ∀ a : A, NonUnitalSubring.tupleProd (n := n - 1) (fun _ ↦ a) = 0 := Iff.rfl

/-- A non-unital ring is nil of index $2$ if and only if $a \cdot a = 0$ for every element $a$. -/
@[simp] theorem isNilOfIndex_two_iff :
    IsNilOfIndex 2 A ↔ ∀ a : A, a * a = 0 := by
  rw [isNilOfIndex_iff]
  refine ⟨fun h a ↦ ?_, fun h ↦ ⟨Nat.zero_lt_two, fun a ↦ ?_⟩⟩
  · have ha := h.2 a; rwa [NonUnitalSubring.tupleProd_succ, NonUnitalSubring.tupleProd_zero] at ha
  · rw [NonUnitalSubring.tupleProd_succ, NonUnitalSubring.tupleProd_zero]; exact h a

/-- Characterization of `IsNilpotentOfIndex` via `NonUnitalSubring.powSucc`. -/
@[grind =] theorem isNilpotentOfIndex_iff {m : ℕ} :
    IsNilpotentOfIndex m A ↔ 0 < m ∧ (⊤ : NonUnitalSubring A).powSucc (m - 1) = ⊥ := Iff.rfl

/-- An associative non-unital ring $A$ is nilpotent of index $n + 1$ if and only if the product of
every $(n + 1)$-tuple of elements of $A$ vanishes. -/
theorem isNilpotentOfIndex_succ_iff_tupleProd {n : ℕ} :
    IsNilpotentOfIndex (n + 1) A ↔
      ∀ f : Fin (n + 1) → A, NonUnitalSubring.tupleProd f = 0 := by
  rw [isNilpotentOfIndex_iff, Nat.add_sub_cancel, NonUnitalSubring.powSucc_eq_bot_iff_tupleProd]
  exact ⟨fun h f ↦ h.2 f fun _ ↦ NonUnitalSubring.mem_top _,
    fun h ↦ ⟨Nat.succ_pos n, fun f _ ↦ h f⟩⟩

/-- A non-unital ring is nilpotent of index $2$ if and only if $x \cdot y = 0$ for all $x, y$. -/
@[simp] theorem isNilpotentOfIndex_two_iff :
    IsNilpotentOfIndex 2 A ↔ ∀ x y : A, x * y = 0 := by
  rw [isNilpotentOfIndex_succ_iff_tupleProd (n := 1)]
  refine ⟨fun h x y ↦ ?_, fun h f ↦ ?_⟩
  · have hxy := h ![x, y]
    rwa [NonUnitalSubring.tupleProd_succ, NonUnitalSubring.tupleProd_zero] at hxy
  · rw [NonUnitalSubring.tupleProd_succ, NonUnitalSubring.tupleProd_zero]; exact h (f 0) (f 1)

/-- A non-unital ring is nilpotent of index $3$ if and only if $x (y z) = 0$ for all $x, y, z$. -/
@[simp] theorem isNilpotentOfIndex_three_iff :
    IsNilpotentOfIndex 3 A ↔ ∀ x y z : A, x * (y * z) = 0 := by
  rw [isNilpotentOfIndex_succ_iff_tupleProd (n := 2)]
  refine ⟨fun h x y z ↦ ?_, fun h f ↦ ?_⟩
  · have hxyz := h ![x, y, z]
    rwa [NonUnitalSubring.tupleProd_succ, NonUnitalSubring.tupleProd_succ,
      NonUnitalSubring.tupleProd_zero] at hxyz
  · rw [NonUnitalSubring.tupleProd_succ, NonUnitalSubring.tupleProd_succ,
      NonUnitalSubring.tupleProd_zero]
    exact h (f 0) (f 1) (f 2)

/-- Every associative non-unital ring that is nilpotent of index $m$ is also nil of index $m$. -/
theorem IsNilpotentOfIndex.isNilOfIndex {m : ℕ} (h : IsNilpotentOfIndex m A) :
    IsNilOfIndex m A := by
  rw [isNilpotentOfIndex_iff] at h
  exact ⟨h.1, fun a ↦ (NonUnitalSubring.powSucc_eq_bot_iff_tupleProd.mp h.2) (fun _ ↦ a)
    fun _ ↦ NonUnitalSubring.mem_top a⟩

end NilCharacterizations

/-! ### Restriction of $X^2 = k$ on a generating semigroup to $k \in \{0, 1\}$ -/

/-- In a nontrivial unital $K$-algebra $A$ over an arbitrary field $K$, if $m > 0$ elements
$x_1, \dots, x_m \in A$ generate a multiplicative semigroup $S$ in which every element $X \in S$
satisfies $X^2 = k$ for a fixed scalar $k \in K$, then $k = 0$ or $k = 1$. This holds in every
characteristic and without assuming that $S$ generates $A$ as a $K$-algebra. -/
theorem eq_zero_or_one_of_semigroup_sq_eq_const {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Nontrivial A] {m : ℕ} (hm : 0 < m) (x : Fin m → A) {k : K}
    (hsq : ∀ X ∈ Subsemigroup.closure (Set.range x), X ^ 2 = algebraMap K A k) :
    k = 0 ∨ k = 1 := by
  let x₀ : A := x ⟨0, hm⟩
  have hx₀ : x₀ ∈ Subsemigroup.closure (Set.range x) :=
    Subsemigroup.subset_closure ⟨⟨0, hm⟩, rfl⟩
  have hx₀_sq : x₀ ^ 2 ∈ Subsemigroup.closure (Set.range x) := by rw [sq]; exact mul_mem hx₀ hx₀
  have h1 : (x₀ ^ 2) ^ 2 = algebraMap K A k := hsq (x₀ ^ 2) hx₀_sq
  rw [hsq x₀ hx₀, ← map_pow] at h1
  have hk_sq : k ^ 2 = k := (algebraMap K A).injective h1
  have hmul : k * (k - 1) = 0 := by
    calc k * (k - 1) = k ^ 2 - k := by ring
      _ = 0 := sub_eq_zero.mpr hk_sq
  exact (mul_eq_zero.mp hmul).imp _root_.id sub_eq_zero.mp

/-- Counterexample showing that Lemma 2.1 (`polypos.tex`, lines 329–335) requires `0 < m`: when
$m = 0$, the generating semigroup is empty, so $X^2 = 2 \cdot 1$ holds vacuously on $S$ in the
nontrivial $\mathbb{Q}$-algebra $\mathbb{Q}$, even though $2 \notin \{0, 1\}$. -/
theorem eq_zero_or_one_empty_gen_counterexample :
    Nontrivial ℚ ∧
      Algebra.adjoin ℚ (Set.range (Fin.elim0 : Fin 0 → ℚ)) = ⊤ ∧
      (∀ X ∈ Subsemigroup.closure (Set.range (Fin.elim0 : Fin 0 → ℚ)),
        X ^ 2 = algebraMap ℚ ℚ 2) ∧
      ((2 : ℚ) ≠ 0 ∧ (2 : ℚ) ≠ 1) := by
  refine ⟨inferInstance, ?_, ?_, by norm_num, by norm_num⟩
  · refine top_unique fun q _ ↦ ?_
    simpa using (SMulMemClass.smul_mem q (one_mem _) :
      q • (1 : ℚ) ∈ Algebra.adjoin ℚ (Set.range (Fin.elim0 : Fin 0 → ℚ)))
  · intro X hX
    have hbot : Subsemigroup.closure (Set.range (Fin.elim0 : Fin 0 → ℚ)) = ⊥ := by
      simp [Set.range_eq_empty]
    rw [hbot] at hX
    exact absurd hX Subsemigroup.notMem_bot

/-- Counterexample showing that Lemma 2.1 (`polypos.tex`, lines 329–335) requires `[Nontrivial A]`:
on the trivial $\mathbb{Q}$-algebra $A = \mathbb{Z}/1\mathbb{Z}$ with $m = 1 > 0$, every $X$ in the
generating semigroup satisfies $X^2 = 2 \cdot 1_A$, even though $2 \notin \{0, 1\}$. -/
theorem eq_zero_or_one_subsingleton_counterexample :
    ∃ (_ : Algebra ℚ (ZMod 1)),
      0 < (1 : ℕ) ∧
      Subsingleton (ZMod 1) ∧
      Algebra.adjoin ℚ (Set.range (![(0 : ZMod 1)] : Fin 1 → ZMod 1)) = ⊤ ∧
      (∀ X ∈ Subsemigroup.closure (Set.range (![(0 : ZMod 1)] : Fin 1 → ZMod 1)),
        X ^ 2 = algebraMap ℚ (ZMod 1) 2) ∧
      ((2 : ℚ) ≠ 0 ∧ (2 : ℚ) ≠ 1) := by
  let f : ℚ →+* ZMod 1 :=
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
  refine ⟨f.toAlgebra, zero_lt_one, inferInstance, ?_, ?_, by norm_num, by norm_num⟩
  · refine top_unique fun a _ ↦ ?_
    rw [Subsingleton.elim a 0]
    exact zero_mem _
  · intro X _
    exact Subsingleton.elim _ _

/-! ### Non-unital algebras satisfying $X^2 = 0$ in characteristic $\neq 2$ -/

/-- In any associative non-unital ring satisfying $X \cdot X = 0$ for every element $X$,
multiplication is anticommutative: $x y = -(y x)$. -/
theorem mul_anticomm_of_mul_self_eq_zero {A : Type*} [NonUnitalRing A]
    (hsq : ∀ X : A, X * X = 0) (x y : A) : x * y = -(y * x) := by
  have hxy : (x + y) * (x + y) = 0 := hsq (x + y)
  rw [mul_add, add_mul, add_mul, hsq x, hsq y, zero_add, add_zero] at hxy
  exact eq_neg_of_add_eq_zero_right hxy

/-- Over a field $K$ of characteristic different from $2$, every associative non-unital
$K$-module ring $A$ satisfying $X \cdot X = 0$ for all $X \in A$ satisfies $x (y z) = 0$ for all
$x, y, z \in A$. -/
theorem mul_three_eq_zero_of_mul_self_eq_zero {K A : Type*} [Field K] [NonUnitalRing A]
    [Module K A] (hchar : ringChar K ≠ 2) (hsq : ∀ X : A, X * X = 0) (x y z : A) :
    x * (y * z) = 0 := by
  have hanti := mul_anticomm_of_mul_self_eq_zero hsq
  have h1 : x * (y * z) = -(y * z * x) := hanti x (y * z)
  have h2 : x * (y * z) = y * z * x := by
    calc x * (y * z)
      _ = (x * y) * z := (mul_assoc x y z).symm
      _ = (-(y * x)) * z := by rw [hanti x y]
      _ = -(y * (x * z)) := by rw [neg_mul, mul_assoc]
      _ = -(y * (-(z * x))) := by rw [hanti x z]
      _ = y * (z * x) := by rw [mul_neg, neg_neg]
      _ = y * z * x := (mul_assoc y z x).symm
  have hsum : (2 : K) • (x * (y * z)) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (h1.trans (congrArg Neg.neg h2.symm))
  have htwo_ne : (2 : K) ≠ 0 := fun htwo ↦ by
    have hcast : ((2 : ℕ) : K) = 0 := by simpa using htwo
    rcases (Nat.dvd_prime Nat.prime_two).mp ((ringChar.spec K 2).mp hcast) with h1_c | h2_c
    · exact CharP.ringChar_ne_one h1_c
    · exact hchar h2_c
  calc x * (y * z) = (2 : K)⁻¹ • ((2 : K) • (x * (y * z))) := (inv_smul_smul₀ htwo_ne _).symm
    _ = 0 := by rw [hsum, smul_zero]

private lemma span_eq_top_of_range_and_mul_mem {K A : Type*} [Field K] [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {m : ℕ} (x : Fin m → A)
    (hgen : NonUnitalAlgebra.adjoin K (Set.range x) = ⊤) (B : Finset A)
    (hrange : ∀ i, x i ∈ B) (hmul : ∀ k, ∀ b ∈ B, x k * b ∈ Submodule.span K (B : Set A)) :
    Submodule.span K (B : Set A) = ⊤ := by
  let M : Submodule K A := Submodule.span K (B : Set A)
  have hleft_M : ∀ (k : Fin m) {y : A}, y ∈ M → x k * y ∈ M := fun k {y} hy ↦ by
    induction hy using Submodule.span_induction with
    | mem b hb => exact hmul k b hb
    | zero => rw [mul_zero]; exact M.zero_mem
    | add u v _ _ hu hv => rw [mul_add]; exact M.add_mem hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact M.smul_mem c hu
  have hleft_cl : ∀ {w : A}, w ∈ Subsemigroup.closure (Set.range x) → ∀ {y : A}, y ∈ M →
      w * y ∈ M := fun {w} hw ↦ by
    induction hw using Subsemigroup.closure_induction with
    | mem _ hu => obtain ⟨k, rfl⟩ := hu; exact fun hy ↦ hleft_M k hy
    | mul _ _ _ _ ihu ihv => intro y hy; rw [mul_assoc]; exact ihu (ihv hy)
  have hcl : (Subsemigroup.closure (Set.range x) : Set A) ⊆ (M : Set A) := fun w hw ↦ by
    induction hw using Subsemigroup.closure_induction with
    | mem _ hu => obtain ⟨i, rfl⟩ := hu; exact Submodule.subset_span (hrange i)
    | mul _ _ hu _ _ ihv => exact hleft_cl hu ihv
  refine top_unique ?_
  have htop : (⊤ : NonUnitalSubalgebra K A).toSubmodule = ⊤ := rfl
  have hadj : (NonUnitalAlgebra.adjoin K (Set.range x)).toSubmodule = ⊤ := by rw [hgen, htop]
  rw [← hadj, NonUnitalAlgebra.adjoin_eq_span]
  exact Submodule.span_le.mpr hcl

private lemma card_filter_le_fin_prod (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 ≤ p.2).card =
      m * (m + 1) / 2 := by
  let U : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let V : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hswap : V.card = U.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) fun p hp ↦ ⟨p.swap, ?_, Prod.swap_swap p⟩
    · simp only [U, V, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · simp only [U, V, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
  have hunion : U ∪ V = Finset.univ := by
    ext p; simp only [U, V, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact le_total p.1 p.2
  have hinter : U ∩ V = Finset.univ.image (fun i : Fin m ↦ (i, i)) := by
    ext ⟨i, j⟩
    simp only [U, V, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨i, rfl, le_antisymm h.1 h.2⟩, fun ⟨k, hk₁, hk₂⟩ ↦ by subst hk₁ hk₂; simp⟩
  have hcard_inter : (U ∩ V).card = m := by
    rw [hinter, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_fin]
  have hcard_union : (U ∪ V).card = m * m := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hsum := Finset.card_union_add_card_inter U V
  have hm_mul : m * (m + 1) = m * m + m := by ring
  rw [hcard_union, hcard_inter, hswap, ← hm_mul] at hsum
  change U.card = m * (m + 1) / 2; omega

/-- Over a field $K$ of characteristic different from $2$, an associative non-unital $K$-algebra
$A$ generated by $m$ elements $x_1, \dots, x_m$ and satisfying $X \cdot X = 0$ for every $X \in A$
is nilpotent of index $3$, finite-dimensional over $K$, and satisfies
$\dim_K(A) \le m(m+1)/2$. -/
theorem isNilpotentOfIndex_three_and_finrank_le_of_mul_self_eq_zero {K A : Type*} [Field K]
    [NonUnitalRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hchar : ringChar K ≠ 2) {m : ℕ} (x : Fin m → A)
    (hgen : NonUnitalAlgebra.adjoin K (Set.range x) = ⊤) (hsq : ∀ X : A, X * X = 0) :
    IsNilpotentOfIndex 3 A ∧ Module.Finite K A ∧ Module.finrank K A ≤ m * (m + 1) / 2 := by
  classical
  have hthree : ∀ a b c : A, a * (b * c) = 0 := mul_three_eq_zero_of_mul_self_eq_zero hchar hsq
  let U : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let g : Fin m × Fin m → A := fun p ↦ if p.1 = p.2 then x p.1 else x p.1 * x p.2
  let B : Finset A := U.image g
  have hx_mem_B : ∀ i : Fin m, x i ∈ B := fun i ↦
    Finset.mem_image.mpr ⟨(i, i), by simp [U], by simp [g]⟩
  have hmul_mem_B : ∀ {i j : Fin m}, i < j → x i * x j ∈ B := fun {i j} hij ↦
    Finset.mem_image.mpr ⟨(i, j), by simp [U, le_of_lt hij], by simp [g, ne_of_lt hij]⟩
  have hspan_top : Submodule.span K (B : Set A) = ⊤ :=
    span_eq_top_of_range_and_mul_mem x hgen B hx_mem_B fun k b hb ↦ by
      obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hb
      dsimp only [g]; split_ifs with heq
      · rcases lt_trichotomy k i with hki | rfl | hik
        · exact Submodule.subset_span (hmul_mem_B hki)
        · rw [hsq (x k)]; exact Submodule.zero_mem _
        · rw [mul_anticomm_of_mul_self_eq_zero hsq (x k) (x i)]
          exact Submodule.neg_mem _ (Submodule.subset_span (hmul_mem_B hik))
      · rw [hthree (x k) (x i) (x j)]; exact Submodule.zero_mem _
  have hcard : B.card ≤ m * (m + 1) / 2 :=
    Finset.card_image_le.trans_eq (card_filter_le_fin_prod m)
  refine ⟨isNilpotentOfIndex_three_iff.mpr hthree, Module.finite_def.mpr ⟨B, hspan_top⟩, ?_⟩
  rw [← finrank_top, ← hspan_top]
  exact (finrank_span_finset_le_card B).trans hcard

/-! ### Explicit $4 \times 4$ matrix realization for $X^2 = 0$ on $2$ generators -/

/-- First $4 \times 4$ strictly upper-triangular matrix generator $x = E_{0,1} + E_{2,3}$ over a
field $K$. -/
@[expose]
def ex21GenX (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0

/-- Unfolding equation for `ex21GenX`. -/
theorem ex21GenX_def (K : Type*) [Field K] :
    ex21GenX K = Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0 := rfl

/-- Matrix entry formula for `ex21GenX`. -/
@[simp, grind =] theorem ex21GenX_apply (K : Type*) [Field K] (i j : Fin 4) :
    ex21GenX K i j = if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0 := rfl

/-- Second $4 \times 4$ strictly upper-triangular matrix generator $y = E_{0,2} - E_{1,3}$ over a
field $K$. -/
@[expose]
def ex21GenY (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 3 then -1 else 0

/-- Unfolding equation for `ex21GenY`. -/
theorem ex21GenY_def (K : Type*) [Field K] :
    ex21GenY K =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 3 then -1 else 0 := rfl

/-- Matrix entry formula for `ex21GenY`. -/
@[simp, grind =] theorem ex21GenY_apply (K : Type*) [Field K] (i j : Fin 4) :
    ex21GenY K i j = if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 3 then -1 else 0 := rfl

/-- The associative non-unital subalgebra of $M_4(K)$ generated by `ex21GenX K` and
`ex21GenY K`. -/
@[expose]
def ex21Subalgebra (K : Type*) [Field K] : NonUnitalSubalgebra K (Matrix (Fin 4) (Fin 4) K) :=
  NonUnitalAlgebra.adjoin K {ex21GenX K, ex21GenY K}

/-- Unfolding equation for `ex21Subalgebra`. -/
theorem ex21Subalgebra_def (K : Type*) [Field K] :
    ex21Subalgebra K = NonUnitalAlgebra.adjoin K {ex21GenX K, ex21GenY K} := rfl

/-- The first generator `ex21GenX K` belongs to `ex21Subalgebra K`. -/
@[simp] theorem ex21GenX_mem_ex21Subalgebra (K : Type*) [Field K] :
    ex21GenX K ∈ ex21Subalgebra K :=
  NonUnitalAlgebra.subset_adjoin K (s := {ex21GenX K, ex21GenY K}) (Set.mem_insert _ _)

/-- The second generator `ex21GenY K` belongs to `ex21Subalgebra K`. -/
@[simp] theorem ex21GenY_mem_ex21Subalgebra (K : Type*) [Field K] :
    ex21GenY K ∈ ex21Subalgebra K :=
  NonUnitalAlgebra.subset_adjoin K (s := {ex21GenX K, ex21GenY K})
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private lemma ex21_linComb_mul {K : Type*} [Field K] (a₁ b₁ c₁ a₂ b₂ c₂ : K) :
    (a₁ • ex21GenX K + b₁ • ex21GenY K + c₁ • (ex21GenX K * ex21GenY K)) *
        (a₂ • ex21GenX K + b₂ • ex21GenY K + c₂ • (ex21GenX K * ex21GenY K)) =
      (a₁ * b₂ - b₁ * a₂) • (ex21GenX K * ex21GenY K) := by
  ext i j
  (fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]); ring

/-- Every matrix $w \in \mathrm{ex21Subalgebra}\ K$ is a $K$-linear combination
$a x + b y + c x y$ of `ex21GenX K`, `ex21GenY K`, and `ex21GenX K * ex21GenY K`. -/
theorem mem_ex21Subalgebra_iff {K : Type*} [Field K] {w : Matrix (Fin 4) (Fin 4) K} :
    w ∈ ex21Subalgebra K ↔
      ∃ a b c : K, w = a • ex21GenX K + b • ex21GenY K + c • (ex21GenX K * ex21GenY K) := by
  refine ⟨fun hw ↦ ?_, fun ⟨a, b, c, hw⟩ ↦ ?_⟩
  · let S : NonUnitalSubalgebra K (Matrix (Fin 4) (Fin 4) K) :=
      { carrier := {m | ∃ a b c : K,
          m = a • ex21GenX K + b • ex21GenY K + c • (ex21GenX K * ex21GenY K)}
        zero_mem' := ⟨0, 0, 0, by simp⟩
        add_mem' := fun ⟨a₁, b₁, c₁, h₁⟩ ⟨a₂, b₂, c₂, h₂⟩ ↦
          ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by rw [h₁, h₂, add_smul, add_smul, add_smul]; abel⟩
        smul_mem' := fun r _ ⟨a, b, c, h⟩ ↦
          ⟨r * a, r * b, r * c, by rw [h, smul_add, smul_add, mul_smul, mul_smul, mul_smul]⟩
        mul_mem' := fun ⟨a₁, b₁, c₁, h₁⟩ ⟨a₂, b₂, c₂, h₂⟩ ↦
          ⟨0, 0, a₁ * b₂ - b₁ * a₂, by rw [h₁, h₂, ex21_linComb_mul]; simp⟩ }
    have hle : ex21Subalgebra K ≤ S := by
      rw [ex21Subalgebra_def]; refine NonUnitalAlgebra.adjoin_le ?_
      rintro m (rfl | rfl)
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
    exact hle hw
  · rw [hw]
    exact add_mem (add_mem (SMulMemClass.smul_mem a (ex21GenX_mem_ex21Subalgebra K))
      (SMulMemClass.smul_mem b (ex21GenY_mem_ex21Subalgebra K)))
      (SMulMemClass.smul_mem c
        (mul_mem (ex21GenX_mem_ex21Subalgebra K) (ex21GenY_mem_ex21Subalgebra K)))

/-- Over every field $K$ (including characteristic $2$), every element $X$ of `ex21Subalgebra K`
satisfies $X \cdot X = 0$. -/
theorem mul_self_eq_zero_ex21Subalgebra {K : Type*} [Field K] (X : ex21Subalgebra K) :
    X * X = 0 := by
  obtain ⟨a, b, c, hX⟩ := mem_ex21Subalgebra_iff.mp X.2
  apply Subtype.ext
  change (X : Matrix (Fin 4) (Fin 4) K) * (X : Matrix (Fin 4) (Fin 4) K) = 0
  rw [hX, ex21_linComb_mul, mul_comm b a, sub_self, zero_smul]

/-- Over every field $K$, `ex21Subalgebra K` is nilpotent of index $3$. -/
theorem isNilpotentOfIndex_three_ex21Subalgebra (K : Type*) [Field K] :
    IsNilpotentOfIndex 3 (ex21Subalgebra K) := by
  rw [isNilpotentOfIndex_three_iff]; intro X Y Z
  obtain ⟨a₁, b₁, c₁, hX⟩ := mem_ex21Subalgebra_iff.mp X.2
  obtain ⟨a₂, b₂, c₂, hY⟩ := mem_ex21Subalgebra_iff.mp Y.2
  obtain ⟨a₃, b₃, c₃, hZ⟩ := mem_ex21Subalgebra_iff.mp Z.2
  apply Subtype.ext
  change (X : Matrix (Fin 4) (Fin 4) K) *
    ((Y : Matrix (Fin 4) (Fin 4) K) * (Z : Matrix (Fin 4) (Fin 4) K)) = 0
  have hYZ : (Y : Matrix (Fin 4) (Fin 4) K) * (Z : Matrix (Fin 4) (Fin 4) K) =
      (0 : K) • ex21GenX K + (0 : K) • ex21GenY K +
        (a₂ * b₃ - b₂ * a₃) • (ex21GenX K * ex21GenY K) := by
    rw [hY, hZ, ex21_linComb_mul]; simp
  rw [hYZ, hX, ex21_linComb_mul]; simp

/-- Over every field $K$, `ex21Subalgebra K` is not nilpotent of index $2$, since the product of
its two generators is nonzero. -/
theorem not_isNilpotentOfIndex_two_ex21Subalgebra (K : Type*) [Field K] :
    ¬ IsNilpotentOfIndex 2 (ex21Subalgebra K) := by
  rw [isNilpotentOfIndex_two_iff]; intro h
  have hxy := congrArg Subtype.val
    (h ⟨ex21GenX K, ex21GenX_mem_ex21Subalgebra K⟩ ⟨ex21GenY K, ex21GenY_mem_ex21Subalgebra K⟩)
  have h03 := congrFun (congrFun hxy 0) 3
  simp [Matrix.mul_apply] at h03

/-- The $K$-basis $(x, y, x y)$ of `ex21Subalgebra K` indexed by `Fin 3`. -/
noncomputable def ex21Basis (K : Type*) [Field K] :
    Module.Basis (Fin 3) K (ex21Subalgebra K) :=
  let v : Fin 3 → ex21Subalgebra K :=
    ![⟨ex21GenX K, ex21GenX_mem_ex21Subalgebra K⟩,
      ⟨ex21GenY K, ex21GenY_mem_ex21Subalgebra K⟩,
      ⟨ex21GenX K * ex21GenY K,
        mul_mem (ex21GenX_mem_ex21Subalgebra K) (ex21GenY_mem_ex21Subalgebra K)⟩]
  Module.Basis.mk (v := v)
    (by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hmat : ∑ k : Fin 3, g k • ((v k : ex21Subalgebra K) : Matrix (Fin 4) (Fin 4) K) = 0 := by
        simpa using congrArg Subtype.val hg
      rw [Fin.sum_univ_three] at hmat
      fin_cases i
      · simpa [v, Matrix.mul_apply] using congrFun (congrFun hmat 0) 1
      · simpa [v, Matrix.mul_apply] using congrFun (congrFun hmat 0) 2
      · have hneg : -(g 2) = 0 := by
          simpa [v, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun hmat 0) 3
        exact neg_eq_zero.mp hneg)
    (by
      rintro ⟨w, hw⟩ -
      obtain ⟨a, b, c, hEq⟩ := mem_ex21Subalgebra_iff.mp hw
      have hw_eq : (⟨w, hw⟩ : ex21Subalgebra K) = a • v 0 + b • v 1 + c • v 2 := Subtype.ext hEq
      rw [hw_eq]
      exact add_mem (add_mem
        (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ c (Submodule.subset_span ⟨2, rfl⟩)))

/-- The $2$-generator matrix subalgebra `ex21Subalgebra K` is finite-dimensional over $K$. -/
instance instFiniteEx21Subalgebra (K : Type*) [Field K] :
    Module.Finite K (ex21Subalgebra K) :=
  Module.Finite.of_basis (ex21Basis K)

/-- Over every field $K$, `ex21Subalgebra K` has vector-space dimension $3$. -/
@[simp] theorem finrank_ex21Subalgebra (K : Type*) [Field K] :
    Module.finrank K (ex21Subalgebra K) = 3 := by
  rw [Module.finrank_eq_card_basis (ex21Basis K), Fintype.card_fin]

/-! ### Non-unital algebras satisfying $X^2 = 0$ in characteristic $2$ -/

private def nonemptySubsetWords {A : Type*} [NonUnitalRing A] [DecidableEq A] :
    {m : ℕ} → (Fin m → A) → Finset A
  | 0, _ => ∅
  | _ + 1, x =>
      let R := nonemptySubsetWords (fun i ↦ x i.succ)
      insert (x 0) (R ∪ R.image (fun r ↦ x 0 * r))

private lemma card_nonemptySubsetWords_le {A : Type*} [NonUnitalRing A] [DecidableEq A] :
    ∀ {m : ℕ} (x : Fin m → A), (nonemptySubsetWords x).card ≤ 2 ^ m - 1
  | 0, _ => by simp [nonemptySubsetWords]
  | m + 1, x => by
      dsimp only [nonemptySubsetWords]
      set R := nonemptySubsetWords (fun i ↦ x i.succ)
      have hR : R.card ≤ 2 ^ m - 1 := card_nonemptySubsetWords_le (fun i ↦ x i.succ)
      have hunion : (R ∪ R.image fun r ↦ x 0 * r).card ≤ R.card + R.card :=
        (Finset.card_union_le R _).trans (Nat.add_le_add_left Finset.card_image_le R.card)
      have hins := Finset.card_insert_le (x 0) (R ∪ R.image fun r ↦ x 0 * r)
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have htwo : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega

private lemma mem_nonemptySubsetWords_self {A : Type*} [NonUnitalRing A] [DecidableEq A] :
    ∀ {m : ℕ} (x : Fin m → A) (i : Fin m), x i ∈ nonemptySubsetWords x
  | 0, _, i => i.elim0
  | _ + 1, x, i => by
      dsimp only [nonemptySubsetWords]
      refine Fin.cases (Finset.mem_insert_self (x 0) _) (fun j ↦ Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (mem_nonemptySubsetWords_self (fun k ↦ x k.succ) j))) i

private lemma mul_mem_span_nonemptySubsetWords {K A : Type*} [Field K] [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [DecidableEq A]
    (hcomm : ∀ a b : A, a * b = b * a) (hsq : ∀ a : A, a * a = 0) :
    ∀ {m : ℕ} (x : Fin m → A) (k : Fin m) {b : A},
      b ∈ nonemptySubsetWords x → x k * b ∈ Submodule.span K (nonemptySubsetWords x : Set A)
  | 0, _, k, _, _ => k.elim0
  | m + 1, x, k, b, hb => by
      dsimp only [nonemptySubsetWords] at hb ⊢
      set R := nonemptySubsetWords (fun i : Fin m ↦ x i.succ)
      set W : Finset A := insert (x 0) (R ∪ R.image fun r ↦ x 0 * r)
      have hR_sub : (R : Set A) ⊆ (W : Set A) := fun _ hu ↦
        Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)
      have hx0_spanR : ∀ {u : A}, u ∈ Submodule.span K (R : Set A) →
          x 0 * u ∈ Submodule.span K (W : Set A) := fun {u} hu ↦ by
        induction hu using Submodule.span_induction with
        | mem r hr => exact Submodule.subset_span (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)))
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
        | smul c _ _ h₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · rw [hsq (x 0)]; exact Submodule.zero_mem _
        · rcases Finset.mem_union.mp hb' with hr | himg
          · exact Submodule.subset_span (Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hr, rfl⟩)))
          · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp himg
            rw [← mul_assoc, hsq (x 0), zero_mul]; exact Submodule.zero_mem _
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · rw [hcomm (x j.succ) (x 0)]
          exact Submodule.subset_span (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨x j.succ,
              mem_nonemptySubsetWords_self (fun i ↦ x i.succ) j, rfl⟩)))
        · rcases Finset.mem_union.mp hb' with hr | himg
          · exact Submodule.span_mono hR_sub
              (mul_mem_span_nonemptySubsetWords hcomm hsq (fun i ↦ x i.succ) j hr)
          · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp himg
            rw [← mul_assoc, hcomm (x j.succ) (x 0), mul_assoc]
            exact hx0_spanR (mul_mem_span_nonemptySubsetWords hcomm hsq (fun i ↦ x i.succ) j hr)

private def IsLeftMultiple {A : Type*} [Mul A] (a w : A) : Prop :=
  w = a ∨ ∃ u : A, w = a * u

private lemma mul_eq_zero_of_isLeftMultiple {A : Type*} [NonUnitalRing A]
    (hcomm : ∀ a b : A, a * b = b * a) {a w₁ w₂ : A} (ha : a * a = 0)
    (h₁ : IsLeftMultiple a w₁) (h₂ : IsLeftMultiple a w₂) : w₁ * w₂ = 0 := by
  rcases h₁ with hw₁ | ⟨u₁, hw₁⟩ <;> rcases h₂ with hw₂ | ⟨u₂, hw₂⟩ <;> rw [hw₁, hw₂]
  · exact ha
  · rw [← mul_assoc, ha, zero_mul]
  · rw [hcomm (a * u₁) a, ← mul_assoc, ha, zero_mul]
  · calc (a * u₁) * (a * u₂)
      _ = a * (u₁ * (a * u₂)) := mul_assoc a u₁ (a * u₂)
      _ = a * ((a * u₂) * u₁) := by rw [hcomm u₁ (a * u₂)]
      _ = (a * a) * (u₂ * u₁) := by rw [mul_assoc a a (u₂ * u₁), mul_assoc a u₂ u₁]
      _ = 0 := by rw [ha, zero_mul]

private lemma mul_tupleProd_eq_zero_of_exists_mul_eq_zero {A : Type*} [NonUnitalRing A]
    (hcomm : ∀ a b : A, a * b = b * a) :
    ∀ {n : ℕ} (a : A) (u : Fin (n + 1) → A) (k : Fin (n + 1)),
      a * u k = 0 → a * NonUnitalSubring.tupleProd u = 0
  | 0, _, _, k, hk => by
      rw [show k = 0 from Fin.ext (by omega)] at hk; rwa [NonUnitalSubring.tupleProd_zero]
  | _ + 1, a, u, k, hk => by
      rw [NonUnitalSubring.tupleProd_succ]
      refine Fin.cases (fun hk0 ↦ by rw [← mul_assoc, hk0, zero_mul]) (fun j hkj ↦ ?_) k hk
      calc a * (u 0 * NonUnitalSubring.tupleProd fun i ↦ u i.succ)
        _ = u 0 * (a * NonUnitalSubring.tupleProd fun i ↦ u i.succ) := by
              rw [← mul_assoc, hcomm a (u 0), mul_assoc]
        _ = 0 := by
              rw [mul_tupleProd_eq_zero_of_exists_mul_eq_zero hcomm a (fun i ↦ u i.succ) j hkj,
                mul_zero]

private lemma tupleProd_eq_zero_of_lt_mul_eq_zero {A : Type*} [NonUnitalRing A]
    (hcomm : ∀ a b : A, a * b = b * a) :
    ∀ {n : ℕ} (g : Fin (n + 1) → A) {i j : Fin (n + 1)},
      i < j → g i * g j = 0 → NonUnitalSubring.tupleProd g = 0
  | 0, _, i, j, hij, _ => absurd hij (by omega)
  | _ + 1, g, i, j, hij, hmul => by
      rw [NonUnitalSubring.tupleProd_succ]
      by_cases hi : i = 0
      · subst hi; obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt hij)
        exact mul_tupleProd_eq_zero_of_exists_mul_eq_zero hcomm (g 0) (fun r ↦ g r.succ) j' hmul
      · obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi
        obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (lt_trans (Fin.succ_pos i') hij))
        rw [tupleProd_eq_zero_of_lt_mul_eq_zero hcomm (fun r ↦ g r.succ)
          (Fin.succ_lt_succ_iff.mp hij) hmul, mul_zero]

private lemma update_comp_succ {α : Type*} {n : ℕ} (f : Fin (n + 2) → α) (j : Fin (n + 1))
    (u : α) : (fun i : Fin (n + 1) ↦ Function.update f j.succ u i.succ) =
      Function.update (fun i ↦ f i.succ) j u := by
  ext i; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma tupleProd_update_zero {A : Type*} [NonUnitalRing A] :
    ∀ {n : ℕ} (f : Fin (n + 1) → A) (idx : Fin (n + 1)),
      NonUnitalSubring.tupleProd (Function.update f idx 0) = 0
  | 0, f, idx => by
      rw [show idx = 0 from Fin.ext (by omega), NonUnitalSubring.tupleProd_zero,
        Function.update_self]
  | _ + 1, f, idx => by
      rw [NonUnitalSubring.tupleProd_succ]
      refine Fin.cases (by rw [Function.update_self, zero_mul]) (fun j ↦ ?_) idx
      rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, update_comp_succ,
        tupleProd_update_zero (fun i ↦ f i.succ) j, mul_zero]

private lemma tupleProd_update_add {A : Type*} [NonUnitalRing A] :
    ∀ {n : ℕ} (f : Fin (n + 1) → A) (idx : Fin (n + 1)) (a b : A),
      NonUnitalSubring.tupleProd (Function.update f idx (a + b)) =
        NonUnitalSubring.tupleProd (Function.update f idx a) +
          NonUnitalSubring.tupleProd (Function.update f idx b)
  | 0, f, idx, a, b => by
      rw [show idx = 0 from Fin.ext (by omega)]; simp [NonUnitalSubring.tupleProd_zero]
  | n + 1, f, idx, a, b => by
      rw [NonUnitalSubring.tupleProd_succ, NonUnitalSubring.tupleProd_succ,
        NonUnitalSubring.tupleProd_succ]
      refine Fin.cases ?_ (fun j ↦ ?_) idx
      · have htail : ∀ u : A, (fun i : Fin (n + 1) ↦ Function.update f 0 u i.succ) =
            fun i ↦ f i.succ := fun u ↦ funext fun i ↦
              Function.update_of_ne (Fin.succ_ne_zero i) u f
        rw [Function.update_self, Function.update_self, Function.update_self,
          htail (a + b), htail a, htail b, add_mul]
      · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm,
          Function.update_of_ne (Fin.succ_ne_zero j).symm,
          Function.update_of_ne (Fin.succ_ne_zero j).symm,
          update_comp_succ, update_comp_succ, update_comp_succ,
          tupleProd_update_add (fun i ↦ f i.succ) j a b, mul_add]

private lemma tupleProd_update_smul {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] :
    ∀ {n : ℕ} (f : Fin (n + 1) → A) (idx : Fin (n + 1)) (c : K) (a : A),
      NonUnitalSubring.tupleProd (Function.update f idx (c • a)) =
        c • NonUnitalSubring.tupleProd (Function.update f idx a)
  | 0, f, idx, c, a => by
      rw [show idx = 0 from Fin.ext (by omega)]; simp [NonUnitalSubring.tupleProd_zero]
  | n + 1, f, idx, c, a => by
      rw [NonUnitalSubring.tupleProd_succ, NonUnitalSubring.tupleProd_succ]
      refine Fin.cases ?_ (fun j ↦ ?_) idx
      · have htail : ∀ u : A, (fun i : Fin (n + 1) ↦ Function.update f 0 u i.succ) =
            fun i ↦ f i.succ := fun u ↦ funext fun i ↦
              Function.update_of_ne (Fin.succ_ne_zero i) u f
        rw [Function.update_self, Function.update_self, htail (c • a), htail a, smul_mul_assoc]
      · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm,
          Function.update_of_ne (Fin.succ_ne_zero j).symm, update_comp_succ, update_comp_succ,
          tupleProd_update_smul (fun i ↦ f i.succ) j c a, mul_smul_comm]

private lemma tupleProd_eq_zero_of_span_eq_top {K A : Type*} [Field K] [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {n : ℕ} {S : Set A}
    (hspan : Submodule.span K S = ⊤)
    (hS : ∀ g : Fin (n + 1) → A, (∀ i, g i ∈ S) → NonUnitalSubring.tupleProd g = 0)
    (f : Fin (n + 1) → A) : NonUnitalSubring.tupleProd f = 0 := by
  have hstep : ∀ (r : ℕ) (g : Fin (n + 1) → A),
      (∀ i : Fin (n + 1), r ≤ i.1 → g i ∈ S) → NonUnitalSubring.tupleProd g = 0 := by
    intro r; induction r with
    | zero => exact fun g hg ↦ hS g fun i ↦ hg i (Nat.zero_le i.1)
    | succ r ihr =>
      intro g hg; by_cases hr : r < n + 1
      · let idx : Fin (n + 1) := ⟨r, hr⟩
        have hmem : g idx ∈ Submodule.span K S := by rw [hspan]; exact Submodule.mem_top
        have hlin : ∀ a ∈ Submodule.span K S,
            NonUnitalSubring.tupleProd (Function.update g idx a) = 0 := fun a ha ↦ by
          induction ha using Submodule.span_induction with
          | mem s hs =>
            refine ihr (Function.update g idx s) fun i hi ↦ ?_
            by_cases h_eq : i = idx
            · subst h_eq; simpa using hs
            · rw [Function.update_of_ne h_eq]
              exact hg i (Nat.succ_le_of_lt (lt_of_le_of_ne hi fun hv ↦ h_eq (Fin.ext hv.symm)))
          | zero => exact tupleProd_update_zero g idx
          | add _ _ _ _ hu hv => rw [tupleProd_update_add, hu, hv, add_zero]
          | smul _ _ _ hu => rw [tupleProd_update_smul, hu, smul_zero]
        simpa [Function.update_eq_self] using hlin (g idx) hmem
      · exact ihr g fun i hi ↦ absurd (lt_of_le_of_lt hi i.2) hr
  exact hstep (n + 1) f fun i hi ↦ absurd i.2 (not_lt_of_ge hi)

/-- Over a field $K$ of characteristic $2$, an associative non-unital $K$-algebra $A$ generated
by $m$ elements $x_1, \dots, x_m$ and satisfying $X \cdot X = 0$ for every $X \in A$ is
commutative, nilpotent of index $m + 1$, finite-dimensional over $K$, and satisfies
$\dim_K(A) \le 2^m - 1$. -/
theorem mul_comm_and_isNilpotentOfIndex_succ_and_finrank_le_of_char_two_mul_self_eq_zero
    {K A : Type*} [Field K] [NonUnitalRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A] (hchar : ringChar K = 2) {m : ℕ} (x : Fin m → A)
    (hgen : NonUnitalAlgebra.adjoin K (Set.range x) = ⊤) (hsq : ∀ X : A, X * X = 0) :
    (∀ a b : A, a * b = b * a) ∧ IsNilpotentOfIndex (m + 1) A ∧
      Module.Finite K A ∧ Module.finrank K A ≤ 2 ^ m - 1 := by
  classical
  have htwo_zero : (2 : K) = 0 := by
    have h := ringChar.Nat.cast_ringChar (R := K); rw [hchar, Nat.cast_two] at h; exact h
  have hneg_self : ∀ z : A, -z = z := fun z ↦
    (eq_neg_of_add_eq_zero_left (by rw [← two_smul K z, htwo_zero, zero_smul])).symm
  have hcomm : ∀ a b : A, a * b = b * a := fun a b ↦
    (mul_anticomm_of_mul_self_eq_zero hsq a b).trans (hneg_self (b * a))
  have hadj_span : Submodule.span K (Subsemigroup.closure (Set.range x) : Set A) = ⊤ := by
    have htop : (⊤ : NonUnitalSubalgebra K A).toSubmodule = ⊤ := rfl
    rw [← NonUnitalAlgebra.adjoin_eq_span, hgen, htop]
  have hmult_mem : ∀ {w : A}, w ∈ Subsemigroup.closure (Set.range x) →
      ∃ k : Fin m, IsLeftMultiple (x k) w := fun {w} hw ↦ by
    induction hw using Subsemigroup.closure_induction with
    | mem _ hu => obtain ⟨k, rfl⟩ := hu; exact ⟨k, Or.inl rfl⟩
    | mul _ v _ _ ihu _ =>
      obtain ⟨k, rfl | ⟨z, rfl⟩⟩ := ihu
      · exact ⟨k, Or.inr ⟨v, rfl⟩⟩
      · exact ⟨k, Or.inr ⟨z * v, mul_assoc (x k) z v⟩⟩
  have hnil : IsNilpotentOfIndex (m + 1) A := by
    rw [isNilpotentOfIndex_succ_iff_tupleProd]
    refine tupleProd_eq_zero_of_span_eq_top hadj_span fun g hg ↦ ?_
    choose idx hidx using fun i ↦ hmult_mem (hg i)
    obtain ⟨i, j, hij_ne, hidx_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt idx (by simp : Fintype.card (Fin m) < _)
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · exact tupleProd_eq_zero_of_lt_mul_eq_zero hcomm g hij
        (mul_eq_zero_of_isLeftMultiple hcomm (hsq (x (idx i))) (hidx i) (hidx_eq ▸ hidx j))
    · exact tupleProd_eq_zero_of_lt_mul_eq_zero hcomm g hji
        (mul_eq_zero_of_isLeftMultiple hcomm (hsq (x (idx j))) (hidx j) (hidx_eq.symm ▸ hidx i))
  let W : Finset A := nonemptySubsetWords x
  have hspan_top : Submodule.span K (W : Set A) = ⊤ :=
    span_eq_top_of_range_and_mul_mem x hgen W (mem_nonemptySubsetWords_self x) fun k _ hb ↦
      mul_mem_span_nonemptySubsetWords hcomm hsq x k hb
  refine ⟨hcomm, hnil, Module.finite_def.mpr ⟨W, hspan_top⟩, ?_⟩
  rw [← finrank_top, ← hspan_top]
  exact (finrank_span_finset_le_card W).trans (card_nonemptySubsetWords_le x)

/-- Over $\mathbb{F}_2$, the $2$-generator matrix subalgebra `ex21Subalgebra (ZMod 2)` witnesses
exact sharpness of both the nilpotency-index bound $m + 1 = 3$ and the dimension bound
$2^m - 1 = 3$ in characteristic $2$. -/
theorem ex21Subalgebra_zmod_two_sharpness :
    ringChar (ZMod 2) = 2 ∧
      (∃ g : Fin 2 → ex21Subalgebra (ZMod 2),
        NonUnitalAlgebra.adjoin (ZMod 2) (Set.range g) = ⊤) ∧
      (∀ X : ex21Subalgebra (ZMod 2), X * X = 0) ∧
      IsNilpotentOfIndex 3 (ex21Subalgebra (ZMod 2)) ∧
      ¬ IsNilpotentOfIndex 2 (ex21Subalgebra (ZMod 2)) ∧
      Module.Finite (ZMod 2) (ex21Subalgebra (ZMod 2)) ∧
      Module.finrank (ZMod 2) (ex21Subalgebra (ZMod 2)) = 2 ^ 2 - 1 := by
  refine ⟨ZMod.ringChar_zmod_n 2, ?_, mul_self_eq_zero_ex21Subalgebra,
    isNilpotentOfIndex_three_ex21Subalgebra (ZMod 2),
    not_isNilpotentOfIndex_two_ex21Subalgebra (ZMod 2), inferInstance, ?_⟩
  · let g : Fin 2 → ex21Subalgebra (ZMod 2) :=
      ![⟨ex21GenX (ZMod 2), ex21GenX_mem_ex21Subalgebra (ZMod 2)⟩,
        ⟨ex21GenY (ZMod 2), ex21GenY_mem_ex21Subalgebra (ZMod 2)⟩]
    refine ⟨g, top_unique fun w _ ↦ ?_⟩
    obtain ⟨a, b, c, hw⟩ := mem_ex21Subalgebra_iff.mp w.2
    have hg0 : g 0 ∈ NonUnitalAlgebra.adjoin (ZMod 2) (Set.range g) :=
      NonUnitalAlgebra.subset_adjoin (ZMod 2) (s := Set.range g) ⟨0, rfl⟩
    have hg1 : g 1 ∈ NonUnitalAlgebra.adjoin (ZMod 2) (Set.range g) :=
      NonUnitalAlgebra.subset_adjoin (ZMod 2) (s := Set.range g) ⟨1, rfl⟩
    rw [show w = a • g 0 + b • g 1 + c • (g 0 * g 1) from Subtype.ext hw]
    exact add_mem (add_mem (SMulMemClass.smul_mem a hg0) (SMulMemClass.smul_mem b hg1))
      (SMulMemClass.smul_mem c (mul_mem hg0 hg1))
  · rw [finrank_ex21Subalgebra]; rfl

/-! ### Unital algebras whose generating semigroup satisfies $X^2 = 1$ -/

private def unitalSubsetWords {A : Type*} [Ring A] [DecidableEq A] :
    {m : ℕ} → (Fin m → A) → Finset A
  | 0, _ => {1}
  | _ + 1, x =>
      let R := unitalSubsetWords (fun i ↦ x i.succ)
      R ∪ R.image (fun r ↦ x 0 * r)

private lemma one_mem_unitalSubsetWords {A : Type*} [Ring A] [DecidableEq A] :
    ∀ {m : ℕ} (x : Fin m → A), (1 : A) ∈ unitalSubsetWords x
  | 0, _ => Finset.mem_singleton_self 1
  | _ + 1, x => Finset.mem_union_left _ (one_mem_unitalSubsetWords (fun i ↦ x i.succ))

private lemma card_unitalSubsetWords_le {A : Type*} [Ring A] [DecidableEq A] :
    ∀ {m : ℕ} (x : Fin m → A), (unitalSubsetWords x).card ≤ 2 ^ m
  | 0, _ => by simp [unitalSubsetWords]
  | m + 1, x => by
      dsimp only [unitalSubsetWords]
      set R := unitalSubsetWords (fun i ↦ x i.succ)
      have hR : R.card ≤ 2 ^ m := card_unitalSubsetWords_le (fun i ↦ x i.succ)
      have hunion : (R ∪ R.image fun r ↦ x 0 * r).card ≤ R.card + R.card :=
        (Finset.card_union_le R _).trans (Nat.add_le_add_left Finset.card_image_le R.card)
      have htwo : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega

private lemma mul_mem_unitalSubsetWords {A : Type*} [Ring A] [DecidableEq A] :
    ∀ {m : ℕ} (x : Fin m → A), (∀ i j, x i * x j = x j * x i) → (∀ i, x i * x i = 1) →
      ∀ (k : Fin m) {w : A}, w ∈ unitalSubsetWords x → x k * w ∈ unitalSubsetWords x
  | 0, _, _, _, k, _, _ => k.elim0
  | m + 1, x, hcomm, hsq_one, k, w, hw => by
      dsimp only [unitalSubsetWords] at hw ⊢
      set R := unitalSubsetWords (fun i : Fin m ↦ x i.succ)
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · rcases Finset.mem_union.mp hw with hr | himg
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hr, rfl⟩)
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp himg
          rw [← mul_assoc, hsq_one 0, one_mul]; exact Finset.mem_union_left _ hr
      · rcases Finset.mem_union.mp hw with hr | himg
        · exact Finset.mem_union_left _
            (mul_mem_unitalSubsetWords (fun i : Fin m ↦ x i.succ)
              (fun i₁ i₂ ↦ hcomm i₁.succ i₂.succ) (fun i₁ ↦ hsq_one i₁.succ) j hr)
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp himg
          rw [← mul_assoc, hcomm j.succ 0, mul_assoc]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x j.succ * r,
            mul_mem_unitalSubsetWords (fun i : Fin m ↦ x i.succ)
              (fun i₁ i₂ ↦ hcomm i₁.succ i₂.succ) (fun i₁ ↦ hsq_one i₁.succ) j hr, rfl⟩)

/-- Over an arbitrary field $K$, if a unital associative $K$-algebra $A$ is generated by $m$
elements $x_1, \dots, x_m$ such that every element $X$ of the multiplicative semigroup generated
by $\{x_1, \dots, x_m\}$ satisfies $X^2 = 1$, then $A$ is commutative, finite-dimensional over
$K$, and satisfies $\dim_K(A) \le 2^m$. -/
theorem mul_comm_and_finrank_le_two_pow_of_semigroup_sq_eq_one {K A : Type*} [Field K] [Ring A]
    [Algebra K A] {m : ℕ} (x : Fin m → A) (hgen : Algebra.adjoin K (Set.range x) = ⊤)
    (hsq : ∀ X ∈ Subsemigroup.closure (Set.range x), X ^ 2 = 1) :
    (∀ a b : A, a * b = b * a) ∧ Module.Finite K A ∧ Module.finrank K A ≤ 2 ^ m := by
  classical
  have hx_mem : ∀ i : Fin m, x i ∈ Subsemigroup.closure (Set.range x) := fun i ↦
    Subsemigroup.subset_closure ⟨i, rfl⟩
  have hx_sq : ∀ i : Fin m, x i * x i = 1 := fun i ↦ by simpa [sq] using hsq (x i) (hx_mem i)
  have hgen_comm : ∀ i j : Fin m, x i * x j = x j * x i := fun i j ↦ by
    have hij_sq : (x i * x j) * (x i * x j) = 1 := by
      simpa [sq] using hsq (x i * x j) (mul_mem (hx_mem i) (hx_mem j))
    symm
    calc x j * x i = 1 * (x j * x i) * 1 := by rw [one_mul, mul_one]
      _ = (x i * x i) * (x j * x i) * (x j * x j) := by rw [hx_sq i, hx_sq j]
      _ = x i * ((x i * x j) * (x i * x j)) * x j := by simp only [mul_assoc]
      _ = x i * 1 * x j := by rw [hij_sq]
      _ = x i * x j := by rw [mul_one]
  have hcomm_gen_right : ∀ (i : Fin m) (b : A), Commute (x i) b := fun i b ↦ by
    have hb : b ∈ Algebra.adjoin K (Set.range x) := by rw [hgen]; exact Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem _ hu => obtain ⟨j, rfl⟩ := hu; exact hgen_comm i j
    | algebraMap r => exact (Algebra.commutes r (x i)).symm
    | add _ _ _ _ hu hv => exact hu.add_right hv
    | mul _ _ _ _ hu hv => exact hu.mul_right hv
  have hcomm : ∀ a b : A, a * b = b * a := fun a b ↦ by
    have ha : a ∈ Algebra.adjoin K (Set.range x) := by rw [hgen]; exact Algebra.mem_top
    change Commute a b
    induction ha using Algebra.adjoin_induction with
    | mem _ hu => obtain ⟨i, rfl⟩ := hu; exact hcomm_gen_right i b
    | algebraMap r => exact Algebra.commutes r b
    | add _ _ _ _ hu hv => exact hu.add_left hv
    | mul _ _ _ _ hu hv => exact hu.mul_left hv
  let W : Finset A := unitalSubsetWords x
  let M : Submodule K A := Submodule.span K (W : Set A)
  have hleft_closure : ∀ {w : A}, w ∈ Submonoid.closure (Set.range x) →
      ∀ {u : A}, u ∈ W → w * u ∈ W := fun {w} hw ↦ by
    induction hw using Submonoid.closure_induction with
    | mem _ hz =>
      obtain ⟨k, rfl⟩ := hz
      exact fun hu ↦ mul_mem_unitalSubsetWords x hgen_comm hx_sq k hu
    | one => intro u hu; rwa [one_mul]
    | mul _ _ _ _ ih₁ ih₂ => intro u hu; rw [mul_assoc]; exact ih₁ (ih₂ hu)
  have hspan_top : M = ⊤ := by
    refine top_unique ?_
    have hadj : (Algebra.adjoin K (Set.range x)).toSubmodule = ⊤ := by
      rw [hgen, Algebra.top_toSubmodule]
    rw [← hadj, Algebra.adjoin_eq_span]
    refine Submodule.span_le.mpr fun w hw ↦ ?_
    have hw1 : w * 1 ∈ W := hleft_closure hw (one_mem_unitalSubsetWords x)
    rw [mul_one] at hw1; exact Submodule.subset_span hw1
  refine ⟨hcomm, Module.finite_def.mpr ⟨W, hspan_top⟩, ?_⟩
  rw [← finrank_top, ← hspan_top]
  exact (finrank_span_finset_le_card W).trans (card_unitalSubsetWords_le x)

/-! ### Universal group-algebra realization and quotient counterexample for $X^2 = 1$ -/

/-- The $i$-th standard basis generator of the group algebra $K[(\mathbb{Z}/2\mathbb{Z})^m]$,
corresponding to the $i$-th coordinate basis vector in $(\mathbb{Z}/2\mathbb{Z})^m$. -/
@[expose]
noncomputable def sqEqOneUnivGen (K : Type*) [Field K] (m : ℕ) (i : Fin m) :
    MonoidAlgebra K (Multiplicative (Fin m → ZMod 2)) :=
  MonoidAlgebra.of K (Multiplicative (Fin m → ZMod 2)) (Multiplicative.ofAdd (Pi.single i 1))

/-- Unfolding equation for `sqEqOneUnivGen`. -/
theorem sqEqOneUnivGen_def (K : Type*) [Field K] (m : ℕ) (i : Fin m) :
    sqEqOneUnivGen K m i =
      MonoidAlgebra.of K (Multiplicative (Fin m → ZMod 2))
        (Multiplicative.ofAdd (Pi.single i 1)) := rfl

/-- The coordinate generators `sqEqOneUnivGen K m` generate the full group algebra
$K[(\mathbb{Z}/2\mathbb{Z})^m]$ as a unital $K$-algebra. -/
theorem adjoin_sqEqOneUnivGen_eq_top (K : Type*) [Field K] (m : ℕ) :
    Algebra.adjoin K (Set.range (sqEqOneUnivGen K m)) = ⊤ := by
  refine Algebra.eq_top_iff.mpr fun f ↦ ?_
  induction f using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add _ _ hf₁ hf₂ => exact add_mem hf₁ hf₂
  | single g c =>
    have hsmul : MonoidAlgebra.single g c =
        c • MonoidAlgebra.of K (Multiplicative (Fin m → ZMod 2)) g := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one]
    rw [hsmul]
    refine Subalgebra.smul_mem _ ?_ c
    let v : Fin m → ZMod 2 := Multiplicative.toAdd g
    have hv : v = ∑ i : Fin m, Pi.single i (v i) := by ext j; simp [Pi.single_apply]
    have hg_eq : g = Multiplicative.ofAdd v := rfl
    rw [hg_eq, hv, ofAdd_sum, map_prod]
    refine prod_mem fun i _ ↦ ?_
    have hlt : (v i).val < 2 := ZMod.val_lt (v i)
    rcases (by omega : (v i).val = 0 ∨ (v i).val = 1) with h0 | h1
    · have hv0 : v i = 0 := by rw [← ZMod.natCast_zmod_val (v i), h0, Nat.cast_zero]
      rw [hv0, Pi.single_zero, ofAdd_zero, map_one]; exact one_mem _
    · have hv1 : v i = 1 := by rw [← ZMod.natCast_zmod_val (v i), h1, Nat.cast_one]
      rw [hv1]; exact Algebra.subset_adjoin ⟨i, rfl⟩

/-- Every element $X$ of the multiplicative semigroup generated by `sqEqOneUnivGen K m` in
$K[(\mathbb{Z}/2\mathbb{Z})^m]$ satisfies $X^2 = 1$. -/
theorem sq_eq_one_of_mem_closure_sqEqOneUnivGen {K : Type*} [Field K] {m : ℕ}
    {X : MonoidAlgebra K (Multiplicative (Fin m → ZMod 2))}
    (hX : X ∈ Subsemigroup.closure (Set.range (sqEqOneUnivGen K m))) : X ^ 2 = 1 := by
  let G := Multiplicative (Fin m → ZMod 2)
  have hle : Subsemigroup.closure (Set.range (sqEqOneUnivGen K m)) ≤
      (MonoidHom.mrange (MonoidAlgebra.of K G)).toSubsemigroup := by
    refine Subsemigroup.closure_le.mpr ?_
    rintro _ ⟨i, rfl⟩; exact ⟨Multiplicative.ofAdd (Pi.single i 1), rfl⟩
  obtain ⟨g, rfl⟩ := hle hX
  rw [← map_pow]
  have hg2 : g ^ 2 = 1 := by
    rw [sq, ← ofAdd_toAdd g, ← ofAdd_add]
    have hadd : Multiplicative.toAdd g + Multiplicative.toAdd g = 0 := by
      ext i
      calc Multiplicative.toAdd g i + Multiplicative.toAdd g i
        _ = 2 * Multiplicative.toAdd g i := (two_mul _).symm
        _ = 0 * Multiplicative.toAdd g i := by rw [show (2 : ZMod 2) = 0 from rfl]
        _ = 0 := zero_mul _
    rw [hadd, ofAdd_zero]
  rw [hg2, map_one]

/-- The universal group algebra $K[(\mathbb{Z}/2\mathbb{Z})^m]$ is finite-dimensional over $K$. -/
local instance instFiniteMonoidAlgebraZModTwoPow (K : Type*) [Field K] (m : ℕ) :
    Module.Finite K (MonoidAlgebra K (Multiplicative (Fin m → ZMod 2))) :=
  Module.Finite.of_basis (MonoidAlgebra.basis (Multiplicative (Fin m → ZMod 2)) K)

/-- Over every field $K$ and every $m \in \mathbb{N}$, the universal group algebra
$K[(\mathbb{Z}/2\mathbb{Z})^m]$ has exact dimension $2^m$. -/
theorem finrank_monoidAlgebra_zmod_two_pow (K : Type*) [Field K] (m : ℕ) :
    Module.finrank K (MonoidAlgebra K (Multiplicative (Fin m → ZMod 2))) = 2 ^ m := by
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (Fin m → ZMod 2)) K)]; simp

/-- Two distinct non-scalar generators $x_1 = (1, -1)$ and $x_2 = (-1, 1)$ in the commutative
unital $\mathbb{Q}$-algebra $\mathbb{Q} \times \mathbb{Q}$. -/
@[expose]
def sqEqOneCounterexampleGen : Fin 2 → ℚ × ℚ := ![(1, -1), (-1, 1)]

/-- Unfolding equation for `sqEqOneCounterexampleGen`. -/
theorem sqEqOneCounterexampleGen_def : sqEqOneCounterexampleGen = ![(1, -1), (-1, 1)] := rfl

/-- Evaluation of `sqEqOneCounterexampleGen` at $0$. -/
@[simp] theorem sqEqOneCounterexampleGen_zero : sqEqOneCounterexampleGen 0 = (1, -1) := rfl

/-- Evaluation of `sqEqOneCounterexampleGen` at $1$. -/
@[simp] theorem sqEqOneCounterexampleGen_one : sqEqOneCounterexampleGen 1 = (-1, 1) := rfl

/-- In $\mathbb{Q} \times \mathbb{Q}$, the two generators `sqEqOneCounterexampleGen` are distinct
and non-scalar, generate $\mathbb{Q} \times \mathbb{Q}$ both as a non-unital and as a unital
$\mathbb{Q}$-algebra, and generate a multiplicative semigroup in which every element satisfies
$X^2 = 1$, while $\dim_{\mathbb{Q}}(\mathbb{Q} \times \mathbb{Q}) = 2 \neq 2^2$. -/
theorem sqEqOneCounterexample_disproof :
    Function.Injective sqEqOneCounterexampleGen ∧
      (∀ i, sqEqOneCounterexampleGen i ∉ Set.range (algebraMap ℚ (ℚ × ℚ))) ∧
      NonUnitalAlgebra.adjoin ℚ (Set.range sqEqOneCounterexampleGen) = ⊤ ∧
      Algebra.adjoin ℚ (Set.range sqEqOneCounterexampleGen) = ⊤ ∧
      (∀ X ∈ Subsemigroup.closure (Set.range sqEqOneCounterexampleGen), X ^ 2 = 1) ∧
      Module.finrank ℚ (ℚ × ℚ) = 2 ∧
      Module.finrank ℚ (ℚ × ℚ) ≠ 2 ^ 2 := by
  have hinj : Function.Injective sqEqOneCounterexampleGen := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · have h1 := congrArg Prod.fst hij; norm_num [sqEqOneCounterexampleGen] at h1
    · have h1 := congrArg Prod.fst hij; norm_num [sqEqOneCounterexampleGen] at h1
    · rfl
  have hnonscalar : ∀ i, sqEqOneCounterexampleGen i ∉ Set.range (algebraMap ℚ (ℚ × ℚ)) := by
    rintro i ⟨q, hq⟩
    have h12 : (sqEqOneCounterexampleGen i).1 = (sqEqOneCounterexampleGen i).2 :=
      (congrArg Prod.fst hq).symm.trans (congrArg Prod.snd hq)
    fin_cases i <;> norm_num [sqEqOneCounterexampleGen] at h12
  have hadj_nonunital :
      NonUnitalAlgebra.adjoin ℚ (Set.range sqEqOneCounterexampleGen) = ⊤ := by
    refine top_unique fun ⟨a, b⟩ _ ↦ ?_
    have h0 : sqEqOneCounterexampleGen 0 ∈
        NonUnitalAlgebra.adjoin ℚ (Set.range sqEqOneCounterexampleGen) :=
      NonUnitalAlgebra.subset_adjoin ℚ (s := Set.range sqEqOneCounterexampleGen) ⟨0, rfl⟩
    have hone : ((1 : ℚ), (1 : ℚ)) ∈
        NonUnitalAlgebra.adjoin ℚ (Set.range sqEqOneCounterexampleGen) := by
      simpa using mul_mem h0 h0
    have hdecomp : (a, b) =
        ((a + b) / 2) • ((1 : ℚ), (1 : ℚ)) + ((a - b) / 2) • sqEqOneCounterexampleGen 0 := by
      ext <;> simp <;> ring
    rw [hdecomp]
    exact add_mem (SMulMemClass.smul_mem ((a + b) / 2) hone)
      (SMulMemClass.smul_mem ((a - b) / 2) h0)
  have hadj_unital : Algebra.adjoin ℚ (Set.range sqEqOneCounterexampleGen) = ⊤ := by
    rw [← Subalgebra.toNonUnitalSubalgebra_inj]; refine top_unique ?_
    change ⊤ ≤ (Algebra.adjoin ℚ (Set.range sqEqOneCounterexampleGen)).toNonUnitalSubalgebra
    rw [← hadj_nonunital]
    exact NonUnitalAlgebra.adjoin_le_algebra_adjoin ℚ (Set.range sqEqOneCounterexampleGen)
  have hsq : ∀ X ∈ Subsemigroup.closure (Set.range sqEqOneCounterexampleGen), X ^ 2 = 1 := by
    intro X hX; induction hX using Subsemigroup.closure_induction with
    | mem _ hu => obtain ⟨i, rfl⟩ := hu; fin_cases i <;> ext <;> norm_num
    | mul _ _ _ _ ihu ihv => rw [mul_pow, ihu, ihv, mul_one]
  have hrank : Module.finrank ℚ (ℚ × ℚ) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  exact ⟨hinj, hnonscalar, hadj_nonunital, hadj_unital, hsq, hrank, by rw [hrank]; norm_num⟩

/-! ### Explicit $4 \times 4$ permutation-matrix realization for $X^2 = 1$ on $2$ generators -/

/-- First $4 \times 4$ permutation matrix generator $x = E_{0,1} + E_{1,0} + E_{2,3} + E_{3,2}$
over a field $K$. -/
@[expose]
def ex22GenX (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

/-- Unfolding equation for `ex22GenX`. -/
theorem ex22GenX_def (K : Type*) [Field K] :
    ex22GenX K = Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0 :=
  rfl

/-- Matrix entry formula for `ex22GenX`. -/
@[simp, grind =] theorem ex22GenX_apply (K : Type*) [Field K] (i j : Fin 4) :
    ex22GenX K i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0 :=
  rfl

/-- Second $4 \times 4$ permutation matrix generator $y = E_{0,2} + E_{1,3} + E_{2,0} + E_{3,1}$
over a field $K$. -/
@[expose]
def ex22GenY (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0

/-- Unfolding equation for `ex22GenY`. -/
theorem ex22GenY_def (K : Type*) [Field K] :
    ex22GenY K = Matrix.of fun i j ↦
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0 :=
  rfl

/-- Matrix entry formula for `ex22GenY`. -/
@[simp, grind =] theorem ex22GenY_apply (K : Type*) [Field K] (i j : Fin 4) :
    ex22GenY K i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0 :=
  rfl

/-- The unital $K$-subalgebra of $M_4(K)$ generated by `ex22GenX K` and `ex22GenY K`. -/
@[expose]
def ex22Subalgebra (K : Type*) [Field K] : Subalgebra K (Matrix (Fin 4) (Fin 4) K) :=
  Algebra.adjoin K {ex22GenX K, ex22GenY K}

/-- Unfolding equation for `ex22Subalgebra`. -/
theorem ex22Subalgebra_def (K : Type*) [Field K] :
    ex22Subalgebra K = Algebra.adjoin K {ex22GenX K, ex22GenY K} := rfl

/-- The first permutation-matrix generator `ex22GenX K` belongs to `ex22Subalgebra K`. -/
@[simp] theorem ex22GenX_mem_ex22Subalgebra (K : Type*) [Field K] :
    ex22GenX K ∈ ex22Subalgebra K :=
  Algebra.subset_adjoin (R := K) (s := {ex22GenX K, ex22GenY K}) (Set.mem_insert _ _)

/-- The second permutation-matrix generator `ex22GenY K` belongs to `ex22Subalgebra K`. -/
@[simp] theorem ex22GenY_mem_ex22Subalgebra (K : Type*) [Field K] :
    ex22GenY K ∈ ex22Subalgebra K :=
  Algebra.subset_adjoin (R := K) (s := {ex22GenX K, ex22GenY K})
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private lemma ex22GenX_mul_self (K : Type*) [Field K] : ex22GenX K * ex22GenX K = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma ex22GenY_mul_self (K : Type*) [Field K] : ex22GenY K * ex22GenY K = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma ex22GenY_mul_ex22GenX (K : Type*) [Field K] :
    ex22GenY K * ex22GenX K = ex22GenX K * ex22GenY K := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Explicit bilinear multiplication law on $K$-linear combinations of $(1, x, y, x y)$ in
$M_4(K)$ for $x = \mathrm{ex22GenX}\ K$ and $y = \mathrm{ex22GenY}\ K$. -/
theorem ex22_mul_expansion {K : Type*} [Field K] (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : K) :
    (a₁ • (1 : Matrix (Fin 4) (Fin 4) K) + a₂ • ex22GenX K + a₃ • ex22GenY K +
        a₄ • (ex22GenX K * ex22GenY K)) *
      (b₁ • (1 : Matrix (Fin 4) (Fin 4) K) + b₂ • ex22GenX K + b₃ • ex22GenY K +
        b₄ • (ex22GenX K * ex22GenY K)) =
      (a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄) • (1 : Matrix (Fin 4) (Fin 4) K) +
        (a₁ * b₂ + a₂ * b₁ + a₃ * b₄ + a₄ * b₃) • ex22GenX K +
        (a₁ * b₃ + a₂ * b₄ + a₃ * b₁ + a₄ * b₂) • ex22GenY K +
        (a₁ * b₄ + a₂ * b₃ + a₃ * b₂ + a₄ * b₁) • (ex22GenX K * ex22GenY K) := by
  ext i j
  (fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]); all_goals ring

/-- Every element $X$ of the multiplicative semigroup generated by `ex22GenX K` and `ex22GenY K`
satisfies $X^2 = 1$. -/
theorem sq_eq_one_of_mem_closure_ex22 {K : Type*} [Field K] {X : Matrix (Fin 4) (Fin 4) K}
    (hX : X ∈ Subsemigroup.closure ({ex22GenX K, ex22GenY K} : Set (Matrix (Fin 4) (Fin 4) K))) :
    X ^ 2 = 1 := by
  let S₀ : Set (Matrix (Fin 4) (Fin 4) K) := {ex22GenX K, ex22GenY K}
  have hx : ex22GenX K ^ 2 = 1 := by rw [sq, ex22GenX_mul_self]
  have hy : ex22GenY K ^ 2 = 1 := by rw [sq, ex22GenY_mul_self]
  have hcomm_sub : ∀ Y ∈ Subsemigroup.closure S₀,
      Commute (ex22GenX K) Y ∧ Commute (ex22GenY K) Y := fun Y hY ↦ by
    induction hY using Subsemigroup.closure_induction with
    | mem _ hu =>
      rcases hu with rfl | rfl
      · exact ⟨Commute.refl _, ex22GenY_mul_ex22GenX K⟩
      · exact ⟨(ex22GenY_mul_ex22GenX K).symm, Commute.refl _⟩
    | mul _ _ _ _ ihu ihv => exact ⟨ihu.1.mul_right ihv.1, ihu.2.mul_right ihv.2⟩
  have hcomm_all : ∀ u ∈ Subsemigroup.closure S₀, ∀ v ∈ Subsemigroup.closure S₀, Commute u v := by
    intro u hu v hv; induction hu using Subsemigroup.closure_induction with
    | mem _ hz =>
      rcases hz with rfl | rfl
      · exact (hcomm_sub v hv).1
      · exact (hcomm_sub v hv).2
    | mul _ _ _ _ ih₁ ih₂ => exact ih₁.mul_left ih₂
  induction hX using Subsemigroup.closure_induction with
  | mem _ hu => rcases hu with rfl | rfl <;> assumption
  | mul u v hu hv ihu ihv => rw [(hcomm_all u hu v hv).mul_pow, ihu, ihv, mul_one]

/-- The unital matrix subalgebra `ex22Subalgebra K` coincides as a non-unital subalgebra with the
non-unital subalgebra generated by `ex22GenX K` and `ex22GenY K`, because
`ex22GenX K * ex22GenX K = 1`. -/
theorem toNonUnitalSubalgebra_ex22Subalgebra (K : Type*) [Field K] :
    (ex22Subalgebra K).toNonUnitalSubalgebra =
      NonUnitalAlgebra.adjoin K {ex22GenX K, ex22GenY K} := by
  refine le_antisymm ?_
    (by rw [ex22Subalgebra_def]; exact NonUnitalAlgebra.adjoin_le_algebra_adjoin K _)
  let N := NonUnitalAlgebra.adjoin K ({ex22GenX K, ex22GenY K} : Set (Matrix (Fin 4) (Fin 4) K))
  have hxN : ex22GenX K ∈ N :=
    NonUnitalAlgebra.subset_adjoin K (s := {ex22GenX K, ex22GenY K}) (Set.mem_insert _ _)
  have hyN : ex22GenY K ∈ N :=
    NonUnitalAlgebra.subset_adjoin K (s := {ex22GenX K, ex22GenY K})
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h1N : (1 : Matrix (Fin 4) (Fin 4) K) ∈ N := by
    rw [← ex22GenX_mul_self K]; exact mul_mem hxN hxN
  have hle : ex22Subalgebra K ≤ N.toSubalgebra h1N := by
    rw [ex22Subalgebra_def]; refine Algebra.adjoin_le ?_
    rintro m (rfl | rfl) <;> assumption
  exact fun _ hm ↦ hle hm

/-- Every matrix $w \in \mathrm{ex22Subalgebra}\ K$ can be written as
$a_1 \cdot 1 + a_2 x + a_3 y + a_4 x y$ for scalars $a_1, a_2, a_3, a_4 \in K$. -/
theorem mem_ex22Subalgebra_iff {K : Type*} [Field K] {w : Matrix (Fin 4) (Fin 4) K} :
    w ∈ ex22Subalgebra K ↔
      ∃ a₁ a₂ a₃ a₄ : K,
        w = a₁ • (1 : Matrix (Fin 4) (Fin 4) K) + a₂ • ex22GenX K + a₃ • ex22GenY K +
          a₄ • (ex22GenX K * ex22GenY K) := by
  refine ⟨fun hw ↦ ?_, fun ⟨a₁, a₂, a₃, a₄, hw⟩ ↦ ?_⟩
  · let S : Subalgebra K (Matrix (Fin 4) (Fin 4) K) :=
      { carrier := {m | ∃ a₁ a₂ a₃ a₄ : K,
          m = a₁ • (1 : Matrix (Fin 4) (Fin 4) K) + a₂ • ex22GenX K + a₃ • ex22GenY K +
            a₄ • (ex22GenX K * ex22GenY K)}
        algebraMap_mem' := fun r ↦ ⟨r, 0, 0, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
        add_mem' := fun ⟨a₁, a₂, a₃, a₄, h₁⟩ ⟨b₁, b₂, b₃, b₄, h₂⟩ ↦
          ⟨a₁ + b₁, a₂ + b₂, a₃ + b₃, a₄ + b₄, by
            rw [h₁, h₂, add_smul, add_smul, add_smul, add_smul]; abel⟩
        mul_mem' := fun ⟨a₁, a₂, a₃, a₄, h₁⟩ ⟨b₁, b₂, b₃, b₄, h₂⟩ ↦
          ⟨a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄,
           a₁ * b₂ + a₂ * b₁ + a₃ * b₄ + a₄ * b₃,
           a₁ * b₃ + a₂ * b₄ + a₃ * b₁ + a₄ * b₂,
           a₁ * b₄ + a₂ * b₃ + a₃ * b₂ + a₄ * b₁,
           by rw [h₁, h₂, ex22_mul_expansion]⟩ }
    have hle : ex22Subalgebra K ≤ S := by
      rw [ex22Subalgebra_def]; refine Algebra.adjoin_le ?_
      rintro m (rfl | rfl)
      · exact ⟨0, 1, 0, 0, by simp⟩
      · exact ⟨0, 0, 1, 0, by simp⟩
    exact hle hw
  · rw [hw]
    exact add_mem (add_mem (add_mem
      (Subalgebra.smul_mem _ (one_mem _) a₁)
      (Subalgebra.smul_mem _ (ex22GenX_mem_ex22Subalgebra K) a₂))
      (Subalgebra.smul_mem _ (ex22GenY_mem_ex22Subalgebra K) a₃))
      (Subalgebra.smul_mem _
        (mul_mem (ex22GenX_mem_ex22Subalgebra K) (ex22GenY_mem_ex22Subalgebra K)) a₄)

/-- The $K$-basis $(1, x, y, x y)$ of `ex22Subalgebra K` indexed by `Fin 4`. -/
noncomputable def ex22Basis (K : Type*) [Field K] :
    Module.Basis (Fin 4) K (ex22Subalgebra K) :=
  let v : Fin 4 → ex22Subalgebra K :=
    ![1, ⟨ex22GenX K, ex22GenX_mem_ex22Subalgebra K⟩,
      ⟨ex22GenY K, ex22GenY_mem_ex22Subalgebra K⟩,
      ⟨ex22GenX K * ex22GenY K,
        mul_mem (ex22GenX_mem_ex22Subalgebra K) (ex22GenY_mem_ex22Subalgebra K)⟩]
  Module.Basis.mk (v := v)
    (by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hmat : ∑ k : Fin 4, g k • ((v k : ex22Subalgebra K) : Matrix (Fin 4) (Fin 4) K) = 0 := by
        simpa using congrArg Subtype.val hg
      rw [Fin.sum_univ_four] at hmat
      fin_cases i
      · simpa [v, Matrix.mul_apply] using congrFun (congrFun hmat 0) 0
      · simpa [v, Matrix.mul_apply] using congrFun (congrFun hmat 0) 1
      · simpa [v, Matrix.mul_apply] using congrFun (congrFun hmat 0) 2
      · simpa [v, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun hmat 0) 3)
    (by
      rintro ⟨w, hw⟩ -
      obtain ⟨a₁, a₂, a₃, a₄, hEq⟩ := mem_ex22Subalgebra_iff.mp hw
      have hw_eq : (⟨w, hw⟩ : ex22Subalgebra K) =
          a₁ • v 0 + a₂ • v 1 + a₃ • v 2 + a₄ • v 3 := Subtype.ext hEq
      rw [hw_eq]
      exact add_mem (add_mem (add_mem
        (Submodule.smul_mem _ a₁ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ a₂ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ a₃ (Submodule.subset_span ⟨2, rfl⟩)))
        (Submodule.smul_mem _ a₄ (Submodule.subset_span ⟨3, rfl⟩)))

/-- The $2$-generator permutation-matrix subalgebra `ex22Subalgebra K` is finite-dimensional over
$K$. -/
instance instFiniteEx22Subalgebra (K : Type*) [Field K] :
    Module.Finite K (ex22Subalgebra K) :=
  Module.Finite.of_basis (ex22Basis K)

/-- Over every field $K$, `ex22Subalgebra K` has vector-space dimension $4$. -/
@[simp] theorem finrank_ex22Subalgebra (K : Type*) [Field K] :
    Module.finrank K (ex22Subalgebra K) = 4 := by
  rw [Module.finrank_eq_card_basis (ex22Basis K), Fintype.card_fin]

end Papers.arxiv_2512_06125
