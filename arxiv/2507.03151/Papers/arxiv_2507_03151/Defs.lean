module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil S. Mande, Swagato Sanyal, Viktor
   Zamaraev, "Complexity of learning matchings and half graphs via edge queries",
   arXiv:2507.03151 (v2), https://arxiv.org/abs/2507.03151. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.AdaptiveLasVegas
public import PaperLib.Computability.QuantumQuery.PartialBitQuery
public import PaperLib.Computability.QueryComplexity.ClassicalAdversary
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Graph Families for Learning Matchings and Half Graphs

This module formalizes the foundational definitions, canonical graph and matrix bridges, and query
complexity models from Sections 1.1 and 2 (`\label{sec:prelims}`) of Mande, Sanyal, and Zamaraev
(`arXiv:2507.03151v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_03151.hammingWeight`, `Papers.arxiv_2507_03151.bitXor`: bitstring Hamming
  weight $|x|$ and entrywise XOR $x \oplus y$.
- `Papers.arxiv_2507_03151.detComplexity`, `Papers.arxiv_2507_03151.randComplexity`,
  `Papers.arxiv_2507_03151.quantumComplexity`: worst-case deterministic $\mathsf{D}(f)$,
  bounded-error randomized $\mathsf{R}(f)$, and bounded-error quantum $\mathsf{Q}(f)$ partial
  query complexities, together with hierarchy, Markov truncation, invariance, and subset bounds.
- `Papers.arxiv_2507_03151.BipartiteAdj`, `Papers.arxiv_2507_03151.bipartiteMatrixEquiv`,
  `Papers.arxiv_2507_03151.toZeroOneMatrix`, `Papers.arxiv_2507_03151.toBipartiteGraph`:
  bipartite edge-query oracles and canonical bridges to matrices and `SimpleGraph`.
- `Papers.arxiv_2507_03151.matchingFamily`, `Papers.arxiv_2507_03151.colPermHalfGraphFamily`,
  `Papers.arxiv_2507_03151.halfGraphFamily`: target families $\mathcal{M}_n$, $\mathcal{C}_n$,
  and $\mathcal{H}_n$, bridged to `Matrix.IsPermutationMatrix` and `SimpleGraph` regularity and
  isomorphism.
- `Papers.arxiv_2507_03151.detGraphComplexity`, `Papers.arxiv_2507_03151.randGraphComplexity`,
  `Papers.arxiv_2507_03151.quantumGraphComplexity`: hidden-graph learning query complexities
  $\mathsf{D}(\mathcal{G}_n)$, $\mathsf{R}(\mathcal{G}_n)$, and $\mathsf{Q}(\mathcal{G}_n)$.

## Source correspondence

Anchored to `main-journal.tex` (`arXiv:2507.03151v2`):

- Section 1.1 (lines 200–208): `identAdj`, `lowerTriAdj`, `modelHalfGraphAdj`, `matchingFamily`,
  `mem_matchingFamily_iff_isPermutationMatrix`, `mem_matchingFamily_iff_degree_eq_one`,
  `colPermHalfGraphFamily`, `halfGraphFamily`, `mem_halfGraphFamily_iff_iso_lowerTriAdj`,
  `mem_halfGraphFamily_iff_iso_modelHalfGraph`.
- Section 2 (`\label{sec:prelims}`, `\label{subsec:prelims-query-complexity}`, lines 308–374):
  `hammingWeight`, `bitXor`, `detComplexity`, `randComplexity`, `quantumComplexity`,
  `randComplexity_le_of_expected`, `quantumComplexity_le_of_expected`, `detGraphComplexity`,
  `randGraphComplexity`, `quantumGraphComplexity`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2507_03151

/-! ### Bitstrings, Hamming Weight, and Bitwise XOR -/

/-- Hamming weight $|x| = |\{i \in [n] \mid x_i = \mathrm{true}\}|$ of an $n$-bit string. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i ↦ x i = true)).card

theorem hammingWeight_def {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (Finset.univ.filter (fun i ↦ x i = true)).card := by rfl

@[simp, grind =]
theorem hammingWeight_zero (n : ℕ) : hammingWeight (fun _ : Fin n ↦ false) = 0 := by
  simp [hammingWeight]

@[simp, grind =]
theorem hammingWeight_eq_zero_iff {n : ℕ} {x : Fin n → Bool} :
    hammingWeight x = 0 ↔ x = fun _ ↦ false := by
  simp only [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, Bool.not_eq_true]
  exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩

/-- Positivity of `hammingWeight x` is equivalent to `x` not being the all-`false` string. -/
theorem hammingWeight_pos_iff {n : ℕ} {x : Fin n → Bool} :
    0 < hammingWeight x ↔ x ≠ fun _ ↦ false :=
  Nat.pos_iff_ne_zero.trans (not_congr hammingWeight_eq_zero_iff)

/-- The Hamming weight of an $n$-bit string is at most $n$. -/
theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Permuting coordinates preserves Hamming weight. -/
theorem hammingWeight_comp_perm {n : ℕ} (x : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    hammingWeight (x ∘ σ) = hammingWeight x := by
  rw [hammingWeight, hammingWeight]
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩)
  · simpa using hi
  · simpa using hj

/-- Entrywise XOR $x \oplus y$ of two $n$-bit strings. -/
def bitXor {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ xor (x i) (y i)

theorem bitXor_def {n : ℕ} (x y : Fin n → Bool) :
    bitXor x y = fun i ↦ xor (x i) (y i) := by rfl

@[simp, grind =]
theorem bitXor_apply {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    bitXor x y i = xor (x i) (y i) := by rfl

@[simp, grind =]
theorem bitXor_self {n : ℕ} (x : Fin n → Bool) : bitXor x x = fun _ ↦ false := by
  ext i; simp [bitXor]

/-- Entrywise XOR is commutative. -/
theorem bitXor_comm {n : ℕ} (x y : Fin n → Bool) : bitXor x y = bitXor y x := by
  ext i; dsimp [bitXor]; cases x i <;> cases y i <;> rfl

/-- The Hamming weight of `bitXor x y` is positive iff `x ≠ y`. -/
theorem hammingWeight_bitXor_pos_iff {n : ℕ} {x y : Fin n → Bool} :
    0 < hammingWeight (bitXor x y) ↔ x ≠ y := by
  rw [hammingWeight_pos_iff]
  refine not_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ bitXor_self x⟩
  have hi : xor (x i) (y i) = false := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp_all

/-! ### Partial-Function Query Complexities and Expected-Cost Bridges -/

/-- Worst-case deterministic decision-tree query complexity $\mathsf{D}(f)$ of a partial function
$f : S \to R$ on $S \subseteq (I \to \mathrm{Bool})$. -/
noncomputable def detComplexity {I R : Type*} (S : Set (I → Bool)) (f : S → R) : ℕ :=
  QueryComplexity.detPartialQueryComplexity S f

theorem detComplexity_def {I R : Type*} (S : Set (I → Bool)) (f : S → R) :
    detComplexity S f = QueryComplexity.detPartialQueryComplexity S f := by rfl

/-- Bounded-error ($1/3$) randomized decision-tree query complexity $\mathsf{R}(f)$ of a partial
function $f : S \to R$ on $S \subseteq (I \to \mathrm{Bool})$. -/
noncomputable def randComplexity {I R : Type*} (S : Set (I → Bool)) (f : S → R) : ℕ :=
  QueryComplexity.randPartialQueryComplexity (1 / 3) S f

theorem randComplexity_def {I R : Type*} (S : Set (I → Bool)) (f : S → R) :
    randComplexity S f = QueryComplexity.randPartialQueryComplexity (1 / 3) S f := by rfl

/-- Bounded-error ($1/3$) standard bit-oracle quantum query complexity $\mathsf{Q}(f)$ of a
partial function $f : S \to R$ on $S \subseteq (I \to \mathrm{Bool})$. -/
noncomputable def quantumComplexity {I R : Type*} (S : Set (I → Bool)) (f : S → R) : ℕ :=
  QuantumQuery.bitQueryComplexity (1 / 3) S f

theorem quantumComplexity_def {I R : Type*} (S : Set (I → Bool)) (f : S → R) :
    quantumComplexity S f = QuantumQuery.bitQueryComplexity (1 / 3) S f := by rfl

/-- Any deterministic decision tree computing $f$ across $S$ upper-bounds `detComplexity S f`. -/
theorem detComplexity_le_of_computes {I R : Type*} {S : Set (I → Bool)} {f : S → R}
    {T : QueryComplexity.DTree I Bool R} (hT : ∀ x : S, T.eval x.1 = f x) :
    detComplexity S f ≤ T.depth :=
  QueryComplexity.detPartialQueryComplexity_le_of_computes hT

/-- On a finite query domain and nonempty range, an optimal deterministic decision tree attains
`detComplexity S f`. -/
theorem exists_dtree_detComplexity {I R : Type*} [Finite I] [Nonempty R]
    (S : Set (I → Bool)) (f : S → R) :
    ∃ T : QueryComplexity.DTree I Bool R,
      (∀ x : S, T.eval x.1 = f x) ∧ T.depth = detComplexity S f :=
  QueryComplexity.exists_dtree_detPartialQueryComplexity S f

/-- Any randomized decision tree with worst-case error at most $1/3$ across $S$ upper-bounds
`randComplexity S f`. -/
theorem randComplexity_le_of_error {I R : Type*} {S : Set (I → Bool)} {f : S → R}
    {A_tree : QueryComplexity.RandDTree I Bool R}
    (herr : ∀ x : S,
      (A_tree.dist.toOuterMeasure {T : QueryComplexity.DTree I Bool R | T.eval x.1 ≠ f x}).toReal ≤
        1 / 3) :
    randComplexity S f ≤ A_tree.maxDepth :=
  QueryComplexity.randPartialQueryComplexity_le_of_error herr (by norm_num)

/-- Any bit-query quantum algorithm succeeding with probability at least $2/3$ across $S$
upper-bounds `quantumComplexity S f`. -/
theorem quantumComplexity_le_of_alg {I R : Type*} {S : Set (I → Bool)} {f : S → R}
    (A : QuantumQuery.QuantumAlgorithm I Bool R) (hbit : QuantumQuery.IsBitQuery A.query)
    (hprob : ∀ x : S, 2 / 3 ≤ A.prob x.1 {f x}) :
    quantumComplexity S f ≤ A.numQueries :=
  QuantumQuery.bitQueryComplexity_le_of_alg A hbit fun x ↦ by linarith [hprob x]

/-- Every ancilla-extended canonical bit oracle `extendQuery (stdBitQuery I) d` satisfies the
standard $1$-qubit bit-flip oracle predicate `QuantumQuery.IsBitQuery`. -/
theorem isBitQuery_extendQuery_stdBitQuery (I : Type*) [Fintype I] [Nonempty I] (d : ℕ) :
    QuantumQuery.IsBitQuery (QuantumQuery.extendQuery (QuantumQuery.stdBitQuery I) d) := by
  rw [QuantumQuery.isBitQuery_iff]
  refine ⟨by rw [QuantumQuery.extendQuery_m'', QuantumQuery.stdBitQuery_m''], fun b ↦ ?_⟩
  rw [QuantumQuery.extendQuery_β]
  exact QuantumQuery.val_stdBitQuery_β I b

/-- General partial quantum query complexity is bounded above by bit-query `quantumComplexity`. -/
theorem partialQueryComplexity_le_quantumComplexity {I R : Type*}
    [Finite I] [Nonempty I] [Nonempty R] (S : Set (I → Bool)) (f : S → R) :
    QuantumQuery.partialQueryComplexity (1 / 3) S f ≤ quantumComplexity S f :=
  QuantumQuery.partialQueryComplexity_le_bitQueryComplexity (by norm_num) S f

/-- Bounded-error randomized query complexity is at most deterministic query complexity. -/
theorem randComplexity_le_detComplexity {I R : Type*} [Finite I] [Nonempty R]
    (S : Set (I → Bool)) (f : S → R) :
    randComplexity S f ≤ detComplexity S f :=
  QueryComplexity.randPartialQueryComplexity_le_det (by norm_num) S f

/-- Bounded-error quantum query complexity is at most deterministic query complexity. -/
theorem quantumComplexity_le_detComplexity {I R : Type*} [Finite I] [Nonempty I] [Nonempty R]
    (S : Set (I → Bool)) (f : S → R) :
    quantumComplexity S f ≤ detComplexity S f := by
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨T, hT, hd⟩ := exists_dtree_detComplexity S f
  obtain ⟨d, A, hQ, hn, hp⟩ := QuantumQuery.QuantumAlgorithm.ofDTree T
  have hbit : QuantumQuery.IsBitQuery A.query := hQ ▸ isBitQuery_extendQuery_stdBitQuery I d
  refine (quantumComplexity_le_of_alg A hbit fun x ↦ ?_).trans (hn.trans_eq hd)
  rw [← hT x, hp x.1]
  norm_num

/-- Bounded-error quantum query complexity is at most bounded-error randomized query complexity. -/
theorem quantumComplexity_le_randComplexity {I R : Type*}
    [Finite I] [Nonempty I] [Finite R] [Nonempty R]
    (S : Set (I → Bool)) (f : S → R) :
    quantumComplexity S f ≤ randComplexity S f := by
  let _ : Fintype I := Fintype.ofFinite I
  have htot : ∀ x : I → Bool, ∃ r : R, QueryComplexity.partialRel S f x r := fun x ↦ by
    classical
    exact if hx : x ∈ S then ⟨f ⟨x, hx⟩, (QueryComplexity.partialRel_iff S f x _).mpr fun _ ↦ rfl⟩
      else ⟨Classical.arbitrary R,
        (QueryComplexity.partialRel_iff S f x _).mpr fun hx' ↦ False.elim (hx hx')⟩
  obtain ⟨d, A, hQ, hn, hp⟩ :=
    QuantumQuery.QuantumAlgorithm.ofRandDTree (ε := 1 / 3) (by norm_num)
      (QueryComplexity.partialRel S f) htot
  have hbit : QuantumQuery.IsBitQuery A.query := hQ ▸ isBitQuery_extendQuery_stdBitQuery I d
  rw [randComplexity_def, QueryComplexity.randPartialQueryComplexity_def]
  refine (quantumComplexity_le_of_alg A hbit fun x ↦ ?_).trans hn
  have hset : {r : R | QueryComplexity.partialRel S f x.1 r} = {f x} := by
    ext r; simp [x.2]
  linarith [hset ▸ hp x.1]

/-- Markov bridge from zero-error expected query cost $E$ of a `RandDTree` to worst-case
$(1/3)$-error randomized query complexity $\mathsf{R}(f) \le \lfloor 3 E \rfloor$. -/
theorem randComplexity_le_of_expected {I R : Type*} [Nonempty R]
    {S : Set (I → Bool)} {f : S → R} {A_tree : QueryComplexity.RandDTree I Bool R}
    {E : ℝ} (hE : 0 ≤ E)
    (hzero : ∀ x : S, ∀ T ∈ A_tree.dist.support, T.eval x.1 = f x)
    (hexp : ∀ x : S, A_tree.expectedCost x.1 ≤ E) :
    randComplexity S f ≤ ⌊3 * E⌋₊ :=
  QueryComplexity.randPartialQueryComplexity_one_third_le_of_zeroError_expected
    (Classical.arbitrary R) hE hzero hexp

/-- Markov bridge from zero-error expected query cost $E$ of an adaptive quantum algorithm to
worst-case $(1/3)$-error quantum query complexity $\mathsf{Q}(f) \le \lfloor 3 E \rfloor$. -/
theorem quantumComplexity_le_of_expected {I R : Type*} [Fintype I] [Nonempty I] [Nonempty R]
    {S : Set (I → Bool)} {f : S → R} (M : QuantumQuery.AdaptiveQuantumAlg I R)
    {E : ℝ} (hE : 0 ≤ E)
    (hprob : ∀ x : S, M.prob x.1 {f x} = 1)
    (hexp : ∀ x : S, M.expectedQueries x.1 ≤ E) :
    quantumComplexity S f ≤ ⌊3 * E⌋₊ := by
  obtain ⟨d, A, hQ, hn, hp⟩ := QuantumQuery.AdaptiveQuantumAlg.toBoundedSingleAlg
    (Classical.arbitrary R) M S f hE (ε := 1 / 3) (by norm_num) hprob hexp
  have hbit : QuantumQuery.IsBitQuery A.query := hQ ▸ isBitQuery_extendQuery_stdBitQuery I d
  refine (quantumComplexity_le_of_alg A hbit fun x ↦ by linarith [hp x]).trans ?_
  exact hn.trans_eq (by congr 1; ring)

/-- Reindexing invariance of `detComplexity` under equivalences on query indices and outputs. -/
theorem detComplexity_congr {I₁ I₂ R₁ R₂ : Type*}
    (eI : I₁ ≃ I₂) (eR : R₁ ≃ R₂)
    (S₁ : Set (I₁ → Bool)) (S₂ : Set (I₂ → Bool))
    (hS : ∀ y : I₂ → Bool, y ∈ S₂ ↔ (y ∘ eI) ∈ S₁)
    (f₁ : S₁ → R₁) (f₂ : S₂ → R₂)
    (hf : ∀ (y : I₂ → Bool) (hy : y ∈ S₂), f₂ ⟨y, hy⟩ = eR (f₁ ⟨y ∘ eI, (hS y).mp hy⟩)) :
    detComplexity S₁ f₁ = detComplexity S₂ f₂ :=
  QueryComplexity.detPartialQueryComplexity_congr eI eR (fun y ↦ (hS y).symm)
    (fun y hy ↦ (hf y hy).symm)

/-- Reindexing invariance of `randComplexity` under equivalences on query indices and outputs. -/
theorem randComplexity_congr {I₁ I₂ R₁ R₂ : Type*}
    (eI : I₁ ≃ I₂) (eR : R₁ ≃ R₂)
    (S₁ : Set (I₁ → Bool)) (S₂ : Set (I₂ → Bool))
    (hS : ∀ y : I₂ → Bool, y ∈ S₂ ↔ (y ∘ eI) ∈ S₁)
    (f₁ : S₁ → R₁) (f₂ : S₂ → R₂)
    (hf : ∀ (y : I₂ → Bool) (hy : y ∈ S₂), f₂ ⟨y, hy⟩ = eR (f₁ ⟨y ∘ eI, (hS y).mp hy⟩)) :
    randComplexity S₁ f₁ = randComplexity S₂ f₂ :=
  QueryComplexity.randPartialQueryComplexity_congr eI eR (1 / 3) (fun y ↦ (hS y).symm)
    (fun y hy ↦ (hf y hy).symm)

/-- Reindexing invariance of `quantumComplexity` under equivalences on query indices and outputs. -/
theorem quantumComplexity_congr {I₁ I₂ R₁ R₂ : Type*}
    (eI : I₁ ≃ I₂) (eR : R₁ ≃ R₂)
    (S₁ : Set (I₁ → Bool)) (S₂ : Set (I₂ → Bool))
    (hS : ∀ y : I₂ → Bool, y ∈ S₂ ↔ (y ∘ eI) ∈ S₁)
    (f₁ : S₁ → R₁) (f₂ : S₂ → R₂)
    (hf : ∀ (y : I₂ → Bool) (hy : y ∈ S₂), f₂ ⟨y, hy⟩ = eR (f₁ ⟨y ∘ eI, (hS y).mp hy⟩)) :
    quantumComplexity S₁ f₁ = quantumComplexity S₂ f₂ :=
  QuantumQuery.bitQueryComplexity_congr eI eR (1 / 3) S₁ S₂ hS f₁ f₂ hf

/-- Monotonicity of `detComplexity` under promise-set inclusion $S_1 \subseteq S_2$. -/
theorem detComplexity_mono_subset {I R : Type*} [Finite I] [Nonempty R]
    {S₁ S₂ : Set (I → Bool)} (hsub : S₁ ⊆ S₂) (f : S₂ → R) :
    detComplexity S₁ (fun x ↦ f ⟨x.1, hsub x.2⟩) ≤ detComplexity S₂ f :=
  QueryComplexity.detPartialQueryComplexity_mono_subset hsub f

/-- Monotonicity of `randComplexity` under promise-set inclusion $S_1 \subseteq S_2$. -/
theorem randComplexity_mono_subset {I R : Type*} [Finite I] [Nonempty R]
    {S₁ S₂ : Set (I → Bool)} (hsub : S₁ ⊆ S₂) (f : S₂ → R) :
    randComplexity S₁ (fun x ↦ f ⟨x.1, hsub x.2⟩) ≤ randComplexity S₂ f :=
  QueryComplexity.randPartialQueryComplexity_mono_subset (by norm_num) hsub f

/-- Monotonicity of `quantumComplexity` under promise-set inclusion $S_1 \subseteq S_2$. -/
theorem quantumComplexity_mono_subset {I R : Type*} [Finite I] [Nonempty I] [Nonempty R]
    {S₁ S₂ : Set (I → Bool)} (hsub : S₁ ⊆ S₂) (f : S₂ → R) :
    quantumComplexity S₁ (fun x ↦ f ⟨x.1, hsub x.2⟩) ≤ quantumComplexity S₂ f :=
  QuantumQuery.bitQueryComplexity_mono_subset (by norm_num) hsub f

/-- Deterministic query complexity into a nonempty subsingleton output type is zero. -/
theorem detComplexity_eq_zero_of_subsingleton {I R : Type*} [Nonempty R] [Subsingleton R]
    (S : Set (I → Bool)) (f : S → R) : detComplexity S f = 0 := by
  have hle := detComplexity_le_of_computes (S := S) (f := f)
    (T := QueryComplexity.DTree.leaf (Classical.arbitrary R))
    fun x ↦ Subsingleton.elim _ (f x)
  simpa using hle

/-- Randomized query complexity into a nonempty subsingleton output type is zero. -/
theorem randComplexity_eq_zero_of_subsingleton {I R : Type*} [Nonempty R] [Subsingleton R]
    (S : Set (I → Bool)) (f : S → R) : randComplexity S f = 0 := by
  rw [randComplexity_def, QueryComplexity.randPartialQueryComplexity_def]
  exact QueryComplexity.RandDTree.relQueryComplexity_eq_zero_of_const (by norm_num)
    (Classical.arbitrary R) fun x ↦
      (QueryComplexity.partialRel_iff S f x _).mpr fun _ ↦ Subsingleton.elim _ _

/-- Quantum query complexity into a nonempty subsingleton output type is zero. -/
theorem quantumComplexity_eq_zero_of_subsingleton {I R : Type*} [Nonempty R] [Subsingleton R]
    (S : Set (I → Bool)) (f : S → R) : quantumComplexity S f = 0 := by
  by_cases hI : Nonempty I
  · let r₀ : R := Classical.arbitrary R
    have hf : f = fun _ ↦ r₀ := funext fun x ↦ Subsingleton.elim (f x) r₀
    rw [quantumComplexity_def, hf]
    exact QuantumQuery.bitQueryComplexity_const (by norm_num) S r₀
  · rw [quantumComplexity_def, QuantumQuery.bitQueryComplexity_def]
    have hemp : {t : ℕ | ∃ A : QuantumQuery.QuantumAlgorithm I Bool R,
        QuantumQuery.IsBitQuery A.query ∧ (∀ x : S, 1 - 1 / 3 ≤ A.prob x.1 {f x}) ∧
        A.numQueries ≤ t} = ∅ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro A
      rcases A.query.hZ with ⟨z, hz⟩
      exact False.elim (hI ⟨A.query.τ ⟨z, hz⟩⟩)
    rw [hemp, Nat.sInf_empty]

/-! ### Bipartite Graphs, Adjacency Matrices, and Canonical Graph Families -/

/-- Edge-query oracle representation of a bipartite graph with ordered parts $[n]$ and $[n]$. -/
abbrev BipartiteAdj (n : ℕ) : Type := Fin n × Fin n → Bool

/-- Canonical equivalence between edge-query functions `BipartiteAdj n` and $n \times n$ boolean
matrices. -/
def bipartiteMatrixEquiv (n : ℕ) : BipartiteAdj n ≃ Matrix (Fin n) (Fin n) Bool where
  toFun M := Matrix.of fun i j ↦ M (i, j)
  invFun A p := A p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem bipartiteMatrixEquiv_def (n : ℕ) (M : BipartiteAdj n) :
    bipartiteMatrixEquiv n M = Matrix.of fun i j ↦ M (i, j) := by rfl

@[simp, grind =]
theorem bipartiteMatrixEquiv_apply (n : ℕ) (M : BipartiteAdj n) (i j : Fin n) :
    bipartiteMatrixEquiv n M i j = M (i, j) := by rfl

@[simp, grind =]
theorem bipartiteMatrixEquiv_symm_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool)
    (p : Fin n × Fin n) : (bipartiteMatrixEquiv n).symm A p = A p.1 p.2 := by rfl

/-- Associated $\{0, 1\}$-valued $n \times n$ natural-number adjacency matrix of `M`. -/
def toZeroOneMatrix {n : ℕ} (M : BipartiteAdj n) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if M (i, j) then 1 else 0

theorem toZeroOneMatrix_def {n : ℕ} (M : BipartiteAdj n) :
    toZeroOneMatrix M = Matrix.of fun i j ↦ if M (i, j) then 1 else 0 := by rfl

@[simp, grind =]
theorem toZeroOneMatrix_apply {n : ℕ} (M : BipartiteAdj n) (i j : Fin n) :
    toZeroOneMatrix M i j = if M (i, j) then 1 else 0 := by rfl

/-- Canonical bipartite `SimpleGraph` on `Fin n ⊕ Fin n` associated to a bipartite adjacency
oracle `M : BipartiteAdj n`, placing an edge between `Sum.inl i` and `Sum.inr j` iff
`M (i, j) = true`. -/
def toBipartiteGraph {n : ℕ} (M : BipartiteAdj n) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | .inl i, .inr j => M (i, j) = true
    | .inr j, .inl i => M (i, j) = true
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

@[simp, grind =]
theorem toBipartiteGraph_adj_inl_inr {n : ℕ} (M : BipartiteAdj n) (i j : Fin n) :
    (toBipartiteGraph M).Adj (.inl i) (.inr j) ↔ M (i, j) = true := by rfl

@[simp, grind =]
theorem toBipartiteGraph_adj_inr_inl {n : ℕ} (M : BipartiteAdj n) (j i : Fin n) :
    (toBipartiteGraph M).Adj (.inr j) (.inl i) ↔ M (i, j) = true := by rfl

@[simp]
theorem toBipartiteGraph_adj_inl_inl {n : ℕ} (M : BipartiteAdj n) (i₁ i₂ : Fin n) :
    ¬ (toBipartiteGraph M).Adj (.inl i₁) (.inl i₂) := by
  simp [toBipartiteGraph]

@[simp]
theorem toBipartiteGraph_adj_inr_inr {n : ℕ} (M : BipartiteAdj n) (j₁ j₂ : Fin n) :
    ¬ (toBipartiteGraph M).Adj (.inr j₁) (.inr j₂) := by
  simp [toBipartiteGraph]

/-- Decidability of adjacency in `toBipartiteGraph M`. -/
instance instDecidableRelToBipartiteGraphAdj {n : ℕ} (M : BipartiteAdj n) :
    DecidableRel (toBipartiteGraph M).Adj := fun u v ↦
  match u, v with
  | .inl i, .inr j => decidable_of_iff (M (i, j) = true) (toBipartiteGraph_adj_inl_inr M i j).symm
  | .inr j, .inl i => decidable_of_iff (M (i, j) = true) (toBipartiteGraph_adj_inr_inl M j i).symm
  | .inl i₁, .inl i₂ => isFalse (toBipartiteGraph_adj_inl_inl M i₁ i₂)
  | .inr j₁, .inr j₂ => isFalse (toBipartiteGraph_adj_inr_inr M j₁ j₂)

@[simp, grind =]
theorem degree_toBipartiteGraph_inl {n : ℕ} (M : BipartiteAdj n) (i : Fin n) :
    (toBipartiteGraph M).degree (.inl i) = hammingWeight (fun j ↦ M (i, j)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hammingWeight_def]
  have hset : (toBipartiteGraph M).neighborFinset (.inl i) =
      (Finset.univ.filter fun j : Fin n ↦ M (i, j) = true).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    rcases v with i' | j <;> simp [SimpleGraph.mem_neighborFinset]
  rw [hset, Finset.card_map]

@[simp, grind =]
theorem degree_toBipartiteGraph_inr {n : ℕ} (M : BipartiteAdj n) (j : Fin n) :
    (toBipartiteGraph M).degree (.inr j) = hammingWeight (fun i ↦ M (i, j)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hammingWeight_def]
  have hset : (toBipartiteGraph M).neighborFinset (.inr j) =
      (Finset.univ.filter fun i : Fin n ↦ M (i, j) = true).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v
    rcases v with i | j' <;> simp [SimpleGraph.mem_neighborFinset]
  rw [hset, Finset.card_map]

/-- Identity bipartite adjacency oracle $I_n$. -/
def identAdj (n : ℕ) : BipartiteAdj n :=
  fun p ↦ decide (p.1 = p.2)

theorem identAdj_def (n : ℕ) : identAdj n = fun p ↦ decide (p.1 = p.2) := by rfl

@[simp, grind =]
theorem identAdj_apply (n : ℕ) (p : Fin n × Fin n) :
    identAdj n p = decide (p.1 = p.2) := by rfl

/-- Lower-triangular bipartite adjacency oracle $L_n$, equal to `true` on and below the main
diagonal ($j \le i$). -/
def lowerTriAdj (n : ℕ) : BipartiteAdj n :=
  fun p ↦ decide (p.2 ≤ p.1)

theorem lowerTriAdj_def (n : ℕ) : lowerTriAdj n = fun p ↦ decide (p.2 ≤ p.1) := by rfl

@[simp, grind =]
theorem lowerTriAdj_apply (n : ℕ) (p : Fin n × Fin n) :
    lowerTriAdj n p = decide (p.2 ≤ p.1) := by rfl

/-- Model upper-triangular half-graph adjacency oracle $H_n$, equal to `true` iff $i \le j$. -/
def modelHalfGraphAdj (n : ℕ) : BipartiteAdj n :=
  fun p ↦ decide (p.1 ≤ p.2)

theorem modelHalfGraphAdj_def (n : ℕ) : modelHalfGraphAdj n = fun p ↦ decide (p.1 ≤ p.2) := by rfl

@[simp, grind =]
theorem modelHalfGraphAdj_apply (n : ℕ) (p : Fin n × Fin n) :
    modelHalfGraphAdj n p = decide (p.1 ≤ p.2) := by rfl

/-- Row $i$ of $L_n$ has Hamming weight $i + 1$. -/
theorem hammingWeight_row_lowerTriAdj {n : ℕ} (i : Fin n) :
    hammingWeight (fun j : Fin n ↦ lowerTriAdj n (i, j)) = i.val + 1 := by
  rw [hammingWeight_def]
  have hbij : (Finset.univ.filter fun j : Fin n ↦ lowerTriAdj n (i, j) = true).card =
      (Finset.range (i.val + 1)).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, lowerTriAdj_apply, decide_eq_true_eq,
        true_and, Fin.le_def] at hj
      exact Finset.mem_range.mpr (by omega)
    · have hlt : k < i.val + 1 := Finset.mem_range.mp hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, lowerTriAdj_apply, decide_eq_true_eq,
        true_and, Fin.le_def]
      omega
  rw [hbij, Finset.card_range]

/-- Column $j$ of $L_n$ has Hamming weight $n - j$. -/
theorem hammingWeight_col_lowerTriAdj {n : ℕ} (j : Fin n) :
    hammingWeight (fun i : Fin n ↦ lowerTriAdj n (i, j)) = n - j.val := by
  rw [hammingWeight_def]
  have hbij : (Finset.univ.filter fun i : Fin n ↦ lowerTriAdj n (i, j) = true).card =
      (Finset.range (n - j.val)).card := by
    refine Finset.card_bij (fun i _ ↦ i.val - j.val) (fun i hi ↦ ?_)
      (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, lowerTriAdj_apply, decide_eq_true_eq,
        true_and, Fin.le_def] at hi
      exact Finset.mem_range.mpr (by omega)
    · simp only [Finset.mem_filter, Finset.mem_univ, lowerTriAdj_apply, decide_eq_true_eq,
        true_and, Fin.le_def] at hi₁ hi₂
      exact Fin.ext (by omega)
    · have hlt : k < n - j.val := Finset.mem_range.mp hk
      refine ⟨⟨j.val + k, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, lowerTriAdj_apply, decide_eq_true_eq,
        true_and, Fin.le_def]
      omega
  rw [hbij, Finset.card_range]

/-- Bipartite adjacency oracle of the permutation matching $j = \pi(i)$. -/
def permMatrixAdj {n : ℕ} (π : Equiv.Perm (Fin n)) : BipartiteAdj n :=
  fun p ↦ decide (p.2 = π p.1)

theorem permMatrixAdj_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permMatrixAdj π = fun p ↦ decide (p.2 = π p.1) := by rfl

@[simp, grind =]
theorem permMatrixAdj_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    permMatrixAdj π p = decide (p.2 = π p.1) := by rfl

/-- Distinct permutations of `Fin n` induce distinct matching adjacency matrices. -/
theorem permMatrixAdj_injective (n : ℕ) : Function.Injective (permMatrixAdj (n := n)) := by
  intro π₁ π₂ h
  apply Equiv.ext
  intro i
  have hi : permMatrixAdj π₂ (i, π₁ i) = true := by
    rw [← h]; simp
  simpa using hi.symm

/-- Family $\mathcal{M}_n$ of matching matrices obtained from $I_n$ via row and column
permutations. -/
def matchingFamily (n : ℕ) : Set (BipartiteAdj n) :=
  {M | ∃ σ_R σ_C : Equiv.Perm (Fin n), M = fun p ↦ identAdj n (σ_R p.1, σ_C p.2)}

theorem matchingFamily_def (n : ℕ) :
    matchingFamily n =
      {M | ∃ σ_R σ_C : Equiv.Perm (Fin n), M = fun p ↦ identAdj n (σ_R p.1, σ_C p.2)} := by rfl

@[simp, grind =]
theorem mem_matchingFamily_iff {n : ℕ} {M : BipartiteAdj n} :
    M ∈ matchingFamily n ↔
      ∃ σ_R σ_C : Equiv.Perm (Fin n), M = fun p ↦ identAdj n (σ_R p.1, σ_C p.2) := by rfl

/-- Characterization of $\mathcal{M}_n$ as the image of `permMatrixAdj`. -/
theorem mem_matchingFamily_iff_permMatrixAdj {n : ℕ} {M : BipartiteAdj n} :
    M ∈ matchingFamily n ↔ ∃ π : Equiv.Perm (Fin n), M = permMatrixAdj π := by
  constructor
  · rintro ⟨σ_R, σ_C, rfl⟩
    refine ⟨σ_R.trans σ_C.symm, ?_⟩
    ext ⟨i, j⟩
    simp [Equiv.eq_symm_apply, eq_comm]
  · rintro ⟨π, rfl⟩
    refine ⟨π, Equiv.refl (Fin n), ?_⟩
    ext ⟨i, j⟩
    simp [eq_comm]

/-- Set equality identifying `matchingFamily n` with `Set.range permMatrixAdj`. -/
theorem matchingFamily_eq_range_permMatrixAdj (n : ℕ) :
    matchingFamily n = Set.range (permMatrixAdj (n := n)) := by
  ext M
  rw [mem_matchingFamily_iff_permMatrixAdj]
  simp [eq_comm]

private lemma hammingWeight_eq_one_iff_unique {n : ℕ} {g : Fin n → Bool} :
    hammingWeight g = 1 ↔ ∃ j : Fin n, g j = true ∧ ∀ k : Fin n, k ≠ j → g k = false := by
  rw [hammingWeight_def, Finset.card_eq_one]
  constructor
  · rintro ⟨j, hj⟩
    have hmem : ∀ k : Fin n, g k = true ↔ k = j := fun k ↦ by
      simpa using Finset.ext_iff.mp hj k
    exact ⟨j, (hmem j).mpr rfl, fun k hk ↦ Bool.eq_false_iff.mpr (mt (hmem k).mp hk)⟩
  · rintro ⟨j, hj, huniq⟩
    refine ⟨j, Finset.ext fun k ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk ↦ by_contra fun hne ↦ by simp [huniq k hne] at hk, fun hk ↦ hk ▸ hj⟩

/-- Canonical bridge between $\mathcal{M}_n$ and `Matrix.IsPermutationMatrix`. -/
theorem mem_matchingFamily_iff_isPermutationMatrix {n : ℕ} {M : BipartiteAdj n} :
    M ∈ matchingFamily n ↔ (toZeroOneMatrix M).IsPermutationMatrix := by
  rw [mem_matchingFamily_iff_permMatrixAdj, Matrix.isPermutationMatrix_iff_unique_one]
  constructor
  · rintro ⟨π, rfl⟩
    refine ⟨fun i ↦ ⟨π i, by simp, fun k hk ↦ by simp [hk]⟩,
      fun j ↦ ⟨π.symm j, by simp, fun k hk ↦ ?_⟩⟩
    have hne : j ≠ π k := fun h ↦ hk (π.symm_apply_eq.mpr h).symm
    simp [hne]
  · rintro ⟨hrow, hcol⟩
    choose f hf1 hf0 using hrow
    choose g hg1 hg0 using hcol
    have hgf : ∀ i, g (f i) = i := fun i ↦ by
      by_contra hne
      exact Nat.one_ne_zero ((hf1 i).symm.trans (hg0 (f i) i (Ne.symm hne)))
    have hfg : ∀ j, f (g j) = j := fun j ↦ by
      by_contra hne
      exact Nat.one_ne_zero ((hg1 j).symm.trans (hf0 (g j) j (Ne.symm hne)))
    refine ⟨⟨f, g, hgf, hfg⟩, ?_⟩
    ext ⟨i, j⟩
    by_cases hij : j = f i
    · subst hij
      have h1 := hf1 i
      simp only [toZeroOneMatrix_apply] at h1
      cases hM : M (i, f i) <;> simp_all
    · have h0 := hf0 i j hij
      simp only [toZeroOneMatrix_apply] at h0
      cases hM : M (i, j) <;> simp_all

/-- Canonical bridge between $\mathcal{M}_n$ and $1$-regularity of `toBipartiteGraph M`. -/
theorem mem_matchingFamily_iff_degree_eq_one {n : ℕ} {M : BipartiteAdj n} :
    M ∈ matchingFamily n ↔ ∀ v : Fin n ⊕ Fin n, (toBipartiteGraph M).degree v = 1 := by
  rw [mem_matchingFamily_iff_isPermutationMatrix, Matrix.isPermutationMatrix_iff_unique_one]
  have hsum : (∀ v : Fin n ⊕ Fin n, (toBipartiteGraph M).degree v = 1) ↔
      (∀ i : Fin n, hammingWeight (fun j ↦ M (i, j)) = 1) ∧
        (∀ j : Fin n, hammingWeight (fun i ↦ M (i, j)) = 1) :=
    ⟨fun h ↦ ⟨fun i ↦ by simpa using h (.inl i), fun j ↦ by simpa using h (.inr j)⟩,
      fun ⟨hl, hr⟩ v ↦ by cases v with | inl i => simpa using hl i | inr j => simpa using hr j⟩
  rw [hsum]
  simp only [hammingWeight_eq_one_iff_unique, toZeroOneMatrix_apply]
  refine and_congr (forall_congr' fun i ↦ exists_congr fun j ↦ ?_)
    (forall_congr' fun j ↦ exists_congr fun i ↦ ?_)
  · refine and_congr (by cases M (i, j) <;> simp) (forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_)
    cases M (i, k) <;> simp
  · refine and_congr (by cases M (i, j) <;> simp) (forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_)
    cases M (k, j) <;> simp

/-- Every matching family $\mathcal{M}_n$ is nonempty. -/
theorem matchingFamily_nonempty (n : ℕ) : (matchingFamily n).Nonempty :=
  ⟨permMatrixAdj (Equiv.refl (Fin n)), mem_matchingFamily_iff_permMatrixAdj.mpr ⟨_, rfl⟩⟩

/-- Cardinality of $\mathcal{M}_n$ equals $n!$. -/
theorem card_matchingFamily (n : ℕ) : Nat.card (matchingFamily n) = n.factorial := by
  rw [matchingFamily_eq_range_permMatrixAdj,
    Nat.card_range_of_injective (permMatrixAdj_injective n),
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Column-permuted half-graph adjacency oracle $(i, j) \mapsto L_n(i, \pi(j))$. -/
def colPermHalfGraph {n : ℕ} (π : Equiv.Perm (Fin n)) : BipartiteAdj n :=
  fun p ↦ lowerTriAdj n (p.1, π p.2)

theorem colPermHalfGraph_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    colPermHalfGraph π = fun p ↦ lowerTriAdj n (p.1, π p.2) := by rfl

@[simp, grind =]
theorem colPermHalfGraph_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    colPermHalfGraph π p = decide (π p.2 ≤ p.1) := by rfl

/-- Distinct column permutations induce distinct matrices in $\mathcal{C}_n$. -/
theorem colPermHalfGraph_injective (n : ℕ) :
    Function.Injective (colPermHalfGraph (n := n)) := by
  intro π₁ π₂ h
  ext j
  have hcol : hammingWeight (fun i ↦ colPermHalfGraph π₁ (i, j)) =
      hammingWeight (fun i ↦ colPermHalfGraph π₂ (i, j)) := by rw [h]
  simp only [colPermHalfGraph_def, hammingWeight_col_lowerTriAdj] at hcol
  have h1 := (π₁ j).isLt
  have h2 := (π₂ j).isLt
  omega

/-- Family $\mathcal{C}_n$ of column-permuted half-graph adjacency matrices. -/
def colPermHalfGraphFamily (n : ℕ) : Set (BipartiteAdj n) :=
  Set.range (colPermHalfGraph (n := n))

theorem colPermHalfGraphFamily_def (n : ℕ) :
    colPermHalfGraphFamily n = Set.range (colPermHalfGraph (n := n)) := by rfl

@[simp, grind =]
theorem mem_colPermHalfGraphFamily_iff {n : ℕ} {M : BipartiteAdj n} :
    M ∈ colPermHalfGraphFamily n ↔ ∃ π : Equiv.Perm (Fin n), colPermHalfGraph π = M := by rfl

/-- Every column-permuted half-graph family $\mathcal{C}_n$ is nonempty. -/
theorem colPermHalfGraphFamily_nonempty (n : ℕ) : (colPermHalfGraphFamily n).Nonempty :=
  ⟨colPermHalfGraph (Equiv.refl (Fin n)), ⟨_, rfl⟩⟩

/-- Cardinality of $\mathcal{C}_n$ equals $n!$. -/
theorem card_colPermHalfGraphFamily (n : ℕ) :
    Nat.card (colPermHalfGraphFamily n) = n.factorial := by
  rw [colPermHalfGraphFamily_def, Nat.card_range_of_injective (colPermHalfGraph_injective n),
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Row-and-column-permuted half-graph adjacency oracle $(i, j) \mapsto L_n(\pi_R(i), \pi_C(j))$. -/
def halfGraphOfPerms {n : ℕ} (π_R π_C : Equiv.Perm (Fin n)) : BipartiteAdj n :=
  fun p ↦ lowerTriAdj n (π_R p.1, π_C p.2)

theorem halfGraphOfPerms_def {n : ℕ} (π_R π_C : Equiv.Perm (Fin n)) :
    halfGraphOfPerms π_R π_C = fun p ↦ lowerTriAdj n (π_R p.1, π_C p.2) := by rfl

@[simp, grind =]
theorem halfGraphOfPerms_apply {n : ℕ} (π_R π_C : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    halfGraphOfPerms π_R π_C p = decide (π_C p.2 ≤ π_R p.1) := by rfl

/-- Row $i$ of `halfGraphOfPerms π_R π_C` has Hamming weight $\pi_R(i) + 1$. -/
theorem hammingWeight_row_halfGraphOfPerms {n : ℕ} (π_R π_C : Equiv.Perm (Fin n)) (i : Fin n) :
    hammingWeight (fun j ↦ halfGraphOfPerms π_R π_C (i, j)) = (π_R i).val + 1 := by
  rw [halfGraphOfPerms_def, ← hammingWeight_row_lowerTriAdj (π_R i)]
  exact hammingWeight_comp_perm (fun j ↦ lowerTriAdj n (π_R i, j)) π_C

/-- Column $j$ of `halfGraphOfPerms π_R π_C` has Hamming weight $n - \pi_C(j)$. -/
theorem hammingWeight_col_halfGraphOfPerms {n : ℕ} (π_R π_C : Equiv.Perm (Fin n)) (j : Fin n) :
    hammingWeight (fun i ↦ halfGraphOfPerms π_R π_C (i, j)) = n - (π_C j).val := by
  rw [halfGraphOfPerms_def, ← hammingWeight_col_lowerTriAdj (π_C j)]
  exact hammingWeight_comp_perm (fun i ↦ lowerTriAdj n (i, π_C j)) π_R

/-- Distinct pairs of row and column permutations induce distinct half-graph matrices. -/
theorem halfGraphOfPerms_uncurry_injective (n : ℕ) :
    Function.Injective (Function.uncurry (halfGraphOfPerms (n := n))) := by
  rintro ⟨π_R₁, π_C₁⟩ ⟨π_R₂, π_C₂⟩ h
  dsimp only [Function.uncurry] at h
  refine Prod.ext (Equiv.ext fun i ↦ Fin.ext ?_) (Equiv.ext fun j ↦ Fin.ext ?_)
  · dsimp only
    have hrow : hammingWeight (fun j ↦ halfGraphOfPerms π_R₁ π_C₁ (i, j)) =
        hammingWeight (fun j ↦ halfGraphOfPerms π_R₂ π_C₂ (i, j)) := by rw [h]
    rw [hammingWeight_row_halfGraphOfPerms, hammingWeight_row_halfGraphOfPerms] at hrow
    omega
  · dsimp only
    have hcol : hammingWeight (fun i ↦ halfGraphOfPerms π_R₁ π_C₁ (i, j)) =
        hammingWeight (fun i ↦ halfGraphOfPerms π_R₂ π_C₂ (i, j)) := by rw [h]
    rw [hammingWeight_col_halfGraphOfPerms, hammingWeight_col_halfGraphOfPerms] at hcol
    have h1 := (π_C₁ j).isLt
    have h2 := (π_C₂ j).isLt
    omega

/-- Family $\mathcal{H}_n$ of general half-graph adjacency matrices obtained from $L_n$ via row and
column permutations. -/
def halfGraphFamily (n : ℕ) : Set (BipartiteAdj n) :=
  Set.range (Function.uncurry (halfGraphOfPerms (n := n)))

theorem halfGraphFamily_def (n : ℕ) :
    halfGraphFamily n = Set.range (Function.uncurry (halfGraphOfPerms (n := n))) := by rfl

@[simp, grind =]
theorem mem_halfGraphFamily_iff {n : ℕ} {M : BipartiteAdj n} :
    M ∈ halfGraphFamily n ↔
      ∃ π_R π_C : Equiv.Perm (Fin n), halfGraphOfPerms π_R π_C = M := by
  simp [halfGraphFamily, Prod.exists]

/-- Every column-permuted half graph belongs to $\mathcal{H}_n$. -/
theorem colPermHalfGraphFamily_subset_halfGraphFamily (n : ℕ) :
    colPermHalfGraphFamily n ⊆ halfGraphFamily n := by
  rintro _ ⟨π, rfl⟩
  exact mem_halfGraphFamily_iff.mpr ⟨Equiv.refl (Fin n), π, rfl⟩

/-- Every general half-graph family $\mathcal{H}_n$ is nonempty. -/
theorem halfGraphFamily_nonempty (n : ℕ) : (halfGraphFamily n).Nonempty :=
  (colPermHalfGraphFamily_nonempty n).mono (colPermHalfGraphFamily_subset_halfGraphFamily n)

/-- Cardinality of $\mathcal{H}_n$ equals $(n!)^2$. -/
theorem card_halfGraphFamily (n : ℕ) : Nat.card (halfGraphFamily n) = n.factorial ^ 2 := by
  rw [halfGraphFamily_def, Nat.card_range_of_injective (halfGraphOfPerms_uncurry_injective n),
    Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin, sq]

private def swapLowerTriIso (n : ℕ) :
    toBipartiteGraph (lowerTriAdj n) ≃g toBipartiteGraph (lowerTriAdj n) where
  toEquiv := (Equiv.sumComm (Fin n) (Fin n)).trans (Equiv.sumCongr Fin.revPerm Fin.revPerm)
  map_rel_iff' {u v} := by
    rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂ <;> simp [Fin.revPerm]

private lemma mem_halfGraphFamily_of_part_preserving_iso {n : ℕ} {M : BipartiteAdj n}
    (ψ : toBipartiteGraph M ≃g toBipartiteGraph (lowerTriAdj n))
    (hl : ∀ i : Fin n, ∃ i' : Fin n, ψ (.inl i) = .inl i')
    (hr : ∀ j : Fin n, ∃ j' : Fin n, ψ (.inr j) = .inr j') :
    M ∈ halfGraphFamily n := by
  choose f_R hf_R using hl
  choose f_C hf_C using hr
  have hinj_R : Function.Injective f_R := fun i₁ i₂ h ↦
    Sum.inl_injective (ψ.injective ((hf_R i₁).trans (h ▸ (hf_R i₂).symm)))
  have hinj_C : Function.Injective f_C := fun j₁ j₂ h ↦
    Sum.inr_injective (ψ.injective ((hf_C j₁).trans (h ▸ (hf_C j₂).symm)))
  let π_R : Equiv.Perm (Fin n) := Equiv.ofBijective f_R (Finite.injective_iff_bijective.mp hinj_R)
  let π_C : Equiv.Perm (Fin n) := Equiv.ofBijective f_C (Finite.injective_iff_bijective.mp hinj_C)
  refine mem_halfGraphFamily_iff.mpr ⟨π_R, π_C, ?_⟩
  ext ⟨i, j⟩
  apply Bool.eq_iff_iff.mpr
  change decide (f_C j ≤ f_R i) = true ↔ M (i, j) = true
  have hadj := (ψ.map_rel_iff (a := .inl i) (b := .inr j)).symm
  rw [hf_R i, hf_C j] at hadj
  simpa using hadj.symm

/-- Canonical `SimpleGraph` isomorphism bridge: a bipartite adjacency oracle `M` belongs to
$\mathcal{H}_n$ iff `toBipartiteGraph M` is graph-isomorphic to `toBipartiteGraph (lowerTriAdj n)`.
-/
theorem mem_halfGraphFamily_iff_iso_lowerTriAdj {n : ℕ} {M : BipartiteAdj n} :
    M ∈ halfGraphFamily n ↔
      Nonempty (toBipartiteGraph M ≃g toBipartiteGraph (lowerTriAdj n)) := by
  constructor
  · rintro ⟨⟨π_R, π_C⟩, rfl⟩
    refine ⟨{ toEquiv := Equiv.sumCongr π_R π_C, map_rel_iff' := ?_ }⟩
    intro u v
    rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂ <;> simp [Function.uncurry]
  · rintro ⟨φ⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine mem_halfGraphFamily_iff.mpr ⟨Equiv.refl (Fin 0), Equiv.refl (Fin 0), ?_⟩
      ext ⟨i, _⟩; exact Fin.elim0 i
    · let i_max : Fin n := ⟨n - 1, by omega⟩
      let j_min : Fin n := ⟨0, hn⟩
      have hadj_top : (toBipartiteGraph (lowerTriAdj n)).Adj (.inl i_max) (.inr j_min) := by
        simp [i_max, j_min, Fin.le_def]
      have hadj_pre : (toBipartiteGraph M).Adj (φ.symm (.inl i_max)) (φ.symm (.inr j_min)) :=
        (φ.symm.map_rel_iff).mpr hadj_top
      suffices ∀ (ψ : toBipartiteGraph M ≃g toBipartiteGraph (lowerTriAdj n)) (a₀ b₀ : Fin n),
          ψ (.inl a₀) = .inl i_max → ψ (.inr b₀) = .inr j_min → M ∈ halfGraphFamily n by
        rcases h1 : φ.symm (.inl i_max) with a₀ | b₀ <;>
          rcases h2 : φ.symm (.inr j_min) with a₁ | b₁
        · rw [h1, h2] at hadj_pre; simp at hadj_pre
        · exact this φ a₀ b₁ ((RelIso.eq_symm_apply φ).mp h1.symm)
            ((RelIso.eq_symm_apply φ).mp h2.symm)
        · refine this (φ.trans (swapLowerTriIso n)) a₁ b₀ ?_ ?_
          · have ha₁ : φ (.inl a₁) = .inr j_min := (RelIso.eq_symm_apply φ).mp h2.symm
            simp [swapLowerTriIso, ha₁, Fin.revPerm, Fin.rev, i_max, j_min]
          · have hb₀ : φ (.inr b₀) = .inl i_max := (RelIso.eq_symm_apply φ).mp h1.symm
            change swapLowerTriIso n (φ (.inr b₀)) = .inr j_min
            rw [hb₀]
            change Sum.inr (Fin.revPerm i_max) = Sum.inr j_min
            congr 1
            apply Fin.ext
            simp [Fin.revPerm, Fin.rev, i_max, j_min]
            omega
        · rw [h1, h2] at hadj_pre; simp at hadj_pre
      intro ψ a₀ b₀ ha₀ hb₀
      refine mem_halfGraphFamily_of_part_preserving_iso ψ (fun i ↦ ?_) (fun j ↦ ?_)
      · rcases hi : ψ (.inl i) with i' | j'
        · exact ⟨i', rfl⟩
        · have htop : (toBipartiteGraph (lowerTriAdj n)).Adj (.inl i_max) (.inr j') := by
            simp only [toBipartiteGraph_adj_inl_inr, lowerTriAdj_apply, decide_eq_true_eq,
              Fin.le_def, i_max]
            omega
          rw [← ha₀, ← hi, ψ.map_rel_iff] at htop
          exact False.elim (toBipartiteGraph_adj_inl_inl M a₀ i htop)
      · rcases hj : ψ (.inr j) with i' | j'
        · have hbot : (toBipartiteGraph (lowerTriAdj n)).Adj (.inl i') (.inr j_min) := by
            simp [j_min, Fin.le_def]
          rw [← hj, ← hb₀, ψ.map_rel_iff] at hbot
          exact False.elim (toBipartiteGraph_adj_inr_inr M j b₀ hbot)
        · exact ⟨j', rfl⟩

/-- The upper-triangular model half graph $H_n$ belongs to $\mathcal{H}_n$. -/
theorem modelHalfGraphAdj_mem_halfGraphFamily (n : ℕ) :
    modelHalfGraphAdj n ∈ halfGraphFamily n := by
  refine mem_halfGraphFamily_iff.mpr ⟨Fin.revPerm, Fin.revPerm, ?_⟩
  ext ⟨i, j⟩
  simp [Fin.revPerm]

/-- Canonical `SimpleGraph` isomorphism bridge to the upper-triangular model half graph $H_n$
($i \le j$). -/
theorem mem_halfGraphFamily_iff_iso_modelHalfGraph {n : ℕ} {M : BipartiteAdj n} :
    M ∈ halfGraphFamily n ↔
      Nonempty (toBipartiteGraph M ≃g toBipartiteGraph (modelHalfGraphAdj n)) := by
  have hmem := modelHalfGraphAdj_mem_halfGraphFamily n
  obtain ⟨e₀⟩ := mem_halfGraphFamily_iff_iso_lowerTriAdj.mp hmem
  rw [mem_halfGraphFamily_iff_iso_lowerTriAdj]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.trans e₀.symm⟩, fun ⟨e⟩ ↦ ⟨e.trans e₀⟩⟩

/-! ### Hidden-Graph Learning Query Complexities -/

/-- Worst-case deterministic edge-query complexity $\mathsf{D}(\mathcal{G}_n)$ of learning a hidden
bipartite graph from $\mathcal{G}_n$. -/
noncomputable def detGraphComplexity {n : ℕ} (G : Set (BipartiteAdj n)) : ℕ :=
  detComplexity G id

theorem detGraphComplexity_def {n : ℕ} (G : Set (BipartiteAdj n)) :
    detGraphComplexity G = detComplexity G id := by rfl

/-- Bounded-error ($1/3$) randomized edge-query complexity $\mathsf{R}(\mathcal{G}_n)$ of learning
a hidden bipartite graph from $\mathcal{G}_n$. -/
noncomputable def randGraphComplexity {n : ℕ} (G : Set (BipartiteAdj n)) : ℕ :=
  randComplexity G id

theorem randGraphComplexity_def {n : ℕ} (G : Set (BipartiteAdj n)) :
    randGraphComplexity G = randComplexity G id := by rfl

/-- Bounded-error ($1/3$) quantum edge-query complexity $\mathsf{Q}(\mathcal{G}_n)$ of learning a
hidden bipartite graph from $\mathcal{G}_n$. -/
noncomputable def quantumGraphComplexity {n : ℕ} (G : Set (BipartiteAdj n)) : ℕ :=
  quantumComplexity G id

theorem quantumGraphComplexity_def {n : ℕ} (G : Set (BipartiteAdj n)) :
    quantumGraphComplexity G = quantumComplexity G id := by rfl

/-- Learning a nonempty subsingleton graph family deterministically requires $0$ queries. -/
theorem detGraphComplexity_eq_zero_of_subsingleton {n : ℕ} {G : Set (BipartiteAdj n)}
    (hne : G.Nonempty) (hsub : G.Subsingleton) : detGraphComplexity G = 0 := by
  have : Nonempty G := hne.to_subtype
  have : Subsingleton G := hsub.coe_sort
  exact detComplexity_eq_zero_of_subsingleton G id

/-- Learning a nonempty subsingleton graph family by randomized queries requires $0$ queries. -/
theorem randGraphComplexity_eq_zero_of_subsingleton {n : ℕ} {G : Set (BipartiteAdj n)}
    (hne : G.Nonempty) (hsub : G.Subsingleton) : randGraphComplexity G = 0 := by
  have : Nonempty G := hne.to_subtype
  have : Subsingleton G := hsub.coe_sort
  exact randComplexity_eq_zero_of_subsingleton G id

/-- Learning a nonempty subsingleton graph family by quantum queries requires $0$ queries. -/
theorem quantumGraphComplexity_eq_zero_of_subsingleton {n : ℕ} {G : Set (BipartiteAdj n)}
    (hne : G.Nonempty) (hsub : G.Subsingleton) : quantumGraphComplexity G = 0 := by
  have : Nonempty G := hne.to_subtype
  have : Subsingleton G := hsub.coe_sort
  exact quantumComplexity_eq_zero_of_subsingleton G id

end Papers.arxiv_2507_03151

end
