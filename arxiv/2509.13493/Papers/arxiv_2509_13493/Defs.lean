module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Aleandri, Paolo Dai Pra, Ida
   Germana Minelli, "Reinforced dynamics for interacting agents in competitive or cooperative
   environments", arXiv:2509.13493, https://arxiv.org/abs/2509.13493, DOI:
   https://doi.org/10.1214/26-ecp799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Probability.Process.Filtration

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Core Definitions for Reinforced Competitive and Cooperative Agent Dynamics

This module introduces the shared interaction graphs, drift matrices, step-size conditions, and
probabilistic dynamics predicates for systems of interacting reinforced stochastic processes in
competitive, cooperative, forced, and mixed reducible environments, stated on canonical carriers
from `Mathlib` and `PaperLib` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_13493.interactionDigraph`, `Papers.arxiv_2509_13493.interactionGraph`:
  the directed and underlying undirected interaction graphs induced by off-diagonal nonzero entries
  of an interaction matrix `A`, with bridges to `Matrix.supportDigraph`, `Matrix.Communicates`,
  and `Matrix.IsIrreducible`.
- `Papers.arxiv_2509_13493.Attitude`, `Papers.arxiv_2509_13493.competitiveK`,
  `Papers.arxiv_2509_13493.competitiveC`, `Papers.arxiv_2509_13493.competitiveForcingC`,
  `Papers.arxiv_2509_13493.cooperativeK`, `Papers.arxiv_2509_13493.cooperativeForcingC`:
  drift matrices and constant/forcing vectors for competitive and cooperative agent systems on
  canonical `Matrix.IsRowSubstochastic` and `ProbabilityTheory.IsStochasticMatrix` carriers.
- `Papers.arxiv_2509_13493.IsStepSize`, `Papers.arxiv_2509_13493.urnStepSize`,
  `Papers.arxiv_2509_13493.IsReinforcedBase`,
  `Papers.arxiv_2509_13493.IsCompetitiveDynamics`,
  `Papers.arxiv_2509_13493.IsCooperativeDynamics`,
  `Papers.arxiv_2509_13493.IsCompetitiveForcingDynamics`,
  `Papers.arxiv_2509_13493.IsCooperativeForcingDynamics`,
  `Papers.arxiv_2509_13493.IsMixedDynamics`,
  `Papers.arxiv_2509_13493.IsCondUncorrelated`:
  step-size assumptions (including the Polya-type urn sequence `r_n = 1 / (m + n + 1)`) and
  canonical probabilistic predicates for the reinforced dynamics and conditional uncorrelatedness.

## Source correspondence

- `Main-arxiv.tex` (`arXiv:2509.13493`, Section `\label{sec:irred}`
  equations `\eqref{equation1}`–`\eqref{equation2}`, urn step sizes at line 206, graph
  communication and irreducibility at lines 223–225, cooperative system at line 286, Section
  `\label{sec:competitiveforce}` equations `\eqref{equation3}`–`\eqref{equation5}` and Remark
  `\label{THMQcooperative}`, and Section `\label{sec:reducble_graph}`).

## Formalization Notes

None in this module; statement discrepancies in the source are recorded in companion modules and
`README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2509_13493

/-! ### 1. Interaction Digraph, Support Digraph Bridges, and Bipartiteness -/

section InteractionGraph

variable {V : Type*}

/-- The directed interaction graph associated with a real matrix `A`, having an oriented edge
`(i, j)` whenever `i ≠ j` and `A i j ≠ 0`. -/
def interactionDigraph (A : Matrix V V ℝ) : Digraph V :=
  ⟨A.OffDiagAdj⟩

/-- Definitional expansion of `interactionDigraph`. -/
theorem interactionDigraph_def (A : Matrix V V ℝ) :
    interactionDigraph A = ⟨A.OffDiagAdj⟩ := by rfl

/-- Characterization of directed adjacency in `interactionDigraph A`. -/
@[simp, grind =]
theorem interactionDigraph_adj (A : Matrix V V ℝ) (i j : V) :
    (interactionDigraph A).Adj i j ↔ i ≠ j ∧ A i j ≠ 0 := by
  rw [interactionDigraph_def]
  exact Matrix.offDiagAdj_iff

/-- `interactionDigraph A` has no self-loops. -/
theorem isLoopless_interactionDigraph (A : Matrix V V ℝ) :
    (interactionDigraph A).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v
  simp [interactionDigraph_adj]

/-- For an entrywise nonnegative matrix `A`, `interactionDigraph A` coincides with the loopless
part of `A.supportDigraph`. -/
theorem interactionDigraph_eq_loopless_supportDigraph {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    interactionDigraph A = A.supportDigraph.loopless := by
  ext i j
  rw [interactionDigraph_adj, Digraph.loopless_adj, Matrix.supportDigraph_adj]
  exact ⟨fun ⟨hne, hnz⟩ ↦ ⟨lt_of_le_of_ne (hA i j) hnz.symm, hne⟩,
    fun ⟨hpos, hne⟩ ↦ ⟨hne, hpos.ne'⟩⟩

/-- Reflexive-transitive reachability in `interactionDigraph A` agrees with reachability in
`A.supportDigraph` when `A` has nonnegative entries. -/
theorem reflTransGen_interactionDigraph_iff_supportDigraph {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i j : V) :
    Relation.ReflTransGen (interactionDigraph A).Adj i j ↔
      Relation.ReflTransGen A.supportDigraph.Adj i j := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rw [interactionDigraph_adj] at hstep
      exact ih.tail ((Matrix.supportDigraph_adj A _ _).mpr
        (lt_of_le_of_ne (hA _ _) hstep.2.symm))
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      by_cases hbc : b = c
      · subst hbc; exact ih
      · rw [Matrix.supportDigraph_adj] at hstep
        exact ih.tail ((interactionDigraph_adj A b c).mpr ⟨hbc, hstep.ne'⟩)

/-- Strong connectivity of `interactionDigraph A` agrees with strong connectivity of
`A.supportDigraph` for entrywise nonnegative `A`. -/
theorem isStronglyConnected_interactionDigraph_iff_supportDigraph {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    (interactionDigraph A).IsStronglyConnected ↔ A.supportDigraph.IsStronglyConnected := by
  simp only [Digraph.isStronglyConnected_iff_forall_reflTransGen,
    reflTransGen_interactionDigraph_iff_supportDigraph hA]

/-- On a nontrivial finite vertex type, strong connectivity of `interactionDigraph A` for an
entrywise nonnegative matrix `A` is equivalent to `A.IsIrreducible`. -/
theorem isStronglyConnected_interactionDigraph_iff_isIrreducible_of_nontrivial
    [Nontrivial V] {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    (interactionDigraph A).IsStronglyConnected ↔ A.IsIrreducible := by
  rw [isStronglyConnected_interactionDigraph_iff_supportDigraph hA,
    Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hA]

/-- For any row-stochastic matrix `A` on a finite vertex set `V`, strong connectivity of
`interactionDigraph A` is equivalent to `A.IsIrreducible`. -/
theorem isStronglyConnected_interactionDigraph_iff_isIrreducible [Fintype V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A) :
    (interactionDigraph A).IsStronglyConnected ↔ A.IsIrreducible := by
  rw [isStronglyConnected_interactionDigraph_iff_supportDigraph hA.nonneg,
    Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hA.nonneg]
  refine ⟨fun hconn ↦ ⟨hconn, fun i ↦ ?_⟩, fun h ↦ h.1⟩
  by_contra! hle
  have hzero : ∑ j, A i j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hle j
  linarith [hA.row_sum i]

/-- Mutual communication `∀ i j, Matrix.Communicates A i j` for a row-stochastic matrix `A` on a
finite type is equivalent to `(interactionDigraph A).IsStronglyConnected`. -/
theorem isStronglyConnected_interactionDigraph_iff_forall_communicates [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : IsStochasticMatrix A) :
    (interactionDigraph A).IsStronglyConnected ↔ ∀ i j, Matrix.Communicates A i j := by
  rw [isStronglyConnected_interactionDigraph_iff_isIrreducible hA,
    Matrix.isIrreducible_iff_forall_communicates hA.nonneg]

/-- The underlying undirected interaction graph of `A`, joining distinct `i ≠ j` whenever
`A i j ≠ 0` or `A j i ≠ 0`. -/
def interactionGraph (A : Matrix V V ℝ) : SimpleGraph V :=
  (interactionDigraph A).toSimpleGraphInclusive

/-- Definitional expansion of `interactionGraph`. -/
theorem interactionGraph_def (A : Matrix V V ℝ) :
    interactionGraph A = (interactionDigraph A).toSimpleGraphInclusive := by rfl

/-- Characterization of adjacency in `interactionGraph A`. -/
@[simp, grind =]
theorem interactionGraph_adj (A : Matrix V V ℝ) (i j : V) :
    (interactionGraph A).Adj i j ↔ i ≠ j ∧ (A i j ≠ 0 ∨ A j i ≠ 0) := by
  rw [interactionGraph_def]
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, interactionDigraph_adj,
    ne_eq]
  tauto

/-- Principal submatrix restriction on `S : Set V` commutes with `interactionDigraph`. -/
theorem interactionDigraph_submatrix_coe (A : Matrix V V ℝ) (S : Set V) :
    interactionDigraph (A.submatrix (Subtype.val : S → V) Subtype.val) =
      (interactionDigraph A).induce S := by
  ext ⟨i, _⟩ ⟨j, _⟩
  simp [interactionDigraph_adj, Matrix.submatrix_apply, Subtype.ext_iff]

/-- If `(interactionGraph A).IsBipartite`, there exists a full bipartition `(I, J)` covering
`Set.univ`. -/
theorem exists_bipartition_univ_of_isBipartite {A : Matrix V V ℝ}
    (hbip : (interactionGraph A).IsBipartite) :
    ∃ I J : Set V, Disjoint I J ∧ I ∪ J = Set.univ ∧ (interactionGraph A).IsBipartiteWith I J := by
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  refine ⟨s, sᶜ, disjoint_compl_right, Set.union_compl_self s, disjoint_compl_right, ?_⟩
  intro u v huv
  rcases hst.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨hu, Set.disjoint_right.mp hst.disjoint hv⟩
  · exact Or.inr ⟨Set.disjoint_right.mp hst.disjoint hu, hv⟩

/-- In a bipartite interaction graph with parts `(I, J)`, every off-diagonal nonzero entry `A i j`
must join opposite parts. -/
theorem not_mem_same_part_of_ne_of_apply_ne_zero {A : Matrix V V ℝ} {I J : Set V}
    (hbip : (interactionGraph A).IsBipartiteWith I J) {i j : V} (hij : i ≠ j) (hA : A i j ≠ 0) :
    (i ∈ I ∧ j ∈ J) ∨ (i ∈ J ∧ j ∈ I) :=
  hbip.mem_of_adj ((interactionGraph_adj A i j).mpr ⟨hij, Or.inl hA⟩)

end InteractionGraph

/-! ### 2. Attitudes, Stochastic-to-Substochastic Bridge, and Drift Matrices -/

/-- Agent interaction attitude within a communicating class or individually: competitive
(`1 - Z_n(j)`) or cooperative (`Z_n(j)`). -/
inductive Attitude : Type
  | competitive
  | cooperative
  deriving DecidableEq, Repr

/-- Every `ProbabilityTheory.IsStochasticMatrix` is `Matrix.IsRowSubstochastic`. -/
theorem isRowSubstochastic_of_isStochasticMatrix {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) : A.IsRowSubstochastic :=
  ⟨hA.nonneg, fun i ↦ (hA.row_sum i).le⟩

section DriftMatrices

section CompetitiveCore

variable {V : Type*} [DecidableEq V]

/-- The competitive drift matrix `K = 2 * diag(A) - I - A`. -/
def competitiveK (A : Matrix V V ℝ) : Matrix V V ℝ :=
  (2 : ℝ) • Matrix.diagonal A.diag - 1 - A

/-- Definitional expansion of `competitiveK`. -/
theorem competitiveK_def (A : Matrix V V ℝ) :
    competitiveK A = (2 : ℝ) • Matrix.diagonal A.diag - 1 - A := by rfl

/-- Diagonal entry `(competitiveK A) i i = A i i - 1`. -/
@[simp, grind =]
theorem competitiveK_apply_self (A : Matrix V V ℝ) (i : V) :
    competitiveK A i i = A i i - 1 := by
  simp only [competitiveK_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
    Matrix.diag_apply, smul_eq_mul, Matrix.one_apply_eq]
  ring

/-- Off-diagonal entry `(competitiveK A) i j = -A i j` for `i ≠ j`. -/
@[simp, grind =]
theorem competitiveK_apply_ne (A : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    competitiveK A i j = -A i j := by
  simp [competitiveK_def, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij,
    Matrix.one_apply_ne hij]

/-- Off-diagonal adjacency of `competitiveK A` agrees with `A.OffDiagAdj`. -/
theorem competitiveK_offDiagAdj_iff (A : Matrix V V ℝ) (i j : V) :
    (competitiveK A).OffDiagAdj i j ↔ A.OffDiagAdj i j := by
  by_cases hij : i = j
  · subst hij; simp [Matrix.offDiagAdj_iff]
  · simp [Matrix.offDiagAdj_iff, hij]

/-- Interaction digraph of `competitiveK A` agrees with `interactionDigraph A`. -/
@[simp]
theorem interactionDigraph_competitiveK (A : Matrix V V ℝ) :
    interactionDigraph (competitiveK A) = interactionDigraph A := by
  ext i j
  simp only [interactionDigraph_def, competitiveK_offDiagAdj_iff]

end CompetitiveCore

section CompetitiveFintype

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row `i` off-diagonal sum of `competitiveK A` when `A` has nonnegative entries. -/
theorem competitiveK_offDiagRowSum_eq {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (i : V) :
    (competitiveK A).offDiagRowSum i = (∑ j, A i j) - A i i := by
  rw [Matrix.offDiagRowSum_def]
  have hsum : ∑ j ∈ Finset.univ.erase i, ‖competitiveK A i j‖ =
      ∑ j ∈ Finset.univ.erase i, A i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [competitiveK_apply_ne A (Finset.mem_erase.mp hj).1.symm, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (hA i j)]
  rw [hsum]
  linarith [Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)]

/-- Every entry of `competitiveK A` is nonpositive for a row-substochastic matrix `A`. -/
theorem competitiveK_nonpos {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic) (i j : V) :
    competitiveK A i j ≤ 0 := by
  by_cases hij : i = j
  · subst hij; rw [competitiveK_apply_self]; linarith [hA.le_one i i]
  · rw [competitiveK_apply_ne A hij]; linarith [hA.nonneg i j]

/-- For a row-substochastic matrix `A`, `competitiveK A` is weakly row diagonally dominant. -/
theorem competitiveK_isRowDiagDominant {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic) :
    (competitiveK A).IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff]
  intro i
  rw [competitiveK_offDiagRowSum_eq hA.nonneg i, competitiveK_apply_self, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (hA.le_one i i))]
  linarith [hA.rowSum_le_one i]

/-- Row dominance margin of `competitiveK A` for row-substochastic `A` equals `1 - ∑ j, A i j`. -/
theorem competitiveK_rowDomMargin {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic) (i : V) :
    (competitiveK A).rowDomMargin i = 1 - ∑ j, A i j := by
  rw [Matrix.rowDomMargin_def, competitiveK_apply_self, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (hA.le_one i i)),
    competitiveK_offDiagRowSum_eq hA.nonneg i]
  ring

end CompetitiveFintype

section CompetitiveVec

variable {V : Type*}

/-- The competitive affine drift vector `c i = 1 - A i i`. -/
def competitiveC (A : Matrix V V ℝ) (i : V) : ℝ := 1 - A i i

/-- Definitional expansion of `competitiveC`. -/
theorem competitiveC_def (A : Matrix V V ℝ) : competitiveC A = fun i ↦ 1 - A i i := by rfl

/-- Coordinate value of `competitiveC A`. -/
@[simp, grind =]
theorem competitiveC_apply (A : Matrix V V ℝ) (i : V) : competitiveC A i = 1 - A i i := by rfl

/-- When `A` is row-stochastic, `(1 / 2) • 1` is an equilibrium of `K x + c = 0`. -/
theorem competitiveK_mulVec_half_ones [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i, ∑ j, A i j = 1) :
    competitiveK A *ᵥ ((1 / 2 : ℝ) • (1 : V → ℝ)) + competitiveC A = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one, competitiveC_apply]
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ competitiveK A i j * (1 / 2 : ℝ))
    (Finset.mem_univ i)
  rw [← hsplit, competitiveK_apply_self]
  have hoff : ∑ j ∈ Finset.univ.erase i, competitiveK A i j * (1 / 2 : ℝ) =
      -((∑ j ∈ Finset.univ.erase i, A i j) * (1 / 2 : ℝ)) := by
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun j hj ↦ by
      rw [competitiveK_apply_ne A (Finset.mem_erase.mp hj).1.symm], Finset.sum_neg_distrib,
      neg_mul]
  have hrow : ∑ j ∈ Finset.univ.erase i, A i j = 1 - A i i := by
    linarith [Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i), hA i]
  rw [hoff, hrow]
  ring

/-- The competitive forcing vector `c_i = ∑ j, A i j - A i i + (1 - ∑ j, A i j) * q i`. -/
def competitiveForcingC [Fintype V] (A : Matrix V V ℝ) (q : V → ℝ) (i : V) : ℝ :=
  (∑ j, A i j) - A i i + (1 - ∑ j, A i j) * q i

/-- Definitional expansion of `competitiveForcingC`. -/
theorem competitiveForcingC_def [Fintype V] (A : Matrix V V ℝ) (q : V → ℝ) :
    competitiveForcingC A q = fun i ↦ (∑ j, A i j) - A i i + (1 - ∑ j, A i j) * q i := by rfl

/-- Coordinate value of `competitiveForcingC A q`. -/
@[simp, grind =]
theorem competitiveForcingC_apply [Fintype V] (A : Matrix V V ℝ) (q : V → ℝ) (i : V) :
    competitiveForcingC A q i = (∑ j, A i j) - A i i + (1 - ∑ j, A i j) * q i := by rfl

/-- When row `i` sums to `1`, `competitiveForcingC A q i` simplifies to `competitiveC A i`. -/
theorem competitiveForcingC_eq_competitiveC_of_rowSum [Fintype V] {A : Matrix V V ℝ} (q : V → ℝ)
    {i : V} (hrow : ∑ j, A i j = 1) : competitiveForcingC A q i = competitiveC A i := by
  simp [competitiveForcingC_apply, competitiveC_apply, hrow]

/-- Algebraic rewrite for one-step competitive forcing expectation in matrix-vector form. -/
theorem competitiveK_mulVec_add_forcingC [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (z q : V → ℝ) (i : V) :
    (competitiveK A *ᵥ z + competitiveForcingC A q) i + z i =
      A i i * z i + (∑ j ∈ Finset.univ.erase i, A i j * (1 - z j)) +
        (1 - ∑ j, A i j) * q i := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, competitiveForcingC_apply]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ competitiveK A i j * z j) (Finset.mem_univ i),
    competitiveK_apply_self]
  have hoff : ∑ j ∈ Finset.univ.erase i, competitiveK A i j * z j =
      -∑ j ∈ Finset.univ.erase i, A i j * z j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [competitiveK_apply_ne A (Finset.mem_erase.mp hj).1.symm, neg_mul]
  have hsum_split : (∑ j ∈ Finset.univ.erase i, A i j * (1 - z j)) =
      (∑ j ∈ Finset.univ.erase i, A i j) - ∑ j ∈ Finset.univ.erase i, A i j * z j := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  have hrow : ∑ j ∈ Finset.univ.erase i, A i j = (∑ j, A i j) - A i i := by
    linarith [Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)]
  rw [hoff, hsum_split, hrow]
  ring

end CompetitiveVec

section CooperativeCore

variable {V : Type*} [DecidableEq V]

/-- The cooperative drift matrix `K = A - I`. -/
def cooperativeK (A : Matrix V V ℝ) : Matrix V V ℝ := A - 1

/-- Definitional expansion of `cooperativeK`. -/
theorem cooperativeK_def (A : Matrix V V ℝ) : cooperativeK A = A - 1 := by rfl

/-- Diagonal entry `(cooperativeK A) i i = A i i - 1`. -/
@[simp, grind =]
theorem cooperativeK_apply_self (A : Matrix V V ℝ) (i : V) :
    cooperativeK A i i = A i i - 1 := by
  simp [cooperativeK_def, Matrix.sub_apply, Matrix.one_apply_eq]

/-- Off-diagonal entry `(cooperativeK A) i j = A i j` for `i ≠ j`. -/
@[simp, grind =]
theorem cooperativeK_apply_ne (A : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    cooperativeK A i j = A i j := by
  simp [cooperativeK_def, Matrix.sub_apply, Matrix.one_apply_ne hij]

/-- Off-diagonal adjacency of `cooperativeK A` agrees with `A.OffDiagAdj`. -/
theorem cooperativeK_offDiagAdj_iff (A : Matrix V V ℝ) (i j : V) :
    (cooperativeK A).OffDiagAdj i j ↔ A.OffDiagAdj i j := by
  by_cases hij : i = j
  · subst hij; simp [Matrix.offDiagAdj_iff]
  · simp [Matrix.offDiagAdj_iff, hij]

/-- Interaction digraph of `cooperativeK A` agrees with `interactionDigraph A`. -/
@[simp]
theorem interactionDigraph_cooperativeK (A : Matrix V V ℝ) :
    interactionDigraph (cooperativeK A) = interactionDigraph A := by
  ext i j
  simp only [interactionDigraph_def, cooperativeK_offDiagAdj_iff]

end CooperativeCore

section CooperativeFintype

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Diagonal entries of `cooperativeK A` are nonpositive for row-substochastic `A`. -/
theorem cooperativeK_diag_nonpos {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic) (i : V) :
    cooperativeK A i i ≤ 0 := by
  rw [cooperativeK_apply_self]; linarith [hA.le_one i i]

/-- Row `i` off-diagonal sum of `cooperativeK A` when `A` has nonnegative entries. -/
theorem cooperativeK_offDiagRowSum_eq {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (i : V) :
    (cooperativeK A).offDiagRowSum i = (∑ j, A i j) - A i i := by
  rw [Matrix.offDiagRowSum_def]
  have hsum : ∑ j ∈ Finset.univ.erase i, ‖cooperativeK A i j‖ =
      ∑ j ∈ Finset.univ.erase i, A i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [cooperativeK_apply_ne A (Finset.mem_erase.mp hj).1.symm, Real.norm_eq_abs,
      abs_of_nonneg (hA i j)]
  rw [hsum]
  linarith [Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)]

/-- For a row-substochastic matrix `A`, `cooperativeK A` is weakly row diagonally dominant. -/
theorem cooperativeK_isRowDiagDominant {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic) :
    (cooperativeK A).IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff]
  intro i
  rw [cooperativeK_offDiagRowSum_eq hA.nonneg i, cooperativeK_apply_self, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (hA.le_one i i))]
  linarith [hA.rowSum_le_one i]

/-- Row dominance margin of `cooperativeK A` for row-substochastic `A` equals `1 - ∑ j, A i j`. -/
theorem cooperativeK_rowDomMargin {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic) (i : V) :
    (cooperativeK A).rowDomMargin i = 1 - ∑ j, A i j := by
  rw [Matrix.rowDomMargin_def, cooperativeK_apply_self, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (hA.le_one i i)),
    cooperativeK_offDiagRowSum_eq hA.nonneg i]
  ring

/-- For row-stochastic `A`, `(cooperativeK A) *ᵥ 1 = 0`. -/
theorem cooperativeK_mulVec_one {A : Matrix V V ℝ} (hA : ∀ i, ∑ j, A i j = 1) :
    cooperativeK A *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  rw [cooperativeK_def, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct, hA i]

end CooperativeFintype

section CooperativeVec

variable {V : Type*} [Fintype V]

/-- The cooperative forcing vector `c_i = (1 - ∑ j, A i j) * q i`. -/
def cooperativeForcingC (A : Matrix V V ℝ) (q : V → ℝ) (i : V) : ℝ :=
  (1 - ∑ j, A i j) * q i

/-- Definitional expansion of `cooperativeForcingC`. -/
theorem cooperativeForcingC_def (A : Matrix V V ℝ) (q : V → ℝ) :
    cooperativeForcingC A q = fun i ↦ (1 - ∑ j, A i j) * q i := by rfl

/-- Coordinate value of `cooperativeForcingC A q`. -/
@[simp, grind =]
theorem cooperativeForcingC_apply (A : Matrix V V ℝ) (q : V → ℝ) (i : V) :
    cooperativeForcingC A q i = (1 - ∑ j, A i j) * q i := by rfl

/-- Algebraic rewrite for one-step cooperative forcing expectation in matrix-vector form. -/
theorem cooperativeK_mulVec_add_forcingC [DecidableEq V] (A : Matrix V V ℝ) (z q : V → ℝ)
    (i : V) :
    (cooperativeK A *ᵥ z + cooperativeForcingC A q) i + z i =
      (∑ j, A i j * z j) + (1 - ∑ j, A i j) * q i := by
  rw [Pi.add_apply, cooperativeK_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    cooperativeForcingC_apply, Matrix.mulVec, dotProduct]
  ring

end CooperativeVec

end DriftMatrices

/-! ### 3. Step-Size Conditions and Reinforced Stochastic Dynamics Predicates -/

section StepSizes

/-- Robbins–Monro step-size assumption in `(0, 1)`: `r n ∈ (0, 1)` for all `n`, `∑ r n = ∞`,
and `∑ r n ^ 2 < ∞`. -/
def IsStepSize (r : ℕ → ℝ) : Prop :=
  (∀ n, 0 < r n) ∧ (∀ n, r n < 1) ∧ IsRobbinsMonroStepSize r

/-- Characterization of `IsStepSize`. -/
@[simp, grind =]
theorem isStepSize_iff (r : ℕ → ℝ) :
    IsStepSize r ↔ (∀ n, 0 < r n) ∧ (∀ n, r n < 1) ∧ IsRobbinsMonroStepSize r := by rfl

/-- Strict positivity of step sizes. -/
theorem IsStepSize.pos {r : ℕ → ℝ} (hr : IsStepSize r) (n : ℕ) : 0 < r n := hr.1 n

/-- Upper bound `< 1` on step sizes. -/
theorem IsStepSize.lt_one {r : ℕ → ℝ} (hr : IsStepSize r) (n : ℕ) : r n < 1 := hr.2.1 n

/-- Underlying `IsRobbinsMonroStepSize` predicate. -/
theorem IsStepSize.robbinsMonro {r : ℕ → ℝ} (hr : IsStepSize r) : IsRobbinsMonroStepSize r :=
  hr.2.2

/-- Step sizes under `IsStepSize` tend to `0`. -/
theorem IsStepSize.tendsto_zero {r : ℕ → ℝ} (hr : IsStepSize r) : Tendsto r atTop (𝓝 0) :=
  hr.robbinsMonro.tendsto_zero

/-- The Polya-type urn step-size sequence `r_n = 1 / (m + n + 1)` for initial ball count `m`. -/
noncomputable def urnStepSize (m : ℕ) (n : ℕ) : ℝ :=
  1 / ((m : ℝ) + (n : ℝ) + 1)

/-- Definitional expansion of `urnStepSize`. -/
theorem urnStepSize_def (m : ℕ) :
    urnStepSize m = fun (n : ℕ) ↦ 1 / ((m : ℝ) + (n : ℝ) + 1) := by rfl

/-- Evaluation of `urnStepSize m n`. -/
@[simp, grind =]
theorem urnStepSize_apply (m n : ℕ) :
    urnStepSize m n = 1 / ((m : ℝ) + (n : ℝ) + 1) := by rfl

/-- For any positive initial ball count `1 ≤ m`, `urnStepSize m` satisfies `IsStepSize`. -/
theorem isStepSize_urnStepSize {m : ℕ} (hm : 1 ≤ m) : IsStepSize (urnStepSize m) := by
  have hm_real : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have heq : urnStepSize m = polyStepSize 1 ((m : ℝ) + 1) 1 := by
    ext n
    rw [urnStepSize_apply, polyStepSize_apply, Real.rpow_one]
    ring
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · rw [urnStepSize_apply]
    positivity
  · rw [urnStepSize_apply]
    exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · rw [heq]
    exact isRobbinsMonroStepSize_polyStepSize_one zero_lt_one (by positivity)

end StepSizes

section DynamicsPredicates

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

/-- Shared adaptedness, state bounds `[0, 1]`, `{0, 1}` innovations, and convex-combination update
for reinforced dynamics `Z (n + 1) i = (1 - r n) * Z n i + r n * Y (n + 1) i`. -/
def IsReinforcedBase (r : ℕ → ℝ) (ℱ : Filtration ℕ mΩ) (Z Y : ℕ → Ω → V → ℝ) : Prop :=
  (∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ Z 0 ω i)) ∧
  (∀ n i, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y (n + 1) ω i)) ∧
  (∀ ω i, Z 0 ω i ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ n ω i, Y (n + 1) ω i = 0 ∨ Y (n + 1) ω i = 1) ∧
  (∀ n ω i, Z (n + 1) ω i = (1 - r n) * Z n ω i + r n * Y (n + 1) ω i)

/-- Characterization of `IsReinforcedBase`. -/
@[simp, grind =]
theorem isReinforcedBase_iff (r : ℕ → ℝ) (ℱ : Filtration ℕ mΩ) (Z Y : ℕ → Ω → V → ℝ) :
    IsReinforcedBase r ℱ Z Y ↔
      (∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ Z 0 ω i)) ∧
      (∀ n i, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y (n + 1) ω i)) ∧
      (∀ ω i, Z 0 ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n ω i, Y (n + 1) ω i = 0 ∨ Y (n + 1) ω i = 1) ∧
      (∀ n ω i, Z (n + 1) ω i = (1 - r n) * Z n ω i + r n * Y (n + 1) ω i) := by rfl

/-- Every coordinate `Z n ω i` is strongly `ℱ n`-measurable under `IsReinforcedBase`. -/
theorem IsReinforcedBase.stronglyMeasurable_Z {r : ℕ → ℝ} {ℱ : Filtration ℕ mΩ}
    {Z Y : ℕ → Ω → V → ℝ} (h : IsReinforcedBase r ℱ Z Y) (n : ℕ) (i : V) :
    StronglyMeasurable[ℱ n] (fun ω ↦ Z n ω i) := by
  induction n with
  | zero => exact h.1 i
  | succ n ih =>
    have hZ : (fun ω ↦ Z (n + 1) ω i) =
        fun ω ↦ (1 - r n) * Z n ω i + r n * Y (n + 1) ω i :=
      funext fun ω ↦ h.2.2.2.2 n ω i
    rw [hZ]
    exact ((ih.mono (ℱ.mono (Nat.le_succ n))).const_mul _).add
      ((h.2.1 n i).const_mul _)

/-- Innovations `Y (n + 1) ω i` lie in `[0, 1]`. -/
theorem IsReinforcedBase.Y_mem_Icc {r : ℕ → ℝ} {ℱ : Filtration ℕ mΩ}
    {Z Y : ℕ → Ω → V → ℝ} (h : IsReinforcedBase r ℱ Z Y) (n : ℕ) (ω : Ω) (i : V) :
    Y (n + 1) ω i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases h.2.2.2.1 n ω i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every coordinate `Z n ω i` remains in `[0, 1]` for all `n`, `ω`, `i`. -/
theorem IsReinforcedBase.Z_mem_Icc {r : ℕ → ℝ} (hr : IsStepSize r) {ℱ : Filtration ℕ mΩ}
    {Z Y : ℕ → Ω → V → ℝ} (h : IsReinforcedBase r ℱ Z Y) (n : ℕ) (ω : Ω) (i : V) :
    Z n ω i ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact h.2.2.1 ω i
  | succ n ih =>
    rw [h.2.2.2.2 n ω i]
    have hr0 : 0 ≤ 1 - r n := sub_nonneg.mpr (hr.lt_one n).le
    have hrn : 0 ≤ r n := (hr.pos n).le
    have hY := h.Y_mem_Icc n ω i
    exact ⟨add_nonneg (mul_nonneg hr0 ih.1) (mul_nonneg hrn hY.1), by nlinarith [ih.2, hY.2]⟩

/-- Competitive reinforced stochastic dynamics without external forcing. -/
def IsCompetitiveDynamics [Fintype V] [DecidableEq V] (r : ℕ → ℝ) (A : Matrix V V ℝ)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Z Y : ℕ → Ω → V → ℝ) : Prop :=
  IsReinforcedBase r ℱ Z Y ∧
    ∀ n i, P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P]
      fun ω ↦ A i i * Z n ω i + ∑ j ∈ Finset.univ.erase i, A i j * (1 - Z n ω j)

/-- Characterization of `IsCompetitiveDynamics`. -/
@[simp, grind =]
theorem isCompetitiveDynamics_iff [Fintype V] [DecidableEq V] (r : ℕ → ℝ) (A : Matrix V V ℝ)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Z Y : ℕ → Ω → V → ℝ) :
    IsCompetitiveDynamics r A ℱ P Z Y ↔
      IsReinforcedBase r ℱ Z Y ∧
      ∀ n i, P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P]
        fun ω ↦ A i i * Z n ω i + ∑ j ∈ Finset.univ.erase i, A i j * (1 - Z n ω j) := by rfl

/-- Cooperative reinforced stochastic dynamics without external forcing. -/
def IsCooperativeDynamics [Fintype V] (r : ℕ → ℝ) (A : Matrix V V ℝ) (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) (Z Y : ℕ → Ω → V → ℝ) : Prop :=
  IsReinforcedBase r ℱ Z Y ∧
    ∀ n i, P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P] fun ω ↦ ∑ j, A i j * Z n ω j

/-- Characterization of `IsCooperativeDynamics`. -/
@[simp, grind =]
theorem isCooperativeDynamics_iff [Fintype V] (r : ℕ → ℝ) (A : Matrix V V ℝ)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Z Y : ℕ → Ω → V → ℝ) :
    IsCooperativeDynamics r A ℱ P Z Y ↔
      IsReinforcedBase r ℱ Z Y ∧
      ∀ n i, P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P] fun ω ↦ ∑ j, A i j * Z n ω j := by rfl

/-- Competitive reinforced stochastic dynamics with adapted forcing `(q n)` in `[0, 1]`. -/
def IsCompetitiveForcingDynamics [Fintype V] [DecidableEq V] (r : ℕ → ℝ) (A : Matrix V V ℝ)
    (q : ℕ → Ω → V → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Z Y : ℕ → Ω → V → ℝ) : Prop :=
  IsReinforcedBase r ℱ Z Y ∧
    (∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω i)) ∧
    (∀ n ω i, q n ω i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ n i, P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P]
      fun ω ↦ A i i * Z n ω i + (∑ j ∈ Finset.univ.erase i, A i j * (1 - Z n ω j)) +
        (1 - ∑ j, A i j) * q n ω i

/-- Characterization of `IsCompetitiveForcingDynamics`. -/
@[simp, grind =]
theorem isCompetitiveForcingDynamics_iff [Fintype V] [DecidableEq V] (r : ℕ → ℝ)
    (A : Matrix V V ℝ) (q : ℕ → Ω → V → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (Z Y : ℕ → Ω → V → ℝ) :
    IsCompetitiveForcingDynamics r A q ℱ P Z Y ↔
      IsReinforcedBase r ℱ Z Y ∧
      (∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω i)) ∧
      (∀ n ω i, q n ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ n i, P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P]
        fun ω ↦ A i i * Z n ω i + (∑ j ∈ Finset.univ.erase i, A i j * (1 - Z n ω j)) +
          (1 - ∑ j, A i j) * q n ω i := by rfl

/-- Cooperative reinforced stochastic dynamics with adapted forcing `(q n)` in `[0, 1]`. -/
def IsCooperativeForcingDynamics [Fintype V] (r : ℕ → ℝ) (A : Matrix V V ℝ)
    (q : ℕ → Ω → V → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Z Y : ℕ → Ω → V → ℝ) : Prop :=
  IsReinforcedBase r ℱ Z Y ∧
    (∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω i)) ∧
    (∀ n ω i, q n ω i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ n i, P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P]
      fun ω ↦ (∑ j, A i j * Z n ω j) + (1 - ∑ j, A i j) * q n ω i

/-- Characterization of `IsCooperativeForcingDynamics`. -/
@[simp, grind =]
theorem isCooperativeForcingDynamics_iff [Fintype V] (r : ℕ → ℝ) (A : Matrix V V ℝ)
    (q : ℕ → Ω → V → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Z Y : ℕ → Ω → V → ℝ) :
    IsCooperativeForcingDynamics r A q ℱ P Z Y ↔
      IsReinforcedBase r ℱ Z Y ∧
      (∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω i)) ∧
      (∀ n ω i, q n ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ n i, P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P]
        fun ω ↦ (∑ j, A i j * Z n ω j) + (1 - ∑ j, A i j) * q n ω i := by rfl

/-- Mixed-attitude reinforced stochastic dynamics where each agent `i` interacts either
competitively (`att i = .competitive`) or cooperatively (`att i = .cooperative`). -/
def IsMixedDynamics [Fintype V] [DecidableEq V] (r : ℕ → ℝ) (A : Matrix V V ℝ)
    (att : V → Attitude) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Z Y : ℕ → Ω → V → ℝ) : Prop :=
  IsReinforcedBase r ℱ Z Y ∧
    ∀ n i, match att i with
      | .competitive =>
          P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P]
            fun ω ↦ A i i * Z n ω i + ∑ j ∈ Finset.univ.erase i, A i j * (1 - Z n ω j)
      | .cooperative =>
          P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P] fun ω ↦ ∑ j, A i j * Z n ω j

/-- Characterization of `IsMixedDynamics`. -/
@[simp, grind =]
theorem isMixedDynamics_iff [Fintype V] [DecidableEq V] (r : ℕ → ℝ) (A : Matrix V V ℝ)
    (att : V → Attitude) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Z Y : ℕ → Ω → V → ℝ) :
    IsMixedDynamics r A att ℱ P Z Y ↔
      IsReinforcedBase r ℱ Z Y ∧
      ∀ n i, match att i with
        | .competitive =>
            P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P]
              fun ω ↦ A i i * Z n ω i + ∑ j ∈ Finset.univ.erase i, A i j * (1 - Z n ω j)
        | .cooperative =>
            P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P] fun ω ↦ ∑ j, A i j * Z n ω j := by rfl

/-- `IsMixedDynamics` with constant `.competitive` attitude is `IsCompetitiveDynamics`. -/
theorem isMixedDynamics_const_competitive_iff [Fintype V] [DecidableEq V] (r : ℕ → ℝ)
    (A : Matrix V V ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Z Y : ℕ → Ω → V → ℝ) :
    IsMixedDynamics r A (fun _ ↦ .competitive) ℱ P Z Y ↔ IsCompetitiveDynamics r A ℱ P Z Y := by
  rfl

/-- `IsMixedDynamics` with constant `.cooperative` attitude is `IsCooperativeDynamics`. -/
theorem isMixedDynamics_const_cooperative_iff [Fintype V] [DecidableEq V] (r : ℕ → ℝ)
    (A : Matrix V V ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Z Y : ℕ → Ω → V → ℝ) :
    IsMixedDynamics r A (fun _ ↦ .cooperative) ℱ P Z Y ↔ IsCooperativeDynamics r A ℱ P Z Y := by
  rfl

/-- Conditional uncorrelatedness of distinct agent innovations `Y (n + 1) · i` and
`Y (n + 1) · j` (`i ≠ j`) given `ℱ n`, needed for non-degeneracy of limiting distributions. -/
def IsCondUncorrelated (Y : ℕ → Ω → V → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop :=
  ∀ n (i j : V), i ≠ j →
    P[fun ω ↦ (Y (n + 1) ω i - P[fun ω' ↦ Y (n + 1) ω' i | ℱ n] ω) *
        (Y (n + 1) ω j - P[fun ω' ↦ Y (n + 1) ω' j | ℱ n] ω) | ℱ n] =ᵐ[P] 0

/-- Characterization of `IsCondUncorrelated`. -/
@[simp, grind =]
theorem isCondUncorrelated_iff (Y : ℕ → Ω → V → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    IsCondUncorrelated Y ℱ P ↔
      ∀ n (i j : V), i ≠ j →
        P[fun ω ↦ (Y (n + 1) ω i - P[fun ω' ↦ Y (n + 1) ω' i | ℱ n] ω) *
            (Y (n + 1) ω j - P[fun ω' ↦ Y (n + 1) ω' j | ℱ n] ω) | ℱ n] =ᵐ[P] 0 := by rfl

end DynamicsPredicates

end Papers.arxiv_2509_13493
