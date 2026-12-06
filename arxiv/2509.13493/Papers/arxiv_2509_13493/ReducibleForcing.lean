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

public import PaperLib.Combinatorics.Digraph.Components
public import Papers.arxiv_2509_13493.Defs
public import Papers.arxiv_2509_13493.GraphHierarchy

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Class-Restricted Subprocesses and Inter-Class Forcing Reductions

This module introduces finite-subtype principal and inter-class block submatrices
`finsetDiagBlock` and `finsetInfluenceBlock`, class-restricted state subprocesses `finsetState`,
and guarded normalized forcing inputs `finsetCompetitiveForcing` and `finsetCooperativeForcing`
together with their `[0, 1]` bounds, adaptedness, convergence transfer, level-sum algebraic
identities, and reductions of `IsMixedDynamics` to class-level irreducible and forced dynamics,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_13493.finsetDiagBlock`,
  `Papers.arxiv_2509_13493.finsetInfluenceBlock`,
  `Papers.arxiv_2509_13493.finsetState`: finite-subtype block submatrices and restricted
  trajectories on a subset `S : Finset V`.
- `Papers.arxiv_2509_13493.finsetCompetitiveForcing`,
  `Papers.arxiv_2509_13493.finsetCooperativeForcing`: guarded normalized forcing inputs exerted on
  `S` by agents outside `S`.
- `Papers.arxiv_2509_13493.isStochasticMatrix_finsetDiagBlock_of_level_zero`,
  `Papers.arxiv_2509_13493.isRowSubstochastic_and_taussky_finsetDiagBlock_of_level_succ`:
  stochasticity, irreducibility, and Taussky reachability on `C.finset`.
- `Papers.arxiv_2509_13493.competitiveForcingC_finsetCompetitiveForcing_eq`,
  `Papers.arxiv_2509_13493.cooperativeForcingC_finsetCooperativeForcing_eq`: algebraic match
  between `competitiveForcingC`/`cooperativeForcingC` and the hierarchical level sums.
- `Papers.arxiv_2509_13493.isCompetitiveDynamics_finsetState_of_level_zero`,
  `Papers.arxiv_2509_13493.isCooperativeDynamics_finsetState_of_level_zero`,
  `Papers.arxiv_2509_13493.isCompetitiveForcingDynamics_finsetState`,
  `Papers.arxiv_2509_13493.isCooperativeForcingDynamics_finsetState`: reduction of
  `IsMixedDynamics` on any uniform-attitude class `C`.

## Source correspondence

- `Main-arxiv.tex` (`arXiv:2509.13493`, Section
  `\label{sec:reducble_graph}`, equations `\eqref{EQNz}`–`\eqref{EQNmcooperative}` at lines
  515–548 and the inductive reduction arguments at lines 571–576).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2509_13493

/-! ### 1. Finite-Subtype Class Blocks and Structural Properties -/

section FinsetBlocks

variable {V : Type*}

/-- Principal diagonal block submatrix `A_{S, S}` restricted to `S : Finset V`, carrying
canonical `Fintype` and `DecidableEq` instances on `S`. -/
def finsetDiagBlock (A : Matrix V V ℝ) (S : Finset V) : Matrix S S ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `finsetDiagBlock`. -/
theorem finsetDiagBlock_def (A : Matrix V V ℝ) (S : Finset V) :
    finsetDiagBlock A S = A.submatrix Subtype.val Subtype.val := by rfl

/-- Entrywise evaluation of `finsetDiagBlock A S`. -/
@[simp, grind =]
theorem finsetDiagBlock_apply (A : Matrix V V ℝ) (S : Finset V) (i j : S) :
    finsetDiagBlock A S i j = A i.1 j.1 := by rfl

/-- Off-diagonal influence block submatrix `B_{T, S} = (A_{i, j})_{i ∈ T, j ∈ S}` on finite
vertex sets `T, S : Finset V`. -/
def finsetInfluenceBlock (A : Matrix V V ℝ) (T S : Finset V) : Matrix T S ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `finsetInfluenceBlock`. -/
theorem finsetInfluenceBlock_def (A : Matrix V V ℝ) (T S : Finset V) :
    finsetInfluenceBlock A T S = A.submatrix Subtype.val Subtype.val := by rfl

/-- Entrywise evaluation of `finsetInfluenceBlock A T S`. -/
@[simp, grind =]
theorem finsetInfluenceBlock_apply (A : Matrix V V ℝ) (T S : Finset V) (i : T) (j : S) :
    finsetInfluenceBlock A T S i j = A i.1 j.1 := by rfl

/-- Canonical equivalence between `C.finset` and `C.carrier` for an SCC `C`. -/
def sccFinsetEquivCarrier [Fintype V] {D : Digraph V} (C : D.SCC) : C.finset ≃ C.carrier where
  toFun x := ⟨x.1, Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp x.2)⟩
  invFun x := ⟨x.1, Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp x.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- On a strongly connected component `C`, `interactionDigraph (finsetDiagBlock A C.finset)` is
strongly connected. -/
theorem isStronglyConnected_interactionDigraph_finsetDiagBlock [Fintype V] (A : Matrix V V ℝ)
    (C : (interactionDigraph A).SCC) :
    (interactionDigraph (finsetDiagBlock A C.finset)).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro ⟨u, hu⟩ ⟨v, hv⟩
  have huc : u ∈ C.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp hu)
  have hvc : v ∈ C.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp hv)
  have hind := Digraph.isStronglyConnected_iff_forall_reflTransGen.mp
    (isStronglyConnected_interactionDigraph_diagBlock A C) ⟨u, huc⟩ ⟨v, hvc⟩
  have hmap : ∀ {x y : C.carrier},
      Relation.ReflTransGen (interactionDigraph (diagBlock A C.carrier)).Adj x y →
      Relation.ReflTransGen (interactionDigraph (finsetDiagBlock A C.finset)).Adj
        ((sccFinsetEquivCarrier C).symm x) ((sccFinsetEquivCarrier C).symm y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine ih.tail ?_
      rw [interactionDigraph_adj, diagBlock_apply] at hbc
      rw [interactionDigraph_adj, finsetDiagBlock_apply]
      exact ⟨fun hEq ↦ hbc.1 ((sccFinsetEquivCarrier C).symm.injective hEq), hbc.2⟩
  exact hmap hind

/-- Rewrites a sum over `S : Finset V` as a sum over `S` as a `Finset V`. -/
private lemma sum_coe_finset_eq (S : Finset V) (g : V → ℝ) :
    (∑ j : S, g j.1) = ∑ j ∈ S, g j := by
  exact Finset.sum_coe_sort S g

/-- For a row-stochastic matrix `A` and any closed class `C` of level `0`,
`finsetDiagBlock A C.finset` is row-stochastic and has a strongly connected interaction digraph. -/
theorem isStochasticMatrix_finsetDiagBlock_of_level_zero [Fintype V] {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) {C : (interactionDigraph A).SCC}
    (hC : C ∈ sccAtLevel (interactionDigraph A) 0) :
    IsStochasticMatrix (finsetDiagBlock A C.finset) ∧
      (interactionDigraph (finsetDiagBlock A C.finset)).IsStronglyConnected := by
  classical
  refine ⟨(ProbabilityTheory.isStochasticMatrix_iff _).mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩,
    isStronglyConnected_interactionDigraph_finsetDiagBlock A C⟩
  · exact hA.nonneg i.1 j.1
  · simp_rw [finsetDiagBlock_apply, sum_coe_finset_eq]
    have hclosed := mem_sccAtLevel_zero_iff_closed.mp hC
    have hiC : i.1 ∈ C.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp i.2)
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
      (· ∈ C.finset) (fun j ↦ A i.1 j)
    have hin : Finset.univ.filter (· ∈ C.finset) = C.finset := by
      ext j; simp
    have hout : ∑ j ∈ Finset.univ.filter (· ∉ C.finset), A i.1 j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hclosed i.1 hiC j fun hc ↦
        (Finset.mem_filter.mp hj).2 (Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hc))
    rw [hin, hout, add_zero] at hsplit
    exact hsplit.trans (hA.row_sum i.1)

/-- For a row-stochastic matrix `A` and any class `C` of level `m + 1`, `finsetDiagBlock A C.finset`
is row-substochastic, strongly connected, has a strictly substochastic row, and satisfies Taussky's
reachability condition. -/
theorem isRowSubstochastic_and_taussky_finsetDiagBlock_of_level_succ [Fintype V] {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) {m : ℕ} {C : (interactionDigraph A).SCC}
    (hC : C ∈ sccAtLevel (interactionDigraph A) (m + 1)) :
    (finsetDiagBlock A C.finset).IsRowSubstochastic ∧
      (interactionDigraph (finsetDiagBlock A C.finset)).IsStronglyConnected ∧
      (∃ h : C.finset, ∑ j : C.finset, finsetDiagBlock A C.finset h j < 1) ∧
      (∀ u : C.finset, ∃ h : C.finset,
        Relation.ReflTransGen (interactionDigraph (finsetDiagBlock A C.finset)).Adj u h ∧
          ∑ j : C.finset, finsetDiagBlock A C.finset h j < 1) := by
  classical
  have hsub : (finsetDiagBlock A C.finset).IsRowSubstochastic := by
    rw [Matrix.isRowSubstochastic_iff]
    refine ⟨fun i j ↦ hA.nonneg i.1 j.1, fun i ↦ ?_⟩
    simp_rw [finsetDiagBlock_apply, sum_coe_finset_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C.finset)
      fun j _ _ ↦ hA.nonneg i.1 j).trans_eq (hA.row_sum i.1)
  have hconn := isStronglyConnected_interactionDigraph_finsetDiagBlock A C
  obtain ⟨_, i₀, hi₀, C', _, hne, j₀, hj₀, hpos⟩ :=
    (mem_sccAtLevel_succ_iff_pos hA.nonneg).mp hC
  have hi₀_fin : i₀ ∈ C.finset := Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hi₀)
  have hj₀_not : j₀ ∉ C.finset := fun hmem ↦
    Set.disjoint_left.mp (Digraph.SCC.disjoint_carrier_of_ne hne) hj₀
      (Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp hmem))
  let h₀ : C.finset := ⟨i₀, hi₀_fin⟩
  have hstrict : ∑ j : C.finset, finsetDiagBlock A C.finset h₀ j < 1 := by
    simp_rw [finsetDiagBlock_apply, sum_coe_finset_eq]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
      (· ∈ C.finset) (fun j ↦ A i₀ j)
    have hin : Finset.univ.filter (· ∈ C.finset) = C.finset := by ext j; simp
    have hle_out : A i₀ j₀ ≤ ∑ j ∈ Finset.univ.filter (· ∉ C.finset), A i₀ j :=
      Finset.single_le_sum (fun j _ ↦ hA.nonneg i₀ j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_not⟩)
    rw [hin] at hsplit
    linarith [hA.row_sum i₀]
  exact ⟨hsub, hconn, ⟨h₀, hstrict⟩, fun u ↦ ⟨h₀, hconn.reflTransGen u h₀, hstrict⟩⟩

/-- Action of `finsetInfluenceBlock A C.finset C'.finset` on restricted `f : V → ℝ` equals the
sum over `C'.finset`. -/
theorem finsetInfluenceBlock_mulVec_apply [Fintype V] (A : Matrix V V ℝ)
    (T : Finset V) (C' : (interactionDigraph A).SCC) (f : V → ℝ) (i : T) :
    (finsetInfluenceBlock A T C'.finset *ᵥ (fun j : C'.finset ↦ f j.1)) i =
      ∑ j ∈ C'.finset, A i.1 j * f j := by
  classical
  simp only [Matrix.mulVec, dotProduct, finsetInfluenceBlock_apply]
  exact sum_coe_finset_eq C'.finset (fun j ↦ A i.1 j * f j)

end FinsetBlocks

/-! ### 2. Class-Restricted State and Guarded Forcing Inputs -/

section SubprocessForcing

variable {Ω V : Type*}

/-- State or innovation process restricted to a finite subset `S : Finset V` of agents. -/
def finsetState (Z : ℕ → Ω → V → ℝ) (S : Finset V) (n : ℕ) (ω : Ω) (i : S) : ℝ :=
  Z n ω i.1

/-- Definitional expansion of `finsetState`. -/
theorem finsetState_def (Z : ℕ → Ω → V → ℝ) (S : Finset V) :
    finsetState Z S = fun n ω i ↦ Z n ω i.1 := by rfl

/-- Coordinate evaluation of `finsetState`. -/
@[simp, grind =]
theorem finsetState_apply (Z : ℕ → Ω → V → ℝ) (S : Finset V) (n : ℕ) (ω : Ω) (i : S) :
    finsetState Z S n ω i = Z n ω i.1 := by rfl

/-- Guarded normalized competitive forcing input `q^{(S)}_n(i)` exerted on `i ∈ S` by agents
outside `S`, defined as `0` when the internal row sum `∑ j : S, finsetDiagBlock A S i j`
equals `1`. -/
noncomputable def finsetCompetitiveForcing [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (S : Finset V) (Z : ℕ → Ω → V → ℝ) (n : ℕ) (ω : Ω) (i : S) : ℝ :=
  if 1 - ∑ j : S, finsetDiagBlock A S i j = 0 then 0
  else (∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j * (1 - Z n ω j)) /
    (1 - ∑ j : S, finsetDiagBlock A S i j)

/-- Definitional expansion of `finsetCompetitiveForcing`. -/
theorem finsetCompetitiveForcing_def [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (S : Finset V) (Z : ℕ → Ω → V → ℝ) :
    finsetCompetitiveForcing A S Z = fun n ω i ↦
      if 1 - ∑ j : S, finsetDiagBlock A S i j = 0 then 0
      else (∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j * (1 - Z n ω j)) /
        (1 - ∑ j : S, finsetDiagBlock A S i j) := by rfl

/-- Coordinate evaluation of `finsetCompetitiveForcing`. -/
@[simp, grind =]
theorem finsetCompetitiveForcing_apply [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (S : Finset V) (Z : ℕ → Ω → V → ℝ) (n : ℕ) (ω : Ω) (i : S) :
    finsetCompetitiveForcing A S Z n ω i =
      if 1 - ∑ j : S, finsetDiagBlock A S i j = 0 then 0
      else (∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j * (1 - Z n ω j)) /
        (1 - ∑ j : S, finsetDiagBlock A S i j) := by rfl

/-- Guarded normalized cooperative forcing input `q^{(S)}_n(i)` exerted on `i ∈ S` by agents
outside `S`, defined as `0` when the internal row sum `∑ j : S, finsetDiagBlock A S i j`
equals `1`. -/
noncomputable def finsetCooperativeForcing [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (S : Finset V) (Z : ℕ → Ω → V → ℝ) (n : ℕ) (ω : Ω) (i : S) : ℝ :=
  if 1 - ∑ j : S, finsetDiagBlock A S i j = 0 then 0
  else (∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j * Z n ω j) /
    (1 - ∑ j : S, finsetDiagBlock A S i j)

/-- Definitional expansion of `finsetCooperativeForcing`. -/
theorem finsetCooperativeForcing_def [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (S : Finset V) (Z : ℕ → Ω → V → ℝ) :
    finsetCooperativeForcing A S Z = fun n ω i ↦
      if 1 - ∑ j : S, finsetDiagBlock A S i j = 0 then 0
      else (∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j * Z n ω j) /
        (1 - ∑ j : S, finsetDiagBlock A S i j) := by rfl

/-- Coordinate evaluation of `finsetCooperativeForcing`. -/
@[simp, grind =]
theorem finsetCooperativeForcing_apply [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (S : Finset V) (Z : ℕ → Ω → V → ℝ) (n : ℕ) (ω : Ω) (i : S) :
    finsetCooperativeForcing A S Z n ω i =
      if 1 - ∑ j : S, finsetDiagBlock A S i j = 0 then 0
      else (∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j * Z n ω j) /
        (1 - ∑ j : S, finsetDiagBlock A S i j) := by rfl

private lemma sum_compl_finset_eq_one_sub_finsetDiagBlock [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A) (S : Finset V) (i : S) :
    ∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j = 1 - ∑ j : S, finsetDiagBlock A S i j := by
  have hsub : (∑ j : S, finsetDiagBlock A S i j) = ∑ j ∈ Finset.univ.filter (· ∈ S), A i.1 j := by
    simp_rw [finsetDiagBlock_apply, sum_coe_finset_eq]
    congr 1; ext j; simp
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ S)
    (fun j ↦ A i.1 j)
  have hnot :
      Finset.univ.filter (fun j : V ↦ j ∉ S) = Finset.univ.filter (fun j : V ↦ ¬ j ∈ S) := rfl
  rw [hnot, hsub]
  linarith [hA.row_sum i.1]

/-- For any stochastic matrix `A` and `S : Finset V`, multiplying the residual weight
`1 - ∑ j : S, finsetDiagBlock A S i j` by `finsetCompetitiveForcing A S Z n ω i` recovers
`∑ j ∉ S, A i.1 j * (1 - Z n ω j)`. -/
theorem one_sub_finsetDiagBlock_mul_finsetCompetitiveForcing [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A) (S : Finset V) (Z : ℕ → Ω → V → ℝ)
    (n : ℕ) (ω : Ω) (i : S) :
    (1 - ∑ j : S, finsetDiagBlock A S i j) * finsetCompetitiveForcing A S Z n ω i =
      ∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j * (1 - Z n ω j) := by
  rw [finsetCompetitiveForcing_apply]
  split_ifs with h0
  · rw [h0, zero_mul]
    have hsum_out : ∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j = 0 := by
      rw [sum_compl_finset_eq_one_sub_finsetDiagBlock hA S i]; exact h0
    have hA_out : ∀ j ∈ Finset.univ.filter (· ∉ S), A i.1 j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hA.nonneg i.1 j).mp hsum_out
    exact (Finset.sum_eq_zero fun j hj ↦ by rw [hA_out j hj, zero_mul]).symm
  · exact mul_div_cancel₀ _ h0

/-- For any stochastic matrix `A` and `S : Finset V`, multiplying the residual weight
`1 - ∑ j : S, finsetDiagBlock A S i j` by `finsetCooperativeForcing A S Z n ω i` recovers
`∑ j ∉ S, A i.1 j * Z n ω j`. -/
theorem one_sub_finsetDiagBlock_mul_finsetCooperativeForcing [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A) (S : Finset V) (Z : ℕ → Ω → V → ℝ)
    (n : ℕ) (ω : Ω) (i : S) :
    (1 - ∑ j : S, finsetDiagBlock A S i j) * finsetCooperativeForcing A S Z n ω i =
      ∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j * Z n ω j := by
  rw [finsetCooperativeForcing_apply]
  split_ifs with h0
  · rw [h0, zero_mul]
    have hsum_out : ∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j = 0 := by
      rw [sum_compl_finset_eq_one_sub_finsetDiagBlock hA S i]; exact h0
    have hA_out : ∀ j ∈ Finset.univ.filter (· ∉ S), A i.1 j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hA.nonneg i.1 j).mp hsum_out
    exact (Finset.sum_eq_zero fun j hj ↦ by rw [hA_out j hj, zero_mul]).symm
  · exact mul_div_cancel₀ _ h0

/-- Whenever `Z n ω j ∈ [0, 1]` for all `j : V`, `finsetCompetitiveForcing A S Z n ω i ∈ [0, 1]`. -/
theorem finsetCompetitiveForcing_mem_Icc [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) (S : Finset V) {Z : ℕ → Ω → V → ℝ}
    (hZ : ∀ n ω j, Z n ω j ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (ω : Ω) (i : S) :
    finsetCompetitiveForcing A S Z n ω i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [finsetCompetitiveForcing_apply]
  split_ifs with h0
  · exact ⟨le_refl 0, zero_le_one⟩
  · have hden_eq : 1 - ∑ j : S, finsetDiagBlock A S i j =
        ∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j :=
      (sum_compl_finset_eq_one_sub_finsetDiagBlock hA S i).symm
    have hden_pos : 0 < 1 - ∑ j : S, finsetDiagBlock A S i j :=
      lt_of_le_of_ne (hden_eq ▸ Finset.sum_nonneg fun j _ ↦ hA.nonneg i.1 j) (Ne.symm h0)
    have hnum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j * (1 - Z n ω j) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg i.1 j) (sub_nonneg.mpr (hZ n ω j).2)
    have hnum_le : ∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j * (1 - Z n ω j) ≤
        1 - ∑ j : S, finsetDiagBlock A S i j := by
      rw [hden_eq]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hA.nonneg i.1 j) ?_
      linarith [(hZ n ω j).1]
    exact ⟨div_nonneg hnum_nn hden_pos.le, (div_le_one hden_pos).mpr hnum_le⟩

/-- Whenever `Z n ω j ∈ [0, 1]` for all `j : V`, `finsetCooperativeForcing A S Z n ω i ∈ [0, 1]`. -/
theorem finsetCooperativeForcing_mem_Icc [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) (S : Finset V) {Z : ℕ → Ω → V → ℝ}
    (hZ : ∀ n ω j, Z n ω j ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (ω : Ω) (i : S) :
    finsetCooperativeForcing A S Z n ω i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [finsetCooperativeForcing_apply]
  split_ifs with h0
  · exact ⟨le_refl 0, zero_le_one⟩
  · have hden_eq : 1 - ∑ j : S, finsetDiagBlock A S i j =
        ∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j :=
      (sum_compl_finset_eq_one_sub_finsetDiagBlock hA S i).symm
    have hden_pos : 0 < 1 - ∑ j : S, finsetDiagBlock A S i j :=
      lt_of_le_of_ne (hden_eq ▸ Finset.sum_nonneg fun j _ ↦ hA.nonneg i.1 j) (Ne.symm h0)
    have hnum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j * Z n ω j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg i.1 j) (hZ n ω j).1
    have hnum_le : ∑ j ∈ Finset.univ.filter (· ∉ S), A i.1 j * Z n ω j ≤
        1 - ∑ j : S, finsetDiagBlock A S i j := by
      rw [hden_eq]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hA.nonneg i.1 j) (hZ n ω j).2
    exact ⟨div_nonneg hnum_nn hden_pos.le, (div_le_one hden_pos).mpr hnum_le⟩

/-- Adaptedness of `finsetCompetitiveForcing A S Z` under `IsReinforcedBase`. -/
theorem stronglyMeasurable_finsetCompetitiveForcing [Fintype V] [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {r : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hbase : IsReinforcedBase r ℱ Z Y) (A : Matrix V V ℝ) (S : Finset V) (n : ℕ) (i : S) :
    StronglyMeasurable[ℱ n] (fun ω ↦ finsetCompetitiveForcing A S Z n ω i) := by
  simp_rw [finsetCompetitiveForcing_apply]
  by_cases h0 : 1 - ∑ j : S, finsetDiagBlock A S i j = 0
  · simp only [h0, ↓reduceIte]; exact stronglyMeasurable_const
  · simp only [h0, ↓reduceIte]
    simp_rw [div_eq_mul_inv]
    exact StronglyMeasurable.mul_const (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (stronglyMeasurable_const.sub (hbase.stronglyMeasurable_Z n j)).const_mul _) _

/-- Adaptedness of `finsetCooperativeForcing A S Z` under `IsReinforcedBase`. -/
theorem stronglyMeasurable_finsetCooperativeForcing [Fintype V] [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {r : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hbase : IsReinforcedBase r ℱ Z Y) (A : Matrix V V ℝ) (S : Finset V) (n : ℕ) (i : S) :
    StronglyMeasurable[ℱ n] (fun ω ↦ finsetCooperativeForcing A S Z n ω i) := by
  simp_rw [finsetCooperativeForcing_apply]
  by_cases h0 : 1 - ∑ j : S, finsetDiagBlock A S i j = 0
  · simp only [h0, ↓reduceIte]; exact stronglyMeasurable_const
  · simp only [h0, ↓reduceIte]
    simp_rw [div_eq_mul_inv]
    exact StronglyMeasurable.mul_const (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (hbase.stronglyMeasurable_Z n j).const_mul _) _

/-- Lower-level convergence implies convergence of `finsetCompetitiveForcing A C.finset Z`. -/
theorem tendsto_finsetCompetitiveForcing_of_lower_tendsto [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (C : (interactionDigraph A).SCC) {Z : ℕ → Ω → V → ℝ} {zLim : V → ℝ}
    {ω : Ω}
    (hlow : ∀ j : V,
      sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j) <
        sccLevel (interactionDigraph A) C →
      Tendsto (fun n ↦ Z n ω j) atTop (𝓝 (zLim j)))
    (i : C.finset) :
    Tendsto (fun n ↦ finsetCompetitiveForcing A C.finset Z n ω i) atTop
      (𝓝 (finsetCompetitiveForcing A C.finset (fun _ _ ↦ zLim) 0 ω i)) := by
  simp_rw [finsetCompetitiveForcing_apply]
  by_cases h0 : 1 - ∑ j : C.finset, finsetDiagBlock A C.finset i j = 0
  · simp only [h0, ↓reduceIte]; exact tendsto_const_nhds
  · simp only [h0, ↓reduceIte]
    refine Tendsto.div_const (tendsto_finsetSum _ fun j hj ↦ ?_) _
    have hj_out : j ∉ C.carrier := fun hc ↦
      (Finset.mem_filter.mp hj).2 (Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hc))
    have hi_car : i.1 ∈ C.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp i.2)
    by_cases hlt :
        sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j) <
          sccLevel (interactionDigraph A) C
    · exact ((tendsto_const_nhds (x := (1 : ℝ))).sub (hlow j hlt)).const_mul (A i.1 j)
    · have hzero : A i.1 j = 0 :=
        apply_eq_zero_of_notMem_of_sccLevel_le hi_car hj_out (not_lt.mp hlt)
      simp only [hzero, zero_mul]; exact tendsto_const_nhds

/-- Lower-level convergence implies convergence of `finsetCooperativeForcing A C.finset Z`. -/
theorem tendsto_finsetCooperativeForcing_of_lower_tendsto [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (C : (interactionDigraph A).SCC) {Z : ℕ → Ω → V → ℝ} {zLim : V → ℝ}
    {ω : Ω}
    (hlow : ∀ j : V,
      sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j) <
        sccLevel (interactionDigraph A) C →
      Tendsto (fun n ↦ Z n ω j) atTop (𝓝 (zLim j)))
    (i : C.finset) :
    Tendsto (fun n ↦ finsetCooperativeForcing A C.finset Z n ω i) atTop
      (𝓝 (finsetCooperativeForcing A C.finset (fun _ _ ↦ zLim) 0 ω i)) := by
  simp_rw [finsetCooperativeForcing_apply]
  by_cases h0 : 1 - ∑ j : C.finset, finsetDiagBlock A C.finset i j = 0
  · simp only [h0, ↓reduceIte]; exact tendsto_const_nhds
  · simp only [h0, ↓reduceIte]
    refine Tendsto.div_const (tendsto_finsetSum _ fun j hj ↦ ?_) _
    have hj_out : j ∉ C.carrier := fun hc ↦
      (Finset.mem_filter.mp hj).2 (Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hc))
    have hi_car : i.1 ∈ C.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp i.2)
    by_cases hlt :
        sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j) <
          sccLevel (interactionDigraph A) C
    · exact (hlow j hlt).const_mul (A i.1 j)
    · have hzero : A i.1 j = 0 :=
        apply_eq_zero_of_notMem_of_sccLevel_le hi_car hj_out (not_lt.mp hlt)
      simp only [hzero, zero_mul]; exact tendsto_const_nhds

private lemma sum_compl_finset_eq_lower_levels [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (C : (interactionDigraph A).SCC) (i : C.finset) (g : V → ℝ) :
    ∑ j ∈ Finset.univ.filter (· ∉ C.finset), A i.1 j * g j =
      ∑ t ∈ Finset.range (sccLevel (interactionDigraph A) C),
        ∑ C' ∈ sccAtLevelFinset (interactionDigraph A) t,
          (finsetInfluenceBlock A C.finset C'.finset *ᵥ (fun j : C'.finset ↦ g j.1)) i := by
  classical
  let i' : C.carrier := sccFinsetEquivCarrier C i
  have hfull := sum_row_eq_diagBlock_add_sum_levels A C i' g
  have hsub : (∑ j : C.carrier, diagBlock A C.carrier i' j * g j.1) =
      ∑ j ∈ Finset.univ.filter (· ∈ C.finset), A i.1 j * g j := by
    simp_rw [diagBlock_apply]
    refine Finset.sum_bij (fun (j : C.carrier) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp j.2)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, Digraph.SCC.mem_carrier.mpr
        (Digraph.SCC.mem_finset.mp (Finset.mem_filter.mp hj).2)⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ C.finset)
    (fun j ↦ A i.1 j * g j)
  have hnot : Finset.univ.filter (fun j : V ↦ j ∉ C.finset) =
      Finset.univ.filter (fun j : V ↦ ¬ j ∈ C.finset) := rfl
  have hi' : i'.1 = i.1 := rfl
  have hinf : ∀ (C' : (interactionDigraph A).SCC), ∑ j ∈ C'.finset, A i.1 j * g j =
      (finsetInfluenceBlock A C.finset C'.finset *ᵥ (fun j : C'.finset ↦ g j.1)) i :=
    fun C' ↦ (finsetInfluenceBlock_mulVec_apply A C.finset C' g i).symm
  simp_rw [hi', hinf] at hfull
  rw [hnot]
  linarith

/-- Exact algebraic link between `competitiveForcingC` on `C.finset` of level `m + 1` and the
level-by-level lower forcing vector from the Section 3.2 main theorem. -/
theorem competitiveForcingC_finsetCompetitiveForcing_eq [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A) {m : ℕ}
    {C : (interactionDigraph A).SCC} (hC : C ∈ sccAtLevel (interactionDigraph A) (m + 1))
    (z : V → ℝ) (i : C.finset) :
    competitiveForcingC (finsetDiagBlock A C.finset)
        (finsetCompetitiveForcing A C.finset (fun _ _ ↦ z) 0 ()) i =
      (1 - A i.1 i.1) -
        ∑ t ∈ Finset.range (m + 1),
          ∑ C' ∈ sccAtLevelFinset (interactionDigraph A) t,
            (finsetInfluenceBlock A C.finset C'.finset *ᵥ (fun j : C'.finset ↦ z j.1)) i := by
  rw [competitiveForcingC_apply, finsetDiagBlock_apply,
    one_sub_finsetDiagBlock_mul_finsetCompetitiveForcing hA C.finset (fun _ _ ↦ z) 0 () i]
  have hcomp : ∑ j ∈ Finset.univ.filter (· ∉ C.finset), A i.1 j * (1 - z j) =
      (∑ j ∈ Finset.univ.filter (· ∉ C.finset), A i.1 j) -
        ∑ j ∈ Finset.univ.filter (· ∉ C.finset), A i.1 j * z j := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  have hout := sum_compl_finset_eq_one_sub_finsetDiagBlock hA C.finset i
  have hlow := sum_compl_finset_eq_lower_levels A C i z
  rw [sccLevel_eq_iff.mpr hC] at hlow
  linarith

/-- Exact algebraic link between `cooperativeForcingC` on `C.finset` of level `m + 1` and the
level-by-level lower forcing vector from the Section 3.2 main theorem. -/
theorem cooperativeForcingC_finsetCooperativeForcing_eq [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A) {m : ℕ}
    {C : (interactionDigraph A).SCC} (hC : C ∈ sccAtLevel (interactionDigraph A) (m + 1))
    (z : V → ℝ) (i : C.finset) :
    cooperativeForcingC (finsetDiagBlock A C.finset)
        (finsetCooperativeForcing A C.finset (fun _ _ ↦ z) 0 ()) i =
      ∑ t ∈ Finset.range (m + 1),
        ∑ C' ∈ sccAtLevelFinset (interactionDigraph A) t,
          (finsetInfluenceBlock A C.finset C'.finset *ᵥ (fun j : C'.finset ↦ z j.1)) i := by
  rw [cooperativeForcingC_apply,
    one_sub_finsetDiagBlock_mul_finsetCooperativeForcing hA C.finset (fun _ _ ↦ z) 0 () i]
  have hlow := sum_compl_finset_eq_lower_levels A C i z
  rwa [sccLevel_eq_iff.mpr hC] at hlow

end SubprocessForcing

/-! ### 3. Restriction of Reinforced Dynamics and Uncorrelatedness to Classes -/

section ClassRestrictions

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

/-- Restriction of `IsReinforcedBase r ℱ Z Y` to any subset `S : Finset V`. -/
theorem isReinforcedBase_finsetState {r : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (h : IsReinforcedBase r ℱ Z Y) (S : Finset V) :
    IsReinforcedBase r ℱ (finsetState Z S) (finsetState Y S) := by
  rw [isReinforcedBase_iff] at h ⊢
  exact ⟨fun i ↦ h.1 i.1, fun n i ↦ h.2.1 n i.1, fun ω i ↦ h.2.2.1 ω i.1,
    fun n ω i ↦ h.2.2.2.1 n ω i.1, fun n ω i ↦ h.2.2.2.2 n ω i.1⟩

/-- Restriction of `IsCondUncorrelated Y ℱ P` to any subset `S : Finset V`. -/
theorem isCondUncorrelated_finsetState {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → V → ℝ}
    (huncorr : IsCondUncorrelated Y ℱ P) (S : Finset V) :
    IsCondUncorrelated (finsetState Y S) ℱ P := by
  rw [isCondUncorrelated_iff] at huncorr ⊢
  intro n i j hij
  exact huncorr n i.1 j.1 (fun hEq ↦ hij (Subtype.ext hEq))

/-- Rewrites an erased sum over `S : Finset V` as an erased filtered sum over `V`. -/
theorem erase_coe_finset_eq_filter_erase [Fintype V] [DecidableEq V] (S : Finset V) (i : S)
    (g : V → ℝ) :
    (∑ j ∈ (Finset.univ : Finset S).erase i, g j.1) =
      ∑ j ∈ (Finset.univ.filter (· ∈ S)).erase i.1, g j := by
  have hS := Finset.add_sum_erase (Finset.univ : Finset S) (fun j : S ↦ g j.1) (Finset.mem_univ i)
  have hV := Finset.add_sum_erase (Finset.univ.filter (· ∈ S)) g
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩)
  have htot : (∑ j : S, g j.1) = ∑ j ∈ Finset.univ.filter (· ∈ S), g j := by
    rw [sum_coe_finset_eq]
    congr 1; ext j; simp
  linarith

/-- On a closed class `C` of level `0` whose agents are all competitive, `IsMixedDynamics`
restricts to `IsCompetitiveDynamics` on `C.finset` with matrix `finsetDiagBlock A C.finset`. -/
theorem isCompetitiveDynamics_finsetState_of_level_zero [Fintype V] [DecidableEq V]
    {P : Measure Ω} {r : ℕ → ℝ} {A : Matrix V V ℝ} {att : V → Attitude}
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsMixedDynamics r A att ℱ P Z Y)
    {C : (interactionDigraph A).SCC} (hC : C ∈ sccAtLevel (interactionDigraph A) 0)
    (hatt : ∀ i ∈ C.carrier, att i = .competitive) :
    IsCompetitiveDynamics r (finsetDiagBlock A C.finset) ℱ P (finsetState Z C.finset)
      (finsetState Y C.finset) := by
  obtain ⟨hbase, hcond⟩ := (isMixedDynamics_iff r A att ℱ P Z Y).mp hdyn
  have hclosed := mem_sccAtLevel_zero_iff_closed.mp hC
  rw [isCompetitiveDynamics_iff]
  refine ⟨isReinforcedBase_finsetState hbase C.finset, fun n i ↦ ?_⟩
  have hiC : i.1 ∈ C.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp i.2)
  have hi_cond := hcond n i.1
  rw [hatt i.1 hiC] at hi_cond
  refine hi_cond.trans (ae_of_all P fun ω ↦ ?_)
  dsimp only
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i.1) (· ∈ C.finset)
    (fun j ↦ A i.1 j * (1 - Z n ω j))
  have hout : ∑ j ∈ (Finset.univ.erase i.1).filter (· ∉ C.finset),
      A i.1 j * (1 - Z n ω j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj_not : j ∉ C.carrier := fun hc ↦
        (Finset.mem_filter.mp hj).2 (Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hc))
      rw [hclosed i.1 hiC j hj_not, zero_mul]
  have hfilt : (Finset.univ.erase i.1).filter (· ∈ C.finset) =
      (Finset.univ.filter (· ∈ C.finset)).erase i.1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
  have hin : (∑ j ∈ (Finset.univ.filter (· ∈ C.finset)).erase i.1, A i.1 j * (1 - Z n ω j)) =
      ∑ j ∈ Finset.univ.erase i, finsetDiagBlock A C.finset i j *
        (1 - finsetState Z C.finset n ω j) :=
    (erase_coe_finset_eq_filter_erase C.finset i (fun j ↦ A i.1 j * (1 - Z n ω j))).symm
  rw [← hsplit, hout, add_zero, hfilt, hin]
  rfl

/-- On a closed class `C` of level `0` whose agents are all cooperative, `IsMixedDynamics`
restricts to `IsCooperativeDynamics` on `C.finset` with matrix `finsetDiagBlock A C.finset`. -/
theorem isCooperativeDynamics_finsetState_of_level_zero [Fintype V] [DecidableEq V]
    {P : Measure Ω} {r : ℕ → ℝ} {A : Matrix V V ℝ} {att : V → Attitude}
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsMixedDynamics r A att ℱ P Z Y)
    {C : (interactionDigraph A).SCC} (hC : C ∈ sccAtLevel (interactionDigraph A) 0)
    (hatt : ∀ i ∈ C.carrier, att i = .cooperative) :
    IsCooperativeDynamics r (finsetDiagBlock A C.finset) ℱ P (finsetState Z C.finset)
      (finsetState Y C.finset) := by
  obtain ⟨hbase, hcond⟩ := (isMixedDynamics_iff r A att ℱ P Z Y).mp hdyn
  have hclosed := mem_sccAtLevel_zero_iff_closed.mp hC
  rw [isCooperativeDynamics_iff]
  refine ⟨isReinforcedBase_finsetState hbase C.finset, fun n i ↦ ?_⟩
  have hiC : i.1 ∈ C.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp i.2)
  have hi_cond := hcond n i.1
  rw [hatt i.1 hiC] at hi_cond
  refine hi_cond.trans (ae_of_all P fun ω ↦ ?_)
  dsimp only
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ C.finset)
    (fun j ↦ A i.1 j * Z n ω j)
  have hout : ∑ j ∈ Finset.univ.filter (· ∉ C.finset), A i.1 j * Z n ω j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj_not : j ∉ C.carrier := fun hc ↦
        (Finset.mem_filter.mp hj).2 (Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hc))
      rw [hclosed i.1 hiC j hj_not, zero_mul]
  have hin : (∑ j ∈ Finset.univ.filter (· ∈ C.finset), A i.1 j * Z n ω j) =
      ∑ j : C.finset, finsetDiagBlock A C.finset i j * finsetState Z C.finset n ω j := by
    rw [show Finset.univ.filter (· ∈ C.finset) = C.finset by ext j; simp]
    exact (Finset.sum_coe_sort C.finset (fun j ↦ A i.1 j * Z n ω j)).symm
  rw [← hsplit, hout, add_zero, hin]

/-- On any class `C` whose agents are all competitive, `IsMixedDynamics` restricts to
`IsCompetitiveForcingDynamics` on `C.finset` with matrix `finsetDiagBlock A C.finset` and
guarded forcing `finsetCompetitiveForcing A C.finset Z`. -/
theorem isCompetitiveForcingDynamics_finsetState [Fintype V] [DecidableEq V] {P : Measure Ω}
    {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    {att : V → Attitude} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsMixedDynamics r A att ℱ P Z Y) (C : (interactionDigraph A).SCC)
    (hatt : ∀ i ∈ C.carrier, att i = .competitive) :
    IsCompetitiveForcingDynamics r (finsetDiagBlock A C.finset)
      (finsetCompetitiveForcing A C.finset Z) ℱ P (finsetState Z C.finset)
      (finsetState Y C.finset) := by
  obtain ⟨hbase, hcond⟩ := (isMixedDynamics_iff r A att ℱ P Z Y).mp hdyn
  rw [isCompetitiveForcingDynamics_iff]
  refine ⟨isReinforcedBase_finsetState hbase C.finset,
    fun n i ↦ stronglyMeasurable_finsetCompetitiveForcing hbase A C.finset n i,
    fun n ω i ↦ finsetCompetitiveForcing_mem_Icc hA C.finset
      (fun k η j ↦ hbase.Z_mem_Icc hr k η j) n ω i,
    fun n i ↦ ?_⟩
  have hiC : i.1 ∈ C.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp i.2)
  have hi_cond := hcond n i.1
  rw [hatt i.1 hiC] at hi_cond
  refine hi_cond.trans (ae_of_all P fun ω ↦ ?_)
  dsimp only
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i.1) (· ∈ C.finset)
    (fun j ↦ A i.1 j * (1 - Z n ω j))
  have hfilt_in : (Finset.univ.erase i.1).filter (· ∈ C.finset) =
      (Finset.univ.filter (· ∈ C.finset)).erase i.1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
  have hfilt_out : (Finset.univ.erase i.1).filter (· ∉ C.finset) =
      Finset.univ.filter (· ∉ C.finset) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    have hi_mem : i.1 ∈ C.finset := i.2
    intro hj
    exact ⟨fun heq ↦ hj (heq ▸ hi_mem), trivial⟩
  have hin : (∑ j ∈ (Finset.univ.filter (· ∈ C.finset)).erase i.1, A i.1 j * (1 - Z n ω j)) =
      ∑ j ∈ Finset.univ.erase i, finsetDiagBlock A C.finset i j *
        (1 - finsetState Z C.finset n ω j) :=
    (erase_coe_finset_eq_filter_erase C.finset i (fun j ↦ A i.1 j * (1 - Z n ω j))).symm
  have hfor := one_sub_finsetDiagBlock_mul_finsetCompetitiveForcing hA C.finset Z n ω i
  have hnot : Finset.univ.filter (fun j : V ↦ j ∉ C.finset) =
      Finset.univ.filter (fun j : V ↦ ¬ j ∈ C.finset) := rfl
  rw [← hsplit, hfilt_in, hfilt_out, hin, ← hnot, ← hfor]
  simp only [finsetDiagBlock_apply, finsetState_apply]
  ring

/-- On any class `C` whose agents are all cooperative, `IsMixedDynamics` restricts to
`IsCooperativeForcingDynamics` on `C.finset` with matrix `finsetDiagBlock A C.finset` and
guarded forcing `finsetCooperativeForcing A C.finset Z`. -/
theorem isCooperativeForcingDynamics_finsetState [Fintype V] [DecidableEq V] {P : Measure Ω}
    {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    {att : V → Attitude} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsMixedDynamics r A att ℱ P Z Y) (C : (interactionDigraph A).SCC)
    (hatt : ∀ i ∈ C.carrier, att i = .cooperative) :
    IsCooperativeForcingDynamics r (finsetDiagBlock A C.finset)
      (finsetCooperativeForcing A C.finset Z) ℱ P (finsetState Z C.finset)
      (finsetState Y C.finset) := by
  obtain ⟨hbase, hcond⟩ := (isMixedDynamics_iff r A att ℱ P Z Y).mp hdyn
  rw [isCooperativeForcingDynamics_iff]
  refine ⟨isReinforcedBase_finsetState hbase C.finset,
    fun n i ↦ stronglyMeasurable_finsetCooperativeForcing hbase A C.finset n i,
    fun n ω i ↦ finsetCooperativeForcing_mem_Icc hA C.finset
      (fun k η j ↦ hbase.Z_mem_Icc hr k η j) n ω i,
    fun n i ↦ ?_⟩
  have hiC : i.1 ∈ C.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp i.2)
  have hi_cond := hcond n i.1
  rw [hatt i.1 hiC] at hi_cond
  refine hi_cond.trans (ae_of_all P fun ω ↦ ?_)
  dsimp only
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ C.finset)
    (fun j ↦ A i.1 j * Z n ω j)
  have hin : (∑ j ∈ Finset.univ.filter (· ∈ C.finset), A i.1 j * Z n ω j) =
      ∑ j : C.finset, finsetDiagBlock A C.finset i j * finsetState Z C.finset n ω j := by
    rw [show Finset.univ.filter (· ∈ C.finset) = C.finset by ext j; simp]
    exact (Finset.sum_coe_sort C.finset (fun j ↦ A i.1 j * Z n ω j)).symm
  have hfor := one_sub_finsetDiagBlock_mul_finsetCooperativeForcing hA C.finset Z n ω i
  have hnot : Finset.univ.filter (fun j : V ↦ j ∉ C.finset) =
      Finset.univ.filter (fun j : V ↦ ¬ j ∈ C.finset) := rfl
  rw [← hsplit, hin, ← hnot, ← hfor]

end ClassRestrictions

end Papers.arxiv_2509_13493
