module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Brosch, Jan Schwiddessen, Angelika
   Wiegele, "The Augmented Mixing Method: Computing High-Accuracy Primal-Dual Solutions to
   Large-Scale SDPs via Column Updates", arXiv:2507.20386, https://arxiv.org/abs/2507.20386,
   DOI: https://doi.org/10.1080/10556788.2026.2683647. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.ThetaHierarchy
public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import PaperLib.Optimization.Conic.CuttingPlane
public import PaperLib.Optimization.Conic.DualityGap
public import PaperLib.Optimization.Combinatorial.FacilityLayout.Betweenness
public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Combinatorial and Random SDP Formulations and Soundness

Formalizes the SDP/DNN relaxations, objective equivalences, and random-SDP Slater guarantees from
Section 5 of Brosch, Schwiddessen, and Wiegele: (1) Max-Cut QUBO, Laplacian, and
triangle-strengthened SDP (`weightedLaplacian`, `IsMaxCutBasicSdpFeasible`,
`IsMaxCutMetSdpFeasible`, `zeroDiag`, `maxCutSize_le_metSdpOptVal`); (2) graph stability number
basic and DNN relaxations (`IsStableSetBinaryVec`, `IsThetaSdpFeasible`,
`IsThetaPrimeSdpFeasible`, matching `lovaszTheta`/`schrijverTheta`, `α(G) ≤ ϑ'(G) ≤ ϑ(G)`); (3)
SRFLP SDP relaxation (`OrderedPair n`, `srflpSpin`, `IsSrflpSdpFeasible`, `IsSrflpMetSdpFeasible`,
`srflpCostMatrix`, `srflpConst`, `srflpSdpOptVal_le_facObj`); (4) edge expansion basic/DNN
relaxations (`edgeExpansion`, `edgeExpansionBlock`, `edgeExpansion_sdp_soundness`); (5) random
one-block and multi-block SDPs (`randSdpOp`, `hasPrimalSlater_randSdpOp`,
`hasDualSlater_randSdpOp`, `posDef_blockDiagonal'_iff`, `randSdp_multiBlock_strong_duality`).

## Main declarations

- `Papers.arxiv_2507_20386.weightedLaplacian`, `Papers.arxiv_2507_20386.zeroDiag`,
  `Papers.arxiv_2507_20386.HasTriangleInequalities`,
  `Papers.arxiv_2507_20386.IsMaxCutBasicSdpFeasible`,
  `Papers.arxiv_2507_20386.IsMaxCutMetSdpFeasible`,
  `Papers.arxiv_2507_20386.maxCutSize_le_metSdpOptVal`,
  `Papers.arxiv_2507_20386.IsThetaSdpFeasible`,
  `Papers.arxiv_2507_20386.IsThetaPrimeSdpFeasible`,
  `Papers.arxiv_2507_20386.indepNum_le_thetaPrimeSdpOptVal_le_lovaszTheta`,
  `Papers.arxiv_2507_20386.OrderedPair`, `Papers.arxiv_2507_20386.srflpSpin`,
  `Papers.arxiv_2507_20386.IsSrflpSdpFeasible`, `Papers.arxiv_2507_20386.IsSrflpMetSdpFeasible`,
  `Papers.arxiv_2507_20386.srflpCostMatrix`, `Papers.arxiv_2507_20386.srflpConst`,
  `Papers.arxiv_2507_20386.trace_srflpCostMatrix_mul_add_srflpConst_eq_facObj`,
  `Papers.arxiv_2507_20386.srflpSdpOptVal_le_facObj`,
  `Papers.arxiv_2507_20386.edgeExpansion`, `Papers.arxiv_2507_20386.edgeExpansionBlock`,
  `Papers.arxiv_2507_20386.IsEdgeExpansionSdpFeasible`,
  `Papers.arxiv_2507_20386.IsEdgeExpansionDnnFeasible`,
  `Papers.arxiv_2507_20386.edgeExpansion_sdp_soundness`,
  `Papers.arxiv_2507_20386.randSdpOp`, `Papers.arxiv_2507_20386.hasPrimalSlater_randSdpOp`,
  `Papers.arxiv_2507_20386.hasDualSlater_randSdpOp`,
  `Papers.arxiv_2507_20386.posDef_blockDiagonal'_iff`,
  `Papers.arxiv_2507_20386.randSdp_multiBlock_strong_duality`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_20386

open PaperLib
open scoped Finset Matrix

private lemma dite_pos_eq {α : Type*} {P : Prop} [Decidable P] (hP : P)
    (t : P → α) (e : ¬P → α) : dite P t e = t hP := by split_ifs; rfl

/-! ### Common matrix utilities -/

section MatrixUtilities

/-- The all-ones matrix `J` on `V × V` over `ℝ`. -/
@[expose] def allOnesMatrix (V : Type*) : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1
lemma allOnesMatrix_def (V : Type*) : allOnesMatrix V = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl
@[simp, grind =] lemma allOnesMatrix_apply {V : Type*} (i j : V) : allOnesMatrix V i j = 1 := rfl

/-- The all-ones matrix is symmetric. -/
theorem isSymm_allOnesMatrix (V : Type*) : (allOnesMatrix V).IsSymm := by ext i j; rfl

/-- Trace pairing of `allOnesMatrix V` with `X` equals the sum of all entries of `X`. -/
theorem trace_allOnesMatrix_mul {V : Type*} [Fintype V] (X : Matrix V V ℝ) :
    (allOnesMatrix V * X).trace = ∑ i : V, ∑ j : V, X i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, allOnesMatrix_apply, one_mul]
  exact Finset.sum_comm

/-- Zero out the main diagonal of a square matrix `C`. -/
@[expose] def zeroDiag {V : Type*} [DecidableEq V] (C : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else C i j
lemma zeroDiag_def {V : Type*} [DecidableEq V] (C : Matrix V V ℝ) :
    zeroDiag C = Matrix.of fun i j ↦ if i = j then 0 else C i j := rfl
@[simp, grind =] lemma zeroDiag_apply {V : Type*} [DecidableEq V] (C : Matrix V V ℝ)
    (i j : V) : zeroDiag C i j = if i = j then 0 else C i j := rfl

/-- Zeroing the diagonal preserves matrix symmetry. -/
theorem isSymm_zeroDiag {V : Type*} [DecidableEq V] {C : Matrix V V ℝ} (hC : C.IsSymm) :
    (zeroDiag C).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, zeroDiag_apply, eq_comm (a := j) (b := i)]
  split_ifs <;> [rfl; exact hC.apply i j]

/-- **Diagonal-zeroing shift identity**: whenever every diagonal entry of `X` equals `1`,
replacing `C` by `zeroDiag C` shifts `(C * X).trace` by the constant `C.trace`. -/
theorem trace_mul_eq_trace_zeroDiag_mul_add_trace {V : Type*} [Fintype V] [DecidableEq V]
    (C X : Matrix V V ℝ) (hdiag : ∀ i : V, X i i = 1) :
    (C * X).trace = (zeroDiag C * X).trace + C.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, zeroDiag_apply]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ C i j * X j i) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ (if i = j then 0 else C i j) * X j i)
      (Finset.mem_univ i)]
  simp only [↓reduceIte, zero_add, hdiag i, mul_one]
  have hrest : ∑ j ∈ Finset.univ.erase i, (if i = j then 0 else C i j) * X j i =
      ∑ j ∈ Finset.univ.erase i, C i j * X j i :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
  rw [hrest, add_comm (C i i)]

private lemma trace_vecMulVec_mul_eq_dotProduct {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (x : V → ℝ) : (Matrix.vecMulVec x x * M).trace = x ⬝ᵥ (M *ᵥ x) := by
  rw [← Matrix.trace_mul_comm, Matrix.trace_mul_vecMulVec]

end MatrixUtilities

/-! ### 1. Max-Cut problem, Laplacian QUBO, and triangle inequalities -/

section MaxCutSection

/-- Cut subset `{v | x v = 1}` induced by an Ising spin vector `x`. -/
@[expose] noncomputable def isingCutSet {V : Type*} [Fintype V] (x : V → ℝ) : Finset V :=
  let _ := Classical.propDecidable; Finset.univ.filter fun v ↦ x v = 1
lemma isingCutSet_def {V : Type*} [Fintype V] (x : V → ℝ) :
    let _ := Classical.propDecidable; isingCutSet x = Finset.univ.filter fun v ↦ x v = 1 := rfl
@[simp, grind =] lemma mem_isingCutSet_iff {V : Type*} [Fintype V] {x : V → ℝ} {v : V} :
    v ∈ isingCutSet x ↔ x v = 1 := by
  classical
  simp [isingCutSet_def]

/-- Weighted graph Laplacian `L = Diag(A e) - A` of a weight matrix `A`. -/
@[expose] def weightedLaplacian {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    Matrix V V ℝ := Matrix.diagonal (A *ᵥ 1) - A
lemma weightedLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    weightedLaplacian A = Matrix.diagonal (A *ᵥ 1) - A := rfl
@[simp, grind =] lemma weightedLaplacian_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (i j : V) :
    weightedLaplacian A i j = (if i = j then ∑ k : V, A i k else 0) - A i j := by
  simp [weightedLaplacian_def, Matrix.diagonal_apply, Matrix.mulVec, dotProduct]

/-- Symmetry of `weightedLaplacian A` whenever `A` is symmetric. -/
theorem isSymm_weightedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) : (weightedLaplacian A).IsSymm :=
  (Matrix.isSymm_diagonal _).sub hA

/-- The all-ones vector lies in the kernel of `weightedLaplacian A`. -/
theorem weightedLaplacian_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : weightedLaplacian A *ᵥ 1 = 0 := by
  ext i; simp [weightedLaplacian_def, Matrix.sub_mulVec, Matrix.mulVec_diagonal]

/-- Quadratic-form expansion of the weighted Laplacian for any symmetric weight matrix `A`:
`x ⬝ᵥ (weightedLaplacian A *ᵥ x) = (1 / 2) * ∑ i, ∑ j, A i j * (x i - x j) ^ 2`. -/
theorem dotProduct_weightedLaplacian_mulVec_eq_half_sum {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (x : V → ℝ) :
    x ⬝ᵥ (weightedLaplacian A *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, A i j * (x i - x j) ^ 2 := by
  rw [weightedLaplacian_def, Matrix.sub_mulVec, dotProduct_sub]
  have hd : x ⬝ᵥ (Matrix.diagonal (A *ᵥ 1) *ᵥ x) = ∑ i : V, ∑ j : V, A i j * x i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have ha : x ⬝ᵥ (A *ᵥ x) = ∑ i : V, ∑ j : V, A i j * x i * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : V, ∑ j : V, A i j * x j ^ 2 = ∑ i : V, ∑ j : V, A i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hA.apply i j]
  have hexp : ∑ i : V, ∑ j : V, A i j * (x i - x j) ^ 2 = (∑ i : V, ∑ j : V, A i j * x i ^ 2) -
      2 * (∑ i : V, ∑ j : V, A i j * x i * x j) + ∑ i : V, ∑ j : V, A i j * x j ^ 2 := by
    have ht : ∀ i j : V, A i j * (x i - x j) ^ 2 =
        A i j * x i ^ 2 - 2 * (A i j * x i * x j) + A i j * x j ^ 2 := fun i j ↦ by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hd, ha, hexp, h2]; ring

/-- The weighted Laplacian of a symmetric matrix with nonnegative off-diagonal entries is positive
semidefinite. -/
theorem posSemidef_weightedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hnn : ∀ i j : V, i ≠ j → 0 ≤ A i j) :
    (weightedLaplacian A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedLaplacian hA)) fun x ↦ ?_
  rw [star_trivial, dotProduct_weightedLaplacian_mulVec_eq_half_sum hA x]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  by_cases hij : i = j
  · subst hij; simp
  · exact mul_nonneg (hnn i j hij) (sq_nonneg _)

/-- For a simple graph `G`, `G.lapMatrix ℝ` equals `weightedLaplacian (G.adjMatrix ℝ)`. -/
theorem lapMatrix_eq_weightedLaplacian_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ = weightedLaplacian (G.adjMatrix ℝ) := by
  ext i j; simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.degree_eq_sum_if_adj]

/-- Total weight of edges crossing the cut `(S, Sᶜ)` under weight matrix `A`. -/
@[expose] def weightedCutValue {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (S : Finset V) : ℝ := ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j
lemma weightedCutValue_def {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (S : Finset V) : weightedCutValue A S = ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j := rfl
@[simp, grind =] lemma weightedCutValue_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (S : Finset V) : weightedCutValue A S = ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j := rfl

/-- Complement symmetry of `weightedCutValue` when `A` is symmetric. -/
theorem weightedCutValue_compl {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (S : Finset V) :
    weightedCutValue A Sᶜ = weightedCutValue A S := by
  simp only [weightedCutValue_def, compl_compl]
  rw [Finset.sum_comm (s := Sᶜ) (t := S) (f := fun i j ↦ A i j)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hA.apply i j

/-- **Weighted Max-Cut Ising-spin identity**: for `x ∈ {-1, 1}^V` and symmetric `A`, the QUBO
objective `(1 / 4) * xᵀ (weightedLaplacian A) x` equals `weightedCutValue A (isingCutSet x)`. -/
theorem maxCut_weighted_qubo_eq_weightedCutValue {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {x : V → ℝ} (hx : Optimization.Qubo.IsIsingSpinVec x) :
    (1 / 4 : ℝ) * (x ⬝ᵥ (weightedLaplacian A *ᵥ x)) = weightedCutValue A (isingCutSet x) := by
  let S := isingCutSet x; rw [dotProduct_weightedLaplacian_mulVec_eq_half_sum hA x]
  have hmem : ∀ v : V, (v ∈ S → x v = 1) ∧ (v ∉ S → x v = -1) := fun v ↦
    ⟨fun hv ↦ mem_isingCutSet_iff.mp hv,
      fun hnv ↦ (hx v).resolve_left fun h1 ↦ hnv (mem_isingCutSet_iff.mpr h1)⟩
  have hterm : ∀ i j : V, A i j * (x i - x j) ^ 2 = (if i ∈ S ∧ j ∉ S then 4 * A i j else 0) +
      (if j ∈ S ∧ i ∉ S then 4 * A i j else 0) := fun i j ↦ by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [hi, hj, (hmem i).1 hi, (hmem j).1 hj]
    · simp only [hi, hj, not_false_eq_true, and_self, ↓reduceIte, not_true_eq_false, add_zero,
        (hmem i).1 hi, (hmem j).2 hj]; ring
    · simp only [hi, hj, not_true_eq_false, ↓reduceIte, not_false_eq_true, and_self, zero_add,
        (hmem i).2 hi, (hmem j).1 hj]; ring
    · simp [hi, hj, (hmem i).2 hi, (hmem j).2 hj]
  have hhalf : ∀ B : Matrix V V ℝ,
      (∑ i : V, ∑ j : V, if i ∈ S ∧ j ∉ S then 4 * B i j else 0) = 4 * weightedCutValue B S :=
    fun B ↦ by
      rw [weightedCutValue_def, Finset.mul_sum]
      have hrow : ∀ i : V, (∑ j : V, if i ∈ S ∧ j ∉ S then 4 * B i j else 0) =
          if i ∈ S then 4 * ∑ j ∈ Sᶜ, B i j else 0 := fun i ↦ by
        by_cases hi : i ∈ S
        · simp only [hi, true_and, ↓reduceIte, Finset.mul_sum, ← Finset.sum_filter]
          exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
        · simp [hi]
      simp_rw [hrow, ← Finset.sum_filter]; exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
  have hS2 : (∑ i : V, ∑ j : V, if j ∈ S ∧ i ∉ S then 4 * A i j else 0) =
      4 * weightedCutValue A S := by
    rw [Finset.sum_comm]
    have hsw : (∑ j : V, ∑ i : V, if j ∈ S ∧ i ∉ S then 4 * A i j else 0) =
        ∑ j : V, ∑ i : V, if j ∈ S ∧ i ∉ S then 4 * A j i else 0 :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hA.apply i j]
    rw [hsw, hhalf A]
  simp_rw [hterm, Finset.sum_add_distrib]; rw [hhalf A, hS2]; ring

/-- Rank-one trace formulation of weighted Max-Cut on an Ising spin vector `x ∈ {-1, 1}^V`. -/
theorem maxCut_weighted_trace_eq_weightedCutValue {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {x : V → ℝ} (hx : Optimization.Qubo.IsIsingSpinVec x) :
    (1 / 4 : ℝ) * (Matrix.vecMulVec x x * weightedLaplacian A).trace =
      weightedCutValue A (isingCutSet x) := by
  rw [trace_vecMulVec_mul_eq_dotProduct]
  exact maxCut_weighted_qubo_eq_weightedCutValue hA hx

/-- **Unweighted Max-Cut Ising-spin identity**: for a simple graph `G` and `x ∈ {-1, 1}^V`,
`(1 / 4) * xᵀ (G.lapMatrix ℝ) x = G.cutEdgeCount (isingCutSet x) (isingCutSet x)ᶜ`. -/
theorem maxCut_unweighted_qubo_eq_cutEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx : Optimization.Qubo.IsIsingSpinVec x) :
    (1 / 4 : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) =
      (G.cutEdgeCount (isingCutSet x) (isingCutSet x)ᶜ : ℝ) := by
  rw [lapMatrix_eq_weightedLaplacian_adjMatrix,
    maxCut_weighted_qubo_eq_weightedCutValue G.isSymm_adjMatrix hx, weightedCutValue_def,
    SimpleGraph.cutEdgeCount_def, SimpleGraph.interedges_def, Finset.card_filter,
    Nat.cast_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, hadj]

/-- Equivalence with `SimpleGraph.edgeCutCount` for the unweighted Max-Cut Ising-spin identity. -/
theorem maxCut_unweighted_qubo_eq_edgeCutCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx : Optimization.Qubo.IsIsingSpinVec x) :
    (1 / 4 : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) = (G.edgeCutCount (isingCutSet x) : ℝ) :=
  maxCut_unweighted_qubo_eq_cutEdgeCount G hx

/-- All four metric-polytope triangle inequalities for every triple `i < j < k` in `Fin n`. -/
@[expose] def HasTriangleInequalities {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → -1 ≤ X i j + X i k + X j k ∧ -1 ≤ X i j - X i k - X j k ∧
    -1 ≤ -X i j + X i k - X j k ∧ -1 ≤ -X i j - X i k + X j k
lemma hasTriangleInequalities_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    HasTriangleInequalities X = (∀ i j k : Fin n, i < j → j < k →
      -1 ≤ X i j + X i k + X j k ∧ -1 ≤ X i j - X i k - X j k ∧
      -1 ≤ -X i j + X i k - X j k ∧ -1 ≤ -X i j - X i k + X j k) := rfl
@[simp, grind =] lemma hasTriangleInequalities_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    HasTriangleInequalities X ↔ ∀ i j k : Fin n, i < j → j < k →
      -1 ≤ X i j + X i k + X j k ∧ -1 ≤ X i j - X i k - X j k ∧
      -1 ≤ -X i j + X i k - X j k ∧ -1 ≤ -X i j - X i k + X j k := Iff.rfl

/-- Any rank-one Ising spin outer product `x xᵀ` satisfies all four triangle inequalities. -/
theorem vecMulVec_isIsingSpinVec_triangle {ι : Type*} {x : ι → ℝ}
    (hx : Optimization.Qubo.IsIsingSpinVec x) (a b c : ι) :
    -1 ≤ Matrix.vecMulVec x x a b + Matrix.vecMulVec x x a c + Matrix.vecMulVec x x b c ∧
    -1 ≤ Matrix.vecMulVec x x a b - Matrix.vecMulVec x x a c - Matrix.vecMulVec x x b c ∧
    -1 ≤ -Matrix.vecMulVec x x a b + Matrix.vecMulVec x x a c - Matrix.vecMulVec x x b c ∧
    -1 ≤ -Matrix.vecMulVec x x a b - Matrix.vecMulVec x x a c + Matrix.vecMulVec x x b c := by
  rcases hx a with ha | ha <;> rcases hx b with hb | hb <;> rcases hx c with hc | hc <;>
    simp [Matrix.vecMulVec_apply, ha, hb, hc] <;> norm_num

/-- Every rank-one Ising spin matrix `Matrix.vecMulVec x x` satisfies
`HasTriangleInequalities`. -/
theorem hasTriangleInequalities_vecMulVec_of_isIsingSpinVec {n : ℕ} {x : Fin n → ℝ}
    (hx : Optimization.Qubo.IsIsingSpinVec x) :
    HasTriangleInequalities (Matrix.vecMulVec x x) :=
  fun i j k _ _ ↦ vecMulVec_isIsingSpinVec_triangle hx i j k

/-- Basic Goemans–Williamson Max-Cut SDP feasible set: positive semidefinite with unit diagonal. -/
@[expose] def IsMaxCutBasicSdpFeasible {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ ∀ i : Fin n, X i i = 1
lemma isMaxCutBasicSdpFeasible_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    IsMaxCutBasicSdpFeasible X = (X.PosSemidef ∧ ∀ i : Fin n, X i i = 1) := rfl
@[simp, grind =] lemma isMaxCutBasicSdpFeasible_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    IsMaxCutBasicSdpFeasible X ↔ X.PosSemidef ∧ ∀ i : Fin n, X i i = 1 := Iff.rfl

/-- Strengthened Max-Cut SDP feasible set adding all metric triangle inequalities. -/
@[expose] def IsMaxCutMetSdpFeasible {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsMaxCutBasicSdpFeasible X ∧ HasTriangleInequalities X
lemma isMaxCutMetSdpFeasible_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    IsMaxCutMetSdpFeasible X = (IsMaxCutBasicSdpFeasible X ∧ HasTriangleInequalities X) :=
  rfl
@[simp, grind =] lemma isMaxCutMetSdpFeasible_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    IsMaxCutMetSdpFeasible X ↔ IsMaxCutBasicSdpFeasible X ∧ HasTriangleInequalities X :=
  Iff.rfl

/-- Every Ising spin vector induces a feasible point for the triangle-strengthened Max-Cut SDP. -/
theorem isMaxCutMetSdpFeasible_vecMulVec_of_isIsingSpinVec {n : ℕ} {x : Fin n → ℝ}
    (hx : Optimization.Qubo.IsIsingSpinVec x) :
    IsMaxCutMetSdpFeasible (Matrix.vecMulVec x x) :=
  ⟨⟨Matrix.posSemidef_vecMulVec_self x, fun i ↦ by
    have hsq := hx.sq_eq_one i; simpa [Matrix.vecMulVec_apply, sq] using hsq⟩,
    hasTriangleInequalities_vecMulVec_of_isIsingSpinVec hx⟩

/-- The identity matrix is feasible for the triangle-strengthened Max-Cut SDP. -/
theorem one_isMaxCutMetSdpFeasible (n : ℕ) :
    IsMaxCutMetSdpFeasible (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨⟨Matrix.PosSemidef.one, fun i ↦ by simp⟩,
    fun i j k hij hjk ↦ by simp [hij.ne, (hij.trans hjk).ne, hjk.ne]⟩

/-- Every entry of a basic Max-Cut SDP feasible matrix lies in `[-1, 1]`. -/
theorem abs_apply_le_one_of_isMaxCutBasicSdpFeasible {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsMaxCutBasicSdpFeasible X) (i j : Fin n) : |X i j| ≤ 1 := by
  simpa [Real.norm_eq_abs] using
    Matrix.PosSemidef.norm_le_of_norm_apply_self_le hX.1 (fun k ↦ by simp [hX.2 k]) i j

/-- The objective image of the basic Max-Cut SDP relaxation is bounded above. -/
theorem bddAbove_maxCutBasicSdpObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove ((fun X : Matrix (Fin n) (Fin n) ℝ ↦ (C * X).trace) ''
      {X | IsMaxCutBasicSdpFeasible X}) := by
  refine ⟨∑ i : Fin n, ∑ j : Fin n, |C i j|, fun _ ⟨X, hX, he⟩ ↦ ?_⟩
  rw [← he]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc C i j * X j i ≤ |C i j * X j i| := le_abs_self _
    _ = |C i j| * |X j i| := abs_mul _ _
    _ ≤ |C i j| * 1 := mul_le_mul_of_nonneg_left
        (abs_apply_le_one_of_isMaxCutBasicSdpFeasible hX j i) (abs_nonneg _)
    _ = |C i j| := mul_one _

/-- The objective image of the triangle-strengthened Max-Cut SDP relaxation is bounded above. -/
theorem bddAbove_maxCutMetSdpObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove ((fun X : Matrix (Fin n) (Fin n) ℝ ↦ (C * X).trace) ''
      {X | IsMaxCutMetSdpFeasible X}) :=
  (bddAbove_maxCutBasicSdpObj C).mono (Set.image_mono fun _ hX ↦ hX.1)

/-- Monotonicity of the Max-Cut SDP relaxation bounds: `sSup met ≤ sSup basic`. -/
theorem maxCut_sSup_metSdp_le_basicSdp {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    sSup ((fun X : Matrix (Fin n) (Fin n) ℝ ↦ (C * X).trace) '' {X | IsMaxCutMetSdpFeasible X}) ≤
      sSup ((fun X : Matrix (Fin n) (Fin n) ℝ ↦ (C * X).trace) ''
        {X | IsMaxCutBasicSdpFeasible X}) :=
  csSup_le_csSup (bddAbove_maxCutBasicSdpObj C)
    ⟨_, ⟨1, one_isMaxCutMetSdpFeasible n, rfl⟩⟩ (Set.image_mono fun _ hX ↦ hX.1)

/-- For any Ising spin vector `x`, the triangle-strengthened Max-Cut SDP upper-bounds
`(C * x xᵀ).trace`. -/
theorem maxCut_trace_le_sSup_metSdp {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin n → ℝ} (hx : Optimization.Qubo.IsIsingSpinVec x) :
    (C * Matrix.vecMulVec x x).trace ≤ sSup ((fun X : Matrix (Fin n) (Fin n) ℝ ↦
      (C * X).trace) '' {X | IsMaxCutMetSdpFeasible X}) :=
  le_csSup (bddAbove_maxCutMetSdpObj C)
    ⟨Matrix.vecMulVec x x, isMaxCutMetSdpFeasible_vecMulVec_of_isIsingSpinVec hx, rfl⟩

/-- **Max-Cut SDP relaxation soundness**: for every finite simple graph `G`, `G.maxCutSize` is at
most the optimal value of the triangle-strengthened SDP relaxation (and hence the basic relaxation)
with cost matrix `C = (1 / 4) • G.lapMatrix ℝ`. -/
theorem maxCutSize_le_metSdpOptVal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.maxCutSize : ℝ) ≤
      sSup ((fun X : Matrix (Fin n) (Fin n) ℝ ↦ (((1 / 4 : ℝ) • G.lapMatrix ℝ) * X).trace) ''
        {X | IsMaxCutMetSdpFeasible X}) := by
  obtain ⟨S, T, hST⟩ := G.exists_isMaxCut
  let x : Fin n → ℝ := fun v ↦ if v ∈ S then 1 else -1
  have hx : Optimization.Qubo.IsIsingSpinVec x := fun v ↦ by by_cases hv : v ∈ S <;> simp [x, hv]
  have hS : isingCutSet x = S := by ext v; by_cases hv : v ∈ S <;> simp [x, hv]; norm_num
  have hobj : (((1 / 4 : ℝ) • G.lapMatrix ℝ) * Matrix.vecMulVec x x).trace =
      (G.maxCutSize : ℝ) := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_vecMulVec,
      maxCut_unweighted_qubo_eq_cutEdgeCount G hx, hS, hST.1.compl_eq,
      (G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize.mp hST).2]
  exact hobj ▸ maxCut_trace_le_sSup_metSdp ((1 / 4 : ℝ) • G.lapMatrix ℝ) hx

end MaxCutSection

/-! ### 2. Graph stability number, Lovász $\vartheta$, and DNN / Schrijver $\vartheta'$ -/

section StabilityNumberSection

/-- Binary quadratic program feasibility for the stability number `α(G)`:
`x ∈ {0, 1}^V` and `x u * x v = 0` for every edge `{u, v} ∈ E(G)`. -/
@[expose] def IsStableSetBinaryVec {V : Type*} (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec x ∧ ∀ u v : V, G.Adj u v → x u * x v = 0
lemma isStableSetBinaryVec_def {V : Type*} (G : SimpleGraph V) (x : V → ℝ) :
    IsStableSetBinaryVec G x =
      (UnitCommitment.IsBinaryVec x ∧ ∀ u v : V, G.Adj u v → x u * x v = 0) := rfl
@[simp, grind =] lemma isStableSetBinaryVec_iff {V : Type*} (G : SimpleGraph V) (x : V → ℝ) :
    IsStableSetBinaryVec G x ↔
      UnitCommitment.IsBinaryVec x ∧ ∀ u v : V, G.Adj u v → x u * x v = 0 := Iff.rfl

/-- Any binary feasible vector `x` for the stability BQP has an independent support
`{v | x v = 1}`, so `∑ v, x v ≤ G.indepNum`. -/
theorem sum_le_indepNum_of_isStableSetBinaryVec {V : Type*} [Fintype V]
    {G : SimpleGraph V} {x : V → ℝ} (hx : IsStableSetBinaryVec G x) :
    ∑ v : V, x v ≤ (G.indepNum : ℝ) := by
  classical
  let S : Finset V := Finset.univ.filter fun v ↦ x v = 1
  have hS : G.IsIndepSet (S : Set V) := fun u hu v hv _ hadj ↦ by
    have hu1 : x u = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hv1 : x v = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    have h0 := hx.2 u v hadj; rw [hu1, hv1, mul_one] at h0; norm_num at h0
  have hsum : ∑ v : V, x v = (S.card : ℝ) := by
    have hterm : ∀ v : V, x v = if v ∈ S then 1 else 0 := fun v ↦ by
      rcases (UnitCommitment.isBinaryVec_iff x).mp hx.1 v with h0 | h1
      · simp [h0, show v ∉ S from fun hv ↦ by linarith [(Finset.mem_filter.mp hv).2]]
      · have hvs : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩; simp [h1, hvs]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast congrArg Finset.card (by ext v; simp [S] : (Finset.univ.filter (· ∈ S)) = S)
  rw [hsum]; exact_mod_cast hS.card_le_indepNum

/-- A maximum independent set yields a binary vector attaining `∑ v, x v = G.indepNum`. -/
theorem exists_isStableSetBinaryVec_sum_eq_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ x : V → ℝ, IsStableSetBinaryVec G x ∧ ∑ v : V, x v = (G.indepNum : ℝ) := by
  classical
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  refine ⟨fun v ↦ if v ∈ S then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · rw [UnitCommitment.isBinaryVec_iff]; intro v; by_cases hv : v ∈ S <;> simp [hv]
  · intro u v huv; by_cases hu : u ∈ S
    · simp [hu, show v ∉ S from fun hv ↦ hS.isIndepSet hu hv (G.ne_of_adj huv) huv]
    · simp [hu]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← hS.card_eq]
    exact_mod_cast congrArg Finset.card (by ext v; simp : (Finset.univ.filter (· ∈ S)) = S)

/-- Basic Lovász SDP relaxation feasibility for the stability number. -/
@[expose]
def IsThetaSdpFeasible {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Matrix V V ℝ) : Prop :=
  X.PosSemidef ∧ X.trace = 1 ∧ ∀ u v : V, G.Adj u v → X u v = 0
lemma isThetaSdpFeasible_def {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Matrix V V ℝ) :
    IsThetaSdpFeasible G X = (X.PosSemidef ∧ X.trace = 1 ∧ ∀ u v : V, G.Adj u v → X u v = 0) :=
  rfl
@[simp, grind =] lemma isThetaSdpFeasible_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : Matrix V V ℝ) :
    IsThetaSdpFeasible G X ↔ X.PosSemidef ∧ X.trace = 1 ∧ ∀ u v : V, G.Adj u v → X u v = 0 :=
  Iff.rfl

/-- Exact equivalence between `IsThetaSdpFeasible G X` and `X ∈ G.lovaszThetaSet`. -/
theorem isThetaSdpFeasible_iff_mem_lovaszThetaSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Matrix V V ℝ) : IsThetaSdpFeasible G X ↔ X ∈ G.lovaszThetaSet :=
  G.mem_lovaszThetaSet_iff.symm

/-- The basic stability SDP optimum equals `G.lovaszTheta`. -/
theorem thetaSdpOptVal_eq_lovaszTheta {V : Type*} [Fintype V] (G : SimpleGraph V) :
    sSup ((fun X : Matrix V V ℝ ↦ (allOnesMatrix V * X).trace) ''
      {X | IsThetaSdpFeasible G X}) = G.lovaszTheta := by
  rw [G.lovaszTheta_eq_sSup_trace_allOnes_mul]
  have hset : {X | IsThetaSdpFeasible G X} = G.lovaszThetaSet :=
    Set.ext fun X ↦ isThetaSdpFeasible_iff_mem_lovaszThetaSet G X
  rw [hset]; rfl

/-- Doubly nonnegative (DNN) relaxation feasibility for the stability number: adds `X u v ≥ 0` on
all non-edges `¬ G.Adj u v`. -/
@[expose] def IsThetaPrimeSdpFeasible {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : Matrix V V ℝ) : Prop := X.PosSemidef ∧ X.trace = 1 ∧
  (∀ u v : V, G.Adj u v → X u v = 0) ∧ ∀ u v : V, ¬ G.Adj u v → 0 ≤ X u v
lemma isThetaPrimeSdpFeasible_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : Matrix V V ℝ) : IsThetaPrimeSdpFeasible G X = (X.PosSemidef ∧ X.trace = 1 ∧
      (∀ u v : V, G.Adj u v → X u v = 0) ∧ ∀ u v : V, ¬ G.Adj u v → 0 ≤ X u v) := rfl
@[simp, grind =] lemma isThetaPrimeSdpFeasible_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : Matrix V V ℝ) : IsThetaPrimeSdpFeasible G X ↔ (X.PosSemidef ∧ X.trace = 1 ∧
      (∀ u v : V, G.Adj u v → X u v = 0) ∧ ∀ u v : V, ¬ G.Adj u v → 0 ≤ X u v) := Iff.rfl

/-- Exact equivalence between `IsThetaPrimeSdpFeasible G X` and Schrijver's feasible spectraplex
`X ∈ G.schrijverThetaSet`. -/
theorem isThetaPrimeSdpFeasible_iff_mem_schrijverThetaSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Matrix V V ℝ) :
    IsThetaPrimeSdpFeasible G X ↔ X ∈ G.schrijverThetaSet := by
  rw [isThetaPrimeSdpFeasible_iff, SimpleGraph.mem_schrijverThetaSet_iff]
  refine ⟨fun ⟨hpsd, htr, hadj, hnn⟩ ↦ ⟨hpsd, htr, hadj, fun u v ↦ ?_⟩,
    fun ⟨hpsd, htr, hadj, hnn⟩ ↦ ⟨hpsd, htr, hadj, fun u v _ ↦ hnn u v⟩⟩
  by_cases huv : G.Adj u v <;> [rw [hadj u v huv]; exact hnn u v huv]

/-- Off-diagonal non-edge nonnegativity (`u ≠ v → ¬ G.Adj u v → 0 ≤ X u v`) already suffices for
membership in `G.schrijverThetaSet` because `X.PosSemidef` forces `0 ≤ X u u` on the diagonal. -/
theorem mem_schrijverThetaSet_iff_offDiag_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Matrix V V ℝ) :
    (X.PosSemidef ∧ X.trace = 1 ∧ (∀ u v : V, G.Adj u v → X u v = 0) ∧
      ∀ u v : V, u ≠ v → ¬ G.Adj u v → 0 ≤ X u v) ↔ X ∈ G.schrijverThetaSet := by
  rw [← isThetaPrimeSdpFeasible_iff_mem_schrijverThetaSet, isThetaPrimeSdpFeasible_iff]
  refine ⟨fun ⟨hpsd, htr, hadj, hnn⟩ ↦ ⟨hpsd, htr, hadj, fun u v hn ↦ ?_⟩,
    fun ⟨hpsd, htr, hadj, hnn⟩ ↦ ⟨hpsd, htr, hadj, fun u v _ hn ↦ hnn u v hn⟩⟩
  by_cases huv : u = v
  · subst huv; exact hpsd.diag_nonneg
  · exact hnn u v huv hn

/-- The DNN stability relaxation optimum equals `G.schrijverTheta`. -/
theorem thetaPrimeSdpOptVal_eq_schrijverTheta {V : Type*} [Fintype V] (G : SimpleGraph V) :
    sSup ((fun X : Matrix V V ℝ ↦ (allOnesMatrix V * X).trace) ''
      {X | IsThetaPrimeSdpFeasible G X}) = G.schrijverTheta := by
  rw [SimpleGraph.schrijverTheta_def]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, trace_allOnesMatrix_mul,
    isThetaPrimeSdpFeasible_iff_mem_schrijverThetaSet]

/-- **Stability-number SDP sandwich**: on any nonempty finite simple graph `G`, the DNN relaxation
optimal value `ϑ'(G)` sits between `α(G)` and `ϑ(G)`. -/
theorem indepNum_le_thetaPrimeSdpOptVal_le_lovaszTheta {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ sSup ((fun X : Matrix V V ℝ ↦ (allOnesMatrix V * X).trace) ''
      {X | IsThetaPrimeSdpFeasible G X}) ∧
    sSup ((fun X : Matrix V V ℝ ↦ (allOnesMatrix V * X).trace) ''
      {X | IsThetaPrimeSdpFeasible G X}) ≤ G.lovaszTheta := by
  rw [thetaPrimeSdpOptVal_eq_schrijverTheta]
  exact ⟨G.indepNum_le_schrijverTheta, G.schrijverTheta_le_lovaszTheta⟩

end StabilityNumberSection

/-! ### 3. Single-row facility layout problem (SRFLP) SDP relaxation -/

section SrflpSection

/-- Strictly ordered facility pairs `(i, j)` with `i < j` in `Fin n`. -/
abbrev OrderedPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- Cardinality of `OrderedPair n` equals `n.choose 2`. -/
theorem card_orderedPair (n : ℕ) : Fintype.card (OrderedPair n) = n.choose 2 := by
  rw [Fintype.card_subtype]; simpa using Fintype.card_product_filter_lt (α := Fin n)

/-- Canonical ordered pair associated with two distinct facilities `u ≠ v`. -/
@[expose] def orderedPairOfNe {n : ℕ} (u v : Fin n) (h : u ≠ v) : OrderedPair n :=
  if hlt : u < v then ⟨(u, v), hlt⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩
lemma orderedPairOfNe_def {n : ℕ} (u v : Fin n) (h : u ≠ v) : orderedPairOfNe u v h =
    if hlt : u < v then ⟨(u, v), hlt⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩ := rfl
@[simp, grind =] lemma orderedPairOfNe_of_lt {n : ℕ} {u v : Fin n} (h : u < v) :
    orderedPairOfNe u v (ne_of_lt h) = ⟨(u, v), h⟩ := by simp [orderedPairOfNe_def, h]
@[simp, grind =] lemma orderedPairOfNe_of_gt {n : ℕ} {u v : Fin n} (h : v < u) :
    orderedPairOfNe u v (ne_of_gt h) = ⟨(v, u), h⟩ := by simp [orderedPairOfNe_def, not_lt_of_gt h]

/-- Orientation sign `+1` when `u < v` and `-1` otherwise (`v < u` for distinct `u, v`). -/
@[expose] def orderedSign {n : ℕ} (u v : Fin n) : ℝ := if u < v then 1 else -1
lemma orderedSign_def {n : ℕ} (u v : Fin n) : orderedSign u v = if u < v then 1 else -1 := rfl
@[simp, grind =] lemma orderedSign_apply {n : ℕ} (u v : Fin n) :
    orderedSign u v = if u < v then 1 else -1 := rfl

/-- Ising spin vector `z_π ∈ {-1, 1}^{OrderedPair n}` encoding pairwise facility precedence under
layout `π`: `+1` if `i` precedes `j`, `-1` if `j` precedes `i`. -/
@[expose] def srflpSpin {n : ℕ} (π : Equiv.Perm (Fin n)) (p : OrderedPair n) : ℝ :=
  if π.symm p.1.1 < π.symm p.1.2 then 1 else -1
lemma srflpSpin_def {n : ℕ} (π : Equiv.Perm (Fin n)) (p : OrderedPair n) :
    srflpSpin π p = if π.symm p.1.1 < π.symm p.1.2 then 1 else -1 := rfl
@[simp, grind =] lemma srflpSpin_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (p : OrderedPair n) :
    srflpSpin π p = if π.symm p.1.1 < π.symm p.1.2 then 1 else -1 := rfl

/-- `srflpSpin π` is an Ising spin vector. -/
theorem isIsingSpinVec_srflpSpin {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Optimization.Qubo.IsIsingSpinVec (srflpSpin π) := fun p ↦ by
  by_cases h : π.symm p.1.1 < π.symm p.1.2 <;> simp [h]

/-- Basic SRFLP SDP relaxation feasibility on `OrderedPair n`. -/
@[expose] def IsSrflpSdpFeasible {n : ℕ} (X : Matrix (OrderedPair n) (OrderedPair n) ℝ) : Prop :=
  X.PosSemidef ∧ (∀ p : OrderedPair n, X p p = 1) ∧
    ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k), X ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ -
      X ⟨(i, j), hij⟩ ⟨(i, k), hij.trans hjk⟩ - X ⟨(i, k), hij.trans hjk⟩ ⟨(j, k), hjk⟩ = -1
lemma isSrflpSdpFeasible_def {n : ℕ} (X : Matrix (OrderedPair n) (OrderedPair n) ℝ) :
    IsSrflpSdpFeasible X = (X.PosSemidef ∧ (∀ p : OrderedPair n, X p p = 1) ∧
      ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k), X ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ -
        X ⟨(i, j), hij⟩ ⟨(i, k), hij.trans hjk⟩ - X ⟨(i, k), hij.trans hjk⟩ ⟨(j, k), hjk⟩ = -1) :=
  rfl
@[simp, grind =] lemma isSrflpSdpFeasible_iff {n : ℕ}
    (X : Matrix (OrderedPair n) (OrderedPair n) ℝ) : IsSrflpSdpFeasible X ↔
      (X.PosSemidef ∧ (∀ p : OrderedPair n, X p p = 1) ∧
        ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k), X ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ -
          X ⟨(i, j), hij⟩ ⟨(i, k), hij.trans hjk⟩ - X ⟨(i, k), hij.trans hjk⟩ ⟨(j, k), hjk⟩ = -1) :=
  Iff.rfl

/-- Strengthened SRFLP SDP relaxation feasibility adding all triangle inequalities over triples of
ordered facility pairs. -/
@[expose] def IsSrflpMetSdpFeasible {n : ℕ} (X : Matrix (OrderedPair n) (OrderedPair n) ℝ) : Prop :=
  IsSrflpSdpFeasible X ∧ ∀ p q r : OrderedPair n, -1 ≤ X p q + X p r + X q r ∧
    -1 ≤ X p q - X p r - X q r ∧ -1 ≤ -X p q + X p r - X q r ∧ -1 ≤ -X p q - X p r + X q r
lemma isSrflpMetSdpFeasible_def {n : ℕ} (X : Matrix (OrderedPair n) (OrderedPair n) ℝ) :
    IsSrflpMetSdpFeasible X = (IsSrflpSdpFeasible X ∧ ∀ p q r : OrderedPair n,
      -1 ≤ X p q + X p r + X q r ∧ -1 ≤ X p q - X p r - X q r ∧
      -1 ≤ -X p q + X p r - X q r ∧ -1 ≤ -X p q - X p r + X q r) := rfl
@[simp, grind =] lemma isSrflpMetSdpFeasible_iff {n : ℕ}
    (X : Matrix (OrderedPair n) (OrderedPair n) ℝ) : IsSrflpMetSdpFeasible X ↔
      (IsSrflpSdpFeasible X ∧ ∀ p q r : OrderedPair n, -1 ≤ X p q + X p r + X q r ∧
        -1 ≤ X p q - X p r - X q r ∧ -1 ≤ -X p q + X p r - X q r ∧ -1 ≤ -X p q - X p r + X q r) :=
  Iff.rfl

/-- Any layout permutation `π` produces a feasible point `X = z_π z_πᵀ` for the basic SRFLP SDP
relaxation. -/
theorem isSrflpSdpFeasible_vecMulVec_srflpSpin {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSrflpSdpFeasible (Matrix.vecMulVec (srflpSpin π) (srflpSpin π)) := by
  have hz := isIsingSpinVec_srflpSpin π
  refine ⟨Matrix.posSemidef_vecMulVec_self _, fun p ↦ ?_, fun i j k hij hjk ↦ ?_⟩
  · rw [Matrix.vecMulVec_apply, ← sq]; exact hz.sq_eq_one p
  · set a := srflpSpin π ⟨(i, j), hij⟩; set b := srflpSpin π ⟨(i, k), hij.trans hjk⟩
    set c := srflpSpin π ⟨(j, k), hjk⟩
    have htrans : b = a ∨ b = c := by
      rcases lt_or_gt_of_ne (π.symm.injective.ne hij.ne) with hijp | hijp <;>
        rcases lt_or_gt_of_ne (π.symm.injective.ne hjk.ne) with hjkp | hjkp
      · left; simp [a, b, hijp, hijp.trans hjkp]
      · by_cases hikp : π.symm i < π.symm k
        · left; simp [a, b, hijp, hikp]
        · right; simp [b, c, hikp, lt_asymm hjkp]
      · by_cases hikp : π.symm i < π.symm k
        · right; simp [b, c, hikp, hjkp]
        · left; simp [a, b, lt_asymm hijp, hikp]
      · left; simp [a, b, lt_asymm hijp, lt_asymm (hjkp.trans hijp)]
    have hquad : (b - a) * (b - c) = 0 := by rcases htrans with h | h <;> rw [h] <;> simp
    have hb2 : b ^ 2 = 1 := hz.sq_eq_one _
    simp only [Matrix.vecMulVec_apply]; change a * c - a * b - b * c = -1
    linarith [hquad, hb2, show (b - a) * (b - c) = b ^ 2 - a * b - b * c + a * c by ring]

/-- Every layout permutation `π` produces a feasible point `X = z_π z_πᵀ` for the
triangle-strengthened SRFLP SDP relaxation. -/
theorem isSrflpMetSdpFeasible_vecMulVec_srflpSpin {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSrflpMetSdpFeasible (Matrix.vecMulVec (srflpSpin π) (srflpSpin π)) :=
  ⟨isSrflpSdpFeasible_vecMulVec_srflpSpin π,
    fun p q r ↦ vecMulVec_isIsingSpinVec_triangle (isIsingSpinVec_srflpSpin π) p q r⟩

/-- Under any index equivalence `e : OrderedPair n ≃ Fin (n.choose 2)`, reindexing `z_π z_πᵀ`
satisfies `HasTriangleInequalities` on `Fin (n.choose 2)`. -/
theorem hasTriangleInequalities_submatrix_srflpSpin {n : ℕ} (π : Equiv.Perm (Fin n))
    (e : OrderedPair n ≃ Fin (n.choose 2)) :
    HasTriangleInequalities
      ((Matrix.vecMulVec (srflpSpin π) (srflpSpin π)).submatrix e.symm e.symm) := by
  intro i j k _ _
  simpa [Matrix.submatrix_apply] using vecMulVec_isIsingSpinVec_triangle
    (isIsingSpinVec_srflpSpin π) (e.symm i) (e.symm j) (e.symm k)

/-- **Spin-to-betweenness bridge**: for distinct `u ≠ v` and `k ∉ {u, v}`,
`FacilityLayout.betweennessIndicator π u k v` equals `(1 - s_uk * s_vk) / 2` expressed via
`orderedSign`, `orderedPairOfNe`, and `Matrix.vecMulVec (srflpSpin π) (srflpSpin π)`. -/
theorem betweennessIndicator_eq_srflpSpin_mul {n : ℕ} (π : Equiv.Perm (Fin n))
    {u v k : Fin n} (hku : k ≠ u) (hkv : k ≠ v) :
    FacilityLayout.betweennessIndicator (R := ℝ) π u k v =
      (1 - orderedSign u k * orderedSign v k *
        (Matrix.vecMulVec (srflpSpin π) (srflpSpin π))
          (orderedPairOfNe u k hku.symm) (orderedPairOfNe v k hkv.symm)) / 2 := by
  have hs : ∀ a b : Fin n, ∀ hab : a ≠ b,
      orderedSign a b * srflpSpin π (orderedPairOfNe a b hab) =
        if π.symm a < π.symm b then 1 else -1 := fun a b hab ↦ by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · simp [hlt]
    · have hne : π.symm a ≠ π.symm b := π.symm.injective.ne hab
      simp only [orderedSign_apply, not_lt_of_gt hgt, ↓reduceIte, orderedPairOfNe_of_gt hgt,
        srflpSpin_apply]
      by_cases hlt' : π.symm b < π.symm a
      · simp [hlt', lt_asymm hlt']
      · simp [hlt', lt_of_le_of_ne (not_lt.mp hlt') hne]
  have hprod : orderedSign u k * orderedSign v k * (Matrix.vecMulVec (srflpSpin π) (srflpSpin π))
      (orderedPairOfNe u k hku.symm) (orderedPairOfNe v k hkv.symm) =
      (if π.symm u < π.symm k then (1 : ℝ) else -1) * (if π.symm v < π.symm k then 1 else -1) := by
    rw [Matrix.vecMulVec_apply, show orderedSign u k * orderedSign v k * (srflpSpin π _ *
      srflpSpin π _) = (orderedSign u k * srflpSpin π (orderedPairOfNe u k hku.symm)) *
        (orderedSign v k * srflpSpin π (orderedPairOfNe v k hkv.symm)) by ring,
      hs u k hku.symm, hs v k hkv.symm]
  rw [hprod]
  simp only [FacilityLayout.betweennessIndicator_def, FacilityLayout.isFacilityBetween_iff]
  have hku' : π.symm k ≠ π.symm u := π.symm.injective.ne hku
  have hkv' : π.symm k ≠ π.symm v := π.symm.injective.ne hkv
  by_cases huk : π.symm u < π.symm k <;> by_cases hvk : π.symm v < π.symm k
  · simp [huk, hvk, lt_asymm hvk, lt_asymm huk]
  · simp [huk, hvk, lt_of_le_of_ne (not_lt.mp hvk) hkv']
  · simp [huk, hvk, lt_of_le_of_ne (not_lt.mp huk) hku']
  · simp [huk, hvk, lt_of_le_of_ne (not_lt.mp huk) hku', lt_of_le_of_ne (not_lt.mp hvk) hkv']

/-- Symmetrized elementary contribution of triple `(i, j, k)` to entry `(p, q)` of
`srflpCostMatrix`. -/
@[expose] noncomputable def srflpTerm {n : ℕ} (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (p q : OrderedPair n) (i j k : Fin n) : ℝ :=
  if h : k ≠ i ∧ k ≠ j then
    let pik := orderedPairOfNe i k h.1.symm; let pjk := orderedPairOfNe j k h.2.symm
    let c := -(1 / 4 : ℝ) * w i j * ℓ k * orderedSign i k * orderedSign j k
    (if p = pik ∧ q = pjk then c else 0) + (if p = pjk ∧ q = pik then c else 0)
  else 0
lemma srflpTerm_def {n : ℕ} (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (p q : OrderedPair n) (i j k : Fin n) : srflpTerm ℓ w p q i j k =
    if h : k ≠ i ∧ k ≠ j then
      let pik := orderedPairOfNe i k h.1.symm; let pjk := orderedPairOfNe j k h.2.symm
      let c := -(1 / 4 : ℝ) * w i j * ℓ k * orderedSign i k * orderedSign j k
      (if p = pik ∧ q = pjk then c else 0) + (if p = pjk ∧ q = pik then c else 0)
    else 0 := rfl
@[simp, grind =] lemma srflpTerm_apply {n : ℕ} (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (p q : OrderedPair n) (i j k : Fin n) : srflpTerm ℓ w p q i j k =
    if h : k ≠ i ∧ k ≠ j then
      let pik := orderedPairOfNe i k h.1.symm; let pjk := orderedPairOfNe j k h.2.symm
      let c := -(1 / 4 : ℝ) * w i j * ℓ k * orderedSign i k * orderedSign j k
      (if p = pik ∧ q = pjk then c else 0) + (if p = pjk ∧ q = pik then c else 0)
    else 0 := rfl

/-- Symmetrized SRFLP SDP cost matrix `C ∈ S^{OrderedPair n}` built from lengths `ℓ` and flow
weights `w`. -/
@[expose] noncomputable def srflpCostMatrix {n : ℕ} (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    Matrix (OrderedPair n) (OrderedPair n) ℝ :=
  Matrix.of fun p q ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j), srflpTerm ℓ w p q i j k
lemma srflpCostMatrix_def {n : ℕ} (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    srflpCostMatrix ℓ w = Matrix.of fun p q ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j), srflpTerm ℓ w p q i j k := rfl
@[simp, grind =] lemma srflpCostMatrix_apply {n : ℕ} (ℓ : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (p q : OrderedPair n) :
    srflpCostMatrix ℓ w p q = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j), srflpTerm ℓ w p q i j k := rfl

/-- `srflpCostMatrix ℓ w` is symmetric. -/
theorem isSymm_srflpCostMatrix {n : ℕ} (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    (srflpCostMatrix ℓ w).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, srflpCostMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : k ≠ i ∧ k ≠ j
  · simp only [srflpTerm_def, dite_pos_eq h, and_comm (a := q = _), add_comm]
  · simp [h]

/-- Constant offset `c₀` accompanying `srflpCostMatrix ℓ w` so that
`⟨C, z_π z_πᵀ⟩ + c₀ = FacilityLayout.facObj ℓ w π`. -/
@[expose] noncomputable def srflpConst {n : ℕ} (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * ((∑ k : Fin n, ℓ k) / 2)
lemma srflpConst_def {n : ℕ} (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ) : srflpConst ℓ w =
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * ((∑ k : Fin n, ℓ k) / 2) := rfl
@[simp, grind =] lemma srflpConst_eq_sum {n : ℕ} (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    srflpConst ℓ w =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * ((∑ k : Fin n, ℓ k) / 2) := rfl

private lemma sum_pair_comm_finset {n : ℕ} {α : Type} (s : Finset α)
    (g : OrderedPair n → OrderedPair n → α → ℝ) :
    (∑ p : OrderedPair n, ∑ q : OrderedPair n, ∑ x ∈ s, g p q x) =
      ∑ x ∈ s, ∑ p : OrderedPair n, ∑ q : OrderedPair n, g p q x := by
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm

private lemma trace_srflpCostMatrix_mul_of_isSymm {n : ℕ} (ℓ : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) {X : Matrix (OrderedPair n) (OrderedPair n) ℝ} (hX : X.IsSymm) :
    (srflpCostMatrix ℓ w * X).trace =
      -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        w i j * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j),
          if h : k ≠ i ∧ k ≠ j then ℓ k * orderedSign i k * orderedSign j k *
            X (orderedPairOfNe i k h.1.symm) (orderedPairOfNe j k h.2.symm) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, srflpCostMatrix_apply,
    Finset.sum_mul]
  rw [sum_pair_comm_finset Finset.univ, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_pair_comm_finset (Finset.univ.filter (i < ·)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_pair_comm_finset (Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j)),
    ← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : k ≠ i ∧ k ≠ j := (Finset.mem_filter.mp hk).2; rw [dite_pos_eq hne]
  set pik := orderedPairOfNe i k hne.1.symm; set pjk := orderedPairOfNe j k hne.2.symm
  set c := -(1 / 4 : ℝ) * w i j * ℓ k * orderedSign i k * orderedSign j k
  have hterm : ∀ p q : OrderedPair n, srflpTerm ℓ w p q i j k * X q p =
      (if p = pik ∧ q = pjk then c * X q p else 0) +
        (if p = pjk ∧ q = pik then c * X q p else 0) := fun p q ↦ by
    rw [srflpTerm_def, dite_pos_eq hne]; dsimp only [c]; split_ifs <;> ring
  have hsing : ∀ a b : OrderedPair n, (∑ p : OrderedPair n, ∑ q : OrderedPair n,
      if p = a ∧ q = b then c * X q p else 0) = c * X b a := fun a b ↦ by
    rw [Finset.sum_eq_single a (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hp])
      (fun h ↦ (h (Finset.mem_univ _)).elim), Finset.sum_eq_single b
        (fun q _ hq ↦ by simp [hq]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [hsing pik pjk, hsing pjk pik, hX.apply pik pjk]; dsimp only [c]; ring

/-- **Exact SRFLP SDP cost representation**: for any lengths `ℓ`, weights `w`, and layout `π`,
`(srflpCostMatrix ℓ w * (z_π z_πᵀ)).trace + srflpConst ℓ w = FacilityLayout.facObj ℓ w π`. -/
theorem trace_srflpCostMatrix_mul_add_srflpConst_eq_facObj {n : ℕ}
    (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    (srflpCostMatrix ℓ w * Matrix.vecMulVec (srflpSpin π) (srflpSpin π)).trace +
        srflpConst ℓ w = FacilityLayout.facObj ℓ w π := by
  let X := Matrix.vecMulVec (srflpSpin π) (srflpSpin π)
  have hX : X.IsSymm := by ext p q; simp [X, Matrix.vecMulVec_apply, mul_comm]
  rw [trace_srflpCostMatrix_mul_of_isSymm ℓ w hX, srflpConst_def, FacilityLayout.facObj_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  rw [FacilityLayout.facDist_eq_amaralDist ℓ π (ne_of_lt hij)]
  have hsum_ℓ : (ℓ i + ℓ j) / 2 +
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j), ℓ k * (1 / 2 : ℝ) =
      (∑ k : Fin n, ℓ k) / 2 := by
    have heq : (Finset.univ.erase i).erase j =
        Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j) := by
      ext k; simp [Finset.mem_erase, and_comm]
    have hpart : (∑ k : Fin n, ℓ k) = ℓ i + ℓ j +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j), ℓ k := by
      rw [← Finset.add_sum_erase Finset.univ ℓ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) ℓ
          (Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, Finset.mem_univ j⟩), heq]; ring
    rw [hpart, ← Finset.sum_mul]; ring
  have hvar : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j),
        ℓ k * FacilityLayout.betweennessIndicator (R := ℝ) π i k j) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j), ℓ k * (1 / 2 : ℝ)) -
      (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j),
        if h : k ≠ i ∧ k ≠ j then ℓ k * orderedSign i k * orderedSign j k *
          X (orderedPairOfNe i k h.1.symm) (orderedPairOfNe j k h.2.symm) else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k ≠ i ∧ k ≠ j := (Finset.mem_filter.mp hk).2
    rw [dite_pos_eq hne, betweennessIndicator_eq_srflpSpin_mul π hne.1 hne.2]
    change ℓ k * ((1 - orderedSign i k * orderedSign j k *
      X (orderedPairOfNe i k hne.1.symm) (orderedPairOfNe j k hne.2.symm)) / 2) = _; ring
  rw [hvar, mul_add, mul_sub, ← hsum_ℓ]; ring

/-- Existential summary of the exact SRFLP SDP cost representation. -/
theorem exists_srflpCostMatrix_const_eq_facObj {n : ℕ} (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    ∃ (c₀ : ℝ) (C : Matrix (OrderedPair n) (OrderedPair n) ℝ), C.IsSymm ∧ ∀ π : Equiv.Perm (Fin n),
      (C * Matrix.vecMulVec (srflpSpin π) (srflpSpin π)).trace + c₀ = FacilityLayout.facObj ℓ w π :=
  ⟨srflpConst ℓ w, srflpCostMatrix ℓ w, isSymm_srflpCostMatrix ℓ w,
    fun π ↦ trace_srflpCostMatrix_mul_add_srflpConst_eq_facObj ℓ w π⟩

/-- Every entry of a basic SRFLP SDP feasible matrix lies in `[-1, 1]`. -/
theorem abs_apply_le_one_of_isSrflpSdpFeasible {n : ℕ}
    {X : Matrix (OrderedPair n) (OrderedPair n) ℝ} (hX : IsSrflpSdpFeasible X)
    (p q : OrderedPair n) : |X p q| ≤ 1 := by
  simpa [Real.norm_eq_abs] using
    Matrix.PosSemidef.norm_le_of_norm_apply_self_le hX.1 (fun r ↦ by simp [hX.2.1 r]) p q

/-- The SRFLP basic SDP objective set is bounded below. -/
theorem bddBelow_srflpSdpObj {n : ℕ} (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    BddBelow ((fun X : Matrix (OrderedPair n) (OrderedPair n) ℝ ↦
      (srflpCostMatrix ℓ w * X).trace + srflpConst ℓ w) '' {X | IsSrflpSdpFeasible X}) := by
  refine ⟨-(∑ p : OrderedPair n, ∑ q : OrderedPair n, |srflpCostMatrix ℓ w p q|) +
    srflpConst ℓ w, fun _ ⟨X, hX, he⟩ ↦ ?_⟩
  rw [← he]; suffices h : -(∑ p : OrderedPair n, ∑ q : OrderedPair n, |srflpCostMatrix ℓ w p q|) ≤
      (srflpCostMatrix ℓ w * X).trace by linarith
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
  have hle : |srflpCostMatrix ℓ w p q * X q p| ≤ |srflpCostMatrix ℓ w p q| := by
    rw [abs_mul]; calc |srflpCostMatrix ℓ w p q| * |X q p| ≤ |srflpCostMatrix ℓ w p q| * 1 :=
        mul_le_mul_of_nonneg_left (abs_apply_le_one_of_isSrflpSdpFeasible hX q p) (abs_nonneg _)
      _ = |srflpCostMatrix ℓ w p q| := mul_one _
  exact (neg_le_neg hle).trans (neg_abs_le _)

/-- The SRFLP triangle-strengthened SDP objective set is bounded below. -/
theorem bddBelow_srflpMetSdpObj {n : ℕ} (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    BddBelow ((fun X : Matrix (OrderedPair n) (OrderedPair n) ℝ ↦
      (srflpCostMatrix ℓ w * X).trace + srflpConst ℓ w) '' {X | IsSrflpMetSdpFeasible X}) :=
  (bddBelow_srflpSdpObj ℓ w).mono (Set.image_mono fun _ hX ↦ hX.1)

/-- **SRFLP SDP lower-bound soundness**: both the basic SRFLP SDP relaxation and its
triangle-strengthened counterpart lower-bound `FacilityLayout.facObj ℓ w π` for every layout `π`. -/
theorem srflpSdpOptVal_le_facObj {n : ℕ} (ℓ : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    sInf ((fun X : Matrix (OrderedPair n) (OrderedPair n) ℝ ↦
        (srflpCostMatrix ℓ w * X).trace + srflpConst ℓ w) '' {X | IsSrflpSdpFeasible X}) ≤
      sInf ((fun X : Matrix (OrderedPair n) (OrderedPair n) ℝ ↦
        (srflpCostMatrix ℓ w * X).trace + srflpConst ℓ w) '' {X | IsSrflpMetSdpFeasible X}) ∧
    sInf ((fun X : Matrix (OrderedPair n) (OrderedPair n) ℝ ↦
        (srflpCostMatrix ℓ w * X).trace + srflpConst ℓ w) '' {X | IsSrflpMetSdpFeasible X}) ≤
      FacilityLayout.facObj ℓ w π := by
  refine ⟨csInf_le_csInf (bddBelow_srflpSdpObj ℓ w) ⟨_, ⟨Matrix.vecMulVec (srflpSpin π)
      (srflpSpin π), isSrflpMetSdpFeasible_vecMulVec_srflpSpin π, rfl⟩⟩
    (Set.image_mono fun _ hX ↦ hX.1), ?_⟩
  rw [← trace_srflpCostMatrix_mul_add_srflpConst_eq_facObj ℓ w π]
  exact csInf_le (bddBelow_srflpMetSdpObj ℓ w) ⟨Matrix.vecMulVec (srflpSpin π) (srflpSpin π),
    isSrflpMetSdpFeasible_vecMulVec_srflpSpin π, rfl⟩

/-- Under nonnegative facility lengths and flow weights, `0 ≤ FacilityLayout.facObj ℓ w π₀` and
the SRFLP SDP relaxation optimal value is at most the minimum SRFLP layout cost. -/
theorem srflpSdpOptVal_le_opt_facObj {n : ℕ} {ℓ : Fin n → ℝ} {w : Fin n → Fin n → ℝ}
    (hℓ : ∀ u, 0 ≤ ℓ u) (hw : ∀ u v, 0 ≤ w u v) :
    ∃ π₀ : Equiv.Perm (Fin n),
      (∀ π : Equiv.Perm (Fin n), FacilityLayout.facObj ℓ w π₀ ≤ FacilityLayout.facObj ℓ w π) ∧
      0 ≤ FacilityLayout.facObj ℓ w π₀ ∧
      sInf ((fun X : Matrix (OrderedPair n) (OrderedPair n) ℝ ↦
        (srflpCostMatrix ℓ w * X).trace + srflpConst ℓ w) '' {X | IsSrflpSdpFeasible X}) ≤
      FacilityLayout.facObj ℓ w π₀ := by
  obtain ⟨π₀, hmin⟩ := FacilityLayout.exists_optimal_facObj_layout ℓ w
  refine ⟨π₀, hmin, ?_,
    (srflpSdpOptVal_le_facObj ℓ w π₀).1.trans (srflpSdpOptVal_le_facObj ℓ w π₀).2⟩
  rw [FacilityLayout.facObj_def]
  exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (hw u v) (FacilityLayout.facDist_nonneg ℓ hℓ π₀ u v)

end SrflpSection

/-! ### 4. Edge expansion problem and its SDP / DNN relaxations -/

section EdgeExpansionSection

/-- The edge expansion `min_{∅ ≠ S ⊂neq V} |E(S, V \ S)| / min(|S|, |V \ S|)` of a finite simple
graph `G`. -/
@[expose]
noncomputable def edgeExpansion {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  sInf ((fun S : Finset (Fin n) ↦
    (G.edgeCutCount S : ℝ) / ((min S.card Sᶜ.card : ℕ) : ℝ)) ''
      {S : Finset (Fin n) | S.Nonempty ∧ S ≠ Finset.univ})

lemma edgeExpansion_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    edgeExpansion G = sInf ((fun S : Finset (Fin n) ↦
      (G.edgeCutCount S : ℝ) / ((min S.card Sᶜ.card : ℕ) : ℝ)) ''
        {S : Finset (Fin n) | S.Nonempty ∧ S ≠ Finset.univ}) := rfl

/-- The `(n + 1) × (n + 1)` lifted symmetric block matrix `[[X, x], [xᵀ, ρ]]` on `Fin n ⊕ Fin 1`. -/
@[expose] def edgeExpansionBlock {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (ρ : ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks X (Matrix.replicateCol (Fin 1) x) (Matrix.replicateRow (Fin 1) x)
    (Matrix.of fun _ _ : Fin 1 ↦ ρ)
lemma edgeExpansionBlock_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (ρ : ℝ) :
    edgeExpansionBlock X x ρ = Matrix.fromBlocks X (Matrix.replicateCol (Fin 1) x)
      (Matrix.replicateRow (Fin 1) x) (Matrix.of fun _ _ : Fin 1 ↦ ρ) := rfl
@[simp, grind =] lemma edgeExpansionBlock_inl_inl {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (ρ : ℝ) (i j : Fin n) :
    edgeExpansionBlock X x ρ (Sum.inl i) (Sum.inl j) = X i j := rfl
@[simp, grind =] lemma edgeExpansionBlock_inl_inr {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (ρ : ℝ) (i : Fin n) (k : Fin 1) :
    edgeExpansionBlock X x ρ (Sum.inl i) (Sum.inr k) = x i := rfl
@[simp, grind =] lemma edgeExpansionBlock_inr_inl {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (ρ : ℝ) (k : Fin 1) (j : Fin n) :
    edgeExpansionBlock X x ρ (Sum.inr k) (Sum.inl j) = x j := rfl
@[simp, grind =] lemma edgeExpansionBlock_inr_inr {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (ρ : ℝ) (k l : Fin 1) :
    edgeExpansionBlock X x ρ (Sum.inr k) (Sum.inr l) = ρ := rfl

/-- Basic SDP relaxation feasibility for the edge expansion problem on `n` vertices. -/
@[expose] def IsEdgeExpansionSdpFeasible {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (ρ : ℝ) : Prop :=
  X.trace = 1 ∧ X.diag = x ∧ (1 : ℝ) / ((n / 2 : ℕ) : ℝ) ≤ ρ ∧ ρ ≤ 1 ∧
  (allOnesMatrix (Fin n) * X).trace ≤ ((n / 2 : ℕ) : ℝ) ∧ (edgeExpansionBlock X x ρ).PosSemidef
lemma isEdgeExpansionSdpFeasible_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (ρ : ℝ) : IsEdgeExpansionSdpFeasible X x ρ = (X.trace = 1 ∧ X.diag = x ∧
      (1 : ℝ) / ((n / 2 : ℕ) : ℝ) ≤ ρ ∧ ρ ≤ 1 ∧
      (allOnesMatrix (Fin n) * X).trace ≤ ((n / 2 : ℕ) : ℝ) ∧
      (edgeExpansionBlock X x ρ).PosSemidef) := rfl
@[simp, grind =] lemma isEdgeExpansionSdpFeasible_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (ρ : ℝ) : IsEdgeExpansionSdpFeasible X x ρ ↔ (X.trace = 1 ∧ X.diag = x ∧
      (1 : ℝ) / ((n / 2 : ℕ) : ℝ) ≤ ρ ∧ ρ ≤ 1 ∧
      (allOnesMatrix (Fin n) * X).trace ≤ ((n / 2 : ℕ) : ℝ) ∧
      (edgeExpansionBlock X x ρ).PosSemidef) := Iff.rfl

/-- Strengthened DNN relaxation feasibility for the edge expansion problem, adding entrywise
nonnegativity of `X` and `x`. -/
@[expose] def IsEdgeExpansionDnnFeasible {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (ρ : ℝ) : Prop :=
  IsEdgeExpansionSdpFeasible X x ρ ∧ (∀ i j : Fin n, 0 ≤ X i j) ∧ (∀ i : Fin n, 0 ≤ x i)
lemma isEdgeExpansionDnnFeasible_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (ρ : ℝ) : IsEdgeExpansionDnnFeasible X x ρ =
      (IsEdgeExpansionSdpFeasible X x ρ ∧ (∀ i j : Fin n, 0 ≤ X i j) ∧ (∀ i : Fin n, 0 ≤ x i)) :=
  rfl
@[simp, grind =] lemma isEdgeExpansionDnnFeasible_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (ρ : ℝ) : IsEdgeExpansionDnnFeasible X x ρ ↔
      IsEdgeExpansionSdpFeasible X x ρ ∧ (∀ i j : Fin n, 0 ≤ X i j) ∧ (∀ i : Fin n, 0 ≤ x i) :=
  Iff.rfl

/-- The upper-left `n × n` block `X` of any feasible edge-expansion SDP triple is positive
semidefinite. -/
theorem posSemidef_of_isEdgeExpansionSdpFeasible {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} {ρ : ℝ} (h : IsEdgeExpansionSdpFeasible X x ρ) : X.PosSemidef := by
  have hsub : (edgeExpansionBlock X x ρ).submatrix Sum.inl Sum.inl = X := by ext i j; rfl
  exact hsub ▸ h.2.2.2.2.2.submatrix Sum.inl

/-- Any feasible edge-expansion SDP matrix has nonnegative Laplacian trace `⟨L, X⟩ ≥ 0`. -/
theorem trace_lapMatrix_mul_nonneg_of_isEdgeExpansionSdpFeasible {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {X : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} {ρ : ℝ} (h : IsEdgeExpansionSdpFeasible X x ρ) :
    0 ≤ (G.lapMatrix ℝ * X).trace :=
  (G.posSemidef_lapMatrix ℝ).trace_mul_nonneg (posSemidef_of_isEdgeExpansionSdpFeasible h)

/-- Every proper nonempty cut `S` induces a DNN-feasible (and hence SDP-feasible) solution
`(X_S, x_S, ρ_S)` whose objective `(G.lapMatrix ℝ * X_S).trace` equals the expansion ratio
`|E(S, Sᶜ)| / min(|S|, |Sᶜ|)`. -/
theorem exists_isEdgeExpansionDnnFeasible_of_cut {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {S : Finset (Fin n)}
    (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) :
    ∃ (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (ρ : ℝ), IsEdgeExpansionDnnFeasible X x ρ ∧
      (G.lapMatrix ℝ * X).trace = (G.edgeCutCount S : ℝ) / ((min S.card Sᶜ.card : ℕ) : ℝ) := by
  let T : Finset (Fin n) := if S.card ≤ Sᶜ.card then S else Sᶜ
  have hScompl_ne : Sᶜ.Nonempty := by
    by_contra! h; exact hSnu (by ext v; simpa using Finset.eq_empty_iff_forall_notMem.mp h v)
  have hT_ne : T.Nonempty := by dsimp only [T]; split_ifs <;> assumption
  have hT_card : T.card = min S.card Sᶜ.card := by
    dsimp only [T]; split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  have hT_le_half : T.card ≤ n / 2 := by
    have hsum : S.card + Sᶜ.card = n := by simp [Finset.card_add_card_compl S]
    dsimp only [T]; split_ifs <;> omega
  have hT_cut : G.edgeCutCount T = G.edgeCutCount S := by
    dsimp only [T]; split_ifs <;> [rfl; exact G.edgeCutCount_compl S]
  set t : ℝ := (T.card : ℝ)
  have ht_pos : 0 < t := Nat.cast_pos.mpr (Finset.card_pos.mpr hT_ne)
  have ht_ge_one : 1 ≤ t := by dsimp only [t]; exact_mod_cast Finset.card_pos.mpr hT_ne
  have ht_le_half : t ≤ ((n / 2 : ℕ) : ℝ) := by dsimp only [t]; exact_mod_cast hT_le_half
  let s : ℝ := (Real.sqrt t)⁻¹
  have hs_sq : s * s = t⁻¹ := by dsimp only [s]; rw [← mul_inv, Real.mul_self_sqrt ht_pos.le]
  let u : Fin n → ℝ := fun i ↦ if i ∈ T then s else 0
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u u
  let x : Fin n → ℝ := fun i ↦ if i ∈ T then t⁻¹ else 0; let ρ : ℝ := t⁻¹
  refine ⟨X, x, ρ, ⟨⟨?_, ?_, (one_div _).trans_le (inv_anti₀ ht_pos ht_le_half),
      inv_le_one_of_one_le₀ ht_ge_one, ?_, ?_⟩, fun i j ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · simp only [X, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply]
    have ht : ∀ i : Fin n, u i * u i = if i ∈ T then t⁻¹ else 0 := fun i ↦ by
      by_cases hi : i ∈ T <;> simp [u, hi, hs_sq]
    simp_rw [ht, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ ht_pos.ne'
  · ext i; by_cases hi : i ∈ T <;>
      simp [X, Matrix.diag_apply, Matrix.vecMulVec_apply, u, x, hi, hs_sq]
  · rw [trace_allOnesMatrix_mul]
    have hsum_u : ∑ i : Fin n, u i = t * s := by
      simp only [u, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul, t]
    have hprod : (∑ i : Fin n, ∑ j : Fin n, X i j) = (∑ i : Fin n, u i) * (∑ j : Fin n, u j) := by
      simp only [X, Matrix.vecMulVec_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hprod, hsum_u]
    calc (t * s) * (t * s) = t * t * (s * s) := by ring
      _ = t * t * t⁻¹ := by rw [hs_sq]
      _ = t := by rw [mul_assoc, mul_inv_cancel₀ ht_pos.ne', mul_one]
      _ ≤ ((n / 2 : ℕ) : ℝ) := ht_le_half
  · let w : Fin n ⊕ Fin 1 → ℝ := Sum.elim u fun _ ↦ s
    have hblk : edgeExpansionBlock X x ρ = Matrix.vecMulVec w w := by
      ext a b; rcases a with i | k <;> rcases b with j | l
      · simp [X, Matrix.vecMulVec_apply, w]
      · by_cases hi : i ∈ T <;> simp [x, u, w, hi, hs_sq, Matrix.vecMulVec_apply]
      · by_cases hj : j ∈ T <;> simp [x, u, w, hj, hs_sq, Matrix.vecMulVec_apply]
      · simp [ρ, w, hs_sq, Matrix.vecMulVec_apply]
    rw [hblk]; exact Matrix.posSemidef_vecMulVec_self w
  · have hu_nn : ∀ k : Fin n, 0 ≤ u k := fun k ↦ by
      by_cases hk : k ∈ T <;> simp [u, s, hk, Real.sqrt_nonneg]
    exact mul_nonneg (hu_nn i) (hu_nn j)
  · by_cases hi : i ∈ T <;> simp [x, hi, ht_pos.le]
  · rw [Matrix.trace_mul_vecMulVec]
    have hquad : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) =
        (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (u i - u j) ^ 2 else 0) / 2 := by
      simpa only [Matrix.toLinearMap₂'_apply'] using G.lapMatrix_toLinearMap₂' ℝ u
    have hsq : ∀ i j : Fin n, (if G.Adj i j then (u i - u j) ^ 2 else 0) =
        (if i ∈ T ∧ j ∉ T ∧ G.Adj i j then t⁻¹ else 0) +
          (if j ∈ T ∧ i ∉ T ∧ G.Adj i j then t⁻¹ else 0) := fun i j ↦ by
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> by_cases hadj : G.Adj i j <;>
        simp [u, hi, hj, hadj, sq, hs_sq]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, if i ∈ T ∧ j ∉ T ∧ G.Adj i j then t⁻¹ else 0) =
        (G.edgeCutCount T : ℝ) * t⁻¹ := by
      rw [G.edgeCutCount_eq_card_filter, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    have h2 : (∑ i : Fin n, ∑ j : Fin n, if j ∈ T ∧ i ∉ T ∧ G.Adj i j then t⁻¹ else 0) =
        (G.edgeCutCount T : ℝ) * t⁻¹ := by
      rw [Finset.sum_comm]
      simp_rw [show ∀ j i : Fin n, (if j ∈ T ∧ i ∉ T ∧ G.Adj i j then t⁻¹ else 0) =
        if j ∈ T ∧ i ∉ T ∧ G.Adj j i then t⁻¹ else 0 from fun j i ↦ by simp [G.adj_comm]]
      exact h1
    simp_rw [hquad, hsq, Finset.sum_add_distrib]
    rw [h1, h2, hT_cut]; dsimp only [t]; rw [hT_card, div_eq_mul_inv]; ring

/-- **Edge expansion SDP/DNN lower-bound soundness** (Section 5.5, Eq. (24), `main.tex:969`,
which explicitly assumes $|V| = n \ge 3$): for any simple graph `G` on `n ≥ 3` vertices, the basic
SDP infimum is at most the DNN infimum, which is at most `edgeExpansion G` (and both relaxation
optima are nonnegative). -/
theorem edgeExpansion_sdp_soundness {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    let sdpSet := (fun X : Matrix (Fin n) (Fin n) ℝ ↦ (G.lapMatrix ℝ * X).trace) ''
      {X | ∃ x ρ, IsEdgeExpansionSdpFeasible X x ρ}
    let dnnSet := (fun X : Matrix (Fin n) (Fin n) ℝ ↦ (G.lapMatrix ℝ * X).trace) ''
      {X | ∃ x ρ, IsEdgeExpansionDnnFeasible X x ρ}
    0 ≤ sInf sdpSet ∧ sInf sdpSet ≤ sInf dnnSet ∧ sInf dnnSet ≤ edgeExpansion G := by
  intro sdpSet dnnSet
  let S₀ : Finset (Fin n) := {⟨0, by omega⟩}
  have hS₀_ne : S₀.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_singleton_self _⟩
  have hS₀_nu : S₀ ≠ Finset.univ := fun h ↦ by
    have hmem : (⟨1, by omega⟩ : Fin n) ∈ S₀ := by rw [h]; exact Finset.mem_univ _
    simp [S₀, Fin.ext_iff] at hmem
  obtain ⟨X₀, x₀, ρ₀, hX₀, _⟩ := exists_isEdgeExpansionDnnFeasible_of_cut G hS₀_ne hS₀_nu
  have hsdp_bdd : BddBelow sdpSet := ⟨0, fun r ⟨_, ⟨_, _, hf⟩, he⟩ ↦
    he ▸ trace_lapMatrix_mul_nonneg_of_isEdgeExpansionSdpFeasible G hf⟩
  have hdnn_bdd : BddBelow dnnSet := by
    refine hsdp_bdd.mono fun r hr ↦ ?_
    rcases hr with ⟨X, ⟨x, ρ, h⟩, rfl⟩; exact ⟨X, ⟨x, ρ, h.1⟩, rfl⟩
  refine ⟨le_csInf ⟨_, ⟨X₀, ⟨x₀, ρ₀, hX₀.1⟩, rfl⟩⟩ fun r ⟨_, ⟨_, _, hf⟩, he⟩ ↦
      he ▸ trace_lapMatrix_mul_nonneg_of_isEdgeExpansionSdpFeasible G hf,
    csInf_le_csInf hsdp_bdd ⟨_, ⟨X₀, ⟨x₀, ρ₀, hX₀⟩, rfl⟩⟩
      (Set.image_mono fun X ⟨x, ρ, h⟩ ↦ ⟨x, ρ, h.1⟩), ?_⟩
  rw [edgeExpansion_def]
  refine le_csInf ⟨_, ⟨S₀, ⟨hS₀_ne, hS₀_nu⟩, rfl⟩⟩ fun r ⟨S, ⟨hSne, hSnu⟩, hr⟩ ↦ ?_
  obtain ⟨X, x, ρ, hfeas, heq⟩ := exists_isEdgeExpansionDnnFeasible_of_cut G hSne hSnu
  dsimp only at hr; rw [← hr, ← heq]; exact csInf_le hdnn_bdd ⟨X, ⟨x, ρ, hfeas⟩, rfl⟩

end EdgeExpansionSection

/-! ### 5. Randomly generated one-block and multi-block SDPs (Slater condition) -/

section RandomSdpSection

open scoped Matrix.Norms.Frobenius

/-- Frobenius norm quadratic-form bound: for any `C : Matrix V V ℝ` and `x : V → ℝ`,
`|x ⬝ᵥ (C *ᵥ x)| ≤ ‖C‖ * (x ⬝ᵥ x)`. -/
theorem abs_dotProduct_mulVec_le_frobenius_norm_mul {V : Type*} [Fintype V]
    (C : Matrix V V ℝ) (x : V → ℝ) : |x ⬝ᵥ (C *ᵥ x)| ≤ ‖C‖ * (x ⬝ᵥ x) := by
  have h1 : |x ⬝ᵥ (C *ᵥ x)| ≤ ∑ p : V × V, |C p.1 p.2| * |x p.1 * x p.2| := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc |∑ i : V, ∑ j : V, x i * (C i j * x j)|
        ≤ ∑ i : V, |∑ j : V, x i * (C i j * x j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : V, ∑ j : V, |x i * (C i j * x j)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p : V × V, |C p.1 p.2| * |x p.1 * x p.2| := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [show x i * (C i j * x j) = C i j * (x i * x j) by ring, abs_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V))
    (fun p ↦ |C p.1 p.2|) (fun p ↦ |x p.1 * x p.2|)
  have hC_sq : ∑ p : V × V, |C p.1 p.2| ^ 2 = ‖C‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]
  have hx_sq : ∑ p : V × V, |x p.1 * x p.2| ^ 2 = (x ⬝ᵥ x) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have ht : ∀ i j : V, |x i * x j| ^ 2 = x i ^ 2 * x j ^ 2 := fun i j ↦ by rw [sq_abs]; ring
    simp_rw [ht, ← Finset.mul_sum, ← Finset.sum_mul]; simp only [dotProduct, ← sq]
  refine h1.trans (le_of_sq_le_sq ?_
    (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))))
  rw [hC_sq, hx_sq, ← mul_pow] at hcs; exact hcs

/-- Any symmetric matrix `C` shifted by `t • 1` with `‖C‖ + 1 ≤ t` is positive definite. -/
theorem posDef_add_frobenius_norm_add_one_smul_one {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.IsSymm) {t : ℝ} (ht : ‖C‖ + 1 ≤ t) :
    (C + t • (1 : Matrix V V ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (hC.add (Matrix.isSymm_one.smul t))) fun x hx ↦ ?_
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  have hx_pos : 0 < x ⬝ᵥ x := by
    by_contra hle; push Not at hle; exact hx (dotProduct_self_eq_zero.mp
      (le_antisymm hle (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))))
  nlinarith [neg_le_of_abs_le (abs_dotProduct_mulVec_le_frobenius_norm_mul C x)]

/-- **One-block random SDP primal Slater feasibility**: whenever `a i = (A i).trace` for all `i`,
`X = 1` (`I_n`) is positive definite and satisfies `(A i * X).trace = a i` for all `i`. -/
theorem randSdp_oneBlock_primalSlater {n mₐ : ℕ} (A : Fin mₐ → Matrix (Fin n) (Fin n) ℝ)
    (a : Fin mₐ → ℝ) (ha : ∀ i : Fin mₐ, a i = (A i).trace) :
    (1 : Matrix (Fin n) (Fin n) ℝ).PosDef ∧
      ∀ i : Fin mₐ, (A i * (1 : Matrix (Fin n) (Fin n) ℝ)).trace = a i :=
  ⟨Matrix.PosDef.one, fun i ↦ by rw [Matrix.mul_one, ha i]⟩

/-- **One-block random SDP dual Slater feasibility**: if `1 ≤ mₐ`, `A 0 = 1`, and `C` is symmetric,
then setting `y 0 = -(‖C‖ + 1)` and `y i = 0` for `i ≠ 0` yields `(C - ∑ i, y i • A i).PosDef`. -/
theorem randSdp_oneBlock_dualSlater {n mₐ : ℕ} (hm : 1 ≤ mₐ)
    (A : Fin mₐ → Matrix (Fin n) (Fin n) ℝ) (hA0 : A ⟨0, hm⟩ = 1)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) :
    let y : Fin mₐ → ℝ := fun i ↦ if i = ⟨0, hm⟩ then -(‖C‖ + 1) else 0
    (C - ∑ i : Fin mₐ, y i • A i).PosDef := by
  intro y
  have hsum : (∑ i : Fin mₐ, y i • A i) = -(‖C‖ + 1) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Finset.sum_eq_single ⟨0, hm⟩ (fun i _ hi ↦ by simp [y, hi])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [y, hA0]
  rw [hsum, neg_smul, sub_neg_eq_add]; exact posDef_add_frobenius_norm_add_one_smul_one hC le_rfl

/-- Linear equality constraint operator `X ↦ (⟨A_i, X⟩)_{i ∈ Fin mₐ}` on
`Matrix.SymmFrobenius V`. -/
@[expose] noncomputable def randSdpOp {V : Type*} [Fintype V] {mₐ : ℕ}
    (A : Fin mₐ → Matrix.SymmFrobenius V) :
    Matrix.SymmFrobenius V →L[ℝ] EuclideanSpace ℝ (Fin mₐ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 fun i ↦ inner ℝ (A i) X
      map_add' := fun X Y ↦ by ext i; simp [inner_add_right]
      map_smul' := fun r X ↦ by ext i; simp [inner_smul_right] }

lemma randSdpOp_def {V : Type*} [Fintype V] {mₐ : ℕ} (A : Fin mₐ → Matrix.SymmFrobenius V) :
    randSdpOp A = LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ WithLp.toLp 2 fun i ↦ inner ℝ (A i) X
        map_add' := fun X Y ↦ by ext i; simp [inner_add_right]
        map_smul' := fun r X ↦ by ext i; simp [inner_smul_right] } := rfl
@[simp, grind =] lemma randSdpOp_apply {V : Type*} [Fintype V] {mₐ : ℕ}
    (A : Fin mₐ → Matrix.SymmFrobenius V) (X : Matrix.SymmFrobenius V) (i : Fin mₐ) :
    (randSdpOp A X).ofLp i = ((A i).toMatrix * X.toMatrix).trace := by
  simp [randSdpOp_def, Matrix.SymmFrobenius.inner_eq_trace_mul]

/-- Explicit adjoint formula `(randSdpOp A).adjoint y = ∑ i, y.ofLp i • A i`. -/
theorem adjoint_randSdpOp_apply {V : Type*} [Fintype V] {mₐ : ℕ}
    (A : Fin mₐ → Matrix.SymmFrobenius V) (y : EuclideanSpace ℝ (Fin mₐ)) :
    (randSdpOp A).adjoint y = ∑ i : Fin mₐ, y.ofLp i • A i := by
  refine ext_inner_left ℝ fun X ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_sum]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, randSdpOp_apply,
    inner_smul_right, Matrix.SymmFrobenius.inner_eq_trace_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.trace_mul_comm X.toMatrix (A i).toMatrix, mul_comm]

/-- Canonical right-hand-side vector `a_i = trace(A_i)` for randomly generated SDPs. -/
@[expose] noncomputable def randSdpRhs {V : Type*} [Fintype V] {mₐ : ℕ}
    (A : Fin mₐ → Matrix.SymmFrobenius V) : EuclideanSpace ℝ (Fin mₐ) :=
  WithLp.toLp 2 fun i ↦ (A i).toMatrix.trace
lemma randSdpRhs_def {V : Type*} [Fintype V] {mₐ : ℕ} (A : Fin mₐ → Matrix.SymmFrobenius V) :
    randSdpRhs A = WithLp.toLp 2 fun i ↦ (A i).toMatrix.trace := rfl
@[simp, grind =] lemma randSdpRhs_apply {V : Type*} [Fintype V] {mₐ : ℕ}
    (A : Fin mₐ → Matrix.SymmFrobenius V) (i : Fin mₐ) :
    (randSdpRhs A).ofLp i = (A i).toMatrix.trace := rfl

/-- Primal Slater strict feasibility on `ProperCone.psdCone V` for random SDPs with
`a_i = trace(A_i)`. -/
theorem hasPrimalSlater_randSdpOp {V : Type*} [Fintype V] {mₐ : ℕ}
    (A : Fin mₐ → Matrix.SymmFrobenius V) :
    (ProperCone.psdCone V).HasPrimalSlater (randSdpOp A) (randSdpRhs A) := by
  classical
  rw [ProperCone.hasPrimalSlater_psdCone_iff]
  refine ⟨Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one, ?_, by ext i; simp⟩
  simpa only [Matrix.SymmFrobenius.toMatrix_ofIsSymm] using Matrix.PosDef.one

/-- Dual Slater strict feasibility on `ProperCone.psdCone V` whenever `1 ≤ mₐ` and `A 0 = 1`. -/
theorem hasDualSlater_randSdpOp {V : Type*} [Fintype V] [DecidableEq V] {mₐ : ℕ} (hm : 1 ≤ mₐ)
    (A : Fin mₐ → Matrix.SymmFrobenius V) (hA0 : (A ⟨0, hm⟩).toMatrix = 1)
    (C : Matrix.SymmFrobenius V) : (ProperCone.psdCone V).HasDualSlater (randSdpOp A) C := by
  rw [ProperCone.hasDualSlater_psdCone_iff]
  let y : EuclideanSpace ℝ (Fin mₐ) :=
    WithLp.toLp 2 fun i ↦ if i = ⟨0, hm⟩ then -(‖C.toMatrix‖ + 1) else 0
  refine ⟨y, ?_⟩; rw [map_sub, adjoint_randSdpOp_apply, map_sum]; simp only [map_smul]
  have hsum : (∑ i : Fin mₐ, y.ofLp i • (A i).toMatrix) =
      -(‖C.toMatrix‖ + 1) • (1 : Matrix V V ℝ) := by
    rw [Finset.sum_eq_single ⟨0, hm⟩ (fun i _ hi ↦ by simp [y, hi])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [y, hA0]
  rw [hsum, neg_smul, sub_neg_eq_add]
  exact posDef_add_frobenius_norm_add_one_smul_one C.isSymm_toMatrix le_rfl

/-- **One-block random SDP strong duality and KKT attainment**: whenever `1 ≤ mₐ` and `A 0 = I_n`,
both primal and dual Slater conditions hold, the primal and dual optimal values are finite and
equal, and there exists a primal–dual optimal pair satisfying complementary slackness. -/
theorem randSdp_oneBlock_strong_duality {n mₐ : ℕ} (hm : 1 ≤ mₐ)
    (A : Fin mₐ → Matrix.SymmFrobenius (Fin n)) (hA0 : (A ⟨0, hm⟩).toMatrix = 1)
    (C : Matrix.SymmFrobenius (Fin n)) :
    ⊥ < (ProperCone.psdCone (Fin n)).dualOptVal (randSdpOp A) (randSdpRhs A) C ∧
    (ProperCone.psdCone (Fin n)).dualOptVal (randSdpOp A) (randSdpRhs A) C =
      (ProperCone.psdCone (Fin n)).primalOptVal (randSdpOp A) (randSdpRhs A) C ∧
    (ProperCone.psdCone (Fin n)).primalOptVal (randSdpOp A) (randSdpRhs A) C < ⊤ ∧
    ∃ (X : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin mₐ)),
      (ProperCone.psdCone (Fin n)).IsPrimalOptimal (randSdpOp A) (randSdpRhs A) C X ∧
      (ProperCone.psdCone (Fin n)).IsDualOptimal (randSdpOp A) (randSdpRhs A) C y ∧
      X.toMatrix * (C - (randSdpOp A).adjoint y).toMatrix = 0 := by
  obtain ⟨hbot, heq, htop, X, y, hxOpt, hyOpt, _⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater
      (hasPrimalSlater_randSdpOp A) (hasDualSlater_randSdpOp hm A hA0 C)
  exact ⟨hbot, heq, htop, X, y, hxOpt, hyOpt,
    (ProperCone.psdCone_isPrimalOptimal_and_isDualOptimal_and_eq_iff.mp
      ⟨hxOpt, hyOpt, heq.symm⟩).2.2.2⟩

/-- A dependent block-diagonal real matrix `Matrix.blockDiagonal' B` is positive definite if and
only if every diagonal block `B i` is positive definite. -/
theorem posDef_blockDiagonal'_iff {ι : Type*} {κ : ι → Type*} [DecidableEq ι] [Finite ι]
    [∀ i, Finite (κ i)] {B : ∀ i, Matrix (κ i) (κ i) ℝ} :
    (Matrix.blockDiagonal' B).PosDef ↔ ∀ i : ι, (B i).PosDef := by
  cases nonempty_fintype ι; let _ : ∀ i, Fintype (κ i) := fun i ↦ Fintype.ofFinite (κ i)
  refine ⟨fun hB i ↦ ?_, fun hB ↦ ?_⟩
  · have hsub : (Matrix.blockDiagonal' B).submatrix (fun j ↦ ⟨i, j⟩) (fun j ↦ ⟨i, j⟩) = B i := by
      ext j k; exact Matrix.blockDiagonal'_apply_eq B i j k
    exact hsub ▸ hB.submatrix fun a b h ↦ by cases h; rfl
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_blockDiagonal'_iff.mpr fun i ↦ (hB i).isHermitian) fun v hv ↦ ?_
    have hquad : star v ⬝ᵥ (Matrix.blockDiagonal' B *ᵥ v) =
        ∑ i : ι, star (fun j ↦ v ⟨i, j⟩) ⬝ᵥ (B i *ᵥ fun j ↦ v ⟨i, j⟩) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun k _ ↦ by
          rw [Matrix.blockDiagonal'_apply_ne B j k hi'.symm, zero_mul])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
    have hex : ∃ i₀ : ι, (fun j : κ i₀ ↦ v ⟨i₀, j⟩) ≠ 0 := by
      by_contra! hall; apply hv; ext ⟨i, j⟩; exact congrFun (hall i) j
    obtain ⟨i₀, hi₀⟩ := hex; rw [hquad]
    exact Finset.sum_pos' (fun i _ ↦ (hB i).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, (hB i₀).dotProduct_mulVec_pos hi₀⟩

/-- Diagonal-block extraction from a matrix indexed over the disjoint union `Σ k, Fin (d k)`. -/
@[expose] def blockExtract {q : ℕ} {d : Fin q → ℕ}
    (X : Matrix (Σ k : Fin q, Fin (d k)) (Σ k : Fin q, Fin (d k)) ℝ) (k : Fin q) :
    Matrix (Fin (d k)) (Fin (d k)) ℝ := X.submatrix (fun j ↦ ⟨k, j⟩) (fun j ↦ ⟨k, j⟩)
lemma blockExtract_def {q : ℕ} {d : Fin q → ℕ}
    (X : Matrix (Σ k : Fin q, Fin (d k)) (Σ k : Fin q, Fin (d k)) ℝ) (k : Fin q) :
    blockExtract X k = X.submatrix (fun j ↦ ⟨k, j⟩) (fun j ↦ ⟨k, j⟩) := rfl
@[simp, grind =] lemma blockExtract_apply {q : ℕ} {d : Fin q → ℕ}
    (X : Matrix (Σ k : Fin q, Fin (d k)) (Σ k : Fin q, Fin (d k)) ℝ)
    (k : Fin q) (i j : Fin (d k)) : blockExtract X k i j = X ⟨k, i⟩ ⟨k, j⟩ := rfl

/-- Trace pairing of `Matrix.blockDiagonal' M` with an arbitrary matrix `X` equals
`∑ k, (M k * blockExtract X k).trace`. -/
theorem trace_blockDiagonal'_mul_eq_sum_blockExtract {q : ℕ} {d : Fin q → ℕ}
    (M : ∀ k : Fin q, Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (X : Matrix (Σ k : Fin q, Fin (d k)) (Σ k : Fin q, Fin (d k)) ℝ) :
    (Matrix.blockDiagonal' M * X).trace = ∑ k : Fin q, (M k * blockExtract X k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sigma,
    blockExtract_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne M i j hk'.symm, zero_mul])
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]

/-- **Multi-block random SDP primal and dual Slater feasibility**: if `1 ≤ mₐ`, `A 0 k = 1`,
`a i = ∑ k, (A i k).trace`, and every `C k` is symmetric, then `X k = 1` gives primal Slater and
`y 0 = -(1 + ∑ k, ‖C k‖)` gives dual Slater (both blockwise and under `Matrix.blockDiagonal'`). -/
theorem randSdp_multiBlock_slater {q mₐ : ℕ} (hm : 1 ≤ mₐ) (d : Fin q → ℕ)
    (A : Fin mₐ → ∀ k : Fin q, Matrix (Fin (d k)) (Fin (d k)) ℝ) (a : Fin mₐ → ℝ)
    (hA0 : ∀ k : Fin q, A ⟨0, hm⟩ k = 1) (ha : ∀ i : Fin mₐ, a i = ∑ k : Fin q, (A i k).trace)
    (C : ∀ k : Fin q, Matrix (Fin (d k)) (Fin (d k)) ℝ) (hC : ∀ k : Fin q, (C k).IsSymm) :
    let X : ∀ k : Fin q, Matrix (Fin (d k)) (Fin (d k)) ℝ := fun _ ↦ 1
    let y : Fin mₐ → ℝ := fun i ↦ if i = ⟨0, hm⟩ then -(1 + ∑ k : Fin q, ‖C k‖) else 0
    (∀ k : Fin q, (X k).PosDef) ∧ (Matrix.blockDiagonal' X).PosDef ∧
    (∀ i : Fin mₐ, ∑ k : Fin q, (A i k * X k).trace = a i) ∧
    (∀ k : Fin q, (C k - ∑ i : Fin mₐ, y i • A i k).PosDef) ∧
    (Matrix.blockDiagonal' (fun k : Fin q ↦ C k - ∑ i : Fin mₐ, y i • A i k)).PosDef := by
  intro X y; have hX : ∀ k : Fin q, (X k).PosDef := fun _ ↦ Matrix.PosDef.one
  have hDual : ∀ k : Fin q, (C k - ∑ i : Fin mₐ, y i • A i k).PosDef := fun k ↦ by
    have hsum : (∑ i : Fin mₐ, y i • A i k) =
        -(1 + ∑ j : Fin q, ‖C j‖) • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) := by
      rw [Finset.sum_eq_single ⟨0, hm⟩ (fun i _ hi ↦ by simp [y, hi])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [y, hA0 k]
    rw [hsum, neg_smul, sub_neg_eq_add]; exact posDef_add_frobenius_norm_add_one_smul_one (hC k)
      (by linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (C j)) (Finset.mem_univ k)])
  refine ⟨hX, posDef_blockDiagonal'_iff.mpr hX, fun i ↦ ?_, hDual,
    posDef_blockDiagonal'_iff.mpr hDual⟩; simp only [X, Matrix.mul_one, ha i]

/-- **Multi-block random SDP strong duality and KKT attainment**: embedding the block-diagonal
random SDP into `Matrix.SymmFrobenius (Σ k : Fin q, Fin (d k))` via `Matrix.blockDiagonal'`
simultaneously satisfies `HasPrimalSlater` and `HasDualSlater`, yielding zero duality gap and
blockwise primal–dual optimal matrices `(X* k)` and dual vector `y*`. -/
theorem randSdp_multiBlock_strong_duality {q mₐ : ℕ} (hm : 1 ≤ mₐ) (d : Fin q → ℕ)
    (A : Fin mₐ → ∀ k : Fin q, Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hAsym : ∀ i k, (A i k).IsSymm) (hA0 : ∀ k : Fin q, A ⟨0, hm⟩ k = 1)
    (C : ∀ k : Fin q, Matrix (Fin (d k)) (Fin (d k)) ℝ) (hC : ∀ k : Fin q, (C k).IsSymm) :
    let AB : Fin mₐ → Matrix.SymmFrobenius (Σ k : Fin q, Fin (d k)) := fun i ↦
      Matrix.SymmFrobenius.ofIsSymm (Matrix.blockDiagonal' (A i))
        (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_blockDiagonal'_iff.mpr fun k ↦
          Matrix.isHermitian_iff_isSymm.mpr (hAsym i k)))
    let CB : Matrix.SymmFrobenius (Σ k : Fin q, Fin (d k)) :=
      Matrix.SymmFrobenius.ofIsSymm (Matrix.blockDiagonal' C)
        (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_blockDiagonal'_iff.mpr fun k ↦
          Matrix.isHermitian_iff_isSymm.mpr (hC k)))
    let a : EuclideanSpace ℝ (Fin mₐ) := randSdpRhs AB; let op := randSdpOp AB
    (ProperCone.psdCone (Σ k : Fin q, Fin (d k))).HasPrimalSlater op a ∧
    (ProperCone.psdCone (Σ k : Fin q, Fin (d k))).HasDualSlater op CB ∧
    (ProperCone.psdCone (Σ k : Fin q, Fin (d k))).dualOptVal op a CB =
      (ProperCone.psdCone (Σ k : Fin q, Fin (d k))).primalOptVal op a CB ∧
    ∃ (X : ∀ k : Fin q, Matrix (Fin (d k)) (Fin (d k)) ℝ) (y : Fin mₐ → ℝ),
      (∀ k : Fin q, (X k).PosSemidef) ∧
      (∀ i : Fin mₐ, ∑ k : Fin q, (A i k * X k).trace = a.ofLp i) ∧
      (∀ k : Fin q, (C k - ∑ i : Fin mₐ, y i • A i k).PosSemidef) ∧
      ∑ k : Fin q, (C k * X k).trace = ∑ i : Fin mₐ, a.ofLp i * y i := by
  intro AB CB a op
  have hAB0 : (AB ⟨0, hm⟩).toMatrix = 1 := by
    ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩; rcases eq_or_ne k₁ k₂ with rfl | hk
    · simp [AB, hA0 k₁, Matrix.one_apply]
    · simp [AB, Matrix.blockDiagonal'_apply_ne _ _ _ hk, hk]
  have hPS := hasPrimalSlater_randSdpOp AB; have hDS := hasDualSlater_randSdpOp hm AB hAB0 CB
  obtain ⟨_, heq, _, Xmat, yvec, hxOpt, hyOpt, hcompl⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hPS hDS
  have hkkt := ProperCone.psdCone_isPrimalOptimal_and_isDualOptimal_and_eq_iff.mp
    ⟨hxOpt, hyOpt, heq.symm⟩
  refine ⟨hPS, hDS, heq, fun k ↦ blockExtract Xmat.toMatrix k, fun i ↦ yvec.ofLp i,
    fun k ↦ hkkt.1.submatrix (fun j ↦ ⟨k, j⟩), ?_, ?_, ?_⟩
  · intro i; have htr := congrFun (congrArg WithLp.ofLp hkkt.2.1) i
    simp only [randSdpOp_apply, AB, Matrix.SymmFrobenius.toMatrix_ofIsSymm] at htr
    rwa [trace_blockDiagonal'_mul_eq_sum_blockExtract] at htr
  · intro k
    have hsub : ((CB - op.adjoint yvec).toMatrix).submatrix (fun j ↦ ⟨k, j⟩) (fun j ↦ ⟨k, j⟩) =
        C k - ∑ i : Fin mₐ, yvec.ofLp i • A i k := by
      ext j₁ j₂; rw [Matrix.submatrix_apply, map_sub, adjoint_randSdpOp_apply, map_sum]
      simp only [map_smul, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        CB, AB, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.blockDiagonal'_apply_eq]
    exact hsub ▸ hkkt.2.2.1.submatrix (fun j ↦ ⟨k, j⟩)
  · have hgap := ProperCone.sub_inner_eq_inner_dualSlack (K := ProperCone.psdCone _)
      (A := op) (b := a) (c := CB) (y := yvec) hxOpt.1
    rw [hcompl] at hgap
    have hleft : inner ℝ CB Xmat = ∑ k : Fin q, (C k * blockExtract Xmat.toMatrix k).trace := by
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
      simp only [CB, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact trace_blockDiagonal'_mul_eq_sum_blockExtract C Xmat.toMatrix
    have hright : inner ℝ a yvec = ∑ i : Fin mₐ, a.ofLp i * yvec.ofLp i := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [← hleft, ← hright]; exact sub_eq_zero.mp hgap

end RandomSdpSection

/-! ### 6. Concrete non-vacuity and sharpness witnesses -/

section ConcreteWitnesses

open scoped Matrix.Norms.Frobenius

/-- Non-vacuous Max-Cut witness on `K₃`: `(1 / 4) • L(K₃)` with cut `S = {0}` achieves `2` cut
edges and feasibility for `IsMaxCutMetSdpFeasible`. -/
theorem witness_maxCut_complete_fin3 :
    let G : SimpleGraph (Fin 3) := ⊤; let S : Finset (Fin 3) := {0}
    let x : Fin 3 → ℝ := fun v ↦ if v ∈ S then 1 else -1
    G.cutEdgeCount S Sᶜ = 2 ∧ (1 / 4 : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) = 2 ∧
    IsMaxCutMetSdpFeasible (Matrix.vecMulVec x x) := by
  intro G S x
  have hx : Optimization.Qubo.IsIsingSpinVec x := fun v ↦ by by_cases hv : v ∈ S <;> simp [x, hv]
  have hS : isingCutSet x = S := by ext v; by_cases hv : v ∈ S <;> simp [x, hv]; norm_num
  have hcut : G.cutEdgeCount S Sᶜ = 2 := by
    rw [SimpleGraph.cutEdgeCount_def, SimpleGraph.interedges_def, Finset.card_filter]; decide
  refine ⟨hcut, ?_, isMaxCutMetSdpFeasible_vecMulVec_of_isIsingSpinVec hx⟩
  rw [maxCut_unweighted_qubo_eq_cutEdgeCount G hx, hS, hcut]; norm_num

/-- Non-vacuous stability witness on `Fin 3` complete graph `K₃`: `(⊤ : SimpleGraph (Fin 3))` has
`IsThetaPrimeSdpFeasible ((3 : ℝ)⁻¹ • 1)` with objective `1 = (⊤).lovaszTheta`. -/
theorem witness_stability_complete_fin3 :
    let G : SimpleGraph (Fin 3) := ⊤; let X : Matrix (Fin 3) (Fin 3) ℝ := (3 : ℝ)⁻¹ • 1
    IsThetaPrimeSdpFeasible G X ∧ (allOnesMatrix (Fin 3) * X).trace = 1 ∧ G.lovaszTheta = 1 := by
  intro G X; have hmem := G.card_inv_smul_one_mem_schrijverThetaSet; rw [Fintype.card_fin] at hmem
  refine ⟨(isThetaPrimeSdpFeasible_iff_mem_schrijverThetaSet G X).mpr hmem, ?_,
    SimpleGraph.lovaszTheta_top⟩
  rw [trace_allOnesMatrix_mul]; norm_num [X, Matrix.one_apply, Fin.sum_univ_three]

/-- Non-vacuous SRFLP witness on `Fin 3` with unit lengths and symmetric unit weights: `facObj = 4`,
matching `(srflpCostMatrix * X_id).trace + srflpConst = 4`, and `IsSrflpMetSdpFeasible X_id`. -/
theorem witness_srflp_fin3 :
    let ℓ : Fin 3 → ℝ := fun _ ↦ 1; let w : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else 1
    let π : Equiv.Perm (Fin 3) := Equiv.refl _
    let X := Matrix.vecMulVec (srflpSpin π) (srflpSpin π)
    Fintype.card (OrderedPair 3) = 3 ∧ IsSrflpMetSdpFeasible X ∧
    (srflpCostMatrix ℓ w * X).trace + srflpConst ℓ w = 4 ∧ FacilityLayout.facObj ℓ w π = 4 := by
  intro ℓ w π X
  have hfac : FacilityLayout.facObj ℓ w π = 4 := by
    rw [FacilityLayout.facObj_def, Fin.sum_univ_three,
      show (Finset.univ.filter ((0 : Fin 3) < ·)) = {1, 2} by decide,
      show (Finset.univ.filter ((1 : Fin 3) < ·)) = {2} by decide,
      show (Finset.univ.filter ((2 : Fin 3) < ·)) = ∅ by decide]
    simp only [Finset.sum_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.sum_singleton, Finset.sum_empty, add_zero, FacilityLayout.facDist_def,
      FacilityLayout.posDist_def]; norm_num [ℓ, w, π, Fin.lt_def]
  refine ⟨by rw [card_orderedPair]; decide, isSrflpMetSdpFeasible_vecMulVec_srflpSpin π, ?_, hfac⟩
  rw [trace_srflpCostMatrix_mul_add_srflpConst_eq_facObj, hfac]

/-- Non-vacuous edge-expansion witness on `K₃`: `S = {0}` gives DNN-feasible `(X, x, ρ)` with
objective `2`. -/
theorem witness_edgeExpansion_complete_fin3 :
    let G : SimpleGraph (Fin 3) := ⊤
    ∃ (X : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (ρ : ℝ),
      IsEdgeExpansionDnnFeasible X x ρ ∧ (G.lapMatrix ℝ * X).trace = 2 := by
  intro G; let S : Finset (Fin 3) := {0}
  obtain ⟨X, x, ρ, hfeas, heq⟩ := exists_isEdgeExpansionDnnFeasible_of_cut G
    ⟨0, Finset.mem_singleton_self 0⟩ (fun h ↦ by
      have h1 : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := h ▸ Finset.mem_univ _; simp at h1)
  have hcut : G.edgeCutCount S = 2 := by
    rw [G.edgeCutCount_eq_card_filter, Finset.card_filter]; decide
  have hmin : min S.card Sᶜ.card = 1 := by
    rw [show S.card = 1 by decide, show Sᶜ.card = 2 by decide]; decide
  rw [hcut, hmin] at heq; norm_num at heq; exact ⟨X, x, ρ, hfeas, heq⟩

/-- Non-vacuous multi-block random SDP witness (`q = 2`, blocks of sizes `1` and `2`, `mₐ = 2`)
exhibiting both primal and dual Slater points. -/
theorem witness_randSdp_multiBlock :
    let d : Fin 2 → ℕ := ![1, 2]
    let A : Fin 2 → ∀ k : Fin 2, Matrix (Fin (d k)) (Fin (d k)) ℝ :=
      fun i _ ↦ if i = 0 then 1 else Matrix.of fun _ _ ↦ (1 : ℝ)
    let C : ∀ k : Fin 2, Matrix (Fin (d k)) (Fin (d k)) ℝ :=
      fun k ↦ Matrix.of fun _ _ ↦ if k = 0 then 1 else -1
    let a : Fin 2 → ℝ := fun i ↦ ∑ k : Fin 2, (A i k).trace
    let X : ∀ k : Fin 2, Matrix (Fin (d k)) (Fin (d k)) ℝ := fun _ ↦ 1
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then -(1 + ∑ k : Fin 2, ‖C k‖) else 0
    (∀ k : Fin 2, (X k).PosDef) ∧ (∀ i : Fin 2, ∑ k : Fin 2, (A i k * X k).trace = a i) ∧
    (∀ k : Fin 2, (C k - ∑ i : Fin 2, y i • A i k).PosDef) := by
  intro d A C a X y
  have h := randSdp_multiBlock_slater (q := 2) (mₐ := 2) (by omega) d A a
    (fun _ ↦ by simp [A]) (fun i ↦ rfl) C (fun _ ↦ by ext i j; simp [C])
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

end ConcreteWitnesses

attribute [nolint defsWithUnderscore] allOnesMatrix zeroDiag isingCutSet weightedLaplacian
  weightedCutValue HasTriangleInequalities IsMaxCutBasicSdpFeasible IsMaxCutMetSdpFeasible
  IsStableSetBinaryVec IsThetaSdpFeasible IsThetaPrimeSdpFeasible OrderedPair orderedPairOfNe
  orderedSign srflpSpin IsSrflpSdpFeasible IsSrflpMetSdpFeasible srflpTerm srflpCostMatrix
  srflpConst edgeExpansion edgeExpansionBlock IsEdgeExpansionSdpFeasible IsEdgeExpansionDnnFeasible
  randSdpOp randSdpRhs blockExtract

end Papers.arxiv_2507_20386
