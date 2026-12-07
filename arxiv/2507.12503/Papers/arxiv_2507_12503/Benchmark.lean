module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keishi Sando, Hideitsu Hino, "Complex
   non-backtracking matrix for directed graphs", arXiv:2507.12503 (v2),
   https://arxiv.org/abs/2507.12503, DOI: https://doi.org/10.1093/comnet/cnaf012. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12503.WalkCounts
public import Papers.arxiv_2507_12503.InOutEigenpairs
public import Papers.arxiv_2507_12503.CyclicClusterSpectra
public import Papers.arxiv_2507_12503.AnalyticZeta

/-!
# Appendix A Digraph Benchmark, Algorithm 1 (`CNBT-SC`), DSBM Parameters, and Non-Vacuity

Concrete formalization of Appendix A (Figure 1, Table 1),
Algorithm 1, Section 4.2 DSBM/DCSBM circular orientation and
expected-degree parameters, and a joint intended-domain non-vacuity theorem verifying Lemma 1,
Lemma 2, Corollary 1, the Section 3.1 trace identity, Corollary 2, the weighted Ihara zeta Euler
product, and Theorem 1 simultaneously on a loopless non-symmetric mixed digraph under standard Lean
axioms.

## Main declarations

- **Appendix A digraph and $2m$-dart indexing**: `appendixDigraph`, `isLoopless_appendixDigraph`,
  `not_isSymmetric_appendixDigraph`, `not_isOriented_appendixDigraph`,
  `appendixDigraph_relations`, `appendixDartProd`, `appendixDartEquiv`,
  `appendixDartEquiv_symm_index`, `card_dart_appendixDigraph`, `edgeSet_ncard_appendixDigraph`.
- **Exact matrices $A_\alpha$ and $B_\alpha$**: `appendixHermitianMatrix`,
  `hermitianAdjMatrix_appendixDigraph`, `hermitianAdjMatrix_appendixDigraph_I`,
  `appendixCNBTMatrix`, `reindex_complexNonBacktrackingMatrix_appendixDigraph`,
  `reindex_complexNonBacktrackingMatrix_appendixDigraph_I`.
- **Table 1 walks, cycles, walk counts, and $Q_{(6,2)}$ uniqueness**:
  `appendixW1`–`appendixW5`, `appendixC1`–`appendixC4`, `appendixTable1_lengths`,
  `appendixTable1_isReduced`, `appendixTable1_tails`, `appendixTable1_primitivity`,
  `appendixTable1_rotations`, `appendixC1_iterPow_two`, `appendixC1_isCyclicEquiv`,
  `appendixWalkCountMatrix_witnesses`, `prependedNBTWalkCountMatrix_appendixC4_diag`,
  `prependedNBTWalkCountMatrix_appendixC4_offdiag`,
  `prependedNBTWalkCountMatrix_appendixC4_diag_unique`,
  `prependedNBTWalkCountMatrix_appendixC4_diag_unique_closedWalk`.
- **Algorithm 1 (`CNBT-SC`) and Section 4.2 DSBM/DCSBM**: `cnbtClusterAlpha`,
  `cnbtEmbeddingMatrix`, `cnbtInEmbeddingMatrix`, `cnbtRowNormSq`, `cnbtRowNorm`,
  `cnbtRowNormalize`, `cnbtRealImagEmbedding`, `cnbtRealImagEmbedding_rowNormSq_eq_one`,
  `card_cnbtRealImagCols_of_even`, `dsbmCircularOrientationProb`,
  `dsbmCircularOrientationProb_add_symm`, `dsbmCircularOrientationProb_mem_Icc`,
  `sbmGammaCorrect`, `sbmGammaReverse`, `sbmGammaIntra`, `sbmGammaCorrect_div_reverse`,
  `sbmGammaReverse_div_intra`, `sbmGamma_sum_eq_two_mul`, `sbmGamma_identities_of_pos`,
  `dsbmCircularGamma`, `sum_dsbmCircularGamma_three_row`, `dcsbmEdgeProb`.
- **Joint intended-domain non-vacuity**: `appendixDigraph_joint_nonvacuity`,
  `appendixDigraph_ihara_zeta_nonvacuity`.

## Source correspondence

- Keishi Sando and Hideitsu Hino, *Complex non-backtracking matrix for directed graphs*,
  `arXiv:2507.12503v2`, `main.tex`
  (Section 4.1–4.2, Algorithm 1, lines 597–673; and Appendix A, lines 900–1021).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_12503

open Finset Function
open scoped Matrix

/-! ### 1. Appendix A Concrete Digraph and Oriented Dart Indexing -/

section AppendixDigraph

/-- Concrete 4-vertex mixed digraph from Appendix A, with
vertices `0..3` representing $v_1, \dots, v_4$ and arcs
`{(0,1), (1,0), (0,2), (1,2), (2,3), (3,1)}`. -/
def appendixDigraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)

/-- Definitional unfolding of `appendixDigraph`. -/
lemma appendixDigraph_def :
    appendixDigraph =
      ⟨fun u v : Fin 4 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)⟩ := by
  rfl

@[simp, grind =]
theorem appendixDigraph_adj (u v : Fin 4) :
    appendixDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
  rfl

/-- Scoped computable decidability of adjacency on `appendixDigraph`. -/
scoped instance instDecidableRelAppendixDigraphAdj : DecidableRel appendixDigraph.Adj :=
  fun u v ↦ decidable_of_iff
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1))
    (appendixDigraph_adj u v).symm

/-- `appendixDigraph` is loopless. -/
theorem isLoopless_appendixDigraph : appendixDigraph.IsLoopless := by
  intro v; fin_cases v <;> decide

/-- `appendixDigraph` is non-symmetric (`(0, 2)` is an arc while `(2, 0)` is not). -/
theorem not_isSymmetric_appendixDigraph : ¬ appendixDigraph.IsSymmetric := by
  intro h; exact absurd (h (by decide : appendixDigraph.Adj 0 2)) (by decide)

/-- `appendixDigraph` is not oriented because `(0, 1)` is a bidirectional edge. -/
theorem not_isOriented_appendixDigraph : ¬ appendixDigraph.IsOriented := by
  intro h; exact h (by decide : appendixDigraph.Adj 0 1) (by decide : appendixDigraph.Adj 1 0)

/-- All 10 directed adjacency relations displayed in Appendix A. -/
theorem appendixDigraph_relations :
    BiAdj appendixDigraph 0 1 ∧ BiAdj appendixDigraph 1 0 ∧
      StrictOutAdj appendixDigraph 0 2 ∧ StrictInAdj appendixDigraph 2 0 ∧
      StrictOutAdj appendixDigraph 1 2 ∧ StrictInAdj appendixDigraph 2 1 ∧
      StrictInAdj appendixDigraph 1 3 ∧ StrictOutAdj appendixDigraph 3 1 ∧
      StrictOutAdj appendixDigraph 2 3 ∧ StrictInAdj appendixDigraph 3 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- Ordered endpoint pairs `(i_e, t_e)` for the 10 indexed darts $e_1, \dots, e_{10}$ of
`appendixDigraph`. -/
def appendixDartProd (i : Fin 10) : Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (1, 2), (2, 3), (3, 1), (1, 0), (2, 0), (2, 1), (3, 2), (1, 3)] i

/-- Definitional characterization of `appendixDartProd`. -/
lemma appendixDartProd_def :
    appendixDartProd =
      ![(0, 1), (0, 2), (1, 2), (2, 3), (3, 1), (1, 0), (2, 0), (2, 1), (3, 2), (1, 3)] := by
  rfl

private lemma appendixDartProd_adj (i : Fin 10) :
    appendixDigraph.toSimpleGraphInclusive.Adj (appendixDartProd i).1 (appendixDartProd i).2 := by
  fin_cases i <;> decide

private def appendixDartInv (d : appendixDigraph.toSimpleGraphInclusive.Dart) : Fin 10 :=
  if d.fst = 0 ∧ d.snd = 1 then 0
  else if d.fst = 0 ∧ d.snd = 2 then 1
  else if d.fst = 1 ∧ d.snd = 2 then 2
  else if d.fst = 2 ∧ d.snd = 3 then 3
  else if d.fst = 3 ∧ d.snd = 1 then 4
  else if d.fst = 1 ∧ d.snd = 0 then 5
  else if d.fst = 2 ∧ d.snd = 0 then 6
  else if d.fst = 2 ∧ d.snd = 1 then 7
  else if d.fst = 3 ∧ d.snd = 2 then 8
  else 9

/-- Explicit $2m$-dart equivalence `Fin 10 ≃ appendixDigraph.toSimpleGraphInclusive.Dart`
matching Appendix A's edge ordering $e_1, \dots, e_{10}$. -/
def appendixDartEquiv : Fin 10 ≃ appendixDigraph.toSimpleGraphInclusive.Dart where
  toFun i := ⟨appendixDartProd i, appendixDartProd_adj i⟩
  invFun := appendixDartInv
  left_inv i := by fin_cases i <;> rfl
  right_inv d := by
    rcases d with ⟨⟨u, v⟩, hadj⟩
    fin_cases u <;> fin_cases v
    all_goals first | (exfalso; revert hadj; decide) | (ext <;> rfl)

/-- Definitional characterization of `appendixDartEquiv` endpoint pairs. -/
theorem appendixDartEquiv_toProd (i : Fin 10) :
    (appendixDartEquiv i).toProd = appendixDartProd i := by
  rfl

@[simp] theorem appendixDartEquiv_fst (i : Fin 10) :
    (appendixDartEquiv i).fst = (appendixDartProd i).1 := by
  rfl

@[simp] theorem appendixDartEquiv_snd (i : Fin 10) :
    (appendixDartEquiv i).snd = (appendixDartProd i).2 := by
  rfl

/-- Appendix A indexing constraint $e_{5 + i} = e_i^{-1}$ for `i : Fin 5`. -/
theorem appendixDartEquiv_symm_index (i : Fin 5) :
    appendixDartEquiv ⟨5 + i.1, by omega⟩ = (appendixDartEquiv ⟨i.1, by omega⟩).symm := by
  fin_cases i <;> rfl

/-- `appendixDigraph` has $2m = 10$ darts. -/
theorem card_dart_appendixDigraph :
    Fintype.card appendixDigraph.toSimpleGraphInclusive.Dart = 10 := by
  rw [← Fintype.card_fin 10]
  exact Fintype.card_congr appendixDartEquiv.symm

/-- `appendixDigraph` has $m = 5$ underlying unoriented edges. -/
theorem edgeSet_ncard_appendixDigraph :
    appendixDigraph.toSimpleGraphInclusive.edgeSet.ncard = 5 := by
  have h := natCard_dart_eq_two_mul_ncard_edgeSet appendixDigraph.toSimpleGraphInclusive
  rw [Nat.card_eq_fintype_card, card_dart_appendixDigraph] at h
  omega

end AppendixDigraph

/-! ### 2. Exact Matrices $A_\alpha$ and $B_\alpha$ in Appendix A -/

section AppendixMatrices

/-- Explicit $4 \times 4$ Hermitian adjacency matrix $A_\alpha$ displayed in Appendix A. -/
def appendixHermitianMatrix (α : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,      1,      α,      0;
     1,      0,      α,      star α;
     star α, star α, 0,      α;
     0,      α,      star α, 0]

/-- Definitional unfolding of `appendixHermitianMatrix`. -/
lemma appendixHermitianMatrix_def (α : ℂ) :
    appendixHermitianMatrix α =
      !![0, 1, α, 0; 1, 0, α, star α; star α, star α, 0, α; 0, α, star α, 0] := by
  rfl

/-- Verification of every entry of `hermitianAdjMatrix appendixDigraph α` against Appendix A. -/
theorem hermitianAdjMatrix_appendixDigraph (α : ℂ) :
    hermitianAdjMatrix appendixDigraph α = appendixHermitianMatrix α := by
  ext u v
  rw [hermitianAdjMatrix_apply]
  fin_cases u <;> fin_cases v <;>
    simp [appendixHermitianMatrix, biAdj_iff, strictOutAdj_iff, strictInAdj_iff,
      appendixDigraph_adj]

/-- Specialization of `hermitianAdjMatrix appendixDigraph Complex.I` at $R = 4, \alpha = i$. -/
theorem hermitianAdjMatrix_appendixDigraph_I :
    hermitianAdjMatrix appendixDigraph Complex.I =
      !![0,          1,          Complex.I,  0;
         1,          0,          Complex.I,  -Complex.I;
         -Complex.I, -Complex.I, 0,          Complex.I;
         0,          Complex.I,  -Complex.I, 0] := by
  rw [hermitianAdjMatrix_appendixDigraph]
  simp [appendixHermitianMatrix_def]

/-- Explicit $10 \times 10$ complex non-backtracking matrix $B_\alpha$ displayed in Appendix A. -/
def appendixCNBTMatrix (α : ℂ) : Matrix (Fin 10) (Fin 10) ℂ :=
  !![0, 0, α, 0, 0, 0, 0,      0,      0,      star α;
     0, 0, 0, α, 0, 0, 0,      star α, 0,      0;
     0, 0, 0, α, 0, 0, star α, 0,      0,      0;
     0, 0, 0, 0, α, 0, 0,      0,      0,      0;
     0, 0, α, 0, 0, 1, 0,      0,      0,      0;
     0, α, 0, 0, 0, 0, 0,      0,      0,      0;
     1, 0, 0, 0, 0, 0, 0,      0,      0,      0;
     0, 0, 0, 0, 0, 1, 0,      0,      0,      star α;
     0, 0, 0, 0, 0, 0, star α, star α, 0,      0;
     0, 0, 0, 0, 0, 0, 0,      0,      star α, 0]

/-- Definitional unfolding of `appendixCNBTMatrix`. -/
lemma appendixCNBTMatrix_def (α : ℂ) :
    appendixCNBTMatrix α =
      !![0, 0, α, 0, 0, 0, 0, 0, 0, star α; 0, 0, 0, α, 0, 0, 0, star α, 0, 0;
         0, 0, 0, α, 0, 0, star α, 0, 0, 0; 0, 0, 0, 0, α, 0, 0, 0, 0, 0;
         0, 0, α, 0, 0, 1, 0, 0, 0, 0; 0, α, 0, 0, 0, 0, 0, 0, 0, 0;
         1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, star α;
         0, 0, 0, 0, 0, 0, star α, star α, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, star α, 0] := by
  rfl

private def appendixDecode (α : ℂ) : Fin 4 → ℂ
  | 0 => 0 | 1 => 1 | 2 => α | 3 => star α

private def appendixDartWeightTag : Fin 10 → Fin 4
  | 0 | 5 => 1
  | 1 | 2 | 3 | 4 => 2
  | 6 | 7 | 8 | 9 => 3

private def appendixBTag (i j : Fin 10) : Fin 4 :=
  if (appendixDartProd i).2 == (appendixDartProd j).1 &&
      (appendixDartProd i).1 != (appendixDartProd j).2 then
    appendixDartWeightTag j
  else 0

private lemma dartWeight_appendixDartEquiv (α : ℂ) (j : Fin 10) :
    dartWeight appendixDigraph α (appendixDartEquiv j) =
      appendixDecode α (appendixDartWeightTag j) := by
  obtain ⟨h01, h10, h02, h20, h12, h21, h13, h31, h23, h32⟩ := appendixDigraph_relations
  fin_cases j <;>
    simp [dartWeight_of_biAdj, dartWeight_of_strictOutAdj, dartWeight_of_strictInAdj,
      appendixDartProd, h01, h10, h02, h20, h12, h21, h13, h31, h23, h32, appendixDartWeightTag,
      appendixDecode]

private lemma appendixCNBTMatrix_eq_decode (α : ℂ) (i j : Fin 10) :
    appendixCNBTMatrix α i j = appendixDecode α (appendixBTag i j) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Exact verification of all $10 \times 10$ entries of `complexNonBacktrackingMatrix
appendixDigraph α` under `appendixDartEquiv` against Appendix A's matrix $B_\alpha$. -/
theorem reindex_complexNonBacktrackingMatrix_appendixDigraph (α : ℂ) :
    Matrix.reindex appendixDartEquiv.symm appendixDartEquiv.symm
        (complexNonBacktrackingMatrix appendixDigraph α) =
      appendixCNBTMatrix α := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    complexNonBacktrackingMatrix_apply, nonBacktrackingMatrix_apply_fst_snd,
    dartWeight_appendixDartEquiv, appendixCNBTMatrix_eq_decode]
  simp only [appendixDartEquiv_fst, appendixDartEquiv_snd, appendixBTag, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne]
  split_ifs with h <;> simp [appendixDecode]

/-- Specialization of `complexNonBacktrackingMatrix appendixDigraph Complex.I` at $\alpha = i$. -/
theorem reindex_complexNonBacktrackingMatrix_appendixDigraph_I :
    Matrix.reindex appendixDartEquiv.symm appendixDartEquiv.symm
        (complexNonBacktrackingMatrix appendixDigraph Complex.I) =
      !![0, 0, Complex.I, 0, 0, 0, 0,          0,          0,          -Complex.I;
         0, 0, 0, Complex.I, 0, 0, 0,          -Complex.I, 0,          0;
         0, 0, 0, Complex.I, 0, 0, -Complex.I, 0,          0,          0;
         0, 0, 0, 0, Complex.I, 0, 0,          0,          0,          0;
         0, 0, Complex.I, 0, 0, 1, 0,          0,          0,          0;
         0, Complex.I, 0, 0, 0, 0, 0,          0,          0,          0;
         1, 0, 0, 0, 0, 0, 0,          0,          0,          0;
         0, 0, 0, 0, 0, 1, 0,          0,          0,          -Complex.I;
         0, 0, 0, 0, 0, 0, -Complex.I, -Complex.I, 0,          0;
         0, 0, 0, 0, 0, 0, 0,          0,          -Complex.I, 0] := by
  rw [reindex_complexNonBacktrackingMatrix_appendixDigraph]
  simp [appendixCNBTMatrix_def]

end AppendixMatrices

/-! ### 3. Table 1 Mixed Walks and Cycles, Walk Counts, and $Q_{(6,2)}$ Uniqueness -/

section AppendixTable1

private lemma appAdj_01 : appendixDigraph.toSimpleGraphInclusive.Adj 0 1 := by decide
private lemma appAdj_10 : appendixDigraph.toSimpleGraphInclusive.Adj 1 0 := by decide
private lemma appAdj_12 : appendixDigraph.toSimpleGraphInclusive.Adj 1 2 := by decide
private lemma appAdj_21 : appendixDigraph.toSimpleGraphInclusive.Adj 2 1 := by decide
private lemma appAdj_20 : appendixDigraph.toSimpleGraphInclusive.Adj 2 0 := by decide
private lemma appAdj_23 : appendixDigraph.toSimpleGraphInclusive.Adj 2 3 := by decide
private lemma appAdj_32 : appendixDigraph.toSimpleGraphInclusive.Adj 3 2 := by decide
private lemma appAdj_31 : appendixDigraph.toSimpleGraphInclusive.Adj 3 1 := by decide
private lemma appAdj_13 : appendixDigraph.toSimpleGraphInclusive.Adj 1 3 := by decide

/-- Mixed walk $W_1 = (v_2, v_1)$ from Table 1. -/
def appendixW1 : appendixDigraph.toSimpleGraphInclusive.Walk 1 0 := .cons appAdj_10 .nil

/-- Mixed walk $W_2 = (v_2, v_3)$ from Table 1. -/
def appendixW2 : appendixDigraph.toSimpleGraphInclusive.Walk 1 2 := .cons appAdj_12 .nil

/-- Mixed walk $W_3 = (v_4, v_3)$ from Table 1. -/
def appendixW3 : appendixDigraph.toSimpleGraphInclusive.Walk 3 2 := .cons appAdj_32 .nil

/-- Mixed walk $W_4 = (v_1, v_2, v_3, v_4)$ from Table 1. -/
def appendixW4 : appendixDigraph.toSimpleGraphInclusive.Walk 0 3 :=
  .cons appAdj_01 (.cons appAdj_12 (.cons appAdj_23 .nil))

/-- Mixed walk $W_5 = (v_1, v_2, v_3, v_2)$ from Table 1. -/
def appendixW5 : appendixDigraph.toSimpleGraphInclusive.Walk 0 1 :=
  .cons appAdj_01 (.cons appAdj_12 (.cons appAdj_21 .nil))

/-- Closed mixed walk $C_1 = (v_1, v_2, v_3, v_1)$ from Table 1. -/
def appendixC1 : appendixDigraph.toSimpleGraphInclusive.Walk 0 0 :=
  .cons appAdj_01 (.cons appAdj_12 (.cons appAdj_20 .nil))

/-- Cyclically shifted walk $(v_2, v_3, v_1, v_2)$ equivalent to $C_1$. -/
def appendixC1Shifted : appendixDigraph.toSimpleGraphInclusive.Walk 1 1 :=
  .cons appAdj_12 (.cons appAdj_20 (.cons appAdj_01 .nil))

/-- Half-cycle $(v_1, v_2, v_1)$ whose $2$-fold repetition is $C_2$. -/
def appendixC2Half : appendixDigraph.toSimpleGraphInclusive.Walk 0 0 :=
  .cons appAdj_01 (.cons appAdj_10 .nil)

/-- Closed mixed walk $C_2 = (v_1, v_2, v_1, v_2, v_1)$ from Table 1. -/
def appendixC2 : appendixDigraph.toSimpleGraphInclusive.Walk 0 0 :=
  .cons appAdj_01 (.cons appAdj_10 (.cons appAdj_01 (.cons appAdj_10 .nil)))

/-- Closed mixed walk $C_3 = (v_1, v_2, v_3, v_4, v_2, v_1)$ from Table 1. -/
def appendixC3 : appendixDigraph.toSimpleGraphInclusive.Walk 0 0 :=
  .cons appAdj_01 (.cons appAdj_12 (.cons appAdj_23 (.cons appAdj_31 (.cons appAdj_10 .nil))))

/-- Primitive $3$-cycle $(v_2, v_4, v_3, v_2)$ whose $2$-fold repetition is $C_4$. -/
def appendixC4Half : appendixDigraph.toSimpleGraphInclusive.Walk 1 1 :=
  .cons appAdj_13 (.cons appAdj_32 (.cons appAdj_21 .nil))

/-- Closed mixed walk $C_4 = (v_2, v_4, v_3, v_2, v_4, v_3, v_2)$ from Table 1. -/
def appendixC4 : appendixDigraph.toSimpleGraphInclusive.Walk 1 1 :=
  .cons appAdj_13 (.cons appAdj_32 (.cons appAdj_21
    (.cons appAdj_13 (.cons appAdj_32 (.cons appAdj_21 .nil)))))

/-- Exact lengths of all 9 walks and cycles in Table 1. -/
theorem appendixTable1_lengths :
    appendixW1.length = 1 ∧ appendixW2.length = 1 ∧ appendixW3.length = 1 ∧
      appendixW4.length = 3 ∧ appendixW5.length = 3 ∧ appendixC1.length = 3 ∧
      appendixC2.length = 4 ∧ appendixC3.length = 5 ∧ appendixC4.length = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-backtracking vs. backtracking classifications in Table 1. -/
theorem appendixTable1_isReduced :
    appendixW1.IsReduced ∧ appendixW2.IsReduced ∧ appendixW3.IsReduced ∧
      appendixW4.IsReduced ∧ ¬ appendixW5.IsReduced ∧ appendixC1.IsReduced ∧
      ¬ appendixC2.IsReduced ∧ appendixC3.IsReduced ∧ appendixC4.IsReduced := by
  refine ⟨SimpleGraph.Walk.isReduced_cons_nil _,
    SimpleGraph.Walk.isReduced_cons_nil _,
    SimpleGraph.Walk.isReduced_cons_nil _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [appendixW4, appendixW5, appendixC1, appendixC2, appendixC3, appendixC4,
      SimpleGraph.Walk.isReduced_cons_cons_iff]

/-- Tailless NBT vs. tailed classification of cycles $C_1, C_2, C_3, C_4$ in Table 1. -/
theorem appendixTable1_tails :
    IsTaillessNBT appendixC1 ∧ ¬ IsTaillessNBT appendixC2 ∧ HasTail appendixC3 ∧
      ¬ IsTaillessNBT appendixC3 ∧ IsTaillessNBT appendixC4 := by
  obtain ⟨_, _, _, _, _, hc1_red, hc2_nred, hc3_red, hc4_red⟩ := appendixTable1_isReduced
  have hc1_sq : (iterPow appendixC1 2).IsReduced := by
    simp [appendixC1, SimpleGraph.Walk.isReduced_cons_cons_iff]
  have hc3_sq : ¬ (iterPow appendixC3 2).IsReduced := by
    simp [appendixC3, SimpleGraph.Walk.isReduced_cons_cons_iff]
  have hc4_sq : (iterPow appendixC4 2).IsReduced := by
    simp [appendixC4, SimpleGraph.Walk.isReduced_cons_cons_iff]
  rw [isTaillessNBT_iff, isTaillessNBT_iff, hasTail_iff, isTaillessNBT_iff, isTaillessNBT_iff]
  exact ⟨⟨by decide, hc1_red, hc1_sq⟩, fun h ↦ hc2_nred h.2.1, ⟨by decide, hc3_red, hc3_sq⟩,
    fun h ↦ hc3_sq h.2.2, ⟨by decide, hc4_red, hc4_sq⟩⟩

private lemma not_closedWalk_length_one {u : Fin 4}
    (C : appendixDigraph.toSimpleGraphInclusive.Walk u u) : C.length ≠ 1 := by
  cases C with
  | nil => simp
  | @cons _ w _ h q =>
    cases q with
    | nil => exact (appendixDigraph.toSimpleGraphInclusive.ne_of_adj h rfl).elim
    | cons _ _ => simp

/-- Primitivity vs. non-primitivity of cycles $C_1, C_2, C_3, C_4$ in Table 1. -/
theorem appendixTable1_primitivity :
    IsPrimitiveClosedWalk appendixC1 ∧ ¬ IsPrimitiveClosedWalk appendixC2 ∧
      IsPrimitiveClosedWalk appendixC3 ∧ ¬ IsPrimitiveClosedWalk appendixC4 := by
  simp only [isPrimitiveClosedWalk_iff]
  refine ⟨⟨by decide, ?_⟩, ?_, ⟨by decide, ?_⟩, ?_⟩
  · rintro ⟨C', r, hr2, heq⟩
    have hlen := congrArg SimpleGraph.Walk.length heq
    rw [length_iterPow] at hlen
    change 3 = r * C'.length at hlen
    have hpos : 1 ≤ C'.length := by
      by_contra h0; have hlen0 : C'.length = 0 := by omega
      simp [hlen0] at hlen
    have hne1 : C'.length ≠ 1 := not_closedWalk_length_one C'
    have hge2 : 2 ≤ C'.length := by omega
    nlinarith
  · intro hprim; exact hprim.2 ⟨appendixC2Half, 2, le_rfl, rfl⟩
  · rintro ⟨C', r, hr2, heq⟩
    have hlen := congrArg SimpleGraph.Walk.length heq
    rw [length_iterPow] at hlen
    change 5 = r * C'.length at hlen
    have hpos : 1 ≤ C'.length := by
      by_contra h0; have hlen0 : C'.length = 0 := by omega
      simp [hlen0] at hlen
    have hne1 : C'.length ≠ 1 := not_closedWalk_length_one C'
    have hge2 : 2 ≤ C'.length := by omega
    rcases eq_or_lt_of_le hge2 with h2 | h3
    · rw [← h2] at hlen; omega
    · nlinarith
  · intro hprim; exact hprim.2 ⟨appendixC4Half, 2, le_rfl, rfl⟩

/-- Exact modular rotations $r(W) \in \mathbb{Z}/4\mathbb{Z}$ (`0, 1, 3, 2, 0, 0, 0, 3, 2`)
for all 9 walks and cycles in Table 1. -/
theorem appendixTable1_rotations :
    walkRotation appendixDigraph 4 appendixW1 = 0 ∧
      walkRotation appendixDigraph 4 appendixW2 = 1 ∧
      walkRotation appendixDigraph 4 appendixW3 = 3 ∧
      walkRotation appendixDigraph 4 appendixW4 = 2 ∧
      walkRotation appendixDigraph 4 appendixW5 = 0 ∧
      walkRotation appendixDigraph 4 appendixC1 = 0 ∧
      walkRotation appendixDigraph 4 appendixC2 = 0 ∧
      walkRotation appendixDigraph 4 appendixC3 = 3 ∧
      walkRotation appendixDigraph 4 appendixC4 = 2 := by
  obtain ⟨h01, h10, _, h20, h12, h21, h13, h31, h23, h32⟩ := appendixDigraph_relations
  simp only [appendixW1, appendixW2, appendixW3, appendixW4, appendixW5, appendixC1, appendixC2,
    appendixC3, appendixC4, walkRotation_cons, walkRotation_nil, stepRotation_of_biAdj,
    stepRotation_of_strictOutAdj, stepRotation_of_strictInAdj,
    h01, h10, h20, h12, h21, h13, h31, h23, h32]
  decide

/-- Repetition $(C_1)^2 = (v_1, v_2, v_3, v_1, v_2, v_3, v_1)$ in Appendix A. -/
theorem appendixC1_iterPow_two :
    iterPow appendixC1 2 = appendixC1.append appendixC1 ∧
      (iterPow appendixC1 2).support = [0, 1, 2, 0, 1, 2, 0] := by
  refine ⟨iterPow_two appendixC1, ?_⟩
  simp [appendixC1]

/-- Cyclic equivalence between $C_1 = (v_1, v_2, v_3, v_1)$ and $(v_2, v_3, v_1, v_2)$. -/
theorem appendixC1_isCyclicEquiv :
    (⟨0, appendixC1⟩ : ClosedWalk appendixDigraph.toSimpleGraphInclusive).IsCyclicEquiv
      ⟨1, appendixC1Shifted⟩ := by
  rw [ClosedWalk.isCyclicEquiv_iff]
  refine ⟨1, ClosedWalk.ext_darts_of_ne_nil (by simp [appendixC1Shifted]) ?_⟩
  simp [appendixC1, appendixC1Shifted]

/-- Walk-count matrix witnesses $(P_{(1,0)})_{v_2 v_1} = 1$, $(P_{(1,1)})_{v_2 v_3} = 1$,
$(P_{(1,3)})_{v_4 v_3} = 1$, and $(P_{(3,2)})_{v_1 v_4} \ge 1$. -/
theorem appendixWalkCountMatrix_witnesses :
    nbtWalkCountMatrix appendixDigraph 4 1 0 1 0 = 1 ∧
      nbtWalkCountMatrix appendixDigraph 4 1 1 1 2 = 1 ∧
      nbtWalkCountMatrix appendixDigraph 4 1 3 3 2 = 1 ∧
      1 ≤ nbtWalkCountMatrix appendixDigraph 4 3 2 0 3 := by
  obtain ⟨_, h10, _, _, h12, _, _, _, _, h32⟩ := appendixDigraph_relations
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isLoopless_nbtWalkCountMatrix_one_zero isLoopless_appendixDigraph (by omega),
      biAdjMatrix_apply]
    simp [h10]
  · rw [isLoopless_nbtWalkCountMatrix_one_one isLoopless_appendixDigraph (by omega),
      strictOutAdjMatrix_apply]
    simp [h12]
  · have h3 : (3 : ZMod 4) = ((4 - 1 : ℕ) : ZMod 4) := rfl
    rw [h3, isLoopless_nbtWalkCountMatrix_one_sub_one isLoopless_appendixDigraph (by omega),
      strictInAdjMatrix_apply]
    simp [h32]
  · rw [nbtWalkCountMatrix_def, Matrix.of_apply]
    norm_cast
    refine (Set.ncard_pos
      ((walkFinsetOfLength appendixDigraph.toSimpleGraphInclusive 3 0 3).finite_toSet.subset
        fun W hW ↦ by simpa [mem_walkFinsetOfLength] using hW.1)).mpr ?_
    exact ⟨appendixW4, appendixTable1_lengths.2.2.2.1, appendixTable1_isReduced.2.2.2.1,
      appendixTable1_rotations.2.2.2.1⟩

private lemma appendixC4_darts_getLast? :
    appendixC4.darts.getLast? = some (appendixDartEquiv 7) := by
  rfl

private lemma prependedNBTWalkCountMatrix_appendixC4_pos
    (e f : appendixDigraph.toSimpleGraphInclusive.Dart)
    (he : e.snd = 1) (hf : f = appendixDartEquiv 7) (hne : e.symm ≠ appendixDartEquiv 9) :
    1 ≤ prependedNBTWalkCountMatrix appendixDigraph 4 6 2 e f := by
  have hfsnd : f.snd = 1 := by simp [hf, appendixDartProd]
  rw [prependedNBTWalkCountMatrix_def]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Matrix.of_apply]
  norm_cast
  refine (Set.ncard_pos
    ((walkFinsetOfLength appendixDigraph.toSimpleGraphInclusive 6
      e.snd f.snd).finite_toSet.subset
      fun W hW ↦ by simpa [mem_walkFinsetOfLength] using hW.1)).mpr ?_
  refine ⟨appendixC4.copy he.symm hfsnd.symm, ?_⟩
  subst hf; rcases e with ⟨⟨u, _⟩, hadj⟩; dsimp only at he hne ⊢; subst he
  refine ⟨appendixTable1_lengths.2.2.2.2.2.2.2.2,
    appendixTable1_isReduced.2.2.2.2.2.2.2.2,
    appendixTable1_rotations.2.2.2.2.2.2.2.2, appendixC4_darts_getLast?, ?_⟩
  rw [isReduced_cons_iff]
  refine ⟨appendixTable1_isReduced.2.2.2.2.2.2.2.2, fun d hd ↦ ?_⟩
  have hd9 : d = appendixDartEquiv 9 := by
    have hh : appendixC4.darts.head? = some (appendixDartEquiv 9) := by rfl
    exact Option.some.inj (hd.symm.trans hh)
  rw [hd9]; exact hne

/-- $C_4$ is counted in the diagonal entry $(Q_{(6,2)})_{e_8 e_8}$. -/
theorem prependedNBTWalkCountMatrix_appendixC4_diag :
    1 ≤ prependedNBTWalkCountMatrix appendixDigraph 4 6 2
      (appendixDartEquiv 7) (appendixDartEquiv 7) :=
  prependedNBTWalkCountMatrix_appendixC4_pos (appendixDartEquiv 7) (appendixDartEquiv 7)
    (by simp [appendixDartProd]) rfl fun h ↦ by
      have hsnd := congrArg (fun d : appendixDigraph.toSimpleGraphInclusive.Dart ↦ d.snd) h
      simp [appendixDartProd] at hsnd

/-- $C_4$ is also counted in the off-diagonal entry $(Q_{(6,2)})_{e_1 e_8}$. -/
theorem prependedNBTWalkCountMatrix_appendixC4_offdiag :
    1 ≤ prependedNBTWalkCountMatrix appendixDigraph 4 6 2
      (appendixDartEquiv 0) (appendixDartEquiv 7) :=
  prependedNBTWalkCountMatrix_appendixC4_pos (appendixDartEquiv 0) (appendixDartEquiv 7)
    (by simp [appendixDartProd]) rfl fun h ↦ by
      have hsnd := congrArg (fun d : appendixDigraph.toSimpleGraphInclusive.Dart ↦ d.snd) h
      simp [appendixDartProd] at hsnd

/-- Diagonal uniqueness of $C_4$ in $Q_{(6,2)}$: among all diagonal entries $(Q_{(6,2)})_{e,e}$,
any counted walk matching $C_4$'s darts forces $e = e_8$ (`appendixDartEquiv 7`). -/
theorem prependedNBTWalkCountMatrix_appendixC4_diag_unique
    (e : appendixDigraph.toSimpleGraphInclusive.Dart)
    (W : appendixDigraph.toSimpleGraphInclusive.Walk e.snd e.snd)
    (hlast : W.darts.getLast? = some e) (hdarts : W.darts = appendixC4.darts) :
    e = appendixDartEquiv 7 := by
  rw [hdarts, appendixC4_darts_getLast?] at hlast
  exact Option.some.inj hlast.symm

/-- Bundled `ClosedWalk` corollary of diagonal uniqueness of $C_4$ in $Q_{(6,2)}$. -/
theorem prependedNBTWalkCountMatrix_appendixC4_diag_unique_closedWalk
    (e : appendixDigraph.toSimpleGraphInclusive.Dart)
    (W : appendixDigraph.toSimpleGraphInclusive.Walk e.snd e.snd)
    (hlast : W.darts.getLast? = some e)
    (hclosed : (⟨e.snd, W⟩ : ClosedWalk appendixDigraph.toSimpleGraphInclusive) = ⟨1, appendixC4⟩) :
    e = appendixDartEquiv 7 :=
  prependedNBTWalkCountMatrix_appendixC4_diag_unique e W hlast
    (congrArg (fun C : ClosedWalk appendixDigraph.toSimpleGraphInclusive ↦ C.walk.darts) hclosed)

end AppendixTable1

/-! ### 4. Algorithm 1 (`CNBT-SC`) and Section 4.2 DSBM / DCSBM Parameters -/

section Algorithm1AndDSBM

/-- Algorithm 1 cluster phase parameter $\alpha = \exp(2\pi i / K)$ (`cyclicRoot K`). -/
noncomputable def cnbtClusterAlpha (K : ℕ) : ℂ := cyclicRoot K

/-- Definitional formula for `cnbtClusterAlpha`. -/
lemma cnbtClusterAlpha_def (K : ℕ) :
    cnbtClusterAlpha K = Complex.exp (2 * Real.pi * Complex.I / K) := by
  rw [cnbtClusterAlpha, cyclicRoot_def]

/-- `cnbtClusterAlpha K` coincides with `cyclicRoot K`. -/
theorem cnbtClusterAlpha_eq_cyclicRoot (K : ℕ) : cnbtClusterAlpha K = cyclicRoot K := by rfl

@[simp] theorem norm_cnbtClusterAlpha (K : ℕ) : ‖cnbtClusterAlpha K‖ = 1 :=
  norm_cyclicRoot K

/-- `(cnbtClusterAlpha K) ^ K = 1` whenever `1 ≤ K`. -/
theorem cnbtClusterAlpha_pow_eq_one {K : ℕ} (hK : 1 ≤ K) : (cnbtClusterAlpha K) ^ K = 1 :=
  cyclicRoot_pow_eq_one (by omega)

@[simp] theorem cnbtClusterAlpha_four : cnbtClusterAlpha 4 = Complex.I := cyclicRoot_four

/-- Algorithm 1 step 5 out-vector embedding matrix
$X = ((g_1)_\alpha^{\mathrm{out}} \dots (g_{\lfloor K/2 \rfloor})_\alpha^{\mathrm{out}})
\in \mathbb{C}^{V \times \lfloor K/2 \rfloor}$. -/
noncomputable def cnbtEmbeddingMatrix {V : Type*} [Fintype V] (G : Digraph V) (K : ℕ)
    (g : Fin (K / 2) → G.toSimpleGraphInclusive.Dart → ℂ) : Matrix V (Fin (K / 2)) ℂ :=
  Matrix.of fun v j ↦ outVector G (cnbtClusterAlpha K) (g j) v

/-- Unapplied definitional formula for `cnbtEmbeddingMatrix`. -/
lemma cnbtEmbeddingMatrix_def {V : Type*} [Fintype V] (G : Digraph V) (K : ℕ)
    (g : Fin (K / 2) → G.toSimpleGraphInclusive.Dart → ℂ) :
    cnbtEmbeddingMatrix G K g = Matrix.of fun v j ↦ outVector G (cnbtClusterAlpha K) (g j) v := by
  rfl

@[simp, grind =]
theorem cnbtEmbeddingMatrix_apply {V : Type*} [Fintype V] (G : Digraph V) (K : ℕ)
    (g : Fin (K / 2) → G.toSimpleGraphInclusive.Dart → ℂ) (v : V) (j : Fin (K / 2)) :
    cnbtEmbeddingMatrix G K g v j = outVector G (cnbtClusterAlpha K) (g j) v := by rfl

/-- Algorithm 1 step 5 in-vector variant embedding matrix
$X = ((g_1)_\alpha^{\mathrm{in}} \dots (g_{\lfloor K/2 \rfloor})_\alpha^{\mathrm{in}})
\in \mathbb{C}^{V \times \lfloor K/2 \rfloor}$. -/
noncomputable def cnbtInEmbeddingMatrix {V : Type*} [Fintype V] (G : Digraph V) (K : ℕ)
    (g : Fin (K / 2) → G.toSimpleGraphInclusive.Dart → ℂ) : Matrix V (Fin (K / 2)) ℂ :=
  Matrix.of fun v j ↦ inVector G (g j) v

/-- Unapplied definitional formula for `cnbtInEmbeddingMatrix`. -/
lemma cnbtInEmbeddingMatrix_def {V : Type*} [Fintype V] (G : Digraph V) (K : ℕ)
    (g : Fin (K / 2) → G.toSimpleGraphInclusive.Dart → ℂ) :
    cnbtInEmbeddingMatrix G K g = Matrix.of fun v j ↦ inVector G (g j) v := by rfl

@[simp, grind =]
theorem cnbtInEmbeddingMatrix_apply {V : Type*} [Fintype V] (G : Digraph V) (K : ℕ)
    (g : Fin (K / 2) → G.toSimpleGraphInclusive.Dart → ℂ) (v : V) (j : Fin (K / 2)) :
    cnbtInEmbeddingMatrix G K g v j = inVector G (g j) v := by rfl

/-- Squared Euclidean row norm $\sum_j |X_{v,j}|^2$ of row `v` of `X`. -/
noncomputable def cnbtRowNormSq {V m : Type*} [Fintype m] (X : Matrix V m ℂ) (v : V) : ℝ :=
  ∑ j : m, ‖X v j‖ ^ 2

/-- Unapplied definitional formula for `cnbtRowNormSq`. -/
lemma cnbtRowNormSq_def {V m : Type*} [Fintype m] (X : Matrix V m ℂ) (v : V) :
    cnbtRowNormSq X v = ∑ j : m, ‖X v j‖ ^ 2 := by rfl

/-- Euclidean row norm $\sqrt{\sum_j |X_{v,j}|^2}$ of row `v` of `X`. -/
noncomputable def cnbtRowNorm {V m : Type*} [Fintype m] (X : Matrix V m ℂ) (v : V) : ℝ :=
  Real.sqrt (cnbtRowNormSq X v)

/-- Unapplied definitional formula for `cnbtRowNorm`. -/
lemma cnbtRowNorm_def {V m : Type*} [Fintype m] (X : Matrix V m ℂ) (v : V) :
    cnbtRowNorm X v = Real.sqrt (cnbtRowNormSq X v) := by rfl

/-- Algorithm 1 step 6 row normalization $\tilde{X}_{v,j} = X_{v,j} / \|X_{v,\cdot}\|_2$. -/
noncomputable def cnbtRowNormalize {V m : Type*} [Fintype m] (X : Matrix V m ℂ) : Matrix V m ℂ :=
  Matrix.of fun v j ↦ X v j / (cnbtRowNorm X v : ℂ)

/-- Unapplied definitional formula for `cnbtRowNormalize`. -/
lemma cnbtRowNormalize_def {V m : Type*} [Fintype m] (X : Matrix V m ℂ) :
    cnbtRowNormalize X = Matrix.of fun v j ↦ X v j / (cnbtRowNorm X v : ℂ) := by rfl

@[simp, grind =]
theorem cnbtRowNormalize_apply {V m : Type*} [Fintype m] (X : Matrix V m ℂ) (v : V) (j : m) :
    cnbtRowNormalize X v j = X v j / (cnbtRowNorm X v : ℂ) := by rfl

/-- Algorithm 1 step 7 real-imaginary concatenation
$(\mathrm{real}(\tilde{X})\;\; \mathrm{imag}(\tilde{X}))
\in \mathbb{R}^{V \times (\lfloor K/2 \rfloor \oplus \lfloor K/2 \rfloor)}$. -/
def cnbtRealImagEmbedding {V : Type*} (K : ℕ) (Xtilde : Matrix V (Fin (K / 2)) ℂ) :
    Matrix V (Fin (K / 2) ⊕ Fin (K / 2)) ℝ :=
  Matrix.of fun v col ↦ Sum.elim (fun j ↦ (Xtilde v j).re) (fun j ↦ (Xtilde v j).im) col

/-- Unapplied definitional formula for `cnbtRealImagEmbedding`. -/
lemma cnbtRealImagEmbedding_def {V : Type*} (K : ℕ) (Xtilde : Matrix V (Fin (K / 2)) ℂ) :
    cnbtRealImagEmbedding K Xtilde =
      Matrix.of fun v col ↦
        Sum.elim (fun j ↦ (Xtilde v j).re) (fun j ↦ (Xtilde v j).im) col := by rfl

@[simp, grind =]
theorem cnbtRealImagEmbedding_inl {V : Type*} (K : ℕ) (Xtilde : Matrix V (Fin (K / 2)) ℂ)
    (v : V) (j : Fin (K / 2)) :
    cnbtRealImagEmbedding K Xtilde v (.inl j) = (Xtilde v j).re := by rfl

@[simp, grind =]
theorem cnbtRealImagEmbedding_inr {V : Type*} (K : ℕ) (Xtilde : Matrix V (Fin (K / 2)) ℂ)
    (v : V) (j : Fin (K / 2)) :
    cnbtRealImagEmbedding K Xtilde v (.inr j) = (Xtilde v j).im := by rfl

/-- When `K` is even, the real-imaginary embedding has exact feature dimension `K`. -/
theorem card_cnbtRealImagCols_of_even {K : ℕ} (hK : Even K) :
    Fintype.card (Fin (K / 2) ⊕ Fin (K / 2)) = K := by
  obtain ⟨m, rfl⟩ := hK
  simp; omega

/-- Whenever row `v` of `X` is nonzero, `cnbtRowNormalize X v` has unit complex Euclidean norm
and its real-imaginary embedding row `cnbtRealImagEmbedding K (cnbtRowNormalize X) v` has unit
real Euclidean norm. -/
theorem cnbtRealImagEmbedding_rowNormSq_eq_one {V : Type*} (K : ℕ)
    (X : Matrix V (Fin (K / 2)) ℂ) {v : V} (hv : X v ≠ 0) :
    cnbtRowNorm (cnbtRowNormalize X) v = 1 ∧
      (∑ col : Fin (K / 2) ⊕ Fin (K / 2),
        (cnbtRealImagEmbedding K (cnbtRowNormalize X) v col) ^ 2) = 1 ∧
      Real.sqrt (∑ col : Fin (K / 2) ⊕ Fin (K / 2),
        (cnbtRealImagEmbedding K (cnbtRowNormalize X) v col) ^ 2) = 1 := by
  have hne : ∃ j : Fin (K / 2), X v j ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨j₀, hj₀⟩ := hne
  have hsq_pos : 0 < cnbtRowNormSq X v :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩
  have hnorm_pos : 0 < cnbtRowNorm X v := Real.sqrt_pos.mpr hsq_pos
  have hnorm_sq : (cnbtRowNorm X v) ^ 2 = cnbtRowNormSq X v := Real.sq_sqrt hsq_pos.le
  have hcomplexSq : cnbtRowNormSq (cnbtRowNormalize X) v = 1 := by
    rw [cnbtRowNormSq_def]
    have hterm : ∀ j : Fin (K / 2),
        ‖cnbtRowNormalize X v j‖ ^ 2 = ‖X v j‖ ^ 2 / (cnbtRowNorm X v) ^ 2 := fun j ↦ by
      rw [cnbtRowNormalize_apply, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hnorm_pos.le, div_pow]
    simp_rw [hterm, ← Finset.sum_div, ← cnbtRowNormSq_def, hnorm_sq, div_self hsq_pos.ne']
  have hreal : (∑ col : Fin (K / 2) ⊕ Fin (K / 2),
      (cnbtRealImagEmbedding K (cnbtRowNormalize X) v col) ^ 2) = 1 := by
    rw [Fintype.sum_sum_type]
    simp_rw [cnbtRealImagEmbedding_inl, cnbtRealImagEmbedding_inr]
    rw [← Finset.sum_add_distrib]
    have hnormSq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp_rw [hnormSq]
    exact hcomplexSq
  exact ⟨by rw [cnbtRowNorm_def, hcomplexSq, Real.sqrt_one], hreal, by rw [hreal, Real.sqrt_one]⟩

/-- Section 4.2 DSBM circular orientation probability matrix $F \in \mathbb{R}^{K \times K}$
with entries $1 - \eta$ on $a + 1 \equiv b \pmod K$, $\eta$ on $b + 1 \equiv a \pmod K$, and
$1/2$ otherwise. -/
noncomputable def dsbmCircularOrientationProb (K : ℕ) (η : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun a b ↦
    if (a.val + 1) % K = b.val then 1 - η
    else if (b.val + 1) % K = a.val then η
    else (1 / 2 : ℝ)

/-- Unapplied definitional formula for `dsbmCircularOrientationProb`. -/
lemma dsbmCircularOrientationProb_def (K : ℕ) (η : ℝ) :
    dsbmCircularOrientationProb K η = Matrix.of fun a b ↦
      if (a.val + 1) % K = b.val then 1 - η
      else if (b.val + 1) % K = a.val then η
      else (1 / 2 : ℝ) := by rfl

@[simp, grind =]
theorem dsbmCircularOrientationProb_apply (K : ℕ) (η : ℝ) (a b : Fin K) :
    dsbmCircularOrientationProb K η a b =
      if (a.val + 1) % K = b.val then 1 - η
      else if (b.val + 1) % K = a.val then η
      else (1 / 2 : ℝ) := by rfl

/-- Orientation conservation $F_{a,b} + F_{b,a} = 1$ for every `η : ℝ` whenever `3 ≤ K`. -/
theorem dsbmCircularOrientationProb_add_symm {K : ℕ} (hK : 3 ≤ K) (η : ℝ) (a b : Fin K) :
    dsbmCircularOrientationProb K η a b + dsbmCircularOrientationProb K η b a = 1 := by
  rw [dsbmCircularOrientationProb_apply, dsbmCircularOrientationProb_apply]
  have hnot_both : ¬ ((a.val + 1) % K = b.val ∧ (b.val + 1) % K = a.val) := by
    rintro ⟨hab, hba⟩
    have ha := a.isLt
    have hmod : (a.val + 2) % K = a.val := by
      have h1 : (a.val + 1 + 1) % K = ((a.val + 1) % K + 1) % K := by simp [Nat.add_mod]
      rw [show a.val + 2 = a.val + 1 + 1 by omega, h1, hab, hba]
    rcases (by omega : a.val + 1 < K ∨ a.val + 1 = K) with hlt | heq
    · rcases (by omega : a.val + 2 < K ∨ a.val + 2 = K) with h2 | h2
      · rw [Nat.mod_eq_of_lt h2] at hmod; omega
      · rw [h2, Nat.mod_self] at hmod; omega
    · rw [show a.val + 2 = 1 + 1 * K by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : 1 < K)] at hmod
      omega
  by_cases hab : (a.val + 1) % K = b.val
  · have hba : (b.val + 1) % K ≠ a.val := fun h ↦ hnot_both ⟨hab, h⟩
    simp [hab, hba]
  · by_cases hba : (b.val + 1) % K = a.val <;> simp [hab, hba]; norm_num

/-- Every entry $F_{a,b}$ lies in `[0, 1]` whenever `η ∈ [0, 1]`. -/
theorem dsbmCircularOrientationProb_mem_Icc (K : ℕ) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (a b : Fin K) : dsbmCircularOrientationProb K η a b ∈ Set.Icc (0 : ℝ) 1 := by
  rw [dsbmCircularOrientationProb_apply]
  split_ifs <;> constructor <;> linarith [hη.1, hη.2]

/-- Section 4.2 sparse DSBM/DCSBM forward-cluster rate $\Gamma_{\mathrm{correct}}$. -/
noncomputable def sbmGammaCorrect (c ε η : ℝ) : ℝ := 2 * c * ε * η / (1 + η * (1 + ε))

/-- Definitional formula for `sbmGammaCorrect`. -/
lemma sbmGammaCorrect_def (c ε η : ℝ) :
    sbmGammaCorrect c ε η = 2 * c * ε * η / (1 + η * (1 + ε)) := by rfl

/-- Section 4.2 sparse DSBM/DCSBM reverse-cluster rate $\Gamma_{\mathrm{reverse}}$. -/
noncomputable def sbmGammaReverse (c ε η : ℝ) : ℝ := 2 * c * η / (1 + η * (1 + ε))

/-- Definitional formula for `sbmGammaReverse`. -/
lemma sbmGammaReverse_def (c ε η : ℝ) :
    sbmGammaReverse c ε η = 2 * c * η / (1 + η * (1 + ε)) := by rfl

/-- Section 4.2 sparse DSBM/DCSBM intra/other-cluster rate $\Gamma_{\mathrm{intra}}$. -/
noncomputable def sbmGammaIntra (c ε η : ℝ) : ℝ := 2 * c / (1 + η * (1 + ε))

/-- Definitional formula for `sbmGammaIntra`. -/
lemma sbmGammaIntra_def (c ε η : ℝ) :
    sbmGammaIntra c ε η = 2 * c / (1 + η * (1 + ε)) := by rfl

/-- Ratio identity $\Gamma_{\mathrm{correct}} / \Gamma_{\mathrm{reverse}} = \epsilon$. -/
theorem sbmGammaCorrect_div_reverse {c ε η : ℝ} (hc : c ≠ 0) (hη : η ≠ 0)
    (hden : 1 + η * (1 + ε) ≠ 0) :
    sbmGammaCorrect c ε η / sbmGammaReverse c ε η = ε := by
  rw [sbmGammaCorrect_def, sbmGammaReverse_def]; field_simp

/-- Ratio identity $\Gamma_{\mathrm{reverse}} / \Gamma_{\mathrm{intra}} = \eta$. -/
theorem sbmGammaReverse_div_intra {c ε η : ℝ} (hc : c ≠ 0) (hden : 1 + η * (1 + ε) ≠ 0) :
    sbmGammaReverse c ε η / sbmGammaIntra c ε η = η := by
  rw [sbmGammaReverse_def, sbmGammaIntra_def]; field_simp

/-- Total rate identity
$\Gamma_{\mathrm{correct}} + \Gamma_{\mathrm{reverse}} + \Gamma_{\mathrm{intra}} = 2c$. -/
theorem sbmGamma_sum_eq_two_mul {c ε η : ℝ} (hden : 1 + η * (1 + ε) ≠ 0) :
    sbmGammaCorrect c ε η + sbmGammaReverse c ε η + sbmGammaIntra c ε η = 2 * c := by
  rw [sbmGammaCorrect_def, sbmGammaReverse_def, sbmGammaIntra_def]; field_simp; ring

/-- Positivity specialization of the three sparse DSBM/DCSBM rate identities when `0 < c`,
`0 < ε`, and `0 < η`. -/
theorem sbmGamma_identities_of_pos {c ε η : ℝ} (hc : 0 < c) (hε : 0 < ε) (hη : 0 < η) :
    sbmGammaCorrect c ε η / sbmGammaReverse c ε η = ε ∧
      sbmGammaReverse c ε η / sbmGammaIntra c ε η = η ∧
      sbmGammaCorrect c ε η + sbmGammaReverse c ε η + sbmGammaIntra c ε η = 2 * c := by
  have hden : 1 + η * (1 + ε) ≠ 0 := by nlinarith
  exact ⟨sbmGammaCorrect_div_reverse hc.ne' hη.ne' hden,
    sbmGammaReverse_div_intra hc.ne' hden, sbmGamma_sum_eq_two_mul hden⟩

/-- Section 4.2 circular cluster rate matrix $\Gamma \in \mathbb{R}^{K \times K}$ for the sparse
DSBM/DCSBM experiment. -/
noncomputable def dsbmCircularGamma (K : ℕ) (c ε η : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun a b ↦
    if (a.val + 1) % K = b.val then sbmGammaCorrect c ε η
    else if (b.val + 1) % K = a.val then sbmGammaReverse c ε η
    else sbmGammaIntra c ε η

/-- Unapplied definitional formula for `dsbmCircularGamma`. -/
lemma dsbmCircularGamma_def (K : ℕ) (c ε η : ℝ) :
    dsbmCircularGamma K c ε η = Matrix.of fun a b ↦
      if (a.val + 1) % K = b.val then sbmGammaCorrect c ε η
      else if (b.val + 1) % K = a.val then sbmGammaReverse c ε η
      else sbmGammaIntra c ε η := by rfl

@[simp, grind =]
theorem dsbmCircularGamma_apply (K : ℕ) (c ε η : ℝ) (a b : Fin K) :
    dsbmCircularGamma K c ε η a b =
      if (a.val + 1) % K = b.val then sbmGammaCorrect c ε η
      else if (b.val + 1) % K = a.val then sbmGammaReverse c ε η
      else sbmGammaIntra c ε η := by rfl

/-- Row sum of `dsbmCircularGamma 3 c ε η` equals `2 * c` when `1 + η * (1 + ε) ≠ 0`. -/
theorem sum_dsbmCircularGamma_three_row {c ε η : ℝ} (hden : 1 + η * (1 + ε) ≠ 0) (a : Fin 3) :
    (∑ b : Fin 3, dsbmCircularGamma 3 c ε η a b) = 2 * c := by
  have hsum := sbmGamma_sum_eq_two_mul (c := c) hden
  fin_cases a <;> simp [Fin.sum_univ_three] <;> linarith

/-- Section 4.2 DCSBM edge generation weight $\theta_u \theta_v \Gamma_{a,b} / n$. -/
noncomputable def dcsbmEdgeProb {V : Type*} (K n : ℕ) (θ : V → ℝ) (cluster : V → Fin K)
    (c ε η : ℝ) (u v : V) : ℝ :=
  θ u * θ v * dsbmCircularGamma K c ε η (cluster u) (cluster v) / n

/-- Unapplied definitional formula for `dcsbmEdgeProb`. -/
lemma dcsbmEdgeProb_def {V : Type*} (K n : ℕ) (θ : V → ℝ) (cluster : V → Fin K) (c ε η : ℝ) :
    dcsbmEdgeProb K n θ cluster c ε η =
      fun u v ↦ θ u * θ v * dsbmCircularGamma K c ε η (cluster u) (cluster v) / n := by rfl

@[simp, grind =]
theorem dcsbmEdgeProb_apply {V : Type*} (K n : ℕ) (θ : V → ℝ) (cluster : V → Fin K)
    (c ε η : ℝ) (u v : V) :
    dcsbmEdgeProb K n θ cluster c ε η u v =
      θ u * θ v * dsbmCircularGamma K c ε η (cluster u) (cluster v) / n := by rfl

end Algorithm1AndDSBM

/-! ### 5. Joint Intended-Domain Non-Vacuity on `appendixDigraph` -/

section NonVacuity

/-- Joint intended-domain non-vacuity on `appendixDigraph` at $R = 4$, $\alpha = i$:
confirms simultaneously that `appendixDigraph` is loopless and non-symmetric, `‖i‖ = 1` and
`i ^ 4 = 1`, and that Lemma 1 (`weightedNBTWalkMatrix_*`), Lemma 2
(`prependedNBTWalkCountMatrix_ge_one`), Corollary 1 (`pow_complexNonBacktrackingMatrix_eq_sum`),
the Section 3.1 trace identity (`trace_complexNonBacktrackingMatrix_pow`), and Theorem 1
(`inOutVector_complexNonBacktrackingMatrix_mulVec` and
`isMatrixEigenpair_inOutBlockMatrix_of_sq_ne_one`) all apply jointly without degeneracy. -/
theorem appendixDigraph_joint_nonvacuity :
    appendixDigraph.IsLoopless ∧
      ¬ appendixDigraph.IsSymmetric ∧
      ‖Complex.I‖ = 1 ∧
      Complex.I ^ 4 = 1 ∧
      weightedNBTWalkMatrix appendixDigraph 4 Complex.I 1 =
        hermitianAdjMatrix appendixDigraph Complex.I ∧
      weightedNBTWalkMatrix appendixDigraph 4 Complex.I 2 =
        hermitianAdjMatrix appendixDigraph Complex.I ^ 2 -
          mixedDegreeMatrix appendixDigraph ℂ ∧
      (∀ k : ℕ, 3 ≤ k →
        weightedNBTWalkMatrix appendixDigraph 4 Complex.I k =
          weightedNBTWalkMatrix appendixDigraph 4 Complex.I (k - 1) *
              hermitianAdjMatrix appendixDigraph Complex.I -
            weightedNBTWalkMatrix appendixDigraph 4 Complex.I (k - 2) *
              (mixedDegreeMatrix appendixDigraph ℂ - 1)) ∧
      (∀ (k : ℕ) (r : ZMod 4), 1 ≤ k →
        prependedNBTWalkCountMatrix appendixDigraph 4 k r =
          biNonBacktrackingMatrix appendixDigraph ℤ *
              prependedNBTWalkCountMatrix appendixDigraph 4 (k - 1) r +
            strictOutNonBacktrackingMatrix appendixDigraph ℤ *
              prependedNBTWalkCountMatrix appendixDigraph 4 (k - 1) (r - 1) +
            strictInNonBacktrackingMatrix appendixDigraph ℤ *
              prependedNBTWalkCountMatrix appendixDigraph 4 (k - 1) (r + 1)) ∧
      (∀ k : ℕ,
        complexNonBacktrackingMatrix appendixDigraph Complex.I ^ k =
          ∑ r : ZMod 4, Complex.I ^ r.val •
            (prependedNBTWalkCountMatrix appendixDigraph 4 k r).map
              (Int.castRingHom ℂ)) ∧
      (∀ k : ℕ, 1 ≤ k →
        Matrix.trace (complexNonBacktrackingMatrix appendixDigraph Complex.I ^ k) =
          ∑ r : ZMod 4, Complex.I ^ r.val *
            (taillessNBTCycleCount appendixDigraph 4 k r : ℂ)) ∧
      (∀ g : appendixDigraph.toSimpleGraphInclusive.Dart → ℂ,
        inOutVector appendixDigraph Complex.I
            (complexNonBacktrackingMatrix appendixDigraph Complex.I *ᵥ g) =
          inOutBlockMatrix appendixDigraph Complex.I *ᵥ
            inOutVector appendixDigraph Complex.I g) ∧
      (∀ (μ : ℂ) (u : appendixDigraph.toSimpleGraphInclusive.Dart → ℂ),
        IsMatrixEigenpair (complexNonBacktrackingMatrix appendixDigraph Complex.I) μ u →
          μ ^ 2 ≠ 1 →
            IsMatrixEigenpair (inOutBlockMatrix appendixDigraph Complex.I) μ
              (inOutVector appendixDigraph Complex.I u)) := by
  have hG : appendixDigraph.IsLoopless := isLoopless_appendixDigraph
  have hα : ‖Complex.I‖ = 1 := Complex.norm_I
  have hR : Complex.I ^ 4 = 1 := by norm_num [pow_succ, Complex.I_mul_I]
  exact ⟨hG, not_isSymmetric_appendixDigraph, hα, hR,
    weightedNBTWalkMatrix_one hG 4 hα hR,
    weightedNBTWalkMatrix_two hG 4 hα hR,
    fun k hk ↦ weightedNBTWalkMatrix_ge_three hG 4 hα hR hk,
    fun k r hk ↦ prependedNBTWalkCountMatrix_ge_one appendixDigraph 4 hk r,
    fun k ↦ pow_complexNonBacktrackingMatrix_eq_sum appendixDigraph 4 hα hR k,
    fun k hk ↦ trace_complexNonBacktrackingMatrix_pow appendixDigraph 4 hα hR hk,
    fun g ↦ inOutVector_complexNonBacktrackingMatrix_mulVec appendixDigraph hG hα g,
    fun μ u hu hμ ↦
      isMatrixEigenpair_inOutBlockMatrix_of_sq_ne_one appendixDigraph hG hα hu hμ⟩

/-- Joint intended-domain non-vacuity on `appendixDigraph` at $R = 4$, $\alpha = i$,
$u = 1 / 5$: verifies Corollary 2 (`ihara_eval`), the formal zeta-determinant identities
(`weightedZetaInvSeries_eq_det`, `weightedZetaSeries_mul_det_eq_one`), and convergent Euler product
identities (`tprod_weightedZetaInv_complex_eq_ihara`, `tprod_weightedZeta_complex_inv_eq_ihara`,
`tprod_weightedZeta_complex_mul_det_eq_one`) simultaneously on `appendixDigraph`. -/
theorem appendixDigraph_ihara_zeta_nonvacuity :
    weightedZetaInvSeries appendixDigraph 4 Complex.I =
        ((1 : Matrix appendixDigraph.toSimpleGraphInclusive.Dart
            appendixDigraph.toSimpleGraphInclusive.Dart (PowerSeries ℂ)) -
          (PowerSeries.X : PowerSeries ℂ) •
            (complexNonBacktrackingMatrix appendixDigraph Complex.I).map PowerSeries.C).det ∧
      weightedZetaSeries appendixDigraph 4 Complex.I *
        ((1 : Matrix appendixDigraph.toSimpleGraphInclusive.Dart
            appendixDigraph.toSimpleGraphInclusive.Dart (PowerSeries ℂ)) -
          (PowerSeries.X : PowerSeries ℂ) •
            (complexNonBacktrackingMatrix appendixDigraph Complex.I).map
              PowerSeries.C).det = 1 ∧
      ((1 : Matrix appendixDigraph.toSimpleGraphInclusive.Dart
            appendixDigraph.toSimpleGraphInclusive.Dart ℂ) -
          (1 / 5 : ℂ) • complexNonBacktrackingMatrix appendixDigraph Complex.I).det =
        (1 - (1 / 5 : ℂ) ^ 2) ^
            ((appendixDigraph.toSimpleGraphInclusive.edgeSet.ncard : ℤ) -
              (Fintype.card (Fin 4) : ℤ)) *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) -
            (1 / 5 : ℂ) • hermitianAdjMatrix appendixDigraph Complex.I +
            (1 / 5 : ℂ) ^ 2 • (mixedDegreeMatrix appendixDigraph ℂ - 1)).det ∧
      (∏' c : PrimTaillessCycleClass appendixDigraph,
          (1 - Complex.I ^ (c.1.rotation appendixDigraph 4).val * (1 / 5 : ℂ) ^ c.1.length)) =
        (1 - (1 / 5 : ℂ) ^ 2) ^
            ((appendixDigraph.toSimpleGraphInclusive.edgeSet.ncard : ℤ) -
              (Fintype.card (Fin 4) : ℤ)) *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) -
            (1 / 5 : ℂ) • hermitianAdjMatrix appendixDigraph Complex.I +
            (1 / 5 : ℂ) ^ 2 • (mixedDegreeMatrix appendixDigraph ℂ - 1)).det ∧
      (∏' c : PrimTaillessCycleClass appendixDigraph,
          (1 - Complex.I ^ (c.1.rotation appendixDigraph 4).val *
            (1 / 5 : ℂ) ^ c.1.length)⁻¹)⁻¹ =
        (1 - (1 / 5 : ℂ) ^ 2) ^
            ((appendixDigraph.toSimpleGraphInclusive.edgeSet.ncard : ℤ) -
              (Fintype.card (Fin 4) : ℤ)) *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) -
            (1 / 5 : ℂ) • hermitianAdjMatrix appendixDigraph Complex.I +
            (1 / 5 : ℂ) ^ 2 • (mixedDegreeMatrix appendixDigraph ℂ - 1)).det ∧
      (∏' c : PrimTaillessCycleClass appendixDigraph,
          (1 - Complex.I ^ (c.1.rotation appendixDigraph 4).val *
            (1 / 5 : ℂ) ^ c.1.length)⁻¹) *
        ((1 : Matrix appendixDigraph.toSimpleGraphInclusive.Dart
            appendixDigraph.toSimpleGraphInclusive.Dart ℂ) -
          (1 / 5 : ℂ) • complexNonBacktrackingMatrix appendixDigraph Complex.I).det = 1 := by
  have hG : appendixDigraph.IsLoopless := isLoopless_appendixDigraph
  have hα : ‖Complex.I‖ = 1 := Complex.norm_I
  have hR : Complex.I ^ 4 = 1 := by norm_num [pow_succ, Complex.I_mul_I]
  have hu : ‖(1 / 5 : ℂ)‖ * (Fintype.card (Fin 4) : ℝ) < 1 := by norm_num
  have hu2 : (1 / 5 : ℂ) ^ 2 ≠ 1 := by norm_num
  exact ⟨weightedZetaInvSeries_eq_det appendixDigraph 4 hα hR,
    weightedZetaSeries_mul_det_eq_one appendixDigraph 4 hα hR,
    ihara_eval appendixDigraph hG hα hu2,
    tprod_weightedZetaInv_complex_eq_ihara appendixDigraph hG 4 hα hR hu hu2,
    tprod_weightedZeta_complex_inv_eq_ihara appendixDigraph hG 4 hα hR hu hu2,
    tprod_weightedZeta_complex_mul_det_eq_one appendixDigraph 4 hα hR hu⟩

end NonVacuity

end Papers.arxiv_2507_12503
