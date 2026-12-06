module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Åkerstedt, Harald Hultin, B. L. G.
   Jonsson, "An Array Decomposition Method for Finite Arrays with Electrically Connected
   Elements for fast Toeplitz Solvers", arXiv:2506.04710 (v1), https://arxiv.org/abs/2506.04710,
   DOI: https://doi.org/10.1109/TAP.2025.3634975. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2506_04710.BlockToeplitzStructure
public import Papers.arxiv_2506_04710.MemoryScaling

import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Full Block Form and Lossless Sparse ADM Impedance Matrix Reconstruction

This module formalizes under standard Lean axioms the $2 \times 2$ block partition
$Z^{\mathrm{part}} = \begin{bmatrix} A & B^T \\ B & C \end{bmatrix}$ and the lossless
compressed sparse dictionary `SparseADMStorage` for finite $N_x \times N_y$ electrically
connected nine-component arrays from Section II.C and Appendix A of Åkerstedt, Hultin, and
Jonsson (arXiv:2506.04710v1):

1. **Global block partition**: five-group margin index `MarginIdx`, part split equivalence
   `partSplitEquiv`, global RWG edge index `ArrayEdgeIdx`, interior/margin split equivalence
   `arrayEdgeSplitEquiv`, full assembled matrix `NineComponentArrayMesh.ZPart`, margin-to-element
   matrix `NineComponentArrayMesh.blockB`, margin-to-margin matrix
   `NineComponentArrayMesh.blockCMatrix`, and block partition theorem `ZPart_eq_fromBlocks`.
2. **Compressed sparse ADM dictionary and exact memory count**: `SparseADMStorage`, assembly
   `SparseADMStorage.ofMesh`, exact scalar entry counter `SparseADMStorage.entryCount`, and the
   exact scaling theorem `sparseADMStorage_entryCount_eq_memTotal` equating `s.entryCount` to
   `memTotal Nx Ny arr.numEdges`.
3. **Lossless full matrix reconstruction**: Toeplitz block lookups `toeplitzLookup` and
   `symmToeplitzLookup`, block reconstructors `SparseADMStorage.reconstructA`,
   `SparseADMStorage.reconstructB`, `SparseADMStorage.reconstructCGroup`,
   `SparseADMStorage.reconstructCMatrix`, `SparseADMStorage.reconstructZPart`, and the entrywise
   lossless reconstruction theorem `reconstructZPart_eq`.
4. **3D bowtie array witness**: explicit planar bowtie nine-component array `bowtieArrayMesh` with
   pairwise disjoint part supports (`bowtieArrayMesh_disjoint`) and unconditional lossless
   reconstruction plus exact `memTotal` memory match (`bowtieArrayMesh_reconstructZPart_eq`).

## Main declarations

* `MarginIdx`, `marginPart`, `partSplitEquiv`, `ArrayEdgeIdx`, `ElemEdgeIdx`, `MarginEdgeIdx`,
  `arrayEdgeSplitEquiv`, `NineComponentArrayMesh.ZPart`, `NineComponentArrayMesh.blockB`,
  `NineComponentArrayMesh.blockCMatrix`, `ZPart_eq_fromBlocks`.
* `marginEdgeGroupEquiv`, `blockCMatrix_reindex_eq_blockC`.
* `EdgeMat`, `SparseADMStorage`, `SparseADMStorage.ofMesh`, `SparseADMStorage.entryCount`,
  `sparseADMStorage_entryCount_eq_memTotal`.
* `toeplitzLookup`, `symmToeplitzLookup`, `SparseADMStorage.c55Block`,
  `SparseADMStorage.reconstructA`, `SparseADMStorage.reconstructB`,
  `SparseADMStorage.reconstructCLower`, `SparseADMStorage.reconstructCGroup`,
  `SparseADMStorage.reconstructCMatrix`, `SparseADMStorage.reconstructZPart`,
  `reconstructZPart_eq`.
* `bowtieLatticeSpacing`, `bowtieArrayMesh`, `bowtieArrayMesh_disjoint`,
  `bowtieArrayMesh_reconstructZPart_eq`.

## Source correspondence

* `main.tex` (`sec:Toeplitz`, Section II.C):
  * Lines 803–811 (`eq:matrixForm`, Eq. (11)): block partition of $Z^{\mathrm{part}}$ into $A$,
    $B^T$, $B$, and $C$ (`MarginIdx`, `partSplitEquiv`, `ZPart_eq_fromBlocks`).
  * Appendix A, lines 1563–1600 (`eq:calcScalingA`, `eq:calcScalingB`, `eq:calcScalingC`,
    Eqs. (29)–(31)): lossless sparse storage dictionary `SparseADMStorage` matching `memTotal`
    (`sparseADMStorage_entryCount_eq_memTotal`, `reconstructZPart_eq`).
-/

open scoped Matrix

public section

namespace Papers.arxiv_2506_04710

/-- Five-group margin part index type for an $N_x \times N_y$ nine-component array:
left strip (`Fin Ny`), right strip (`Fin Ny`), top strip (`Fin Nx`), bottom strip (`Fin Nx`),
and four corner parts (`Fin 4`). -/
abbrev MarginIdx (Nx Ny : ℕ) : Type := Fin Ny ⊕ Fin Ny ⊕ Fin Nx ⊕ Fin Nx ⊕ Fin 4

/-- Structured array part corresponding to a margin part index `m : MarginIdx Nx Ny`. -/
@[expose]
def marginPart {Nx Ny : ℕ} : MarginIdx Nx Ny → ArrayPartBlock Nx Ny
  | .inl r => .left r
  | .inr (.inl r) => .right r
  | .inr (.inr (.inl c)) => .top c
  | .inr (.inr (.inr (.inl c))) => .bottom c
  | .inr (.inr (.inr (.inr k))) => cornerPart Nx Ny k

/-- Partition equivalence splitting `ArrayPartBlock Nx Ny` into the interior
`Fin Ny × Fin Nx` element grid and the five margin groups `MarginIdx Nx Ny`. -/
@[expose]
def partSplitEquiv (Nx Ny : ℕ) :
    ArrayPartBlock Nx Ny ≃ (Fin Ny × Fin Nx) ⊕ MarginIdx Nx Ny where
  toFun
    | .elem r c => .inl (r, c)
    | .left r => .inr (.inl r)
    | .right r => .inr (.inr (.inl r))
    | .top c => .inr (.inr (.inr (.inl c)))
    | .bottom c => .inr (.inr (.inr (.inr (.inl c))))
    | .topLeft => .inr (.inr (.inr (.inr (.inr 0))))
    | .topRight => .inr (.inr (.inr (.inr (.inr 1))))
    | .bottomLeft => .inr (.inr (.inr (.inr (.inr 2))))
    | .bottomRight => .inr (.inr (.inr (.inr (.inr 3))))
  invFun
    | .inl (r, c) => .elem r c
    | .inr m => marginPart m
  left_inv p := by cases p <;> rfl
  right_inv x := by
    rcases x with ⟨r, c⟩ | r | r | c | c | k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · fin_cases k <;> rfl

/-- Global scalar RWG edge index across all `P_N` parts of an $N_x \times N_y$ array. -/
abbrev ArrayEdgeIdx (arr : NineComponentArrayMesh) (Nx Ny : ℕ) : Type :=
  Σ p : ArrayPartBlock Nx Ny, Fin (arr.numEdges (partComp p))

/-- Interior element scalar RWG edge index type (indexing rows/columns of $A$). -/
abbrev ElemEdgeIdx (arr : NineComponentArrayMesh) (Nx Ny : ℕ) : Type :=
  Fin Ny × (Fin Nx × Fin (arr.numEdges comp5))

/-- Margin scalar RWG edge index type across all five margin groups (indexing rows of $B$
and rows/columns of $C$). -/
abbrev MarginEdgeIdx (arr : NineComponentArrayMesh) (Nx Ny : ℕ) : Type :=
  Σ m : MarginIdx Nx Ny, Fin (arr.numEdges (partComp (marginPart m)))

/-- Partition equivalence splitting all RWG edges of an $N_x \times N_y$ array into
interior element edges (`ElemEdgeIdx`) and margin edges (`MarginEdgeIdx`). -/
@[expose]
def arrayEdgeSplitEquiv (arr : NineComponentArrayMesh) (Nx Ny : ℕ) :
    ArrayEdgeIdx arr Nx Ny ≃ ElemEdgeIdx arr Nx Ny ⊕ MarginEdgeIdx arr Nx Ny where
  toFun
    | ⟨.elem r c, a⟩ => .inl (r, (c, a))
    | ⟨.left r, a⟩ => .inr ⟨.inl r, a⟩
    | ⟨.right r, a⟩ => .inr ⟨.inr (.inl r), a⟩
    | ⟨.top c, a⟩ => .inr ⟨.inr (.inr (.inl c)), a⟩
    | ⟨.bottom c, a⟩ => .inr ⟨.inr (.inr (.inr (.inl c))), a⟩
    | ⟨.topLeft, a⟩ => .inr ⟨.inr (.inr (.inr (.inr 0))), a⟩
    | ⟨.topRight, a⟩ => .inr ⟨.inr (.inr (.inr (.inr 1))), a⟩
    | ⟨.bottomLeft, a⟩ => .inr ⟨.inr (.inr (.inr (.inr 2))), a⟩
    | ⟨.bottomRight, a⟩ => .inr ⟨.inr (.inr (.inr (.inr 3))), a⟩
  invFun
    | .inl (r, (c, a)) => ⟨.elem r c, a⟩
    | .inr ⟨m, a⟩ => ⟨marginPart m, a⟩
  left_inv x := by rcases x with ⟨p, a⟩; cases p <;> rfl
  right_inv x := by
    rcases x with ⟨r, c, a⟩ | ⟨m, a⟩
    · rfl
    · rcases m with r | r | c | c | k
      · rfl
      · rfl
      · rfl
      · rfl
      · fin_cases k <;> rfl

namespace NineComponentArrayMesh

/-- Full assembled $N_{\mathrm{tot}} \times N_{\mathrm{tot}}$ MoM impedance matrix
$Z^{\mathrm{part}}$ in structured part order. -/
@[expose]
noncomputable def ZPart (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix (ArrayEdgeIdx arr Nx Ny) (ArrayEdgeIdx arr Nx Ny) ℂ :=
  Matrix.of fun x y ↦ arr.partSubmatrix k η x.1 y.1 x.2 y.2

/-- Assembled margin-to-element interaction matrix $B$. -/
@[expose]
noncomputable def blockB (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix (MarginEdgeIdx arr Nx Ny) (ElemEdgeIdx arr Nx Ny) ℂ :=
  Matrix.of fun x q ↦
    arr.partSubmatrix k η (marginPart x.1) (ArrayPartBlock.elem q.1 q.2.1) x.2 q.2.2

/-- Assembled margin-to-margin interaction matrix $C$. -/
@[expose]
noncomputable def blockCMatrix (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix (MarginEdgeIdx arr Nx Ny) (MarginEdgeIdx arr Nx Ny) ℂ :=
  Matrix.of fun x y ↦ arr.partSubmatrix k η (marginPart x.1) (marginPart y.1) x.2 y.2

end NineComponentArrayMesh

/-- **Block Partition of $Z^{\mathrm{part}}$**: reindexing $Z^{\mathrm{part}}$ along
`arrayEdgeSplitEquiv` yields $\begin{bmatrix} A & B^T \\ B & C \end{bmatrix}$. -/
theorem ZPart_eq_fromBlocks (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix.reindex (arrayEdgeSplitEquiv arr Nx Ny) (arrayEdgeSplitEquiv arr Nx Ny)
        (arr.ZPart k η Nx Ny) =
      Matrix.fromBlocks (arr.blockA k η Nx Ny) (arr.blockB k η Nx Ny)ᵀ
        (arr.blockB k η Nx Ny) (arr.blockCMatrix k η Nx Ny) := by
  ext (⟨r₁, c₁, a⟩ | ⟨m₁, a⟩) (⟨r₂, c₂, b⟩ | ⟨m₂, b⟩)
  · rfl
  · simp only [Matrix.reindex_apply, arrayEdgeSplitEquiv, Equiv.coe_fn_symm_mk,
      Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, NineComponentArrayMesh.ZPart,
      NineComponentArrayMesh.blockB, Matrix.of_apply, NineComponentArrayMesh.partSubmatrix_apply]
    exact efieImpedance_symm k η _ _
  · rfl
  · rfl

/-- Equivalence identifying `MarginEdgeIdx arr Nx Ny` with
`Σ i : Fin 5, MarginGroupIdx arr Nx Ny i`. -/
@[expose]
def marginEdgeGroupEquiv (arr : NineComponentArrayMesh) (Nx Ny : ℕ) :
    MarginEdgeIdx arr Nx Ny ≃ Σ i : Fin 5, MarginGroupIdx arr Nx Ny i where
  toFun
    | ⟨.inl r, a⟩ => ⟨0, (r, a)⟩
    | ⟨.inr (.inl r), a⟩ => ⟨1, (r, a)⟩
    | ⟨.inr (.inr (.inl c)), a⟩ => ⟨2, (c, a)⟩
    | ⟨.inr (.inr (.inr (.inl c))), a⟩ => ⟨3, (c, a)⟩
    | ⟨.inr (.inr (.inr (.inr k))), a⟩ =>
        ⟨4, ⟨k, finCongr (congrArg arr.numEdges (partComp_cornerPart k)) a⟩⟩
  invFun
    | ⟨0, (r, a)⟩ => ⟨.inl r, a⟩
    | ⟨1, (r, a)⟩ => ⟨.inr (.inl r), a⟩
    | ⟨2, (c, a)⟩ => ⟨.inr (.inr (.inl c)), a⟩
    | ⟨3, (c, a)⟩ => ⟨.inr (.inr (.inr (.inl c))), a⟩
    | ⟨4, ⟨k, a⟩⟩ =>
        ⟨.inr (.inr (.inr (.inr k))),
          (finCongr (congrArg arr.numEdges (partComp_cornerPart k))).symm a⟩
  left_inv x := by
    rcases x with ⟨r | r | c | c | ⟨k, hk⟩, a⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · interval_cases k <;> rfl
  right_inv x := by
    rcases x with ⟨⟨i, hi⟩, x⟩
    interval_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rcases x with ⟨⟨k, hk⟩, a⟩
      interval_cases k <;> rfl

theorem blockCMatrix_reindex_eq_blockC (arr : NineComponentArrayMesh) (k η : ℝ)
    (Nx Ny : ℕ) (i j : Fin 5)
    (x : MarginGroupIdx arr Nx Ny i) (y : MarginGroupIdx arr Nx Ny j) :
    Matrix.reindex (marginEdgeGroupEquiv arr Nx Ny) (marginEdgeGroupEquiv arr Nx Ny)
        (arr.blockCMatrix k η Nx Ny) ⟨i, x⟩ ⟨j, y⟩ =
      arr.blockC k η Nx Ny i j x y := by
  fin_cases i <;> fin_cases j <;> (rw [arr.blockC_apply]; rfl)

/-- Complex interaction submatrix type between components `c₁` and `c₂`. -/
abbrev EdgeMat (arr : NineComponentArrayMesh) (c₁ c₂ : Fin 9) : Type :=
  Matrix (Fin (arr.numEdges c₁)) (Fin (arr.numEdges c₂)) ℂ

/-- Lossless compressed sparse dictionary storing only the unique generator submatrices of
$A$ (two-level symmetric block-Toeplitz), $B = [B_1^T \ \cdots \ B_8^T]^T$, and
$C = [C_{ij}]_{1 \le i, j \le 5}$. -/
structure SparseADMStorage (arr : NineComponentArrayMesh) (Nx Ny : ℕ) where
  /-- First column of diagonal block $A_0^{[1]}$ (`comp5` vs `comp5`). -/
  a0Col : Fin Nx → EdgeMat arr comp5 comp5
  /-- First columns of off-diagonal blocks $A_i^{[1]}$ for row offset `i ≥ 1`. -/
  aPosCol : Fin (Ny - 1) → Fin Nx → EdgeMat arr comp5 comp5
  /-- First rows of off-diagonal blocks $A_i^{[1]}$ for row offset `i ≥ 1`. -/
  aPosRow : Fin (Ny - 1) → Fin (Nx - 1) → EdgeMat arr comp5 comp5
  /-- First columns of left-margin interaction block $B_1$ (`comp2` vs `comp5`). -/
  b1Col : Fin Ny → Fin Nx → EdgeMat arr comp2 comp5
  /-- First rows of left-margin interaction block $B_1$ (`comp2` vs `comp5`). -/
  b1Row : Fin (Ny - 1) → Fin Nx → EdgeMat arr comp2 comp5
  /-- First columns of right-margin interaction block $B_2$ (`comp8` vs `comp5`). -/
  b2Col : Fin Ny → Fin Nx → EdgeMat arr comp8 comp5
  /-- First rows of right-margin interaction block $B_2$ (`comp8` vs `comp5`). -/
  b2Row : Fin (Ny - 1) → Fin Nx → EdgeMat arr comp8 comp5
  /-- First columns of top-margin panels $B_j^{[1]}(3)$ (`comp6` vs `comp5`). -/
  b3Col : Fin Ny → Fin Nx → EdgeMat arr comp6 comp5
  /-- First rows of top-margin panels $B_j^{[1]}(3)$ (`comp6` vs `comp5`). -/
  b3Row : Fin Ny → Fin (Nx - 1) → EdgeMat arr comp6 comp5
  /-- First columns of bottom-margin panels $B_j^{[1]}(4)$ (`comp4` vs `comp5`). -/
  b4Col : Fin Ny → Fin Nx → EdgeMat arr comp4 comp5
  /-- First rows of bottom-margin panels $B_j^{[1]}(4)$ (`comp4` vs `comp5`). -/
  b4Row : Fin Ny → Fin (Nx - 1) → EdgeMat arr comp4 comp5
  /-- Top-left corner to interior element submatrices $B_5$ (`comp3` vs `comp5`). -/
  b5 : Fin Ny → Fin Nx → EdgeMat arr comp3 comp5
  /-- Top-right corner to interior element submatrices $B_6$ (`comp9` vs `comp5`). -/
  b6 : Fin Ny → Fin Nx → EdgeMat arr comp9 comp5
  /-- Bottom-left corner to interior element submatrices $B_7$ (`comp1` vs `comp5`). -/
  b7 : Fin Ny → Fin Nx → EdgeMat arr comp1 comp5
  /-- Bottom-right corner to interior element submatrices $B_8$ (`comp7` vs `comp5`). -/
  b8 : Fin Ny → Fin Nx → EdgeMat arr comp7 comp5
  /-- First column of left-margin self block $C_{11}$ (`comp2` vs `comp2`). -/
  c11Col : Fin Ny → EdgeMat arr comp2 comp2
  /-- First column of right-to-left margin block $C_{21}$ (`comp8` vs `comp2`). -/
  c21Col : Fin Ny → EdgeMat arr comp8 comp2
  /-- First row of right-to-left margin block $C_{21}$ (`comp8` vs `comp2`). -/
  c21Row : Fin (Ny - 1) → EdgeMat arr comp8 comp2
  /-- First column of right-margin self block $C_{22}$ (`comp8` vs `comp8`). -/
  c22Col : Fin Ny → EdgeMat arr comp8 comp8
  /-- Full submatrix array for top-to-left margin block $C_{31}$ (`comp6` vs `comp2`). -/
  c31 : Fin Nx → Fin Ny → EdgeMat arr comp6 comp2
  /-- Full submatrix array for top-to-right margin block $C_{32}$ (`comp6` vs `comp8`). -/
  c32 : Fin Nx → Fin Ny → EdgeMat arr comp6 comp8
  /-- Full submatrix array for bottom-to-left margin block $C_{41}$ (`comp4` vs `comp2`). -/
  c41 : Fin Nx → Fin Ny → EdgeMat arr comp4 comp2
  /-- Full submatrix array for bottom-to-right margin block $C_{42}$ (`comp4` vs `comp8`). -/
  c42 : Fin Nx → Fin Ny → EdgeMat arr comp4 comp8
  /-- First column of top-margin self block $C_{33}$ (`comp6` vs `comp6`). -/
  c33Col : Fin Nx → EdgeMat arr comp6 comp6
  /-- First column of bottom-to-top margin block $C_{43}$ (`comp4` vs `comp6`). -/
  c43Col : Fin Nx → EdgeMat arr comp4 comp6
  /-- First row of bottom-to-top margin block $C_{43}$ (`comp4` vs `comp6`). -/
  c43Row : Fin (Nx - 1) → EdgeMat arr comp4 comp6
  /-- First column of bottom-margin self block $C_{44}$ (`comp4` vs `comp4`). -/
  c44Col : Fin Nx → EdgeMat arr comp4 comp4
  /-- Corner-to-left margin blocks $C_{51}$ for corner index `k : Fin 4`. -/
  c51 : ∀ k : Fin 4, Fin Ny → EdgeMat arr (cornerComp k) comp2
  /-- Corner-to-right margin blocks $C_{52}$ for corner index `k : Fin 4`. -/
  c52 : ∀ k : Fin 4, Fin Ny → EdgeMat arr (cornerComp k) comp8
  /-- Corner-to-top margin blocks $C_{53}$ for corner index `k : Fin 4`. -/
  c53 : ∀ k : Fin 4, Fin Nx → EdgeMat arr (cornerComp k) comp6
  /-- Corner-to-bottom margin blocks $C_{54}$ for corner index `k : Fin 4`. -/
  c54 : ∀ k : Fin 4, Fin Nx → EdgeMat arr (cornerComp k) comp4
  /-- Corner self-interaction submatrix $(0, 0)$ in $C_{55}$ (`comp3` vs `comp3`). -/
  c55Entry00 : EdgeMat arr comp3 comp3
  /-- Corner interaction submatrix $(1, 0)$ in $C_{55}$ (`comp9` vs `comp3`). -/
  c55Entry10 : EdgeMat arr comp9 comp3
  /-- Corner self-interaction submatrix $(1, 1)$ in $C_{55}$ (`comp9` vs `comp9`). -/
  c55Entry11 : EdgeMat arr comp9 comp9
  /-- Corner interaction submatrix $(2, 0)$ in $C_{55}$ (`comp1` vs `comp3`). -/
  c55Entry20 : EdgeMat arr comp1 comp3
  /-- Corner interaction submatrix $(2, 1)$ in $C_{55}$ (`comp1` vs `comp9`). -/
  c55Entry21 : EdgeMat arr comp1 comp9
  /-- Corner self-interaction submatrix $(2, 2)$ in $C_{55}$ (`comp1` vs `comp1`). -/
  c55Entry22 : EdgeMat arr comp1 comp1
  /-- Corner interaction submatrix $(3, 0)$ in $C_{55}$ (`comp7` vs `comp3`). -/
  c55Entry30 : EdgeMat arr comp7 comp3
  /-- Corner interaction submatrix $(3, 1)$ in $C_{55}$ (`comp7` vs `comp9`). -/
  c55Entry31 : EdgeMat arr comp7 comp9
  /-- Corner interaction submatrix $(3, 2)$ in $C_{55}$ (`comp7` vs `comp1`). -/
  c55Entry32 : EdgeMat arr comp7 comp1
  /-- Corner self-interaction submatrix $(3, 3)$ in $C_{55}$ (`comp7` vs `comp7`). -/
  c55Entry33 : EdgeMat arr comp7 comp7

/-- Assemble the compressed sparse ADM dictionary from a `NineComponentArrayMesh`. -/
@[expose]
noncomputable def SparseADMStorage.ofMesh (arr : NineComponentArrayMesh) (k η : ℝ)
    (Nx Ny : ℕ) : SparseADMStorage arr Nx Ny where
  a0Col c := arr.submatrixA0 k η Nx Ny 0 (c.val : ℤ)
  aPosCol r c := arr.submatrixA0 k η Nx Ny (r.val + 1) (c.val : ℤ)
  aPosRow r c := arr.submatrixA0 k η Nx Ny (r.val + 1) (-((c.val + 1 : ℕ) : ℤ))
  b1Col r c := Matrix.of fun a b ↦ arr.submatrixB12Zero k η Nx Ny 0 (r.val : ℤ) a (c, b)
  b1Row r c := Matrix.of fun a b ↦
    arr.submatrixB12Zero k η Nx Ny 0 (-((r.val + 1 : ℕ) : ℤ)) a (c, b)
  b2Col r c := Matrix.of fun a b ↦ arr.submatrixB12Zero k η Nx Ny 1 (r.val : ℤ) a (c, b)
  b2Row r c := Matrix.of fun a b ↦
    arr.submatrixB12Zero k η Nx Ny 1 (-((r.val + 1 : ℕ) : ℤ)) a (c, b)
  b3Col j c := arr.submatrixB34Zero k η Nx Ny 0 j.val (c.val : ℤ)
  b3Row j c := arr.submatrixB34Zero k η Nx Ny 0 j.val (-((c.val + 1 : ℕ) : ℤ))
  b4Col j c := arr.submatrixB34Zero k η Nx Ny 1 j.val (c.val : ℤ)
  b4Row j c := arr.submatrixB34Zero k η Nx Ny 1 j.val (-((c.val + 1 : ℕ) : ℤ))
  b5 j c := arr.partSubmatrix k η .topLeft (.elem j c)
  b6 j c := arr.partSubmatrix k η .topRight (.elem j c)
  b7 j c := arr.partSubmatrix k η .bottomLeft (.elem j c)
  b8 j c := arr.partSubmatrix k η .bottomRight (.elem j c)
  c11Col r := arr.submatrixC123Zero k η Nx Ny 0 0 (r.val : ℤ)
  c21Col r := arr.submatrixC123Zero k η Nx Ny 1 0 (r.val : ℤ)
  c21Row r := arr.submatrixC123Zero k η Nx Ny 1 0 (-((r.val + 1 : ℕ) : ℤ))
  c22Col r := arr.submatrixC123Zero k η Nx Ny 1 1 (r.val : ℤ)
  c31 c r := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 2 0 (c, a) (r, b)
  c32 c r := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 2 1 (c, a) (r, b)
  c41 c r := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 3 0 (c, a) (r, b)
  c42 c r := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 3 1 (c, a) (r, b)
  c33Col c := arr.submatrixC456Zero k η Nx Ny 0 0 (c.val : ℤ)
  c43Col c := arr.submatrixC456Zero k η Nx Ny 1 0 (c.val : ℤ)
  c43Row c := arr.submatrixC456Zero k η Nx Ny 1 0 (-((c.val + 1 : ℕ) : ℤ))
  c44Col c := arr.submatrixC456Zero k η Nx Ny 1 1 (c.val : ℤ)
  c51 j r := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 0 ⟨j, a⟩ (r, b)
  c52 j r := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 1 ⟨j, a⟩ (r, b)
  c53 j c := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 2 ⟨j, a⟩ (c, b)
  c54 j c := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 3 ⟨j, a⟩ (c, b)
  c55Entry00 := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 4 ⟨0, a⟩ ⟨0, b⟩
  c55Entry10 := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 4 ⟨1, a⟩ ⟨0, b⟩
  c55Entry11 := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 4 ⟨1, a⟩ ⟨1, b⟩
  c55Entry20 := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 4 ⟨2, a⟩ ⟨0, b⟩
  c55Entry21 := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 4 ⟨2, a⟩ ⟨1, b⟩
  c55Entry22 := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 4 ⟨2, a⟩ ⟨2, b⟩
  c55Entry30 := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 4 ⟨3, a⟩ ⟨0, b⟩
  c55Entry31 := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 4 ⟨3, a⟩ ⟨1, b⟩
  c55Entry32 := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 4 ⟨3, a⟩ ⟨2, b⟩
  c55Entry33 := Matrix.of fun a b ↦ arr.blockC k η Nx Ny 4 4 ⟨3, a⟩ ⟨3, b⟩

/-- Exact total number of scalar complex entries stored in `SparseADMStorage`. -/
@[expose]
def SparseADMStorage.entryCount {arr : NineComponentArrayMesh} {Nx Ny : ℕ}
    (_ : SparseADMStorage arr Nx Ny) : ℕ :=
  let e := arr.numEdges
  (Nx + (Ny - 1) * Nx + (Ny - 1) * (Nx - 1)) * (e comp5 * e comp5) +
    (Ny * Nx + (Ny - 1) * Nx) * (e comp2 * e comp5 + e comp8 * e comp5) +
    (Ny * Nx + Ny * (Nx - 1)) * (e comp6 * e comp5 + e comp4 * e comp5) +
    Ny * Nx * (e comp3 * e comp5 + e comp9 * e comp5 + e comp1 * e comp5 + e comp7 * e comp5) +
    (Ny * (e comp2 * e comp2) + (Ny + (Ny - 1)) * (e comp8 * e comp2) +
     Ny * (e comp8 * e comp8) +
     Nx * Ny * (e comp6 * e comp2 + e comp6 * e comp8 + e comp4 * e comp2 + e comp4 * e comp8) +
     Nx * (e comp6 * e comp6) + (Nx + (Nx - 1)) * (e comp4 * e comp6) +
     Nx * (e comp4 * e comp4) +
     Ny * (e comp3 * e comp2 + e comp9 * e comp2 + e comp1 * e comp2 + e comp7 * e comp2) +
     Ny * (e comp3 * e comp8 + e comp9 * e comp8 + e comp1 * e comp8 + e comp7 * e comp8) +
     Nx * (e comp3 * e comp6 + e comp9 * e comp6 + e comp1 * e comp6 + e comp7 * e comp6) +
     Nx * (e comp3 * e comp4 + e comp9 * e comp4 + e comp1 * e comp4 + e comp7 * e comp4) +
     (e comp3 * e comp3 + e comp9 * e comp3 + e comp9 * e comp9 +
      e comp1 * e comp3 + e comp1 * e comp9 + e comp1 * e comp1 +
      e comp7 * e comp3 + e comp7 * e comp9 + e comp7 * e comp1 + e comp7 * e comp7))

/-- **Exact Memory Scaling Match**: for any `1 ≤ Nx` and `1 ≤ Ny`, the scalar entry count of
`SparseADMStorage` equals `memTotal Nx Ny arr.numEdges`. -/
theorem sparseADMStorage_entryCount_eq_memTotal (arr : NineComponentArrayMesh) (Nx Ny : ℕ)
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (s : SparseADMStorage arr Nx Ny) :
    s.entryCount = memTotal Nx Ny arr.numEdges := by
  cases s
  rw [memTotal_def, memA_eq_prod_add Nx Ny (arr.numEdges comp5) hNx hNy,
    memB_eq_sum_blocks Nx Ny arr.numEdges hNx hNy, memC_eq_sum_blocks Nx Ny arr.numEdges,
    SparseADMStorage.entryCount]
  simp only [memB1_def, memB2_def, memB3_def, memB4_def,
    memB5_def, memB6_def, memB7_def, memB8_def, memC11_def, memC21_def, memC22_def,
    memC31_def, memC32_def, memC41_def, memC42_def, memC33_def, memC43_def, memC44_def,
    memC51_def, memC52_def, memC53_def, memC54_def, memC55Lower_eq_sum]
  have hNx2 : 1 ≤ 2 * Nx := by omega
  have hNy2 : 1 ≤ 2 * Ny := by omega
  zify [hNx, hNy, hNx2, hNy2]
  ring

/-- Toeplitz block lookup from first column `col` and first row `row`. -/
@[expose]
def toeplitzLookup {n m₁ m₂ : ℕ} (col : Fin n → Matrix (Fin m₁) (Fin m₂) ℂ)
    (row : Fin (n - 1) → Matrix (Fin m₁) (Fin m₂) ℂ) (i j : Fin n) :
    Matrix (Fin m₁) (Fin m₂) ℂ :=
  if h : (j : ℕ) ≤ i then col ⟨i.val - j.val, by omega⟩
  else row ⟨j.val - i.val - 1, by omega⟩

/-- Symmetric diagonal Toeplitz block lookup from first column `col`. -/
@[expose]
def symmToeplitzLookup {n m : ℕ} (col : Fin n → Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin n) : Matrix (Fin m) (Fin m) ℂ :=
  if h : (j : ℕ) ≤ i then col ⟨i.val - j.val, by omega⟩
  else (col ⟨j.val - i.val, by omega⟩)ᵀ

/-- Corner-to-corner block lookup in $C_{55}$ for corner indices `k₁, k₂ : Fin 4`. -/
@[expose]
def SparseADMStorage.c55Block {arr : NineComponentArrayMesh} {Nx Ny : ℕ}
    (s : SparseADMStorage arr Nx Ny) :
    ∀ k₁ k₂ : Fin 4, EdgeMat arr (cornerComp k₁) (cornerComp k₂)
  | ⟨0, _⟩, ⟨0, _⟩ => s.c55Entry00
  | ⟨1, _⟩, ⟨0, _⟩ => s.c55Entry10
  | ⟨1, _⟩, ⟨1, _⟩ => s.c55Entry11
  | ⟨2, _⟩, ⟨0, _⟩ => s.c55Entry20
  | ⟨2, _⟩, ⟨1, _⟩ => s.c55Entry21
  | ⟨2, _⟩, ⟨2, _⟩ => s.c55Entry22
  | ⟨3, _⟩, ⟨0, _⟩ => s.c55Entry30
  | ⟨3, _⟩, ⟨1, _⟩ => s.c55Entry31
  | ⟨3, _⟩, ⟨2, _⟩ => s.c55Entry32
  | ⟨3, _⟩, ⟨3, _⟩ => s.c55Entry33
  | ⟨0, _⟩, ⟨1, _⟩ => s.c55Entry10ᵀ
  | ⟨0, _⟩, ⟨2, _⟩ => s.c55Entry20ᵀ
  | ⟨0, _⟩, ⟨3, _⟩ => s.c55Entry30ᵀ
  | ⟨1, _⟩, ⟨2, _⟩ => s.c55Entry21ᵀ
  | ⟨1, _⟩, ⟨3, _⟩ => s.c55Entry31ᵀ
  | ⟨2, _⟩, ⟨3, _⟩ => s.c55Entry32ᵀ

/-- Reconstruct interior matrix $A$ from `SparseADMStorage`. -/
@[expose]
def SparseADMStorage.reconstructA {arr : NineComponentArrayMesh} {Nx Ny : ℕ}
    (s : SparseADMStorage arr Nx Ny) :
    Matrix (ElemEdgeIdx arr Nx Ny) (ElemEdgeIdx arr Nx Ny) ℂ :=
  Matrix.of fun ⟨r₁, c₁, a⟩ ⟨r₂, c₂, b⟩ ↦
    if hr : (r₂ : ℕ) ≤ r₁ then
      if hr0 : (r₁ : ℕ) = r₂ then
        symmToeplitzLookup s.a0Col c₁ c₂ a b
      else
        toeplitzLookup (s.aPosCol ⟨r₁.val - r₂.val - 1, by omega⟩)
          (s.aPosRow ⟨r₁.val - r₂.val - 1, by omega⟩) c₁ c₂ a b
    else
      (toeplitzLookup (s.aPosCol ⟨r₂.val - r₁.val - 1, by omega⟩)
        (s.aPosRow ⟨r₂.val - r₁.val - 1, by omega⟩) c₂ c₁)ᵀ a b

/-- Reconstruct margin-to-element matrix $B$ from `SparseADMStorage`. -/
@[expose]
def SparseADMStorage.reconstructB {arr : NineComponentArrayMesh} {Nx Ny : ℕ}
    (s : SparseADMStorage arr Nx Ny) :
    Matrix (MarginEdgeIdx arr Nx Ny) (ElemEdgeIdx arr Nx Ny) ℂ :=
  Matrix.of fun x ⟨r₂, c₂, b⟩ ↦
    match x with
    | ⟨.inl r₁, a⟩ => toeplitzLookup (fun r ↦ s.b1Col r c₂) (fun r ↦ s.b1Row r c₂) r₁ r₂ a b
    | ⟨.inr (.inl r₁), a⟩ =>
        toeplitzLookup (fun r ↦ s.b2Col r c₂) (fun r ↦ s.b2Row r c₂) r₁ r₂ a b
    | ⟨.inr (.inr (.inl c₁)), a⟩ => toeplitzLookup (s.b3Col r₂) (s.b3Row r₂) c₁ c₂ a b
    | ⟨.inr (.inr (.inr (.inl c₁))), a⟩ => toeplitzLookup (s.b4Col r₂) (s.b4Row r₂) c₁ c₂ a b
    | ⟨.inr (.inr (.inr (.inr ⟨0, _⟩))), a⟩ => s.b5 r₂ c₂ a b
    | ⟨.inr (.inr (.inr (.inr ⟨1, _⟩))), a⟩ => s.b6 r₂ c₂ a b
    | ⟨.inr (.inr (.inr (.inr ⟨2, _⟩))), a⟩ => s.b7 r₂ c₂ a b
    | ⟨.inr (.inr (.inr (.inr ⟨3, _⟩))), a⟩ => s.b8 r₂ c₂ a b

/-- Reconstruct lower-triangular margin-group blocks $C_{ij}$ (`j ≤ i`) from `SparseADMStorage`. -/
@[expose]
def SparseADMStorage.reconstructCLower {arr : NineComponentArrayMesh} {Nx Ny : ℕ}
    (s : SparseADMStorage arr Nx Ny) :
    ∀ i j : Fin 5, Matrix (MarginGroupIdx arr Nx Ny i) (MarginGroupIdx arr Nx Ny j) ℂ
  | ⟨0, _⟩, ⟨0, _⟩ => Matrix.of fun x y ↦ symmToeplitzLookup s.c11Col x.1 y.1 x.2 y.2
  | ⟨1, _⟩, ⟨0, _⟩ => Matrix.of fun x y ↦ toeplitzLookup s.c21Col s.c21Row x.1 y.1 x.2 y.2
  | ⟨1, _⟩, ⟨1, _⟩ => Matrix.of fun x y ↦ symmToeplitzLookup s.c22Col x.1 y.1 x.2 y.2
  | ⟨2, _⟩, ⟨0, _⟩ => Matrix.of fun x y ↦ s.c31 x.1 y.1 x.2 y.2
  | ⟨2, _⟩, ⟨1, _⟩ => Matrix.of fun x y ↦ s.c32 x.1 y.1 x.2 y.2
  | ⟨2, _⟩, ⟨2, _⟩ => Matrix.of fun x y ↦ symmToeplitzLookup s.c33Col x.1 y.1 x.2 y.2
  | ⟨3, _⟩, ⟨0, _⟩ => Matrix.of fun x y ↦ s.c41 x.1 y.1 x.2 y.2
  | ⟨3, _⟩, ⟨1, _⟩ => Matrix.of fun x y ↦ s.c42 x.1 y.1 x.2 y.2
  | ⟨3, _⟩, ⟨2, _⟩ => Matrix.of fun x y ↦ toeplitzLookup s.c43Col s.c43Row x.1 y.1 x.2 y.2
  | ⟨3, _⟩, ⟨3, _⟩ => Matrix.of fun x y ↦ symmToeplitzLookup s.c44Col x.1 y.1 x.2 y.2
  | ⟨4, _⟩, ⟨0, _⟩ => Matrix.of fun x y ↦ s.c51 x.1 y.1 x.2 y.2
  | ⟨4, _⟩, ⟨1, _⟩ => Matrix.of fun x y ↦ s.c52 x.1 y.1 x.2 y.2
  | ⟨4, _⟩, ⟨2, _⟩ => Matrix.of fun x y ↦ s.c53 x.1 y.1 x.2 y.2
  | ⟨4, _⟩, ⟨3, _⟩ => Matrix.of fun x y ↦ s.c54 x.1 y.1 x.2 y.2
  | ⟨4, _⟩, ⟨4, _⟩ => Matrix.of fun x y ↦ s.c55Block x.1 y.1 x.2 y.2
  | _, _ => 0

/-- Reconstruct margin-group submatrix $C_{ij}$ from `SparseADMStorage`. -/
@[expose]
def SparseADMStorage.reconstructCGroup {arr : NineComponentArrayMesh} {Nx Ny : ℕ}
    (s : SparseADMStorage arr Nx Ny) (i j : Fin 5) :
    Matrix (MarginGroupIdx arr Nx Ny i) (MarginGroupIdx arr Nx Ny j) ℂ :=
  if _ : j.val ≤ i.val then s.reconstructCLower i j else (s.reconstructCLower j i)ᵀ

/-- Reconstruct full margin-to-margin matrix $C$ from `SparseADMStorage`. -/
@[expose]
def SparseADMStorage.reconstructCMatrix {arr : NineComponentArrayMesh} {Nx Ny : ℕ}
    (s : SparseADMStorage arr Nx Ny) :
    Matrix (MarginEdgeIdx arr Nx Ny) (MarginEdgeIdx arr Nx Ny) ℂ :=
  Matrix.reindex (marginEdgeGroupEquiv arr Nx Ny).symm (marginEdgeGroupEquiv arr Nx Ny).symm
    (Matrix.of fun p q ↦ s.reconstructCGroup p.1 q.1 p.2 q.2)

/-- Reconstruct the full global MoM impedance matrix $Z^{\mathrm{part}}$ from `SparseADMStorage`. -/
@[expose]
def SparseADMStorage.reconstructZPart {arr : NineComponentArrayMesh} {Nx Ny : ℕ}
    (s : SparseADMStorage arr Nx Ny) :
    Matrix (ArrayEdgeIdx arr Nx Ny) (ArrayEdgeIdx arr Nx Ny) ℂ :=
  Matrix.reindex (arrayEdgeSplitEquiv arr Nx Ny).symm (arrayEdgeSplitEquiv arr Nx Ny).symm
    (Matrix.fromBlocks s.reconstructA s.reconstructBᵀ s.reconstructB s.reconstructCMatrix)

private lemma reconstructA_eq (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    (SparseADMStorage.ofMesh arr k η Nx Ny).reconstructA = arr.blockA k η Nx Ny := by
  ext ⟨r₁, c₁, a⟩ ⟨r₂, c₂, b⟩
  change _ = arr.blockAInner k η Nx Ny r₁ r₂ (c₁, a) (c₂, b)
  simp only [SparseADMStorage.reconstructA, Matrix.of_apply]
  split_ifs with hr hr0
  · have hle := blockAInner_eq_submatrixA1_of_le (Nx := Nx) (Ny := Ny) arr k η hr
    have h0 : r₁.val - r₂.val = 0 := by omega
    rcases le_or_gt c₂.val c₁.val with hc | hc
    · rw [symmToeplitzLookup, dite_eq_left_of_eq_true (eq_true hc)]
      dsimp only [SparseADMStorage.ofMesh]
      rw [hle, h0]
      simp only [NineComponentArrayMesh.submatrixA1_apply]
      congr 1; omega
    · rw [symmToeplitzLookup, dite_eq_right_of_eq_false (eq_false (by omega)),
        Matrix.transpose_apply]
      dsimp only [SparseADMStorage.ofMesh]
      have hle' := blockAInner_eq_submatrixA1_of_le (Nx := Nx) (Ny := Ny) arr k η
        (le_of_eq hr0)
      have h0' : r₂.val - r₁.val = 0 := by omega
      have hsub : arr.submatrixA0 k η Nx Ny 0 (c₂.val - c₁.val : ℕ) b a =
          arr.blockAInner k η Nx Ny r₂ r₁ (c₂, b) (c₁, a) := by
        rw [hle', h0', NineComponentArrayMesh.submatrixA1_apply]
        congr 1; omega
      rw [hsub]
      exact efieImpedance_symm k η _ _
  · have hle := blockAInner_eq_submatrixA1_of_le (Nx := Nx) (Ny := Ny) arr k η hr
    have hr1 : r₁.val - r₂.val - 1 + 1 = r₁.val - r₂.val := by omega
    rcases le_or_gt c₂.val c₁.val with hc | hc
    · rw [toeplitzLookup, dite_eq_left_of_eq_true (eq_true hc)]
      dsimp only [SparseADMStorage.ofMesh]
      rw [hle, hr1, NineComponentArrayMesh.submatrixA1_apply]
      congr 1; omega
    · rw [toeplitzLookup, dite_eq_right_of_eq_false (eq_false (by omega))]
      dsimp only [SparseADMStorage.ofMesh]
      rw [hle, hr1, NineComponentArrayMesh.submatrixA1_apply]
      congr 1; omega
  · have hle := blockAInner_eq_submatrixA1_of_le (Nx := Nx) (Ny := Ny) arr k η
      (le_of_lt (not_le.mp hr))
    have hr1 : r₂.val - r₁.val - 1 + 1 = r₂.val - r₁.val := by omega
    have hsym : arr.blockAInner k η Nx Ny r₂ r₁ (c₂, b) (c₁, a) =
        arr.blockAInner k η Nx Ny r₁ r₂ (c₁, a) (c₂, b) :=
      efieImpedance_symm k η _ _
    rw [← hsym, Matrix.transpose_apply]
    rcases le_or_gt c₁.val c₂.val with hc | hc
    · rw [toeplitzLookup, dite_eq_left_of_eq_true (eq_true hc)]
      dsimp only [SparseADMStorage.ofMesh]
      rw [hle, hr1, NineComponentArrayMesh.submatrixA1_apply]
      congr 1; omega
    · rw [toeplitzLookup, dite_eq_right_of_eq_false (eq_false (by omega))]
      dsimp only [SparseADMStorage.ofMesh]
      rw [hle, hr1, NineComponentArrayMesh.submatrixA1_apply]
      congr 1; omega

private lemma reconstructB_eq (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    (SparseADMStorage.ofMesh arr k η Nx Ny).reconstructB = arr.blockB k η Nx Ny := by
  ext x ⟨r₂, c₂, b⟩
  rcases x with ⟨r₁ | r₁ | c₁ | c₁ | ⟨k₁, hk₁⟩, a⟩
  · change Fin (arr.numEdges comp2) at a
    change toeplitzLookup (fun r ↦ (SparseADMStorage.ofMesh arr k η Nx Ny).b1Col r c₂)
        (fun r ↦ (SparseADMStorage.ofMesh arr k η Nx Ny).b1Row r c₂) r₁ r₂ a b =
      arr.blockB1 k η Nx Ny (r₁, a) (r₂, (c₂, b))
    rw [blockB1_eq_submatrixB12_0]
    rcases le_or_gt r₂.val r₁.val with hr | hr
    · rw [toeplitzLookup, dite_eq_left_of_eq_true (eq_true hr)]
      dsimp only [SparseADMStorage.ofMesh, Matrix.of_apply]; congr 2; omega
    · rw [toeplitzLookup, dite_eq_right_of_eq_false (eq_false (by omega))]
      dsimp only [SparseADMStorage.ofMesh, Matrix.of_apply]; congr 2; omega
  · change Fin (arr.numEdges comp8) at a
    change toeplitzLookup (fun r ↦ (SparseADMStorage.ofMesh arr k η Nx Ny).b2Col r c₂)
        (fun r ↦ (SparseADMStorage.ofMesh arr k η Nx Ny).b2Row r c₂) r₁ r₂ a b =
      arr.blockB2 k η Nx Ny (r₁, a) (r₂, (c₂, b))
    rw [blockB2_eq_submatrixB12_0]
    rcases le_or_gt r₂.val r₁.val with hr | hr
    · rw [toeplitzLookup, dite_eq_left_of_eq_true (eq_true hr)]
      dsimp only [SparseADMStorage.ofMesh, Matrix.of_apply]; congr 2; omega
    · rw [toeplitzLookup, dite_eq_right_of_eq_false (eq_false (by omega))]
      dsimp only [SparseADMStorage.ofMesh, Matrix.of_apply]; congr 2; omega
  · change Fin (arr.numEdges comp6) at a
    change toeplitzLookup ((SparseADMStorage.ofMesh arr k η Nx Ny).b3Col r₂)
        ((SparseADMStorage.ofMesh arr k η Nx Ny).b3Row r₂) c₁ c₂ a b =
      arr.blockB3Panel k η Nx Ny r₂ (c₁, a) (c₂, b)
    rw [blockB3Panel_eq_submatrixB34_0]
    rcases le_or_gt c₂.val c₁.val with hc | hc
    · rw [toeplitzLookup, dite_eq_left_of_eq_true (eq_true hc)]
      dsimp only [SparseADMStorage.ofMesh]; congr 1; omega
    · rw [toeplitzLookup, dite_eq_right_of_eq_false (eq_false (by omega))]
      dsimp only [SparseADMStorage.ofMesh]; congr 1; omega
  · change Fin (arr.numEdges comp4) at a
    change toeplitzLookup ((SparseADMStorage.ofMesh arr k η Nx Ny).b4Col r₂)
        ((SparseADMStorage.ofMesh arr k η Nx Ny).b4Row r₂) c₁ c₂ a b =
      arr.blockB4Panel k η Nx Ny r₂ (c₁, a) (c₂, b)
    rw [blockB4Panel_eq_submatrixB34_0]
    rcases le_or_gt c₂.val c₁.val with hc | hc
    · rw [toeplitzLookup, dite_eq_left_of_eq_true (eq_true hc)]
      dsimp only [SparseADMStorage.ofMesh]; congr 1; omega
    · rw [toeplitzLookup, dite_eq_right_of_eq_false (eq_false (by omega))]
      dsimp only [SparseADMStorage.ofMesh]; congr 1; omega
  · interval_cases k₁ <;> rfl

private lemma reconstructCLower_eq (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    {i j : Fin 5} (hij : j.val ≤ i.val) :
    (SparseADMStorage.ofMesh arr k η Nx Ny).reconstructCLower i j =
      arr.blockC k η Nx Ny i j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  dsimp only at hij
  (interval_cases i <;> interval_cases j)
  all_goals try omega
  · change (SparseADMStorage.ofMesh arr k η Nx Ny).reconstructCLower 0 0 =
      arr.blockC k η Nx Ny 0 0
    ext ⟨r₁, a⟩ ⟨r₂, b⟩
    change symmToeplitzLookup (SparseADMStorage.ofMesh arr k η Nx Ny).c11Col r₁ r₂ a b =
      arr.blockC k η Nx Ny 0 0 (r₁, a) (r₂, b)
    rcases le_or_gt r₂.val r₁.val with hr | hr
    · rw [symmToeplitzLookup, dite_eq_left_of_eq_true (eq_true hr)]
      dsimp only [SparseADMStorage.ofMesh]
      have hsub : ((r₁.val - r₂.val : ℕ) : ℤ) = (r₁ : ℤ) - (r₂ : ℤ) := by omega
      rw [hsub]
      exact (blockC123_eq_submatrixC123_0 arr k η 0 0 r₁ r₂ a b).symm
    · rw [symmToeplitzLookup, dite_eq_right_of_eq_false (eq_false (by omega)),
        Matrix.transpose_apply]
      dsimp only [SparseADMStorage.ofMesh]
      have hsub : ((r₂.val - r₁.val : ℕ) : ℤ) = (r₂ : ℤ) - (r₁ : ℤ) := by omega
      rw [hsub, ← blockC123_eq_submatrixC123_0 arr k η 0 0 r₂ r₁ b a]
      exact efieImpedance_symm k η _ _
  · change (SparseADMStorage.ofMesh arr k η Nx Ny).reconstructCLower 1 0 =
      arr.blockC k η Nx Ny 1 0
    ext ⟨r₁, a⟩ ⟨r₂, b⟩
    change toeplitzLookup (SparseADMStorage.ofMesh arr k η Nx Ny).c21Col
        (SparseADMStorage.ofMesh arr k η Nx Ny).c21Row r₁ r₂ a b =
      arr.blockC k η Nx Ny 1 0 (r₁, a) (r₂, b)
    rcases le_or_gt r₂.val r₁.val with hr | hr
    · rw [toeplitzLookup, dite_eq_left_of_eq_true (eq_true hr)]
      dsimp only [SparseADMStorage.ofMesh]
      have hsub : ((r₁.val - r₂.val : ℕ) : ℤ) = (r₁ : ℤ) - (r₂ : ℤ) := by omega
      rw [hsub]
      exact (blockC123_eq_submatrixC123_0 arr k η 1 0 r₁ r₂ a b).symm
    · rw [toeplitzLookup, dite_eq_right_of_eq_false (eq_false (by omega))]
      dsimp only [SparseADMStorage.ofMesh]
      have hsub : -(((r₂.val - r₁.val - 1 + 1 : ℕ) : ℤ)) = (r₁ : ℤ) - (r₂ : ℤ) := by omega
      rw [hsub]
      exact (blockC123_eq_submatrixC123_0 arr k η 1 0 r₁ r₂ a b).symm
  · change (SparseADMStorage.ofMesh arr k η Nx Ny).reconstructCLower 1 1 =
      arr.blockC k η Nx Ny 1 1
    ext ⟨r₁, a⟩ ⟨r₂, b⟩
    change symmToeplitzLookup (SparseADMStorage.ofMesh arr k η Nx Ny).c22Col r₁ r₂ a b =
      arr.blockC k η Nx Ny 1 1 (r₁, a) (r₂, b)
    rcases le_or_gt r₂.val r₁.val with hr | hr
    · rw [symmToeplitzLookup, dite_eq_left_of_eq_true (eq_true hr)]
      dsimp only [SparseADMStorage.ofMesh]
      have hsub : ((r₁.val - r₂.val : ℕ) : ℤ) = (r₁ : ℤ) - (r₂ : ℤ) := by omega
      rw [hsub]
      exact (blockC123_eq_submatrixC123_0 arr k η 1 1 r₁ r₂ a b).symm
    · rw [symmToeplitzLookup, dite_eq_right_of_eq_false (eq_false (by omega)),
        Matrix.transpose_apply]
      dsimp only [SparseADMStorage.ofMesh]
      have hsub : ((r₂.val - r₁.val : ℕ) : ℤ) = (r₂ : ℤ) - (r₁ : ℤ) := by omega
      rw [hsub, ← blockC123_eq_submatrixC123_0 arr k η 1 1 r₂ r₁ b a]
      exact efieImpedance_symm k η _ _
  · rfl
  · rfl
  · change (SparseADMStorage.ofMesh arr k η Nx Ny).reconstructCLower 2 2 =
      arr.blockC k η Nx Ny 2 2
    ext ⟨c₁, a⟩ ⟨c₂, b⟩
    change symmToeplitzLookup (SparseADMStorage.ofMesh arr k η Nx Ny).c33Col c₁ c₂ a b =
      arr.blockC k η Nx Ny 2 2 (c₁, a) (c₂, b)
    rcases le_or_gt c₂.val c₁.val with hc | hc
    · rw [symmToeplitzLookup, dite_eq_left_of_eq_true (eq_true hc)]
      dsimp only [SparseADMStorage.ofMesh]
      have hsub : ((c₁.val - c₂.val : ℕ) : ℤ) = (c₁ : ℤ) - (c₂ : ℤ) := by omega
      rw [hsub]
      exact (blockC456_eq_submatrixC456_0 arr k η 0 0 c₁ c₂ a b).symm
    · rw [symmToeplitzLookup, dite_eq_right_of_eq_false (eq_false (by omega)),
        Matrix.transpose_apply]
      dsimp only [SparseADMStorage.ofMesh]
      have hsub : ((c₂.val - c₁.val : ℕ) : ℤ) = (c₂ : ℤ) - (c₁ : ℤ) := by omega
      rw [hsub, ← blockC456_eq_submatrixC456_0 arr k η 0 0 c₂ c₁ b a]
      exact efieImpedance_symm k η _ _
  · rfl
  · rfl
  · change (SparseADMStorage.ofMesh arr k η Nx Ny).reconstructCLower 3 2 =
      arr.blockC k η Nx Ny 3 2
    ext ⟨c₁, a⟩ ⟨c₂, b⟩
    change toeplitzLookup (SparseADMStorage.ofMesh arr k η Nx Ny).c43Col
        (SparseADMStorage.ofMesh arr k η Nx Ny).c43Row c₁ c₂ a b =
      arr.blockC k η Nx Ny 3 2 (c₁, a) (c₂, b)
    rcases le_or_gt c₂.val c₁.val with hc | hc
    · rw [toeplitzLookup, dite_eq_left_of_eq_true (eq_true hc)]
      dsimp only [SparseADMStorage.ofMesh]
      have hsub : ((c₁.val - c₂.val : ℕ) : ℤ) = (c₁ : ℤ) - (c₂ : ℤ) := by omega
      rw [hsub]
      exact (blockC456_eq_submatrixC456_0 arr k η 1 0 c₁ c₂ a b).symm
    · rw [toeplitzLookup, dite_eq_right_of_eq_false (eq_false (by omega))]
      dsimp only [SparseADMStorage.ofMesh]
      have hsub : -(((c₂.val - c₁.val - 1 + 1 : ℕ) : ℤ)) = (c₁ : ℤ) - (c₂ : ℤ) := by omega
      rw [hsub]
      exact (blockC456_eq_submatrixC456_0 arr k η 1 0 c₁ c₂ a b).symm
  · change (SparseADMStorage.ofMesh arr k η Nx Ny).reconstructCLower 3 3 =
      arr.blockC k η Nx Ny 3 3
    ext ⟨c₁, a⟩ ⟨c₂, b⟩
    change symmToeplitzLookup (SparseADMStorage.ofMesh arr k η Nx Ny).c44Col c₁ c₂ a b =
      arr.blockC k η Nx Ny 3 3 (c₁, a) (c₂, b)
    rcases le_or_gt c₂.val c₁.val with hc | hc
    · rw [symmToeplitzLookup, dite_eq_left_of_eq_true (eq_true hc)]
      dsimp only [SparseADMStorage.ofMesh]
      have hsub : ((c₁.val - c₂.val : ℕ) : ℤ) = (c₁ : ℤ) - (c₂ : ℤ) := by omega
      rw [hsub]
      exact (blockC456_eq_submatrixC456_0 arr k η 1 1 c₁ c₂ a b).symm
    · rw [symmToeplitzLookup, dite_eq_right_of_eq_false (eq_false (by omega)),
        Matrix.transpose_apply]
      dsimp only [SparseADMStorage.ofMesh]
      have hsub : ((c₂.val - c₁.val : ℕ) : ℤ) = (c₂ : ℤ) - (c₁ : ℤ) := by omega
      rw [hsub, ← blockC456_eq_submatrixC456_0 arr k η 1 1 c₂ c₁ b a]
      exact efieImpedance_symm k η _ _
  · rfl
  · rfl
  · rfl
  · rfl
  · change (SparseADMStorage.ofMesh arr k η Nx Ny).reconstructCLower 4 4 =
      arr.blockC k η Nx Ny 4 4
    ext ⟨⟨k₁, hk₁⟩, a⟩ ⟨⟨k₂, hk₂⟩, b⟩
    interval_cases k₁ <;> interval_cases k₂ <;> first
      | rfl
      | exact efieImpedance_symm k η _ _

/-- **Lossless Full Matrix Reconstruction**: reconstructing $Z^{\mathrm{part}}$ from
`SparseADMStorage.ofMesh arr k η Nx Ny` recovers `arr.ZPart k η Nx Ny` entry-for-entry
unconditionally. -/
theorem reconstructZPart_eq (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    (SparseADMStorage.ofMesh arr k η Nx Ny).reconstructZPart = arr.ZPart k η Nx Ny := by
  have hC : (SparseADMStorage.ofMesh arr k η Nx Ny).reconstructCMatrix =
      arr.blockCMatrix k η Nx Ny := by
    have hGrp : ∀ i j : Fin 5,
        (SparseADMStorage.ofMesh arr k η Nx Ny).reconstructCGroup i j =
          arr.blockC k η Nx Ny i j := by
      intro i j
      rw [SparseADMStorage.reconstructCGroup]
      split_ifs with hij
      · exact reconstructCLower_eq arr k η Nx Ny hij
      · rw [reconstructCLower_eq arr k η Nx Ny (by omega)]
        exact C_transpose arr k η Nx Ny i j
    apply (Matrix.reindex (marginEdgeGroupEquiv arr Nx Ny)
      (marginEdgeGroupEquiv arr Nx Ny)).injective
    ext ⟨i, x⟩ ⟨j, y⟩
    simp [SparseADMStorage.reconstructCMatrix, blockCMatrix_reindex_eq_blockC, hGrp i j]
  have hZ := ZPart_eq_fromBlocks arr k η Nx Ny
  rw [SparseADMStorage.reconstructZPart, reconstructA_eq arr k η Nx Ny,
    reconstructB_eq arr k η Nx Ny, hC, ← hZ]
  simp

theorem exists_unitBowtieRWG_bound :
    ∃ R : ℝ, ∀ x ∈ unitBowtieRWG.support, ‖x‖ ≤ R := by
  have hcomp : IsCompact unitBowtieRWG.support := by
    rw [RWGElement.support_def]
    exact (isCompact_closedInterior _).union (isCompact_closedInterior _)
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : Point3)
  exact ⟨R, fun x hx ↦ mem_closedBall_zero_iff.mp (hR hx)⟩

/-- Lattice spacing chosen strictly larger than twice the support radius of `unitBowtieRWG` so
distinct parts of `bowtieArrayMesh` have pairwise disjoint supports. -/
@[expose]
noncomputable def bowtieLatticeSpacing : ℝ :=
  2 * max (Classical.choose exists_unitBowtieRWG_bound) 0 + 1

theorem bowtieLatticeSpacing_pos : 0 < bowtieLatticeSpacing := by
  rw [bowtieLatticeSpacing]
  positivity

private lemma two_mul_norm_lt_bowtieLatticeSpacing {x : Point3} (hx : x ∈ unitBowtieRWG.support) :
    2 * ‖x‖ < bowtieLatticeSpacing := by
  have hmem := Classical.choose_spec exists_unitBowtieRWG_bound x hx
  rw [bowtieLatticeSpacing]
  have hmax := le_max_left (Classical.choose exists_unitBowtieRWG_bound) 0
  linarith

/-- Explicit planar bowtie nine-component array mesh with one `unitBowtieRWG` element per
component and spacing `bowtieLatticeSpacing`, giving pairwise disjoint part supports. -/
@[expose]
noncomputable def bowtieArrayMesh : NineComponentArrayMesh where
  dx := bowtieLatticeSpacing
  dy := bowtieLatticeSpacing
  dx_pos := bowtieLatticeSpacing_pos
  dy_pos := bowtieLatticeSpacing_pos
  numEdges := fun _ ↦ 1
  compEdges := fun _ _ ↦ unitBowtieRWG

/-- Distinct parts of `bowtieArrayMesh` have disjoint RWG supports. -/
theorem bowtieArrayMesh_disjoint {Nx Ny : ℕ} {p q : ArrayPartBlock Nx Ny} (hpq : p ≠ q)
    (a : Fin (bowtieArrayMesh.numEdges (partComp p)))
    (b : Fin (bowtieArrayMesh.numEdges (partComp q))) :
    Disjoint (bowtieArrayMesh.partRWG p a).support (bowtieArrayMesh.partRWG q b).support := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [bowtieArrayMesh.partRWG_support p a] at hy₁
  rw [bowtieArrayMesh.partRWG_support q b] at hy₂
  rcases hy₁ with ⟨x₁, hx₁, rfl⟩
  rcases hy₂ with ⟨x₂, hx₂, heq⟩
  have hb₁ := two_mul_norm_lt_bowtieLatticeSpacing hx₁
  have hb₂ := two_mul_norm_lt_bowtieLatticeSpacing hx₂
  have hc0 : (partOffset bowtieArrayMesh.dx bowtieArrayMesh.dy p + x₁) 0 =
      (partOffset bowtieArrayMesh.dx bowtieArrayMesh.dy q + x₂) 0 := (congrArg (· 0) heq).symm
  have hc1 : (partOffset bowtieArrayMesh.dx bowtieArrayMesh.dy p + x₁) 1 =
      (partOffset bowtieArrayMesh.dx bowtieArrayMesh.dy q + x₂) 1 := (congrArg (· 1) heq).symm
  simp only [PiLp.add_apply, partOffset_zero, partOffset_one] at hc0 hc1
  have hx0 : |x₂ 0 - x₁ 0| < bowtieLatticeSpacing := by
    have h01 : |x₁ 0| ≤ ‖x₁‖ := PiLp.norm_apply_le x₁ 0
    have h02 : |x₂ 0| ≤ ‖x₂‖ := PiLp.norm_apply_le x₂ 0
    exact (abs_sub_le (x₂ 0) 0 (x₁ 0)).trans_lt (by rw [sub_zero, zero_sub, abs_neg]; linarith)
  have hx1 : |x₂ 1 - x₁ 1| < bowtieLatticeSpacing := by
    have h11 : |x₁ 1| ≤ ‖x₁‖ := PiLp.norm_apply_le x₁ 1
    have h12 : |x₂ 1| ≤ ‖x₂‖ := PiLp.norm_apply_le x₂ 1
    exact (abs_sub_le (x₂ 1) 0 (x₁ 1)).trans_lt (by rw [sub_zero, zero_sub, abs_neg]; linarith)
  have hgrid : partGridEquiv Nx Ny p ≠ partGridEquiv Nx Ny q :=
    (partGridEquiv Nx Ny).injective.ne hpq
  simp only [partGridEquiv_apply, ne_eq, Prod.mk.injEq, Fin.ext_iff, not_and] at hgrid
  have hpos := bowtieLatticeSpacing_pos
  have hdx : bowtieArrayMesh.dx = bowtieLatticeSpacing := rfl
  have hdy : bowtieArrayMesh.dy = bowtieLatticeSpacing := rfl
  rw [hdx] at hc0
  rw [hdy] at hc1
  by_cases hcol : (partCol p : ℕ) = partCol q
  · have hrow : (partRow p : ℕ) ≠ partRow q := hgrid hcol
    have hdiff : (((partRow p : ℕ) : ℝ) - ((partRow q : ℕ) : ℝ)) * bowtieLatticeSpacing =
        x₂ 1 - x₁ 1 := by linarith
    have habs : |((partRow p : ℕ) : ℝ) - ((partRow q : ℕ) : ℝ)| * bowtieLatticeSpacing <
        bowtieLatticeSpacing := by
      conv_lhs => rw [← abs_of_pos hpos, ← abs_mul, hdiff]
      exact hx1
    have hlt1 : |((partRow p : ℕ) : ℝ) - ((partRow q : ℕ) : ℝ)| < 1 := by
      by_contra hle
      push Not at hle
      have : bowtieLatticeSpacing ≤
          |((partRow p : ℕ) : ℝ) - ((partRow q : ℕ) : ℝ)| * bowtieLatticeSpacing :=
        le_mul_of_one_le_left hpos.le hle
      linarith
    rcases lt_or_gt_of_ne hrow with h | h
    · have : ((partRow p : ℕ) : ℝ) + 1 ≤ (partRow q : ℕ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)] at hlt1; linarith
    · have : ((partRow q : ℕ) : ℝ) + 1 ≤ (partRow p : ℕ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)] at hlt1; linarith
  · have hdiff : (((partCol p : ℕ) : ℝ) - ((partCol q : ℕ) : ℝ)) * bowtieLatticeSpacing =
        x₂ 0 - x₁ 0 := by linarith
    have habs : |((partCol p : ℕ) : ℝ) - ((partCol q : ℕ) : ℝ)| * bowtieLatticeSpacing <
        bowtieLatticeSpacing := by
      conv_lhs => rw [← abs_of_pos hpos, ← abs_mul, hdiff]
      exact hx0
    have hlt1 : |((partCol p : ℕ) : ℝ) - ((partCol q : ℕ) : ℝ)| < 1 := by
      by_contra hle
      push Not at hle
      have : bowtieLatticeSpacing ≤
          |((partCol p : ℕ) : ℝ) - ((partCol q : ℕ) : ℝ)| * bowtieLatticeSpacing :=
        le_mul_of_one_le_left hpos.le hle
      linarith
    rcases lt_or_gt_of_ne hcol with h | h
    · have : ((partCol p : ℕ) : ℝ) + 1 ≤ (partCol q : ℕ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)] at hlt1; linarith
    · have : ((partCol q : ℕ) : ℝ) + 1 ≤ (partCol p : ℕ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)] at hlt1; linarith

/-- Unconditional lossless reconstruction and exact `memTotal` entry count on `bowtieArrayMesh`
for any `1 ≤ Nx, 1 ≤ Ny` (in particular, the $4 \times 6$ benchmark array). -/
theorem bowtieArrayMesh_reconstructZPart_eq (k η : ℝ) (Nx Ny : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    (SparseADMStorage.ofMesh bowtieArrayMesh k η Nx Ny).reconstructZPart =
        bowtieArrayMesh.ZPart k η Nx Ny ∧
      (SparseADMStorage.ofMesh bowtieArrayMesh k η Nx Ny).entryCount =
        memTotal Nx Ny bowtieArrayMesh.numEdges :=
  ⟨reconstructZPart_eq bowtieArrayMesh k η Nx Ny,
    sparseADMStorage_entryCount_eq_memTotal bowtieArrayMesh Nx Ny hNx hNy _⟩

end Papers.arxiv_2506_04710

end
