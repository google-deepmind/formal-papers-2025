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

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import Papers.arxiv_2506_04710.EFIE
public import Papers.arxiv_2506_04710.ArrayGeometry

import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multilevel Block Toeplitz Impedance Matrix Representation

This module formalizes under standard Lean axioms the multilevel block Toeplitz structure of the
Method of Moments (MoM) impedance submatrices $A$, $B = [B_1^T \ \cdots \ B_8^T]^T$, and
$C = [C_{ij}]_{1 \le i, j \le 5}$ for finite $N_x \times N_y$ electrically connected
nine-component arrays from Section II.C of Åkerstedt, Hultin, and Jonsson (arXiv:2506.04710v1)
(with global $2 \times 2$ block assembly, `SparseADMStorage`, memory scaling match, and
lossless reconstruction formalized in `Papers.«arxiv-2506.04710».SparseReconstruction`):

1. **Nine-component array mesh and submatrices**: `NineComponentArrayMesh`, translated part basis
   elements `partRWG`, submatrix blocks `partSubmatrix` and 1-based `partSubmatrix1`,
   unconditional translation invariance `partSubmatrix_eq_of_gridDiff_eq`, and complex reciprocity
   `partSubmatrix_transpose` (and `partSubmatrix_transpose_of_disjoint`).
2. **Two-level block Toeplitz structure of $A$**: `blockA`, `blockAInner`, outer-level block
   Toeplitz property `isBlockToeplitz_blockA`, inner-level block Toeplitz property
   `isBlockToeplitz_blockAInner`, explicit generator blocks `submatrixA0` and `submatrixA1`, and
   exact block identities `blockAInner_eq_submatrixA1_of_le` and
   `blockAInner_eq_transpose_submatrixA1_of_lt`.
3. **Block Toeplitz structure of $B$**: `blockB1`, `blockB2`, `isBlockToeplitz_blockB1`,
   `isBlockToeplitz_blockB2`, repaired strip generator `submatrixB12Zero` with identities
   `blockB1_eq_submatrixB12_0` and `blockB2_eq_submatrixB12_0`, horizontal panels `blockB3Panel`
   and `blockB4Panel` with `isBlockToeplitz_blockB3Panel` and `isBlockToeplitz_blockB4Panel`,
   repaired panel generator `submatrixB34Zero` with `blockB3Panel_eq_submatrixB34_0` and
   `blockB4Panel_eq_submatrixB34_0`, and corner blocks `blockB5` through `blockB8`.
4. **Block Toeplitz structure of $C$**: margin-group index family `MarginGroupIdx`, blocks
   `blockC` (`C_{ij}` for `i, j : Fin 5`), block Toeplitz theorems `isBlockToeplitz_C11`,
   `isBlockToeplitz_C21`, `isBlockToeplitz_C22`, `isBlockToeplitz_C33`, `isBlockToeplitz_C43`,
   `isBlockToeplitz_C44`, explicit generator identities `blockC123_eq_submatrixC123_0` and
   `blockC456_eq_submatrixC456_0`, and block reciprocity `C_transpose`.

## Main declarations

* `NineComponentArrayMesh`, `NineComponentArrayMesh.partRWG`,
  `NineComponentArrayMesh.partSubmatrix`, `partSubmatrix_eq_of_gridDiff_eq`,
  `partSubmatrix_transpose`, `partSubmatrix1`.
* `NineComponentArrayMesh.blockA`, `NineComponentArrayMesh.blockAInner`,
  `isBlockToeplitz_blockA`, `isBlockToeplitz_blockAInner`, `NineComponentArrayMesh.submatrixA0`,
  `NineComponentArrayMesh.submatrixA1`, `blockAInner_eq_submatrixA1_of_le`,
  `blockAInner_eq_transpose_submatrixA1_of_lt`.
* `NineComponentArrayMesh.blockB1`, `NineComponentArrayMesh.blockB2`,
  `isBlockToeplitz_blockB1`, `isBlockToeplitz_blockB2`, `NineComponentArrayMesh.submatrixB12Zero`,
  `blockB1_eq_submatrixB12_0`, `blockB2_eq_submatrixB12_0`,
  `NineComponentArrayMesh.blockB3Panel`, `NineComponentArrayMesh.blockB4Panel`,
  `isBlockToeplitz_blockB3Panel`, `isBlockToeplitz_blockB4Panel`,
  `NineComponentArrayMesh.submatrixB34Zero`, `blockB3Panel_eq_submatrixB34_0`,
  `blockB4Panel_eq_submatrixB34_0`, `blockB3`, `blockB4`, `blockB5`, `blockB6`, `blockB7`,
  `blockB8`.
* `MarginGroupIdx`, `NineComponentArrayMesh.blockC`, `isBlockToeplitz_C11`,
  `isBlockToeplitz_C21`, `isBlockToeplitz_C22`, `blockC123_eq_submatrixC123_0`,
  `isBlockToeplitz_C33`, `isBlockToeplitz_C43`, `isBlockToeplitz_C44`,
  `blockC456_eq_submatrixC456_0`, `C_transpose`, `int_pos_neg_lt`.

## Source correspondence

* `main.tex` (`sec:Toeplitz`, Section II.C):
  * Lines 763–770: translation invariance of EFIE submatrices (`partSubmatrix_eq_of_gridDiff_eq`).
  * Lines 826–848 (`eq:submatrixAA`, Eq. (12)): two-level block Toeplitz decomposition of $A$
    (`blockA`, `blockAInner`, `isBlockToeplitz_blockA`, `isBlockToeplitz_blockAInner`,
    `submatrixA0`, `submatrixA1`, `blockAInner_eq_submatrixA1_of_le`,
    `blockAInner_eq_transpose_submatrixA1_of_lt`).
  * Lines 883–949 (`eq:submatrixBB`, `eq:submatrixB12`, `eq:submatrixB34`, Eqs. (13)–(15)):
    block Toeplitz structure of $B_1, \dots, B_4$ and full structure of $B_5, \dots, B_8$.
  * Lines 977–1036 (`eq:submatrixCC`, `eq:submatrixC123`, `eq:submatrixC456`, Eqs. (16)–(18)):
    block Toeplitz structure of $C_{11}, C_{21}, C_{22}, C_{33}, C_{43}, C_{44}$ and transpose
    symmetry $C_{ij} = C_{ji}^T$.

## Formalization notes

* In `main.tex` (`arXiv:2506.04710v1`, Section II.C), eq.
  `eq:submatrixB12` (Eq. (14), line 914), the $1 \times N_x$ block-row generator $B_j^{[0]}(i)$ is
  printed as $[Z_{p,q} \ \cdots \ Z_{p, q + N_x}]$ ($N_x + 1$ submatrices instead of $N_x$).
  The valid $N_x$-block range is $[Z_{p,q} \ \cdots \ Z_{p, q + N_x - 1}]$ (`submatrixB12Zero`).
* In `main.tex` (`arXiv:2506.04710v1`, Section II.C), eq.
  `eq:submatrixB34` (Eq. (15), lines 937 and 939), the main diagonal of $B_j^{[1]}(i)$ is printed
  with subscript $k = 1$ ($B_1^{[0]}(i, j)$) instead of $k = 0$ ($B_0^{[0]}(i, j)$,
  `submatrixB34Zero`).
-/

open MeasureTheory
open scoped Matrix

public section

namespace Papers.arxiv_2506_04710

/-! ### Section 1: Nine-Component Array Mesh and Assembled Submatrices -/

/-- Reference RWG edge mesh for a nine-component finite planar antenna array with unit-cell
lattice spacings `dx > 0` and `dy > 0`, component edge counts `numEdges : Fin 9 → ℕ`, and
reference RWG basis elements `compEdges`. -/
structure NineComponentArrayMesh where
  /-- Horizontal unit-cell lattice spacing `Δx > 0` along the `x`-axis. -/
  dx : ℝ
  /-- Vertical unit-cell lattice spacing `Δy > 0` along the `y`-axis. -/
  dy : ℝ
  /-- Positivity of the horizontal lattice spacing `dx`. -/
  dx_pos : 0 < dx
  /-- Positivity of the vertical lattice spacing `dy`. -/
  dy_pos : 0 < dy
  /-- Number of internal RWG edges `N_c` in each of the nine array components `c : Fin 9`. -/
  numEdges : Fin 9 → ℕ
  /-- Reference RWG basis functions assigned to each component `c : Fin 9`. -/
  compEdges : ∀ c : Fin 9, Fin (numEdges c) → RWGElement

namespace NineComponentArrayMesh

/-- Translated RWG basis element for local edge `a` of structured array part `p`. -/
@[expose]
noncomputable def partRWG (arr : NineComponentArrayMesh) {Nx Ny : ℕ}
    (p : ArrayPartBlock Nx Ny) (a : Fin (arr.numEdges (partComp p))) : RWGElement :=
  translateRWG (partOffset arr.dx arr.dy p) (arr.compEdges (partComp p) a)

/-- Unfolding lemma for `NineComponentArrayMesh.partRWG`. -/
theorem partRWG_def (arr : NineComponentArrayMesh) {Nx Ny : ℕ}
    (p : ArrayPartBlock Nx Ny) (a : Fin (arr.numEdges (partComp p))) :
    arr.partRWG p a = translateRWG (partOffset arr.dx arr.dy p) (arr.compEdges (partComp p) a) :=
  rfl

/-- Support of `arr.partRWG p a` as a translated image of the reference RWG support. -/
@[simp, grind =]
theorem partRWG_support (arr : NineComponentArrayMesh) {Nx Ny : ℕ}
    (p : ArrayPartBlock Nx Ny) (a : Fin (arr.numEdges (partComp p))) :
    (arr.partRWG p a).support =
      (fun x ↦ partOffset arr.dx arr.dy p + x) '' (arr.compEdges (partComp p) a).support := by
  rw [arr.partRWG_def, translateRWG_support]

/-- Assembled MoM impedance submatrix block $Z_{pq}$ between structured array parts `p` and `q`. -/
@[expose]
noncomputable def partSubmatrix (arr : NineComponentArrayMesh) (k η : ℝ) {Nx Ny : ℕ}
    (p q : ArrayPartBlock Nx Ny) :
    Matrix (Fin (arr.numEdges (partComp p))) (Fin (arr.numEdges (partComp q))) ℂ :=
  Matrix.of fun a b ↦ efieImpedance k η (arr.partRWG p a) (arr.partRWG q b)

/-- Unfolding lemma for `NineComponentArrayMesh.partSubmatrix`. -/
theorem partSubmatrix_def (arr : NineComponentArrayMesh) (k η : ℝ) {Nx Ny : ℕ}
    (p q : ArrayPartBlock Nx Ny) :
    arr.partSubmatrix k η p q =
      Matrix.of fun a b ↦ efieImpedance k η (arr.partRWG p a) (arr.partRWG q b) :=
  rfl

/-- Entry evaluation lemma for `NineComponentArrayMesh.partSubmatrix`. -/
@[simp, grind =]
theorem partSubmatrix_apply (arr : NineComponentArrayMesh) (k η : ℝ) {Nx Ny : ℕ}
    (p q : ArrayPartBlock Nx Ny)
    (a : Fin (arr.numEdges (partComp p))) (b : Fin (arr.numEdges (partComp q))) :
    arr.partSubmatrix k η p q a b = efieImpedance k η (arr.partRWG p a) (arr.partRWG q b) :=
  rfl

end NineComponentArrayMesh

private theorem translateTri_add (d₁ d₂ : Point3) (T : Tri3) :
    translateTri d₁ (translateTri d₂ T) = translateTri (d₁ + d₂) T := by
  ext i
  simp [add_assoc]

private theorem translateRWG_add (d₁ d₂ : Point3) (e : RWGElement) :
    translateRWG d₁ (translateRWG d₂ e) = translateRWG (d₁ + d₂) e := by
  ext i <;> simp [add_assoc]

private theorem efieImpedance_translate_pair (k η : ℝ) (d₁ d₂ d₁' d₂' : Point3)
    (e₁ e₂ : RWGElement) (hd : d₁ - d₂ = d₁' - d₂') :
    efieImpedance k η (translateRWG d₁ e₁) (translateRWG d₂ e₂) =
      efieImpedance k η (translateRWG d₁' e₁) (translateRWG d₂' e₂) := by
  have h1 : translateRWG d₁ e₁ = translateRWG d₂ (translateRWG (d₁ - d₂) e₁) := by
    rw [translateRWG_add, add_sub_cancel]
  have h2 : translateRWG d₁' e₁ = translateRWG d₂' (translateRWG (d₁' - d₂') e₁) := by
    rw [translateRWG_add, add_sub_cancel]
  rw [h1, h2, efieImpedance_translate, efieImpedance_translate, hd]

private theorem compEdges_eq_of_eq (arr : NineComponentArrayMesh) {c₁ c₂ : Fin 9}
    (hc : c₁ = c₂) (a₁ : Fin (arr.numEdges c₁)) (a₂ : Fin (arr.numEdges c₂))
    (ha : (a₁ : ℕ) = a₂) :
    arr.compEdges c₁ a₁ = arr.compEdges c₂ a₂ := by
  subst hc
  exact congrArg (arr.compEdges c₁) (Fin.ext ha)

private theorem matrix_heq_of_eq_dims {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (M₁ : Matrix (Fin m₁) (Fin n₁) ℂ) (M₂ : Matrix (Fin m₂) (Fin n₂) ℂ)
    (h : ∀ (i₁ : Fin m₁) (j₁ : Fin n₁) (i₂ : Fin m₂) (j₂ : Fin n₂),
      (i₁ : ℕ) = (i₂ : ℕ) → (j₁ : ℕ) = (j₂ : ℕ) → M₁ i₁ j₁ = M₂ i₂ j₂) :
    HEq M₁ M₂ := by
  subst hm hn
  exact heq_of_eq (Matrix.ext fun i j ↦ h i j i j rfl rfl)

/-- Entrywise translation invariance of `partSubmatrix`: pairs of array parts with matching
components and equal integer grid displacements have identical EFIE impedance entries. -/
theorem partSubmatrix_apply_eq_of_gridDiff_eq (arr : NineComponentArrayMesh) (k η : ℝ)
    {Nx Ny : ℕ} (p₁ q₁ p₂ q₂ : ArrayPartBlock Nx Ny)
    (hcp : partComp p₁ = partComp p₂) (hcq : partComp q₁ = partComp q₂)
    (hcol : ((partCol p₁ : ℕ) : ℤ) - ((partCol q₁ : ℕ) : ℤ) =
      ((partCol p₂ : ℕ) : ℤ) - ((partCol q₂ : ℕ) : ℤ))
    (hrow : ((partRow p₁ : ℕ) : ℤ) - ((partRow q₁ : ℕ) : ℤ) =
      ((partRow p₂ : ℕ) : ℤ) - ((partRow q₂ : ℕ) : ℤ))
    (a₁ : Fin (arr.numEdges (partComp p₁))) (b₁ : Fin (arr.numEdges (partComp q₁)))
    (a₂ : Fin (arr.numEdges (partComp p₂))) (b₂ : Fin (arr.numEdges (partComp q₂)))
    (ha : (a₁ : ℕ) = a₂) (hb : (b₁ : ℕ) = b₂) :
    arr.partSubmatrix k η p₁ q₁ a₁ b₁ = arr.partSubmatrix k η p₂ q₂ a₂ b₂ := by
  simp only [NineComponentArrayMesh.partSubmatrix_apply, NineComponentArrayMesh.partRWG_def]
  rw [compEdges_eq_of_eq arr hcp a₁ a₂ ha, compEdges_eq_of_eq arr hcq b₁ b₂ hb]
  exact efieImpedance_translate_pair k η _ _ _ _ _ _
    (partOffset_sub_eq_of_gridDiff_eq arr.dx arr.dy hcol hrow)

/-- Heterogeneous matrix equality for `partSubmatrix` under matching components and equal
grid displacements. -/
theorem partSubmatrix_heq_of_gridDiff_eq (arr : NineComponentArrayMesh) (k η : ℝ)
    {Nx Ny : ℕ} (p₁ q₁ p₂ q₂ : ArrayPartBlock Nx Ny)
    (hcp : partComp p₁ = partComp p₂) (hcq : partComp q₁ = partComp q₂)
    (hcol : ((partCol p₁ : ℕ) : ℤ) - ((partCol q₁ : ℕ) : ℤ) =
      ((partCol p₂ : ℕ) : ℤ) - ((partCol q₂ : ℕ) : ℤ))
    (hrow : ((partRow p₁ : ℕ) : ℤ) - ((partRow q₁ : ℕ) : ℤ) =
      ((partRow p₂ : ℕ) : ℤ) - ((partRow q₂ : ℕ) : ℤ)) :
    HEq (arr.partSubmatrix k η p₁ q₁) (arr.partSubmatrix k η p₂ q₂) :=
  matrix_heq_of_eq_dims (congrArg arr.numEdges hcp) (congrArg arr.numEdges hcq)
    (arr.partSubmatrix k η p₁ q₁) (arr.partSubmatrix k η p₂ q₂)
    fun a₁ b₁ a₂ b₂ ha hb ↦
      partSubmatrix_apply_eq_of_gridDiff_eq arr k η p₁ q₁ p₂ q₂ hcp hcq hcol hrow a₁ b₁ a₂ b₂ ha hb

/-- **Unconditional Translation Invariance of Part Submatrices**: pairs of array parts with
matching components and equal integer column and row displacements produce identical reindexed
EFIE impedance submatrices. -/
theorem partSubmatrix_eq_of_gridDiff_eq (arr : NineComponentArrayMesh) (k η : ℝ)
    {Nx Ny : ℕ} (p₁ q₁ p₂ q₂ : ArrayPartBlock Nx Ny)
    (hcp : partComp p₁ = partComp p₂) (hcq : partComp q₁ = partComp q₂)
    (hcol : ((partCol p₁ : ℕ) : ℤ) - ((partCol q₁ : ℕ) : ℤ) =
      ((partCol p₂ : ℕ) : ℤ) - ((partCol q₂ : ℕ) : ℤ))
    (hrow : ((partRow p₁ : ℕ) : ℤ) - ((partRow q₁ : ℕ) : ℤ) =
      ((partRow p₂ : ℕ) : ℤ) - ((partRow q₂ : ℕ) : ℤ)) :
    Matrix.reindex (finCongr (congrArg arr.numEdges hcp))
      (finCongr (congrArg arr.numEdges hcq)) (arr.partSubmatrix k η p₁ q₁) =
      arr.partSubmatrix k η p₂ q₂ := by
  ext a b
  exact partSubmatrix_apply_eq_of_gridDiff_eq arr k η p₁ q₁ p₂ q₂ hcp hcq hcol hrow
    ((finCongr (congrArg arr.numEdges hcp)).symm a)
    ((finCongr (congrArg arr.numEdges hcq)).symm b) a b rfl rfl

/-- Product-support integrability predicate for EFIE kernel reciprocity between two RWG
basis elements `e₁` and `e₂`. -/
abbrev EFIEPairIntegrable (k η : ℝ) (e₁ e₂ : RWGElement) : Prop :=
  IntegrableOn (Function.uncurry (efieKernel k η e₁ e₂)) (e₁.support ×ˢ e₂.support)
    ((μHE[2].restrict e₁.support).prod (μHE[2].restrict e₂.support))

/-- Every pair of RWG elements satisfies `EFIEPairIntegrable k η e₁ e₂`. -/
theorem efiePairIntegrable (k η : ℝ) (e₁ e₂ : RWGElement) :
    EFIEPairIntegrable k η e₁ e₂ :=
  integrableOn_efieKernel k η e₁ e₂

/-- **Transpose Reciprocity of Part Submatrices**:
`(arr.partSubmatrix k η q p)ᵀ = arr.partSubmatrix k η p q` unconditionally. -/
theorem partSubmatrix_transpose (arr : NineComponentArrayMesh) (k η : ℝ) {Nx Ny : ℕ}
    (p q : ArrayPartBlock Nx Ny) :
    (arr.partSubmatrix k η q p)ᵀ = arr.partSubmatrix k η p q := by
  ext a b
  simp only [Matrix.transpose_apply, NineComponentArrayMesh.partSubmatrix_apply]
  exact (efieImpedance_symm k η (arr.partRWG p a) (arr.partRWG q b)).symm

/-- **Transpose Reciprocity for Disjoint Parts**: if all RWG supports in part `p` are disjoint
from all RWG supports in part `q`,
then `(arr.partSubmatrix k η q p)ᵀ = arr.partSubmatrix k η p q`. -/
theorem partSubmatrix_transpose_of_disjoint (arr : NineComponentArrayMesh) (k η : ℝ)
    {Nx Ny : ℕ} (p q : ArrayPartBlock Nx Ny)
    (_hdisj : ∀ (a : Fin (arr.numEdges (partComp p))) (b : Fin (arr.numEdges (partComp q))),
      Disjoint (arr.partRWG p a).support (arr.partRWG q b).support) :
    (arr.partSubmatrix k η q p)ᵀ = arr.partSubmatrix k η p q :=
  partSubmatrix_transpose arr k η p q

/-- Self-transpose reciprocity when distinct basis elements within part `p` have disjoint
supports (diagonal scalar entries are symmetric identically). -/
theorem partSubmatrix_transpose_self_of_disjoint (arr : NineComponentArrayMesh) (k η : ℝ)
    {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny)
    (_hdisj : ∀ a b : Fin (arr.numEdges (partComp p)),
      a ≠ b → Disjoint (arr.partRWG p a).support (arr.partRWG p b).support) :
    (arr.partSubmatrix k η p p)ᵀ = arr.partSubmatrix k η p p :=
  partSubmatrix_transpose arr k η p p

/-- Lookup of the structured array part corresponding to a 1-based part index `p ∈ [1, P_N]`. -/
@[expose]
def partOfIndex1 (Nx Ny p : ℕ) : ArrayPartBlock Nx Ny :=
  if h : 1 ≤ p ∧ p ≤ totalParts Nx Ny then
    (partIndexEquiv Nx Ny).symm ⟨p - 1, by omega⟩
  else
    .topLeft

theorem partOfIndex1_def (Nx Ny p : ℕ) :
    partOfIndex1 Nx Ny p =
      if h : 1 ≤ p ∧ p ≤ totalParts Nx Ny then
        (partIndexEquiv Nx Ny).symm ⟨p - 1, by omega⟩
      else
        .topLeft :=
  rfl

@[simp]
theorem partOfIndex1_partIndex1 {Nx Ny : ℕ} (q : ArrayPartBlock Nx Ny) :
    partOfIndex1 Nx Ny (partIndex1 q) = q := by
  rw [partOfIndex1_def, partIndex1_def]
  have hlt := (partIndexEquiv Nx Ny q).isLt
  rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩)]
  simp

/-- One-based part submatrix $Z_{pq}$ for `p, q : ℕ` (matching the 1-based indexing in
Section II.C of the paper). -/
@[expose]
noncomputable def NineComponentArrayMesh.partSubmatrix1 (arr : NineComponentArrayMesh)
    (k η : ℝ) (Nx Ny p q : ℕ) :
    Matrix (Fin (arr.numEdges (partComp (partOfIndex1 Nx Ny p))))
      (Fin (arr.numEdges (partComp (partOfIndex1 Nx Ny q)))) ℂ :=
  arr.partSubmatrix k η (partOfIndex1 Nx Ny p) (partOfIndex1 Nx Ny q)

theorem NineComponentArrayMesh.partSubmatrix1_def (arr : NineComponentArrayMesh)
    (k η : ℝ) (Nx Ny p q : ℕ) :
    arr.partSubmatrix1 k η Nx Ny p q =
      arr.partSubmatrix k η (partOfIndex1 Nx Ny p) (partOfIndex1 Nx Ny q) :=
  rfl

/-- Reindex `arr.partSubmatrix1 k η Nx Ny p1 q1` to target component sizes `c₁` and `c₂`
given 1-based index equalities `p1 = partIndex1 bp`, `q1 = partIndex1 bq` and component
equalities `partComp bp = c₁`, `partComp bq = c₂`. -/
@[expose]
noncomputable def reindexPartSubmatrix1 (arr : NineComponentArrayMesh) (k η : ℝ)
    {Nx Ny : ℕ} (p1 q1 : ℕ) (bp bq : ArrayPartBlock Nx Ny) {c₁ c₂ : Fin 9}
    (hp1 : p1 = partIndex1 bp) (hq1 : q1 = partIndex1 bq)
    (hcp : partComp bp = c₁) (hcq : partComp bq = c₂) :
    Matrix (Fin (arr.numEdges c₁)) (Fin (arr.numEdges c₂)) ℂ :=
  have hp : partComp (partOfIndex1 Nx Ny p1) = c₁ := by
    rw [hp1, partOfIndex1_partIndex1, hcp]
  have hq : partComp (partOfIndex1 Nx Ny q1) = c₂ := by
    rw [hq1, partOfIndex1_partIndex1, hcq]
  Matrix.reindex (finCongr (congrArg arr.numEdges hp))
    (finCongr (congrArg arr.numEdges hq)) (arr.partSubmatrix1 k η Nx Ny p1 q1)

theorem reindexPartSubmatrix1_apply (arr : NineComponentArrayMesh) (k η : ℝ)
    {Nx Ny : ℕ} (p1 q1 : ℕ) (bp bq : ArrayPartBlock Nx Ny) {c₁ c₂ : Fin 9}
    (hp1 : p1 = partIndex1 bp) (hq1 : q1 = partIndex1 bq)
    (hcp : partComp bp = c₁) (hcq : partComp bq = c₂)
    (a : Fin (arr.numEdges c₁)) (b : Fin (arr.numEdges c₂))
    (a' : Fin (arr.numEdges (partComp bp))) (b' : Fin (arr.numEdges (partComp bq)))
    (ha : (a : ℕ) = a') (hb : (b : ℕ) = b') :
    reindexPartSubmatrix1 arr k η p1 q1 bp bq hp1 hq1 hcp hcq a b =
      arr.partSubmatrix k η bp bq a' b' := by
  simp only [reindexPartSubmatrix1, Matrix.reindex_apply, finCongr_symm]
  apply (partSubmatrix_apply_eq_of_gridDiff_eq arr)
  · rw [hp1, partOfIndex1_partIndex1]
  · rw [hq1, partOfIndex1_partIndex1]
  · rw [hp1, hq1, partOfIndex1_partIndex1, partOfIndex1_partIndex1]
  · rw [hp1, hq1, partOfIndex1_partIndex1, partOfIndex1_partIndex1]
  · exact ha
  · exact hb

/-! ### Section 2: Two-Level Block Toeplitz Structure of Matrix $A$ -/

/-- Bounds on positive and negative integer part halves when `j.natAbs < N`. -/
theorem int_pos_neg_lt {j : ℤ} {N : ℕ} (hj : j.natAbs < N) :
    (j.natAbs + j).toNat / 2 < N ∧ (j.natAbs - j).toNat / 2 < N := by
  omega

private lemma int_pos_sub_neg (j : ℤ) :
    (((j.natAbs + j).toNat / 2 : ℕ) : ℤ) - (((j.natAbs - j).toNat / 2 : ℕ) : ℤ) = j := by
  omega

namespace NineComponentArrayMesh

/-- Center array-element interaction matrix $A = A^{[2]}$ of size $N_y \times N_y$ outer blocks
and $N_x \times N_x$ inner blocks of component `comp5`. -/
@[expose]
noncomputable def blockA (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix (Fin Ny × (Fin Nx × Fin (arr.numEdges comp5)))
      (Fin Ny × (Fin Nx × Fin (arr.numEdges comp5))) ℂ :=
  Matrix.of fun p q ↦
    arr.partSubmatrix k η (ArrayPartBlock.elem p.1 p.2.1) (ArrayPartBlock.elem q.1 q.2.1)
      p.2.2 q.2.2

theorem blockA_def (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    arr.blockA k η Nx Ny =
      Matrix.of fun p q ↦
        arr.partSubmatrix k η (ArrayPartBlock.elem p.1 p.2.1) (ArrayPartBlock.elem q.1 q.2.1)
          p.2.2 q.2.2 :=
  rfl

@[simp, grind =]
theorem blockA_apply (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (r₁ r₂ : Fin Ny) (c₁ c₂ : Fin Nx) (a b : Fin (arr.numEdges comp5)) :
    arr.blockA k η Nx Ny (r₁, (c₁, a)) (r₂, (c₂, b)) =
      arr.partSubmatrix k η (ArrayPartBlock.elem r₁ c₁) (ArrayPartBlock.elem r₂ c₂) a b :=
  rfl

/-- Inner $(r_1, r_2)$ row-pair block of $A$ of size $N_x \times N_x$ blocks. -/
@[expose]
noncomputable def blockAInner (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (r₁ r₂ : Fin Ny) :
    Matrix (Fin Nx × Fin (arr.numEdges comp5)) (Fin Nx × Fin (arr.numEdges comp5)) ℂ :=
  Matrix.of fun p q ↦
    arr.partSubmatrix k η (ArrayPartBlock.elem r₁ p.1) (ArrayPartBlock.elem r₂ q.1) p.2 q.2

theorem blockAInner_def (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) (r₁ r₂ : Fin Ny) :
    arr.blockAInner k η Nx Ny r₁ r₂ =
      Matrix.of fun p q ↦
        arr.partSubmatrix k η (ArrayPartBlock.elem r₁ p.1) (ArrayPartBlock.elem r₂ q.1) p.2 q.2 :=
  rfl

@[simp, grind =]
theorem blockAInner_apply (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (r₁ r₂ : Fin Ny) (c₁ c₂ : Fin Nx) (a b : Fin (arr.numEdges comp5)) :
    arr.blockAInner k η Nx Ny r₁ r₂ (c₁, a) (c₂, b) =
      arr.partSubmatrix k η (ArrayPartBlock.elem r₁ c₁) (ArrayPartBlock.elem r₂ c₂) a b :=
  rfl

theorem blockA_eq_blockAInner (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (r₁ r₂ : Fin Ny) (p q : Fin Nx × Fin (arr.numEdges comp5)) :
    arr.blockA k η Nx Ny (r₁, p) (r₂, q) = arr.blockAInner k η Nx Ny r₁ r₂ p q :=
  rfl

end NineComponentArrayMesh

/-- **Outer-Level Block Toeplitz Property of $A$**: `arr.blockA k η Nx Ny` is `Fin Ny`-block
Toeplitz. -/
theorem isBlockToeplitz_blockA (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix.IsBlockToeplitz (arr.blockA k η Nx Ny) := by
  intro r₁ r₂ r₁' r₂' ⟨c₁, a⟩ ⟨c₂, b⟩ heq
  simp only [NineComponentArrayMesh.blockA_apply]
  refine partSubmatrix_apply_eq_of_gridDiff_eq arr k η
    (ArrayPartBlock.elem r₁ c₁) (ArrayPartBlock.elem r₂ c₂)
    (ArrayPartBlock.elem r₁' c₁) (ArrayPartBlock.elem r₂' c₂)
    rfl rfl rfl ?_ a b a b rfl rfl
  simp only [partRow_elem]
  omega

/-- **Inner-Level Block Toeplitz Property of $A$**: every $(r_1, r_2)$ block
`arr.blockAInner k η Nx Ny r₁ r₂` is `Fin Nx`-block Toeplitz. -/
theorem isBlockToeplitz_blockAInner (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (r₁ r₂ : Fin Ny) :
    Matrix.IsBlockToeplitz (arr.blockAInner k η Nx Ny r₁ r₂) := by
  intro c₁ c₂ c₁' c₂' a b heq
  simp only [NineComponentArrayMesh.blockAInner_apply]
  refine partSubmatrix_apply_eq_of_gridDiff_eq arr k η
    (ArrayPartBlock.elem r₁ c₁) (ArrayPartBlock.elem r₂ c₂)
    (ArrayPartBlock.elem r₁ c₁') (ArrayPartBlock.elem r₂ c₂')
    rfl rfl ?_ rfl a b a b rfl rfl
  simp only [partCol_elem]
  omega

/-- Generator submatrix $A_j^{[0]}(i) = Z_{i N_x + 1 + (|j| + j)/2,\; 1 + (|j| - j)/2}$ for
`i : ℕ` (`0 ≤ i < Ny`) and `j : ℤ` (`-(Nx : ℤ) < j < Nx`). -/
@[expose]
noncomputable def NineComponentArrayMesh.submatrixA0 (arr : NineComponentArrayMesh)
    (k η : ℝ) (Nx Ny i : ℕ) (j : ℤ) :
    Matrix (Fin (arr.numEdges comp5)) (Fin (arr.numEdges comp5)) ℂ :=
  if h : i < Ny ∧ j.natAbs < Nx then
    reindexPartSubmatrix1 arr k η
      (i * Nx + 1 + (j.natAbs + j).toNat / 2) (1 + (j.natAbs - j).toNat / 2)
      (ArrayPartBlock.elem ⟨i, h.1⟩ ⟨(j.natAbs + j).toNat / 2, (int_pos_neg_lt h.2).1⟩)
      (ArrayPartBlock.elem ⟨0, Nat.zero_lt_of_lt h.1⟩
        ⟨(j.natAbs - j).toNat / 2, (int_pos_neg_lt h.2).2⟩)
      (by rw [partIndex1_def]; simp; omega) (by rw [partIndex1_def]; simp; omega) rfl rfl
  else
    0

theorem NineComponentArrayMesh.submatrixA0_eq_partSubmatrix (arr : NineComponentArrayMesh)
    (k η : ℝ) {Nx Ny i : ℕ} {j : ℤ} (hi : i < Ny) (hj : j.natAbs < Nx) :
    arr.submatrixA0 k η Nx Ny i j =
      arr.partSubmatrix k η
        (ArrayPartBlock.elem ⟨i, hi⟩ ⟨(j.natAbs + j).toNat / 2, (int_pos_neg_lt hj).1⟩)
        (ArrayPartBlock.elem ⟨0, Nat.zero_lt_of_lt hi⟩
          ⟨(j.natAbs - j).toNat / 2, (int_pos_neg_lt hj).2⟩) := by
  rw [NineComponentArrayMesh.submatrixA0, dite_eq_left_of_eq_true (eq_true ⟨hi, hj⟩)]
  ext a b
  apply reindexPartSubmatrix1_apply
  · rfl
  · rfl

/-- First-level Toeplitz block $A_i^{[1]}$ for row offset `i : ℕ`. -/
@[expose]
noncomputable def NineComponentArrayMesh.submatrixA1 (arr : NineComponentArrayMesh)
    (k η : ℝ) (Nx Ny i : ℕ) :
    Matrix (Fin Nx × Fin (arr.numEdges comp5)) (Fin Nx × Fin (arr.numEdges comp5)) ℂ :=
  Matrix.of fun p q ↦ arr.submatrixA0 k η Nx Ny i ((p.1 : ℤ) - (q.1 : ℤ)) p.2 q.2

theorem NineComponentArrayMesh.submatrixA1_def (arr : NineComponentArrayMesh)
    (k η : ℝ) (Nx Ny i : ℕ) :
    arr.submatrixA1 k η Nx Ny i =
      Matrix.of fun p q ↦ arr.submatrixA0 k η Nx Ny i ((p.1 : ℤ) - (q.1 : ℤ)) p.2 q.2 :=
  rfl

@[simp, grind =]
theorem NineComponentArrayMesh.submatrixA1_apply (arr : NineComponentArrayMesh)
    (k η : ℝ) (Nx Ny i : ℕ) (c₁ c₂ : Fin Nx) (a b : Fin (arr.numEdges comp5)) :
    arr.submatrixA1 k η Nx Ny i (c₁, a) (c₂, b) =
      arr.submatrixA0 k η Nx Ny i ((c₁ : ℤ) - (c₂ : ℤ)) a b :=
  rfl

/-- For `(r₂ : ℕ) ≤ r₁`, the `(r₁, r₂)` inner block of $A$ equals $A_{r_1 - r_2}^{[1]}$. -/
theorem blockAInner_eq_submatrixA1_of_le (arr : NineComponentArrayMesh) (k η : ℝ)
    {Nx Ny : ℕ} {r₁ r₂ : Fin Ny} (hr : (r₂ : ℕ) ≤ r₁) :
    arr.blockAInner k η Nx Ny r₁ r₂ = arr.submatrixA1 k η Nx Ny ((r₁ : ℕ) - r₂) := by
  ext ⟨c₁, a⟩ ⟨c₂, b⟩
  have hi : (r₁ : ℕ) - r₂ < Ny := by have := r₁.isLt; omega
  have hj : ((c₁ : ℤ) - (c₂ : ℤ)).natAbs < Nx := by
    have hc₁ := c₁.isLt; have hc₂ := c₂.isLt; omega
  rw [NineComponentArrayMesh.blockAInner_apply, NineComponentArrayMesh.submatrixA1_apply,
    arr.submatrixA0_eq_partSubmatrix k η hi hj]
  apply partSubmatrix_apply_eq_of_gridDiff_eq
  · rfl
  · rfl
  · simp only [partCol_elem]
    have hsub := int_pos_sub_neg ((c₁ : ℤ) - (c₂ : ℤ))
    omega
  · simp only [partRow_elem]
    omega
  · rfl
  · rfl

/-- For `(r₁ : ℕ) < r₂`, the `(r₁, r₂)` inner block of $A$ equals $(A_{r_2 - r_1}^{[1]})^T$
unconditionally. -/
theorem blockAInner_eq_transpose_submatrixA1_of_lt (arr : NineComponentArrayMesh) (k η : ℝ)
    {Nx Ny : ℕ} {r₁ r₂ : Fin Ny} (hr : (r₁ : ℕ) < r₂) :
    arr.blockAInner k η Nx Ny r₁ r₂ = (arr.submatrixA1 k η Nx Ny ((r₂ : ℕ) - r₁))ᵀ := by
  ext ⟨c₁, a⟩ ⟨c₂, b⟩
  rw [← blockAInner_eq_submatrixA1_of_le arr k η hr.le, Matrix.transpose_apply,
    NineComponentArrayMesh.blockAInner_apply, NineComponentArrayMesh.blockAInner_apply]
  exact efieImpedance_symm k η (arr.partRWG (ArrayPartBlock.elem r₁ c₁) a)
    (arr.partRWG (ArrayPartBlock.elem r₂ c₂) b)

/-! ### Section 3: Block Toeplitz Structure of Matrix $B$ -/

/-- Component index selector for margin strips $B_1$ (`comp2`) and $B_2$ (`comp8`). -/
@[expose]
def b12Comp : Fin 2 → Fin 9
  | ⟨0, _⟩ => comp2
  | ⟨1, _⟩ => comp8

@[simp] theorem b12Comp_zero : b12Comp 0 = comp2 := rfl
@[simp] theorem b12Comp_one : b12Comp 1 = comp8 := rfl

/-- Component index selector for margin strips $B_3$ (`comp6`) and $B_4$ (`comp4`). -/
@[expose]
def b34Comp : Fin 2 → Fin 9
  | ⟨0, _⟩ => comp6
  | ⟨1, _⟩ => comp4

@[simp] theorem b34Comp_zero : b34Comp 0 = comp6 := rfl
@[simp] theorem b34Comp_one : b34Comp 1 = comp4 := rfl

namespace NineComponentArrayMesh

/-- Left-margin-to-element interaction block $B_1$ (component `comp2` vs `comp5`). -/
@[expose]
noncomputable def blockB1 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix (Fin Ny × Fin (arr.numEdges comp2))
      (Fin Ny × (Fin Nx × Fin (arr.numEdges comp5))) ℂ :=
  Matrix.of fun p q ↦
    arr.partSubmatrix k η (ArrayPartBlock.left p.1) (ArrayPartBlock.elem q.1 q.2.1) p.2 q.2.2

theorem blockB1_def (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    arr.blockB1 k η Nx Ny =
      Matrix.of fun p q ↦
        arr.partSubmatrix k η (ArrayPartBlock.left p.1) (ArrayPartBlock.elem q.1 q.2.1)
          p.2 q.2.2 :=
  rfl

@[simp, grind =]
theorem blockB1_apply (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (r₁ : Fin Ny) (a : Fin (arr.numEdges comp2))
    (r₂ : Fin Ny) (c₂ : Fin Nx) (b : Fin (arr.numEdges comp5)) :
    arr.blockB1 k η Nx Ny (r₁, a) (r₂, (c₂, b)) =
      arr.partSubmatrix k η (ArrayPartBlock.left r₁) (ArrayPartBlock.elem r₂ c₂) a b :=
  rfl

/-- Right-margin-to-element interaction block $B_2$ (component `comp8` vs `comp5`). -/
@[expose]
noncomputable def blockB2 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix (Fin Ny × Fin (arr.numEdges comp8))
      (Fin Ny × (Fin Nx × Fin (arr.numEdges comp5))) ℂ :=
  Matrix.of fun p q ↦
    arr.partSubmatrix k η (ArrayPartBlock.right p.1) (ArrayPartBlock.elem q.1 q.2.1) p.2 q.2.2

theorem blockB2_def (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    arr.blockB2 k η Nx Ny =
      Matrix.of fun p q ↦
        arr.partSubmatrix k η (ArrayPartBlock.right p.1) (ArrayPartBlock.elem q.1 q.2.1)
          p.2 q.2.2 :=
  rfl

@[simp, grind =]
theorem blockB2_apply (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (r₁ : Fin Ny) (a : Fin (arr.numEdges comp8))
    (r₂ : Fin Ny) (c₂ : Fin Nx) (b : Fin (arr.numEdges comp5)) :
    arr.blockB2 k η Nx Ny (r₁, a) (r₂, (c₂, b)) =
      arr.partSubmatrix k η (ArrayPartBlock.right r₁) (ArrayPartBlock.elem r₂ c₂) a b :=
  rfl

end NineComponentArrayMesh

/-- **Block Toeplitz Property of $B_1$**: `arr.blockB1 k η Nx Ny` is `Fin Ny`-block Toeplitz. -/
theorem isBlockToeplitz_blockB1 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix.IsBlockToeplitz (arr.blockB1 k η Nx Ny) := by
  intro r₁ r₂ r₁' r₂' a ⟨c₂, b⟩ heq
  simp only [NineComponentArrayMesh.blockB1_apply]
  refine partSubmatrix_apply_eq_of_gridDiff_eq arr k η
    (ArrayPartBlock.left r₁) (ArrayPartBlock.elem r₂ c₂)
    (ArrayPartBlock.left r₁') (ArrayPartBlock.elem r₂' c₂)
    rfl rfl rfl ?_ a b a b rfl rfl
  simp only [partRow_left, partRow_elem]
  omega

/-- **Block Toeplitz Property of $B_2$**: `arr.blockB2 k η Nx Ny` is `Fin Ny`-block Toeplitz. -/
theorem isBlockToeplitz_blockB2 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix.IsBlockToeplitz (arr.blockB2 k η Nx Ny) := by
  intro r₁ r₂ r₁' r₂' a ⟨c₂, b⟩ heq
  simp only [NineComponentArrayMesh.blockB2_apply]
  refine partSubmatrix_apply_eq_of_gridDiff_eq arr k η
    (ArrayPartBlock.right r₁) (ArrayPartBlock.elem r₂ c₂)
    (ArrayPartBlock.right r₁') (ArrayPartBlock.elem r₂' c₂)
    rfl rfl rfl ?_ a b a b rfl rfl
  simp only [partRow_right, partRow_elem]
  omega

/-- Structured part selector for $B_1$ (`i = 0`, left) and $B_2$ (`i = 1`, right). -/
@[expose]
def b12Part (Nx Ny : ℕ) (i : Fin 2) (r : Fin Ny) : ArrayPartBlock Nx Ny :=
  match i with
  | ⟨0, _⟩ => ArrayPartBlock.left r
  | ⟨1, _⟩ => ArrayPartBlock.right r

/-- Unfolding lemma for `b12Part`. -/
theorem b12Part_def (Nx Ny : ℕ) (i : Fin 2) (r : Fin Ny) :
    b12Part Nx Ny i r =
      match i with
      | ⟨0, _⟩ => ArrayPartBlock.left r
      | ⟨1, _⟩ => ArrayPartBlock.right r :=
  rfl

@[simp]
theorem partComp_b12Part {Nx Ny : ℕ} (i : Fin 2) (r : Fin Ny) :
    partComp (b12Part Nx Ny i r) = b12Comp i := by
  fin_cases i <;> rfl

@[simp]
theorem partCol_b12Part {Nx Ny : ℕ} (i : Fin 2) (r : Fin Ny) :
    partCol (b12Part Nx Ny i r) = if i = 0 then 0 else ⟨Nx + 1, by omega⟩ := by
  fin_cases i <;> rfl

@[simp]
theorem partRow_b12Part {Nx Ny : ℕ} (i : Fin 2) (r : Fin Ny) :
    partRow (b12Part Nx Ny i r) = ⟨r.val + 1, by omega⟩ := by
  fin_cases i <;> rfl

private lemma partIndex1_b12Part {Nx Ny : ℕ} (i : Fin 2) (r : Fin Ny) :
    partIndex1 (b12Part Nx Ny i r) = Nx * Ny + i.val * Ny + r.val + 1 := by
  rw [partIndex1_def]
  fin_cases i
  · simp [b12Part]
  · simp [b12Part]

/-- Repaired $1 \times N_x$ block-row generator
$B_j^{[0]}(i) = [Z_{p,q} \ \cdots \ Z_{p, q + N_x - 1}]$
for $B_1$ (`i = 0`) and $B_2$ (`i = 1`), where
$p = N_x N_y + i N_y + (|j| + j)/2 + 1$ and $q = [(|j| - j)/2] N_x + 1$. -/
@[expose]
noncomputable def NineComponentArrayMesh.submatrixB12Zero (arr : NineComponentArrayMesh)
    (k η : ℝ) (Nx Ny : ℕ) (i : Fin 2) (j : ℤ) :
    Matrix (Fin (arr.numEdges (b12Comp i))) (Fin Nx × Fin (arr.numEdges comp5)) ℂ :=
  Matrix.of fun a ⟨c₂, b⟩ ↦
    if h : j.natAbs < Ny then
      reindexPartSubmatrix1 arr k η
        (Nx * Ny + i.val * Ny + (j.natAbs + j).toNat / 2 + 1)
        (((j.natAbs - j).toNat / 2) * Nx + 1 + c₂.val)
        (b12Part Nx Ny i ⟨(j.natAbs + j).toNat / 2, (int_pos_neg_lt h).1⟩)
        (ArrayPartBlock.elem ⟨(j.natAbs - j).toNat / 2, (int_pos_neg_lt h).2⟩ c₂)
        (by rw [partIndex1_b12Part]) (by rw [partIndex1_def]; simp; omega)
        (partComp_b12Part i _) rfl a b
    else
      0

theorem NineComponentArrayMesh.submatrixB12_0_eq_partSubmatrix (arr : NineComponentArrayMesh)
    (k η : ℝ) {Nx Ny : ℕ} (i : Fin 2) {j : ℤ} (hj : j.natAbs < Ny)
    (a : Fin (arr.numEdges (b12Comp i))) (c₂ : Fin Nx) (b : Fin (arr.numEdges comp5)) :
    arr.submatrixB12Zero k η Nx Ny i j a (c₂, b) =
      arr.partSubmatrix k η
        (b12Part Nx Ny i ⟨(j.natAbs + j).toNat / 2, (int_pos_neg_lt hj).1⟩)
        (ArrayPartBlock.elem ⟨(j.natAbs - j).toNat / 2, (int_pos_neg_lt hj).2⟩ c₂)
        ((finCongr (congrArg arr.numEdges (partComp_b12Part i _))).symm a) b := by
  rw [NineComponentArrayMesh.submatrixB12Zero, Matrix.of_apply]
  dsimp
  rw [dite_eq_left_of_eq_true (eq_true hj)]
  apply (reindexPartSubmatrix1_apply arr)
  · simp
  · rfl

private lemma blockB12_eq (arr : NineComponentArrayMesh) (k η : ℝ) {Nx Ny : ℕ}
    (i : Fin 2) (r₁ r₂ : Fin Ny) (a : Fin (arr.numEdges (b12Comp i)))
    (c₂ : Fin Nx) (b : Fin (arr.numEdges comp5)) :
    arr.partSubmatrix k η (b12Part Nx Ny i r₁) (ArrayPartBlock.elem r₂ c₂)
        ((finCongr (congrArg arr.numEdges (partComp_b12Part i r₁))).symm a) b =
      arr.submatrixB12Zero k η Nx Ny i ((r₁ : ℤ) - (r₂ : ℤ)) a (c₂, b) := by
  have hj : ((r₁ : ℤ) - (r₂ : ℤ)).natAbs < Ny := by
    have hr₁ := r₁.isLt; have hr₂ := r₂.isLt; omega
  rw [arr.submatrixB12_0_eq_partSubmatrix k η i hj a c₂ b]
  apply partSubmatrix_apply_eq_of_gridDiff_eq
  · fin_cases i <;> rfl
  · rfl
  · fin_cases i <;> rfl
  · rw [partRow_b12Part, partRow_b12Part, partRow_elem, partRow_elem]
    dsimp
    have hsub := int_pos_sub_neg ((r₁ : ℤ) - (r₂ : ℤ))
    omega
  · fin_cases i <;> rfl
  · rfl

/-- Entrywise characterization of $B_1$ via the repaired generator `submatrixB12Zero k η Nx Ny 0`.
-/
theorem blockB1_eq_submatrixB12_0 (arr : NineComponentArrayMesh) (k η : ℝ) {Nx Ny : ℕ}
    (r₁ r₂ : Fin Ny) (a : Fin (arr.numEdges comp2))
    (c₂ : Fin Nx) (b : Fin (arr.numEdges comp5)) :
    arr.blockB1 k η Nx Ny (r₁, a) (r₂, (c₂, b)) =
      arr.submatrixB12Zero k η Nx Ny 0 ((r₁ : ℤ) - (r₂ : ℤ)) a (c₂, b) :=
  blockB12_eq arr k η 0 r₁ r₂ a c₂ b

/-- Entrywise characterization of $B_2$ via the repaired generator `submatrixB12Zero k η Nx Ny 1`.
-/
theorem blockB2_eq_submatrixB12_0 (arr : NineComponentArrayMesh) (k η : ℝ) {Nx Ny : ℕ}
    (r₁ r₂ : Fin Ny) (a : Fin (arr.numEdges comp8))
    (c₂ : Fin Nx) (b : Fin (arr.numEdges comp5)) :
    arr.blockB2 k η Nx Ny (r₁, a) (r₂, (c₂, b)) =
      arr.submatrixB12Zero k η Nx Ny 1 ((r₁ : ℤ) - (r₂ : ℤ)) a (c₂, b) :=
  blockB12_eq arr k η 1 r₁ r₂ a c₂ b

namespace NineComponentArrayMesh

/-- Horizontal panel $B_j^{[1]}(3)$ of $B_3$ (top margin `comp6` vs element row `j`). -/
@[expose]
noncomputable def blockB3Panel (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (j : Fin Ny) :
    Matrix (Fin Nx × Fin (arr.numEdges comp6)) (Fin Nx × Fin (arr.numEdges comp5)) ℂ :=
  Matrix.of fun p q ↦
    arr.partSubmatrix k η (ArrayPartBlock.top p.1) (ArrayPartBlock.elem j q.1) p.2 q.2

theorem blockB3Panel_def (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) (j : Fin Ny) :
    arr.blockB3Panel k η Nx Ny j = Matrix.of fun p q ↦
      arr.partSubmatrix k η (ArrayPartBlock.top p.1) (ArrayPartBlock.elem j q.1) p.2 q.2 :=
  rfl

@[simp, grind =]
theorem blockB3Panel_apply (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (j : Fin Ny) (c₁ c₂ : Fin Nx)
    (a : Fin (arr.numEdges comp6)) (b : Fin (arr.numEdges comp5)) :
    arr.blockB3Panel k η Nx Ny j (c₁, a) (c₂, b) =
      arr.partSubmatrix k η (ArrayPartBlock.top c₁) (ArrayPartBlock.elem j c₂) a b :=
  rfl

/-- Horizontal panel $B_j^{[1]}(4)$ of $B_4$ (bottom margin `comp4` vs element row `j`). -/
@[expose]
noncomputable def blockB4Panel (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (j : Fin Ny) :
    Matrix (Fin Nx × Fin (arr.numEdges comp4)) (Fin Nx × Fin (arr.numEdges comp5)) ℂ :=
  Matrix.of fun p q ↦
    arr.partSubmatrix k η (ArrayPartBlock.bottom p.1) (ArrayPartBlock.elem j q.1) p.2 q.2

theorem blockB4Panel_def (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) (j : Fin Ny) :
    arr.blockB4Panel k η Nx Ny j = Matrix.of fun p q ↦
      arr.partSubmatrix k η (ArrayPartBlock.bottom p.1) (ArrayPartBlock.elem j q.1) p.2 q.2 :=
  rfl

@[simp, grind =]
theorem blockB4Panel_apply (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (j : Fin Ny) (c₁ c₂ : Fin Nx)
    (a : Fin (arr.numEdges comp4)) (b : Fin (arr.numEdges comp5)) :
    arr.blockB4Panel k η Nx Ny j (c₁, a) (c₂, b) =
      arr.partSubmatrix k η (ArrayPartBlock.bottom c₁) (ArrayPartBlock.elem j c₂) a b :=
  rfl

end NineComponentArrayMesh

/-- **Block Toeplitz Property of $B_3$ Panels**: for each `j : Fin Ny`,
`arr.blockB3Panel k η Nx Ny j` is `Fin Nx`-block Toeplitz. -/
theorem isBlockToeplitz_blockB3Panel (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (j : Fin Ny) :
    Matrix.IsBlockToeplitz (arr.blockB3Panel k η Nx Ny j) := by
  intro c₁ c₂ c₁' c₂' a b heq
  simp only [NineComponentArrayMesh.blockB3Panel_apply]
  refine partSubmatrix_apply_eq_of_gridDiff_eq arr k η
    (ArrayPartBlock.top c₁) (ArrayPartBlock.elem j c₂)
    (ArrayPartBlock.top c₁') (ArrayPartBlock.elem j c₂')
    rfl rfl ?_ rfl a b a b rfl rfl
  simp only [partCol_top, partCol_elem]
  omega

/-- **Block Toeplitz Property of $B_4$ Panels**: for each `j : Fin Ny`,
`arr.blockB4Panel k η Nx Ny j` is `Fin Nx`-block Toeplitz. -/
theorem isBlockToeplitz_blockB4Panel (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (j : Fin Ny) :
    Matrix.IsBlockToeplitz (arr.blockB4Panel k η Nx Ny j) := by
  intro c₁ c₂ c₁' c₂' a b heq
  simp only [NineComponentArrayMesh.blockB4Panel_apply]
  refine partSubmatrix_apply_eq_of_gridDiff_eq arr k η
    (ArrayPartBlock.bottom c₁) (ArrayPartBlock.elem j c₂)
    (ArrayPartBlock.bottom c₁') (ArrayPartBlock.elem j c₂')
    rfl rfl ?_ rfl a b a b rfl rfl
  simp only [partCol_bottom, partCol_elem]
  omega

/-- Structured part selector for $B_3$ (`i = 0`, top) and $B_4$ (`i = 1`, bottom). -/
@[expose]
def b34Part (Nx Ny : ℕ) (i : Fin 2) (c : Fin Nx) : ArrayPartBlock Nx Ny :=
  match i with
  | ⟨0, _⟩ => ArrayPartBlock.top c
  | ⟨1, _⟩ => ArrayPartBlock.bottom c

/-- Unfolding lemma for `b34Part`. -/
theorem b34Part_def (Nx Ny : ℕ) (i : Fin 2) (c : Fin Nx) :
    b34Part Nx Ny i c =
      match i with
      | ⟨0, _⟩ => ArrayPartBlock.top c
      | ⟨1, _⟩ => ArrayPartBlock.bottom c :=
  rfl

@[simp]
theorem partComp_b34Part {Nx Ny : ℕ} (i : Fin 2) (c : Fin Nx) :
    partComp (b34Part Nx Ny i c) = b34Comp i := by
  fin_cases i <;> rfl

@[simp]
theorem partCol_b34Part {Nx Ny : ℕ} (i : Fin 2) (c : Fin Nx) :
    partCol (b34Part Nx Ny i c) = ⟨c.val + 1, by omega⟩ := by
  fin_cases i <;> rfl

@[simp]
theorem partRow_b34Part {Nx Ny : ℕ} (i : Fin 2) (c : Fin Nx) :
    partRow (b34Part Nx Ny i c) = if i = 0 then ⟨Ny + 1, by omega⟩ else 0 := by
  fin_cases i <;> rfl

private lemma partIndex1_b34Part {Nx Ny : ℕ} (i : Fin 2) (c : Fin Nx) :
    partIndex1 (b34Part Nx Ny i c) = Nx * Ny + 2 * Ny + i.val * Nx + c.val + 1 := by
  rw [partIndex1_def]
  fin_cases i
  · simp [b34Part]
  · simp [b34Part]

/-- Submatrix generator $B_m^{[0]}(i, j) = Z_{p, q}$ for $B_3$ (`i = 0`) and $B_4$ (`i = 1`),
panel `j : ℕ`, and column offset `m : ℤ`, where
$p = N_x N_y + 2 N_y + i N_x + (|m| + m)/2 + 1$ and $q = j N_x + 1 + (|m| - m)/2$.
Evaluating at `m = 0` gives the repaired diagonal $B_0^{[0]}(i, j)$. -/
@[expose]
noncomputable def NineComponentArrayMesh.submatrixB34Zero (arr : NineComponentArrayMesh)
    (k η : ℝ) (Nx Ny : ℕ) (i : Fin 2) (j : ℕ) (m : ℤ) :
    Matrix (Fin (arr.numEdges (b34Comp i))) (Fin (arr.numEdges comp5)) ℂ :=
  if h : j < Ny ∧ m.natAbs < Nx then
    reindexPartSubmatrix1 arr k η
      (Nx * Ny + 2 * Ny + i.val * Nx + (m.natAbs + m).toNat / 2 + 1)
      (j * Nx + 1 + (m.natAbs - m).toNat / 2)
      (b34Part Nx Ny i ⟨(m.natAbs + m).toNat / 2, (int_pos_neg_lt h.2).1⟩)
      (ArrayPartBlock.elem ⟨j, h.1⟩ ⟨(m.natAbs - m).toNat / 2, (int_pos_neg_lt h.2).2⟩)
      (by rw [partIndex1_b34Part]) (by rw [partIndex1_def]; simp; omega)
      (partComp_b34Part i _) rfl
  else
    0

theorem NineComponentArrayMesh.submatrixB34_0_eq_partSubmatrix (arr : NineComponentArrayMesh)
    (k η : ℝ) {Nx Ny j : ℕ} (i : Fin 2) {m : ℤ} (hj : j < Ny) (hm : m.natAbs < Nx) :
    arr.submatrixB34Zero k η Nx Ny i j m =
      Matrix.reindex (finCongr (congrArg arr.numEdges (partComp_b34Part i _))) (Equiv.refl _)
        (arr.partSubmatrix k η
          (b34Part Nx Ny i ⟨(m.natAbs + m).toNat / 2, (int_pos_neg_lt hm).1⟩)
          (ArrayPartBlock.elem ⟨j, hj⟩ ⟨(m.natAbs - m).toNat / 2, (int_pos_neg_lt hm).2⟩)) := by
  rw [NineComponentArrayMesh.submatrixB34Zero, dite_eq_left_of_eq_true (eq_true ⟨hj, hm⟩)]
  ext a b
  simp only [Matrix.reindex_apply, finCongr_symm, Equiv.refl_symm]
  apply reindexPartSubmatrix1_apply
  · simp
  · rfl

private lemma blockB34_eq (arr : NineComponentArrayMesh) (k η : ℝ) {Nx Ny : ℕ}
    (i : Fin 2) (j : Fin Ny) (c₁ c₂ : Fin Nx)
    (a : Fin (arr.numEdges (b34Comp i))) (b : Fin (arr.numEdges comp5)) :
    arr.partSubmatrix k η (b34Part Nx Ny i c₁) (ArrayPartBlock.elem j c₂)
        ((finCongr (congrArg arr.numEdges (partComp_b34Part i c₁))).symm a) b =
      arr.submatrixB34Zero k η Nx Ny i j ((c₁ : ℤ) - (c₂ : ℤ)) a b := by
  have hm : ((c₁ : ℤ) - (c₂ : ℤ)).natAbs < Nx := by
    have hc₁ := c₁.isLt; have hc₂ := c₂.isLt; omega
  rw [arr.submatrixB34_0_eq_partSubmatrix k η i j.isLt hm]
  simp only [Matrix.reindex_apply, finCongr_symm, Equiv.refl_symm]
  apply partSubmatrix_apply_eq_of_gridDiff_eq
  · fin_cases i <;> rfl
  · rfl
  · rw [partCol_b34Part, partCol_b34Part, partCol_elem, partCol_elem]
    dsimp
    have hsub := int_pos_sub_neg ((c₁ : ℤ) - (c₂ : ℤ))
    omega
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · rfl

/-- Entrywise characterization of panel `j` of $B_3$ via `submatrixB34Zero` (with repaired
main diagonal `m = 0`). -/
theorem blockB3Panel_eq_submatrixB34_0 (arr : NineComponentArrayMesh) (k η : ℝ) {Nx Ny : ℕ}
    (j : Fin Ny) (c₁ c₂ : Fin Nx)
    (a : Fin (arr.numEdges comp6)) (b : Fin (arr.numEdges comp5)) :
    arr.blockB3Panel k η Nx Ny j (c₁, a) (c₂, b) =
      arr.submatrixB34Zero k η Nx Ny 0 j ((c₁ : ℤ) - (c₂ : ℤ)) a b :=
  blockB34_eq arr k η 0 j c₁ c₂ a b

/-- Entrywise characterization of panel `j` of $B_4$ via `submatrixB34Zero` (with repaired
main diagonal `m = 0`). -/
theorem blockB4Panel_eq_submatrixB34_0 (arr : NineComponentArrayMesh) (k η : ℝ) {Nx Ny : ℕ}
    (j : Fin Ny) (c₁ c₂ : Fin Nx)
    (a : Fin (arr.numEdges comp4)) (b : Fin (arr.numEdges comp5)) :
    arr.blockB4Panel k η Nx Ny j (c₁, a) (c₂, b) =
      arr.submatrixB34Zero k η Nx Ny 1 j ((c₁ : ℤ) - (c₂ : ℤ)) a b :=
  blockB34_eq arr k η 1 j c₁ c₂ a b

namespace NineComponentArrayMesh

/-- Full top-margin-to-element block $B_3$ (component `comp6` vs `comp5`). -/
@[expose]
noncomputable def blockB3 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix (Fin Nx × Fin (arr.numEdges comp6))
      (Fin Ny × (Fin Nx × Fin (arr.numEdges comp5))) ℂ :=
  Matrix.of fun p q ↦ arr.blockB3Panel k η Nx Ny q.1 p q.2

/-- Full bottom-margin-to-element block $B_4$ (component `comp4` vs `comp5`). -/
@[expose]
noncomputable def blockB4 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix (Fin Nx × Fin (arr.numEdges comp4))
      (Fin Ny × (Fin Nx × Fin (arr.numEdges comp5))) ℂ :=
  Matrix.of fun p q ↦ arr.blockB4Panel k η Nx Ny q.1 p q.2

/-- Top-left-corner-to-element block $B_5$ (component `comp3` vs `comp5`). -/
@[expose]
noncomputable def blockB5 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix (Fin (arr.numEdges comp3)) (Fin Ny × (Fin Nx × Fin (arr.numEdges comp5))) ℂ :=
  Matrix.of fun a q ↦
    arr.partSubmatrix k η ArrayPartBlock.topLeft (ArrayPartBlock.elem q.1 q.2.1) a q.2.2

/-- Top-right-corner-to-element block $B_6$ (component `comp9` vs `comp5`). -/
@[expose]
noncomputable def blockB6 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix (Fin (arr.numEdges comp9)) (Fin Ny × (Fin Nx × Fin (arr.numEdges comp5))) ℂ :=
  Matrix.of fun a q ↦
    arr.partSubmatrix k η ArrayPartBlock.topRight (ArrayPartBlock.elem q.1 q.2.1) a q.2.2

/-- Bottom-left-corner-to-element block $B_7$ (component `comp1` vs `comp5`). -/
@[expose]
noncomputable def blockB7 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix (Fin (arr.numEdges comp1)) (Fin Ny × (Fin Nx × Fin (arr.numEdges comp5))) ℂ :=
  Matrix.of fun a q ↦
    arr.partSubmatrix k η ArrayPartBlock.bottomLeft (ArrayPartBlock.elem q.1 q.2.1) a q.2.2

/-- Bottom-right-corner-to-element block $B_8$ (component `comp7` vs `comp5`). -/
@[expose]
noncomputable def blockB8 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix (Fin (arr.numEdges comp7)) (Fin Ny × (Fin Nx × Fin (arr.numEdges comp5))) ℂ :=
  Matrix.of fun a q ↦
    arr.partSubmatrix k η ArrayPartBlock.bottomRight (ArrayPartBlock.elem q.1 q.2.1) a q.2.2

end NineComponentArrayMesh

/-! ### Section 4: Block Toeplitz Structure of Matrix $C$ -/

/-- Corner array part selector (`0: topLeft, 1: topRight, 2: bottomLeft, 3: bottomRight`). -/
@[expose]
def cornerPart (Nx Ny : ℕ) : Fin 4 → ArrayPartBlock Nx Ny
  | ⟨0, _⟩ => ArrayPartBlock.topLeft
  | ⟨1, _⟩ => ArrayPartBlock.topRight
  | ⟨2, _⟩ => ArrayPartBlock.bottomLeft
  | ⟨3, _⟩ => ArrayPartBlock.bottomRight

/-- Corner component index selector (`0: comp3, 1: comp9, 2: comp1, 3: comp7`). -/
@[expose]
def cornerComp : Fin 4 → Fin 9
  | ⟨0, _⟩ => comp3
  | ⟨1, _⟩ => comp9
  | ⟨2, _⟩ => comp1
  | ⟨3, _⟩ => comp7

@[simp]
theorem partComp_cornerPart {Nx Ny : ℕ} (k : Fin 4) :
    partComp (cornerPart Nx Ny k) = cornerComp k := by
  fin_cases k <;> rfl

/-- Scalar edge index type for each of the five margin groups `i : Fin 5` of matrix $C$:
`0` (left, `comp2`), `1` (right, `comp8`), `2` (top, `comp6`), `3` (bottom, `comp4`),
and `4` (four corners `comp3, comp9, comp1, comp7`). -/
@[expose]
def MarginGroupIdx (arr : NineComponentArrayMesh) (Nx Ny : ℕ) : Fin 5 → Type
  | ⟨0, _⟩ => Fin Ny × Fin (arr.numEdges comp2)
  | ⟨1, _⟩ => Fin Ny × Fin (arr.numEdges comp8)
  | ⟨2, _⟩ => Fin Nx × Fin (arr.numEdges comp6)
  | ⟨3, _⟩ => Fin Nx × Fin (arr.numEdges comp4)
  | ⟨4, _⟩ => Σ k : Fin 4, Fin (arr.numEdges (cornerComp k))

/-- Structured array part associated with an element `x : MarginGroupIdx arr Nx Ny i`. -/
@[expose]
def marginGroupPart (arr : NineComponentArrayMesh) (Nx Ny : ℕ) :
    (i : Fin 5) → MarginGroupIdx arr Nx Ny i → ArrayPartBlock Nx Ny
  | ⟨0, _⟩, ⟨r, _⟩ => ArrayPartBlock.left r
  | ⟨1, _⟩, ⟨r, _⟩ => ArrayPartBlock.right r
  | ⟨2, _⟩, ⟨c, _⟩ => ArrayPartBlock.top c
  | ⟨3, _⟩, ⟨c, _⟩ => ArrayPartBlock.bottom c
  | ⟨4, _⟩, ⟨k, _⟩ => cornerPart Nx Ny k

/-- Local edge index in `Fin (arr.numEdges (partComp (marginGroupPart arr Nx Ny i x)))`. -/
@[expose]
def marginGroupEdge (arr : NineComponentArrayMesh) (Nx Ny : ℕ) :
    (i : Fin 5) → (x : MarginGroupIdx arr Nx Ny i) →
      Fin (arr.numEdges (partComp (marginGroupPart arr Nx Ny i x)))
  | ⟨0, _⟩, ⟨_, a⟩ => a
  | ⟨1, _⟩, ⟨_, a⟩ => a
  | ⟨2, _⟩, ⟨_, a⟩ => a
  | ⟨3, _⟩, ⟨_, a⟩ => a
  | ⟨4, _⟩, ⟨k, a⟩ => (finCongr (congrArg arr.numEdges (partComp_cornerPart k))).symm a

namespace NineComponentArrayMesh

/-- Margin-to-margin interaction submatrix $C_{ij}$ for margin groups `i, j : Fin 5`. -/
@[expose]
noncomputable def blockC (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) (i j : Fin 5) :
    Matrix (MarginGroupIdx arr Nx Ny i) (MarginGroupIdx arr Nx Ny j) ℂ :=
  Matrix.of fun x y ↦
    arr.partSubmatrix k η (marginGroupPart arr Nx Ny i x) (marginGroupPart arr Nx Ny j y)
      (marginGroupEdge arr Nx Ny i x) (marginGroupEdge arr Nx Ny j y)

theorem blockC_def (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) (i j : Fin 5) :
    arr.blockC k η Nx Ny i j =
      Matrix.of fun x y ↦
        arr.partSubmatrix k η (marginGroupPart arr Nx Ny i x) (marginGroupPart arr Nx Ny j y)
          (marginGroupEdge arr Nx Ny i x) (marginGroupEdge arr Nx Ny j y) :=
  rfl

@[simp, grind =]
theorem blockC_apply (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) (i j : Fin 5)
    (x : MarginGroupIdx arr Nx Ny i) (y : MarginGroupIdx arr Nx Ny j) :
    arr.blockC k η Nx Ny i j x y =
      arr.partSubmatrix k η (marginGroupPart arr Nx Ny i x) (marginGroupPart arr Nx Ny j y)
        (marginGroupEdge arr Nx Ny i x) (marginGroupEdge arr Nx Ny j y) :=
  rfl

end NineComponentArrayMesh

/-- Margin-group index selector for left/right vertical margins (`0 ↦ 0`, `1 ↦ 1`). -/
@[expose]
def c12Group : Fin 2 → Fin 5
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

/-- Margin-group index selector for top/bottom horizontal margins (`0 ↦ 2`, `1 ↦ 3`). -/
@[expose]
def c34Group : Fin 2 → Fin 5
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3

/-- Canonical equivalence between `MarginGroupIdx arr Nx Ny (c12Group i)` and
`Fin Ny × Fin (arr.numEdges (b12Comp i))`. -/
@[expose]
def c12GroupEquiv (arr : NineComponentArrayMesh) (Nx Ny : ℕ) :
    (i : Fin 2) → MarginGroupIdx arr Nx Ny (c12Group i) ≃
      Fin Ny × Fin (arr.numEdges (b12Comp i))
  | ⟨0, _⟩ => Equiv.refl _
  | ⟨1, _⟩ => Equiv.refl _

/-- Canonical equivalence between `MarginGroupIdx arr Nx Ny (c34Group i)` and
`Fin Nx × Fin (arr.numEdges (b34Comp i))`. -/
@[expose]
def c34GroupEquiv (arr : NineComponentArrayMesh) (Nx Ny : ℕ) :
    (i : Fin 2) → MarginGroupIdx arr Nx Ny (c34Group i) ≃
      Fin Nx × Fin (arr.numEdges (b34Comp i))
  | ⟨0, _⟩ => Equiv.refl _
  | ⟨1, _⟩ => Equiv.refl _

private lemma marginGroupPart_c12 (arr : NineComponentArrayMesh) (Nx Ny : ℕ)
    (i : Fin 2) (r : Fin Ny) (a : Fin (arr.numEdges (b12Comp i))) :
    marginGroupPart arr Nx Ny (c12Group i) ((c12GroupEquiv arr Nx Ny i).symm (r, a)) =
      b12Part Nx Ny i r := by
  fin_cases i <;> rfl

private lemma marginGroupPart_c34 (arr : NineComponentArrayMesh) (Nx Ny : ℕ)
    (i : Fin 2) (c : Fin Nx) (a : Fin (arr.numEdges (b34Comp i))) :
    marginGroupPart arr Nx Ny (c34Group i) ((c34GroupEquiv arr Nx Ny i).symm (c, a)) =
      b34Part Nx Ny i c := by
  fin_cases i <;> rfl

private lemma isBlockToeplitz_C_lr (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (i j : Fin 2) :
    Matrix.IsBlockToeplitz (Matrix.reindex (c12GroupEquiv arr Nx Ny i)
      (c12GroupEquiv arr Nx Ny j) (arr.blockC k η Nx Ny (c12Group i) (c12Group j))) := by
  intro r₁ r₂ r₁' r₂' a b heq
  simp only [Matrix.reindex_apply]
  apply partSubmatrix_apply_eq_of_gridDiff_eq
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl
  · rw [marginGroupPart_c12, marginGroupPart_c12, marginGroupPart_c12, marginGroupPart_c12]
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl

/-- **Block Toeplitz Property of $C_{11}$**: `arr.blockC k η Nx Ny 0 0` is `Fin Ny`-block
Toeplitz. -/
theorem isBlockToeplitz_C11 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix.IsBlockToeplitz (arr.blockC k η Nx Ny 0 0) :=
  isBlockToeplitz_C_lr arr k η Nx Ny 0 0

/-- **Block Toeplitz Property of $C_{21}$**: `arr.blockC k η Nx Ny 1 0` is `Fin Ny`-block
Toeplitz. -/
theorem isBlockToeplitz_C21 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix.IsBlockToeplitz (arr.blockC k η Nx Ny 1 0) :=
  isBlockToeplitz_C_lr arr k η Nx Ny 1 0

/-- **Block Toeplitz Property of $C_{22}$**: `arr.blockC k η Nx Ny 1 1` is `Fin Ny`-block
Toeplitz. -/
theorem isBlockToeplitz_C22 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix.IsBlockToeplitz (arr.blockC k η Nx Ny 1 1) :=
  isBlockToeplitz_C_lr arr k η Nx Ny 1 1

/-- Generator submatrix $C_m^{[0]}(i, j) = Z_{p + (|m| + m)/2,\; q + (|m| - m)/2}$ for
left/right vertical margin groups `i, j : Fin 2` (`0 ↦ left`, `1 ↦ right`), where
$p = N_x N_y + i N_y + 1$ and $q = N_x N_y + j N_y + 1$. -/
@[expose]
noncomputable def NineComponentArrayMesh.submatrixC123Zero (arr : NineComponentArrayMesh)
    (k η : ℝ) (Nx Ny : ℕ) (i j : Fin 2) (m : ℤ) :
    Matrix (Fin (arr.numEdges (b12Comp i))) (Fin (arr.numEdges (b12Comp j))) ℂ :=
  if h : m.natAbs < Ny then
    reindexPartSubmatrix1 arr k η
      (Nx * Ny + i.val * Ny + 1 + (m.natAbs + m).toNat / 2)
      (Nx * Ny + j.val * Ny + 1 + (m.natAbs - m).toNat / 2)
      (b12Part Nx Ny i ⟨(m.natAbs + m).toNat / 2, (int_pos_neg_lt h).1⟩)
      (b12Part Nx Ny j ⟨(m.natAbs - m).toNat / 2, (int_pos_neg_lt h).2⟩)
      (by rw [partIndex1_b12Part]; dsimp; omega)
      (by rw [partIndex1_b12Part]; dsimp; omega)
      (partComp_b12Part i _) (partComp_b12Part j _)
  else
    0

theorem NineComponentArrayMesh.submatrixC123_0_eq_partSubmatrix (arr : NineComponentArrayMesh)
    (k η : ℝ) {Nx Ny : ℕ} (i j : Fin 2) {m : ℤ} (hm : m.natAbs < Ny) :
    arr.submatrixC123Zero k η Nx Ny i j m =
      Matrix.reindex (finCongr (congrArg arr.numEdges (partComp_b12Part i _)))
        (finCongr (congrArg arr.numEdges (partComp_b12Part j _)))
        (arr.partSubmatrix k η
          (b12Part Nx Ny i ⟨(m.natAbs + m).toNat / 2, (int_pos_neg_lt hm).1⟩)
          (b12Part Nx Ny j ⟨(m.natAbs - m).toNat / 2, (int_pos_neg_lt hm).2⟩)) := by
  rw [NineComponentArrayMesh.submatrixC123Zero, dite_eq_left_of_eq_true (eq_true hm)]
  ext a b
  simp only [Matrix.reindex_apply, finCongr_symm]
  apply (reindexPartSubmatrix1_apply arr)
  · simp
  · simp

/-- Entrywise characterization of $C_{11}, C_{12}, C_{21}, C_{22}$ via `submatrixC123Zero`. -/
theorem blockC123_eq_submatrixC123_0 (arr : NineComponentArrayMesh) (k η : ℝ) {Nx Ny : ℕ}
    (i j : Fin 2) (r₁ r₂ : Fin Ny)
    (a : Fin (arr.numEdges (b12Comp i))) (b : Fin (arr.numEdges (b12Comp j))) :
    arr.blockC k η Nx Ny (c12Group i) (c12Group j)
        ((c12GroupEquiv arr Nx Ny i).symm (r₁, a))
        ((c12GroupEquiv arr Nx Ny j).symm (r₂, b)) =
      arr.submatrixC123Zero k η Nx Ny i j ((r₁ : ℤ) - (r₂ : ℤ)) a b := by
  have hm : ((r₁ : ℤ) - (r₂ : ℤ)).natAbs < Ny := by
    have hr₁ := r₁.isLt; have hr₂ := r₂.isLt; omega
  rw [NineComponentArrayMesh.blockC_apply,
    arr.submatrixC123_0_eq_partSubmatrix k η i j hm]
  simp only [Matrix.reindex_apply, finCongr_symm]
  apply partSubmatrix_apply_eq_of_gridDiff_eq
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl
  · rw [marginGroupPart_c12, marginGroupPart_c12, partRow_b12Part, partRow_b12Part,
      partRow_b12Part, partRow_b12Part]
    dsimp
    have hsub := int_pos_sub_neg ((r₁ : ℤ) - (r₂ : ℤ))
    omega
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl

private lemma isBlockToeplitz_C_tb (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ)
    (i j : Fin 2) :
    Matrix.IsBlockToeplitz (Matrix.reindex (c34GroupEquiv arr Nx Ny i)
      (c34GroupEquiv arr Nx Ny j) (arr.blockC k η Nx Ny (c34Group i) (c34Group j))) := by
  intro c₁ c₂ c₁' c₂' a b heq
  simp only [Matrix.reindex_apply]
  apply partSubmatrix_apply_eq_of_gridDiff_eq
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
  · rw [marginGroupPart_c34, marginGroupPart_c34, marginGroupPart_c34, marginGroupPart_c34]
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl

/-- **Block Toeplitz Property of $C_{33}$**: `arr.blockC k η Nx Ny 2 2` is `Fin Nx`-block
Toeplitz. -/
theorem isBlockToeplitz_C33 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix.IsBlockToeplitz (arr.blockC k η Nx Ny 2 2) :=
  isBlockToeplitz_C_tb arr k η Nx Ny 0 0

/-- **Block Toeplitz Property of $C_{43}$**: `arr.blockC k η Nx Ny 3 2` is `Fin Nx`-block
Toeplitz. -/
theorem isBlockToeplitz_C43 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix.IsBlockToeplitz (arr.blockC k η Nx Ny 3 2) :=
  isBlockToeplitz_C_tb arr k η Nx Ny 1 0

/-- **Block Toeplitz Property of $C_{44}$**: `arr.blockC k η Nx Ny 3 3` is `Fin Nx`-block
Toeplitz. -/
theorem isBlockToeplitz_C44 (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) :
    Matrix.IsBlockToeplitz (arr.blockC k η Nx Ny 3 3) :=
  isBlockToeplitz_C_tb arr k η Nx Ny 1 1

/-- Generator submatrix $C_m^{[0]}(i, j) = Z_{p + (|m| + m)/2,\; q + (|m| - m)/2}$ for
top/bottom horizontal margin groups `i, j : Fin 2` (`0 ↦ top`, `1 ↦ bottom`), where
$p = N_x N_y + 2 N_y + i N_x + 1$ and $q = N_x N_y + 2 N_y + j N_x + 1$. -/
@[expose]
noncomputable def NineComponentArrayMesh.submatrixC456Zero (arr : NineComponentArrayMesh)
    (k η : ℝ) (Nx Ny : ℕ) (i j : Fin 2) (m : ℤ) :
    Matrix (Fin (arr.numEdges (b34Comp i))) (Fin (arr.numEdges (b34Comp j))) ℂ :=
  if h : m.natAbs < Nx then
    reindexPartSubmatrix1 arr k η
      (Nx * Ny + 2 * Ny + i.val * Nx + 1 + (m.natAbs + m).toNat / 2)
      (Nx * Ny + 2 * Ny + j.val * Nx + 1 + (m.natAbs - m).toNat / 2)
      (b34Part Nx Ny i ⟨(m.natAbs + m).toNat / 2, (int_pos_neg_lt h).1⟩)
      (b34Part Nx Ny j ⟨(m.natAbs - m).toNat / 2, (int_pos_neg_lt h).2⟩)
      (by rw [partIndex1_b34Part]; dsimp; omega)
      (by rw [partIndex1_b34Part]; dsimp; omega)
      (partComp_b34Part i _) (partComp_b34Part j _)
  else
    0

theorem NineComponentArrayMesh.submatrixC456_0_eq_partSubmatrix (arr : NineComponentArrayMesh)
    (k η : ℝ) {Nx Ny : ℕ} (i j : Fin 2) {m : ℤ} (hm : m.natAbs < Nx) :
    arr.submatrixC456Zero k η Nx Ny i j m =
      Matrix.reindex (finCongr (congrArg arr.numEdges (partComp_b34Part i _)))
        (finCongr (congrArg arr.numEdges (partComp_b34Part j _)))
        (arr.partSubmatrix k η
          (b34Part Nx Ny i ⟨(m.natAbs + m).toNat / 2, (int_pos_neg_lt hm).1⟩)
          (b34Part Nx Ny j ⟨(m.natAbs - m).toNat / 2, (int_pos_neg_lt hm).2⟩)) := by
  rw [NineComponentArrayMesh.submatrixC456Zero, dite_eq_left_of_eq_true (eq_true hm)]
  ext a b
  simp only [Matrix.reindex_apply, finCongr_symm]
  apply (reindexPartSubmatrix1_apply arr)
  · simp
  · simp

/-- Entrywise characterization of $C_{33}, C_{34}, C_{43}, C_{44}$ via `submatrixC456Zero`. -/
theorem blockC456_eq_submatrixC456_0 (arr : NineComponentArrayMesh) (k η : ℝ) {Nx Ny : ℕ}
    (i j : Fin 2) (c₁ c₂ : Fin Nx)
    (a : Fin (arr.numEdges (b34Comp i))) (b : Fin (arr.numEdges (b34Comp j))) :
    arr.blockC k η Nx Ny (c34Group i) (c34Group j)
        ((c34GroupEquiv arr Nx Ny i).symm (c₁, a))
        ((c34GroupEquiv arr Nx Ny j).symm (c₂, b)) =
      arr.submatrixC456Zero k η Nx Ny i j ((c₁ : ℤ) - (c₂ : ℤ)) a b := by
  have hm : ((c₁ : ℤ) - (c₂ : ℤ)).natAbs < Nx := by
    have hc₁ := c₁.isLt; have hc₂ := c₂.isLt; omega
  rw [NineComponentArrayMesh.blockC_apply,
    arr.submatrixC456_0_eq_partSubmatrix k η i j hm]
  simp only [Matrix.reindex_apply, finCongr_symm]
  apply partSubmatrix_apply_eq_of_gridDiff_eq
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
  · rw [marginGroupPart_c34, marginGroupPart_c34, partCol_b34Part, partCol_b34Part,
      partCol_b34Part, partCol_b34Part]
    dsimp
    have hsub := int_pos_sub_neg ((c₁ : ℤ) - (c₂ : ℤ))
    omega
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl

/-- **Block Reciprocity of $C$**: $(C_{ji})^T = C_{ij}$ for all margin groups `i, j : Fin 5`
unconditionally. -/
theorem C_transpose (arr : NineComponentArrayMesh) (k η : ℝ) (Nx Ny : ℕ) (i j : Fin 5) :
    (arr.blockC k η Nx Ny j i)ᵀ = arr.blockC k η Nx Ny i j := by
  ext x y
  simp only [Matrix.transpose_apply, NineComponentArrayMesh.blockC_apply,
    NineComponentArrayMesh.partSubmatrix_apply]
  exact (efieImpedance_symm k η
    (arr.partRWG (marginGroupPart arr Nx Ny i x) (marginGroupEdge arr Nx Ny i x))
    (arr.partRWG (marginGroupPart arr Nx Ny j y) (marginGroupEdge arr Nx Ny j y))).symm

end Papers.arxiv_2506_04710

end
