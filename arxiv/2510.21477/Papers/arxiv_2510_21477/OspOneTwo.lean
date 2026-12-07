module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junseo Ko, "Odd nilpotent element and
   \mathfrak{osp}(1|2)-subalgebra in \mathfrak{gl}(m|n)", arXiv:2510.21477 (v2),
   https://arxiv.org/abs/2510.21477v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21477.ClassicalSuperalgebras

/-!
# Canonical 5-Generator Model of $\mathfrak{osp}(1|2)$

Canonical matrix/endomorphism realization of the ortho-symplectic Lie superalgebra
$\mathfrak{osp}(1|2)$ on $K^{1|2}$, its five defining generators `{H, E, F, e, f}`, linear
independence, and Lie superbracket presentation.

## Main declarations

- `Papers.arxiv_2510_21477.OspOneTwoVec`,
  `Papers.arxiv_2510_21477.ospOneTwoSubalgebra`: canonical carrier $\mathfrak{osp}(1|2)_K$
  inside `End K (OspOneTwoVec K)`.
- `Papers.arxiv_2510_21477.ospOneTwo_generators_mem`,
  `Papers.arxiv_2510_21477.ospOneTwo_relations`,
  `Papers.arxiv_2510_21477.ospOneTwo_linearIndependent`,
  `Papers.arxiv_2510_21477.ospOneTwoGenerators_span_eq_ospOneTwo`,
  `Papers.arxiv_2510_21477.lieSpan_ospOneTwoGenerators_eq`: linear basis and Lie superbracket
  generators of $\mathfrak{osp}(1|2)_K$.

## Source correspondence

- `main.tex` (Section 4.1, lines 878–885).
-/

public section

namespace Papers.arxiv_2510_21477

open Superalgebra LieSuperalgebra Matrix

section OspOneTwoModel

variable (K : Type*) [CommRing K]

/-- Standard superspace underlying $\mathfrak{osp}(1|2)$: `K^{1|2}` realized as
`((Fin 0 ⊕ Fin 0) ⊕ Fin 1) × (Fin 1 ⊕ Fin 1)` over `K`. -/
abbrev OspOneTwoVec : Type _ :=
  (((Fin 0 ⊕ Fin 0) ⊕ Fin 1) → K) × ((Fin 1 ⊕ Fin 1) → K)

/-- Canonical grading on `OspOneTwoVec K`. -/
abbrev ospOneTwoVecGrading : ZMod 2 → Submodule K (OspOneTwoVec K) :=
  prodGrading K (((Fin 0 ⊕ Fin 0) ⊕ Fin 1) → K) ((Fin 1 ⊕ Fin 1) → K)

/-- Canonical Lie superalgebra carrier $\mathfrak{osp}(1|2)_K$ as `ospSubalgebra` inside
$\mathrm{End}_K(K^{1|2})$. -/
noncomputable def ospOneTwoSubalgebra :
    LieSuperalgebra.Subalgebra K
      (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
        (ospOneTwoVecGrading K) (ospOneTwoVecGrading K)) :=
  ospSubalgebra (ospOneTwoVecGrading K) (ospOddBilin K 0 1)

/-- Definitional equation for `ospOneTwoSubalgebra K`. -/
theorem ospOneTwoSubalgebra_def :
    ospOneTwoSubalgebra K =
      ospSubalgebra (ospOneTwoVecGrading K) (ospOddBilin K 0 1) := by
  rfl

/-- Index type `((Fin 0 ⊕ Fin 0) ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)` of $\mathfrak{osp}(1|2)$ matrices. -/
abbrev OspIdx : Type := ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)

private def ospMatToEnd (M : Matrix OspIdx OspIdx K) :
    _root_.Module.End K (OspOneTwoVec K) :=
  glMatrixEquivEnd K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1) M

private def ospIdxEquiv : OspIdx ≃ Fin 3 where
  toFun
    | Sum.inl (Sum.inr 0) => 0
    | Sum.inr (Sum.inl 0) => 1
    | Sum.inr (Sum.inr 0) => 2
  invFun
    | 0 => Sum.inl (Sum.inr 0)
    | 1 => Sum.inr (Sum.inl 0)
    | 2 => Sum.inr (Sum.inr 0)
  left_inv := by
    rintro (((⟨_, hi⟩ | ⟨_, hi⟩) | ⟨i, hi⟩) | (⟨i, hi⟩ | ⟨i, hi⟩)) <;>
      first | exact absurd hi (by omega) | simp [Fin.eq_zero]
  right_inv i := by fin_cases i <;> rfl

private def ospH3 : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ match i, j with | 1, 1 => 1 | 2, 2 => -1 | _, _ => 0

private def ospE3 : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ match i, j with | 1, 2 => 1 | _, _ => 0

private def ospF3 : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ match i, j with | 2, 1 => 1 | _, _ => 0

private def ospOddE3 : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 2 => 1 | 1, 0 => 1 | _, _ => 0

private def ospOddF3 : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 2, 0 => 1 | _, _ => 0

/-- Standard semisimple generator `H` of $\mathfrak{osp}(1|2)$: `diag(0, 1, -1)`. -/
def ospOneTwoHMat : Matrix OspIdx OspIdx K :=
  Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm (ospH3 K)

/-- Standard even raising generator `E` of $\mathfrak{osp}(1|2)$: `E_{1,2}`. -/
def ospOneTwoEMat : Matrix OspIdx OspIdx K :=
  Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm (ospE3 K)

/-- Standard even lowering generator `F` of $\mathfrak{osp}(1|2)$: `E_{2,1}`. -/
def ospOneTwoFMat : Matrix OspIdx OspIdx K :=
  Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm (ospF3 K)

/-- Standard odd raising generator `e` of $\mathfrak{osp}(1|2)$: `E_{0,2} + E_{1,0}`. -/
def ospOneTwoOddEMat : Matrix OspIdx OspIdx K :=
  Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm (ospOddE3 K)

/-- Standard odd lowering generator `f` of $\mathfrak{osp}(1|2)$: `E_{2,0} - E_{0,1}`. -/
def ospOneTwoOddFMat : Matrix OspIdx OspIdx K :=
  Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm (ospOddF3 K)

/-- Canonical `H` generator in `ospOneTwoSubalgebra K`. -/
def ospOneTwoH : _root_.Module.End K (OspOneTwoVec K) := ospMatToEnd K (ospOneTwoHMat K)

/-- Canonical `E` generator in `ospOneTwoSubalgebra K`. -/
def ospOneTwoE : _root_.Module.End K (OspOneTwoVec K) := ospMatToEnd K (ospOneTwoEMat K)

/-- Canonical `F` generator in `ospOneTwoSubalgebra K`. -/
def ospOneTwoF : _root_.Module.End K (OspOneTwoVec K) := ospMatToEnd K (ospOneTwoFMat K)

/-- Canonical odd `e` generator in `ospOneTwoSubalgebra K`. -/
def ospOneTwoOddE : _root_.Module.End K (OspOneTwoVec K) := ospMatToEnd K (ospOneTwoOddEMat K)

/-- Canonical odd `f` generator in `ospOneTwoSubalgebra K`. -/
def ospOneTwoOddF : _root_.Module.End K (OspOneTwoVec K) := ospMatToEnd K (ospOneTwoOddFMat K)

omit [CommRing K] in
private lemma reindex_fin3_entry_eq (A : Matrix (Fin 3) (Fin 3) K) (f : OspIdx → OspIdx → K)
    (h : ∀ i j : Fin 3, A i j = f (ospIdxEquiv.symm i) (ospIdxEquiv.symm j)) :
    Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm A = Matrix.of f := by
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm, h]
  simp only [Equiv.symm_apply_apply]

/-- Explicit matrix-entry definition of `ospOneTwoHMat K`. -/
theorem ospOneTwoHMat_def :
    ospOneTwoHMat K = Matrix.of fun i j : OspIdx ↦
      match i, j with
      | Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 0) => (1 : K)
      | Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 0) => (-1 : K)
      | _, _ => 0 :=
  reindex_fin3_entry_eq K (ospH3 K) _ fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ospH3, ospIdxEquiv]

/-- Entrywise evaluation of `ospOneTwoHMat K`. -/
@[simp] theorem ospOneTwoHMat_apply (i j : OspIdx) :
    ospOneTwoHMat K i j =
      match i, j with
      | Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 0) => (1 : K)
      | Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 0) => (-1 : K)
      | _, _ => 0 := by
  rw [ospOneTwoHMat_def, Matrix.of_apply]

/-- Explicit matrix-entry definition of `ospOneTwoEMat K`. -/
theorem ospOneTwoEMat_def :
    ospOneTwoEMat K = Matrix.of fun i j : OspIdx ↦
      match i, j with
      | Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 0) => (1 : K)
      | _, _ => 0 :=
  reindex_fin3_entry_eq K (ospE3 K) _ fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ospE3, ospIdxEquiv]

/-- Entrywise evaluation of `ospOneTwoEMat K`. -/
@[simp] theorem ospOneTwoEMat_apply (i j : OspIdx) :
    ospOneTwoEMat K i j =
      match i, j with
      | Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 0) => (1 : K)
      | _, _ => 0 := by
  rw [ospOneTwoEMat_def, Matrix.of_apply]

/-- Explicit matrix-entry definition of `ospOneTwoFMat K`. -/
theorem ospOneTwoFMat_def :
    ospOneTwoFMat K = Matrix.of fun i j : OspIdx ↦
      match i, j with
      | Sum.inr (Sum.inr 0), Sum.inr (Sum.inl 0) => (1 : K)
      | _, _ => 0 :=
  reindex_fin3_entry_eq K (ospF3 K) _ fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ospF3, ospIdxEquiv]

/-- Entrywise evaluation of `ospOneTwoFMat K`. -/
@[simp] theorem ospOneTwoFMat_apply (i j : OspIdx) :
    ospOneTwoFMat K i j =
      match i, j with
      | Sum.inr (Sum.inr 0), Sum.inr (Sum.inl 0) => (1 : K)
      | _, _ => 0 := by
  rw [ospOneTwoFMat_def, Matrix.of_apply]

/-- Explicit matrix-entry definition of `ospOneTwoOddEMat K`. -/
theorem ospOneTwoOddEMat_def :
    ospOneTwoOddEMat K = Matrix.of fun i j : OspIdx ↦
      match i, j with
      | Sum.inl (Sum.inr 0), Sum.inr (Sum.inr 0) => (1 : K)
      | Sum.inr (Sum.inl 0), Sum.inl (Sum.inr 0) => (1 : K)
      | _, _ => 0 :=
  reindex_fin3_entry_eq K (ospOddE3 K) _ fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ospOddE3, ospIdxEquiv]

/-- Entrywise evaluation of `ospOneTwoOddEMat K`. -/
@[simp] theorem ospOneTwoOddEMat_apply (i j : OspIdx) :
    ospOneTwoOddEMat K i j =
      match i, j with
      | Sum.inl (Sum.inr 0), Sum.inr (Sum.inr 0) => (1 : K)
      | Sum.inr (Sum.inl 0), Sum.inl (Sum.inr 0) => (1 : K)
      | _, _ => 0 := by
  rw [ospOneTwoOddEMat_def, Matrix.of_apply]

/-- Explicit matrix-entry definition of `ospOneTwoOddFMat K`. -/
theorem ospOneTwoOddFMat_def :
    ospOneTwoOddFMat K = Matrix.of fun i j : OspIdx ↦
      match i, j with
      | Sum.inl (Sum.inr 0), Sum.inr (Sum.inl 0) => (-1 : K)
      | Sum.inr (Sum.inr 0), Sum.inl (Sum.inr 0) => (1 : K)
      | _, _ => 0 :=
  reindex_fin3_entry_eq K (ospOddF3 K) _ fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ospOddF3, ospIdxEquiv]

/-- Entrywise evaluation of `ospOneTwoOddFMat K`. -/
@[simp] theorem ospOneTwoOddFMat_apply (i j : OspIdx) :
    ospOneTwoOddFMat K i j =
      match i, j with
      | Sum.inl (Sum.inr 0), Sum.inr (Sum.inl 0) => (-1 : K)
      | Sum.inr (Sum.inr 0), Sum.inl (Sum.inr 0) => (1 : K)
      | _, _ => 0 := by
  rw [ospOneTwoOddFMat_def, Matrix.of_apply]

/-- Definitional equation for `ospOneTwoH K`. -/
theorem ospOneTwoH_def :
    ospOneTwoH K =
      glMatrixEquivEnd K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ospOneTwoHMat K) := by
  rfl

/-- Definitional equation for `ospOneTwoE K`. -/
theorem ospOneTwoE_def :
    ospOneTwoE K =
      glMatrixEquivEnd K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ospOneTwoEMat K) := by
  rfl

/-- Definitional equation for `ospOneTwoF K`. -/
theorem ospOneTwoF_def :
    ospOneTwoF K =
      glMatrixEquivEnd K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ospOneTwoFMat K) := by
  rfl

/-- Definitional equation for `ospOneTwoOddE K`. -/
theorem ospOneTwoOddE_def :
    ospOneTwoOddE K =
      glMatrixEquivEnd K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ospOneTwoOddEMat K) := by
  rfl

/-- Definitional equation for `ospOneTwoOddF K`. -/
theorem ospOneTwoOddF_def :
    ospOneTwoOddF K =
      glMatrixEquivEnd K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ospOneTwoOddFMat K) := by
  rfl

private lemma reindex_mem_grading_zero (A : Matrix (Fin 3) (Fin 3) K)
    (h10 : A 0 1 = 0) (h20 : A 0 2 = 0) (h01 : A 1 0 = 0) (h02 : A 2 0 = 0) :
    Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm A ∈
      blockMatrixGrading K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 0 := by
  rw [mem_blockMatrixGrading_zero_iff]; constructor
  · rintro ((⟨_, hi⟩ | ⟨_, hi⟩) | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) <;>
      first | exact absurd hi (by omega) |
        simp [Matrix.reindex_apply, ospIdxEquiv, show i = 0 by omega, show j = 0 by omega,
          h10, h20]
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩) ((⟨_, hj⟩ | ⟨_, hj⟩) | ⟨j, hj⟩) <;>
      first | exact absurd hj (by omega) |
        simp [Matrix.reindex_apply, ospIdxEquiv, show i = 0 by omega, show j = 0 by omega,
          h01, h02]

private lemma reindex_mem_grading_one (A : Matrix (Fin 3) (Fin 3) K)
    (h00 : A 0 0 = 0) (h11 : A 1 1 = 0) (h12 : A 1 2 = 0) (h21 : A 2 1 = 0) (h22 : A 2 2 = 0) :
    Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm A ∈
      blockMatrixGrading K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 1 := by
  rw [mem_blockMatrixGrading_one_iff]; constructor
  · rintro ((⟨_, hi⟩ | ⟨_, hi⟩) | ⟨i, hi⟩) ((⟨_, hj⟩ | ⟨_, hj⟩) | ⟨j, hj⟩) <;>
      first | exact absurd hi (by omega) |
        simp [Matrix.reindex_apply, ospIdxEquiv, show i = 0 by omega, show j = 0 by omega, h00]
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) <;>
      simp [Matrix.reindex_apply, ospIdxEquiv, show i = 0 by omega, show j = 0 by omega,
        h11, h12, h21, h22]

private lemma ospOneTwo_mem_of_matrix [Invertible (2 : K)] (A : Matrix (Fin 3) (Fin 3) K)
    (h00 : A 0 0 = 0) (h11_22 : A 2 2 = -A 1 1)
    (h01_20 : A 2 0 = -A 0 1) (h02_10 : A 1 0 = A 0 2) :
    ospMatToEnd K (Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm A) ∈ ospOneTwoSubalgebra K := by
  rw [ospOneTwoSubalgebra, ospMatToEnd, mem_ospSubalgebra_odd_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> first | exact Fin.elim0 i | exact Fin.elim0 j |
      (dsimp only [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂];
       simp only [Matrix.of_apply, Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.symm_symm, ospIdxEquiv, Fin.eq_zero];
       first | done | exact h00 | exact h11_22 | exact h01_20 | exact h02_10)

/-- Parity and membership of `{H, E, F, e, f}` in `ospOneTwoSubalgebra K`. -/
theorem ospOneTwo_generators_mem [Invertible (2 : K)] :
    ospOneTwoH K ∈ TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
      (ospOneTwoVecGrading K) (ospOneTwoVecGrading K) 0 ∧
    ospOneTwoE K ∈ TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
      (ospOneTwoVecGrading K) (ospOneTwoVecGrading K) 0 ∧
    ospOneTwoF K ∈ TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
      (ospOneTwoVecGrading K) (ospOneTwoVecGrading K) 0 ∧
    ospOneTwoOddE K ∈ TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
      (ospOneTwoVecGrading K) (ospOneTwoVecGrading K) 1 ∧
    ospOneTwoOddF K ∈ TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
      (ospOneTwoVecGrading K) (ospOneTwoVecGrading K) 1 ∧
    ospOneTwoH K ∈ ospOneTwoSubalgebra K ∧
    ospOneTwoE K ∈ ospOneTwoSubalgebra K ∧
    ospOneTwoF K ∈ ospOneTwoSubalgebra K ∧
    ospOneTwoOddE K ∈ ospOneTwoSubalgebra K ∧
    ospOneTwoOddF K ∈ ospOneTwoSubalgebra K := by
  refine ⟨(glMatrixEquivEnd K _ _).map_mem
      (reindex_mem_grading_zero K (ospH3 K) rfl rfl rfl rfl),
    (glMatrixEquivEnd K _ _).map_mem (reindex_mem_grading_zero K (ospE3 K) rfl rfl rfl rfl),
    (glMatrixEquivEnd K _ _).map_mem (reindex_mem_grading_zero K (ospF3 K) rfl rfl rfl rfl),
    (glMatrixEquivEnd K _ _).map_mem
      (reindex_mem_grading_one K (ospOddE3 K) rfl rfl rfl rfl rfl),
    (glMatrixEquivEnd K _ _).map_mem
      (reindex_mem_grading_one K (ospOddF3 K) rfl rfl rfl rfl rfl), ?_, ?_, ?_, ?_, ?_⟩
  · exact ospOneTwo_mem_of_matrix K (ospH3 K) rfl rfl (by simp [ospH3]) rfl
  · exact ospOneTwo_mem_of_matrix K (ospE3 K) rfl (neg_zero.symm) (by simp [ospE3]) rfl
  · exact ospOneTwo_mem_of_matrix K (ospF3 K) rfl (neg_zero.symm) (by simp [ospF3]) rfl
  · exact ospOneTwo_mem_of_matrix K (ospOddE3 K) rfl (neg_zero.symm) (neg_zero.symm) rfl
  · exact ospOneTwo_mem_of_matrix K (ospOddF3 K) rfl (neg_zero.symm)
      (by simp [ospOddF3]) rfl

private lemma ospMatToEnd_bracket {A B : Matrix OspIdx OspIdx K} {p q : ZMod 2}
    (hA : A ∈ blockMatrixGrading K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1) p)
    (hB : B ∈ blockMatrixGrading K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1) q) :
    bracket (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
        (ospOneTwoVecGrading K) (ospOneTwoVecGrading K))
      (ospMatToEnd K A) (ospMatToEnd K B) =
      ospMatToEnd K (supercommutator p q A B) := by
  have h1 := ((glMatrixEquivEnd K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1)).map_bracket A B).symm
  change bracket _ (ospMatToEnd K A) (ospMatToEnd K B) =
    ospMatToEnd K (bracket (blockMatrixGrading K _ _) A B) at h1
  have hbr : bracket (blockMatrixGrading K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1)) A B =
      supercommutator p q A B := by
    change (ofGradedAlgebra (blockMatrixGrading K _ _)).bracket A B = _
    exact ofGradedAlgebra_bracket_apply_of_mem _ hA hB
  rw [h1, hbr]

private lemma ospIdx_reindex_mul (A B : Matrix (Fin 3) (Fin 3) K) :
    Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm A *
      Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm B =
      Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm (A * B) := by
  change (Matrix.reindexRingEquiv K ospIdxEquiv.symm A) *
      (Matrix.reindexRingEquiv K ospIdxEquiv.symm B) =
    Matrix.reindexRingEquiv K ospIdxEquiv.symm (A * B)
  exact (map_mul (Matrix.reindexRingEquiv K ospIdxEquiv.symm) A B).symm

private lemma ospIdx_reindex_add (A B : Matrix (Fin 3) (Fin 3) K) :
    Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm A +
      Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm B =
      Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm (A + B) := by
  ext i j; simp [Matrix.reindex_apply]

private lemma ospIdx_reindex_smul (c : K) (A : Matrix (Fin 3) (Fin 3) K) :
    c • Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm A =
      Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm (c • A) := by
  ext i j; simp [Matrix.reindex_apply]

private lemma ospIdx_reindex_neg (A : Matrix (Fin 3) (Fin 3) K) :
    -Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm A =
      Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm (-A) := by
  ext i j; simp [Matrix.reindex_apply]

private lemma ospIdx_reindex_zero :
    (0 : Matrix OspIdx OspIdx K) = Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm 0 := by
  ext i j; simp [Matrix.reindex_apply]

private lemma ospMatToEnd_add (A B : Matrix OspIdx OspIdx K) :
    ospMatToEnd K A + ospMatToEnd K B = ospMatToEnd K (A + B) :=
  (map_add (glMatrixEquivEnd K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1)) A B).symm

private lemma ospMatToEnd_smul (c : K) (A : Matrix OspIdx OspIdx K) :
    c • ospMatToEnd K A = ospMatToEnd K (c • A) :=
  (map_smul (glMatrixEquivEnd K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1)) c A).symm

private lemma ospMatToEnd_neg (A : Matrix OspIdx OspIdx K) :
    -ospMatToEnd K A = ospMatToEnd K (-A) :=
  (map_neg (glMatrixEquivEnd K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1)) A).symm

private lemma ospMatToEnd_zero :
    (0 : _root_.Module.End K (OspOneTwoVec K)) = ospMatToEnd K 0 :=
  (map_zero (glMatrixEquivEnd K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1))).symm

private lemma ospMatToEnd_reindex_congr {A B : Matrix (Fin 3) (Fin 3) K} (h : A = B) :
    ospMatToEnd K (Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm A) =
      ospMatToEnd K (Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm B) :=
  congrArg (fun X ↦ ospMatToEnd K (Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm X)) h

private lemma fin3_mul_apply (A B : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

private lemma ospH3_mul_E3 : ospH3 K * ospE3 K - ospE3 K * ospH3 K = (2 : K) • ospE3 K := by
  ext i j; rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, fin3_mul_apply, fin3_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [ospH3, ospE3]; ring

private lemma ospH3_mul_F3 :
    ospH3 K * ospF3 K - ospF3 K * ospH3 K = -((2 : K) • ospF3 K) := by
  ext i j; rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    fin3_mul_apply, fin3_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [ospH3, ospF3]; ring

private lemma ospE3_mul_F3 : ospE3 K * ospF3 K - ospF3 K * ospE3 K = ospH3 K := by
  ext i j; rw [Matrix.sub_apply, fin3_mul_apply, fin3_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [ospE3, ospF3, ospH3]

private lemma ospH3_mul_OddE3 :
    ospH3 K * ospOddE3 K - ospOddE3 K * ospH3 K = ospOddE3 K := by
  ext i j; rw [Matrix.sub_apply, fin3_mul_apply, fin3_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [ospH3, ospOddE3]

private lemma ospH3_mul_OddF3 :
    ospH3 K * ospOddF3 K - ospOddF3 K * ospH3 K = -ospOddF3 K := by
  ext i j; rw [Matrix.sub_apply, Matrix.neg_apply, fin3_mul_apply, fin3_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [ospH3, ospOddF3]

private lemma ospE3_mul_OddF3 :
    ospE3 K * ospOddF3 K - ospOddF3 K * ospE3 K = ospOddE3 K := by
  ext i j; rw [Matrix.sub_apply, fin3_mul_apply, fin3_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [ospE3, ospOddF3, ospOddE3]

private lemma ospE3_mul_OddE3 : ospE3 K * ospOddE3 K - ospOddE3 K * ospE3 K = 0 := by
  ext i j; rw [Matrix.sub_apply, Matrix.zero_apply, fin3_mul_apply, fin3_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [ospE3, ospOddE3]

private lemma ospF3_mul_OddE3 :
    ospF3 K * ospOddE3 K - ospOddE3 K * ospF3 K = ospOddF3 K := by
  ext i j; rw [Matrix.sub_apply, fin3_mul_apply, fin3_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [ospF3, ospOddE3, ospOddF3]

private lemma ospF3_mul_OddF3 : ospF3 K * ospOddF3 K - ospOddF3 K * ospF3 K = 0 := by
  ext i j; rw [Matrix.sub_apply, Matrix.zero_apply, fin3_mul_apply, fin3_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [ospF3, ospOddF3]

private lemma ospOddE3_mul_OddE3 :
    ospOddE3 K * ospOddE3 K + ospOddE3 K * ospOddE3 K = (2 : K) • ospE3 K := by
  ext i j; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, fin3_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [ospOddE3, ospE3]; ring

private lemma ospOddF3_mul_OddF3 :
    ospOddF3 K * ospOddF3 K + ospOddF3 K * ospOddF3 K = -((2 : K) • ospF3 K) := by
  ext i j; rw [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, fin3_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [ospOddF3, ospF3]; ring

private lemma ospOddE3_mul_OddF3 :
    ospOddE3 K * ospOddF3 K + ospOddF3 K * ospOddE3 K = -ospH3 K := by
  ext i j; rw [Matrix.add_apply, Matrix.neg_apply, fin3_mul_apply, fin3_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [ospOddE3, ospOddF3, ospH3]

/-- The 12 defining superbracket relations of the canonical $\mathfrak{osp}(1|2)$ model. -/
theorem ospOneTwo_relations :
    let br := bracket (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
      (ospOneTwoVecGrading K) (ospOneTwoVecGrading K))
    let H := ospOneTwoH K
    let E := ospOneTwoE K
    let F := ospOneTwoF K
    let e := ospOneTwoOddE K
    let f := ospOneTwoOddF K
    br H E = (2 : K) • E ∧ br H F = -((2 : K) • F) ∧ br E F = H ∧
    br H e = e ∧ br H f = -f ∧ br E f = e ∧ br E e = 0 ∧
    br F e = f ∧ br F f = 0 ∧
    br e e = (2 : K) • E ∧ br f f = -((2 : K) • F) ∧ br e f = -H := by
  have hH := reindex_mem_grading_zero K (ospH3 K) rfl rfl rfl rfl
  have hE := reindex_mem_grading_zero K (ospE3 K) rfl rfl rfl rfl
  have hF := reindex_mem_grading_zero K (ospF3 K) rfl rfl rfl rfl
  have he := reindex_mem_grading_one K (ospOddE3 K) rfl rfl rfl rfl rfl
  have hf := reindex_mem_grading_one K (ospOddF3 K) rfl rfl rfl rfl rfl
  have hsc0 : ∀ (p q : ZMod 2) (hp : p = 0) (A B : Matrix (Fin 3) (Fin 3) K),
      supercommutator p q (Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm A)
        (Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm B) =
      Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm (A * B - B * A) := fun p q hp A B ↦ by
    subst hp; rw [supercommutator_zero_left, ospIdx_reindex_mul, ospIdx_reindex_mul]; rfl
  have hsc11 : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      supercommutator 1 1 (Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm A)
        (Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm B) =
      Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm (A * B + B * A) := fun A B ↦ by
    rw [supercommutator_one_one, ospIdx_reindex_mul, ospIdx_reindex_mul]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change bracket _ (ospMatToEnd K (ospOneTwoHMat K)) (ospMatToEnd K (ospOneTwoEMat K)) =
      (2 : K) • ospMatToEnd K (ospOneTwoEMat K)
    rw [ospOneTwoHMat, ospOneTwoEMat, ospMatToEnd_bracket K hH hE, ospMatToEnd_smul,
      hsc0 0 0 rfl, ospIdx_reindex_smul]
    exact ospMatToEnd_reindex_congr K (ospH3_mul_E3 K)
  · change bracket _ (ospMatToEnd K (ospOneTwoHMat K)) (ospMatToEnd K (ospOneTwoFMat K)) =
      -((2 : K) • ospMatToEnd K (ospOneTwoFMat K))
    rw [ospOneTwoHMat, ospOneTwoFMat, ospMatToEnd_bracket K hH hF, ospMatToEnd_smul,
      ospMatToEnd_neg, hsc0 0 0 rfl, ospIdx_reindex_smul, ospIdx_reindex_neg]
    exact ospMatToEnd_reindex_congr K (ospH3_mul_F3 K)
  · change bracket _ (ospMatToEnd K (ospOneTwoEMat K)) (ospMatToEnd K (ospOneTwoFMat K)) =
      ospMatToEnd K (ospOneTwoHMat K)
    rw [ospOneTwoEMat, ospOneTwoFMat, ospOneTwoHMat, ospMatToEnd_bracket K hE hF, hsc0 0 0 rfl]
    exact ospMatToEnd_reindex_congr K (ospE3_mul_F3 K)
  · change bracket _ (ospMatToEnd K (ospOneTwoHMat K)) (ospMatToEnd K (ospOneTwoOddEMat K)) =
      ospMatToEnd K (ospOneTwoOddEMat K)
    rw [ospOneTwoHMat, ospOneTwoOddEMat, ospMatToEnd_bracket K hH he, hsc0 0 1 rfl]
    exact ospMatToEnd_reindex_congr K (ospH3_mul_OddE3 K)
  · change bracket _ (ospMatToEnd K (ospOneTwoHMat K)) (ospMatToEnd K (ospOneTwoOddFMat K)) =
      -ospMatToEnd K (ospOneTwoOddFMat K)
    rw [ospOneTwoHMat, ospOneTwoOddFMat, ospMatToEnd_bracket K hH hf, ospMatToEnd_neg,
      hsc0 0 1 rfl, ospIdx_reindex_neg]
    exact ospMatToEnd_reindex_congr K (ospH3_mul_OddF3 K)
  · change bracket _ (ospMatToEnd K (ospOneTwoEMat K)) (ospMatToEnd K (ospOneTwoOddFMat K)) =
      ospMatToEnd K (ospOneTwoOddEMat K)
    rw [ospOneTwoEMat, ospOneTwoOddFMat, ospOneTwoOddEMat, ospMatToEnd_bracket K hE hf,
      hsc0 0 1 rfl]
    exact ospMatToEnd_reindex_congr K (ospE3_mul_OddF3 K)
  · change bracket _ (ospMatToEnd K (ospOneTwoEMat K)) (ospMatToEnd K (ospOneTwoOddEMat K)) = 0
    rw [ospOneTwoEMat, ospOneTwoOddEMat, ospMatToEnd_bracket K hE he, ospMatToEnd_zero,
      hsc0 0 1 rfl, ospIdx_reindex_zero]
    exact ospMatToEnd_reindex_congr K (ospE3_mul_OddE3 K)
  · change bracket _ (ospMatToEnd K (ospOneTwoFMat K)) (ospMatToEnd K (ospOneTwoOddEMat K)) =
      ospMatToEnd K (ospOneTwoOddFMat K)
    rw [ospOneTwoFMat, ospOneTwoOddEMat, ospOneTwoOddFMat, ospMatToEnd_bracket K hF he,
      hsc0 0 1 rfl]
    exact ospMatToEnd_reindex_congr K (ospF3_mul_OddE3 K)
  · change bracket _ (ospMatToEnd K (ospOneTwoFMat K)) (ospMatToEnd K (ospOneTwoOddFMat K)) = 0
    rw [ospOneTwoFMat, ospOneTwoOddFMat, ospMatToEnd_bracket K hF hf, ospMatToEnd_zero,
      hsc0 0 1 rfl, ospIdx_reindex_zero]
    exact ospMatToEnd_reindex_congr K (ospF3_mul_OddF3 K)
  · change bracket _ (ospMatToEnd K (ospOneTwoOddEMat K)) (ospMatToEnd K (ospOneTwoOddEMat K)) =
      (2 : K) • ospMatToEnd K (ospOneTwoEMat K)
    rw [ospOneTwoOddEMat, ospOneTwoEMat, ospMatToEnd_bracket K he he, ospMatToEnd_smul,
      hsc11, ospIdx_reindex_smul]
    exact ospMatToEnd_reindex_congr K (ospOddE3_mul_OddE3 K)
  · change bracket _ (ospMatToEnd K (ospOneTwoOddFMat K)) (ospMatToEnd K (ospOneTwoOddFMat K)) =
      -((2 : K) • ospMatToEnd K (ospOneTwoFMat K))
    rw [ospOneTwoOddFMat, ospOneTwoFMat, ospMatToEnd_bracket K hf hf, ospMatToEnd_smul,
      ospMatToEnd_neg, hsc11, ospIdx_reindex_smul, ospIdx_reindex_neg]
    exact ospMatToEnd_reindex_congr K (ospOddF3_mul_OddF3 K)
  · change bracket _ (ospMatToEnd K (ospOneTwoOddEMat K)) (ospMatToEnd K (ospOneTwoOddFMat K)) =
      -ospMatToEnd K (ospOneTwoHMat K)
    rw [ospOneTwoOddEMat, ospOneTwoOddFMat, ospOneTwoHMat, ospMatToEnd_bracket K he hf,
      ospMatToEnd_neg, hsc11, ospIdx_reindex_neg]
    exact ospMatToEnd_reindex_congr K (ospOddE3_mul_OddF3 K)

/-- The 5 generators `{H, E, F, e, f}` are `K`-linearly independent over any commutative ring
`K`. -/
theorem ospOneTwo_linearIndependent :
    LinearIndependent K ![ospOneTwoH K, ospOneTwoE K, ospOneTwoF K,
      ospOneTwoOddE K, ospOneTwoOddF K] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_five] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have hc' : ospMatToEnd K (c 0 • ospOneTwoHMat K + c 1 • ospOneTwoEMat K +
      c 2 • ospOneTwoFMat K + c 3 • ospOneTwoOddEMat K + c 4 • ospOneTwoOddFMat K) = 0 := by
    rw [← ospMatToEnd_add, ← ospMatToEnd_add, ← ospMatToEnd_add, ← ospMatToEnd_add]
    simp only [← ospMatToEnd_smul]
    exact hc
  have hmat :
      c 0 • ospOneTwoHMat K + c 1 • ospOneTwoEMat K + c 2 • ospOneTwoFMat K +
        c 3 • ospOneTwoOddEMat K + c 4 • ospOneTwoOddFMat K = 0 := by
    apply (glMatrixEquivEnd K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1)).injective
    rw [map_zero]; exact hc'
  have hM : c 0 • ospH3 K + c 1 • ospE3 K + c 2 • ospF3 K +
      c 3 • ospOddE3 K + c 4 • ospOddF3 K = 0 := by
    apply (Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm).injective
    rw [← ospIdx_reindex_zero]
    simpa only [ospOneTwoHMat, ospOneTwoEMat, ospOneTwoFMat, ospOneTwoOddEMat, ospOneTwoOddFMat,
      ospIdx_reindex_smul, ospIdx_reindex_add] using hmat
  have hc0 : c 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 1 1) hM
    simpa [ospH3, ospE3, ospF3, ospOddE3, ospOddF3] using h
  have hc1 : c 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 1 2) hM
    simpa [ospH3, ospE3, ospF3, ospOddE3, ospOddF3] using h
  have hc2 : c 2 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 2 1) hM
    simpa [ospH3, ospE3, ospF3, ospOddE3, ospOddF3] using h
  have hc3 : c 3 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 0 2) hM
    simpa [ospH3, ospE3, ospF3, ospOddE3, ospOddF3] using h
  have hc4 : c 4 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 2 0) hM
    simpa [ospH3, ospE3, ospF3, ospOddE3, ospOddF3] using h
  intro i; fin_cases i <;> assumption

/-- Over a commutative ring `K` with `Invertible (2 : K)`, the `K`-span of `{H, E, F, e, f}`
equals the entire ortho-symplectic Lie superalgebra `ospOneTwoSubalgebra K`. -/
theorem ospOneTwoGenerators_span_eq_ospOneTwo [Invertible (2 : K)] :
    _root_.Submodule.span K {ospOneTwoH K, ospOneTwoE K, ospOneTwoF K,
      ospOneTwoOddE K, ospOneTwoOddF K} = (ospOneTwoSubalgebra K).toSubmodule := by
  apply le_antisymm
  · rw [_root_.Submodule.span_le]
    have hm := ospOneTwo_generators_mem K
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact hm.2.2.2.2.2.1
    · exact hm.2.2.2.2.2.2.1
    · exact hm.2.2.2.2.2.2.2.1
    · exact hm.2.2.2.2.2.2.2.2.1
    · exact hm.2.2.2.2.2.2.2.2.2
  · intro g hg
    let M := (glMatrixEquivEnd K ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) (Fin 1 ⊕ Fin 1)).symm g
    let A : Matrix (Fin 3) (Fin 3) K := Matrix.reindex ospIdxEquiv ospIdxEquiv M
    have hM_mem : glMatrixEquivEnd K _ _ M ∈ ospOneTwoSubalgebra K := by
      simpa [M] using hg
    rw [ospOneTwoSubalgebra, mem_ospSubalgebra_odd_iff] at hM_mem
    have hA00 : A 0 0 = 0 :=
      congrArg (fun X : Matrix (Fin 1) (Fin 1) K ↦ X 0 0) hM_mem.2.2.2.2.2.1
    have hA22 : A 2 2 = -A 1 1 :=
      congrArg (fun X : Matrix (Fin 1) (Fin 1) K ↦ X 0 0) hM_mem.2.2.2.2.2.2.1
    have hA10 : A 1 0 = A 0 2 :=
      congrArg (fun X : Matrix (Fin 1) (Fin 1) K ↦ X 0 0) hM_mem.2.2.2.2.2.2.2.2.2.2.2.1
    have hA20 : A 2 0 = -A 0 1 :=
      congrArg (fun X : Matrix (Fin 1) (Fin 1) K ↦ X 0 0) hM_mem.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hA_eq : A = A 1 1 • ospH3 K + A 1 2 • ospE3 K + A 2 1 • ospF3 K +
        A 0 2 • ospOddE3 K + (-A 0 1) • ospOddF3 K := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ospH3, ospE3, ospF3, ospOddE3, ospOddF3, hA00, hA22, hA10, hA20]
    have hM_eq : M = A 1 1 • ospOneTwoHMat K + A 1 2 • ospOneTwoEMat K +
        A 2 1 • ospOneTwoFMat K + A 0 2 • ospOneTwoOddEMat K +
        (-A 0 1) • ospOneTwoOddFMat K := by
      have hre : M = Matrix.reindex ospIdxEquiv.symm ospIdxEquiv.symm A := by
        ext r s; simp [A, Matrix.reindex_apply]
      conv_lhs => rw [hre, hA_eq]
      simp only [ospOneTwoHMat, ospOneTwoEMat, ospOneTwoFMat, ospOneTwoOddEMat,
        ospOneTwoOddFMat, ospIdx_reindex_smul, ospIdx_reindex_add]
    have hg_eq : g = A 1 1 • ospOneTwoH K + A 1 2 • ospOneTwoE K + A 2 1 • ospOneTwoF K +
        A 0 2 • ospOneTwoOddE K + (-A 0 1) • ospOneTwoOddF K := by
      calc g = ospMatToEnd K M := ((glMatrixEquivEnd K _ _).apply_symm_apply g).symm
        _ = _ := by
          rw [hM_eq, ← ospMatToEnd_add, ← ospMatToEnd_add, ← ospMatToEnd_add, ← ospMatToEnd_add,
            ← ospMatToEnd_smul, ← ospMatToEnd_smul, ← ospMatToEnd_smul, ← ospMatToEnd_smul,
            ← ospMatToEnd_smul]
          rfl
    rw [hg_eq]
    refine _root_.Submodule.add_mem _ (_root_.Submodule.add_mem _ (_root_.Submodule.add_mem _
      (_root_.Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_ <;>
      exact _root_.Submodule.smul_mem _ _ (_root_.Submodule.subset_span (by simp))

/-- Under `Invertible (2 : K)`, the `LieSuperalgebra.lieSpan` of `{H, E, F, e, f}` inside
`End K (OspOneTwoVec K)` equals `ospOneTwoSubalgebra K`. -/
theorem lieSpan_ospOneTwoGenerators_eq [Invertible (2 : K)] :
    LieSuperalgebra.lieSpan K (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
        (ospOneTwoVecGrading K) (ospOneTwoVecGrading K))
      {ospOneTwoH K, ospOneTwoE K, ospOneTwoF K, ospOneTwoOddE K, ospOneTwoOddF K} =
      ospOneTwoSubalgebra K := by
  have hm := ospOneTwo_generators_mem K
  apply LieSuperalgebra.Subalgebra.ext
  intro g
  have hspan : (LieSuperalgebra.lieSpan K
      (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
        (ospOneTwoVecGrading K) (ospOneTwoVecGrading K))
      {ospOneTwoH K, ospOneTwoE K, ospOneTwoF K, ospOneTwoOddE K,
        ospOneTwoOddF K}).toSubmodule = (ospOneTwoSubalgebra K).toSubmodule := by
    rw [LieSuperalgebra.lieSpan_eq_span_of_homogeneous]
    · exact ospOneTwoGenerators_span_eq_ospOneTwo K
    · rintro x (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, hm.1⟩
      · exact ⟨0, hm.2.1⟩
      · exact ⟨0, hm.2.2.1⟩
      · exact ⟨1, hm.2.2.2.1⟩
      · exact ⟨1, hm.2.2.2.2.1⟩
    · intro x hx y hy
      rw [ospOneTwoGenerators_span_eq_ospOneTwo K]
      have hx' : x ∈ (ospOneTwoSubalgebra K).toSubmodule := by
        rw [← ospOneTwoGenerators_span_eq_ospOneTwo K]; exact _root_.Submodule.subset_span hx
      have hy' : y ∈ (ospOneTwoSubalgebra K).toSubmodule := by
        rw [← ospOneTwoGenerators_span_eq_ospOneTwo K]; exact _root_.Submodule.subset_span hy
      exact (ospOneTwoSubalgebra K).bracket_mem hx' hy'
  exact SetLike.ext_iff.mp hspan g

end OspOneTwoModel

end Papers.arxiv_2510_21477
