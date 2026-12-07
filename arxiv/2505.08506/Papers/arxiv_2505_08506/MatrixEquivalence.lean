module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Ho, Trygve Johnsen, "On the
   hull-variation problem of equivalent vector rank metric codes", arXiv:2505.08506 (v2),
   https://arxiv.org/abs/2505.08506v2, DOI: https://doi.org/10.3934/amc.2026005. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08506.AssociatedCodes
public import Papers.arxiv_2505_08506.Equivalence

/-!
# Matrix Code Equivalence, Extended Block Equivalence, and Associated-Code Transfers

This module formalizes Sections 2.3.3–2.3.5 of Duy Ho and Trygve Johnsen, *On the hull-variation
problem of equivalent vector rank-metric codes* (`arXiv:2505.08506v2`), under standard Lean axioms:

1. **Matrix code equivalence**: `IsMatrixRankIsometry`, automatic bijectivity
   `IsMatrixRankIsometry.bijective`, `IsMatrixRankIsometry.toLinearEquiv`, and
   `IsMatrixCodeEquivalent`.
2. **Extended block code equivalence**: `IsMatrixEquivVecMap`, `matrixEquivVecSubgroup`
   (`\mathrm{Equiv}_{\mathrm{Vec}}(F^{n \times m})`), `matrixEquivVecMatrixGroup`,
   `IsLinearMatrixEquivalent`, `isLinearMatrixEquivalent_iff_exists_equiv`, and
   `isLinearMatrixEquivalent_extendedBlockCode_iff`.
3. **Equivalence transfers to associated codes**: `vecToMatrix_vectorRankRightMul`,
   `IsVectorRankEquivalent.isMatrixCodeEquivalent_assocMatrixCode`,
   and `IsVectorRankEquivalent.isLinearMatrixEquivalent_assocExtendedBlockCode`.

## Main declarations

* `IsMatrixRankIsometry`, `IsMatrixRankIsometry.bijective`, `IsMatrixRankIsometry.toLinearEquiv`,
  `IsMatrixCodeEquivalent`.
* `IsMatrixEquivVecMap`, `matrixEquivVecSubgroup`, `matrixEquivVecMatrixGroup`,
  `IsLinearMatrixEquivalent`, `isLinearMatrixEquivalent_iff_exists_equiv`,
  `isLinearMatrixEquivalent_extendedBlockCode_iff`.
* `vecToMatrix_vectorRankRightMul`,
  `IsVectorRankEquivalent.isMatrixCodeEquivalent_assocMatrixCode`,
  `IsVectorRankEquivalent.isLinearMatrixEquivalent_assocExtendedBlockCode`.

## Source correspondence

* `Hull201025__3_.tex`:
  * Section 2.3.3–2.3.4, lines 285–315: `IsMatrixRankIsometry`, `IsMatrixCodeEquivalent`,
    `IsMatrixEquivVecMap`, `matrixEquivVecSubgroup`, `matrixEquivVecMatrixGroup`,
    `IsLinearMatrixEquivalent`.
  * Lemma 2.2 (`\label{equivalencetransfer}`, lines 322–324):
    `IsVectorRankEquivalent.isMatrixCodeEquivalent_assocMatrixCode`.
  * Lemma 2.3 (`\label{equivalencetransferblock}`, lines 328–330):
    `IsVectorRankEquivalent.isLinearMatrixEquivalent_assocExtendedBlockCode`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2505_08506

/-! ### 1. Matrix code equivalence -/

section MatrixCodeEquivalence

variable {F : Type*} [Field F] {n m : ℕ}

/-- An `F`-linear endomorphism of `Matrix (Fin n) (Fin m) F` is a matrix rank isometry when it is
a linear distance isometry for `matrixRankDist`. -/
def IsMatrixRankIsometry
    (φ : Matrix (Fin n) (Fin m) F →ₗ[F] Matrix (Fin n) (Fin m) F) : Prop :=
  IsLinearDistIsometry matrixRankDist φ

@[simp, grind =]
theorem isMatrixRankIsometry_iff
    {φ : Matrix (Fin n) (Fin m) F →ₗ[F] Matrix (Fin n) (Fin m) F} :
    IsMatrixRankIsometry φ ↔
      ∀ M N : Matrix (Fin n) (Fin m) F, matrixRankDist (φ M) (φ N) = matrixRankDist M N :=
  isLinearDistIsometry_iff

/-- An `F`-linear map on `n × m` matrices preserves `matrixRankDist` if and only if it preserves
matrix rank on every matrix. -/
theorem isMatrixRankIsometry_iff_rank_eq
    {φ : Matrix (Fin n) (Fin m) F →ₗ[F] Matrix (Fin n) (Fin m) F} :
    IsMatrixRankIsometry φ ↔ ∀ M : Matrix (Fin n) (Fin m) F, (φ M).rank = M.rank := by
  rw [isMatrixRankIsometry_iff]
  constructor
  · intro h M
    have h0 := h M 0
    rwa [map_zero, matrixRankDist_def, matrixRankDist_def, sub_zero, sub_zero] at h0
  · intro h M N
    rw [matrixRankDist_def, matrixRankDist_def, ← map_sub, h (M - N)]

/-- Every matrix rank isometry on `Matrix (Fin n) (Fin m) F` is bijective. -/
theorem IsMatrixRankIsometry.bijective
    {φ : Matrix (Fin n) (Fin m) F →ₗ[F] Matrix (Fin n) (Fin m) F}
    (hφ : IsMatrixRankIsometry φ) :
    Function.Bijective φ := by
  have : FiniteDimensional F (Matrix (Fin n) (Fin m) F) :=
    Module.Finite.equiv extendedRowEquiv.symm
  have hinj : Function.Injective φ := fun M N hMN ↦
    matrixRankDist_eq_zero_iff.mp
      (by rw [← isMatrixRankIsometry_iff.mp hφ M N, hMN, matrixRankDist_self])
  refine ⟨hinj, LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hrn := φ.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrn
  exact hrn

/-- Package a matrix rank isometry `φ` as an `F`-linear equivalence on `F^{n × m}`. -/
def IsMatrixRankIsometry.toLinearEquiv
    {φ : Matrix (Fin n) (Fin m) F →ₗ[F] Matrix (Fin n) (Fin m) F}
    (hφ : IsMatrixRankIsometry φ) :
    Matrix (Fin n) (Fin m) F ≃ₗ[F] Matrix (Fin n) (Fin m) F :=
  LinearEquiv.ofBijective φ hφ.bijective

@[simp]
theorem IsMatrixRankIsometry.toLinearEquiv_apply
    {φ : Matrix (Fin n) (Fin m) F →ₗ[F] Matrix (Fin n) (Fin m) F}
    (hφ : IsMatrixRankIsometry φ) (M : Matrix (Fin n) (Fin m) F) :
    hφ.toLinearEquiv M = φ M := by
  rfl

/-- The inverse of a matrix rank isometry is again a matrix rank isometry. -/
theorem IsMatrixRankIsometry.symm
    {φ : Matrix (Fin n) (Fin m) F →ₗ[F] Matrix (Fin n) (Fin m) F}
    (hφ : IsMatrixRankIsometry φ) :
    IsMatrixRankIsometry hφ.toLinearEquiv.symm.toLinearMap := by
  rw [isMatrixRankIsometry_iff]
  intro M N
  have hM : φ (hφ.toLinearEquiv.symm M) = M := hφ.toLinearEquiv.apply_symm_apply M
  have hN : φ (hφ.toLinearEquiv.symm N) = N := hφ.toLinearEquiv.apply_symm_apply N
  simpa only [LinearEquiv.coe_coe, hM, hN] using
    (isMatrixRankIsometry_iff.mp hφ
      (hφ.toLinearEquiv.symm M) (hφ.toLinearEquiv.symm N)).symm

/-- Two matrix codes `D, D' ≤ Matrix (Fin n) (Fin m) F` are equivalent when there exists an
`F`-linear rank isometry `φ` mapping `D` onto `D'`. -/
def IsMatrixCodeEquivalent (D D' : Submodule F (Matrix (Fin n) (Fin m) F)) : Prop :=
  ∃ φ : Matrix (Fin n) (Fin m) F →ₗ[F] Matrix (Fin n) (Fin m) F,
    IsMatrixRankIsometry φ ∧ D.map φ = D'

@[simp, grind =]
theorem isMatrixCodeEquivalent_iff {D D' : Submodule F (Matrix (Fin n) (Fin m) F)} :
    IsMatrixCodeEquivalent D D' ↔
      ∃ φ : Matrix (Fin n) (Fin m) F →ₗ[F] Matrix (Fin n) (Fin m) F,
        IsMatrixRankIsometry φ ∧ D.map φ = D' := by
  rfl

/-- Reflexivity of `IsMatrixCodeEquivalent`. -/
theorem IsMatrixCodeEquivalent.refl (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    IsMatrixCodeEquivalent D D :=
  ⟨LinearMap.id, isLinearDistIsometry_id matrixRankDist, Submodule.map_id D⟩

/-- Symmetry of `IsMatrixCodeEquivalent`. -/
theorem IsMatrixCodeEquivalent.symm {D D' : Submodule F (Matrix (Fin n) (Fin m) F)}
    (h : IsMatrixCodeEquivalent D D') :
    IsMatrixCodeEquivalent D' D := by
  obtain ⟨φ, hφ, rfl⟩ := h
  have hcomp : hφ.toLinearEquiv.symm.toLinearMap.comp φ = LinearMap.id := by
    ext M i j
    exact congrFun (congrFun (hφ.toLinearEquiv.symm_apply_apply M) i) j
  refine ⟨hφ.toLinearEquiv.symm.toLinearMap, hφ.symm, ?_⟩
  rw [← Submodule.map_comp, hcomp, Submodule.map_id]

/-- Transitivity of `IsMatrixCodeEquivalent`. -/
theorem IsMatrixCodeEquivalent.trans {D₁ D₂ D₃ : Submodule F (Matrix (Fin n) (Fin m) F)}
    (h₁₂ : IsMatrixCodeEquivalent D₁ D₂) (h₂₃ : IsMatrixCodeEquivalent D₂ D₃) :
    IsMatrixCodeEquivalent D₁ D₃ := by
  obtain ⟨φ₁, hφ₁, rfl⟩ := h₁₂
  obtain ⟨φ₂, hφ₂, rfl⟩ := h₂₃
  exact ⟨φ₂.comp φ₁, IsLinearDistIsometry.comp hφ₂ hφ₁, Submodule.map_comp φ₁ φ₂ D₁⟩

/-- Equivalent matrix codes have the same `F`-dimension. -/
theorem IsMatrixCodeEquivalent.finrank_eq {D D' : Submodule F (Matrix (Fin n) (Fin m) F)}
    (h : IsMatrixCodeEquivalent D D') :
    Module.finrank F D = Module.finrank F D' := by
  obtain ⟨φ, hφ, rfl⟩ := h
  have hcoe : φ = hφ.toLinearEquiv.toLinearMap := by ext M i j; rfl
  rw [hcoe]
  exact (LinearEquiv.finrank_map_eq hφ.toLinearEquiv D).symm

end MatrixCodeEquivalence

/-! ### 2. Extended block code equivalence -/

/-- An `F`-linear map `f : (Fin (n * m) → F) →ₗ[F] (Fin (n * m) → F)` is a linear `n × m`
matrix-equivalence map on extended row vectors when it is conjugate via `extendedRowEquiv`
(`\rho`) to a matrix rank isometry on `Matrix (Fin n) (Fin m) F`. -/
def IsMatrixEquivVecMap {F : Type*} [Field F] {n m : ℕ}
    (f : (Fin (n * m) → F) →ₗ[F] (Fin (n * m) → F)) : Prop :=
  ∃ g : Matrix (Fin n) (Fin m) F →ₗ[F] Matrix (Fin n) (Fin m) F,
    IsMatrixRankIsometry g ∧
      ∀ A : Matrix (Fin n) (Fin m) F, f (extendedRowEquiv A) = extendedRowEquiv (g A)

@[simp, grind =]
theorem isMatrixEquivVecMap_iff {F : Type*} [Field F] {n m : ℕ}
    {f : (Fin (n * m) → F) →ₗ[F] (Fin (n * m) → F)} :
    IsMatrixEquivVecMap f ↔
      ∃ g : Matrix (Fin n) (Fin m) F →ₗ[F] Matrix (Fin n) (Fin m) F,
        IsMatrixRankIsometry g ∧
          ∀ A : Matrix (Fin n) (Fin m) F, f (extendedRowEquiv A) = extendedRowEquiv (g A) := by
  rfl

/-- Every linear `n × m` matrix-equivalence map on extended row vectors is bijective. -/
theorem IsMatrixEquivVecMap.bijective {F : Type*} [Field F] {n m : ℕ}
    {f : (Fin (n * m) → F) →ₗ[F] (Fin (n * m) → F)} (hf : IsMatrixEquivVecMap f) :
    Function.Bijective f := by
  obtain ⟨g, hg, hfg⟩ := hf
  have heq : (f : (Fin (n * m) → F) → (Fin (n * m) → F)) =
      extendedRowEquiv ∘ g ∘ extendedRowEquiv.symm := by
    ext v k
    have hv := hfg (extendedRowEquiv.symm v)
    rw [LinearEquiv.apply_symm_apply] at hv
    exact congrFun hv k
  rw [heq]
  exact extendedRowEquiv.bijective.comp (hg.bijective.comp extendedRowEquiv.symm.bijective)

/-- The subgroup `\mathrm{Equiv}_{\mathrm{Vec}}(F^{n × m})` of linear automorphisms of
`Fin (n * m) → F` induced via `extendedRowEquiv` by matrix rank isometries on `F^{n × m}`. -/
def matrixEquivVecSubgroup (F : Type*) [Field F] (n m : ℕ) :
    Subgroup ((Fin (n * m) → F) ≃ₗ[F] (Fin (n * m) → F)) where
  carrier := {f | IsMatrixEquivVecMap f.toLinearMap}
  one_mem' := ⟨LinearMap.id, isLinearDistIsometry_id matrixRankDist, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
    simp only [LinearEquiv.coe_coe] at h₁ h₂
    refine ⟨g₁.comp g₂, IsLinearDistIsometry.comp hg₁ hg₂, fun A ↦ ?_⟩
    change f₁ (f₂ (extendedRowEquiv A)) = extendedRowEquiv (g₁ (g₂ A))
    rw [h₂ A, h₁ (g₂ A)]
  inv_mem' := by
    rintro f ⟨g, hg, hfg⟩
    simp only [LinearEquiv.coe_coe] at hfg
    refine ⟨hg.toLinearEquiv.symm.toLinearMap, hg.symm, fun A ↦ ?_⟩
    apply f.injective
    change f (f.symm (extendedRowEquiv A)) =
      f (extendedRowEquiv (hg.toLinearEquiv.symm A))
    rw [f.apply_symm_apply, hfg]
    congr 1
    exact (hg.toLinearEquiv.apply_symm_apply A).symm

/-- The subgroup of `\mathrm{GL}_{nm}(F)` consisting of invertible matrices whose right
row-multiplication action `v ↦ v ᵥ* M.1` belongs to `matrixEquivVecSubgroup F n m`. -/
def matrixEquivVecMatrixGroup (F : Type*) [Field F] (n m : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (n * m)) F) where
  carrier := {M | vectorRankRightMul F M ∈ matrixEquivVecSubgroup F n m}
  one_mem' := by
    change vectorRankRightMul F 1 ∈ matrixEquivVecSubgroup F n m
    rw [vectorRankRightMul_one, ← LinearEquiv.one_eq_refl]
    exact (matrixEquivVecSubgroup F n m).one_mem
  mul_mem' := by
    intro M₁ M₂ h₁ h₂
    change vectorRankRightMul F (M₁ * M₂) ∈ matrixEquivVecSubgroup F n m
    rw [vectorRankRightMul_mul, ← LinearEquiv.mul_eq_trans]
    exact (matrixEquivVecSubgroup F n m).mul_mem h₂ h₁
  inv_mem' := by
    intro M hM
    change vectorRankRightMul F M⁻¹ ∈ matrixEquivVecSubgroup F n m
    have hinv : vectorRankRightMul F M⁻¹ = (vectorRankRightMul F M)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, LinearEquiv.mul_eq_trans, ← vectorRankRightMul_mul,
        mul_inv_cancel, vectorRankRightMul_one, LinearEquiv.one_eq_refl]
    rw [hinv]
    exact (matrixEquivVecSubgroup F n m).inv_mem hM

section ExtendedBlockCodeEquivalence

variable {F : Type*} [Field F] {n m : ℕ}

@[simp, grind =]
theorem mem_matrixEquivVecSubgroup {f : (Fin (n * m) → F) ≃ₗ[F] (Fin (n * m) → F)} :
    f ∈ matrixEquivVecSubgroup F n m ↔ IsMatrixEquivVecMap f.toLinearMap := by
  rfl

@[simp, grind =]
theorem mem_matrixEquivVecMatrixGroup {M : Matrix.GeneralLinearGroup (Fin (n * m)) F} :
    M ∈ matrixEquivVecMatrixGroup F n m ↔
      vectorRankRightMul F M ∈ matrixEquivVecSubgroup F n m := by
  rfl

private def rowActionMatrix {ι : Type*} [DecidableEq ι] (f : (ι → F) →ₗ[F] (ι → F)) :
    Matrix ι ι F :=
  Matrix.of fun i j ↦ f (Pi.single i 1) j

private lemma vecMul_rowActionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → F) →ₗ[F] (ι → F)) (v : ι → F) :
    v ᵥ* rowActionMatrix f = f v := by
  ext j
  have hv : (∑ i : ι, v i • Pi.single i (1 : F)) = v := by ext k; simp [Pi.single_apply]
  have hsum : (∑ i : ι, v i * f (Pi.single i 1) j) = (∑ i : ι, f (v i • Pi.single i 1)) j := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.vecMul, dotProduct, rowActionMatrix, Matrix.of_apply, hsum, ← map_sum, hv]

private lemma rowActionMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → F) →ₗ[F] (ι → F)) :
    rowActionMatrix f * rowActionMatrix g = rowActionMatrix (g.comp f) := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, rowActionMatrix] using
    congrFun (vecMul_rowActionMatrix g (f (Pi.single i 1))) j

private lemma rowActionMatrix_id {ι : Type*} [DecidableEq ι] :
    rowActionMatrix (LinearMap.id : (ι → F) →ₗ[F] (ι → F)) = 1 := by
  ext i j; simp [rowActionMatrix, Pi.single_apply, Matrix.one_apply, eq_comm]

private def glOfLinearEquiv (f : (Fin (n * m) → F) ≃ₗ[F] (Fin (n * m) → F)) :
    Matrix.GeneralLinearGroup (Fin (n * m)) F where
  val := rowActionMatrix f.toLinearMap
  inv := rowActionMatrix f.symm.toLinearMap
  val_inv := by
    rw [rowActionMatrix_mul, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, rowActionMatrix_id]
  inv_val := by
    rw [rowActionMatrix_mul, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, rowActionMatrix_id]

private lemma vectorRankRightMul_glOfLinearEquiv
    (f : (Fin (n * m) → F) ≃ₗ[F] (Fin (n * m) → F)) :
    vectorRankRightMul F (glOfLinearEquiv f) = f := by
  ext v j
  have hmap : (glOfLinearEquiv f).1.map (algebraMap F F) = rowActionMatrix f.toLinearMap := by
    ext r c; rfl
  rw [vectorRankRightMul_apply, hmap, vecMul_rowActionMatrix]
  rfl

/-- Two linear block codes `B, B' ≤ (Fin (n * m) → F)` are linear `n × m` matrix-equivalent when
there exist `M ∈ matrixEquivVecMatrixGroup F n m` and full-row-rank generator matrices `G, G'` of
`B, B'` satisfying `G' = G * M.1`. -/
def IsLinearMatrixEquivalent (B B' : TauCeti.LinearCode F (Fin (n * m))) : Prop :=
  ∃ (k : ℕ) (M : Matrix.GeneralLinearGroup (Fin (n * m)) F)
    (G G' : Matrix (Fin k) (Fin (n * m)) F),
    M ∈ matrixEquivVecMatrixGroup F n m ∧ B.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧
      B'.IsGeneratorMatrix G' ∧ LinearIndependent F G'.row ∧ G' = G * M.1

/-- Definitional unfolding of `IsLinearMatrixEquivalent`. -/
theorem isLinearMatrixEquivalent_def {B B' : TauCeti.LinearCode F (Fin (n * m))} :
    IsLinearMatrixEquivalent B B' ↔
      ∃ (k : ℕ) (M : Matrix.GeneralLinearGroup (Fin (n * m)) F)
        (G G' : Matrix (Fin k) (Fin (n * m)) F),
        M ∈ matrixEquivVecMatrixGroup F n m ∧ B.IsGeneratorMatrix G ∧
          LinearIndependent F G.row ∧ B'.IsGeneratorMatrix G' ∧
          LinearIndependent F G'.row ∧ G' = G * M.1 := by
  rfl

/-- Generator-free characterization of `IsLinearMatrixEquivalent` via `matrixEquivVecSubgroup`. -/
theorem isLinearMatrixEquivalent_iff_exists_equiv {B B' : TauCeti.LinearCode F (Fin (n * m))} :
    IsLinearMatrixEquivalent B B' ↔
      ∃ f ∈ matrixEquivVecSubgroup F n m,
        B.map (f : (Fin (n * m) → F) ≃ₗ[F] (Fin (n * m) → F)).toLinearMap = B' := by
  constructor
  · rintro ⟨k, M, G, G', hM, hG, -, hG', -, rfl⟩
    have hmap : M.1.map (algebraMap F F) = M.1 := by ext i j; rfl
    refine ⟨vectorRankRightMul F M, hM, ?_⟩
    rw [← (TauCeti.LinearCode.isGeneratorMatrix_def B G).mp hG,
      ← (TauCeti.LinearCode.isGeneratorMatrix_def B' (G * M.1)).mp hG',
      ← hmap, generatedBy_mul_map_algebraMap]
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨G, hG, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix B
    let M := glOfLinearEquiv f
    have hMf : vectorRankRightMul F M = f := vectorRankRightMul_glOfLinearEquiv f
    have hM : M ∈ matrixEquivVecMatrixGroup F n m := by
      rw [mem_matrixEquivVecMatrixGroup, hMf]; exact hf
    have hmap : M.1.map (algebraMap F F) = M.1 := by ext i j; rfl
    refine ⟨Module.finrank F B, M, G, G * M.1, hM, hG, hli, ?_, ?_, rfl⟩
    · rw [TauCeti.LinearCode.isGeneratorMatrix_def, ← hmap, generatedBy_mul_map_algebraMap, hMf,
        (TauCeti.LinearCode.isGeneratorMatrix_def B G).mp hG]
    · rw [← hmap]
      exact (linearIndependent_row_mul_map_algebraMap_iff G M).mpr hli

/-- Two extended block codes `extendedBlockCode D` and `extendedBlockCode D'` are linear `n × m`
matrix-equivalent if and only if the underlying matrix codes `D` and `D'` are equivalent. -/
theorem isLinearMatrixEquivalent_extendedBlockCode_iff
    {D D' : Submodule F (Matrix (Fin n) (Fin m) F)} :
    IsLinearMatrixEquivalent (extendedBlockCode D) (extendedBlockCode D') ↔
      IsMatrixCodeEquivalent D D' := by
  rw [isLinearMatrixEquivalent_iff_exists_equiv]
  constructor
  · rintro ⟨f, ⟨g, hg, hfg⟩, hmap⟩
    refine ⟨g, hg, extendedBlockCode_injective ?_⟩
    have hcomp : f.toLinearMap.comp extendedRowEquiv.toLinearMap =
        extendedRowEquiv.toLinearMap.comp g := by ext A k; exact congrFun (hfg A) k
    rw [extendedBlockCode_def, ← Submodule.map_comp, ← hcomp, Submodule.map_comp,
      ← extendedBlockCode_def, hmap]
  · rintro ⟨g, hg, rfl⟩
    let f : (Fin (n * m) → F) ≃ₗ[F] (Fin (n * m) → F) :=
      extendedRowEquiv.symm.trans (hg.toLinearEquiv.trans extendedRowEquiv)
    have hfg : ∀ A : Matrix (Fin n) (Fin m) F, f (extendedRowEquiv A) = extendedRowEquiv (g A) :=
      fun A ↦ by simp [f]
    have hcomp : f.toLinearMap.comp extendedRowEquiv.toLinearMap =
        extendedRowEquiv.toLinearMap.comp g := by ext A k; exact congrFun (hfg A) k
    refine ⟨f, ⟨g, hg, hfg⟩, ?_⟩
    rw [extendedBlockCode_def, extendedBlockCode_def, ← Submodule.map_comp, hcomp,
      Submodule.map_comp]

/-- Reflexivity of `IsLinearMatrixEquivalent`. -/
theorem IsLinearMatrixEquivalent.refl (B : TauCeti.LinearCode F (Fin (n * m))) :
    IsLinearMatrixEquivalent B B :=
  isLinearMatrixEquivalent_iff_exists_equiv.mpr
    ⟨1, (matrixEquivVecSubgroup F n m).one_mem, Submodule.map_id B⟩

/-- Symmetry of `IsLinearMatrixEquivalent`. -/
theorem IsLinearMatrixEquivalent.symm {B B' : TauCeti.LinearCode F (Fin (n * m))}
    (h : IsLinearMatrixEquivalent B B') :
    IsLinearMatrixEquivalent B' B := by
  obtain ⟨f, hf, rfl⟩ := isLinearMatrixEquivalent_iff_exists_equiv.mp h
  refine isLinearMatrixEquivalent_iff_exists_equiv.mpr
    ⟨f⁻¹, (matrixEquivVecSubgroup F n m).inv_mem hf, ?_⟩
  rw [← Submodule.map_comp, ← LinearEquiv.coe_trans, ← LinearEquiv.mul_eq_trans, inv_mul_cancel,
    LinearEquiv.one_eq_refl, LinearEquiv.refl_toLinearMap, Submodule.map_id]

/-- Transitivity of `IsLinearMatrixEquivalent`. -/
theorem IsLinearMatrixEquivalent.trans {B₁ B₂ B₃ : TauCeti.LinearCode F (Fin (n * m))}
    (h₁₂ : IsLinearMatrixEquivalent B₁ B₂) (h₂₃ : IsLinearMatrixEquivalent B₂ B₃) :
    IsLinearMatrixEquivalent B₁ B₃ := by
  obtain ⟨f₁, hf₁, rfl⟩ := isLinearMatrixEquivalent_iff_exists_equiv.mp h₁₂
  obtain ⟨f₂, hf₂, rfl⟩ := isLinearMatrixEquivalent_iff_exists_equiv.mp h₂₃
  refine isLinearMatrixEquivalent_iff_exists_equiv.mpr
    ⟨f₂ * f₁, (matrixEquivVecSubgroup F n m).mul_mem hf₂ hf₁, ?_⟩
  rw [LinearEquiv.mul_eq_trans, LinearEquiv.coe_trans, Submodule.map_comp]

/-- Linear `n × m` matrix-equivalent block codes have equal `F`-dimension. -/
theorem IsLinearMatrixEquivalent.finrank_eq {B B' : TauCeti.LinearCode F (Fin (n * m))}
    (h : IsLinearMatrixEquivalent B B') :
    Module.finrank F B = Module.finrank F B' := by
  obtain ⟨f, -, rfl⟩ := isLinearMatrixEquivalent_iff_exists_equiv.mp h
  exact (LinearEquiv.finrank_map_eq f B).symm

end ExtendedBlockCodeEquivalence

/-! ### 3. Equivalence transfers to associated matrix and extended block codes -/

section EquivalenceTransfer

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {n m : ℕ}

/-- Coordinate-matrix equivariance: expanding `vectorRankRightMul L A α` in an `F`-basis `b`
of `L` left-multiplies `vecToMatrix b α` by `A.1ᵀ`. -/
theorem vecToMatrix_vectorRankRightMul (b : Module.Basis (Fin m) F L)
    (A : Matrix.GeneralLinearGroup (Fin n) F) (α : Fin n → L) :
    vecToMatrix b (vectorRankRightMul L A α) = A.1ᵀ * vecToMatrix b α := by
  ext i j
  rw [vecToMatrix_apply, ← b.equivFun_apply, vectorRankRightMul_apply, Matrix.mul_apply]
  have hcoord : (α ᵥ* A.1.map (algebraMap F L)) i = ∑ k : Fin n, A.1 k i • α k := by
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Algebra.smul_def]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hcoord, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, b.equivFun_apply, Matrix.transpose_apply,
    vecToMatrix_apply]

/-- **Associated matrix code equivalence transfer**: if two vector
rank-metric codes `C` and `C'` are equivalent over `F`, then their associated matrix codes
`assocMatrixCode b C` and `assocMatrixCode b C'` are equivalent for every `F`-basis `b` of `L`. -/
theorem IsVectorRankEquivalent.isMatrixCodeEquivalent_assocMatrixCode
    (b : Module.Basis (Fin m) F L) {C C' : TauCeti.LinearCode L (Fin n)}
    (h : IsVectorRankEquivalent F C C') :
    IsMatrixCodeEquivalent (assocMatrixCode b C) (assocMatrixCode b C') := by
  obtain ⟨A, rfl⟩ := isVectorRankEquivalent_iff.mp h
  let φ : Matrix (Fin n) (Fin m) F →ₗ[F] Matrix (Fin n) (Fin m) F :=
    { toFun := fun M ↦ A.1ᵀ * M
      map_add' := fun M N ↦ Matrix.mul_add A.1ᵀ M N
      map_smul' := fun c M ↦ by simp [Matrix.mul_smul] }
  have hunit : IsUnit A.1ᵀ :=
    ⟨⟨A.1ᵀ, (A⁻¹).1ᵀ,
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩, rfl⟩
  have hφ : IsMatrixRankIsometry φ := by
    rw [isMatrixRankIsometry_iff_rank_eq]
    intro M
    have hgen : (φ M).generatedBy = M.generatedBy :=
      Matrix.generatedBy_mul_eq_of_isUnit A.1ᵀ M hunit
    rw [← Matrix.finrank_generatedBy (φ M), ← Matrix.finrank_generatedBy M, hgen]
  refine ⟨φ, hφ, ?_⟩
  ext M
  rw [Submodule.mem_map, mem_assocMatrixCode]
  constructor
  · rintro ⟨N, hN, rfl⟩
    rw [mem_assocMatrixCode] at hN
    have hvec : vecToMatrix b (vectorRankRightMul L A ((vecToMatrix b).symm N)) = φ N := by
      change vecToMatrix b (vectorRankRightMul L A ((vecToMatrix b).symm N)) = A.1ᵀ * N
      rw [vecToMatrix_vectorRankRightMul, LinearEquiv.apply_symm_apply]
    have hsymm : (vecToMatrix b).symm (φ N) = vectorRankRightMul L A ((vecToMatrix b).symm N) :=
      (vecToMatrix b).injective (by rw [LinearEquiv.apply_symm_apply, hvec])
    rw [hsymm]
    exact Submodule.mem_map_of_mem hN
  · intro hM
    obtain ⟨α, hα, hαM⟩ := Submodule.mem_map.mp hM
    refine ⟨vecToMatrix b α, ?_, ?_⟩
    · rw [mem_assocMatrixCode, LinearEquiv.symm_apply_apply]
      exact hα
    · have hvec : vecToMatrix b (vectorRankRightMul L A α) = M := by
        simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
          congrArg (vecToMatrix b) hαM
      change A.1ᵀ * vecToMatrix b α = M
      rwa [← vecToMatrix_vectorRankRightMul]

/-- **Associated extended block code equivalence transfer**:
if two vector rank-metric codes `C` and `C'` are equivalent over `F`, then their associated
extended block codes `assocExtendedBlockCode b C` and `assocExtendedBlockCode b C'` are linear
`n × m` matrix-equivalent for every `F`-basis `b` of `L`. -/
theorem IsVectorRankEquivalent.isLinearMatrixEquivalent_assocExtendedBlockCode
    (b : Module.Basis (Fin m) F L) {C C' : TauCeti.LinearCode L (Fin n)}
    (h : IsVectorRankEquivalent F C C') :
    IsLinearMatrixEquivalent (assocExtendedBlockCode b C) (assocExtendedBlockCode b C') := by
  rw [assocExtendedBlockCode_def, assocExtendedBlockCode_def,
    isLinearMatrixEquivalent_extendedBlockCode_iff]
  exact h.isMatrixCodeEquivalent_assocMatrixCode b

end EquivalenceTransfer

end Papers.arxiv_2505_08506
