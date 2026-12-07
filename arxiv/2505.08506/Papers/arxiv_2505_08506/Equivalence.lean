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

public import Papers.arxiv_2505_08506.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Linear Distance Isometries, Hamming Equivalence, and Vector Rank-Metric Equivalence

This module formalizes Sections 2.3.1–2.3.2 of Duy Ho and Trygve Johnsen, *On the hull-variation
problem of equivalent vector rank-metric codes* (`arXiv:2505.08506v2`), under standard Lean axioms:

1. **Linear distance isometries and Hamming equivalence**: `IsLinearDistIsometry`,
   `IsMonomialMatrix`, and the generator-matrix criterion
   `isMonomialEquivalent_iff_exists_generatorMatrix_mul`.
2. **Vector rank-metric equivalence**: `vectorRankRightMul L A` (`A ∈ \mathrm{GL}_n(F)`), its
   rank-weight and rank-distance invariance, `IsVectorRankEquivalent F C C'`, the generator-matrix
   characterization `isVectorRankEquivalent_iff_exists_generatorMatrix_mul`, and coordinate
   permutation equivalence `isVectorRankEquivalent_map_funCongrLeft`.

## Main declarations

* `IsLinearDistIsometry`, `IsMonomialMatrix`, `isLinearDistIsometry_hammingDist_monomialEquiv`,
  `isMonomialEquivalent_iff_exists_generatorMatrix_mul`.
* `vectorRankRightMul`, `vectorRankWeight_vectorRankRightMul`,
  `vectorRankDist_vectorRankRightMul`, `IsVectorRankEquivalent`,
  `isVectorRankEquivalent_iff_exists_generatorMatrix_mul`,
  `isVectorRankEquivalent_of_generatorMatrix_mul`, `isVectorRankEquivalent_map_funCongrLeft`.

## Source correspondence

* `Hull201025__3_.tex`:
  * Section 2.3, lines 259–280: `IsLinearDistIsometry`, `IsMonomialMatrix`,
    `isMonomialEquivalent_iff_exists_generatorMatrix_mul`, `vectorRankRightMul`,
    `IsVectorRankEquivalent`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2505_08506

/-! ### 1. General linear distance isometries -/

section LinearDistIsometry

variable {K V α : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

/-- A `K`-linear map `φ : V →ₗ[K] V` is a linear distance isometry with respect to `d : V → V → α`
when `d (φ v) (φ w) = d v w` for all `v, w : V`. -/
def IsLinearDistIsometry (d : V → V → α) (φ : V →ₗ[K] V) : Prop :=
  ∀ v w : V, d (φ v) (φ w) = d v w

@[simp, grind =]
theorem isLinearDistIsometry_iff {d : V → V → α} {φ : V →ₗ[K] V} :
    IsLinearDistIsometry d φ ↔ ∀ v w : V, d (φ v) (φ w) = d v w :=
  Iff.rfl

/-- The identity linear map is a linear distance isometry for every distance function `d`. -/
theorem isLinearDistIsometry_id (d : V → V → α) :
    IsLinearDistIsometry d (LinearMap.id : V →ₗ[K] V) :=
  fun _ _ ↦ rfl

/-- Linear distance isometries are closed under composition of linear maps. -/
theorem IsLinearDistIsometry.comp {d : V → V → α} {φ ψ : V →ₗ[K] V}
    (hφ : IsLinearDistIsometry d φ) (hψ : IsLinearDistIsometry d ψ) :
    IsLinearDistIsometry d (φ.comp ψ) :=
  fun v w ↦ by rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ, hψ]

end LinearDistIsometry

/-! ### 2. Hamming-metric equivalence via monomial generator matrices -/

section HammingEquivalence

/-- An `n × n` matrix `M` over `R` is a monomial matrix when there exist `u : Fin n → Rˣ` and
`e : Equiv.Perm (Fin n)` such that `M i j = u i` if `e i = j` and `0` otherwise. -/
def IsMonomialMatrix {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (u : Fin n → Rˣ) (e : Equiv.Perm (Fin n)),
    ∀ i j : Fin n, M i j = if e i = j then (u i : R) else 0

@[simp, grind =]
theorem isMonomialMatrix_iff {R : Type*} [CommRing R] {n : ℕ} {M : Matrix (Fin n) (Fin n) R} :
    IsMonomialMatrix M ↔
      ∃ (u : Fin n → Rˣ) (e : Equiv.Perm (Fin n)),
        ∀ i j : Fin n, M i j = if e i = j then (u i : R) else 0 :=
  Iff.rfl

/-- Every monomial equivalence `TauCeti.monomialEquiv u e` is a linear distance isometry for
`hammingDist`. -/
theorem isLinearDistIsometry_hammingDist_monomialEquiv {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq R] (u : ι → Rˣ) (e : Equiv.Perm ι) :
    IsLinearDistIsometry hammingDist (TauCeti.monomialEquiv u e).toLinearMap :=
  fun v w ↦ TauCeti.hammingDist_monomialEquiv u e v w

private lemma row_mul_of_monomialMatrix_entries {R : Type*} [CommRing R] {n : ℕ} {κ : Type*}
    {M : Matrix (Fin n) (Fin n) R} {u : Fin n → Rˣ} {e : Equiv.Perm (Fin n)}
    (hM : ∀ i j : Fin n, M i j = if e i = j then (u i : R) else 0) (G : Matrix κ (Fin n) R) :
    (G * M).row = (TauCeti.monomialEquiv u e : (Fin n → R) →ₗ[R] (Fin n → R)) ∘ G.row := by
  ext r j
  have heq : ∀ i : Fin n, (e i = j) ↔ (i = e.symm j) := fun i ↦
    ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
  simp only [Matrix.row_apply, Matrix.mul_apply, hM, Function.comp_apply, LinearEquiv.coe_coe,
    TauCeti.monomialEquiv_apply]
  have hsum : (∑ i : Fin n, G r i * if e i = j then (u i : R) else 0) =
      ∑ i : Fin n, if i = e.symm j then (u i : R) * G r i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [heq i]
    by_cases hi : i = e.symm j <;> simp [hi, mul_comm]
  rw [hsum]
  simp

/-- Two linear codes `C, C' ≤ (Fin n → L)` over a field `L` are monomially equivalent if and only
if there exist a monomial matrix `M` and full-row-rank generator matrices `G, G'` of `C, C'`
satisfying `G' = G * M`. -/
theorem isMonomialEquivalent_iff_exists_generatorMatrix_mul {L : Type*} [Field L] {n : ℕ}
    {C C' : TauCeti.LinearCode L (Fin n)} :
    TauCeti.IsMonomialEquivalent C C' ↔
      ∃ (k : ℕ) (M : Matrix (Fin n) (Fin n) L) (G G' : Matrix (Fin k) (Fin n) L),
        IsMonomialMatrix M ∧ C.IsGeneratorMatrix G ∧ LinearIndependent L G.row ∧
          C'.IsGeneratorMatrix G' ∧ LinearIndependent L G'.row ∧ G' = G * M := by
  constructor
  · intro h
    obtain ⟨u, e, rfl⟩ := TauCeti.isMonomialEquivalent_iff.mp h
    obtain ⟨G, hG, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
    let M : Matrix (Fin n) (Fin n) L := Matrix.of fun i j ↦ if e i = j then (u i : L) else 0
    have hM : ∀ i j : Fin n, M i j = if e i = j then (u i : L) else 0 := fun _ _ ↦ rfl
    have hrow := row_mul_of_monomialMatrix_entries hM G
    refine ⟨Module.finrank L C, M, G, G * M, ⟨u, e, hM⟩, hG, hli, ?_, ?_, rfl⟩
    · rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows, hrow,
        Set.range_comp, ← LinearMap.map_span, ← Matrix.generatedBy_eq_span_rows,
        (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
    · rw [hrow]
      exact (LinearMap.linearIndependent_iff
        (TauCeti.monomialEquiv u e : (Fin n → L) →ₗ[L] (Fin n → L))
        (LinearEquiv.ker (TauCeti.monomialEquiv u e))).mpr hli
  · rintro ⟨k, M, G, G', ⟨u, e, hM⟩, hG, -, hG', -, rfl⟩
    refine TauCeti.isMonomialEquivalent_iff.mpr ⟨u, e, ?_⟩
    rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG,
      ← (TauCeti.LinearCode.isGeneratorMatrix_def C' (G * M)).mp hG',
      Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows,
      LinearMap.map_span, ← Set.range_comp, row_mul_of_monomialMatrix_entries hM G]

end HammingEquivalence

/-! ### 3. Vector rank-metric equivalence -/

private lemma map_mul_algebraMap {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) F) :
    P.map (algebraMap F L) * Q.map (algebraMap F L) = (P * Q).map (algebraMap F L) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_one_algebraMap {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) F).map (algebraMap F L) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- The `L`-linear equivalence on `Fin n → L` given by right-multiplying row vectors by an
invertible matrix `A ∈ \mathrm{GL}_n(F)` viewed over `L`. -/
def vectorRankRightMul (L : Type*) [Field L] {F : Type*} [Field F] [Algebra F L] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) F) : (Fin n → L) ≃ₗ[L] (Fin n → L) where
  toFun v := v ᵥ* A.1.map (algebraMap F L)
  invFun v := v ᵥ* (A⁻¹).1.map (algebraMap F L)
  left_inv v := by
    dsimp only
    have hmul : A.1 * (A⁻¹).1 = 1 := Units.mul_inv A
    rw [Matrix.vecMul_vecMul, map_mul_algebraMap, hmul, map_one_algebraMap, Matrix.vecMul_one]
  right_inv v := by
    dsimp only
    have hmul : (A⁻¹).1 * A.1 = 1 := Units.inv_mul A
    rw [Matrix.vecMul_vecMul, map_mul_algebraMap, hmul, map_one_algebraMap, Matrix.vecMul_one]
  map_add' v w := Matrix.add_vecMul _ v w
  map_smul' c v := Matrix.smul_vecMul c v _

/-- Two `L`-linear vector rank-metric codes `C, C' ≤ (Fin n → L)` are equivalent over `F` when
there exists `A ∈ \mathrm{GL}_n(F)` mapping `C` onto `C'` via `vectorRankRightMul L A`. -/
def IsVectorRankEquivalent (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (C C' : TauCeti.LinearCode L (Fin n)) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup (Fin n) F, C.map (vectorRankRightMul L A).toLinearMap = C'

section VectorRankEquivalence

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}

@[simp, grind =]
theorem vectorRankRightMul_apply (A : Matrix.GeneralLinearGroup (Fin n) F) (v : Fin n → L) :
    vectorRankRightMul L A v = v ᵥ* A.1.map (algebraMap F L) := by
  rfl

@[simp, grind =]
theorem vectorRankRightMul_symm_apply (A : Matrix.GeneralLinearGroup (Fin n) F) (v : Fin n → L) :
    (vectorRankRightMul L A).symm v = v ᵥ* (A⁻¹).1.map (algebraMap F L) := by
  rfl

@[simp]
theorem vectorRankRightMul_one :
    vectorRankRightMul L (1 : Matrix.GeneralLinearGroup (Fin n) F) =
      LinearEquiv.refl L (Fin n → L) := by
  ext v j
  simp [vectorRankRightMul_apply]

/-- Right multiplication by `A * B` equals `vectorRankRightMul L A` followed by
`vectorRankRightMul L B`. -/
theorem vectorRankRightMul_mul (A B : Matrix.GeneralLinearGroup (Fin n) F) :
    vectorRankRightMul L (A * B) =
      (vectorRankRightMul L A).trans (vectorRankRightMul L B) := by
  ext v j
  have hab : (A * B).1 = A.1 * B.1 := rfl
  simp [vectorRankRightMul_apply, hab, Matrix.vecMul_vecMul]

/-- Right-multiplying a matrix `G` by `A.1.map (algebraMap F L)` composes its row map with
`vectorRankRightMul L A`. -/
theorem row_mul_map_algebraMap {κ : Type*} (G : Matrix κ (Fin n) L)
    (A : Matrix.GeneralLinearGroup (Fin n) F) :
    (G * A.1.map (algebraMap F L)).row =
      (vectorRankRightMul L A : (Fin n → L) →ₗ[L] (Fin n → L)) ∘ G.row := by
  ext r j
  simp [Matrix.row_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- Right-multiplying a generator matrix `G` by `A.1.map (algebraMap F L)` maps the generated
code by `vectorRankRightMul L A`. -/
@[simp]
theorem generatedBy_mul_map_algebraMap {κ : Type*} [Fintype κ] (G : Matrix κ (Fin n) L)
    (A : Matrix.GeneralLinearGroup (Fin n) F) :
    (G * A.1.map (algebraMap F L)).generatedBy =
      G.generatedBy.map (vectorRankRightMul L A).toLinearMap := by
  rw [Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows, LinearMap.map_span,
    ← Set.range_comp, row_mul_map_algebraMap]

/-- Right-multiplying a matrix `G` by `A.1.map (algebraMap F L)` preserves linear independence
of its rows. -/
@[simp]
theorem linearIndependent_row_mul_map_algebraMap_iff {κ : Type*} (G : Matrix κ (Fin n) L)
    (A : Matrix.GeneralLinearGroup (Fin n) F) :
    LinearIndependent L (G * A.1.map (algebraMap F L)).row ↔ LinearIndependent L G.row := by
  rw [row_mul_map_algebraMap]
  exact LinearMap.linearIndependent_iff (vectorRankRightMul L A).toLinearMap
    (LinearEquiv.ker (vectorRankRightMul L A))

private lemma span_range_vecMul_map_algebraMap_le (P : Matrix (Fin n) (Fin n) F)
    (v : Fin n → L) :
    Submodule.span F (Set.range (v ᵥ* P.map (algebraMap F L))) ≤
      Submodule.span F (Set.range v) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have hcoord : (v ᵥ* P.map (algebraMap F L)) j = ∑ i : Fin n, P i j • v i := by
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Algebra.smul_def]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcoord]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (P i j) (Submodule.subset_span ⟨i, rfl⟩)

/-- Right-multiplying a row vector by `A.1.map (algebraMap F L)` for `A ∈ \mathrm{GL}_n(F)`
preserves its `F`-rank weight. -/
@[simp]
theorem vectorRankWeight_vecMul_map_algebraMap (A : Matrix.GeneralLinearGroup (Fin n) F)
    (v : Fin n → L) :
    vectorRankWeight F (v ᵥ* A.1.map (algebraMap F L)) = vectorRankWeight F v := by
  have hspan : Submodule.span F (Set.range (v ᵥ* A.1.map (algebraMap F L))) =
      Submodule.span F (Set.range v) := by
    apply le_antisymm
    · exact span_range_vecMul_map_algebraMap_le A.1 v
    · have hinv : (v ᵥ* A.1.map (algebraMap F L)) ᵥ* (A⁻¹).1.map (algebraMap F L) = v :=
        (vectorRankRightMul L A).left_inv v
      simpa only [hinv] using
        span_range_vecMul_map_algebraMap_le (A⁻¹).1 (v ᵥ* A.1.map (algebraMap F L))
  rw [vectorRankWeight_def, vectorRankWeight_def, hspan]

/-- Right multiplication by `A ∈ \mathrm{GL}_n(F)` preserves the `F`-rank weight on
`Fin n → L`. -/
theorem vectorRankWeight_vectorRankRightMul (A : Matrix.GeneralLinearGroup (Fin n) F)
    (v : Fin n → L) :
    vectorRankWeight F (vectorRankRightMul L A v) = vectorRankWeight F v :=
  vectorRankWeight_vecMul_map_algebraMap A v

/-- Right-multiplying row vectors by `A.1.map (algebraMap F L)` for `A ∈ \mathrm{GL}_n(F)`
preserves the vector rank distance. -/
@[simp]
theorem vectorRankDist_vecMul_map_algebraMap (A : Matrix.GeneralLinearGroup (Fin n) F)
    (v w : Fin n → L) :
    vectorRankDist F (v ᵥ* A.1.map (algebraMap F L)) (w ᵥ* A.1.map (algebraMap F L)) =
      vectorRankDist F v w := by
  rw [vectorRankDist_def, ← Matrix.sub_vecMul, vectorRankWeight_vecMul_map_algebraMap,
    vectorRankDist_def]

/-- Right multiplication by `A ∈ \mathrm{GL}_n(F)` preserves the vector rank distance on
`Fin n → L`. -/
theorem vectorRankDist_vectorRankRightMul (A : Matrix.GeneralLinearGroup (Fin n) F)
    (v w : Fin n → L) :
    vectorRankDist F (vectorRankRightMul L A v) (vectorRankRightMul L A w) =
      vectorRankDist F v w :=
  vectorRankDist_vecMul_map_algebraMap A v w

/-- `vectorRankRightMul L A` is an `L`-linear distance isometry for `vectorRankDist F`. -/
theorem isLinearDistIsometry_vectorRankDist_vectorRankRightMul
    (A : Matrix.GeneralLinearGroup (Fin n) F) :
    IsLinearDistIsometry (vectorRankDist F) (vectorRankRightMul L A).toLinearMap :=
  fun v w ↦ vectorRankDist_vectorRankRightMul A v w

/-- Definitional unfolding of `IsVectorRankEquivalent`. -/
theorem isVectorRankEquivalent_def {C C' : TauCeti.LinearCode L (Fin n)} :
    IsVectorRankEquivalent F C C' ↔
      ∃ A : Matrix.GeneralLinearGroup (Fin n) F,
        C.map (vectorRankRightMul L A).toLinearMap = C' := by
  rfl

@[simp, grind =]
theorem isVectorRankEquivalent_iff {C C' : TauCeti.LinearCode L (Fin n)} :
    IsVectorRankEquivalent F C C' ↔
      ∃ A : Matrix.GeneralLinearGroup (Fin n) F,
        C.map (vectorRankRightMul L A).toLinearMap = C' := by
  rfl

/-- Generator-matrix characterization of vector rank-metric equivalence: `C` and `C'` are
equivalent if and only if there exist `A ∈ \mathrm{GL}_n(F)` and full-row-rank generator matrices
`G, G'` of `C, C'` satisfying `G' = G * A.1.map (algebraMap F L)`. -/
theorem isVectorRankEquivalent_iff_exists_generatorMatrix_mul
    {C C' : TauCeti.LinearCode L (Fin n)} :
    IsVectorRankEquivalent F C C' ↔
      ∃ (k : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) F) (G G' : Matrix (Fin k) (Fin n) L),
        C.IsGeneratorMatrix G ∧ LinearIndependent L G.row ∧
          C'.IsGeneratorMatrix G' ∧ LinearIndependent L G'.row ∧
          G' = G * A.1.map (algebraMap F L) := by
  constructor
  · rintro ⟨A, rfl⟩
    obtain ⟨G, hG, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
    refine ⟨Module.finrank L C, A, G, G * A.1.map (algebraMap F L), hG, hli, ?_, ?_, rfl⟩
    · rw [TauCeti.LinearCode.isGeneratorMatrix_def, generatedBy_mul_map_algebraMap,
        (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
    · exact (linearIndependent_row_mul_map_algebraMap_iff G A).mpr hli
  · rintro ⟨k, A, G, G', hG, -, hG', -, rfl⟩
    refine ⟨A, ?_⟩
    rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG,
      ← (TauCeti.LinearCode.isGeneratorMatrix_def C' (G * A.1.map (algebraMap F L))).mp hG',
      generatedBy_mul_map_algebraMap]

/-- Any two codes admitting generator matrices `G, G'` with `G' = G * A.1.map (algebraMap F L)`
for `A ∈ \mathrm{GL}_n(F)` are vector rank-equivalent. -/
theorem isVectorRankEquivalent_of_generatorMatrix_mul {κ : Type*} [Fintype κ]
    {C C' : TauCeti.LinearCode L (Fin n)} {A : Matrix.GeneralLinearGroup (Fin n) F}
    {G G' : Matrix κ (Fin n) L} (hG : C.IsGeneratorMatrix G) (hG' : C'.IsGeneratorMatrix G')
    (hmul : G' = G * A.1.map (algebraMap F L)) :
    IsVectorRankEquivalent F C C' := by
  refine ⟨A, ?_⟩
  rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG,
    ← (TauCeti.LinearCode.isGeneratorMatrix_def C' G').mp hG', hmul,
    generatedBy_mul_map_algebraMap]

/-- Reflexivity of `IsVectorRankEquivalent`. -/
theorem IsVectorRankEquivalent.refl (C : TauCeti.LinearCode L (Fin n)) :
    IsVectorRankEquivalent F C C :=
  ⟨1, by rw [vectorRankRightMul_one, LinearEquiv.refl_toLinearMap, Submodule.map_id]⟩

/-- Symmetry of `IsVectorRankEquivalent`. -/
theorem IsVectorRankEquivalent.symm {C C' : TauCeti.LinearCode L (Fin n)}
    (h : IsVectorRankEquivalent F C C') :
    IsVectorRankEquivalent F C' C := by
  obtain ⟨A, rfl⟩ := h
  refine ⟨A⁻¹, ?_⟩
  rw [← Submodule.map_comp, ← LinearEquiv.coe_trans, ← vectorRankRightMul_mul, mul_inv_cancel,
    vectorRankRightMul_one, LinearEquiv.refl_toLinearMap, Submodule.map_id]

/-- Transitivity of `IsVectorRankEquivalent`. -/
theorem IsVectorRankEquivalent.trans {C₁ C₂ C₃ : TauCeti.LinearCode L (Fin n)}
    (h₁₂ : IsVectorRankEquivalent F C₁ C₂) (h₂₃ : IsVectorRankEquivalent F C₂ C₃) :
    IsVectorRankEquivalent F C₁ C₃ := by
  obtain ⟨A₁, rfl⟩ := h₁₂
  obtain ⟨A₂, rfl⟩ := h₂₃
  refine ⟨A₁ * A₂, ?_⟩
  rw [vectorRankRightMul_mul, LinearEquiv.coe_trans, Submodule.map_comp]

/-- Vector rank-equivalent codes have equal `L`-dimension. -/
theorem IsVectorRankEquivalent.finrank_eq {C C' : TauCeti.LinearCode L (Fin n)}
    (h : IsVectorRankEquivalent F C C') :
    Module.finrank L C = Module.finrank L C' := by
  obtain ⟨A, rfl⟩ := h
  exact (LinearEquiv.finrank_map_eq (vectorRankRightMul L A) C).symm

end VectorRankEquivalence

/-- `IsVectorRankEquivalent F` is an equivalence relation on `TauCeti.LinearCode L (Fin n)`. -/
theorem equivalence_isVectorRankEquivalent (F L : Type*) [Field F] [Field L] [Algebra F L]
    (n : ℕ) :
    Equivalence (IsVectorRankEquivalent F (L := L) (n := n)) :=
  ⟨IsVectorRankEquivalent.refl, IsVectorRankEquivalent.symm, IsVectorRankEquivalent.trans⟩

/-- Every coordinate permutation `LinearEquiv.funCongrLeft L L e` yields a vector rank-equivalent
code via the corresponding `F`-valued permutation matrix in `\mathrm{GL}_n(F)`. -/
theorem isVectorRankEquivalent_map_funCongrLeft (F : Type*) [Field F] {L : Type*} [Field L]
    [Algebra F L] {n : ℕ} (C : TauCeti.LinearCode L (Fin n)) (e : Equiv.Perm (Fin n)) :
    IsVectorRankEquivalent F C (C.map (LinearEquiv.funCongrLeft L L e).toLinearMap) := by
  let P : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ if i = e j then 1 else 0
  let Q : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ if i = e.symm j then 1 else 0
  have hPQ : P * Q = 1 := by
    ext i k
    have hsum : (∑ j : Fin n, P i j * Q j k) =
        ∑ j : Fin n, if j = e.symm k then (if i = e j then (1 : F) else 0) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [P, Q, Matrix.of_apply]
      split_ifs <;> ring
    simp [Matrix.mul_apply, hsum, Matrix.one_apply]
  have hQP : Q * P = 1 := by
    ext i k
    have hsum : (∑ j : Fin n, Q i j * P j k) =
        ∑ j : Fin n, if j = e k then (if i = e.symm j then (1 : F) else 0) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [P, Q, Matrix.of_apply]
      split_ifs <;> ring
    simp [Matrix.mul_apply, hsum, Matrix.one_apply]
  let A : Matrix.GeneralLinearGroup (Fin n) F := ⟨P, Q, hPQ, hQP⟩
  have hfg : (vectorRankRightMul L A).toLinearMap =
      (LinearEquiv.funCongrLeft L L e).toLinearMap := by
    apply LinearMap.ext
    intro v
    ext j
    simp only [LinearEquiv.coe_coe, vectorRankRightMul_apply, Matrix.vecMul, dotProduct,
      Matrix.map_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    have hsum : (∑ i : Fin n, v i * (algebraMap F L) (P i j)) =
        ∑ i : Fin n, if i = e j then v i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [P, Matrix.of_apply]
      by_cases hi : i = e j <;> simp [hi]
    exact hsum.trans (by simp)
  exact ⟨A, by rw [hfg]⟩

end Papers.arxiv_2505_08506
