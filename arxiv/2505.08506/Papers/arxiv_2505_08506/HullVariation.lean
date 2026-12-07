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

public import Papers.arxiv_2505_08506.MatrixEquivalence
public import Papers.arxiv_2505_08506.HammingAndCrux
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Hull Variation of Vector Rank-Metric Codes and Associated Codes

This module formalizes the main hull-variation theorems for vector rank-metric codes and their
consequences for associated matrix codes and extended block codes from Sections 3 and 4 of Duy Ho
and Trygve Johnsen, *On the hull-variation problem of equivalent vector rank-metric codes*
(`arXiv:2505.08506v2`), under standard Lean axioms:

1. **Block crux hull-variation reduction**: given `C ≤ (Fin n → L)` over `L / F`, `ℓ ≤ C.hullDim`,
   and `Y ∈ \mathrm{GL}_{C.\mathrm{hullDim} - \ell}(F)` with `Y Y^\top - I` invertible, right
   multiplying a systematic hull generator matrix by `\mathrm{diag}(Y, I_\ell, I_{n - h})` gives an
   `F`-equivalent code `C'` with `C'.hullDim = ℓ`. Combining with crux matrices yields hull
   variation to every `ℓ < C.hullDim` when `|F| > 3` (for `ℓ : ℕ`, `ℓ < C.hullDim` encodes both
   `1 ≤ C.hullDim` and `0 ≤ ℓ ≤ C.hullDim - 1`), and to every `ℓ ≤ C.hullDim - 2` when
   `2 ≤ C.hullDim` over any field `F` (generalizing `q ∈ {2, 3}` since
   `\det(Z_2 Z_2^\top - I_2) = \det(Z_3 Z_3^\top - I_3) = -1` is invertible in every field).
2. **Schur-complement LCD reduction for hull dimension `1`**: for `C.hullDim = 1`, the matrices
   `hullSchurS`, `hullSchurP`, `hullSchurQ` and scalar `hullVariationScalar A B v` determine the
   hull dimension under upper-unitriangular shears `[1, v; 0, I_{n-1}]`. Splitting on `(2 : F) = 0`
   versus `(2 : F) ≠ 0` constructs `v` with `hullVariationScalar A B v ≠ 0` over every field `F`
   (generalizing `q ∈ {2, 3}`), producing an `F`-equivalent LCD code.
3. **Universal LCD equivalence and associated-code corollaries**: every vector rank-metric code is
   equivalent to an LCD code, and over any self-dual basis `b : Module.Basis (Fin m) F L`
   (generalizing the finite-field parity condition on `q, m`), hull variation and LCD equivalence
   transfer to `assocMatrixCode b C` and `assocExtendedBlockCode b C`.

## Main declarations

* `exists_isVectorRankEquivalent_hullDim_eq_of_gl_crux`,
  `exists_isVectorRankEquivalent_hullDim_eq_of_three_lt_card`,
  `exists_isVectorRankEquivalent_hullDim_eq_of_two_le_hullDim`: vector rank-metric hull variation.
* `hullSchurS`, `hullSchurP`, `hullSchurQ`, `isSymm_hullSchurQ`, `hullVariationScalar`,
  `fromBlocks_one_add_mul_transpose`, `hullDim_generatedBy_fromBlocks_one_add`,
  `exists_hullVariationScalar_ne_zero`,
  `exists_isVectorRankEquivalent_isLCD_of_hullDim_eq_one`: Schur-complement LCD reduction.
* `exists_isVectorRankEquivalent_isLCD_of_finite`, `exists_isVectorRankEquivalent_isLCD`: universal
  LCD equivalence for vector rank-metric codes.
* `exists_isMatrixCodeEquivalent_matrixHullDim_eq_of_three_lt_card`,
  `exists_isMatrixCodeEquivalent_matrixHullDim_eq_of_two_le_hullDim`,
  `exists_isMatrixCodeEquivalent_isMatrixLCD_of_hullDim_eq_one`,
  `exists_isMatrixCodeEquivalent_isMatrixLCD`,
  `exists_isLinearMatrixEquivalent_hullDim_eq_of_three_lt_card`,
  `exists_isLinearMatrixEquivalent_hullDim_eq_of_two_le_hullDim`,
  `exists_isLinearMatrixEquivalent_isLCD_of_hullDim_eq_one`,
  `exists_isLinearMatrixEquivalent_isLCD`: associated matrix and extended block code corollaries.

## Source correspondence

* `Hull201025__3_.tex`:
  * Theorem 3.4 (`\label{main}`, lines 450–583):
    `exists_isVectorRankEquivalent_hullDim_eq_of_gl_crux`,
    `exists_isVectorRankEquivalent_hullDim_eq_of_three_lt_card`,
    `exists_isVectorRankEquivalent_hullDim_eq_of_two_le_hullDim`.
  * Theorem 3.5 (`\label{main2}`, lines 675–841): `hullSchurS`, `hullSchurP`, `hullSchurQ`,
    `isSymm_hullSchurQ`, `hullVariationScalar`, `fromBlocks_one_add_mul_transpose`,
    `hullDim_generatedBy_fromBlocks_one_add`, `exists_hullVariationScalar_ne_zero`,
    `exists_isVectorRankEquivalent_isLCD_of_hullDim_eq_one`.
  * Corollary 3.6 (lines 947–948): `exists_isVectorRankEquivalent_isLCD_of_finite`,
    `exists_isVectorRankEquivalent_isLCD`.
  * Corollary 4.1 (`\label{cor1}`, lines 960–990) & Corollary 4.3 (lines 1007–1040): Section 4
    declarations above.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped Matrix

namespace Papers.arxiv_2505_08506

/-! ### 1. Hull variation of vector rank-metric codes via crux matrices -/

section MainHullVariation

private lemma submatrix_id_equiv_mul_transpose_aux {R κ ι ι' : Type*} [Fintype ι] [Fintype ι']
    [Mul R] [AddCommMonoid R] (N : Matrix κ ι' R) (e : ι ≃ ι') :
    N.submatrix id e * (N.submatrix id e)ᵀ = N * Nᵀ := by
  rw [Matrix.transpose_submatrix]; exact Matrix.submatrix_mul_equiv N Nᵀ id e id

private lemma isUnit_map_algebraMap {F L κ : Type*} [Field F] [Field L] [Algebra F L]
    [Fintype κ] [DecidableEq κ] {P : Matrix κ κ F} (hP : IsUnit P) :
    IsUnit (P.map (algebraMap F L)) := by
  simpa only [RingHom.mapMatrix_apply] using hP.map (algebraMap F L).mapMatrix

private lemma map_fromBlocks_one_right {F L κ μ : Type*} [Field F] [Field L] [Algebra F L]
    [DecidableEq μ] (X : Matrix κ κ F) (V : Matrix κ μ F) :
    (Matrix.fromBlocks X V 0 (1 : Matrix μ μ F)).map (algebraMap F L) =
      Matrix.fromBlocks (X.map (algebraMap F L)) (V.map (algebraMap F L)) 0 1 := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · simp
  · by_cases hij : i = j <;> simp [hij]

/-- Given a linear code `C ≤ (Fin n → L)` over an extension `L / F`, `ℓ ≤ C.hullDim`, and
`Y ∈ \mathrm{GL}_{C.\mathrm{hullDim} - \ell}(F)` with `Y Y^\top - I` invertible, there exists an
`F`-vector rank-equivalent code `C'` with `C'.hullDim = ℓ`. -/
theorem exists_isVectorRankEquivalent_hullDim_eq_of_gl_crux
    {F : Type*} [Field F] {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (C : TauCeti.LinearCode L (Fin n)) {ℓ : ℕ} (hℓ : ℓ ≤ C.hullDim)
    (Y : Matrix.GeneralLinearGroup (Fin (C.hullDim - ℓ)) F) (hY : IsUnit (Y.1 * Y.1ᵀ - 1)) :
    ∃ C' : TauCeti.LinearCode L (Fin n), IsVectorRankEquivalent F C C' ∧ C'.hullDim = ℓ := by
  let h := C.hullDim; let k := Module.finrank L C
  obtain ⟨hhk, _, e, A, B, hG, hli, hAA, hAB, hBB⟩ :=
    exists_systematic_hull_generatorMatrix C (h := h) (k := k) rfl rfl
  let eh : Fin (h - ℓ) ⊕ Fin ℓ ≃ Fin h := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hℓ))
  let X₀ := Matrix.fromBlocks Y.1 0 0 (1 : Matrix (Fin ℓ) (Fin ℓ) F)
  let X : Matrix (Fin h) (Fin h) F := Matrix.reindex eh eh X₀
  let M₀ := Matrix.fromBlocks X 0 0 (1 : Matrix (Fin (n - h)) (Fin (n - h)) F)
  let M : Matrix (Fin n) (Fin n) F := M₀.submatrix e.symm e.symm
  have hM : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdetM : M.det = Y.1.det := by
      change (Matrix.reindex e e M₀).det = Y.1.det
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
        Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rw [hdetM]; exact (Matrix.isUnit_iff_isUnit_det Y.1).mp Y.isUnit
  let M_gl : Matrix.GeneralLinearGroup (Fin n) F := hM.unit
  let G : Matrix (Fin h ⊕ Fin (k - h)) (Fin n) L :=
    (Matrix.fromBlocks (1 : Matrix (Fin h) (Fin h) L) A 0 B).submatrix id e.symm
  let G' := G * M_gl.1.map (algebraMap F L)
  let C' : TauCeti.LinearCode L (Fin n) := G'.generatedBy
  have hG' : C'.IsGeneratorMatrix G' := (TauCeti.LinearCode.isGeneratorMatrix_def C' G').mpr rfl
  have hli' : LinearIndependent L G'.row :=
    (linearIndependent_row_mul_map_algebraMap_iff G M_gl).mpr hli
  refine ⟨C', isVectorRankEquivalent_of_generatorMatrix_mul hG hG' rfl, ?_⟩
  rw [hullDim_eq_sub_rank_mul_transpose hG' hli']
  let XL : Matrix (Fin h) (Fin h) L := X.map (algebraMap F L)
  have hG'_eq : G' = (Matrix.fromBlocks XL A 0 B).submatrix id e.symm := by
    have hM_map : M_gl.1.map (algebraMap F L) =
        (Matrix.fromBlocks XL (0 : Matrix (Fin h) (Fin (n - h)) L) 0 1).submatrix
          e.symm e.symm := by
      rw [IsUnit.unit_spec hM]
      exact congrArg (fun N : Matrix _ _ L ↦ N.submatrix e.symm e.symm)
        (by simpa using map_fromBlocks_one_right (L := L) X (0 : Matrix (Fin h) (Fin (n - h)) F))
    change G * M_gl.1.map (algebraMap F L) = _
    rw [hM_map, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp
  have hGram : G' * G'ᵀ = Matrix.fromBlocks (XL * XLᵀ - 1) 0 0 (B * Bᵀ) := by
    rw [hG'_eq, submatrix_id_equiv_mul_transpose_aux]
    exact fromBlocks_mul_transpose_of_hull_cond XL A B hAA hAB
  let U : Matrix (Fin (h - ℓ)) (Fin (h - ℓ)) L := (Y.1 * Y.1ᵀ - 1).map (algebraMap F L)
  have hXL_sub : (XL * XLᵀ - 1).submatrix eh eh =
      Matrix.fromBlocks U (0 : Matrix (Fin (h - ℓ)) (Fin ℓ) L) 0 0 := by
    have hXL_calc : XL * XLᵀ - 1 = (X * Xᵀ - 1).map (algebraMap F L) := by
      have htr : XLᵀ = (algebraMap F L).mapMatrix Xᵀ := by ext i j; rfl
      change (algebraMap F L).mapMatrix X * XLᵀ - 1 = (algebraMap F L).mapMatrix (X * Xᵀ - 1)
      rw [htr, ← map_mul, ← map_one (algebraMap F L).mapMatrix, ← map_sub]
    have hX_reidx : X * Xᵀ - 1 = Matrix.reindex eh eh (X₀ * X₀ᵀ - 1) := by
      have h1 : (1 : Matrix (Fin h) (Fin h) F) = Matrix.reindexRingEquiv F eh 1 := by simp
      have hmul : X * Xᵀ = Matrix.reindexRingEquiv F eh (X₀ * X₀ᵀ) :=
        (map_mul (Matrix.reindexRingEquiv F eh) X₀ X₀ᵀ).symm
      rw [hmul, h1, ← map_sub, Matrix.coe_reindexRingEquiv]
    have hX_sub : (X * Xᵀ - 1).submatrix eh eh =
        Matrix.fromBlocks (Y.1 * Y.1ᵀ - 1) (0 : Matrix (Fin (h - ℓ)) (Fin ℓ) F) 0 0 := by
      have hs : (Matrix.reindex eh eh (X₀ * X₀ᵀ - 1)).submatrix eh eh = X₀ * X₀ᵀ - 1 := by
        ext i j; simp
      rw [hX_reidx, hs]
      simp only [X₀, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        ← Matrix.fromBlocks_one]
      ext (_ | _) (_ | _) <;> simp [Matrix.one_apply]
    change ((XL * XLᵀ - 1).submatrix eh eh) = _
    rw [hXL_calc, show ((X * Xᵀ - 1).map (algebraMap F L)).submatrix eh eh =
      ((X * Xᵀ - 1).submatrix eh eh).map (algebraMap F L) from rfl, hX_sub]
    ext (_ | _) (_ | _) <;> simp [U]
  let erow := eh.sumCongr (Equiv.refl (Fin (k - h)))
  have hGram_sub : (G' * G'ᵀ).submatrix erow erow =
      Matrix.fromBlocks (Matrix.fromBlocks U (0 : Matrix (Fin (h - ℓ)) (Fin ℓ) L) 0 0)
        0 0 (B * Bᵀ) := by rw [hGram, ← hXL_sub]; ext ((_ | _) | _) ((_ | _) | _) <;> rfl
  have hrank : (G' * G'ᵀ).rank = (h - ℓ) + (k - h) := by
    rw [← Matrix.rank_submatrix (G' * G'ᵀ) erow erow, hGram_sub,
      rank_fromBlocks_three_diag (isUnit_map_algebraMap hY) hBB, Fintype.card_fin,
      Fintype.card_fin]
  rw [hrank, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega

/-- Over a finite field `F` with `3 < Fintype.card F`, every vector rank-metric code
`C ≤ (Fin n → L)` over `L / F` is `F`-equivalent to a code `C'` with `C'.hullDim = ℓ` for every
`ℓ < C.hullDim`. -/
theorem exists_isVectorRankEquivalent_hullDim_eq_of_three_lt_card
    {F : Type*} [Field F] [Fintype F] (hq : 3 < Fintype.card F)
    {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (C : TauCeti.LinearCode L (Fin n)) {ℓ : ℕ} (hℓ : ℓ < C.hullDim) :
    ∃ C' : TauCeti.LinearCode L (Fin n), IsVectorRankEquivalent F C C' ∧ C'.hullDim = ℓ := by
  obtain ⟨Y, hY⟩ := exists_gl_isUnit_mul_transpose_sub_one_of_three_lt_card hq (C.hullDim - ℓ)
  exact exists_isVectorRankEquivalent_hullDim_eq_of_gl_crux C (Nat.le_of_lt hℓ) Y hY

/-- Over any field `F`, every vector rank-metric code `C ≤ (Fin n → L)` over `L / F` with
`2 ≤ C.hullDim` is `F`-equivalent to a code `C'` with `C'.hullDim = ℓ` for every
`ℓ ≤ C.hullDim - 2`. -/
theorem exists_isVectorRankEquivalent_hullDim_eq_of_two_le_hullDim
    (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (C : TauCeti.LinearCode L (Fin n)) (hh : 2 ≤ C.hullDim) {ℓ : ℕ} (hℓ : ℓ ≤ C.hullDim - 2) :
    ∃ C' : TauCeti.LinearCode L (Fin n), IsVectorRankEquivalent F C C' ∧ C'.hullDim = ℓ := by
  obtain ⟨Y, hY⟩ := exists_gl_isUnit_mul_transpose_sub_one_of_two_le F (s := C.hullDim - ℓ)
    (by omega)
  exact exists_isVectorRankEquivalent_hullDim_eq_of_gl_crux C (by omega) Y hY

end MainHullVariation

/-! ### 2. Schur-complement criterion and LCD reduction for hull dimension `1` -/

section HullDimOneSchur

/-- The Gram block `S = B B^\top` of the complementary rows `B` in a systematic hull decomposition
of a code of hull dimension `1`. -/
def hullSchurS {L : Type*} [CommRing L] {r m' : ℕ} (B : Matrix (Fin r) (Fin m') L) :
    Matrix (Fin r) (Fin r) L := B * Bᵀ

/-- Definitional unfolding of `hullSchurS`. -/
theorem hullSchurS_def {L : Type*} [CommRing L] {r m' : ℕ} (B : Matrix (Fin r) (Fin m') L) :
    hullSchurS B = B * Bᵀ := by rfl

/-- The matrix `P = B^\top (B B^\top)^{-1} B` associated with `B`. -/
def hullSchurP {L : Type*} [CommRing L] {r m' : ℕ} (B : Matrix (Fin r) (Fin m') L) :
    Matrix (Fin m') (Fin m') L := Bᵀ * (hullSchurS B)⁻¹ * B

/-- Definitional unfolding of `hullSchurP`. -/
theorem hullSchurP_def {L : Type*} [CommRing L] {r m' : ℕ} (B : Matrix (Fin r) (Fin m') L) :
    hullSchurP B = Bᵀ * (hullSchurS B)⁻¹ * B := by rfl

/-- The complementary symmetric matrix `Q = I - B^\top (B B^\top)^{-1} B`. -/
def hullSchurQ {L : Type*} [CommRing L] {r m' : ℕ} (B : Matrix (Fin r) (Fin m') L) :
    Matrix (Fin m') (Fin m') L := 1 - hullSchurP B

/-- Definitional unfolding of `hullSchurQ`. -/
theorem hullSchurQ_def {L : Type*} [CommRing L] {r m' : ℕ} (B : Matrix (Fin r) (Fin m') L) :
    hullSchurQ B = 1 - hullSchurP B := by rfl

/-- The matrix `hullSchurQ B = I - B^\top (B B^\top)^{-1} B` is symmetric over any commutative
ring `L`. -/
theorem isSymm_hullSchurQ {L : Type*} [CommRing L] {r m' : ℕ} (B : Matrix (Fin r) (Fin m') L) :
    (hullSchurQ B).IsSymm := by
  rw [Matrix.IsSymm, hullSchurQ_def, hullSchurP_def, hullSchurS_def, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- The Schur-complement scalar `f(v) = (v Q v^\top + 2 v A^\top)_{0, 0}` governing whether right
multiplication by `[1, v; 0, I]` reduces the hull dimension from `1` to `0`. -/
def hullVariationScalar {F L : Type*} [CommRing F] [CommRing L] [Algebra F L] {r m' : ℕ}
    (A : Matrix (Fin 1) (Fin m') L) (B : Matrix (Fin r) (Fin m') L)
    (v : Matrix (Fin 1) (Fin m') F) : L :=
  (v.map (algebraMap F L) * hullSchurQ B * (v.map (algebraMap F L))ᵀ +
    (2 : L) • (v.map (algebraMap F L) * Aᵀ)) 0 0

/-- Definitional unfolding of `hullVariationScalar`. -/
theorem hullVariationScalar_def {F L : Type*} [CommRing F] [CommRing L] [Algebra F L] {r m' : ℕ}
    (A : Matrix (Fin 1) (Fin m') L) (B : Matrix (Fin r) (Fin m') L)
    (v : Matrix (Fin 1) (Fin m') F) :
    hullVariationScalar A B v =
      (v.map (algebraMap F L) * hullSchurQ B * (v.map (algebraMap F L))ᵀ +
        (2 : L) • (v.map (algebraMap F L) * Aᵀ)) 0 0 := by rfl

/-- Under `A * Aᵀ + 1 = 0` and `A * Bᵀ = 0` on `1 × m'` and `r × m'` blocks, the Gram matrix of
`[1, A + v; 0, B]` equals `[v v^\top + 2 v A^\top, v B^\top; B v^\top, B B^\top]`. -/
theorem fromBlocks_one_add_mul_transpose
    {F L : Type*} [CommRing F] [CommRing L] [Algebra F L] {r m' : ℕ}
    {A : Matrix (Fin 1) (Fin m') L} {B : Matrix (Fin r) (Fin m') L}
    (hAA : A * Aᵀ + 1 = 0) (hAB : A * Bᵀ = 0) (v : Matrix (Fin 1) (Fin m') F) :
    let vL := v.map (algebraMap F L)
    let G' := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) L) (A + vL) 0 B
    G' * G'ᵀ =
      Matrix.fromBlocks (vL * vLᵀ + (2 : L) • (vL * Aᵀ)) (vL * Bᵀ) (B * vLᵀ) (B * Bᵀ) := by
  intro vL G'
  have hAA' : 1 + A * Aᵀ = 0 := by rw [add_comm]; exact hAA
  have hBA : B * Aᵀ = 0 := by
    rw [← Matrix.transpose_transpose B, ← Matrix.transpose_mul, hAB, Matrix.transpose_zero]
  have hsymm1 : A * vLᵀ = vL * Aᵀ := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    have htr : (vL * Aᵀ)ᵀ 0 0 = (vL * Aᵀ) 0 0 := rfl
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose] at htr
  simp only [G', Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_one,
    Matrix.mul_zero, zero_add, Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_add,
    Matrix.add_mul, Matrix.mul_add, hAB, hBA]
  congr 1
  calc
    1 + (A * Aᵀ + vL * Aᵀ + (A * vLᵀ + vL * vLᵀ))
      = (1 + A * Aᵀ) + (vL * vLᵀ + (vL * Aᵀ + vL * Aᵀ)) := by rw [hsymm1]; abel
    _ = vL * vLᵀ + (2 : L) • (vL * Aᵀ) := by rw [hAA', zero_add, two_smul]

/-- Schur-complement hull-dimension trichotomy: for `A : Matrix (Fin 1) (Fin m') L` and
`B : Matrix (Fin r) (Fin m') L` satisfying `A * Aᵀ + 1 = 0`, `A * Bᵀ = 0`, and `IsUnit (B * Bᵀ)`,
any full-row-rank matrix `G' = [1, A + v; 0, B]` generates a code of hull dimension `0` when
`hullVariationScalar A B v ≠ 0` and `1` when `hullVariationScalar A B v = 0`. -/
theorem hullDim_generatedBy_fromBlocks_one_add
    {F L : Type*} [Field F] [Field L] [DecidableEq L] [Algebra F L] {r m' : ℕ}
    {A : Matrix (Fin 1) (Fin m') L} {B : Matrix (Fin r) (Fin m') L}
    (hAA : A * Aᵀ + 1 = 0) (hAB : A * Bᵀ = 0) (hS : IsUnit (B * Bᵀ))
    (v : Matrix (Fin 1) (Fin m') F)
    (hli : LinearIndependent L
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) L)
        (A + v.map (algebraMap F L)) 0 B).row) :
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) L)
      (A + v.map (algebraMap F L)) 0 B).generatedBy.hullDim =
      if hullVariationScalar A B v ≠ 0 then 0 else 1 := by
  set vL : Matrix (Fin 1) (Fin m') L := v.map (algebraMap F L)
  set G' := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) L) (A + vL) 0 B
  set S : Matrix (Fin r) (Fin r) L := hullSchurS B
  set θ : Matrix (Fin 1) (Fin 1) L := vL * vLᵀ + (2 : L) • (vL * Aᵀ)
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hGram : G' * G'ᵀ = Matrix.fromBlocks θ (vL * Bᵀ) (B * vLᵀ) S :=
    fromBlocks_one_add_mul_transpose hAA hAB v
  have hSchur_00 : (θ - (vL * Bᵀ) * S⁻¹ * (B * vLᵀ)) 0 0 = hullVariationScalar A B v := by
    have hSchur_mat : θ - (vL * Bᵀ) * S⁻¹ * (B * vLᵀ) =
        vL * hullSchurQ B * vLᵀ + (2 : L) • (vL * Aᵀ) := by
      rw [hullSchurQ_def, hullSchurP_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      simp only [Matrix.mul_assoc, θ]; abel
    rw [hSchur_mat, hullVariationScalar_def]
  have hker_elim (x : Fin 1 → L) (y : Fin r → L) :
      Sum.elim x y ∈ LinearMap.ker (G' * G'ᵀ).vecMulLinear ↔
        y = -(S⁻¹ *ᵥ ((B * vLᵀ) *ᵥ x)) ∧ hullVariationScalar A B v * x 0 = 0 := by
    have hsymm : Sum.elim x y ᵥ* (G' * G'ᵀ) = (G' * G'ᵀ) *ᵥ Sum.elim x y := by
      have htr : (G' * G'ᵀ)ᵀ = G' * G'ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [← Matrix.vecMul_transpose, htr]
    have hsum_zero {u₁ : Fin 1 → L} {u₂ : Fin r → L} :
        Sum.elim u₁ u₂ = 0 ↔ u₁ = 0 ∧ u₂ = 0 :=
      ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
        by rintro ⟨rfl, rfl⟩; ext (_ | _) <;> rfl⟩
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, hsymm, hGram, Matrix.fromBlocks_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, hsum_zero]
    have hy_iff : (B * vLᵀ) *ᵥ x + S *ᵥ y = 0 ↔ y = -(S⁻¹ *ᵥ ((B * vLᵀ) *ᵥ x)) := by
      refine ⟨fun hy ↦ ?_, by
        rintro rfl
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hS_mul_inv, Matrix.one_mulVec, add_neg_cancel]⟩
      have hSy : S *ᵥ y = -((B * vLᵀ) *ᵥ x) := eq_neg_of_add_eq_zero_right hy
      rw [← Matrix.one_mulVec y, ← hS_inv_mul, ← Matrix.mulVec_mulVec, hSy, Matrix.mulVec_neg]
    have hx_eval : θ *ᵥ x + (vL * Bᵀ) *ᵥ (-(S⁻¹ *ᵥ ((B * vLᵀ) *ᵥ x))) =
        (θ - (vL * Bᵀ) * S⁻¹ * (B * vLᵀ)) *ᵥ x := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← sub_eq_add_neg,
        ← Matrix.sub_mulVec, Matrix.mul_assoc (vL * Bᵀ) S⁻¹ (B * vLᵀ)]
    constructor
    · rintro ⟨hx, hy⟩
      have hy' := hy_iff.mp hy; refine ⟨hy', ?_⟩
      rw [hy', hx_eval] at hx
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.zero_apply, hSchur_00] using
        congrFun hx 0
    · rintro ⟨rfl, hx0⟩
      refine ⟨?_, hy_iff.mpr rfl⟩
      rw [hx_eval]; ext i; rw [Fin.eq_zero i]
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.zero_apply, hSchur_00] using hx0
  have hmem_ker (w : Fin 1 ⊕ Fin r → L) :
      w ∈ LinearMap.ker (G' * G'ᵀ).vecMulLinear ↔
        w ∘ Sum.inr = -(S⁻¹ *ᵥ ((B * vLᵀ) *ᵥ (w ∘ Sum.inl))) ∧
          hullVariationScalar A B v * w (Sum.inl 0) = 0 := by
    have hw : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by ext (_ | _) <;> rfl
    simpa only [hw, Function.comp_apply] using hker_elim (w ∘ Sum.inl) (w ∘ Sum.inr)
  rw [Submodule.hullDim_def,
    ← (Matrix.kerVecMulLinearMulTransposeEquivEuclideanHull hli).finrank_eq]
  split_ifs with hf
  · have hbot : LinearMap.ker (G' * G'ᵀ).vecMulLinear = ⊥ := by
      rw [eq_bot_iff]; intro w hw
      obtain ⟨hy, hx0⟩ := (hmem_ker w).mp hw
      have hxinl : w ∘ Sum.inl = 0 := by
        ext i; rw [Fin.eq_zero i]; exact (mul_eq_zero.mp hx0).resolve_left hf
      have hyinr : w ∘ Sum.inr = 0 := by
        rw [hy, hxinl, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero]
      ext (i | j); exacts [congrFun hxinl i, congrFun hyinr j]
    rw [hbot, finrank_bot]
  · push Not at hf
    let φ : (Fin 1 → L) ≃ₗ[L] LinearMap.ker (G' * G'ᵀ).vecMulLinear :=
      { toFun := fun x ↦ ⟨Sum.elim x (-(S⁻¹ *ᵥ ((B * vLᵀ) *ᵥ x))),
          (hker_elim x _).mpr ⟨rfl, by simp [hf]⟩⟩
        invFun := fun w ↦ w.1 ∘ Sum.inl
        left_inv := fun _ ↦ rfl
        right_inv := fun w ↦ by
          ext (_ | j); · rfl
          exact (congrFun ((hmem_ker w.1).mp w.2).1 j).symm
        map_add' := fun x₁ x₂ ↦ by ext (_ | _) <;> simp [Matrix.mulVec_add]; abel
        map_smul' := fun c x ↦ by ext (_ | _) <;> simp [Matrix.mulVec_smul] }
    rw [← φ.finrank_eq, Module.finrank_fin_fun]

private lemma quadForm_eq_sum_diag_sq_of_two_eq_zero
    {L : Type*} [CommRing L] {m' : ℕ} {Q : Matrix (Fin m') (Fin m') L}
    (hQ : Q.IsSymm) (h2 : (2 : L) = 0) (x : Matrix (Fin 1) (Fin m') L) :
    (x * Q * xᵀ) 0 0 = ∑ i : Fin m', Q i i * (x 0 i) ^ 2 := by
  let term : Fin m' → Fin m' → L := fun i j ↦ x 0 i * Q i j * x 0 j
  have hterm_symm (i j : Fin m') : term j i = term i j := by
    have hQji : Q j i = Q i j := congrFun (congrFun hQ i) j
    dsimp only [term]; rw [hQji]; ring
  have hsplit (i j : Fin m') : term i j = (if i < j then term i j else 0) +
      (if i = j then term i j else 0) + (if j < i then term i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, ne_of_lt hij, not_lt_of_gt hij]
    · simp
    · simp [hji, ne_of_gt hji, not_lt_of_gt hji]
  have hexpand : (x * Q * xᵀ) 0 0 = ∑ i : Fin m', ∑ j : Fin m', term i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; exact Finset.sum_comm
  have hsum3 : (∑ i : Fin m', ∑ j : Fin m', term i j) =
      (∑ i : Fin m', ∑ j : Fin m', if i < j then term i j else 0) +
      (∑ i : Fin m', ∑ j : Fin m', if i = j then term i j else 0) +
      (∑ i : Fin m', ∑ j : Fin m', if j < i then term i j else 0) := by
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j]
    simp only [Finset.sum_add_distrib]
  have hlower : (∑ i : Fin m', ∑ j : Fin m', if j < i then term i j else 0) =
      ∑ i : Fin m', ∑ j : Fin m', if i < j then term i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hterm_symm j i]
  rw [hexpand, hsum3, hlower]
  set U := ∑ i : Fin m', ∑ j : Fin m', if i < j then term i j else 0
  set D := ∑ i : Fin m', ∑ j : Fin m', if i = j then term i j else 0
  have hUDU : U + D + U = D := by
    have hdouble : U + U = 0 := by rw [← two_mul, h2, zero_mul]
    rw [show U + D + U = (U + U) + D by abel, hdouble, zero_add]
  rw [hUDU]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, term]; ring

/-- Over any field extension `L / F`, if `A : Matrix (Fin 1) (Fin m') L` and
`B : Matrix (Fin r) (Fin m') L` satisfy `A * Aᵀ + 1 = 0` and `A * Bᵀ = 0`, there exists
`v : Matrix (Fin 1) (Fin m') F` over `F` with `hullVariationScalar A B v ≠ 0`. -/
theorem exists_hullVariationScalar_ne_zero
    (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L] {r m' : ℕ}
    {A : Matrix (Fin 1) (Fin m') L} (B : Matrix (Fin r) (Fin m') L)
    (hAA : A * Aᵀ + 1 = 0) (hAB : A * Bᵀ = 0) :
    ∃ v : Matrix (Fin 1) (Fin m') F, hullVariationScalar A B v ≠ 0 := by
  classical
  have hAA_00 : (A * Aᵀ) 0 0 = -1 := by
    have h := congrFun (congrFun hAA 0) 0
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.zero_apply] at h
    exact eq_neg_of_add_eq_zero_left h
  by_cases h2F : (2 : F) = 0
  · have h2L : (2 : L) = 0 := by
      have hm := map_ofNat (algebraMap F L) 2; rwa [h2F, map_zero, eq_comm] at hm
    let Q := hullSchurQ B
    have hQ_symm : Q.IsSymm := isSymm_hullSchurQ B
    have hAPA : A * hullSchurP B * Aᵀ = 0 := by
      rw [hullSchurP_def, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A Bᵀ, hAB, Matrix.zero_mul,
        Matrix.zero_mul, Matrix.zero_mul]
    have hAQA_00 : (A * Q * Aᵀ) 0 0 ≠ 0 := by
      have hAQA : A * Q * Aᵀ = A * Aᵀ := by
        rw [show Q = 1 - hullSchurP B from hullSchurQ_def B, Matrix.mul_sub, Matrix.mul_one,
          Matrix.sub_mul, hAPA, sub_zero]
      rw [hAQA, hAA_00]; exact neg_ne_zero.mpr one_ne_zero
    rw [quadForm_eq_sum_diag_sq_of_two_eq_zero hQ_symm h2L A] at hAQA_00
    have hex_diag : ∃ i : Fin m', Q i i ≠ 0 := by
      by_contra h_all; push Not at h_all
      exact hAQA_00 (Finset.sum_eq_zero fun i _ ↦ by rw [h_all i, zero_mul])
    obtain ⟨i, hi⟩ := hex_diag
    let v : Matrix (Fin 1) (Fin m') F := Matrix.of fun _ j ↦ if j = i then 1 else 0
    refine ⟨v, ?_⟩
    rw [hullVariationScalar_def, h2L, zero_smul, add_zero,
      quadForm_eq_sum_diag_sq_of_two_eq_zero hQ_symm h2L (v.map (algebraMap F L))]
    have hv_eval : (∑ j : Fin m', Q j j * (v.map (algebraMap F L) 0 j) ^ 2) = Q i i := by
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hji; simp [v, hji]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    rwa [hv_eval]
  · have h2L : (2 : L) ≠ 0 := fun h2L0 ↦
      h2F ((algebraMap F L).injective (by rw [map_ofNat, map_zero]; exact h2L0))
    have hex_A : ∃ i : Fin m', A 0 i ≠ 0 := by
      by_contra h_all; push Not at h_all
      have h0 : (A * Aᵀ) 0 0 = 0 := by simp [Matrix.mul_apply, h_all]
      exact neg_ne_zero.mpr one_ne_zero (hAA_00 ▸ h0)
    obtain ⟨i, hi⟩ := hex_A
    let v : Matrix (Fin 1) (Fin m') F := Matrix.of fun _ j ↦ if j = i then 1 else 0
    let vL : Matrix (Fin 1) (Fin m') L := v.map (algebraMap F L)
    have hvA : (vL * Aᵀ) 0 0 = A 0 i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [vL, v]
      · intro j _ hji; simp [vL, v, hji]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    by_cases hv : hullVariationScalar A B v ≠ 0
    · exact ⟨v, hv⟩
    · push Not at hv; refine ⟨-v, ?_⟩
      have hneg_map : (-v).map (algebraMap F L) = -vL := by ext r c; simp [vL]
      have hquad_neg : (-vL) * hullSchurQ B * (-vL)ᵀ = vL * hullSchurQ B * vLᵀ := by
        rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      have hf_neg : hullVariationScalar A B (-v) =
          hullVariationScalar A B v - (2 : L) * ((2 : L) * A 0 i) := by
        rw [hullVariationScalar_def, hullVariationScalar_def, hneg_map, hquad_neg, Matrix.neg_mul]
        change (vL * hullSchurQ B * vLᵀ + (2 : L) • -(vL * Aᵀ)) 0 0 =
          (vL * hullSchurQ B * vLᵀ + (2 : L) • (vL * Aᵀ)) 0 0 - (2 : L) * ((2 : L) * A 0 i)
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, hvA]; ring
      rw [hf_neg, hv, zero_sub, neg_ne_zero]
      exact mul_ne_zero h2L (mul_ne_zero h2L hi)

/-- Over any field extension `L / F`, every vector rank-metric code `C ≤ (Fin n → L)` with
`C.hullDim = 1` is `F`-equivalent to a linear complementary dual (LCD) code. -/
theorem exists_isVectorRankEquivalent_isLCD_of_hullDim_eq_one
    (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (C : TauCeti.LinearCode L (Fin n)) (hh : C.hullDim = 1) :
    ∃ C' : TauCeti.LinearCode L (Fin n), IsVectorRankEquivalent F C C' ∧ C'.IsLCD := by
  classical
  let k := Module.finrank L C
  obtain ⟨_, _, e, A, B, hG, hli, hAA, hAB, hBB⟩ :=
    exists_systematic_hull_generatorMatrix C (h := 1) (k := k) hh rfl
  obtain ⟨v, hv⟩ := exists_hullVariationScalar_ne_zero F B hAA hAB
  let M₀ := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) v 0
    (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) F)
  let M : Matrix (Fin n) (Fin n) F := M₀.submatrix e.symm e.symm
  have hM : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : M.det = 1 := by
      change (Matrix.reindex e e M₀).det = 1
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one,
        mul_one]
    rw [hdet]; exact isUnit_one
  let M_gl : Matrix.GeneralLinearGroup (Fin n) F := hM.unit
  let G : Matrix (Fin 1 ⊕ Fin (k - 1)) (Fin n) L :=
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) L) A 0 B).submatrix id e.symm
  let G' := G * M_gl.1.map (algebraMap F L)
  let C' : TauCeti.LinearCode L (Fin n) := G'.generatedBy
  have hG' : C'.IsGeneratorMatrix G' := (TauCeti.LinearCode.isGeneratorMatrix_def C' G').mpr rfl
  have hli' : LinearIndependent L G'.row :=
    (linearIndependent_row_mul_map_algebraMap_iff G M_gl).mpr hli
  refine ⟨C', isVectorRankEquivalent_of_generatorMatrix_mul hG hG' rfl,
    (Submodule.isLCD_iff_hullDim_eq_zero C').mpr ?_⟩
  let vL : Matrix (Fin 1) (Fin (n - 1)) L := v.map (algebraMap F L)
  let G₁ := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) L) (A + vL) 0 B
  have hG'_eq : G' = G₁.submatrix id e.symm := by
    have hM_map : M_gl.1.map (algebraMap F L) =
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) L) vL 0 1).submatrix e.symm e.symm := by
      rw [IsUnit.unit_spec hM]
      exact congrArg (fun N : Matrix _ _ L ↦ N.submatrix e.symm e.symm)
        (by simpa [vL] using map_fromBlocks_one_right (L := L) (1 : Matrix (Fin 1) (Fin 1) F) v)
    change G * M_gl.1.map (algebraMap F L) = _
    rw [hM_map, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [G₁, add_comm vL A]
  have hli₁ : LinearIndependent L G₁.row := by
    let fe : (Fin 1 ⊕ Fin (n - 1) → L) ≃ₗ[L] (Fin n → L) := LinearEquiv.funCongrLeft L L e.symm
    have hrow : (G₁.submatrix id e.symm).row = fe.toLinearMap ∘ G₁.row := by ext r j; rfl
    rw [hG'_eq, hrow] at hli'
    exact (LinearMap.linearIndependent_iff fe.toLinearMap (LinearEquiv.ker fe)).mp hli'
  have hC'_hull : C'.hullDim = G₁.generatedBy.hullDim := by
    change G'.generatedBy.hullDim = G₁.generatedBy.hullDim
    rw [hG'_eq, Matrix.generatedBy_submatrix_equiv]
    exact Submodule.hullDim_map_funCongrLeft G₁.generatedBy e
  rw [hC'_hull, hullDim_generatedBy_fromBlocks_one_add hAA hAB hBB v hli₁,
    ite_eq_left_iff.mpr fun h ↦ absurd hv h]

end HullDimOneSchur

/-! ### 3. Universal LCD equivalence for vector rank-metric codes -/

section VectorRankLCDEquivalence

/-- Over any finite base field `F`, every vector rank-metric code `C ≤ (Fin n → L)` over `L / F`
is `F`-equivalent to an LCD code, combining the `|F| > 3`, `2 ≤ C.hullDim`, and `C.hullDim = 1`
hull-variation theorems. -/
theorem exists_isVectorRankEquivalent_isLCD_of_finite
    (F : Type*) [Field F] [Finite F] {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (C : TauCeti.LinearCode L (Fin n)) :
    ∃ C' : TauCeti.LinearCode L (Fin n), IsVectorRankEquivalent F C C' ∧ C'.IsLCD := by
  let _ : Fintype F := Fintype.ofFinite F
  by_cases h0 : C.hullDim = 0
  · exact ⟨C, IsVectorRankEquivalent.refl C, (Submodule.isLCD_iff_hullDim_eq_zero C).mpr h0⟩
  · by_cases hq : 3 < Fintype.card F
    · obtain ⟨C', hEq, hhull⟩ :=
        exists_isVectorRankEquivalent_hullDim_eq_of_three_lt_card hq C (Nat.pos_of_ne_zero h0)
      exact ⟨C', hEq, (Submodule.isLCD_iff_hullDim_eq_zero C').mpr hhull⟩
    · by_cases h1 : C.hullDim = 1
      · exact exists_isVectorRankEquivalent_isLCD_of_hullDim_eq_one F C h1
      · obtain ⟨C', hEq, hhull⟩ :=
          exists_isVectorRankEquivalent_hullDim_eq_of_two_le_hullDim F C (by omega) (Nat.zero_le _)
        exact ⟨C', hEq, (Submodule.isLCD_iff_hullDim_eq_zero C').mpr hhull⟩

/-- Over any base field `F`, every vector rank-metric code `C ≤ (Fin n → L)` over `L / F` is
`F`-equivalent to an LCD code. -/
theorem exists_isVectorRankEquivalent_isLCD
    (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (C : TauCeti.LinearCode L (Fin n)) :
    ∃ C' : TauCeti.LinearCode L (Fin n), IsVectorRankEquivalent F C C' ∧ C'.IsLCD := by
  by_cases h0 : C.hullDim = 0
  · exact ⟨C, IsVectorRankEquivalent.refl C, (Submodule.isLCD_iff_hullDim_eq_zero C).mpr h0⟩
  · by_cases h1 : C.hullDim = 1
    · exact exists_isVectorRankEquivalent_isLCD_of_hullDim_eq_one F C h1
    · obtain ⟨C', hEq, hhull⟩ :=
        exists_isVectorRankEquivalent_hullDim_eq_of_two_le_hullDim F C (by omega) (Nat.zero_le _)
      exact ⟨C', hEq, (Submodule.isLCD_iff_hullDim_eq_zero C').mpr hhull⟩

end VectorRankLCDEquivalence

/-! ### 4. Hull variation for associated matrix codes and extended block codes -/

section AssociatedCodeHullVariation

/-- Over a finite field `F` with `3 < Fintype.card F` and a self-dual `F`-basis `b` of `L`, the
associated matrix code `assocMatrixCode b C` is equivalent to a matrix code `D'` with
`matrixHullDim D' = m * ℓ` for every `ℓ < C.hullDim`. -/
theorem exists_isMatrixCodeEquivalent_matrixHullDim_eq_of_three_lt_card
    {F : Type*} [Field F] [Fintype F] (hq : 3 < Fintype.card F)
    {L : Type*} [Field L] [Algebra F L] {n m : ℕ} {b : Module.Basis (Fin m) F L}
    (hb : IsSelfDualBasis b) (C : TauCeti.LinearCode L (Fin n)) {ℓ : ℕ} (hℓ : ℓ < C.hullDim) :
    ∃ D' : Submodule F (Matrix (Fin n) (Fin m) F),
      IsMatrixCodeEquivalent (assocMatrixCode b C) D' ∧ matrixHullDim D' = m * ℓ := by
  obtain ⟨C', hEq, hhull⟩ := exists_isVectorRankEquivalent_hullDim_eq_of_three_lt_card hq C hℓ
  refine ⟨assocMatrixCode b C', hEq.isMatrixCodeEquivalent_assocMatrixCode b, ?_⟩
  rw [matrixHullDim_assocMatrixCode_of_isSelfDualBasis hb C', hhull]

/-- Given a self-dual `F`-basis `b` of `L` and `C ≤ (Fin n → L)` with `2 ≤ C.hullDim`, the
associated matrix code `assocMatrixCode b C` is equivalent to a matrix code `D'` with
`matrixHullDim D' = m * ℓ` for every `ℓ ≤ C.hullDim - 2`. -/
theorem exists_isMatrixCodeEquivalent_matrixHullDim_eq_of_two_le_hullDim
    {F L : Type*} [Field F] [Field L] [Algebra F L] {n m : ℕ} {b : Module.Basis (Fin m) F L}
    (hb : IsSelfDualBasis b) (C : TauCeti.LinearCode L (Fin n)) (hh : 2 ≤ C.hullDim)
    {ℓ : ℕ} (hℓ : ℓ ≤ C.hullDim - 2) :
    ∃ D' : Submodule F (Matrix (Fin n) (Fin m) F),
      IsMatrixCodeEquivalent (assocMatrixCode b C) D' ∧ matrixHullDim D' = m * ℓ := by
  obtain ⟨C', hEq, hhull⟩ := exists_isVectorRankEquivalent_hullDim_eq_of_two_le_hullDim F C hh hℓ
  refine ⟨assocMatrixCode b C', hEq.isMatrixCodeEquivalent_assocMatrixCode b, ?_⟩
  rw [matrixHullDim_assocMatrixCode_of_isSelfDualBasis hb C', hhull]

/-- Given a self-dual `F`-basis `b` of `L` and `C ≤ (Fin n → L)` with `C.hullDim = 1`, the
associated matrix code `assocMatrixCode b C` is equivalent to an LCD matrix code `D'`. -/
theorem exists_isMatrixCodeEquivalent_isMatrixLCD_of_hullDim_eq_one
    {F L : Type*} [Field F] [Field L] [Algebra F L] {n m : ℕ} {b : Module.Basis (Fin m) F L}
    (hb : IsSelfDualBasis b) (C : TauCeti.LinearCode L (Fin n)) (hh : C.hullDim = 1) :
    ∃ D' : Submodule F (Matrix (Fin n) (Fin m) F),
      IsMatrixCodeEquivalent (assocMatrixCode b C) D' ∧ IsMatrixLCD D' := by
  obtain ⟨C', hEq, hLCD⟩ := exists_isVectorRankEquivalent_isLCD_of_hullDim_eq_one F C hh
  exact ⟨assocMatrixCode b C', hEq.isMatrixCodeEquivalent_assocMatrixCode b,
    (isMatrixLCD_assocMatrixCode_iff_of_isSelfDualBasis hb C').mpr hLCD⟩

/-- Given a self-dual `F`-basis `b` of `L`, every associated matrix code `assocMatrixCode b C` is
equivalent to an LCD matrix code `D'`. -/
theorem exists_isMatrixCodeEquivalent_isMatrixLCD
    {F L : Type*} [Field F] [Field L] [Algebra F L] {n m : ℕ} {b : Module.Basis (Fin m) F L}
    (hb : IsSelfDualBasis b) (C : TauCeti.LinearCode L (Fin n)) :
    ∃ D' : Submodule F (Matrix (Fin n) (Fin m) F),
      IsMatrixCodeEquivalent (assocMatrixCode b C) D' ∧ IsMatrixLCD D' := by
  obtain ⟨C', hEq, hLCD⟩ := exists_isVectorRankEquivalent_isLCD F C
  exact ⟨assocMatrixCode b C', hEq.isMatrixCodeEquivalent_assocMatrixCode b,
    (isMatrixLCD_assocMatrixCode_iff_of_isSelfDualBasis hb C').mpr hLCD⟩

/-- Over a finite field `F` with `3 < Fintype.card F` and a self-dual `F`-basis `b` of `L`, the
extended block code `assocExtendedBlockCode b C` is linear `n × m` matrix-equivalent to a block
code `D'` with `D'.hullDim = m * ℓ` for every `ℓ < C.hullDim`. -/
theorem exists_isLinearMatrixEquivalent_hullDim_eq_of_three_lt_card
    {F : Type*} [Field F] [Fintype F] (hq : 3 < Fintype.card F)
    {L : Type*} [Field L] [Algebra F L] {n m : ℕ} {b : Module.Basis (Fin m) F L}
    (hb : IsSelfDualBasis b) (C : TauCeti.LinearCode L (Fin n)) {ℓ : ℕ} (hℓ : ℓ < C.hullDim) :
    ∃ D' : TauCeti.LinearCode F (Fin (n * m)),
      IsLinearMatrixEquivalent (assocExtendedBlockCode b C) D' ∧ D'.hullDim = m * ℓ := by
  obtain ⟨C', hEq, hhull⟩ := exists_isVectorRankEquivalent_hullDim_eq_of_three_lt_card hq C hℓ
  refine ⟨assocExtendedBlockCode b C', hEq.isLinearMatrixEquivalent_assocExtendedBlockCode b, ?_⟩
  rw [hullDim_assocExtendedBlockCode_of_isSelfDualBasis hb C', hhull]

/-- Given a self-dual `F`-basis `b` of `L` and `C ≤ (Fin n → L)` with `2 ≤ C.hullDim`, the
extended block code `assocExtendedBlockCode b C` is linear `n × m` matrix-equivalent to a block
code `D'` with `D'.hullDim = m * ℓ` for every `ℓ ≤ C.hullDim - 2`. -/
theorem exists_isLinearMatrixEquivalent_hullDim_eq_of_two_le_hullDim
    {F L : Type*} [Field F] [Field L] [Algebra F L] {n m : ℕ} {b : Module.Basis (Fin m) F L}
    (hb : IsSelfDualBasis b) (C : TauCeti.LinearCode L (Fin n)) (hh : 2 ≤ C.hullDim)
    {ℓ : ℕ} (hℓ : ℓ ≤ C.hullDim - 2) :
    ∃ D' : TauCeti.LinearCode F (Fin (n * m)),
      IsLinearMatrixEquivalent (assocExtendedBlockCode b C) D' ∧ D'.hullDim = m * ℓ := by
  obtain ⟨C', hEq, hhull⟩ := exists_isVectorRankEquivalent_hullDim_eq_of_two_le_hullDim F C hh hℓ
  refine ⟨assocExtendedBlockCode b C', hEq.isLinearMatrixEquivalent_assocExtendedBlockCode b, ?_⟩
  rw [hullDim_assocExtendedBlockCode_of_isSelfDualBasis hb C', hhull]

/-- Given a self-dual `F`-basis `b` of `L` and `C ≤ (Fin n → L)` with `C.hullDim = 1`, the
extended block code `assocExtendedBlockCode b C` is linear `n × m` matrix-equivalent to an LCD
block code `D'`. -/
theorem exists_isLinearMatrixEquivalent_isLCD_of_hullDim_eq_one
    {F L : Type*} [Field F] [Field L] [Algebra F L] {n m : ℕ} {b : Module.Basis (Fin m) F L}
    (hb : IsSelfDualBasis b) (C : TauCeti.LinearCode L (Fin n)) (hh : C.hullDim = 1) :
    ∃ D' : TauCeti.LinearCode F (Fin (n * m)),
      IsLinearMatrixEquivalent (assocExtendedBlockCode b C) D' ∧ D'.IsLCD := by
  obtain ⟨C', hEq, hLCD⟩ := exists_isVectorRankEquivalent_isLCD_of_hullDim_eq_one F C hh
  exact ⟨assocExtendedBlockCode b C', hEq.isLinearMatrixEquivalent_assocExtendedBlockCode b,
    (isLCD_assocExtendedBlockCode_iff_of_isSelfDualBasis hb C').mpr hLCD⟩

/-- Given a self-dual `F`-basis `b` of `L`, every associated extended block code
`assocExtendedBlockCode b C` is linear `n × m` matrix-equivalent to an LCD block code `D'`. -/
theorem exists_isLinearMatrixEquivalent_isLCD
    {F L : Type*} [Field F] [Field L] [Algebra F L] {n m : ℕ} {b : Module.Basis (Fin m) F L}
    (hb : IsSelfDualBasis b) (C : TauCeti.LinearCode L (Fin n)) :
    ∃ D' : TauCeti.LinearCode F (Fin (n * m)),
      IsLinearMatrixEquivalent (assocExtendedBlockCode b C) D' ∧ D'.IsLCD := by
  obtain ⟨C', hEq, hLCD⟩ := exists_isVectorRankEquivalent_isLCD F C
  exact ⟨assocExtendedBlockCode b C', hEq.isLinearMatrixEquivalent_assocExtendedBlockCode b,
    (isLCD_assocExtendedBlockCode_iff_of_isSelfDualBasis hb C').mpr hLCD⟩

end AssociatedCodeHullVariation

end Papers.arxiv_2505_08506
