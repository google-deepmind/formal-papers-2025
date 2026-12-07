module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Willem van Beek, Victorita Dolean, Ben
   Moseley, "Local Feature Filtering for Scalable and Well-Conditioned Domain-Decomposed Random
   Feature Methods", arXiv:2506.17626 (v2), https://arxiv.org/abs/2506.17626. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BlockSparse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Logic.Equiv.Fin.Basic

import PaperLib.Analysis.Matrix.JordanWielandtSpectrum
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Condition Number Bound for Overlapping Subdomain Preconditioned Matrices

Section 3.4 of van Beek, Dolean, and Moseley ("Local Feature Filtering for Scalable and
Well-Conditioned Domain-Decomposed Random Feature Methods", `arXiv:2506.17626v2`) under standard
Lean axioms: Gram decomposition `Qᵀ * Q = 1 + E`, `(2J - 1)`-block and `eq:Q` realizations,
Theorem 3.2 (`th:cond-bound`), Remarks (`L677-700`) including exact `J = 2` Jordan–Wielandt
spectrum and condition number, non-vacuity witness, and `eq:Q` errata counterexamples.
-/

public section
namespace Papers.arxiv_2506_17626
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Block-Column Matrix `Q` and Gram Decomposition (`Qᵀ * Q = 1 + E`) -/
section GramDecomposition
variable {J K N : ℕ} (Qhat : Fin J → Matrix (Fin N) (Fin K) ℝ)
/-- Assemble `J` column blocks `Qhat j : Matrix (Fin N) (Fin K) ℝ` into an `N × (J × K)` matrix. -/
def overlapBlockMatrix : Matrix (Fin N) (Fin J × Fin K) ℝ := Matrix.of fun i jc ↦ Qhat jc.1 i jc.2
theorem overlapBlockMatrix_def :
    overlapBlockMatrix Qhat = Matrix.of fun i jc ↦ Qhat jc.1 i jc.2 := by rfl
@[simp, grind =] theorem overlapBlockMatrix_apply (i : Fin N) (jc : Fin J × Fin K) :
    overlapBlockMatrix Qhat i jc = Qhat jc.1 i jc.2 := by rfl
/-- `Fin (J * K)`-reindexed block-column matrix via `finProdFinEquiv`. -/
def overlapBlockMatrixFin : Matrix (Fin N) (Fin (J * K)) ℝ :=
  (overlapBlockMatrix Qhat).submatrix id finProdFinEquiv.symm
theorem overlapBlockMatrixFin_def : overlapBlockMatrixFin Qhat =
    (overlapBlockMatrix Qhat).submatrix id finProdFinEquiv.symm := by rfl
@[simp, grind =] theorem overlapBlockMatrixFin_apply (i : Fin N) (ℓ : Fin (J * K)) :
    overlapBlockMatrixFin Qhat i ℓ =
      Qhat (finProdFinEquiv.symm ℓ).1 i (finProdFinEquiv.symm ℓ).2 := by rfl
/-- Adjacent column-block inner product `A_j = (Qhat j)ᵀ * Qhat (j + 1)`. -/
def adjInteraction (j : Fin (J - 1)) : Matrix (Fin K) (Fin K) ℝ :=
  (Qhat ⟨j.1, by omega⟩)ᵀ * Qhat ⟨j.1 + 1, by omega⟩
theorem adjInteraction_def (j : Fin (J - 1)) :
    adjInteraction Qhat j = (Qhat ⟨j.1, by omega⟩)ᵀ * Qhat ⟨j.1 + 1, by omega⟩ := by rfl
@[simp, grind =] theorem adjInteraction_apply (j : Fin (J - 1)) (r c : Fin K) :
    adjInteraction Qhat j r c = ((Qhat ⟨j.1, by omega⟩)ᵀ * Qhat ⟨j.1 + 1, by omega⟩) r c := by rfl
/-- Symmetric block-tridiagonal off-diagonal Gram matrix with superdiagonal blocks `E_blocks`. -/
def gramOffDiag (E_blocks : Fin (J - 1) → Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin J × Fin K) (Fin J × Fin K) ℝ := Matrix.of fun ⟨i, r⟩ ⟨j, c⟩ ↦
  if _ : i.1 + 1 = j.1 then E_blocks ⟨i.1, by omega⟩ r c
  else if _ : j.1 + 1 = i.1 then (E_blocks ⟨j.1, by omega⟩)ᵀ r c else 0
theorem gramOffDiag_def (E_blocks : Fin (J - 1) → Matrix (Fin K) (Fin K) ℝ) :
    gramOffDiag E_blocks = Matrix.of fun ⟨i, r⟩ ⟨j, c⟩ ↦
      if _ : i.1 + 1 = j.1 then E_blocks ⟨i.1, by omega⟩ r c
      else if _ : j.1 + 1 = i.1 then (E_blocks ⟨j.1, by omega⟩)ᵀ r c else 0 := by rfl
@[simp, grind =] theorem gramOffDiag_apply (E_blocks : Fin (J - 1) → Matrix (Fin K) (Fin K) ℝ)
    (i j : Fin J) (r c : Fin K) : gramOffDiag E_blocks (i, r) (j, c) =
      if _ : i.1 + 1 = j.1 then E_blocks ⟨i.1, by omega⟩ r c
      else if _ : j.1 + 1 = i.1 then (E_blocks ⟨j.1, by omega⟩)ᵀ r c else 0 := by rfl
theorem gramOffDiag_isSymm (E_blocks : Fin (J - 1) → Matrix (Fin K) (Fin K) ℝ) :
    (gramOffDiag E_blocks).IsSymm := by
  ext ⟨i, r⟩ ⟨j, c⟩; simp only [Matrix.transpose_apply, gramOffDiag_apply]
  by_cases h1 : i.1 + 1 = j.1
  · simp [h1, show ¬ j.1 + 1 = i.1 by omega]
  · by_cases h2 : j.1 + 1 = i.1 <;> simp [h1, h2]
theorem prodBlock_gramOffDiag (E_blocks : Fin (J - 1) → Matrix (Fin K) (Fin K) ℝ) (i j : Fin J) :
    Matrix.prodBlock (gramOffDiag E_blocks) i j =
      if _ : i.1 + 1 = j.1 then E_blocks ⟨i.1, by omega⟩
      else if _ : j.1 + 1 = i.1 then (E_blocks ⟨j.1, by omega⟩)ᵀ else 0 := by
  ext r c; rw [Matrix.prodBlock_apply, gramOffDiag_apply]; split_ifs <;> rfl
theorem prodBlock_overlapGram (i j : Fin J) :
    Matrix.prodBlock ((overlapBlockMatrix Qhat)ᵀ * overlapBlockMatrix Qhat) i j =
      (Qhat i)ᵀ * Qhat j := by
  ext r c; simp [Matrix.prodBlock_apply, Matrix.mul_apply, overlapBlockMatrix_apply]
/-- Gram decomposition `Qᵀ * Q = I + E` for orthonormal blocks with non-adjacent orthogonality. -/
theorem overlapGram_eq_one_add_gramOffDiag (hOrtho : ∀ j : Fin J, (Qhat j).IsUnitaryCols)
    (hNonAdj : ∀ i j : Fin J, 1 < ((i : ℤ) - j).natAbs → (Qhat i)ᵀ * Qhat j = 0) :
    (overlapBlockMatrix Qhat)ᵀ * overlapBlockMatrix Qhat =
      1 + gramOffDiag (adjInteraction Qhat) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  have hblk : ((overlapBlockMatrix Qhat)ᵀ * overlapBlockMatrix Qhat) (i, r) (j, c) =
      ((Qhat i)ᵀ * Qhat j) r c := by
    simpa [Matrix.prodBlock_apply] using congrFun (congrFun (prodBlock_overlapGram Qhat i j) r) c
  rw [hblk, Matrix.add_apply, gramOffDiag_apply]; by_cases hij : i = j
  · subst hij; have ho : (Qhat i)ᵀ * Qhat i = 1 := by
      simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hOrtho i
    simp [ho, Matrix.one_apply]
  · rw [show (1 : Matrix (Fin J × Fin K) (Fin J × Fin K) ℝ) (i, r) (j, c) = 0 by simp [hij],
      zero_add]; by_cases h1 : i.1 + 1 = j.1
    · simp [h1, adjInteraction_apply, (Fin.ext rfl : (⟨i.1, by omega⟩ : Fin J) = i)]
    · by_cases h2 : j.1 + 1 = i.1
      · simp [h1, h2, adjInteraction_apply, (Fin.ext rfl : (⟨j.1, by omega⟩ : Fin J) = j),
          Matrix.mul_apply, mul_comm]
      · simp [h1, h2, hNonAdj i j (by have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega)]
end GramDecomposition

/-! ### 2. Concrete Overlapping Block Realizations (`L600-604` and `eq:Q`) -/
section BlockRealizations
/-- Row count of the `(2J - 1)`-block partition (`L600-604`). -/
def interiorOverlapRowDim {J : ℕ} (k : Fin J → ℕ) (ℓ : Fin (J - 1) → ℕ) : ℕ :=
  (∑ j : Fin J, k j) + ∑ j : Fin (J - 1), ℓ j
theorem interiorOverlapRowDim_def {J : ℕ} (k : Fin J → ℕ) (ℓ : Fin (J - 1) → ℕ) :
    interiorOverlapRowDim k ℓ = (∑ j : Fin J, k j) + ∑ j : Fin (J - 1), ℓ j := by rfl
/-- Row-index equivalence for the `(2J - 1)`-block interior/overlap partition. -/
def interiorOverlapRowEquiv {J : ℕ} (k : Fin J → ℕ) (ℓ : Fin (J - 1) → ℕ) :
    ((Σ j : Fin J, Fin (k j)) ⊕ (Σ j : Fin (J - 1), Fin (ℓ j))) ≃
      Fin (interiorOverlapRowDim k ℓ) :=
  (Equiv.sumCongr finSigmaFinEquiv finSigmaFinEquiv).trans finSumFinEquiv
section InteriorOverlap
variable {J K : ℕ} {k : Fin J → ℕ} {ℓ : Fin (J - 1) → ℕ}
  (Q_int : ∀ j : Fin J, Matrix (Fin (k j)) (Fin K) ℝ)
  (Q_left Q_right : ∀ j : Fin (J - 1), Matrix (Fin (ℓ j)) (Fin K) ℝ)
/-- Column blocks of the `(2J - 1)`-block interior/overlap realization. -/
def interiorOverlapBlocks : Fin J → Matrix (Fin (interiorOverlapRowDim k ℓ)) (Fin K) ℝ :=
  fun i ↦ Matrix.of fun n c ↦ match (interiorOverlapRowEquiv k ℓ).symm n with
    | Sum.inl ⟨j, r⟩ => if h : j = i then Q_int i (h ▸ r) c else 0
    | Sum.inr ⟨j, r⟩ =>
      if i.1 = j.1 then Q_left j r c else if i.1 = j.1 + 1 then Q_right j r c else 0
@[simp, grind =] theorem interiorOverlapBlocks_apply_inl (i j : Fin J) (r : Fin (k j))
    (c : Fin K) : interiorOverlapBlocks Q_int Q_left Q_right i
        (interiorOverlapRowEquiv k ℓ (Sum.inl ⟨j, r⟩)) c =
      if h : j = i then Q_int i (h ▸ r) c else 0 := by simp [interiorOverlapBlocks]
@[simp, grind =] theorem interiorOverlapBlocks_apply_inr (i : Fin J) (j : Fin (J - 1))
    (r : Fin (ℓ j)) (c : Fin K) : interiorOverlapBlocks Q_int Q_left Q_right i
        (interiorOverlapRowEquiv k ℓ (Sum.inr ⟨j, r⟩)) c =
      if i.1 = j.1 then Q_left j r c else if i.1 = j.1 + 1 then Q_right j r c else 0 := by
  simp [interiorOverlapBlocks]
/-- Assembled `(2J - 1)`-block-row matrix (`L600-604`). -/
def interiorOverlapBlockMatrix : Matrix (Fin (interiorOverlapRowDim k ℓ)) (Fin J × Fin K) ℝ :=
  overlapBlockMatrix (interiorOverlapBlocks Q_int Q_left Q_right)
theorem interiorOverlapBlockMatrix_def : interiorOverlapBlockMatrix Q_int Q_left Q_right =
    overlapBlockMatrix (interiorOverlapBlocks Q_int Q_left Q_right) := by rfl
@[simp, grind =] theorem interiorOverlapBlockMatrix_apply (n : Fin (interiorOverlapRowDim k ℓ))
    (jc : Fin J × Fin K) : interiorOverlapBlockMatrix Q_int Q_left Q_right n jc =
      interiorOverlapBlocks Q_int Q_left Q_right jc.1 n jc.2 := by rfl
private lemma interiorOverlapBlocks_mul_apply (i₁ i₂ : Fin J) (c₁ c₂ : Fin K) :
    ((interiorOverlapBlocks Q_int Q_left Q_right i₁)ᵀ *
        interiorOverlapBlocks Q_int Q_left Q_right i₂) c₁ c₂ =
      (if i₁ = i₂ then ((Q_int i₁)ᵀ * Q_int i₁) c₁ c₂ else 0) + ∑ j : Fin (J - 1),
        (if i₁.1 = j.1 ∧ i₂.1 = j.1 then ((Q_left j)ᵀ * Q_left j) c₁ c₂
        else if i₁.1 = j.1 ∧ i₂.1 = j.1 + 1 then ((Q_left j)ᵀ * Q_right j) c₁ c₂
        else if i₁.1 = j.1 + 1 ∧ i₂.1 = j.1 then ((Q_right j)ᵀ * Q_left j) c₁ c₂
        else if i₁.1 = j.1 + 1 ∧ i₂.1 = j.1 + 1 then ((Q_right j)ᵀ * Q_right j) c₁ c₂ else 0) := by
  rw [Matrix.mul_apply, ← (interiorOverlapRowEquiv k ℓ).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sigma, Fintype.sum_sigma]; congr 1
  · by_cases hi : i₁ = i₂
    · subst hi; simp only [↓reduceIte]; rw [Finset.sum_eq_single i₁]
      · rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun r _ ↦ by
          simp only [Matrix.transpose_apply, interiorOverlapBlocks_apply_inl, ↓reduceDIte]
      · exact fun j _ hj ↦ Finset.sum_eq_zero fun r _ ↦ by simp [Matrix.transpose_apply, hj]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      dsimp only [Matrix.transpose_apply]; simp_rw [interiorOverlapBlocks_apply_inl]
      by_cases ha : j = i₁ <;> [subst ha; skip] <;> simp [*]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.transpose_apply, interiorOverlapBlocks_apply_inr, Matrix.mul_apply]
    by_cases ha1 : i₁.1 = j.1 <;> by_cases hb1 : i₂.1 = j.1 <;>
      by_cases ha2 : i₁.1 = j.1 + 1 <;> by_cases hb2 : i₂.1 = j.1 + 1 <;> simp [ha1, hb1, ha2, hb2]
theorem interiorOverlapBlocks_nonAdj (i₁ i₂ : Fin J) (h : 1 < ((i₁ : ℤ) - i₂).natAbs) :
    (interiorOverlapBlocks Q_int Q_left Q_right i₁)ᵀ *
      interiorOverlapBlocks Q_int Q_left Q_right i₂ = 0 := by
  ext c₁ c₂; rw [interiorOverlapBlocks_mul_apply]
  simp only [show i₁ ≠ i₂ from fun heq ↦ by subst heq; simp at h, ite_false, zero_add,
    Matrix.zero_apply]; exact Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> first | rfl | omega
theorem adjInteraction_interiorOverlapBlocks (j : Fin (J - 1)) :
    adjInteraction (interiorOverlapBlocks Q_int Q_left Q_right) j = (Q_left j)ᵀ * Q_right j := by
  ext c₁ c₂; rw [adjInteraction_apply, interiorOverlapBlocks_mul_apply]
  simp only [show (⟨j.1, by omega⟩ : Fin J) ≠ ⟨j.1 + 1, by omega⟩ from
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, ↓reduceIte, zero_add]
  refine (Finset.sum_eq_single j (fun m _ hm ↦ ?_) fun hm ↦ absurd (Finset.mem_univ _) hm).trans
    (by simp)
  have hmj : m.1 ≠ j.1 := fun h ↦ hm (Fin.ext h)
  split_ifs with h1 h2 h3 h4 <;>
    first | rfl | exact False.elim (hmj h1.1.symm) | exact False.elim (hmj h2.1.symm) |
      (exfalso; have := h3.1; have := h3.2; omega) | (exfalso; have := h4.2; omega)
theorem interiorOverlapBlocks_transpose_mul_self (i : Fin J) :
    (interiorOverlapBlocks Q_int Q_left Q_right i)ᵀ *
        interiorOverlapBlocks Q_int Q_left Q_right i =
      (Q_int i)ᵀ * Q_int i +
        (if h : i.1 < J - 1 then (Q_left ⟨i.1, h⟩)ᵀ * Q_left ⟨i.1, h⟩ else 0) +
        (if h : 0 < i.1 then (Q_right ⟨i.1 - 1, by omega⟩)ᵀ * Q_right ⟨i.1 - 1, by omega⟩
          else 0) := by
  ext c₁ c₂; rw [interiorOverlapBlocks_mul_apply]
  simp only [↓reduceIte, Matrix.add_apply, add_assoc]; congr 1
  have hsplit (j : Fin (J - 1)) :
      (if i.1 = j.1 ∧ i.1 = j.1 then ((Q_left j)ᵀ * Q_left j) c₁ c₂
      else if i.1 = j.1 ∧ i.1 = j.1 + 1 then ((Q_left j)ᵀ * Q_right j) c₁ c₂
      else if i.1 = j.1 + 1 ∧ i.1 = j.1 then ((Q_right j)ᵀ * Q_left j) c₁ c₂
      else if i.1 = j.1 + 1 ∧ i.1 = j.1 + 1 then ((Q_right j)ᵀ * Q_right j) c₁ c₂ else 0) =
      (if i.1 = j.1 then ((Q_left j)ᵀ * Q_left j) c₁ c₂ else 0) +
      (if i.1 = j.1 + 1 then ((Q_right j)ᵀ * Q_right j) c₁ c₂ else 0) := by
    by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.1 = j.1 + 1 <;> simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]; congr 1 <;> split_ifs with hi
  · refine (Finset.sum_eq_single ⟨i.1, hi⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hj (Fin.ext h.symm)))
      fun hm ↦ absurd (Finset.mem_univ _) hm).trans (by simp)
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hi (h ▸ j.2))
  · refine (Finset.sum_eq_single ⟨i.1 - 1, by omega⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hj (Fin.ext (by dsimp; omega))))
      fun hm ↦ absurd (Finset.mem_univ _) hm).trans (by simp [Nat.sub_add_cancel hi])
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hi (by omega))
end InteriorOverlap
/-- Row count of the `J`-block-row lower-bidiagonal realization (`eq:Q`, `L610-618`). -/
def lowerBidiagRowDim {J : ℕ} (k : Fin J → ℕ) : ℕ := ∑ r : Fin J, k r
theorem lowerBidiagRowDim_def {J : ℕ} (k : Fin J → ℕ) :
    lowerBidiagRowDim k = ∑ r : Fin J, k r := by rfl
/-- Row-index equivalence for the `J`-block-row lower-bidiagonal realization (`eq:Q`). -/
def lowerBidiagRowEquiv {J : ℕ} (k : Fin J → ℕ) :
    (Σ r : Fin J, Fin (k r)) ≃ Fin (lowerBidiagRowDim k) := finSigmaFinEquiv
private lemma sum_fin_cast {a b : ℕ} (h : a = b) (f : Fin b → ℝ) :
    ∑ s : Fin a, f (Fin.cast h s) = ∑ s : Fin b, f s := by subst h; simp
section LowerBidiag
variable {J K : ℕ} {k : Fin J → ℕ} (Q_diag : ∀ j : Fin J, Matrix (Fin (k j)) (Fin K) ℝ)
  (Q_sub : ∀ j : Fin (J - 1), Matrix (Fin (k ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) (Fin K) ℝ)
/-- Column blocks of the `J`-block-row lower-bidiagonal matrix (`eq:Q`). -/
def lowerBidiagBlocks : Fin J → Matrix (Fin (lowerBidiagRowDim k)) (Fin K) ℝ :=
  fun i ↦ Matrix.of fun n c ↦ match (lowerBidiagRowEquiv k).symm n with
    | ⟨r, s⟩ => if h1 : r = i then Q_diag i (h1 ▸ s) c
      else if h2 : r.1 = i.1 + 1 then
        Q_sub ⟨i.1, by omega⟩ (Fin.cast (congrArg k (Fin.ext h2)) s) c else 0
@[simp, grind =] theorem lowerBidiagBlocks_apply (i r : Fin J) (s : Fin (k r)) (c : Fin K) :
    lowerBidiagBlocks Q_diag Q_sub i (lowerBidiagRowEquiv k ⟨r, s⟩) c =
      if h1 : r = i then Q_diag i (h1 ▸ s) c
      else if h2 : r.1 = i.1 + 1 then
        Q_sub ⟨i.1, by omega⟩ (Fin.cast (congrArg k (Fin.ext h2)) s) c else 0 := by
  rw [lowerBidiagBlocks, Matrix.of_apply, Equiv.symm_apply_apply]
/-- Assembled `J`-block-row lower-bidiagonal matrix (`eq:Q`, `L610-618`). -/
def lowerBidiagBlockMatrix : Matrix (Fin (lowerBidiagRowDim k)) (Fin J × Fin K) ℝ :=
  overlapBlockMatrix (lowerBidiagBlocks Q_diag Q_sub)
theorem lowerBidiagBlockMatrix_def : lowerBidiagBlockMatrix Q_diag Q_sub =
    overlapBlockMatrix (lowerBidiagBlocks Q_diag Q_sub) := by rfl
@[simp, grind =] theorem lowerBidiagBlockMatrix_apply (n : Fin (lowerBidiagRowDim k))
    (jc : Fin J × Fin K) : lowerBidiagBlockMatrix Q_diag Q_sub n jc =
      lowerBidiagBlocks Q_diag Q_sub jc.1 n jc.2 := by rfl
private lemma lowerBidiagBlocks_mul_apply (i₁ i₂ : Fin J) (c₁ c₂ : Fin K) :
    ((lowerBidiagBlocks Q_diag Q_sub i₁)ᵀ * lowerBidiagBlocks Q_diag Q_sub i₂) c₁ c₂ =
      ∑ r : Fin J, ∑ s : Fin (k r),
        (if h1 : r = i₁ then Q_diag i₁ (h1 ▸ s) c₁
         else if h2 : r.1 = i₁.1 + 1 then
           Q_sub ⟨i₁.1, by omega⟩ (Fin.cast (congrArg k (Fin.ext h2)) s) c₁ else 0) *
        (if h1 : r = i₂ then Q_diag i₂ (h1 ▸ s) c₂
         else if h2 : r.1 = i₂.1 + 1 then
           Q_sub ⟨i₂.1, by omega⟩ (Fin.cast (congrArg k (Fin.ext h2)) s) c₂ else 0) := by
  rw [Matrix.mul_apply, ← (lowerBidiagRowEquiv k).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [Matrix.transpose_apply]; simp_rw [lowerBidiagBlocks_apply]
theorem lowerBidiagBlocks_nonAdj (i₁ i₂ : Fin J) (h : 1 < ((i₁ : ℤ) - i₂).natAbs) :
    (lowerBidiagBlocks Q_diag Q_sub i₁)ᵀ * lowerBidiagBlocks Q_diag Q_sub i₂ = 0 := by
  ext c₁ c₂; rw [lowerBidiagBlocks_mul_apply]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases ha1 : r = i₁
  · simp [show r ≠ i₂ from fun heq ↦ by subst ha1; subst heq; simp at h,
      show ¬ r.1 = i₂.1 + 1 by have := congrArg Fin.val ha1; omega]
  · by_cases ha2 : r.1 = i₁.1 + 1
    · simp [show r ≠ i₂ from fun heq ↦ by have := congrArg Fin.val heq; omega,
        show ¬ r.1 = i₂.1 + 1 by omega]
    · simp [ha1, ha2]
theorem adjInteraction_lowerBidiagBlocks (j : Fin (J - 1)) :
    adjInteraction (lowerBidiagBlocks Q_diag Q_sub) j =
      (Q_sub j)ᵀ * Q_diag ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := by
  ext c₁ c₂; rw [adjInteraction_apply, lowerBidiagBlocks_mul_apply,
    Finset.sum_eq_single ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩]
  · rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun s _ ↦ by
      simp [show (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin J) ≠ ⟨j.1, by omega⟩ from
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega]
  · intro r _ hr; refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases ha1 : r = ⟨j.1, by omega⟩
    · simp [hr, show ¬ r.1 = (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin J).1 + 1 by
        have := congrArg Fin.val ha1; dsimp at *; omega]
    · simp [ha1, show ¬ r.1 = (⟨j.1, by omega⟩ : Fin J).1 + 1 from fun h ↦ hr (Fin.ext h)]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
theorem lowerBidiagBlocks_transpose_mul_self (i : Fin J) :
    (lowerBidiagBlocks Q_diag Q_sub i)ᵀ * lowerBidiagBlocks Q_diag Q_sub i =
      (Q_diag i)ᵀ * Q_diag i +
        (if h : i.1 + 1 < J then (Q_sub ⟨i.1, by omega⟩)ᵀ * Q_sub ⟨i.1, by omega⟩ else 0) := by
  ext c₁ c₂; rw [lowerBidiagBlocks_mul_apply, Matrix.add_apply]
  have hterm (r : Fin J) : (∑ s : Fin (k r),
      (if h1 : r = i then Q_diag i (h1 ▸ s) c₁ else if h2 : r.1 = i.1 + 1 then
        Q_sub ⟨i.1, by omega⟩ (Fin.cast (congrArg k (Fin.ext h2)) s) c₁ else 0) *
      (if h1 : r = i then Q_diag i (h1 ▸ s) c₂ else if h2 : r.1 = i.1 + 1 then
        Q_sub ⟨i.1, by omega⟩ (Fin.cast (congrArg k (Fin.ext h2)) s) c₂ else 0)) =
      (if r = i then ((Q_diag i)ᵀ * Q_diag i) c₁ c₂ else 0) + (if h2 : r.1 = i.1 + 1 then
        let j : Fin (J - 1) := ⟨i.1, by omega⟩; ((Q_sub j)ᵀ * Q_sub j) c₁ c₂ else 0) := by
    by_cases h1 : r = i
    · subst h1; simp [Matrix.mul_apply]
    · by_cases h2 : r.1 = i.1 + 1
      · simp only [h1, ↓reduceDIte, ↓reduceIte, zero_add, h2, Matrix.mul_apply]
        rw [← sum_fin_cast (congrArg k
          (Fin.ext h2 : r = ⟨i.1 + 1, Nat.add_lt_of_lt_sub (by omega : i.1 < J - 1)⟩))]; rfl
      · simp [h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]; congr 1; split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]; · simp
    · exact fun r _ hr ↦ dite_eq_right_iff.mpr fun h ↦ False.elim (hr (Fin.ext h))
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · exact Finset.sum_eq_zero fun r _ ↦ dite_eq_right_iff.mpr fun h ↦ False.elim (hi (h ▸ r.2))
end LowerBidiag
end BlockRealizations

/-! ### 3. Block-Tridiagonal Spectral Norm Bound and Theorem 3.2 (`th:cond-bound`) -/
section TheoremCondBound
/-- Block-tridiagonal norm bound: `‖E_blocks j‖ ≤ α` implies `‖gramOffDiag E_blocks‖ ≤ 2 * α`. -/
theorem l2_opNorm_gramOffDiag_le {J K : ℕ} (E_blocks : Fin (J - 1) → Matrix (Fin K) (Fin K) ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hBound : ∀ j : Fin (J - 1), ‖E_blocks j‖ ≤ α) :
    ‖gramOffDiag E_blocks‖ ≤ 2 * α := by
  let S : Fin J → Finset (Fin J) := fun i ↦ Finset.univ.filter fun j ↦ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  have hsupp (i j : Fin J) (hne : Matrix.prodBlock (gramOffDiag E_blocks) i j ≠ 0) :
      j ∈ S i ∧ i ∈ S j := by
    rw [prodBlock_gramOffDiag] at hne; by_cases h1 : i.1 + 1 = j.1
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1⟩⟩
    · by_cases h2 : j.1 + 1 = i.1
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h2⟩⟩
      · exact False.elim (hne (by simp [h1, h2]))
  have hcard (i : Fin J) : ((S i).card : ℝ) ≤ 2 := by
    have hsub : S i ⊆ (Finset.univ.filter fun j : Fin J ↦ i.1 + 1 = j.1) ∪
        (Finset.univ.filter fun j : Fin J ↦ j.1 + 1 = i.1) := fun j hj ↦
      (Finset.mem_filter.mp hj).2.elim
        (fun h1 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        (fun h2 ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    exact_mod_cast (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
      Nat.add_le_add (Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext <|
          (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
        (Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext <| by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
  have hblk (i j : Fin J) : ‖Matrix.prodBlock (gramOffDiag E_blocks) i j‖ ≤ α := by
    rw [prodBlock_gramOffDiag]; split_ifs with h1 h2
    · exact hBound ⟨i.1, by omega⟩
    · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose (E_blocks ⟨j.1, by omega⟩)).symm ▸ hBound ⟨j.1, by omega⟩
    · simpa using hα
  exact Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2) ▸
    (Matrix.l2_opNorm_le_sqrt_mul_of_prodBlock_support (gramOffDiag E_blocks) S S hsupp hcard
      hcard (by norm_num) (by norm_num) hα hblk)
private lemma norm_sq_toEuclideanLin_eq_inner {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] (Q : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖Q.toEuclideanLin x‖ ^ 2 = ⟪x, (Qᵀ * Q).toEuclideanLin x⟫_ℝ := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    Matrix.conjTranspose_eq_transpose_of_trivial] using Q.inner_toEuclideanLin_toEuclideanLin 1 x
private lemma norm_sq_eigenvector_eq_eigenvalues₀ {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] (Q : Matrix κ ι ℝ) (k : Fin (Fintype.card ι)) :
    ‖((Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.posSemidef_transpose_mul_self Q).isHermitian).eigenvectorBasis
      finrank_euclideanSpace) k‖ = 1 ∧
    ‖Q.toEuclideanLin (((Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.posSemidef_transpose_mul_self Q).isHermitian).eigenvectorBasis
      finrank_euclideanSpace) k)‖ ^ 2 =
      (Matrix.posSemidef_transpose_mul_self Q).isHermitian.eigenvalues₀ k := by
  have hH := (Matrix.posSemidef_transpose_mul_self Q).isHermitian
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hT.eigenvectorBasis finrank_euclideanSpace; refine ⟨b.orthonormal.1 k, ?_⟩
  rw [norm_sq_toEuclideanLin_eq_inner Q (b k), show (Qᵀ * Q).toEuclideanLin (b k) =
      hH.eigenvalues₀ k • b k from hT.apply_eigenvectorBasis finrank_euclideanSpace k,
    real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
private lemma injective_toEuclideanLin_of_eigenvalues₀_last_pos {κ ι : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (Q : Matrix κ ι ℝ)
    (hpos : 0 < (Matrix.posSemidef_transpose_mul_self Q).isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    Function.Injective Q.toEuclideanLin := fun x y hxy ↦ by
  have h0 : Q.toEuclideanLin (x - y) = 0 := Q.toEuclideanLin.map_sub x y ▸ sub_eq_zero.mpr hxy
  have hs := (Matrix.norm_toEuclideanLin_sandwich_of_posSemidef_transpose_mul_self
    (Matrix.posSemidef_transpose_mul_self Q) (x - y)).1; rw [h0, norm_zero] at hs
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hs (Real.sqrt_pos.mpr hpos)) (norm_nonneg _)))
private lemma opNorm_le_and_minPosSingularValue_ge_of_eigenvalues₀ {κ ι : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (Q : Matrix κ ι ℝ) {lo hi : ℝ} (hlo_pos : 0 < lo)
    (hmin : lo ≤ (Matrix.posSemidef_transpose_mul_self Q).isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (hmax : (Matrix.posSemidef_transpose_mul_self Q).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ hi) :
    ‖Q‖ ≤ Real.sqrt hi ∧ Real.sqrt lo ≤ Q.minPosSingularValue := by
  have hPSD := Matrix.posSemidef_transpose_mul_self Q; refine ⟨?_, ?_⟩
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    change ‖Q.toEuclideanLin x‖ ≤ Real.sqrt hi * ‖x‖
    exact (Matrix.norm_toEuclideanLin_sandwich_of_posSemidef_transpose_mul_self hPSD x).2.trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmax) (norm_nonneg _))
  · rw [Q.minPosSingularValue_eq_minSingularValue_of_injective
      (injective_toEuclideanLin_of_eigenvalues₀_last_pos Q (lt_of_lt_of_le hlo_pos hmin))]
    set i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) := ⟨Fintype.card ι - 1, by
      rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have h1 := (Matrix.norm_toEuclideanLin_sandwich_of_posSemidef_transpose_mul_self hPSD
      (Q.toEuclideanLin.rightSingularBasis i)).1
    rw [LinearMap.norm_apply_rightSingularBasis, ← Matrix.minSingularValue_def,
      Q.toEuclideanLin.rightSingularBasis.orthonormal.1 i, mul_one] at h1
    exact (Real.sqrt_le_sqrt hmin).trans h1
section OverlapCond
variable {J K N : ℕ} (Qhat : Fin J → Matrix (Fin N) (Fin K) ℝ)
/-- Two-sided Rayleigh sandwich and eigenvalue bounds for `overlapBlockMatrix`. -/
theorem overlapGram_rayleigh_sandwich (hOrtho : ∀ j : Fin J, (Qhat j).IsUnitaryCols)
    (hNonAdj : ∀ i j : Fin J, 1 < ((i : ℤ) - j).natAbs → (Qhat i)ᵀ * Qhat j = 0)
    {α : ℝ} (hα : 0 ≤ α) (hBound : ∀ j : Fin (J - 1), ‖adjInteraction Qhat j‖ ≤ α)
    (x : EuclideanSpace ℝ (Fin J × Fin K)) :
    (1 - 2 * α) * ‖x‖ ^ 2 ≤ ‖(overlapBlockMatrix Qhat).toEuclideanLin x‖ ^ 2 ∧
      ‖(overlapBlockMatrix Qhat).toEuclideanLin x‖ ^ 2 ≤ (1 + 2 * α) * ‖x‖ ^ 2 := by
  let Q := overlapBlockMatrix Qhat; let E := gramOffDiag (adjInteraction Qhat)
  have hsq : ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 + ⟪x, E.toEuclideanLin x⟫_ℝ := by
    rw [norm_sq_toEuclideanLin_eq_inner Q x, overlapGram_eq_one_add_gramOffDiag Qhat hOrtho hNonAdj,
      map_add, show (1 : Matrix (Fin J × Fin K) (Fin J × Fin K) ℝ).toEuclideanLin = LinearMap.id
        from Matrix.toLpLin_one _, LinearMap.add_apply, LinearMap.id_apply, inner_add_right,
      real_inner_self_eq_norm_sq]
  have hcs : |⟪x, E.toEuclideanLin x⟫_ℝ| ≤ (2 * α) * ‖x‖ ^ 2 :=
    calc |⟪x, E.toEuclideanLin x⟫_ℝ| ≤ ‖x‖ * ‖E.toEuclideanLin x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖E‖ * ‖x‖) := mul_le_mul_of_nonneg_left (E.l2_opNorm_mulVec x) (norm_nonneg _)
      _ = ‖E‖ * ‖x‖ ^ 2 := by ring
      _ ≤ (2 * α) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (l2_opNorm_gramOffDiag_le _ hα hBound) (sq_nonneg _)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hcs; rw [hsq]; exact ⟨by linarith, by linarith⟩
theorem overlapGram_eigenvalues₀_bounds (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (hOrtho : ∀ j : Fin J, (Qhat j).IsUnitaryCols)
    (hNonAdj : ∀ i j : Fin J, 1 < ((i : ℤ) - j).natAbs → (Qhat i)ᵀ * Qhat j = 0)
    {α : ℝ} (hα : 0 ≤ α) (hBound : ∀ j : Fin (J - 1), ‖adjInteraction Qhat j‖ ≤ α) :
    let Q := overlapBlockMatrix Qhat; let hPSD := Matrix.posSemidef_transpose_mul_self Q
    let hpos : 0 < Fintype.card (Fin J × Fin K) := Fintype.card_pos_iff.mpr ⟨(⟨0, hJ⟩, ⟨0, hK⟩)⟩
    1 - 2 * α ≤ hPSD.isHermitian.eigenvalues₀ ⟨Fintype.card (Fin J × Fin K) - 1,
        Nat.sub_lt hpos Nat.one_pos⟩ ∧
      hPSD.isHermitian.eigenvalues₀ ⟨0, hpos⟩ ≤ 1 + 2 * α := by
  intro Q hPSD hpos; let : Nonempty (Fin J × Fin K) := ⟨(⟨0, hJ⟩, ⟨0, hK⟩)⟩
  set b := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hPSD.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  set iLast : Fin (Fintype.card (Fin J × Fin K)) :=
    ⟨Fintype.card (Fin J × Fin K) - 1, Nat.sub_lt hpos Nat.one_pos⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨hn, hq⟩ := norm_sq_eigenvector_eq_eigenvalues₀ Q iLast
    have hb := (overlapGram_rayleigh_sandwich Qhat hOrtho hNonAdj hα hBound (b iLast)).1
    rwa [hq, hn, one_pow, mul_one] at hb
  · obtain ⟨hn, hq⟩ := norm_sq_eigenvector_eq_eigenvalues₀ Q ⟨0, hpos⟩
    have hb := (overlapGram_rayleigh_sandwich Qhat hOrtho hNonAdj hα hBound (b ⟨0, hpos⟩)).2
    rwa [hq, hn, one_pow, mul_one] at hb
/-- **Theorem 3.2 (`th:cond-bound`)**: positive definiteness, full rank `J * K`, and
`Q.rankCondNumber ≤ Real.sqrt ((1 + 2 * α) / (1 - 2 * α))` when `2 * α < 1`. -/
theorem overlapBlockMatrix_condBound (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (hOrtho : ∀ j : Fin J, (Qhat j).IsUnitaryCols)
    (hNonAdj : ∀ i j : Fin J, 1 < ((i : ℤ) - j).natAbs → (Qhat i)ᵀ * Qhat j = 0)
    {α : ℝ} (hα : 0 ≤ α) (hBound : ∀ j : Fin (J - 1), ‖adjInteraction Qhat j‖ ≤ α)
    (hSmall : 2 * α < 1) :
    let Q := overlapBlockMatrix Qhat
    (Qᵀ * Q).PosDef ∧ Q.rank = J * K ∧
      Q.rankCondNumber ≤ Real.sqrt ((1 + 2 * α) / (1 - 2 * α)) := by
  intro Q; let : Nonempty (Fin J × Fin K) := ⟨(⟨0, hJ⟩, ⟨0, hK⟩)⟩
  have hPSD := Matrix.posSemidef_transpose_mul_self Q
  obtain ⟨hmin_eig, hmax_eig⟩ := overlapGram_eigenvalues₀_bounds Qhat hJ hK hOrtho hNonAdj hα hBound
  have hpos_eig := lt_of_lt_of_le (sub_pos.mpr hSmall) hmin_eig
  obtain ⟨hnorm_ub, hmin_lb⟩ := opNorm_le_and_minPosSingularValue_ge_of_eigenvalues₀
    Q (sub_pos.mpr hSmall) hmin_eig hmax_eig
  have hrank : Q.rank = J * K := by simpa [Fintype.card_prod] using
    Matrix.rank_eq_card_of_eigenvalues₀_last_transpose_mul_self_pos hPSD hpos_eig
  rw [Q.rankCondNumber_def, Real.sqrt_div (by linarith)]
  exact ⟨hPSD.posDef_of_eigenvalues₀_last_pos hpos_eig, hrank,
    div_le_div₀ (by positivity) hnorm_ub (Real.sqrt_pos.mpr (sub_pos.mpr hSmall)) hmin_lb⟩
theorem overlapBlockMatrixFin_rank_and_rankCondNumber :
    (overlapBlockMatrixFin Qhat).rank = (overlapBlockMatrix Qhat).rank ∧
      (overlapBlockMatrixFin Qhat).rankCondNumber = (overlapBlockMatrix Qhat).rankCondNumber := by
  let e : Fin (J * K) ≃ Fin J × Fin K := finProdFinEquiv.symm
  have hrank : (overlapBlockMatrixFin Qhat).rank = (overlapBlockMatrix Qhat).rank := by
    simpa [overlapBlockMatrixFin_def] using
      Matrix.rank_submatrix (overlapBlockMatrix Qhat) (Equiv.refl (Fin N)) e
  let U : EuclideanSpace ℝ (Fin (J * K)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin J × Fin K) :=
    { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp ∘ e.symm), invFun := fun y ↦ WithLp.toLp 2 (y.ofLp ∘ e)
      left_inv := fun x ↦ by ext i; simp, right_inv := fun y ↦ by ext i; simp
      map_add' := fun x y ↦ by ext i; rfl, map_smul' := fun c x ↦ by ext i; rfl
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp]; rfl }
  have hlin : (overlapBlockMatrixFin Qhat).toEuclideanLin =
      (overlapBlockMatrix Qhat).toEuclideanLin ∘ₗ (U : EuclideanSpace ℝ (Fin (J * K)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin J × Fin K)) := by
    ext x i
    change ((overlapBlockMatrixFin Qhat) *ᵥ x.ofLp) i = ((overlapBlockMatrix Qhat) *ᵥ (U x).ofLp) i
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← e.sum_comp]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    change overlapBlockMatrixFin Qhat i ℓ * x.ofLp ℓ =
      overlapBlockMatrix Qhat i (e ℓ) * x.ofLp (e.symm (e ℓ))
    rw [e.symm_apply_apply]; rfl
  refine ⟨hrank, ?_⟩
  rw [Matrix.rankCondNumber_eq_div_singularValues, Matrix.rankCondNumber_eq_div_singularValues,
    hlin, LinearMap.singularValues_comp_linearIsometryEquiv _ U, hrank]
/-- `Fin (J * K)`-indexed version of Theorem 3.2 (`th:cond-bound`). -/
theorem overlapBlockMatrixFin_condBound (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (hOrtho : ∀ j : Fin J, (Qhat j).IsUnitaryCols)
    (hNonAdj : ∀ i j : Fin J, 1 < ((i : ℤ) - j).natAbs → (Qhat i)ᵀ * Qhat j = 0)
    {α : ℝ} (hα : 0 ≤ α) (hBound : ∀ j : Fin (J - 1), ‖adjInteraction Qhat j‖ ≤ α)
    (hSmall : 2 * α < 1) :
    let Qfin := overlapBlockMatrixFin Qhat
    (Qfinᵀ * Qfin).PosDef ∧ Qfin.rank = J * K ∧
      Qfin.rankCondNumber ≤ Real.sqrt ((1 + 2 * α) / (1 - 2 * α)) := by
  intro Qfin
  obtain ⟨hPD, hrank, hcond⟩ := overlapBlockMatrix_condBound Qhat hJ hK hOrtho hNonAdj hα hBound
    hSmall
  obtain ⟨hrank_fin, hcond_fin⟩ := overlapBlockMatrixFin_rank_and_rankCondNumber Qhat
  let e : Fin (J * K) ≃ Fin J × Fin K := finProdFinEquiv.symm
  have hgram : Qfinᵀ * Qfin =
      ((overlapBlockMatrix Qhat)ᵀ * overlapBlockMatrix Qhat).submatrix e e := by
    ext a b; rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]; rfl
  exact ⟨hgram ▸ hPD.submatrix e.injective, hrank_fin.trans hrank, hcond_fin ▸ hcond⟩
end OverlapCond
end TheoremCondBound
/-! ### 4. Remarks (`L677-700`): PSD, Invertibility, and Exact `J = 2` Spectrum -/
section Remarks
/-- **Remark 1 (`L677-684`)**: unconditional positive semidefiniteness of `Qᵀ * Q` (and nonnegative
eigenvalues) without assuming `2 * α < 1`, and invertibility when `2 * α < 1`. -/
theorem overlapGram_posSemidef {J K N : ℕ} (Qhat : Fin J → Matrix (Fin N) (Fin K) ℝ) :
    ((overlapBlockMatrix Qhat)ᵀ * overlapBlockMatrix Qhat).PosSemidef ∧
      ∀ k : Fin (Fintype.card (Fin J × Fin K)), 0 ≤
        (Matrix.posSemidef_transpose_mul_self (overlapBlockMatrix Qhat)).isHermitian.eigenvalues₀
          k :=
  ⟨Matrix.posSemidef_transpose_mul_self _, fun k ↦
    Matrix.PosSemidef.eigenvalues₀_nonneg (Matrix.posSemidef_transpose_mul_self _) k⟩
theorem overlapGram_isUnit_of_lt_half {J K N : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (Qhat : Fin J → Matrix (Fin N) (Fin K) ℝ) (hOrtho : ∀ j : Fin J, (Qhat j).IsUnitaryCols)
    (hNonAdj : ∀ i j : Fin J, 1 < ((i : ℤ) - j).natAbs → (Qhat i)ᵀ * Qhat j = 0)
    {α : ℝ} (hα : 0 ≤ α) (hBound : ∀ j : Fin (J - 1), ‖adjInteraction Qhat j‖ ≤ α)
    (hSmall : 2 * α < 1) : IsUnit ((overlapBlockMatrix Qhat)ᵀ * overlapBlockMatrix Qhat) :=
  (overlapBlockMatrix_condBound Qhat hJ hK hOrtho hNonAdj hα hBound hSmall).1.isUnit
/-- Block reindexing equivalence `Fin 2 × Fin K ≃ Fin K ⊕ Fin K` for `J = 2`. -/
def finTwoProdEquiv (K : ℕ) : Fin 2 × Fin K ≃ Fin K ⊕ Fin K where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun s := match s with | Sum.inl k => (0, k) | Sum.inr k => (1, k)
  left_inv p := by rcases p with ⟨j, k⟩; fin_cases j <;> rfl
  right_inv s := by rcases s with k | k <;> rfl
@[simp, grind =] theorem finTwoProdEquiv_symm_inl (K : ℕ) (k : Fin K) :
    (finTwoProdEquiv K).symm (Sum.inl k) = (0, k) := by rfl
@[simp, grind =] theorem finTwoProdEquiv_symm_inr (K : ℕ) (k : Fin K) :
    (finTwoProdEquiv K).symm (Sum.inr k) = (1, k) := by rfl
private lemma fromBlocks_one_eq_one_add_blockDilation {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    Matrix.fromBlocks (1 : Matrix (Fin K) (Fin K) ℝ) A Aᵀ 1 = 1 + Matrix.blockDilation A := by
  rw [Matrix.blockDilation_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]; simp
section FinTwo
variable {K N : ℕ} (Qhat : Fin 2 → Matrix (Fin N) (Fin K) ℝ)
/-- **Remark 2 (`L686-700`)**: `Qᵀ * Q` on `Fin K ⊕ Fin K` is `fromBlocks 1 A₁ A₁ᵀ 1` (`1 ± σ`). -/
theorem overlapGram_finTwo_eq (hOrtho : ∀ j : Fin 2, (Qhat j).IsUnitaryCols) :
    let A₁ := adjInteraction Qhat ⟨0, by decide⟩
    ((overlapBlockMatrix Qhat)ᵀ * overlapBlockMatrix Qhat).submatrix
        (finTwoProdEquiv K).symm (finTwoProdEquiv K).symm = 1 + Matrix.blockDilation A₁ ∧
    ((overlapBlockMatrix Qhat)ᵀ * overlapBlockMatrix Qhat).submatrix
        (finTwoProdEquiv K).symm (finTwoProdEquiv K).symm = Matrix.fromBlocks 1 A₁ A₁ᵀ 1 := by
  intro A₁
  have hsub : ((overlapBlockMatrix Qhat)ᵀ * overlapBlockMatrix Qhat).submatrix
      (finTwoProdEquiv K).symm (finTwoProdEquiv K).symm = Matrix.fromBlocks 1 A₁ A₁ᵀ 1 := by
    rw [overlapGram_eq_one_add_gramOffDiag Qhat hOrtho (fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp at h)]
    ext (r | r) (c | c) <;> simp [Matrix.one_apply, gramOffDiag_apply, A₁, Matrix.transpose_apply]
  exact ⟨hsub.trans (fromBlocks_one_eq_one_add_blockDilation A₁), hsub⟩
theorem spectrum_overlapGram_finTwo (hOrtho : ∀ j : Fin 2, (Qhat j).IsUnitaryCols) :
    let A₁ := adjInteraction Qhat ⟨0, by decide⟩
    spectrum ℝ (Matrix.fromBlocks 1 A₁ A₁ᵀ 1) =
      ((fun s ↦ 1 + s) '' Set.range (fun r : Fin K ↦ A₁.toEuclideanLin.singularValues r)) ∪
      ((fun s ↦ 1 - s) '' Set.range (fun r : Fin K ↦ A₁.toEuclideanLin.singularValues r)) ∧
    spectrum ℝ ((overlapBlockMatrix Qhat)ᵀ * overlapBlockMatrix Qhat) =
      ((fun s ↦ 1 + s) '' Set.range (fun r : Fin K ↦ A₁.toEuclideanLin.singularValues r)) ∪
      ((fun s ↦ 1 - s) '' Set.range (fun r : Fin K ↦ A₁.toEuclideanLin.singularValues r)) := by
  intro A₁
  have hspec_bd := Matrix.spectrum_real_blockDilation_eq_of_card_eq A₁
    (rfl : Fintype.card (Fin K) = Fintype.card (Fin K))
  let e : Fin (Fintype.card (Fin K)) ≃ Fin K := finCongr (Fintype.card_fin K)
  have hspec_one : spectrum ℝ (1 + Matrix.blockDilation A₁) =
      ((fun s ↦ 1 + s) '' Set.range (fun r : Fin K ↦ A₁.toEuclideanLin.singularValues r)) ∪
      ((fun s ↦ 1 - s) '' Set.range (fun r : Fin K ↦ A₁.toEuclideanLin.singularValues r)) := by
    ext μ
    have hshift : μ ∈ spectrum ℝ (algebraMap ℝ _ (1 : ℝ) + Matrix.blockDilation A₁) ↔
        μ - 1 ∈ spectrum ℝ (Matrix.blockDilation A₁) := by
      simpa [sub_add_cancel] using
        (spectrum.add_mem_add_iff (a := Matrix.blockDilation A₁) (r := μ - 1) (s := (1 : ℝ)))
    rw [show (1 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ) = algebraMap ℝ _ (1 : ℝ) from
      (map_one _).symm, hshift, hspec_bd]
    simp only [Set.mem_union, Set.mem_image, Set.mem_range]; constructor
    · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
      · exact Or.inl ⟨_, ⟨e r, rfl⟩, by change 1 + A₁.toEuclideanLin.singularValues r = μ; linarith⟩
      · exact Or.inr ⟨_, ⟨e r, rfl⟩, by change 1 - A₁.toEuclideanLin.singularValues r = μ; linarith⟩
    · rintro (⟨s, ⟨r, rfl⟩, rfl⟩ | ⟨s, ⟨r, rfl⟩, rfl⟩) <;>
        [exact Or.inl ⟨e.symm r, by simp [e]⟩; exact Or.inr ⟨e.symm r, by simp [e]⟩]
  have hspec1 : spectrum ℝ (Matrix.fromBlocks 1 A₁ A₁ᵀ 1) = _ :=
    (fromBlocks_one_eq_one_add_blockDilation A₁).symm ▸ hspec_one
  have hspec2 : spectrum ℝ ((overlapBlockMatrix Qhat)ᵀ * overlapBlockMatrix Qhat) =
      spectrum ℝ (Matrix.fromBlocks 1 A₁ A₁ᵀ 1) := by
    rw [← (overlapGram_finTwo_eq Qhat hOrtho).2]
    exact (AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℝ ℝ (finTwoProdEquiv K)) _).symm
  exact ⟨hspec1, hspec2.trans hspec1⟩
private lemma exists_unit_norm_sq_eq_of_mem_spectrum {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] (Q : Matrix κ ι ℝ) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (Qᵀ * Q)) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧ ‖Q.toEuclideanLin u‖ ^ 2 = μ := by
  have hH := (Matrix.posSemidef_transpose_mul_self Q).isHermitian
  rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hH] at hμ; obtain ⟨j, rfl⟩ := hμ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)); let k := e.symm j
  obtain ⟨hn, hq⟩ := norm_sq_eigenvector_eq_eigenvalues₀ Q k; refine ⟨_, hn, hq.trans ?_⟩
  exact (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH k).symm.trans
    (congrArg hH.eigenvalues (e.apply_symm_apply j))
/-- **Remark 2 (`L686-700`)**: for `J = 2`, `‖A₁‖ < 1` characterizes `(Qᵀ * Q).PosDef` and gives
exact equality `Q.rankCondNumber = Real.sqrt ((1 + ‖A₁‖) / (1 - ‖A₁‖))`. -/
theorem rankCondNumber_overlapBlockMatrix_finTwo (hK : 1 ≤ K)
    (hOrtho : ∀ j : Fin 2, (Qhat j).IsUnitaryCols)
    (hLt : ‖adjInteraction Qhat ⟨0, by decide⟩‖ < 1) :
    let Q := overlapBlockMatrix Qhat; let A₁ := adjInteraction Qhat ⟨0, by decide⟩
    (Qᵀ * Q).PosDef ∧ Q.rankCondNumber = Real.sqrt ((1 + ‖A₁‖) / (1 - ‖A₁‖)) := by
  intro Q A₁; let : Nonempty (Fin 2 × Fin K) := ⟨(0, ⟨0, hK⟩)⟩
  have hPSD := Matrix.posSemidef_transpose_mul_self Q; have hH := hPSD.isHermitian
  have hspec := (spectrum_overlapGram_finTwo Qhat hOrtho).2
  have hA1_sv0 := (Matrix.l2_opNorm_eq_singularValues_zero A₁).symm
  have hmem_eig (k : Fin (Fintype.card (Fin 2 × Fin K))) :
      1 - ‖A₁‖ ≤ hH.eigenvalues₀ k ∧ hH.eigenvalues₀ k ≤ 1 + ‖A₁‖ := by
    have hμ : hH.eigenvalues₀ k ∈ spectrum ℝ (Qᵀ * Q) := by
      rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hH]
      exact ⟨_, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH k⟩
    rw [hspec] at hμ; rcases hμ with ⟨s, ⟨r, rfl⟩, heq⟩ | ⟨s, ⟨r, rfl⟩, heq⟩ <;>
    · have h0 := A₁.toEuclideanLin.singularValues_nonneg r
      have h1 : A₁.toEuclideanLin.singularValues r ≤ ‖A₁‖ :=
        hA1_sv0 ▸ A₁.toEuclideanLin.singularValues_antitone (Nat.zero_le r.1)
      rw [← heq]; exact ⟨by linarith, by linarith⟩
  have hmin_ge := (hmem_eig ⟨Fintype.card (Fin 2 × Fin K) - 1,
    Nat.sub_lt Fintype.card_pos Nat.one_pos⟩).1
  have hpos_eig := lt_of_lt_of_le (sub_pos.mpr hLt) hmin_ge
  obtain ⟨hnorm_ub, hmin_lb⟩ := opNorm_le_and_minPosSingularValue_ge_of_eigenvalues₀
    Q (sub_pos.mpr hLt) hmin_ge (hmem_eig ⟨0, Fintype.card_pos⟩).2
  have hnorm_Q : ‖Q‖ = Real.sqrt (1 + ‖A₁‖) := by
    refine le_antisymm hnorm_ub ?_
    obtain ⟨u, hu, hQu⟩ := exists_unit_norm_sq_eq_of_mem_spectrum Q
      (by rw [hspec]; exact Or.inl ⟨‖A₁‖, ⟨⟨0, hK⟩, hA1_sv0⟩, rfl⟩)
    dsimp only at hQu; have hle : ‖Q.toEuclideanLin u‖ ≤ ‖Q‖ := by
      simpa [hu, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using Q.l2_opNorm_mulVec u
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
      rw [Real.sq_sqrt (by linarith [norm_nonneg A₁]), ← hQu]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hmin_Q : Q.minPosSingularValue = Real.sqrt (1 - ‖A₁‖) := by
    refine le_antisymm ?_ hmin_lb
    rw [Q.minPosSingularValue_eq_minSingularValue_of_injective
      (injective_toEuclideanLin_of_eigenvalues₀_last_pos Q hpos_eig)]
    obtain ⟨u, hu, hQu⟩ := exists_unit_norm_sq_eq_of_mem_spectrum Q
      (by rw [hspec]; exact Or.inr ⟨‖A₁‖, ⟨⟨0, hK⟩, hA1_sv0⟩, rfl⟩)
    dsimp only at hQu; have hle := Q.minSingularValue_mul_norm_le u; rw [hu, mul_one] at hle
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) <| by
      rw [Real.sq_sqrt (sub_nonneg.mpr hLt.le), ← hQu]
      exact pow_le_pow_left₀ Q.minSingularValue_nonneg hle 2
  refine ⟨hPSD.posDef_of_eigenvalues₀_last_pos hpos_eig, ?_⟩
  rw [Q.rankCondNumber_def, hnorm_Q, hmin_Q, Real.sqrt_div (by linarith [norm_nonneg A₁])]
theorem overlapGram_finTwo_posDef_iff (hK : 1 ≤ K) (hOrtho : ∀ j : Fin 2, (Qhat j).IsUnitaryCols) :
    ((overlapBlockMatrix Qhat)ᵀ * overlapBlockMatrix Qhat).PosDef ↔
      ‖adjInteraction Qhat ⟨0, by decide⟩‖ < 1 := by
  refine ⟨fun hPD ↦ ?_, fun hLt ↦ (rankCondNumber_overlapBlockMatrix_finTwo Qhat hK hOrtho hLt).1⟩
  let Q := overlapBlockMatrix Qhat; let A₁ := adjInteraction Qhat ⟨0, by decide⟩
  obtain ⟨u, hu, hQu⟩ := exists_unit_norm_sq_eq_of_mem_spectrum Q (by
    rw [(spectrum_overlapGram_finTwo Qhat hOrtho).2]
    exact Or.inr ⟨‖A₁‖, ⟨⟨0, hK⟩, (Matrix.l2_opNorm_eq_singularValues_zero A₁).symm⟩, rfl⟩)
  dsimp only at hQu; have hu0 : u.ofLp ≠ 0 := fun h ↦ by
    have : u = 0 := WithLp.ofLp_injective 2 h; rw [this, norm_zero] at hu; norm_num at hu
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 hu0
  have hdot : ‖Q.toEuclideanLin u‖ ^ 2 = star u.ofLp ⬝ᵥ (Qᵀ * Q) *ᵥ u.ofLp := by
    rw [norm_sq_toEuclideanLin_eq_inner Q u]
    simp [Matrix.toEuclideanLin, PiLp.inner_apply, dotProduct, mul_comm]
  linarith
end FinTwo
end Remarks
/-! ### 5. Non-Vacuity Witness and Errata Counterexamples (`eq:Q` / `Q_{j+1,j}ᵀ Q_{j,j}`) -/
section NonVacuityAndErrataWitnesses
private lemma l2_opNorm_diagonal_const {K : ℕ} (hK : 1 ≤ K) (c : ℝ) :
    ‖Matrix.diagonal (fun _ : Fin K ↦ c)‖ = |c| := by
  rw [Matrix.l2_opNorm_diagonal]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg c)).mpr fun _ ↦ by simp)
    (by simpa using norm_le_pi_norm (fun _ : Fin K ↦ c) ⟨0, hK⟩)
/-- Non-vacuity witness for Theorem 3.2 (`J = 3`, `K = 2`, `α = 1 / 4`, `2 * α = 1 / 2 < 1`). -/
theorem overlapBlockMatrix_condBound_nonvacuity_witness :
    let α : ℝ := 1 / 4; let k : Fin 3 → ℕ := fun _ ↦ 2; let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q_diag : ∀ j : Fin 3, Matrix (Fin (k j)) (Fin 2) ℝ :=
      ![(Real.sqrt 15 / 4 : ℝ) • I₂, (Real.sqrt 15 / 4 : ℝ) • I₂, I₂]
    let Q_sub : ∀ j : Fin 2, Matrix (Fin (k ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) (Fin 2) ℝ :=
      ![(1 / 4 : ℝ) • I₂, (1 / 4 : ℝ) • I₂]
    let Qhat := lowerBidiagBlocks Q_diag Q_sub; let Q := overlapBlockMatrix Qhat
    (∀ j : Fin 3, (Qhat j).IsUnitaryCols) ∧
    (∀ i j : Fin 3, 1 < ((i : ℤ) - j).natAbs → (Qhat i)ᵀ * Qhat j = 0) ∧
    (∀ j : Fin 2, ‖adjInteraction Qhat j‖ ≤ α) ∧ 2 * α < 1 ∧ (Qᵀ * Q).PosDef ∧
      Q.rank = 3 * 2 ∧ Q.rankCondNumber ≤ Real.sqrt ((1 + 2 * α) / (1 - 2 * α)) := by
  intro α k I₂ Q_diag Q_sub Qhat Q
  have hOrtho (j : Fin 3) : (Qhat j).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    change (lowerBidiagBlocks Q_diag Q_sub j)ᵀ * lowerBidiagBlocks Q_diag Q_sub j = 1
    rw [lowerBidiagBlocks_transpose_mul_self]; fin_cases j <;> ext a b <;> fin_cases a <;>
      fin_cases b <;> simp [Q_diag, Q_sub, I₂] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
  have hBound (j : Fin 2) : ‖adjInteraction Qhat j‖ ≤ α := by
    change ‖adjInteraction (lowerBidiagBlocks Q_diag Q_sub) j‖ ≤ α
    rw [adjInteraction_lowerBidiagBlocks]; fin_cases j <;> dsimp
    · rw [show (Q_sub 0)ᵀ * Q_diag 1 = Matrix.diagonal (fun _ ↦ (1 / 4 : ℝ) * (Real.sqrt 15 / 4))
        by ext a b; by_cases hab : a = b <;> simp [Q_sub, Q_diag, I₂, hab, mul_comm],
        l2_opNorm_diagonal_const (by decide : 1 ≤ 2), abs_of_nonneg (by positivity)]
      have hsq : Real.sqrt 15 ≤ 4 :=
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4) ▸ Real.sqrt_le_sqrt (by norm_num)
      dsimp [α]; linarith
    · rw [show (Q_sub 1)ᵀ * Q_diag 2 = Matrix.diagonal (fun _ ↦ (1 / 4 : ℝ)) by
        ext a b; by_cases hab : a = b <;> simp [Q_sub, Q_diag, I₂, hab],
        l2_opNorm_diagonal_const (by decide : 1 ≤ 2)]; norm_num [α]
  have hNonAdj := lowerBidiagBlocks_nonAdj Q_diag Q_sub
  obtain ⟨hPD, hrank, hcond⟩ := overlapBlockMatrix_condBound Qhat (by decide : 1 ≤ 3)
    (by decide : 1 ≤ 2) hOrtho hNonAdj (by norm_num [α]) hBound (by norm_num [α])
  exact ⟨hOrtho, hNonAdj, hBound, by norm_num [α], hPD, hrank, hcond⟩
private lemma twoByOne_lowerBidiag_ortho_and_lit (a b : ℝ) (ha : a ^ 2 + b ^ 2 = 1) :
    let k : Fin 2 → ℕ := fun _ ↦ 1
    let Q_diag : ∀ j : Fin 2, Matrix (Fin (k j)) (Fin 1) ℝ := ![!![a], !![1]]
    let Q_sub : ∀ j : Fin 1, Matrix (Fin (k ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) (Fin 1) ℝ :=
      ![!![b]]
    let Qhat := lowerBidiagBlocks Q_diag Q_sub
    (∀ j : Fin 2, (Qhat j).IsUnitaryCols) ∧ ‖(Q_sub 0)ᵀ * Q_diag 0‖ = |b * a| ∧
      adjInteraction Qhat ⟨0, by decide⟩ = Matrix.diagonal (fun _ : Fin 1 ↦ b) := by
  intro k Q_diag Q_sub Qhat; refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    change (lowerBidiagBlocks Q_diag Q_sub j)ᵀ * lowerBidiagBlocks Q_diag Q_sub j = 1
    rw [lowerBidiagBlocks_transpose_mul_self]; fin_cases j <;> ext x y <;> fin_cases x <;>
      fin_cases y <;> simp [Q_diag, Q_sub, Matrix.mul_apply]; linarith
  · rw [show (Q_sub 0)ᵀ * Q_diag 0 = Matrix.diagonal (fun _ : Fin 1 ↦ b * a) by
      ext x y; fin_cases x; fin_cases y; simp [Q_sub, Q_diag, Matrix.mul_apply],
      l2_opNorm_diagonal_const (by decide : 1 ≤ 1)]
  · change adjInteraction (lowerBidiagBlocks Q_diag Q_sub) ⟨0, by decide⟩ = _
    rw [adjInteraction_lowerBidiagBlocks]; ext x y; fin_cases x; fin_cases y
    simp [Q_sub, Q_diag, Matrix.mul_apply]
/-- **Errata Counterexample 1 (singular)**: `eq:Q` with `J = 2, K = 1`, `(0, 1, 1)` gives literal
`‖Q₂₁ᵀ * Q₁₁‖ = 0`, yet `rank Q = 1 < 2` and `Qᵀ * Q` is NOT `PosDef`. -/
theorem eqQ_literal_interaction_singular_counterexample :
    let k : Fin 2 → ℕ := fun _ ↦ 1
    let Q_diag : ∀ j : Fin 2, Matrix (Fin (k j)) (Fin 1) ℝ := ![!![(0 : ℝ)], !![(1 : ℝ)]]
    let Q_sub : ∀ j : Fin 1, Matrix (Fin (k ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) (Fin 1) ℝ :=
      ![!![(1 : ℝ)]]
    let Qhat := lowerBidiagBlocks Q_diag Q_sub; let Q := overlapBlockMatrix Qhat
    (∀ j : Fin 2, (Qhat j).IsUnitaryCols) ∧ ‖(Q_sub 0)ᵀ * Q_diag 0‖ = 0 ∧
    (Qᵀ * Q).PosDef = False ∧ Q.rank = 1 ∧ Q.rank < 2 * 1 := by
  intro k Q_diag Q_sub Qhat Q
  obtain ⟨hOrtho, hLit, hA1⟩ := twoByOne_lowerBidiag_ortho_and_lit 0 1 (by norm_num)
  have hLit0 : ‖(Q_sub 0)ᵀ * Q_diag 0‖ = 0 := by
    dsimp only [Q_sub, Q_diag] at hLit ⊢; rw [hLit]; norm_num
  have hNotPD : ¬ (Qᵀ * Q).PosDef := fun hpd ↦ by
    have hlt := (overlapGram_finTwo_posDef_iff Qhat (by decide : 1 ≤ 1) hOrtho).mp hpd
    dsimp only [Qhat, Q_sub, Q_diag] at hA1 hlt
    rw [hA1, l2_opNorm_diagonal_const (by decide : 1 ≤ 1)] at hlt; norm_num at hlt
  have hge1 : 1 ≤ Q.rank := by
    have hsub : Qhat 0 = Q.submatrix id (fun c : Fin 1 ↦ (0, c)) := by ext r c; rfl
    simpa [hsub] using (hOrtho 0).rank_eq_card.symm.trans_le
      (Q.rank_submatrix_le id (fun c : Fin 1 ↦ (0, c)))
  have hle2 : Q.rank ≤ 2 := by simpa using Q.rank_le_card_width
  have hne2 : Q.rank ≠ 2 := fun h2 ↦ hNotPD <|
    (Matrix.posSemidef_transpose_mul_self Q).posDef_iff_isUnit.mpr <|
      Matrix.mulVec_injective_iff_isUnit.mp <| (Matrix.rank_eq_card_iff_mulVec_injective _).mp <|
        by simpa [Matrix.rank_transpose_mul_self] using h2
  exact ⟨hOrtho, hLit0, propext ⟨hNotPD, False.elim⟩, by omega, by omega⟩
/-- **Errata Counterexample 2 (nonsingular violation)**: `eq:Q` with `J = 2, K = 1`,
`(5/13, 12/13, 1)` gives `‖Q₂₁ᵀ * Q₁₁‖ = 60/169` (bound `17/7`), yet `Q.rankCondNumber = 5`. -/
theorem eqQ_literal_interaction_condBound_counterexample :
    let k : Fin 2 → ℕ := fun _ ↦ 1
    let Q_diag : ∀ j : Fin 2, Matrix (Fin (k j)) (Fin 1) ℝ := ![!![(5 / 13 : ℝ)], !![(1 : ℝ)]]
    let Q_sub : ∀ j : Fin 1, Matrix (Fin (k ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) (Fin 1) ℝ :=
      ![!![(12 / 13 : ℝ)]]
    let Qhat := lowerBidiagBlocks Q_diag Q_sub; let Q := overlapBlockMatrix Qhat
    let α : ℝ := 60 / 169
    (∀ j : Fin 2, (Qhat j).IsUnitaryCols) ∧ ‖(Q_sub 0)ᵀ * Q_diag 0‖ = α ∧
    2 * α < 1 ∧ Real.sqrt ((1 + 2 * α) / (1 - 2 * α)) = 17 / 7 ∧
    Q.rankCondNumber = 5 ∧ Real.sqrt ((1 + 2 * α) / (1 - 2 * α)) < Q.rankCondNumber := by
  intro k Q_diag Q_sub Qhat Q α
  obtain ⟨hOrtho, hLit, hA1⟩ := twoByOne_lowerBidiag_ortho_and_lit (5 / 13) (12 / 13) (by norm_num)
  have hLit_norm : ‖(Q_sub 0)ᵀ * Q_diag 0‖ = α := by
    dsimp only [Q_sub, Q_diag] at hLit ⊢; rw [hLit]; norm_num [α]
  have hBound_eq : Real.sqrt ((1 + 2 * α) / (1 - 2 * α)) = 17 / 7 := by
    rw [show (1 + 2 * α) / (1 - 2 * α) = (17 / 7 : ℝ) ^ 2 by norm_num [α],
      Real.sqrt_sq (by norm_num)]
  have hA1_norm : ‖adjInteraction Qhat ⟨0, by decide⟩‖ = 12 / 13 := by
    dsimp only [Qhat, Q_sub, Q_diag] at hA1 ⊢
    rw [hA1, l2_opNorm_diagonal_const (by decide : 1 ≤ 1)]; norm_num
  have hcond := (rankCondNumber_overlapBlockMatrix_finTwo Qhat (by decide : 1 ≤ 1) hOrtho
    (by rw [hA1_norm]; norm_num)).2
  have hQ_cond : Q.rankCondNumber = 5 := by
    rw [hcond, hA1_norm, show (1 + (12 / 13 : ℝ)) / (1 - 12 / 13) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  exact ⟨hOrtho, hLit_norm, by norm_num [α], hBound_eq, hQ_cond, by linarith⟩
end NonVacuityAndErrataWitnesses
end Papers.arxiv_2506_17626
