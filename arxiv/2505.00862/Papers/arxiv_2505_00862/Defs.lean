/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-Gen Xia, Guangpu Guo, "Prime and
   Co-prime Integer Matrices", arXiv:2505.00862 (v4), https://arxiv.org/abs/2505.00862. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence

/-!
# Core Definitions for Prime and Co-prime Integer Matrices

This module defines the foundational notions for square integer matrices from Section 2 of
Xiang-Gen Xia and Guangpu Guo, *Prime and Co-prime Integer Matrices* (`arXiv:2505.00862v4`):
unimodularity, left divisibility, greatest common left divisors (gcld), left coprimality,
right multiples, least common right multiples (lcrm), right-associate equivalence, and left-prime
integer matrices, together with their column-lattice characterizations and Bezout's identity.

## Main declarations

* `Papers.«arxiv-2505.00862».IsNonsingular`: nonsingularity (`A.det ≠ 0`) of an integer matrix.
* `Papers.«arxiv-2505.00862».IsUnimodular`: unimodularity (`IsUnit U.det`, i.e., `U.det = ±1`).
* `Papers.«arxiv-2505.00862».RightAssociated`: equivalence of matrices up to right multiplication
  by a unimodular matrix.
* `Papers.«arxiv-2505.00862».IsLeftDivisor`, `IsGCLD`, `IsFamilyGCLD`: left divisibility and
  greatest common left divisors.
* `Papers.«arxiv-2505.00862».IsLeftCoprime`, `IsFamilyLeftCoprime`: left coprimality of pairs and
  families of integer matrices.
* `Papers.«arxiv-2505.00862».IsRightMultiple`, `IsLCRM`, `IsFamilyLCRM`: right multiples and
  least common right multiples.
* `Papers.«arxiv-2505.00862».IsConventionalPrime`: natural numbers counted as conventional primes
  (`Nat.Prime n ∨ n = 1`) in the paper's convention.
* `Papers.«arxiv-2505.00862».IsPrimeMatrix`: left-prime integer matrices (Definition 1).

## Source correspondence

* Section 2 (`paper_2c.tex:214-296`): definitions of unimodular matrices, left divisors, gcld,
  left co-prime matrices, right multiples, lcrm, equation `(1)` (`\label{lcrm1}`), and
  Definition 1 (`paper_2c.tex:276-280`) of left-prime integer matrices.
-/

public section

namespace Papers.arxiv_2505_00862

open scoped Matrix

section BasicPredicates

variable {D : ℕ}

/-- A `D × D` integer matrix `A` is nonsingular if its determinant is nonzero (`A.det ≠ 0`). -/
@[expose] def IsNonsingular (A : Matrix (Fin D) (Fin D) ℤ) : Prop :=
  A.det ≠ 0

theorem isNonsingular_def (A : Matrix (Fin D) (Fin D) ℤ) :
    IsNonsingular A = (A.det ≠ 0) := rfl

@[simp]
theorem isNonsingular_iff (A : Matrix (Fin D) (Fin D) ℤ) :
    IsNonsingular A ↔ A.det ≠ 0 := Iff.rfl

theorem isNonsingular_one : IsNonsingular (1 : Matrix (Fin D) (Fin D) ℤ) := by
  simp [IsNonsingular]

theorem IsNonsingular.mul {A B : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsNonsingular A) (hB : IsNonsingular B) : IsNonsingular (A * B) := by
  rw [isNonsingular_iff, Matrix.det_mul]
  exact mul_ne_zero hA hB

theorem IsNonsingular.left_of_mul {A B : Matrix (Fin D) (Fin D) ℤ} (hAB : IsNonsingular (A * B)) :
    IsNonsingular A := by
  rw [isNonsingular_iff, Matrix.det_mul] at hAB
  exact left_ne_zero_of_mul hAB

theorem IsNonsingular.right_of_mul {A B : Matrix (Fin D) (Fin D) ℤ} (hAB : IsNonsingular (A * B)) :
    IsNonsingular B := by
  rw [isNonsingular_iff, Matrix.det_mul] at hAB
  exact right_ne_zero_of_mul hAB

/-- Left cancellation by a nonsingular integer matrix. -/
theorem IsNonsingular.mul_left_cancel {B U V : Matrix (Fin D) (Fin D) ℤ}
    (hB : IsNonsingular B) (h : B * U = B * V) : U = V := by
  have hadj : B.adjugate * (B * U) = B.adjugate * (B * V) := congrArg (B.adjugate * ·) h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at hadj
  ext i j
  exact mul_left_cancel₀ hB (congrFun (congrFun hadj i) j)

/-- A `D × D` integer matrix `U` is unimodular if `U.det` is a unit in `ℤ` (`U.det = 1 ∨ -1`). -/
@[expose] def IsUnimodular (U : Matrix (Fin D) (Fin D) ℤ) : Prop :=
  IsUnit U.det

theorem isUnimodular_def (U : Matrix (Fin D) (Fin D) ℤ) :
    IsUnimodular U = IsUnit U.det := rfl

@[simp]
theorem isUnimodular_iff (U : Matrix (Fin D) (Fin D) ℤ) :
    IsUnimodular U ↔ IsUnit U.det := Iff.rfl

/-- A `D × D` integer matrix is unimodular if and only if its determinant is `1` or `-1`. -/
theorem isUnimodular_iff_det_eq_one_or_neg_one (U : Matrix (Fin D) (Fin D) ℤ) :
    IsUnimodular U ↔ U.det = 1 ∨ U.det = -1 := by
  rw [isUnimodular_iff, Int.isUnit_iff]

/-- A `D × D` integer matrix is unimodular if and only if it is the underlying matrix of an
element of `GL (Fin D) ℤ`. -/
theorem isUnimodular_iff_exists_gl (U : Matrix (Fin D) (Fin D) ℤ) :
    IsUnimodular U ↔ ∃ G : GL (Fin D) ℤ, (G : Matrix (Fin D) (Fin D) ℤ) = U := by
  rw [isUnimodular_iff, ← Matrix.isUnit_iff_isUnit_det, isUnit_iff_exists_inv]
  refine ⟨fun ⟨V, hUV⟩ ↦ ⟨⟨U, V, hUV, mul_eq_one_comm.mp hUV⟩, rfl⟩, ?_⟩
  rintro ⟨G, rfl⟩
  exact ⟨↑G⁻¹, G.mul_inv⟩

theorem isUnimodular_gl (G : GL (Fin D) ℤ) :
    IsUnimodular (G : Matrix (Fin D) (Fin D) ℤ) :=
  (isUnimodular_iff_exists_gl _).mpr ⟨G, rfl⟩

theorem isUnimodular_one : IsUnimodular (1 : Matrix (Fin D) (Fin D) ℤ) := by
  simp [IsUnimodular]

theorem IsUnimodular.isNonsingular {U : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnimodular U) :
    IsNonsingular U :=
  hU.ne_zero

theorem IsUnimodular.natAbs_det_eq_one {U : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnimodular U) :
    U.det.natAbs = 1 := by
  rcases (isUnimodular_iff_det_eq_one_or_neg_one U).mp hU with h | h <;> simp [h]

theorem IsUnimodular.mul {U V : Matrix (Fin D) (Fin D) ℤ}
    (hU : IsUnimodular U) (hV : IsUnimodular V) : IsUnimodular (U * V) := by
  rw [isUnimodular_iff, Matrix.det_mul]
  exact IsUnit.mul hU hV

theorem IsUnimodular.mul_iff_left {U V : Matrix (Fin D) (Fin D) ℤ} (hV : IsUnimodular V) :
    IsUnimodular (U * V) ↔ IsUnimodular U := by
  rw [isUnimodular_iff, Matrix.det_mul, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hV⟩⟩

theorem IsUnimodular.mul_iff_right {U V : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnimodular U) :
    IsUnimodular (U * V) ↔ IsUnimodular V := by
  rw [isUnimodular_iff, Matrix.det_mul, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hU, h⟩⟩

/-- Every unimodular integer matrix admits an integer matrix inverse. -/
theorem IsUnimodular.exists_inv {U : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnimodular U) :
    ∃ V : Matrix (Fin D) (Fin D) ℤ, U * V = 1 ∧ V * U = 1 := by
  obtain ⟨G, rfl⟩ := (isUnimodular_iff_exists_gl U).mp hU
  exact ⟨↑G⁻¹, G.mul_inv, G.inv_mul⟩

/-- Two `D × D` integer matrices `A` and `B` are right associates (counted the same in the paper's
convention) if `A = B * U` for some unimodular matrix `U`. -/
@[expose] def RightAssociated (A B : Matrix (Fin D) (Fin D) ℤ) : Prop :=
  ∃ U : Matrix (Fin D) (Fin D) ℤ, IsUnimodular U ∧ A = B * U

theorem rightAssociated_def (A B : Matrix (Fin D) (Fin D) ℤ) :
    RightAssociated A B = ∃ U : Matrix (Fin D) (Fin D) ℤ, IsUnimodular U ∧ A = B * U := rfl

@[simp]
theorem rightAssociated_iff (A B : Matrix (Fin D) (Fin D) ℤ) :
    RightAssociated A B ↔ ∃ U : Matrix (Fin D) (Fin D) ℤ, IsUnimodular U ∧ A = B * U := Iff.rfl

theorem RightAssociated.refl (A : Matrix (Fin D) (Fin D) ℤ) : RightAssociated A A :=
  ⟨1, isUnimodular_one, (Matrix.mul_one A).symm⟩

theorem RightAssociated.symm {A B : Matrix (Fin D) (Fin D) ℤ} (h : RightAssociated A B) :
    RightAssociated B A := by
  obtain ⟨U, hU, rfl⟩ := h
  obtain ⟨V, hUV, hVU⟩ := hU.exists_inv
  refine ⟨V, ?_, by rw [Matrix.mul_assoc, hUV, Matrix.mul_one]⟩
  rw [isUnimodular_iff]
  exact isUnit_iff_exists_inv.mpr ⟨U.det, by rw [← Matrix.det_mul, hVU, Matrix.det_one]⟩

theorem RightAssociated.trans {A B C : Matrix (Fin D) (Fin D) ℤ}
    (hAB : RightAssociated A B) (hBC : RightAssociated B C) : RightAssociated A C := by
  obtain ⟨U, hU, rfl⟩ := hAB
  obtain ⟨V, hV, rfl⟩ := hBC
  exact ⟨V * U, hV.mul hU, Matrix.mul_assoc C V U⟩

theorem RightAssociated.natAbs_det_eq {A B : Matrix (Fin D) (Fin D) ℤ} (h : RightAssociated A B) :
    A.det.natAbs = B.det.natAbs := by
  obtain ⟨U, hU, rfl⟩ := h
  rw [Matrix.det_mul, Int.natAbs_mul, hU.natAbs_det_eq_one, mul_one]

/-- A nonsingular `D × D` integer matrix `A` is a left divisor of `M` if `M = A * Q` for some
`D × D` integer matrix `Q` (equivalently, `A⁻¹ * M` is an integer matrix). -/
@[expose] def IsLeftDivisor (A M : Matrix (Fin D) (Fin D) ℤ) : Prop :=
  IsNonsingular A ∧ ∃ Q : Matrix (Fin D) (Fin D) ℤ, A * Q = M

theorem isLeftDivisor_def (A M : Matrix (Fin D) (Fin D) ℤ) :
    IsLeftDivisor A M = (IsNonsingular A ∧ ∃ Q : Matrix (Fin D) (Fin D) ℤ, A * Q = M) := rfl

@[simp]
theorem isLeftDivisor_iff (A M : Matrix (Fin D) (Fin D) ℤ) :
    IsLeftDivisor A M ↔ IsNonsingular A ∧ ∃ Q : Matrix (Fin D) (Fin D) ℤ, A * Q = M := Iff.rfl

/-- Over `ℚ`, a nonsingular integer matrix `A` is a left divisor of `M` if and only if
`(A : Matrix _ _ ℚ)⁻¹ * (M : Matrix _ _ ℚ)` has integer entries. -/
theorem isLeftDivisor_iff_rat_inv_mul {A M : Matrix (Fin D) (Fin D) ℤ} (hA : IsNonsingular A) :
    IsLeftDivisor A M ↔
      ∃ Q : Matrix (Fin D) (Fin D) ℤ,
        (A.map (Int.cast : ℤ → ℚ))⁻¹ * (M.map (Int.cast : ℤ → ℚ)) = Q.map Int.cast := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hAq : IsUnit (A.map f).det := by
    have hdet : (A.map f).det = f A.det := (RingHom.map_det f A).symm
    rw [hdet, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr hA
  refine ⟨?_, ?_⟩
  · rintro ⟨_, Q, rfl⟩
    refine ⟨Q, ?_⟩
    change (A.map f)⁻¹ * ((A * Q).map f) = Q.map f
    rw [Matrix.map_mul, Matrix.nonsing_inv_mul_cancel_left _ _ hAq]
  · rintro ⟨Q, hQ⟩
    refine ⟨hA, Q, ?_⟩
    have hmul : (A.map f) * ((A.map f)⁻¹ * (M.map f)) = (A.map f) * (Q.map f) :=
      congrArg _ hQ
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hAq, ← Matrix.map_mul] at hmul
    ext i j
    exact Int.cast_injective (congrFun (congrFun hmul i) j).symm

theorem IsLeftDivisor.refl {A : Matrix (Fin D) (Fin D) ℤ} (hA : IsNonsingular A) :
    IsLeftDivisor A A :=
  ⟨hA, 1, Matrix.mul_one A⟩

theorem IsLeftDivisor.trans {A B C : Matrix (Fin D) (Fin D) ℤ}
    (hAB : IsLeftDivisor A B) (hBC : IsLeftDivisor B C) : IsLeftDivisor A C := by
  obtain ⟨hA, Q₁, rfl⟩ := hAB
  obtain ⟨_, Q₂, rfl⟩ := hBC
  exact ⟨hA, Q₁ * Q₂, (Matrix.mul_assoc A Q₁ Q₂).symm⟩

theorem IsLeftDivisor.of_isUnimodular {U M : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnimodular U) :
    IsLeftDivisor U M := by
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  exact ⟨hU.isNonsingular, V * M, by rw [← Matrix.mul_assoc, hUV, Matrix.one_mul]⟩

theorem IsLeftDivisor.isUnimodular_of_dvd_unimodular {C U : Matrix (Fin D) (Fin D) ℤ}
    (hCU : IsLeftDivisor C U) (hU : IsUnimodular U) : IsUnimodular C := by
  obtain ⟨_, Q, rfl⟩ := hCU
  have hQ : IsUnimodular Q := by
    rw [isUnimodular_iff, Matrix.det_mul, IsUnit.mul_iff] at hU
    exact hU.2
  exact (IsUnimodular.mul_iff_left hQ).mp hU

/-- Left divisibility between nonsingular integer matrices is equivalent to inclusion of their
column lattices in `ℤ^D`. -/
theorem isLeftDivisor_iff_range_le {A M : Matrix (Fin D) (Fin D) ℤ} (hA : IsNonsingular A) :
    IsLeftDivisor A M ↔ LinearMap.range M.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, Q, rfl⟩ _ ⟨v, rfl⟩
    exact ⟨Q *ᵥ v, by simp [Matrix.mulVec_mulVec]⟩
  · intro hle
    classical
    let e : Fin D → Fin D → ℤ := fun j k ↦ if k = j then 1 else 0
    have hex : ∀ j : Fin D, ∃ q : Fin D → ℤ, A *ᵥ q = M *ᵥ e j :=
      fun j ↦ hle ⟨e j, rfl⟩
    let Q : Matrix (Fin D) (Fin D) ℤ := Matrix.of fun i j ↦ (hex j).choose i
    refine ⟨hA, Q, ?_⟩
    ext i j
    have hj := congrFun (hex j).choose_spec i
    have hAi : (A * Q) i j = (A *ᵥ (hex j).choose) i := by
      simp [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hMi : M i j = (M *ᵥ e j) i := by
      simp [e, Matrix.mulVec, dotProduct]
    rw [hAi, hj, ← hMi]

/-- Two nonsingular integer matrices are right associates if and only if they have the same
column lattice. -/
theorem rightAssociated_iff_range_eq {A B : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsNonsingular A) (hB : IsNonsingular B) :
    RightAssociated A B ↔ LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU, rfl⟩
    refine le_antisymm ((isLeftDivisor_iff_range_le hB).mp ⟨hB, U, rfl⟩) ?_
    obtain ⟨V, hUV, _⟩ := hU.exists_inv
    refine (isLeftDivisor_iff_range_le (hB.mul hU.isNonsingular)).mp
      ⟨hB.mul hU.isNonsingular, V, ?_⟩
    rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
  · intro hr
    obtain ⟨_, U, hBU⟩ := (isLeftDivisor_iff_range_le hB).mpr hr.le
    obtain ⟨_, V, hAV⟩ := (isLeftDivisor_iff_range_le hA).mpr hr.symm.le
    have hUV : U * V = 1 := by
      apply hB.mul_left_cancel
      rw [← Matrix.mul_assoc, hBU, hAV, Matrix.mul_one]
    refine ⟨U, ?_, hBU.symm⟩
    rw [isUnimodular_iff]
    exact isUnit_iff_exists_inv.mpr ⟨V.det, by rw [← Matrix.det_mul, hUV, Matrix.det_one]⟩

/-- `A` is a common left divisor (cld) of `M` and `N`. -/
@[expose] def IsCommonLeftDivisor (A M N : Matrix (Fin D) (Fin D) ℤ) : Prop :=
  IsLeftDivisor A M ∧ IsLeftDivisor A N

/-- `A` is a common left divisor (cld) of a family `M : Fin L → Matrix (Fin D) (Fin D) ℤ`. -/
@[expose] def IsFamilyCommonLeftDivisor {L : ℕ} (A : Matrix (Fin D) (Fin D) ℤ)
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) : Prop :=
  IsNonsingular A ∧ ∀ l, IsLeftDivisor A (M l)

/-- `G` is a greatest common left divisor (gcld) of `M` and `N`. -/
@[expose] def IsGCLD (G M N : Matrix (Fin D) (Fin D) ℤ) : Prop :=
  IsCommonLeftDivisor G M N ∧ ∀ C, IsCommonLeftDivisor C M N → IsLeftDivisor C G

/-- `G` is a greatest common left divisor (gcld) of a family `M`. -/
@[expose] def IsFamilyGCLD {L : ℕ} (G : Matrix (Fin D) (Fin D) ℤ)
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) : Prop :=
  IsFamilyCommonLeftDivisor G M ∧ ∀ C, IsFamilyCommonLeftDivisor C M → IsLeftDivisor C G

/-- A full-rank submodule `L ≤ ℤ^D` admits a nonsingular square matrix whose column lattice is
`L`, constructed via its Hermite basis. -/
private noncomputable def latticeBasisMatrix (L : Submodule ℤ (Fin D → ℤ))
    (hL : Module.finrank ℤ L = D) : Matrix (Fin D) (Fin D) ℤ :=
  L.hermiteBasis.reindex (Equiv.refl (Fin D)) (finCongr hL)

private lemma isNonsingular_latticeBasisMatrix (L : Submodule ℤ (Fin D → ℤ))
    (hL : Module.finrank ℤ L = D) : IsNonsingular (latticeBasisMatrix L hL) := by
  have hmono : StrictMono (finCongr hL).symm := fun _ _ hab ↦ hab
  have hhnf : (latticeBasisMatrix L hL).IsHermiteNormalForm := by
    obtain ⟨p, hp⟩ := Matrix.isHermiteNormalForm_iff.mp L.isHermiteNormalForm_hermiteBasis
    refine Matrix.isHermiteNormalForm_iff.mpr ⟨p ∘ (finCongr hL).symm,
      ⟨hp.strictMono.comp hmono,
        fun j ↦ hp.pivot_pos _, fun j i hi ↦ hp.eq_zero_of_lt _ hi,
        fun hjj' ↦ hp.nonneg_of_lt (hmono hjj'),
        fun hjj' ↦ hp.lt_pivot_of_lt (hmono hjj')⟩⟩
  exact hhnf.det_pos.ne'

private lemma range_mulVecLin_latticeBasisMatrix (L : Submodule ℤ (Fin D → ℤ))
    (hL : Module.finrank ℤ L = D) :
    LinearMap.range (latticeBasisMatrix L hL).mulVecLin = L := by
  have hbase : ∀ y, y ∈ LinearMap.range L.hermiteBasis.mulVecLin ↔ y ∈ L :=
    fun y ↦ by rw [L.range_mulVecLin_hermiteBasis]
  ext x
  rw [← hbase]
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v ∘ finCongr hL, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v ∘ (finCongr hL).symm, ?_⟩⟩
  · ext i
    have h := congrFun hv i
    simp only [latticeBasisMatrix, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.submatrix_apply, Function.comp_apply] at h ⊢
    exact (Equiv.sum_comp (finCongr hL).symm fun k ↦
      L.hermiteBasis i k * v (finCongr hL k)).symm.trans (by simpa using h)
  · ext i
    have h := congrFun hv i
    simp only [latticeBasisMatrix, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.submatrix_apply, Function.comp_apply] at h ⊢
    exact (Equiv.sum_comp (finCongr hL).symm fun k ↦ L.hermiteBasis i k * v k).trans h

private lemma finrank_eq_of_isNonsingular {M : Matrix (Fin D) (Fin D) ℤ} (hM : IsNonsingular M) :
    Module.finrank ℤ (LinearMap.range M.mulVecLin) = D := by
  have hinj : Function.Injective M.mulVecLin :=
    LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr
      fun _ hv ↦ Matrix.eq_zero_of_mulVec_eq_zero hM hv)
  exact ((LinearEquiv.ofInjective M.mulVecLin hinj).finrank_eq).symm.trans (by simp)

/-- For any nonsingular `D × D` integer matrix `M` and any matrix `N`, there exists a greatest
common left divisor `G` whose column lattice is `range M ⊔ range N`. -/
theorem exists_isGCLD {M N : Matrix (Fin D) (Fin D) ℤ}
    (hM : IsNonsingular M) :
    ∃ G : Matrix (Fin D) (Fin D) ℤ, IsGCLD G M N ∧
      LinearMap.range G.mulVecLin =
        LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
  let L := LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin
  have hL : Module.finrank ℤ L = D := by
    refine le_antisymm ?_ ?_
    · simpa using Submodule.finrank_le L
    · have hle : Module.finrank ℤ (LinearMap.range M.mulVecLin) ≤ Module.finrank ℤ L :=
        Submodule.finrank_mono le_sup_left
      rwa [finrank_eq_of_isNonsingular hM] at hle
  let G := latticeBasisMatrix L hL
  have hG : IsNonsingular G := isNonsingular_latticeBasisMatrix L hL
  have hGr : LinearMap.range G.mulVecLin = L := range_mulVecLin_latticeBasisMatrix L hL
  refine ⟨G, ⟨⟨(isLeftDivisor_iff_range_le hG).mpr (hGr ▸ le_sup_left),
      (isLeftDivisor_iff_range_le hG).mpr (hGr ▸ le_sup_right)⟩, fun C ⟨hCM, hCN⟩ ↦ ?_⟩, hGr⟩
  refine (isLeftDivisor_iff_range_le hCM.1).mpr ?_
  rw [hGr]
  exact sup_le ((isLeftDivisor_iff_range_le hCM.1).mp hCM)
    ((isLeftDivisor_iff_range_le hCN.1).mp hCN)

/-- Two `D × D` integer matrices `M` and `N` are left co-prime if every common left divisor of
`M` and `N` is unimodular (equivalently, their gcld is unimodular). -/
@[expose] def IsLeftCoprime (M N : Matrix (Fin D) (Fin D) ℤ) : Prop :=
  ∀ C, IsCommonLeftDivisor C M N → IsUnimodular C

/-- A family `M : Fin L → Matrix (Fin D) (Fin D) ℤ` of integer matrices is left co-prime if every
common left divisor of the family is unimodular. -/
@[expose] def IsFamilyLeftCoprime {L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ) : Prop :=
  ∀ C, IsFamilyCommonLeftDivisor C M → IsUnimodular C

theorem IsLeftCoprime.symm {M N : Matrix (Fin D) (Fin D) ℤ} (h : IsLeftCoprime M N) :
    IsLeftCoprime N M :=
  fun C hC ↦ h C ⟨hC.2, hC.1⟩

/-- If `G` is a gcld of `M` and `N`, then `M` and `N` are left co-prime if and only if `G` is
unimodular. -/
theorem isLeftCoprime_iff_isUnimodular_of_isGCLD {G M N : Matrix (Fin D) (Fin D) ℤ}
    (hG : IsGCLD G M N) :
    IsLeftCoprime M N ↔ IsUnimodular G := by
  refine ⟨fun h ↦ h G hG.1, fun hGu C hC ↦ ?_⟩
  exact (hG.2 C hC).isUnimodular_of_dvd_unimodular hGu

private lemma exists_full_rank_supermodule_ne_top {D : ℕ}
    {L : Submodule ℤ (Fin D → ℤ)} (hL : L ≠ ⊤) :
    ∃ L' : Submodule ℤ (Fin D → ℤ), L ≤ L' ∧ L' ≠ ⊤ ∧ Module.finrank ℤ L' = D := by
  by_cases hfull : Module.finrank ℤ L = D
  · exact ⟨L, le_rfl, hL, hfull⟩
  · have hle : Module.finrank ℤ L ≤ D := by simpa using Submodule.finrank_le L
    have hlt : Module.finrank ℤ L < D := lt_of_le_of_ne hle hfull
    let twoI : Matrix (Fin D) (Fin D) ℤ := (2 : ℤ) • (1 : Matrix (Fin D) (Fin D) ℤ)
    let L' : Submodule ℤ (Fin D → ℤ) := L ⊔ LinearMap.range twoI.mulVecLin
    have htwoI : IsNonsingular twoI := by
      rw [isNonsingular_iff, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      exact pow_ne_zero D (by decide)
    have hL'rank : Module.finrank ℤ L' = D := by
      refine le_antisymm (by simpa using Submodule.finrank_le L') ?_
      have hsub : Module.finrank ℤ (LinearMap.range twoI.mulVecLin) ≤ Module.finrank ℤ L' :=
        Submodule.finrank_mono le_sup_right
      rwa [finrank_eq_of_isNonsingular htwoI] at hsub
    refine ⟨L', le_sup_left, fun htop ↦ ?_, hL'rank⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let π : (Fin D → ℤ) →ₗ[ℤ] (Fin D → ZMod 2) :=
      { toFun := fun x i ↦ (x i : ZMod 2)
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun c x ↦ by ext i; simp }
    let S : Submodule (ZMod 2) (Fin D → ZMod 2) :=
      Submodule.span (ZMod 2)
        (Set.range fun k : Fin (Module.finrank ℤ L) ↦ π (L.hermiteBasis.col k))
    have hmemS : ∀ x : Fin D → ℤ, π x ∈ S := by
      intro x
      have hx : x ∈ L' := htop ▸ trivial
      obtain ⟨y, hyL, z, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      have hπz : π (twoI.mulVecLin w) = 0 := by
        ext i
        simp only [π, twoI, Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_mul,
          Int.cast_ofNat, Pi.zero_apply]
        change (2 : ZMod 2) * (w i : ZMod 2) = 0
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul]
      obtain ⟨c, hc, -⟩ := L.mem_iff_hermite.mp hyL
      have hy_sum : y = ∑ k : Fin (Module.finrank ℤ L), c k • L.hermiteBasis.col k := by
        ext i
        have hi := congrFun hc i
        rw [← hi]
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [map_add, hπz, add_zero, hy_sum, map_sum]
      refine Submodule.sum_mem S fun k _ ↦ ?_
      rw [map_smul]
      have hsmul :
          c k • π (L.hermiteBasis.col k) = ((c k : ℤ) : ZMod 2) • π (L.hermiteBasis.col k) := by
        ext i; simp
      rw [hsmul]
      exact Submodule.smul_mem S _ (Submodule.subset_span ⟨k, rfl⟩)
    have hStop : S = ⊤ := by
      rw [eq_top_iff]
      intro u _
      let x : Fin D → ℤ := fun i ↦ (u i).val
      have hx : π x = u := by
        ext i
        simp [π, x]
      exact hx ▸ hmemS x
    have hfinS : Module.finrank (ZMod 2) S ≤ Module.finrank ℤ L := by
      let f : Fin (Module.finrank ℤ L) → (Fin D → ZMod 2) := fun k ↦ π (L.hermiteBasis.col k)
      have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) ≤
          (Set.range f).toFinset.card := finrank_span_le_card (Set.range f)
      have h2 : (Set.range f).toFinset.card ≤ Fintype.card (Fin (Module.finrank ℤ L)) := by
        simpa [Set.toFinset_range] using (Finset.card_image_le (f := f) (s := Finset.univ))
      have h3 : Fintype.card (Fin (Module.finrank ℤ L)) = Module.finrank ℤ L := Fintype.card_fin _
      exact h1.trans (h2.trans h3.le)
    rw [hStop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfinS
    omega

/-- Two `D × D` integer matrices `M` and `N` are left co-prime if and only if their column
lattices span all of `ℤ^D`. -/
theorem isLeftCoprime_iff_sup_range_eq_top {M N : Matrix (Fin D) (Fin D) ℤ} :
    IsLeftCoprime M N ↔ LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin = ⊤ := by
  refine ⟨?_, ?_⟩
  · intro hcop
    by_contra hne
    obtain ⟨L', hle, hL'ne, hL'rank⟩ := exists_full_rank_supermodule_ne_top hne
    let G := latticeBasisMatrix L' hL'rank
    have hG : IsNonsingular G := isNonsingular_latticeBasisMatrix L' hL'rank
    have hGr : LinearMap.range G.mulVecLin = L' := range_mulVecLin_latticeBasisMatrix L' hL'rank
    have hcld : IsCommonLeftDivisor G M N :=
      ⟨(isLeftDivisor_iff_range_le hG).mpr (hGr ▸ le_trans le_sup_left hle),
       (isLeftDivisor_iff_range_le hG).mpr (hGr ▸ le_trans le_sup_right hle)⟩
    have hGu : IsUnimodular G := hcop G hcld
    have h1 : RightAssociated G (1 : Matrix (Fin D) (Fin D) ℤ) :=
      ⟨G, hGu, (Matrix.one_mul G).symm⟩
    have hGtop : LinearMap.range G.mulVecLin = ⊤ := by
      rw [(rightAssociated_iff_range_eq hG isNonsingular_one).mp h1, Matrix.mulVecLin_one,
        LinearMap.range_id]
    exact hL'ne (hGr ▸ hGtop)
  · intro htop C ⟨hCM, hCN⟩
    have hle : (⊤ : Submodule ℤ (Fin D → ℤ)) ≤ LinearMap.range C.mulVecLin := by
      rw [← htop]
      exact sup_le ((isLeftDivisor_iff_range_le hCM.1).mp hCM)
        ((isLeftDivisor_iff_range_le hCN.1).mp hCN)
    exact ((isLeftDivisor_iff_range_le hCM.1).mpr (by
      rw [Matrix.mulVecLin_one, LinearMap.range_id]
      exact hle)).isUnimodular_of_dvd_unimodular isUnimodular_one

/-- Bezout's identity for left co-prime integer matrices: two `D × D` integer matrices `M` and `N`
are left co-prime if and only if `M * X + N * Y = 1` for some `X, Y`. -/
theorem isLeftCoprime_iff_exists_bezout {M N : Matrix (Fin D) (Fin D) ℤ} :
    IsLeftCoprime M N ↔
      ∃ X Y : Matrix (Fin D) (Fin D) ℤ, M * X + N * Y = 1 := by
  rw [isLeftCoprime_iff_sup_range_eq_top]
  refine ⟨?_, ?_⟩
  · intro htop
    classical
    let e : Fin D → Fin D → ℤ := fun j k ↦ if k = j then 1 else 0
    have hex : ∀ j : Fin D, ∃ x y : Fin D → ℤ, M *ᵥ x + N *ᵥ y = e j := by
      intro j
      have hj : e j ∈ LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
        rw [htop]; trivial
      rw [Submodule.mem_sup] at hj
      obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := hj
      exact ⟨x, y, hxy⟩
    let X : Matrix (Fin D) (Fin D) ℤ := Matrix.of fun i j ↦ (hex j).choose i
    let Y : Matrix (Fin D) (Fin D) ℤ := Matrix.of fun i j ↦ (hex j).choose_spec.choose i
    refine ⟨X, Y, ?_⟩
    ext i j
    have hj := congrFun (hex j).choose_spec.choose_spec i
    have hXi : (M * X) i j = (M *ᵥ (hex j).choose) i := by
      simp [X, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hYi : (N * Y) i j = (N *ᵥ (hex j).choose_spec.choose) i := by
      simp [Y, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    simp only [Matrix.add_apply, Matrix.one_apply]
    rw [hXi, hYi, ← Pi.add_apply, hj]
  · rintro ⟨X, Y, hXY⟩
    rw [eq_top_iff]
    intro v _
    have hv : v = M *ᵥ (X *ᵥ v) + N *ᵥ (Y *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hXY, Matrix.one_mulVec]
    rw [hv]
    exact Submodule.add_mem_sup ⟨X *ᵥ v, rfl⟩ ⟨Y *ᵥ v, rfl⟩

/-- If the determinant absolute values of two integer matrices are coprime in `ℕ`, then the
matrices are left co-prime. -/
theorem isLeftCoprime_of_coprime_det {M N : Matrix (Fin D) (Fin D) ℤ}
    (hcop : Nat.Coprime M.det.natAbs N.det.natAbs) : IsLeftCoprime M N := by
  intro C ⟨⟨_, Q₁, hCQ₁⟩, ⟨_, Q₂, hCQ₂⟩⟩
  have hdvd₁ : C.det.natAbs ∣ M.det.natAbs := ⟨Q₁.det.natAbs, by
    rw [← hCQ₁, Matrix.det_mul, Int.natAbs_mul]⟩
  have hdvd₂ : C.det.natAbs ∣ N.det.natAbs := ⟨Q₂.det.natAbs, by
    rw [← hCQ₂, Matrix.det_mul, Int.natAbs_mul]⟩
  have h1 : C.det.natAbs = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd₁ hdvd₂
  rw [isUnimodular_iff_det_eq_one_or_neg_one]
  omega

/-- A nonsingular `D × D` integer matrix `A` is a right multiple of `M` if `A = M * P` for some
nonsingular integer matrix `P`. -/
@[expose] def IsRightMultiple (A M : Matrix (Fin D) (Fin D) ℤ) : Prop :=
  IsNonsingular A ∧ ∃ P : Matrix (Fin D) (Fin D) ℤ, IsNonsingular P ∧ A = M * P

theorem isRightMultiple_iff_isLeftDivisor {A M : Matrix (Fin D) (Fin D) ℤ} :
    IsRightMultiple A M ↔ IsNonsingular A ∧ IsLeftDivisor M A := by
  refine ⟨fun ⟨hA, P, _, hMP⟩ ↦ ⟨hA, ⟨(hMP ▸ hA).left_of_mul, P, hMP.symm⟩⟩, ?_⟩
  rintro ⟨hA, _, P, hMP⟩
  exact ⟨hA, P, (hMP ▸ hA).right_of_mul, hMP.symm⟩

/-- `A` is a common right multiple (crm) of a list `Ms` of `D × D` integer matrices. -/
@[expose] def IsCommonRightMultiple (A : Matrix (Fin D) (Fin D) ℤ)
    (Ms : List (Matrix (Fin D) (Fin D) ℤ)) : Prop :=
  IsNonsingular A ∧ ∀ M ∈ Ms, IsRightMultiple A M

/-- `A` is a least common right multiple (lcrm) of a list `Ms` of `D × D` integer matrices. -/
@[expose] def IsLCRM (A : Matrix (Fin D) (Fin D) ℤ)
    (Ms : List (Matrix (Fin D) (Fin D) ℤ)) : Prop :=
  IsCommonRightMultiple A Ms ∧ ∀ C, IsCommonRightMultiple C Ms → IsRightMultiple C A

/-- Any two least common right multiples of the same list of matrices are right associates. -/
theorem IsLCRM.rightAssociated {A B : Matrix (Fin D) (Fin D) ℤ}
    {Ms : List (Matrix (Fin D) (Fin D) ℤ)} (hA : IsLCRM A Ms) (hB : IsLCRM B Ms) :
    RightAssociated A B := by
  obtain ⟨_, hBA⟩ := isRightMultiple_iff_isLeftDivisor.mp (hB.2 A hA.1)
  obtain ⟨_, hAB⟩ := isRightMultiple_iff_isLeftDivisor.mp (hA.2 B hB.1)
  obtain ⟨_, U, hBU⟩ := hBA
  obtain ⟨_, V, hAV⟩ := hAB
  have hUV : U * V = 1 := by
    apply hB.1.1.mul_left_cancel
    rw [← Matrix.mul_assoc, hBU, hAV, Matrix.mul_one]
  refine ⟨U, ?_, hBU.symm⟩
  rw [isUnimodular_iff]
  exact isUnit_iff_exists_inv.mpr ⟨V.det, by rw [← Matrix.det_mul, hUV, Matrix.det_one]⟩

/-- Right multiplication of an lcrm by a unimodular matrix is again an lcrm. -/
theorem IsLCRM.mul_unimodular {A U : Matrix (Fin D) (Fin D) ℤ}
    {Ms : List (Matrix (Fin D) (Fin D) ℤ)} (hA : IsLCRM A Ms) (hU : IsUnimodular U) :
    IsLCRM (A * U) Ms := by
  have hAU_ns : IsNonsingular (A * U) := hA.1.1.mul hU.isNonsingular
  obtain ⟨V, hUV, hVU⟩ := hU.exists_inv
  refine ⟨⟨hAU_ns, fun M hM ↦ ?_⟩, fun C hC ↦ ?_⟩
  · obtain ⟨_, P, hP, rfl⟩ := hA.1.2 M hM
    exact ⟨hAU_ns, P * U, hP.mul hU.isNonsingular, Matrix.mul_assoc M P U⟩
  · obtain ⟨hCns, Q, hQ, rfl⟩ := hA.2 C hC
    refine ⟨hCns, V * Q, ?_, by rw [Matrix.mul_assoc A U (V * Q), ← Matrix.mul_assoc U V Q,
      hUV, Matrix.one_mul]⟩
    have hVns : IsNonsingular V := by
      rw [isNonsingular_iff]
      intro h0
      have : (U * V).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
      rw [hUV, Matrix.det_one] at this
      exact one_ne_zero this
    exact hVns.mul hQ

/-- Lattice characterization of lcrm for a list of nonsingular matrices: `A` is an lcrm of `Ms`
if and only if `A` is nonsingular and `range A.mulVecLin = ⨅ M ∈ Ms, range M.mulVecLin`. -/
theorem isLCRM_iff_range_eq_iInf {A : Matrix (Fin D) (Fin D) ℤ}
    {Ms : List (Matrix (Fin D) (Fin D) ℤ)} (hMs : ∀ M ∈ Ms, IsNonsingular M) :
    IsLCRM A Ms ↔ IsNonsingular A ∧
      LinearMap.range A.mulVecLin = ⨅ M ∈ Ms, LinearMap.range M.mulVecLin := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hA, hcrm⟩, hmin⟩
    refine ⟨hA, le_antisymm ?_ ?_⟩
    · refine le_iInf₂ fun M hM ↦ ?_
      exact (isLeftDivisor_iff_range_le (hMs M hM)).mp
        (isRightMultiple_iff_isLeftDivisor.mp (hcrm M hM)).2
    · let L := ⨅ M ∈ Ms, LinearMap.range M.mulVecLin
      have hL : Module.finrank ℤ L = D := by
        refine le_antisymm (by simpa using Submodule.finrank_le L) ?_
        let d : ℤ := (Ms.map fun M ↦ M.det).prod
        have hd : d ≠ 0 := List.prod_ne_zero (by
          simp only [List.mem_map, not_exists, not_and]
          exact fun M hM ↦ hMs M hM)
        have hsub : LinearMap.range ((d • (1 : Matrix (Fin D) (Fin D) ℤ)).mulVecLin) ≤ L := by
          rintro _ ⟨v, rfl⟩
          simp only [L, Submodule.mem_iInf]
          intro M hM
          obtain ⟨k, hk⟩ : M.det ∣ d := List.dvd_prod (List.mem_map.mpr ⟨M, hM, rfl⟩)
          refine ⟨k • (M.adjugate *ᵥ v), ?_⟩
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVecLin_apply,
            Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
            smul_smul, mul_comm k M.det, ← hk, Matrix.smul_mulVec, Matrix.one_mulVec]
        have hdns : IsNonsingular (d • (1 : Matrix (Fin D) (Fin D) ℤ)) := by
          rw [isNonsingular_iff, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
          exact pow_ne_zero D hd
        have hle : Module.finrank ℤ (LinearMap.range
            ((d • (1 : Matrix (Fin D) (Fin D) ℤ)).mulVecLin)) ≤ Module.finrank ℤ L :=
          Submodule.finrank_mono hsub
        rwa [finrank_eq_of_isNonsingular hdns] at hle
      let B := latticeBasisMatrix L hL
      have hB : IsNonsingular B := isNonsingular_latticeBasisMatrix L hL
      have hBr : LinearMap.range B.mulVecLin = L := range_mulVecLin_latticeBasisMatrix L hL
      have hBcrm : IsCommonRightMultiple B Ms := ⟨hB, fun M hM ↦
        isRightMultiple_iff_isLeftDivisor.mpr ⟨hB, (isLeftDivisor_iff_range_le (hMs M hM)).mpr
          (hBr ▸ iInf₂_le M hM)⟩⟩
      change L ≤ LinearMap.range A.mulVecLin
      rw [← hBr]
      exact (isLeftDivisor_iff_range_le hA).mp
        (isRightMultiple_iff_isLeftDivisor.mp (hmin B hBcrm)).2
  · rintro ⟨hA, hr⟩
    refine ⟨⟨hA, fun M hM ↦ isRightMultiple_iff_isLeftDivisor.mpr
      ⟨hA, (isLeftDivisor_iff_range_le (hMs M hM)).mpr (hr ▸ iInf₂_le M hM)⟩⟩,
      fun C ⟨hC, hCcrm⟩ ↦ isRightMultiple_iff_isLeftDivisor.mpr
        ⟨hC, (isLeftDivisor_iff_range_le hA).mpr ?_⟩⟩
    rw [hr]
    exact le_iInf₂ fun M hM ↦ (isLeftDivisor_iff_range_le (hMs M hM)).mp
      (isRightMultiple_iff_isLeftDivisor.mp (hCcrm M hM)).2

private lemma iInf_flatten_range {Mss : List (List (Matrix (Fin D) (Fin D) ℤ))}
    {Gs : List (Matrix (Fin D) (Fin D) ℤ)}
    (hGs : List.Forall₂ IsLCRM Gs Mss) :
    (⨅ M ∈ Mss.flatten, LinearMap.range M.mulVecLin) =
      ⨅ g ∈ Gs, LinearMap.range g.mulVecLin := by
  ext x
  simp only [Submodule.mem_iInf]
  induction hGs with
  | nil => simp
  | @cons g Ms Gs' Mss' hlg _ ih =>
    have hMs : ∀ M ∈ Ms, IsNonsingular M := fun M hM ↦
      (isRightMultiple_iff_isLeftDivisor.mp (hlg.1.2 M hM)).2.1
    have hgr := ((isLCRM_iff_range_eq_iInf hMs).mp hlg).2
    simp only [List.flatten_cons, List.mem_append, List.mem_cons, forall_eq_or_imp]
    refine ⟨fun hx ↦ ⟨?_, ih.mp fun M hM ↦ hx M (Or.inr hM)⟩, ?_⟩
    · rw [hgr, Submodule.mem_iInf]
      intro M
      rw [Submodule.mem_iInf]
      exact fun hM ↦ hx M (Or.inl hM)
    · rintro ⟨hg, hrest'⟩ M (hM | hM)
      · rw [hgr, Submodule.mem_iInf] at hg
        have hgM := hg M
        rw [Submodule.mem_iInf] at hgM
        exact hgM hM
      · exact ih.mpr hrest' M hM

/-- Equation `(1)` (`\label{lcrm1}`, `paper_2c.tex:265-272`): associativity of `lcrm` over
grouped lists of integer matrices. -/
theorem isLCRM_flatten {Mss : List (List (Matrix (Fin D) (Fin D) ℤ))}
    {Gs : List (Matrix (Fin D) (Fin D) ℤ)} {G : Matrix (Fin D) (Fin D) ℤ}
    (hGs : List.Forall₂ IsLCRM Gs Mss)
    (hG : IsLCRM G Gs) :
    IsLCRM G Mss.flatten := by
  have hGs_ns : ∀ g ∈ Gs, IsNonsingular g := by
    clear hG
    induction hGs with
    | nil => intro g hg; cases hg
    | @cons g' Ms Gs' Mss' hlg _ ih =>
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact hlg.1.1
      · exact ih g hg'
  have hflat_ns : ∀ M ∈ Mss.flatten, IsNonsingular M := by
    clear hG hGs_ns
    induction hGs with
    | nil => simp
    | @cons g Ms Gs' Mss' hlg _ ih =>
      intro M hM
      simp only [List.flatten_cons, List.mem_append] at hM
      rcases hM with hM' | hM'
      · exact (isRightMultiple_iff_isLeftDivisor.mp (hlg.1.2 M hM')).2.1
      · exact ih M hM'
  rw [isLCRM_iff_range_eq_iInf hflat_ns]
  rw [isLCRM_iff_range_eq_iInf hGs_ns] at hG
  exact ⟨hG.1, hG.2.trans (iInf_flatten_range hGs).symm⟩

/-- In the paper's convention (`paper_2c.tex:282-284`), `1` is included alongside conventional
rational primes so that unimodular matrices correspond to prime matrices. -/
@[expose] def IsConventionalPrime (n : ℕ) : Prop :=
  Nat.Prime n ∨ n = 1

theorem isConventionalPrime_def (n : ℕ) :
    IsConventionalPrime n = (Nat.Prime n ∨ n = 1) := rfl

@[simp]
theorem isConventionalPrime_iff (n : ℕ) :
    IsConventionalPrime n ↔ Nat.Prime n ∨ n = 1 := Iff.rfl

/-- Definition 1 (`paper_2c.tex:276-280`): a nonsingular `D × D` integer matrix `A` is left prime
(or simply prime) if it cannot be factorized as a product of two non-unimodular matrices. -/
@[expose] def IsPrimeMatrix (A : Matrix (Fin D) (Fin D) ℤ) : Prop :=
  IsNonsingular A ∧ ∀ B C : Matrix (Fin D) (Fin D) ℤ, A = B * C → IsUnimodular B ∨ IsUnimodular C

theorem isPrimeMatrix_def (A : Matrix (Fin D) (Fin D) ℤ) :
    IsPrimeMatrix A =
      (IsNonsingular A ∧
        ∀ B C : Matrix (Fin D) (Fin D) ℤ, A = B * C → IsUnimodular B ∨ IsUnimodular C) := rfl

@[simp]
theorem isPrimeMatrix_iff (A : Matrix (Fin D) (Fin D) ℤ) :
    IsPrimeMatrix A ↔
      IsNonsingular A ∧
        ∀ B C : Matrix (Fin D) (Fin D) ℤ, A = B * C → IsUnimodular B ∨ IsUnimodular C := Iff.rfl

/-- Every unimodular matrix is a prime matrix (`paper_2c.tex:282-284`). -/
theorem IsUnimodular.isPrimeMatrix {U : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnimodular U) :
    IsPrimeMatrix U := by
  refine ⟨hU.isNonsingular, fun B C hBC ↦ Or.inl ?_⟩
  rw [hBC] at hU
  have hC : IsUnimodular C := by
    rw [isUnimodular_iff, Matrix.det_mul, IsUnit.mul_iff] at hU
    exact hU.2
  exact (IsUnimodular.mul_iff_left hC).mp hU

/-- Right-multiplying a prime matrix by a unimodular matrix yields a prime matrix. -/
theorem IsPrimeMatrix.mul_unimodular {A U : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsPrimeMatrix A) (hU : IsUnimodular U) : IsPrimeMatrix (A * U) := by
  obtain ⟨V, hUV, hVU⟩ := hU.exists_inv
  refine ⟨hA.1.mul hU.isNonsingular, fun B C hBC ↦ ?_⟩
  have hAeq : A = B * (C * V) := by
    rw [← Matrix.mul_assoc, ← hBC, Matrix.mul_assoc, hUV, Matrix.mul_one]
  rcases hA.2 B (C * V) hAeq with hB | hCV
  · exact Or.inl hB
  · refine Or.inr ?_
    have hV : IsUnimodular V := by
      rw [isUnimodular_iff]
      exact isUnit_iff_exists_inv.mpr ⟨U.det, by rw [← Matrix.det_mul, hVU, Matrix.det_one]⟩
    exact (IsUnimodular.mul_iff_left hV).mp hCV

/-- Left-multiplying a prime matrix by a unimodular matrix yields a prime matrix. -/
theorem IsPrimeMatrix.unimodular_mul {U A : Matrix (Fin D) (Fin D) ℤ}
    (hU : IsUnimodular U) (hA : IsPrimeMatrix A) : IsPrimeMatrix (U * A) := by
  obtain ⟨V, hUV, hVU⟩ := hU.exists_inv
  refine ⟨hU.isNonsingular.mul hA.1, fun B C hBC ↦ ?_⟩
  have hAeq : A = (V * B) * C := by
    rw [Matrix.mul_assoc, ← hBC, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
  rcases hA.2 (V * B) C hAeq with hVB | hC
  · refine Or.inl ?_
    have hV : IsUnimodular V := by
      rw [isUnimodular_iff]
      exact isUnit_iff_exists_inv.mpr ⟨U.det, by rw [← Matrix.det_mul, hVU, Matrix.det_one]⟩
    exact (IsUnimodular.mul_iff_right hV).mp hVB
  · exact Or.inr hC

theorem IsPrimeMatrix.of_rightAssociated {A B : Matrix (Fin D) (Fin D) ℤ}
    (h : RightAssociated A B) (hB : IsPrimeMatrix B) : IsPrimeMatrix A := by
  obtain ⟨U, hU, rfl⟩ := h
  exact hB.mul_unimodular hU

end BasicPredicates

end Papers.arxiv_2505_00862
