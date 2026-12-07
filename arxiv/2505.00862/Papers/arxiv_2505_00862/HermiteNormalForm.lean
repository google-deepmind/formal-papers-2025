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

public import Papers.arxiv_2505_00862.Defs
public import Papers.arxiv_2505_00862.PrimeMatrices
public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Unique

/-!
# Hermite Normal Form of Prime Integer Matrices

This module formalizes the existence and uniqueness of lower-triangular Hermite normal forms for
nonsingular integer matrices, the column-concatenation characterization of left coprimality, the
structure of the Hermite normal form of a non-unimodular prime integer matrix (Proposition 3 and
equation `(2.1)`), the `4 × 4` worked example, and the characterization of pairwise left co-prime
prime integer matrices (Proposition 4) from Section 2 of Xiang-Gen Xia and Guangpu Guo, *Prime and
Co-prime Integer Matrices* (`arXiv:2505.00862v4`).

## Main declarations

* `Papers.«arxiv-2505.00862».existsUnique_lowerHermiteNormalForm` and
  `Papers.«arxiv-2505.00862».lowerHermiteForm`: existence, uniqueness, and canonical selector for
  the lower-triangular Hermite normal form `H` in `A = H * U` (`U` unimodular).
* `Papers.«arxiv-2505.00862».concatCols` and
  `Papers.«arxiv-2505.00862».isLeftCoprime_iff_exists_gl_concatCols`: characterization of left
  coprimality of `M` and `N` via right unimodular reduction of `[M | N]` to `[I | 0]`.
* `Papers.«arxiv-2505.00862».IsPrimeLowerHNF` and
  `Papers.«arxiv-2505.00862».primeLowerHNFMatrix`: the canonical lower Hermite normal form
  `(2.1)` of a non-unimodular prime integer matrix.
* `Papers.«arxiv-2505.00862».proposition7_hnf_of_nonunimodular_prime`: Proposition 3
  (`\label{P7}`), establishing the four structural properties of the Hermite normal form of any
  non-unimodular prime integer matrix.
* `Papers.«arxiv-2505.00862».example_four_by_four_prime_hnf`: the `4 × 4` Hermite normal form
  example with pivot `3` in row `3`.
* `Papers.«arxiv-2505.00862».proposition8_coprime_of_different_hnf`,
  `Papers.«arxiv-2505.00862».proposition8_family_pairwise_coprime_of_different_hnf`, and
  `Papers.«arxiv-2505.00862».pairwise_leftCoprime_prime_matrices_iff`: Proposition 4 (`\label{P8}`)
  and the complete characterization of pairwise left co-prime families of prime integer matrices.

## Source correspondence

* Section 2 (`paper_2c.tex:243-245`): column-concatenation characterization of left coprimality.
* Section 2 (`paper_2c.tex:373-468`): uniqueness of Hermite normal form, Proposition 3
  (`\label{P7}`), equation `(2.1)` (`\label{2.1}`), worked `4 × 4` example, and Proposition 4
  (`\label{P8}`).
-/

public section

namespace Papers.arxiv_2505_00862

open scoped Matrix

section LowerHermiteUniqueness

private lemma range_submatrix_rev_eq {D : ℕ} {H₁ H₂ : Matrix (Fin D) (Fin D) ℤ}
    (hr : LinearMap.range H₁.mulVecLin = LinearMap.range H₂.mulVecLin) :
    LinearMap.range (H₁.submatrix Fin.rev Fin.rev).mulVecLin =
      LinearMap.range (H₂.submatrix Fin.rev Fin.rev).mulVecLin := by
  ext x
  have hx : (x ∘ Fin.rev) ∈ LinearMap.range H₁.mulVecLin ↔
      (x ∘ Fin.rev) ∈ LinearMap.range H₂.mulVecLin := by rw [hr]
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply] at hx ⊢
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · have hmem : ∃ w : Fin D → ℤ, H₁ *ᵥ w = x ∘ Fin.rev := by
      refine ⟨v ∘ Fin.rev, ?_⟩
      ext i
      have hi := congrFun hv i.rev
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fin.rev_rev,
        Function.comp_apply] at hi ⊢
      have hrev : (∑ k : Fin D, H₁ i (Fin.revPerm k) * v (Fin.revPerm k).rev) =
          ∑ k : Fin D, H₁ i k.rev * v k := by simp
      exact (Equiv.sum_comp (Fin.revPerm (n := D)) fun k ↦ H₁ i k * v k.rev).symm.trans
        (hrev.trans hi)
    obtain ⟨w, hw⟩ := hx.mp hmem
    refine ⟨w ∘ Fin.rev, ?_⟩
    ext i
    have hi := congrFun hw i.rev
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fin.rev_rev,
      Function.comp_apply] at hi ⊢
    exact (Equiv.sum_comp (Fin.revPerm (n := D)) fun k ↦ H₂ i.rev k * w k).trans hi
  · have hmem : ∃ w : Fin D → ℤ, H₂ *ᵥ w = x ∘ Fin.rev := by
      refine ⟨v ∘ Fin.rev, ?_⟩
      ext i
      have hi := congrFun hv i.rev
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fin.rev_rev,
        Function.comp_apply] at hi ⊢
      have hrev : (∑ k : Fin D, H₂ i (Fin.revPerm k) * v (Fin.revPerm k).rev) =
          ∑ k : Fin D, H₂ i k.rev * v k := by simp
      exact (Equiv.sum_comp (Fin.revPerm (n := D)) fun k ↦ H₂ i k * v k.rev).symm.trans
        (hrev.trans hi)
    obtain ⟨w, hw⟩ := hx.mpr hmem
    refine ⟨w ∘ Fin.rev, ?_⟩
    ext i
    have hi := congrFun hw i.rev
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fin.rev_rev,
      Function.comp_apply] at hi ⊢
    exact (Equiv.sum_comp (Fin.revPerm (n := D)) fun k ↦ H₁ i.rev k * w k).trans hi

/-- Two square lower-triangular Hermite normal form matrices with the same column lattice are
equal. -/
theorem isLowerHermiteNormalForm_eq_of_range_eq {D : ℕ} {H₁ H₂ : Matrix (Fin D) (Fin D) ℤ}
    (h₁ : H₁.IsLowerHermiteNormalForm) (h₂ : H₂.IsLowerHermiteNormalForm)
    (hr : LinearMap.range H₁.mulVecLin = LinearMap.range H₂.mulVecLin) : H₁ = H₂ := by
  have h₁' := (Matrix.isLowerHermiteNormalForm_iff_submatrix_rev H₁).mp h₁
  have h₂' := (Matrix.isLowerHermiteNormalForm_iff_submatrix_rev H₂).mp h₂
  have heq := h₁'.eq_of_range_mulVecLin_eq h₂' (range_submatrix_rev_eq hr)
  ext i j
  have hij := congrFun (congrFun heq i.rev) j.rev
  simpa using hij

/-- Two right-associated square lower-triangular Hermite normal form matrices are equal. -/
theorem isLowerHermiteNormalForm_eq_of_rightAssociated {D : ℕ}
    {H₁ H₂ : Matrix (Fin D) (Fin D) ℤ}
    (h₁ : H₁.IsLowerHermiteNormalForm) (h₂ : H₂.IsLowerHermiteNormalForm)
    (hass : RightAssociated H₁ H₂) : H₁ = H₂ :=
  isLowerHermiteNormalForm_eq_of_range_eq h₁ h₂
    ((rightAssociated_iff_range_eq h₁.det_ne_zero h₂.det_ne_zero).mp hass)

private lemma rank_eq_of_isNonsingular {D : ℕ} {A : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsNonsingular A) : A.rank = D := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hdet : IsUnit (A.map f).det := by
    have hmap : (A.map f).det = f A.det := (RingHom.map_det f A).symm
    rw [hmap, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr hA
  have hq : (A.map f).rank = D := by
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet), Fintype.card_fin]
  simpa [f] using (Matrix.rank_map_intCast_eq (R := ℚ) A).symm.trans hq

private lemma hermitePad_self_eq {D : ℕ} (H : Matrix (Fin D) (Fin D) ℤ) :
    Matrix.hermitePad H D = H := by
  ext i j
  simp [Matrix.hermitePad_apply]

/-- Existence and uniqueness of the lower-triangular Hermite normal form (`paper_2c.tex:374-377`):
every nonsingular `D × D` integer matrix `A` has a unique lower-triangular Hermite normal form `H`
such that `A = H * U` for some unimodular matrix `U`. -/
theorem existsUnique_lowerHermiteNormalForm {D : ℕ} {A : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsNonsingular A) :
    ∃! H : Matrix (Fin D) (Fin D) ℤ, H.IsLowerHermiteNormalForm ∧ RightAssociated A H := by
  obtain ⟨_, H, C, hH, hAC⟩ :=
    Matrix.exists_lowerHermiteDecomposition_of_rank_eq A (rank_eq_of_isNonsingular hA)
  rw [hermitePad_self_eq] at hAC
  have hAeq : A = H * ((↑C⁻¹ : Matrix (Fin D) (Fin D) ℤ)) := by
    calc
      A = A * ((C : Matrix (Fin D) (Fin D) ℤ) * (↑C⁻¹ : Matrix (Fin D) (Fin D) ℤ)) := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = (A * (C : Matrix (Fin D) (Fin D) ℤ)) * (↑C⁻¹ : Matrix (Fin D) (Fin D) ℤ) :=
        (Matrix.mul_assoc _ _ _).symm
      _ = H * (↑C⁻¹ : Matrix (Fin D) (Fin D) ℤ) := by rw [hAC]
  refine ⟨H, ⟨hH, ⟨↑C⁻¹, isUnimodular_gl C⁻¹, hAeq⟩⟩, ?_⟩
  rintro H' ⟨hH', hass'⟩
  exact isLowerHermiteNormalForm_eq_of_rightAssociated hH' hH (hass'.symm.trans ⟨↑C⁻¹,
    isUnimodular_gl C⁻¹, hAeq⟩)

/-- The unique lower-triangular Hermite normal form of a nonsingular `D × D` integer matrix. -/
noncomputable def lowerHermiteForm {D : ℕ} (A : Matrix (Fin D) (Fin D) ℤ)
    (hA : IsNonsingular A) : Matrix (Fin D) (Fin D) ℤ :=
  (existsUnique_lowerHermiteNormalForm hA).choose

/-- `lowerHermiteForm A hA` is in lower-triangular Hermite normal form. -/
theorem lowerHermiteForm_isLowerHermiteNormalForm {D : ℕ} (A : Matrix (Fin D) (Fin D) ℤ)
    (hA : IsNonsingular A) : (lowerHermiteForm A hA).IsLowerHermiteNormalForm :=
  (existsUnique_lowerHermiteNormalForm hA).choose_spec.1.1

/-- Every nonsingular integer matrix `A` is right-associated to `lowerHermiteForm A hA`. -/
theorem lowerHermiteForm_rightAssociated {D : ℕ} (A : Matrix (Fin D) (Fin D) ℤ)
    (hA : IsNonsingular A) : RightAssociated A (lowerHermiteForm A hA) :=
  (existsUnique_lowerHermiteNormalForm hA).choose_spec.1.2

/-- Any lower-triangular Hermite normal form matrix right-associated to `A` equals
`lowerHermiteForm A hA`. -/
theorem lowerHermiteForm_eq_of_isLowerHermiteNormalForm {D : ℕ}
    {A H : Matrix (Fin D) (Fin D) ℤ} (hA : IsNonsingular A)
    (hH : H.IsLowerHermiteNormalForm) (hass : RightAssociated A H) :
    lowerHermiteForm A hA = H :=
  ((existsUnique_lowerHermiteNormalForm hA).choose_spec.2 H ⟨hH, hass⟩).symm

/-- Two nonsingular integer matrices have the same lower Hermite normal form if and only if they
are right-associated. -/
theorem lowerHermiteForm_eq_iff_rightAssociated {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsNonsingular A) (hB : IsNonsingular B) :
    lowerHermiteForm A hA = lowerHermiteForm B hB ↔ RightAssociated A B := by
  refine ⟨fun heq ↦ ?_, fun hass ↦ ?_⟩
  · have h1 := lowerHermiteForm_rightAssociated A hA
    have h2 := lowerHermiteForm_rightAssociated B hB
    rw [heq] at h1
    exact h1.trans h2.symm
  · exact lowerHermiteForm_eq_of_isLowerHermiteNormalForm hA
      (lowerHermiteForm_isLowerHermiteNormalForm B hB)
      (hass.trans (lowerHermiteForm_rightAssociated B hB))

/-- The determinant of `lowerHermiteForm A hA` equals `|det A|`. -/
theorem det_lowerHermiteForm {D : ℕ} (A : Matrix (Fin D) (Fin D) ℤ) (hA : IsNonsingular A) :
    (lowerHermiteForm A hA).det = (A.det.natAbs : ℤ) := by
  have hpos := (lowerHermiteForm_isLowerHermiteNormalForm A hA).det_pos
  have habs := (lowerHermiteForm_rightAssociated A hA).symm.natAbs_det_eq
  omega

end LowerHermiteUniqueness

section ConcatenatedCoprimality

/-- Horizontal concatenation `[M | N]` of two `D × D` integer matrices into a `D × 2D` matrix. -/
@[expose] def concatCols {D : ℕ} (M N : Matrix (Fin D) (Fin D) ℤ) :
    Matrix (Fin D) (Fin (D + D)) ℤ :=
  Matrix.of fun i k ↦
    if hk : (k : ℕ) < D then M i ⟨k, hk⟩ else N i ⟨(k : ℕ) - D, by omega⟩

@[simp]
theorem concatCols_castAdd {D : ℕ} (M N : Matrix (Fin D) (Fin D) ℤ) (i j : Fin D) :
    concatCols M N i (Fin.castAdd D j) = M i j := by
  simp [concatCols]

@[simp]
theorem concatCols_addNat {D : ℕ} (M N : Matrix (Fin D) (Fin D) ℤ) (i j : Fin D) :
    concatCols M N i (Fin.addNat j D) = N i j := by
  simp [concatCols]

private lemma range_concatCols_eq_sup {D : ℕ} (M N : Matrix (Fin D) (Fin D) ℤ) :
    LinearMap.range (concatCols M N).mulVecLin =
      LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
  ext x
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_sup]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩ ↦ ?_⟩
  · refine ⟨M *ᵥ (fun j ↦ w (Fin.castAdd D j)), ⟨_, rfl⟩,
      N *ᵥ (fun j ↦ w (Fin.natAdd D j)), ⟨_, rfl⟩, ?_⟩
    ext i
    rw [← hw]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
    symm
    rw [Fin.sum_univ_add]
    simp
  · refine ⟨fun k : Fin (D + D) ↦
      if hk : (k : ℕ) < D then u ⟨k, hk⟩ else v ⟨(k : ℕ) - D, by omega⟩, ?_⟩
    ext i
    rw [← huv]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
    rw [Fin.sum_univ_add]
    simp

private lemma range_mul_gl_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (C : GL (Fin n) ℤ) :
    LinearMap.range (A * (C : Matrix (Fin n) (Fin n) ℤ)).mulVecLin =
      LinearMap.range A.mulVecLin := by
  ext x
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨(C : Matrix (Fin n) (Fin n) ℤ) *ᵥ v, by
    rwa [Matrix.mulVec_mulVec]⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  refine ⟨(↑C⁻¹ : Matrix (Fin n) (Fin n) ℤ) *ᵥ v, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.mul_one, hv]

private lemma range_hermitePad_eq {D : ℕ} (H : Matrix (Fin D) (Fin D) ℤ) :
    LinearMap.range (Matrix.hermitePad H (D + D)).mulVecLin = LinearMap.range H.mulVecLin := by
  ext x
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨fun j : Fin D ↦ w (Fin.castAdd D j), ?_⟩,
    fun ⟨v, hv⟩ ↦ ⟨fun k : Fin (D + D) ↦ if hk : (k : ℕ) < D then v ⟨k, hk⟩ else 0, ?_⟩⟩
  · ext i
    rw [← hw]
    simp only [Matrix.mulVec, dotProduct, Matrix.hermitePad_apply]
    symm
    rw [Fin.sum_univ_add]
    simp
  · ext i
    rw [← hv]
    simp only [Matrix.mulVec, dotProduct, Matrix.hermitePad_apply]
    rw [Fin.sum_univ_add]
    simp

private lemma hermitePad_one_eq_concatCols {D : ℕ} :
    Matrix.hermitePad (1 : Matrix (Fin D) (Fin D) ℤ) (D + D) =
      concatCols (1 : Matrix (Fin D) (Fin D) ℤ) 0 := by
  ext i k
  simp only [Matrix.hermitePad_apply, concatCols, Matrix.of_apply]
  split_ifs <;> rfl

/-- Column-concatenation characterization of left coprimality (`paper_2c.tex:243-245`): two
`D × D` integer matrices `M` and `N` are left co-prime if and only if `[M | N]` can be reduced on
the right by a unimodular `2D × 2D` matrix to `[I | 0]`. -/
theorem isLeftCoprime_iff_exists_gl_concatCols {D : ℕ} {M N : Matrix (Fin D) (Fin D) ℤ} :
    IsLeftCoprime M N ↔
      ∃ C : GL (Fin (D + D)) ℤ,
        concatCols M N * (C : Matrix (Fin (D + D)) (Fin (D + D)) ℤ) =
          concatCols (1 : Matrix (Fin D) (Fin D) ℤ) 0 := by
  rw [isLeftCoprime_iff_sup_range_eq_top, ← range_concatCols_eq_sup]
  refine ⟨fun htop ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · have hrank : (concatCols M N).rank = D := by
      rw [← Matrix.rank_map_intCast_eq (R := ℚ)]
      refine le_antisymm ?_ ?_
      · simpa using Matrix.rank_le_card_height ((concatCols M N).map (Int.cast : ℤ → ℚ))
      · have hq_top : LinearMap.range ((concatCols M N).map (Int.cast : ℤ → ℚ)).mulVecLin = ⊤ := by
          rw [eq_top_iff]
          intro v _
          let den : ℕ := ∏ i : Fin D, (v i).den
          have hden_pos : 0 < den := Finset.prod_pos fun i _ ↦ (v i).pos
          let vz : Fin D → ℤ := fun i ↦ (v i).num * ((den / (v i).den : ℕ) : ℤ)
          have hvz : ∀ i : Fin D, (vz i : ℚ) = (den : ℚ) * v i := by
            intro i
            obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun k ↦ (v k).den) (Finset.mem_univ i)
            have hq_den : den = (v i).den * q := hq
            have hdiv : den / (v i).den = q := by
              rw [hq_den, Nat.mul_div_cancel_left _ (v i).pos]
            have hq' : (den : ℚ) = ((v i).den : ℚ) * (q : ℚ) := by exact_mod_cast hq_den
            calc
              (vz i : ℚ) = ((v i).num : ℚ) * (q : ℚ) := by
                have hdivz : ((den / (v i).den : ℕ) : ℤ) = (q : ℤ) := congrArg Nat.cast hdiv
                simp only [vz, hdivz, Int.cast_mul, Int.cast_natCast]
              _ = (((v i).den : ℚ) * v i) * (q : ℚ) := by rw [Rat.den_mul_eq_num]
              _ = (((v i).den : ℚ) * (q : ℚ)) * v i := by ring
              _ = (den : ℚ) * v i := by rw [← hq']
          have hvz_mem : vz ∈ LinearMap.range (concatCols M N).mulVecLin := by
            rw [htop]; trivial
          obtain ⟨w, hw⟩ := hvz_mem
          refine ⟨fun k ↦ (w k : ℚ) / (den : ℚ), ?_⟩
          ext i
          have hden_q : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
          have hwi : (∑ j : Fin (D + D), concatCols M N i j * w j) = vz i := congrFun hw i
          let matQ := (concatCols M N).map (Int.cast : ℤ → ℚ)
          calc
            (matQ.mulVecLin (fun k ↦ (w k : ℚ) / (den : ℚ))) i
                = ∑ j : Fin (D + D),
                    (concatCols M N i j : ℚ) * ((w j : ℚ) / (den : ℚ)) := rfl
            _ = (∑ j : Fin (D + D), ((concatCols M N i j * w j : ℤ) : ℚ)) / (den : ℚ) := by
              simp only [Int.cast_mul, mul_div_assoc', ← Finset.sum_div]
            _ = (vz i : ℚ) / (den : ℚ) := by
              have hsum : (∑ j : Fin (D + D), ((concatCols M N i j * w j : ℤ) : ℚ)) =
                  ((∑ j : Fin (D + D), concatCols M N i j * w j : ℤ) : ℚ) := by
                push_cast; rfl
              rw [hsum, hwi]
            _ = v i := by rw [hvz i, mul_div_cancel_left₀ _ hden_q]
        have hfin : Module.finrank ℚ
            (LinearMap.range ((concatCols M N).map (Int.cast : ℤ → ℚ)).mulVecLin) = D := by
          rw [hq_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
        simpa [Matrix.rank] using hfin.ge
    obtain ⟨_, H, C, hH, hAC⟩ :=
      Matrix.exists_lowerHermiteDecomposition_of_rank_eq (concatCols M N) hrank
    have hHrange : LinearMap.range H.mulVecLin =
        LinearMap.range (1 : Matrix (Fin D) (Fin D) ℤ).mulVecLin := by
      calc
        LinearMap.range H.mulVecLin =
            LinearMap.range (Matrix.hermitePad H (D + D)).mulVecLin :=
          (range_hermitePad_eq H).symm
        _ = LinearMap.range
              (concatCols M N * (C : Matrix (Fin (D + D)) (Fin (D + D)) ℤ)).mulVecLin := by
          rw [hAC]
        _ = LinearMap.range (concatCols M N).mulVecLin := range_mul_gl_eq (concatCols M N) C
        _ = ⊤ := htop
        _ = LinearMap.range (1 : Matrix (Fin D) (Fin D) ℤ).mulVecLin := by
          rw [Matrix.mulVecLin_one, LinearMap.range_id]
    have hHeq : H = 1 :=
      isLowerHermiteNormalForm_eq_of_range_eq hH Matrix.IsLowerHermiteNormalForm.one hHrange
    subst hHeq
    exact ⟨C, hAC.trans hermitePad_one_eq_concatCols⟩
  · calc
      LinearMap.range (concatCols M N).mulVecLin =
          LinearMap.range
            (concatCols M N * (C : Matrix (Fin (D + D)) (Fin (D + D)) ℤ)).mulVecLin :=
        (range_mul_gl_eq (concatCols M N) C).symm
      _ = LinearMap.range (concatCols (1 : Matrix (Fin D) (Fin D) ℤ) 0).mulVecLin := by
        rw [hC]
      _ = LinearMap.range (1 : Matrix (Fin D) (Fin D) ℤ).mulVecLin ⊔
            LinearMap.range (0 : Matrix (Fin D) (Fin D) ℤ).mulVecLin :=
        range_concatCols_eq_sup 1 0
      _ = ⊤ := by simp [Matrix.mulVecLin_one, LinearMap.range_id]

end ConcatenatedCoprimality

section PrimeHermiteNormalForm

/-- Structural predicate for the lower-triangular Hermite normal form `(2.1)` (`\label{2.1}`,
`paper_2c.tex:381-417`) of a non-unimodular prime integer matrix: `H` is lower triangular, has a
unique non-`1` diagonal entry `H m₀ m₀ = λ_D > 1` which is a rational prime, has zeros strictly
below the diagonal in all rows `m ≠ m₀`, and has entries `0 ≤ H m₀ n < H m₀ m₀` for `n < m₀`. -/
@[expose] def IsPrimeLowerHNF {D : ℕ} (H : Matrix (Fin D) (Fin D) ℤ) : Prop :=
  H.IsLowerTriangular ∧
    (∃! m₀ : Fin D, 1 < H m₀ m₀ ∧ Nat.Prime (H m₀ m₀).natAbs ∧ ∀ m : Fin D, m ≠ m₀ → H m m = 1) ∧
    (∀ m₀ : Fin D, 1 < H m₀ m₀ →
      (∀ m : Fin D, m ≠ m₀ → ∀ n : Fin D, n < m → H m n = 0) ∧
      (∀ n : Fin D, n < m₀ → 0 ≤ H m₀ n ∧ H m₀ n < H m₀ m₀))

theorem isPrimeLowerHNF_def {D : ℕ} (H : Matrix (Fin D) (Fin D) ℤ) :
    IsPrimeLowerHNF H =
      (H.IsLowerTriangular ∧
        (∃! m₀ : Fin D, 1 < H m₀ m₀ ∧ Nat.Prime (H m₀ m₀).natAbs ∧
          ∀ m : Fin D, m ≠ m₀ → H m m = 1) ∧
        (∀ m₀ : Fin D, 1 < H m₀ m₀ →
          (∀ m : Fin D, m ≠ m₀ → ∀ n : Fin D, n < m → H m n = 0) ∧
          (∀ n : Fin D, n < m₀ → 0 ≤ H m₀ n ∧ H m₀ n < H m₀ m₀))) := rfl

@[simp]
theorem isPrimeLowerHNF_iff {D : ℕ} (H : Matrix (Fin D) (Fin D) ℤ) :
    IsPrimeLowerHNF H ↔
      H.IsLowerTriangular ∧
        (∃! m₀ : Fin D, 1 < H m₀ m₀ ∧ Nat.Prime (H m₀ m₀).natAbs ∧
          ∀ m : Fin D, m ≠ m₀ → H m m = 1) ∧
        (∀ m₀ : Fin D, 1 < H m₀ m₀ →
          (∀ m : Fin D, m ≠ m₀ → ∀ n : Fin D, n < m → H m n = 0) ∧
          (∀ n : Fin D, n < m₀ → 0 ≤ H m₀ n ∧ H m₀ n < H m₀ m₀)) := Iff.rfl

/-- Explicit matrix construction from equation `(2.1)` (`\label{2.1}`, `paper_2c.tex:404-416`):
given pivot row `m₀ : Fin D`, prime integer `lam : ℕ`, and sub-diagonal entries
`a : Fin m₀ → ℕ` in row `m₀`, constructs the `D × D` lower-triangular matrix with `lam` at
`(m₀, m₀)`, `1` on all other diagonal positions, `(a ⟨n, h⟩ : ℤ)` at `(m₀, n)` for `n < m₀`,
and `0` elsewhere. -/
@[expose] def primeLowerHNFMatrix {D : ℕ} (m₀ : Fin D) (lam : ℕ) (a : Fin m₀ → ℕ) :
    Matrix (Fin D) (Fin D) ℤ :=
  Matrix.of fun i j ↦
    if i = j then (if i = m₀ then (lam : ℤ) else 1)
    else if hi : i = m₀ ∧ j < m₀ then (a ⟨j, hi.2⟩ : ℤ)
    else 0

theorem primeLowerHNFMatrix_apply {D : ℕ} (m₀ : Fin D) (lam : ℕ) (a : Fin m₀ → ℕ)
    (i j : Fin D) :
    primeLowerHNFMatrix m₀ lam a i j =
      if i = j then (if i = m₀ then (lam : ℤ) else 1)
      else if hi : i = m₀ ∧ j < m₀ then (a ⟨j, hi.2⟩ : ℤ)
      else 0 := rfl

/-- When `lam` is a rational prime and `a k < lam` for all `k : Fin m₀`,
`primeLowerHNFMatrix m₀ lam a` satisfies `IsPrimeLowerHNF`. -/
theorem isPrimeLowerHNF_primeLowerHNFMatrix {D : ℕ} (m₀ : Fin D) {lam : ℕ}
    (hlam : Nat.Prime lam) {a : Fin m₀ → ℕ} (ha : ∀ k : Fin m₀, a k < lam) :
    IsPrimeLowerHNF (primeLowerHNFMatrix m₀ lam a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
    have hnot : ¬ (i = m₀ ∧ j < m₀) := fun ⟨h1, h2⟩ ↦ by subst h1; exact lt_asymm hlt h2
    simp [primeLowerHNFMatrix_apply, hlt.ne, hnot]
  · refine ⟨m₀, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [primeLowerHNFMatrix_apply, ↓reduceIte]
      exact_mod_cast hlam.one_lt
    · simpa [primeLowerHNFMatrix_apply] using hlam
    · intro m hm
      simp [primeLowerHNFMatrix_apply, hm]
    · rintro m' ⟨hgt, _, _⟩
      by_contra hne
      simp only [primeLowerHNFMatrix_apply, ↓reduceIte, hne] at hgt
      omega
  · intro m' hm'
    have hm_eq : m' = m₀ := by
      by_contra hne
      simp only [primeLowerHNFMatrix_apply, ↓reduceIte, hne] at hm'
      omega
    rw [hm_eq]
    refine ⟨fun m hm n hnm ↦ ?_, fun n hnm₀ ↦ ?_⟩
    · simp [primeLowerHNFMatrix_apply, hnm.ne', hm]
    · simp only [primeLowerHNFMatrix_apply, hnm₀.ne', ↓reduceIte, hnm₀, and_self, ↓reduceDIte]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast ha ⟨n, hnm₀⟩

/-- Every matrix satisfying `IsPrimeLowerHNF` is a lower-triangular Hermite normal form and a
non-unimodular prime integer matrix (`paper_2c.tex:455-468`). -/
theorem isPrimeMatrix_of_isPrimeLowerHNF {D : ℕ} {H : Matrix (Fin D) (Fin D) ℤ}
    (h : IsPrimeLowerHNF H) :
    H.IsLowerHermiteNormalForm ∧ IsPrimeMatrix H ∧ ¬ IsUnimodular H := by
  obtain ⟨hlow, ⟨m₀, ⟨hgt, hp, hdiag1⟩, _⟩, hrows⟩ := h
  have hdiag_pos : ∀ i : Fin D, 0 < H i i := by
    intro i
    by_cases hi : i = m₀
    · subst hi; omega
    · rw [hdiag1 i hi]; exact zero_lt_one
  have hnonneg : ∀ {i j : Fin D}, j < i → 0 ≤ H i j := by
    intro i j hji
    by_cases hi : i = m₀
    · rw [hi]; exact ((hrows m₀ hgt).2 j (hi ▸ hji)).1
    · rw [(hrows m₀ hgt).1 i hi j hji]
  have hlt_diag : ∀ {i j : Fin D}, j < i → H i j < H i i := by
    intro i j hji
    by_cases hi : i = m₀
    · rw [hi]; exact ((hrows m₀ hgt).2 j (hi ▸ hji)).2
    · rw [(hrows m₀ hgt).1 i hi j hji, hdiag1 i hi]; exact zero_lt_one
  have hhnf : H.IsLowerHermiteNormalForm := ⟨hlow, hdiag_pos, hnonneg, hlt_diag⟩
  have hdet : H.det = H m₀ m₀ := by
    rw [hhnf.det_eq_prod_diag]
    have hsplit := Finset.mul_prod_erase Finset.univ (fun i ↦ H i i) (Finset.mem_univ m₀)
    have hone : ∏ i ∈ Finset.univ.erase m₀, H i i = 1 :=
      Finset.prod_eq_one fun i hi ↦ hdiag1 i (Finset.ne_of_mem_erase hi)
    rw [hone, mul_one] at hsplit
    exact hsplit.symm
  have hdet_abs : H.det.natAbs = (H m₀ m₀).natAbs := by rw [hdet]
  have hprime : IsPrimeMatrix H :=
    (proposition2_isPrimeMatrix_iff_det H).mpr (Or.inl (hdet_abs ▸ hp))
  have hnonuni : ¬ IsUnimodular H := by
    rw [isUnimodular_iff, Int.isUnit_iff_natAbs_eq, hdet_abs]
    exact hp.ne_one
  exact ⟨hhnf, hprime, hnonuni⟩

/-- For any rational prime `lam` and `a : Fin m₀ → ℕ` with `a k < lam`,
`primeLowerHNFMatrix m₀ lam a` is a non-unimodular prime integer matrix. -/
theorem isPrimeMatrix_primeLowerHNFMatrix {D : ℕ} (m₀ : Fin D) {lam : ℕ}
    (hlam : Nat.Prime lam) {a : Fin m₀ → ℕ} (ha : ∀ k : Fin m₀, a k < lam) :
    IsPrimeMatrix (primeLowerHNFMatrix m₀ lam a) ∧
      ¬ IsUnimodular (primeLowerHNFMatrix m₀ lam a) :=
  ⟨(isPrimeMatrix_of_isPrimeLowerHNF (isPrimeLowerHNF_primeLowerHNFMatrix m₀ hlam ha)).2.1,
    (isPrimeMatrix_of_isPrimeLowerHNF (isPrimeLowerHNF_primeLowerHNFMatrix m₀ hlam ha)).2.2⟩

/-- Distinct parameter triples `(m₀, lam, a)` with `1 < lam` produce distinct matrices
`primeLowerHNFMatrix m₀ lam a` (`paper_2c.tex:455-460`). -/
theorem primeLowerHNFMatrix_injective {D : ℕ}
    {m₁ m₂ : Fin D} {lam₁ lam₂ : ℕ} (h1 : 1 < lam₁)
    {a₁ : Fin m₁ → ℕ} {a₂ : Fin m₂ → ℕ}
    (heq : primeLowerHNFMatrix m₁ lam₁ a₁ = primeLowerHNFMatrix m₂ lam₂ a₂) :
    ∃ hm : m₁ = m₂, lam₁ = lam₂ ∧ ∀ k : Fin m₁, a₁ k = a₂ (hm ▸ k) := by
  have hm : m₁ = m₂ := by
    by_contra hne
    have hdiag := congrFun (congrFun heq m₁) m₁
    simp only [primeLowerHNFMatrix_apply, ↓reduceIte, hne] at hdiag
    omega
  subst hm
  have hlam : lam₁ = lam₂ := by
    have hdiag := congrFun (congrFun heq m₁) m₁
    simp only [primeLowerHNFMatrix_apply, ↓reduceIte] at hdiag
    exact Nat.cast_injective hdiag
  refine ⟨rfl, hlam, fun k ↦ ?_⟩
  let j : Fin D := ⟨(k : ℕ), Nat.lt_trans k.2 m₁.2⟩
  have hk := congrFun (congrFun heq m₁) j
  have hlt : j < m₁ := k.2
  have hne : m₁ ≠ j := hlt.ne'
  simp only [primeLowerHNFMatrix_apply, hne, ↓reduceIte, hlt, and_self, ↓reduceDIte] at hk
  exact Nat.cast_injective hk

private lemma exists_unique_diag_gt_one_of_isLowerHNF_prime {D : ℕ}
    {H : Matrix (Fin D) (Fin D) ℤ} (hH : H.IsLowerHermiteNormalForm)
    (hprime : IsPrimeMatrix H) (hnonuni : ¬ IsUnimodular H) :
    ∃! m₀ : Fin D, 1 < H m₀ m₀ ∧ Nat.Prime (H m₀ m₀).natAbs ∧ ∀ m : Fin D, m ≠ m₀ → H m m = 1 := by
  have hdet_prime : Nat.Prime H.det.natAbs := by
    rcases (proposition2_isPrimeMatrix_iff_det H).mp hprime with hp | h1
    · exact hp
    · exfalso
      rw [isUnimodular_iff, Int.isUnit_iff_natAbs_eq] at hnonuni
      exact hnonuni h1
  have hD : 0 < D := by
    by_contra hD0
    have hD_eq : D = 0 := by omega
    subst hD_eq
    have hdet1 : H.det = 1 := by simp [Matrix.det_eq_one_of_card_eq_zero]
    rw [hdet1, Int.natAbs_one] at hdet_prime
    exact Nat.not_prime_one hdet_prime
  have hprod : (∏ i : Fin D, (H i i).natAbs) = H.det.natAbs := by
    rw [hH.det_eq_prod_diag, Int.natAbs_prod]
  have hlam_ne : H.det.natAbs ≠ 0 := hdet_prime.ne_zero
  have hatmost : ∀ i j : Fin D, i ≠ j → (H i i).natAbs = 1 ∨ (H j j).natAbs = 1 := by
    intro i j hij
    by_contra hboth
    rw [not_or] at hboth
    have hi_pos : 0 < H i i := hH.diag_pos i
    have hj_pos : 0 < H j j := hH.diag_pos j
    have hi2 : 2 ≤ (H i i).natAbs := by omega
    have hj2 : 2 ≤ (H j j).natAbs := by omega
    have hsplit :=
      (Finset.mul_prod_erase Finset.univ (fun m ↦ (H m m).natAbs) (Finset.mem_univ i)).symm
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun m ↦ (H m m).natAbs)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have hfac : H.det.natAbs = (H i i).natAbs * ((H j j).natAbs * q) := by
      rw [← hprod, hsplit, hq]
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero, mul_zero] at hfac; exact hlam_ne hfac
    have hge2 : 2 ≤ (H j j).natAbs * q := by nlinarith
    rcases hdet_prime.eq_one_or_self_of_dvd (H i i).natAbs ⟨(H j j).natAbs * q, hfac⟩ with
      h1 | hself
    · omega
    · nlinarith
  have hex : ∃ m₀ : Fin D, (H m₀ m₀).natAbs ≠ 1 := by
    by_contra hall
    push Not at hall
    have h1 : H.det.natAbs = 1 := by
      rw [← hprod]
      exact Finset.prod_eq_one fun m _ ↦ hall m
    rw [h1] at hdet_prime
    exact Nat.not_prime_one hdet_prime
  obtain ⟨m₀, hm₀⟩ := hex
  have hrest_abs : ∀ m : Fin D, m ≠ m₀ → (H m m).natAbs = 1 :=
    fun m hm ↦ (hatmost m m₀ hm).resolve_right hm₀
  have hrest : ∀ m : Fin D, m ≠ m₀ → H m m = 1 := by
    intro m hm
    have hpos := hH.diag_pos m
    have habs := hrest_abs m hm
    omega
  have hm₀_abs : (H m₀ m₀).natAbs = H.det.natAbs := by
    have hsplit := Finset.mul_prod_erase Finset.univ (fun m ↦ (H m m).natAbs) (Finset.mem_univ m₀)
    have hone : ∏ m ∈ Finset.univ.erase m₀, (H m m).natAbs = 1 :=
      Finset.prod_eq_one fun m hm ↦ hrest_abs m (Finset.ne_of_mem_erase hm)
    rw [hone, mul_one] at hsplit
    rw [← hprod, ← hsplit]
  have hm₀_pos := hH.diag_pos m₀
  have hm₀_gt : 1 < H m₀ m₀ := by
    have h2 : 2 ≤ H.det.natAbs := hdet_prime.two_le
    omega
  refine ⟨m₀, ⟨hm₀_gt, hm₀_abs ▸ hdet_prime, hrest⟩, ?_⟩
  rintro m' ⟨hgt', _, _⟩
  by_contra hne
  have := hrest m' hne
  omega

/-- Proposition 3 (`\label{P7}`, `paper_2c.tex:381-417`): for a prime integer matrix `A` that is
not unimodular, its unique lower-triangular Hermite normal form `H` in `A = H * U` (`U`
unimodular) satisfies:
1. `H` is lower triangular (`H i j = 0` for `i < j`);
2. there is a unique diagonal index `m₀` with `H m₀ m₀ = λ_D > 1` prime and `H m m = 1` for
   all `m ≠ m₀`;
3. for every row `m ≠ m₀`, all entries left of the diagonal are `0` (`H m n = 0` for `n < m`);
4. in row `m₀`, all entries left of the diagonal satisfy `0 ≤ H m₀ n < H m₀ m₀` for `n < m₀`. -/
theorem proposition7_hnf_of_nonunimodular_prime {D : ℕ} {A : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsPrimeMatrix A) (hAu : ¬ IsUnimodular A) :
    IsPrimeLowerHNF (lowerHermiteForm A hA.1) := by
  have hH : (lowerHermiteForm A hA.1).IsLowerHermiteNormalForm :=
    lowerHermiteForm_isLowerHermiteNormalForm A hA.1
  have hass : RightAssociated (lowerHermiteForm A hA.1) A :=
    (lowerHermiteForm_rightAssociated A hA.1).symm
  have hH_prime : IsPrimeMatrix (lowerHermiteForm A hA.1) := hA.of_rightAssociated hass
  have hH_nonuni : ¬ IsUnimodular (lowerHermiteForm A hA.1) := by
    obtain ⟨U, hU, hHAU⟩ := hass
    intro hHu
    apply hAu
    obtain ⟨G, rfl⟩ := (isUnimodular_iff_exists_gl U).mp hU
    have hAeq : A = lowerHermiteForm A hA.1 * (↑G⁻¹ : Matrix (Fin D) (Fin D) ℤ) := by
      calc
        A = (A * (G : Matrix (Fin D) (Fin D) ℤ)) * (↑G⁻¹ : Matrix (Fin D) (Fin D) ℤ) := by
          rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
        _ = lowerHermiteForm A hA.1 * (↑G⁻¹ : Matrix (Fin D) (Fin D) ℤ) := by rw [← hHAU]
    rw [hAeq]
    exact hHu.mul (isUnimodular_gl G⁻¹)
  obtain ⟨m₀, ⟨hgt, hp, hrest⟩, huniq⟩ :=
    exists_unique_diag_gt_one_of_isLowerHNF_prime hH hH_prime hH_nonuni
  refine ⟨hH.isLowerTriangular, ⟨m₀, ⟨hgt, hp, hrest⟩, huniq⟩, fun m' hm' ↦ ?_⟩
  have hm_eq : m' = m₀ := by
    by_contra hne
    have := hrest m' hne
    omega
  rw [hm_eq]
  refine ⟨fun m hm n hnm ↦ ?_, fun n hnm₀ ↦ ⟨hH.nonneg_of_lt hnm₀, hH.lt_diag_of_lt hnm₀⟩⟩
  have h0 := hH.nonneg_of_lt hnm
  have h1 := hH.lt_diag_of_lt hnm
  rw [hrest m hm] at h1
  omega

/-- Worked `4 × 4` example (`paper_2c.tex:424-433`): the matrix
`H = !![1, 0, 0, 0; 0, 1, 0, 0; 2, 0, 3, 0; 0, 0, 0, 1]` equals `primeLowerHNFMatrix 2 3 ![2, 0]`,
is in lower-triangular Hermite normal form, satisfies `IsPrimeLowerHNF`, and is a non-unimodular
prime matrix. -/
theorem example_four_by_four_prime_hnf :
    let m₂ : Fin 4 := ⟨2, by decide⟩
    let H : Matrix (Fin 4) (Fin 4) ℤ :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 2, 0, 3, 0; 0, 0, 0, 1]
    H = primeLowerHNFMatrix m₂ 3 ![2, 0] ∧
      H.IsLowerHermiteNormalForm ∧
      IsPrimeLowerHNF H ∧
      IsPrimeMatrix H ∧
      ¬ IsUnimodular H := by
  let m₂ : Fin 4 := ⟨2, by decide⟩
  have heq : (!![(1 : ℤ), 0, 0, 0; 0, 1, 0, 0; 2, 0, 3, 0; 0, 0, 0, 1]) =
      primeLowerHNFMatrix m₂ 3 ![2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hpl : IsPrimeLowerHNF (primeLowerHNFMatrix m₂ 3 ![2, 0]) :=
    isPrimeLowerHNF_primeLowerHNFMatrix m₂ (by decide) (fun k ↦ by
      fin_cases k <;> decide)
  obtain ⟨hhnf, hprime, hnonuni⟩ := isPrimeMatrix_of_isPrimeLowerHNF hpl
  refine ⟨heq, ?_, ?_, ?_, ?_⟩
  · rw [heq]; exact hhnf
  · rw [heq]; exact hpl
  · rw [heq]; exact hprime
  · rw [heq]; exact hnonuni

/-- Proposition 4 (`\label{P8}`, `paper_2c.tex:442-446`), pairwise form: two prime integer
matrices with different lower-triangular Hermite normal forms (in particular, when they share
the same determinant absolute value) are not right-associated and are left co-prime. -/
theorem proposition8_coprime_of_different_hnf {D : ℕ}
    {M₁ M₂ : Matrix (Fin D) (Fin D) ℤ}
    (hM₁ : IsPrimeMatrix M₁) (hM₂ : IsPrimeMatrix M₂)
    (hhnf : lowerHermiteForm M₁ hM₁.1 ≠ lowerHermiteForm M₂ hM₂.1) :
    ¬ RightAssociated M₁ M₂ ∧ IsLeftCoprime M₁ M₂ := by
  have hdiff : ¬ RightAssociated M₁ M₂ := by
    rwa [← lowerHermiteForm_eq_iff_rightAssociated hM₁.1 hM₂.1]
  exact ⟨hdiff, proposition1_different_prime_matrices_coprime hM₁ hM₂ hdiff⟩

/-- Proposition 4 (`\label{P8}`, `paper_2c.tex:442-446`), family form: any family of prime
integer matrices with pairwise distinct lower-triangular Hermite normal forms (in particular,
those having the same determinant absolute value and distinct Hermite normal forms) is pairwise
non-right-associated and pairwise left co-prime. -/
theorem proposition8_family_pairwise_coprime_of_different_hnf {D L : ℕ}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hprime : ∀ i, IsPrimeMatrix (M i))
    (hhnf : Pairwise fun i j ↦
      lowerHermiteForm (M i) (hprime i).1 ≠ lowerHermiteForm (M j) (hprime j).1) :
    (Pairwise fun i j ↦ ¬ RightAssociated (M i) (M j)) ∧
      (Pairwise fun i j ↦ IsLeftCoprime (M i) (M j)) :=
  ⟨fun i j hij ↦ (proposition8_coprime_of_different_hnf (hprime i) (hprime j) (hhnf hij)).1,
    fun i j hij ↦ (proposition8_coprime_of_different_hnf (hprime i) (hprime j) (hhnf hij)).2⟩

/-- Complete characterization of pairwise left co-prime non-unimodular prime integer matrices
(`paper_2c.tex:79-80, 176-177, 455-468`): a family `M` of non-unimodular prime integer matrices
is pairwise left co-prime if and only if every pair of distinct indices has either different
determinant absolute values or different lower-triangular Hermite normal forms. -/
theorem pairwise_leftCoprime_prime_matrices_iff {D L : ℕ}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hprime : ∀ i, IsPrimeMatrix (M i)) (hnonuni : ∀ i, ¬ IsUnimodular (M i)) :
    (Pairwise fun i j ↦ IsLeftCoprime (M i) (M j)) ↔
      ∀ ⦃i j : Fin L⦄, i ≠ j →
        (M i).det.natAbs ≠ (M j).det.natAbs ∨
          lowerHermiteForm (M i) (hprime i).1 ≠ lowerHermiteForm (M j) (hprime j).1 := by
  refine ⟨fun hcop i j hij ↦ ?_, fun hcond i j hij ↦ ?_⟩
  · by_cases hdet : (M i).det.natAbs = (M j).det.natAbs
    · refine Or.inr fun hhnf ↦ ?_
      have hass : RightAssociated (M i) (M j) :=
        (lowerHermiteForm_eq_iff_rightAssociated (hprime i).1 (hprime j).1).mp hhnf
      obtain ⟨U, _, hMi⟩ := hass
      have hcld : IsCommonLeftDivisor (M j) (M i) (M j) :=
        ⟨⟨(hprime j).1, U, hMi.symm⟩, IsLeftDivisor.refl (hprime j).1⟩
      exact hnonuni j (hcop hij (M j) hcld)
    · exact Or.inl hdet
  · rcases hcond hij with hdet | hhnf
    · have hdiff : ¬ RightAssociated (M i) (M j) := fun hass ↦ hdet hass.natAbs_det_eq
      exact proposition1_different_prime_matrices_coprime (hprime i) (hprime j) hdiff
    · have hdiff : ¬ RightAssociated (M i) (M j) := by
        rwa [← lowerHermiteForm_eq_iff_rightAssociated (hprime i).1 (hprime j).1]
      exact proposition1_different_prime_matrices_coprime (hprime i) (hprime j) hdiff

end PrimeHermiteNormalForm

end Papers.arxiv_2505_00862
