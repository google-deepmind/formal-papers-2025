/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "Nearly tight
   weighted 2-designs in complex projective spaces of every dimension", arXiv:2501.14938v1,
   https://arxiv.org/abs/2501.14938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14938.ZaunerBound

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Entanglement Breaking Rank of the Pandey Channel (`arXiv:2501.14938v1`)

Equivalence between the minimum size `minWeightedTwoDesignSize d` of a weighted `2`-design for
`ℂℙ^{d-1}` and the entanglement breaking rank `entanglementBreakingRank (pandeyChannel d)` of
the symmetric quantum channel `Φ_d(X) = (1 / (d + 1)) • ((Tr X) I + X)`.

## Main declarations

* `isEntanglementBreakingWithRank_pandeyChannel_of_isWeightedTwoDesign`
* `minWeightedTwoDesignSize_le_of_isEntanglementBreakingWithRank_pandeyChannel`
* `entanglementBreakingRank_pandeyChannel_eq_minWeightedTwoDesignSize`

## Source correspondence

* `main.tex` (`arXiv:2501.14938v1`, `main.tex:54, 64`):
  Iverson--King--Mixon equivalence `ebr(Φ_d) = n(d)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14938

open scoped BigOperators ComplexOrder Kronecker Matrix

noncomputable section ChannelRankProof

private lemma rankOneMat_mul_trace {d : ℕ} (y : EuclideanSpace ℂ (Fin d))
    (X : Matrix (Fin d) (Fin d) ℂ) :
    (rankOneMat y * X).trace = star (y : Fin d → ℂ) ⬝ᵥ (X *ᵥ (y : Fin d → ℂ)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneMat_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Any `n`-point weighted `2`-design for `ℂℙ^{d-1}` yields an `n`-term Holevo/separable
decomposition of `pandeyChannel d`. -/
theorem isEntanglementBreakingWithRank_pandeyChannel_of_isWeightedTwoDesign {d n : ℕ}
    {x : Fin n → EuclideanSpace ℂ (Fin d)} {w : Fin n → ℝ}
    (hxw : IsWeightedTwoDesign d n x w) :
    IsEntanglementBreakingWithRank (pandeyChannel d) n := by
  rw [isEntanglementBreakingWithRank_iff]
  have hw : ∀ k : Fin n, 0 ≤ w k :=
    (isWeightedTwoDesignOn_iff.mp (isWeightedTwoDesign_iff.mp hxw)).2.1
  let c : Fin n → ℝ := fun k ↦ 2 * w k / ((d : ℝ) + 1)
  have hc_nonneg : ∀ k : Fin n, 0 ≤ c k := fun k ↦ by
    dsimp only [c]
    have : 0 ≤ w k := hw k
    positivity
  refine ⟨fun k ↦ ((c k : ℝ) : ℂ) • rankOneMat (x k), fun k ↦ rankOneMat (x k),
    fun k ↦ (rankOneMat_posSemidef (x k)).smul (Complex.nonneg_iff.mpr ⟨hc_nonneg k, rfl⟩),
    fun k ↦ rankOneMat_posSemidef (x k), fun X ↦ ?_⟩
  have hd1 : ((d : ℂ) + 1) ≠ 0 :=
    by exact_mod_cast (by positivity : (0 : ℝ) < (d : ℝ) + 1).ne'
  have hterm : ∀ k : Fin n,
      (((c k : ℝ) : ℂ) • rankOneMat (x k) * X).trace • rankOneMat (x k) =
        (2 / ((d : ℂ) + 1)) •
          (((w k : ℂ) * (star (x k : Fin d → ℂ) ⬝ᵥ (X *ᵥ (x k : Fin d → ℂ)))) •
            rankOneMat (x k)) := fun k ↦ by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, rankOneMat_mul_trace, smul_smul]
    congr 1
    dsimp only [c]
    push_cast
    field_simp [hd1]
  calc pandeyChannel d X
      = (1 / ((d : ℂ) + 1)) • (X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) + X) :=
          pandeyChannel_apply d X
    _ = (2 / ((d : ℂ) + 1)) • ((1 / 2 : ℂ) • (X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) + X)) := by
          rw [smul_smul]
          congr 1
          field_simp [hd1]
    _ = (2 / ((d : ℂ) + 1)) •
          ∑ k : Fin n, ((w k : ℂ) * (star (x k : Fin d → ℂ) ⬝ᵥ (X *ᵥ (x k : Fin d → ℂ)))) •
            rankOneMat (x k) := by
          rw [weightedTwoDesign_matrix_identity hxw X]
    _ = ∑ k : Fin n, (2 / ((d : ℂ) + 1)) •
          (((w k : ℂ) * (star (x k : Fin d → ℂ) ⬝ᵥ (X *ᵥ (x k : Fin d → ℂ)))) •
            rankOneMat (x k)) := Finset.smul_sum
    _ = ∑ k : Fin n, (((c k : ℝ) : ℂ) • rankOneMat (x k) * X).trace • rankOneMat (x k) := by
          refine Finset.sum_congr rfl fun k _ ↦ (hterm k).symm

private lemma exists_diag_ne_zero_of_posSemidef_ne_zero {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) (hM_ne : M ≠ 0) :
    ∃ k : Fin d, M k k ≠ 0 := by
  by_contra h
  push Not at h
  apply hM_ne
  ext i k
  have hmv : ∀ a : Fin d, (M *ᵥ Pi.single k (1 : ℂ)) a = M a k := fun a ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hquad : star (Pi.single k (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single k (1 : ℂ)) = 0 := by
    rw [dotProduct, Finset.sum_eq_single k]
    · simp [hmv k, h k]
    · intro j _ hj; simp [hj]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hcol := hM.dotProduct_mulVec_zero_iff.mp hquad
  have hcol_i := congrFun hcol i
  rw [hmv i, Pi.zero_apply] at hcol_i
  exact hcol_i

private lemma psd_rankOne_of_kronecker_sym {d : ℕ} (hd : 1 ≤ d)
    {R S : Matrix (Fin d) (Fin d) ℂ} (hR : R.PosSemidef) (hS : S.PosSemidef)
    (hcomm : ∀ i a j b : Fin d, R i a * S j b = R i b * S j a) :
    ∃ (c : ℝ) (x : EuclideanSpace ℂ (Fin d)),
      0 ≤ c ∧ ‖x‖ = 1 ∧
        ∀ X : Matrix (Fin d) (Fin d) ℂ,
          (R * X).trace • S =
            ((c : ℂ) * (star (x : Fin d → ℂ) ⬝ᵥ (X *ᵥ (x : Fin d → ℂ)))) • rankOneMat x := by
  by_cases hRS : R = 0 ∨ S = 0
  · let e0 : EuclideanSpace ℂ (Fin d) := EuclideanSpace.basisFun (Fin d) ℂ ⟨0, hd⟩
    refine ⟨0, e0, le_rfl, (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.1 ⟨0, hd⟩, fun X ↦ ?_⟩
    rcases hRS with rfl | rfl <;> simp
  · push Not at hRS
    rcases hRS with ⟨hR_ne, hS_ne⟩
    obtain ⟨i₀, hi₀⟩ := exists_diag_ne_zero_of_posSemidef_ne_zero hR hR_ne
    obtain ⟨j₀, hj₀⟩ := exists_diag_ne_zero_of_posSemidef_ne_zero hS hS_ne
    have hR_herm : ∀ a b : Fin d, R a b = star (R b a) := fun a b ↦ by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hR.isHermitian.eq a) b).symm
    have hS_herm : ∀ a b : Fin d, S a b = star (S b a) := fun a b ↦ by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hS.isHermitian.eq a) b).symm
    have hRi₀j₀ : R i₀ j₀ ≠ 0 := by
      intro h0
      have heq := hcomm i₀ i₀ j₀ j₀
      rw [h0, zero_mul] at heq
      exact mul_ne_zero hi₀ hj₀ heq
    have hRj₀i₀ : R j₀ i₀ ≠ 0 := by
      rw [hR_herm j₀ i₀]
      exact star_ne_zero.mpr hRi₀j₀
    have hRj₀j₀ : R j₀ j₀ ≠ 0 := by
      intro h0
      have heq := hcomm j₀ i₀ j₀ j₀
      rw [h0, zero_mul] at heq
      exact mul_ne_zero hRj₀i₀ hj₀ heq
    have hRnn : 0 ≤ R j₀ j₀ := hR.diag_nonneg
    have hSnn : 0 ≤ S j₀ j₀ := hS.diag_nonneg
    obtain ⟨hr0_re, hr0_im⟩ := Complex.nonneg_iff.mp hRnn
    obtain ⟨hs0_re, hs0_im⟩ := Complex.nonneg_iff.mp hSnn
    let r₀ : ℝ := (R j₀ j₀).re
    let s₀ : ℝ := (S j₀ j₀).re
    have hr0_eq : (r₀ : ℂ) = R j₀ j₀ := Complex.ext rfl hr0_im
    have hs0_eq : (s₀ : ℂ) = S j₀ j₀ := Complex.ext rfl hs0_im
    have hr0_pos : 0 < r₀ := by
      refine lt_of_le_of_ne hr0_re fun h ↦ hRj₀j₀ ?_
      rw [← hr0_eq, ← h, Complex.ofReal_zero]
    have hs0_pos : 0 < s₀ := by
      refine lt_of_le_of_ne hs0_re fun h ↦ hj₀ ?_
      rw [← hs0_eq, ← h, Complex.ofReal_zero]
    let r : Fin d → ℂ := fun a ↦ R a j₀
    let y : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 r
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hRj₀j₀
      have h0 : y j₀ = 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℂ (Fin d) ↦ v j₀) hy0
      simpa [y, r] using h0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    let x : EuclideanSpace ℂ (Fin d) := ((‖y‖⁻¹ : ℝ) : ℂ) • y
    have hx_norm : ‖x‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
        inv_mul_cancel₀ hy_pos.ne']
    have hr_mul_y : ∀ a : Fin d, r a = ((‖y‖ : ℝ) : ℂ) * x a := fun a ↦ by
      change y a = ((‖y‖ : ℝ) : ℂ) * (((‖y‖⁻¹ : ℝ) : ℂ) * y a)
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hy_pos.ne', Complex.ofReal_one,
        one_mul]
    have hr0_star : star (r₀ : ℂ) = (r₀ : ℂ) := Complex.conj_ofReal r₀
    have hs0_star : star (s₀ : ℂ) = (s₀ : ℂ) := Complex.conj_ofReal s₀
    have hRS_col : ∀ a : Fin d, S a j₀ * (r₀ : ℂ) = r a * (s₀ : ℂ) := fun a ↦ by
      have heq := congrArg star (hcomm j₀ a j₀ j₀)
      simp only [star_mul', ← hr0_eq, ← hs0_eq, hr0_star, hs0_star] at heq
      rw [← hR_herm a j₀, ← hS_herm a j₀] at heq
      exact (mul_comm _ _).trans heq.symm
    have hR_mat : R = ((‖y‖ ^ 2 / r₀ : ℝ) : ℂ) • rankOneMat x := by
      ext a b
      have h1 := hcomm a b j₀ j₀
      have h2 := hcomm j₀ j₀ j₀ b
      rw [← hs0_eq] at h1 h2
      rw [← hr0_eq] at h2
      have h3 : R a b * (s₀ : ℂ) * (r₀ : ℂ) = R a j₀ * (R j₀ b * (s₀ : ℂ)) := by
        calc R a b * (s₀ : ℂ) * (r₀ : ℂ) = R a j₀ * ((r₀ : ℂ) * S j₀ b) := by rw [h1]; ring
          _ = R a j₀ * (R j₀ b * (s₀ : ℂ)) := by rw [h2]
      have hs0c : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0_pos.ne'
      have hr0c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0_pos.ne'
      have hR_ab : R a b = ((r₀⁻¹ : ℝ) : ℂ) * (r a * star (r b)) := by
        apply mul_right_cancel₀ hs0c
        apply mul_right_cancel₀ hr0c
        rw [h3, hR_herm j₀ b]
        change r a * (star (r b) * (s₀ : ℂ)) =
          ((r₀⁻¹ : ℝ) : ℂ) * (r a * star (r b)) * (s₀ : ℂ) * (r₀ : ℂ)
        push_cast
        field_simp [hr0c]
      rw [hR_ab, Matrix.smul_apply, smul_eq_mul, rankOneMat_apply, hr_mul_y a, hr_mul_y b,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    have hS_mat : S = ((‖y‖ ^ 2 * s₀ / r₀ ^ 2 : ℝ) : ℂ) • rankOneMat x := by
      ext a b
      have h1 := hcomm j₀ j₀ a b
      rw [← hr0_eq] at h1
      have h2 := hRS_col a
      have hr0c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0_pos.ne'
      have h3 : (r₀ : ℂ) ^ 2 * S a b = r a * star (r b) * (s₀ : ℂ) := by
        calc (r₀ : ℂ) ^ 2 * S a b = (r₀ : ℂ) * ((r₀ : ℂ) * S a b) := by ring
          _ = (r₀ : ℂ) * (R j₀ b * S a j₀) := by rw [h1]
          _ = R j₀ b * (S a j₀ * (r₀ : ℂ)) := by ring
          _ = star (r b) * (r a * (s₀ : ℂ)) := by rw [h2, hR_herm j₀ b]
          _ = r a * star (r b) * (s₀ : ℂ) := by ring
      have hS_ab : S a b = ((s₀ / r₀ ^ 2 : ℝ) : ℂ) * (r a * star (r b)) := by
        have hr0sq : (r₀ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hr0c
        apply mul_left_cancel₀ hr0sq
        rw [h3]
        push_cast
        field_simp [hr0c]
      rw [hS_ab, Matrix.smul_apply, smul_eq_mul, rankOneMat_apply, hr_mul_y a, hr_mul_y b,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    let c : ℝ := (‖y‖ ^ 2 / r₀) * (‖y‖ ^ 2 * s₀ / r₀ ^ 2)
    have hc_nonneg : 0 ≤ c := by dsimp only [c]; positivity
    refine ⟨c, x, hc_nonneg, hx_norm, fun X ↦ ?_⟩
    rw [hR_mat, hS_mat, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, rankOneMat_mul_trace,
      smul_smul]
    congr 1
    dsimp only [c]
    push_cast
    ring

/-- Any `n`-term Holevo/separable decomposition of `pandeyChannel d` (`1 ≤ d`) yields an
`n`-point weighted `2`-design for `ℂℙ^{d-1}`, giving `n(d) ≤ n`. -/
theorem minWeightedTwoDesignSize_le_of_isEntanglementBreakingWithRank_pandeyChannel
    {d n : ℕ} (hd : 1 ≤ d) (h : IsEntanglementBreakingWithRank (pandeyChannel d) n) :
    minWeightedTwoDesignSize d ≤ n := by
  rw [isEntanglementBreakingWithRank_iff] at h
  obtain ⟨R, S, hR, hS, hΦ⟩ := h
  have hkron_entry : ∀ a₁ a₂ b₁ b₂ : Fin d,
      (∑ k : Fin n, (R k ⊗ₖ S k) (a₁, b₁) (a₂, b₂)) =
        (1 / ((d : ℂ) + 1)) *
          ((if a₂ = a₁ ∧ b₁ = b₂ then (1 : ℂ) else 0) +
            (if b₁ = a₂ ∧ b₂ = a₁ then (1 : ℂ) else 0)) := by
    intro a₁ a₂ b₁ b₂
    have hX := congrFun (congrFun (hΦ (Matrix.single a₂ a₁ (1 : ℂ))) b₁) b₂
    have htr : ∀ k : Fin n, (R k * Matrix.single a₂ a₁ (1 : ℂ)).trace = R k a₁ a₂ := fun k ↦ by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single a₂]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro ha₂; exact False.elim (ha₂ (Finset.mem_univ a₂))
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [Ne.symm hi]
      · intro ha₁; exact False.elim (ha₁ (Finset.mem_univ a₁))
    have htr_id : (Matrix.single a₂ a₁ (1 : ℂ)).trace = if a₂ = a₁ then (1 : ℂ) else 0 := by
      by_cases h12 : a₂ = a₁
      · subst h12; simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
      · simp [Matrix.trace, Matrix.diag, Matrix.single_apply, h12, Ne.symm h12]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, htr, pandeyChannel_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, htr_id] at hX
    have hkron : (∑ k : Fin n, (R k ⊗ₖ S k) (a₁, b₁) (a₂, b₂)) =
        ∑ k : Fin n, R k a₁ a₂ * S k b₁ b₂ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.kroneckerMap_apply]
    have hif : (if a₂ = a₁ then (1 : ℂ) else 0) * (if b₁ = b₂ then 1 else 0) +
        (if a₂ = b₁ ∧ a₁ = b₂ then (1 : ℂ) else 0) =
        (if a₂ = a₁ ∧ b₁ = b₂ then (1 : ℂ) else 0) +
          (if b₁ = a₂ ∧ b₂ = a₁ then (1 : ℂ) else 0) := by
      have hmul : (if a₂ = a₁ then (1 : ℂ) else 0) * (if b₁ = b₂ then 1 else 0) =
          if a₂ = a₁ ∧ b₁ = b₂ then (1 : ℂ) else 0 := by
        by_cases h1 : a₂ = a₁ <;> by_cases h2 : b₁ = b₂ <;> simp [h1, h2]
      have heq2 : (if a₂ = b₁ ∧ a₁ = b₂ then (1 : ℂ) else 0) =
          if b₁ = a₂ ∧ b₂ = a₁ then (1 : ℂ) else 0 := by
        simp only [eq_comm]
      rw [hmul, heq2]
    rw [hkron, ← hX, hif]
  have hanti : ∀ (k : Fin n) (u v : Fin d → ℂ),
      (R k ⊗ₖ S k) *ᵥ (fun p : Fin d × Fin d ↦ u p.1 * v p.2 - v p.1 * u p.2) = 0 := by
    intro k u v
    let z : Fin d × Fin d → ℂ := fun p ↦ u p.1 * v p.2 - v p.1 * u p.2
    have hsum_zero : (∑ j : Fin n, star z ⬝ᵥ ((R j ⊗ₖ S j) *ᵥ z)) = 0 := by
      have hmul_zero : (∑ j : Fin n, (R j ⊗ₖ S j)) *ᵥ z = 0 := by
        ext ⟨a₁, b₁⟩
        simp only [Matrix.mulVec, Matrix.sum_apply, dotProduct, Pi.zero_apply]
        calc ∑ p : Fin d × Fin d, (∑ j : Fin n, (R j ⊗ₖ S j) (a₁, b₁) p) * z p
            = ∑ a₂ : Fin d, ∑ b₂ : Fin d,
                (∑ j : Fin n, (R j ⊗ₖ S j) (a₁, b₁) (a₂, b₂)) * z (a₂, b₂) :=
              Fintype.sum_prod_type _
          _ = ∑ a₂ : Fin d, ∑ b₂ : Fin d, (1 / ((d : ℂ) + 1)) *
                ((if a₂ = a₁ ∧ b₁ = b₂ then (1 : ℂ) else 0) +
                  (if b₁ = a₂ ∧ b₂ = a₁ then (1 : ℂ) else 0)) * z (a₂, b₂) := by
              refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
              rw [hkron_entry a₁ a₂ b₁ b₂]
          _ = (1 / ((d : ℂ) + 1)) * (z (a₁, b₁) + z (b₁, a₁)) := by
              have hs1 : (∑ a₂ : Fin d, ∑ b₂ : Fin d,
                  (if a₂ = a₁ ∧ b₁ = b₂ then (1 : ℂ) else 0) * z (a₂, b₂)) = z (a₁, b₁) := by
                rw [Finset.sum_eq_single a₁]
                · rw [Finset.sum_eq_single b₁]
                  · simp
                  · intro b₂ _ hb₂; simp [Ne.symm hb₂]
                  · intro hb₁; exact False.elim (hb₁ (Finset.mem_univ b₁))
                · intro a₂ _ ha₂
                  refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
                  simp [ha₂]
                · intro ha₁; exact False.elim (ha₁ (Finset.mem_univ a₁))
              have hs2 : (∑ a₂ : Fin d, ∑ b₂ : Fin d,
                  (if b₁ = a₂ ∧ b₂ = a₁ then (1 : ℂ) else 0) * z (a₂, b₂)) = z (b₁, a₁) := by
                rw [Finset.sum_eq_single b₁]
                · rw [Finset.sum_eq_single a₁]
                  · simp
                  · intro b₂ _ hb₂; simp [hb₂]
                  · intro ha₁; exact False.elim (ha₁ (Finset.mem_univ a₁))
                · intro a₂ _ ha₂
                  refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
                  simp [Ne.symm ha₂]
                · intro hb₁; exact False.elim (hb₁ (Finset.mem_univ b₁))
              simp_rw [mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
                hs1, hs2]
          _ = 0 := by
              simp only [z]
              ring
      have hdot : star z ⬝ᵥ ((∑ j : Fin n, (R j ⊗ₖ S j)) *ᵥ z) = 0 := by
        rw [hmul_zero, dotProduct_zero]
      rw [Matrix.sum_mulVec, dotProduct_sum] at hdot
      exact hdot
    have hre_nonneg : ∀ j : Fin n, 0 ≤ (star z ⬝ᵥ ((R j ⊗ₖ S j) *ᵥ z)).re := fun j ↦
      (Complex.nonneg_iff.mp (((hR j).kronecker (hS j)).dotProduct_mulVec_nonneg z)).1
    have hre_sum : (∑ j : Fin n, (star z ⬝ᵥ ((R j ⊗ₖ S j) *ᵥ z)).re) = 0 := by
      have hre_eq : (∑ j : Fin n, (star z ⬝ᵥ ((R j ⊗ₖ S j) *ᵥ z)).re) =
          (∑ j : Fin n, star z ⬝ᵥ ((R j ⊗ₖ S j) *ᵥ z)).re := by
        simpa only [Complex.reLm_coe] using
          (map_sum Complex.reLm (fun j : Fin n ↦ star z ⬝ᵥ ((R j ⊗ₖ S j) *ᵥ z)) Finset.univ).symm
      rw [hre_eq, hsum_zero, Complex.zero_re]
    have hk_re := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hre_nonneg j).mp hre_sum k
      (Finset.mem_univ k)
    have hk_im := (Complex.nonneg_iff.mp (((hR k).kronecker (hS k)).dotProduct_mulVec_nonneg z)).2
    have hk_zero : star z ⬝ᵥ ((R k ⊗ₖ S k) *ᵥ z) = 0 := Complex.ext hk_re hk_im.symm
    exact ((hR k).kronecker (hS k)).dotProduct_mulVec_zero_iff.mp hk_zero
  have hcomm : ∀ (k : Fin n) (i a j b : Fin d), R k i a * S k j b = R k i b * S k j a := by
    intro k i a j b
    let ea : Fin d → ℂ := Pi.single a 1
    let eb : Fin d → ℂ := Pi.single b 1
    have h0 := congrFun (hanti k ea eb) (i, j)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
    rw [Fintype.sum_prod_type] at h0
    have hval : (∑ a' : Fin d, ∑ b' : Fin d, (R k ⊗ₖ S k) (i, j) (a', b') *
        (ea a' * eb b' - eb a' * ea b')) =
        R k i a * S k j b - R k i b * S k j a := by
      simp_rw [ea, eb, mul_sub, Finset.sum_sub_distrib, Matrix.kroneckerMap_apply, Pi.single_apply]
      have ha1 : (∑ a' : Fin d, ∑ b' : Fin d,
          R k i a' * S k j b' * ((if a' = a then (1 : ℂ) else 0) * if b' = b then 1 else 0)) =
          R k i a * S k j b := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [hb']
          · intro hb; exact False.elim (hb (Finset.mem_univ b))
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun b' _ ↦ ?_
          simp [ha']
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      have ha2 : (∑ a' : Fin d, ∑ b' : Fin d,
          R k i a' * S k j b' * ((if a' = b then (1 : ℂ) else 0) * if b' = a then 1 else 0)) =
          R k i b * S k j a := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro b' _ hb'; simp [hb']
          · intro ha; exact False.elim (ha (Finset.mem_univ a))
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun b' _ ↦ ?_
          simp [ha']
        · intro hb; exact False.elim (hb (Finset.mem_univ b))
      rw [ha1, ha2]
    rw [hval] at h0
    exact sub_eq_zero.mp h0
  choose c x hc_nonneg hx_norm hRS_eq using fun k : Fin n ↦
    psd_rankOne_of_kronecker_sym hd (hR k) (hS k) (hcomm k)
  let w : Fin n → ℝ := fun k ↦ ((d : ℝ) + 1) / 2 * c k
  have hw_nonneg : ∀ k : Fin n, 0 ≤ w k := fun k ↦ by
    have : 0 ≤ c k := hc_nonneg k
    dsimp only [w]
    positivity
  have hdes : IsWeightedTwoDesign d n x w := by
    rw [isWeightedTwoDesign_iff, isWeightedTwoDesignOn_iff_matrix_entries]
    refine ⟨hx_norm, hw_nonneg, fun s s' t t' ↦ ?_⟩
    have hX := congrFun (congrFun (hΦ (Matrix.single t s' (1 : ℂ))) s) t'
    have hmv : ∀ (k : Fin n) (i : Fin d),
        (Matrix.single t s' (1 : ℂ) *ᵥ (x k : Fin d → ℂ)) i =
          if i = t then x k s' else 0 := fun k i ↦ by
      rw [Matrix.mulVec, dotProduct]
      by_cases hit : i = t
      · subst hit
        rw [ite_eq_left rfl, Finset.sum_eq_single s']
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hs'; exact False.elim (hs' (Finset.mem_univ s'))
      · rw [ite_eq_right hit]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [Ne.symm hit]
    have hRHS : ∀ k : Fin n, ((R k * Matrix.single t s' (1 : ℂ)).trace • S k) s t' =
        (c k : ℂ) * (x k s * x k s') * star (x k t * x k t') := fun k ↦ by
      rw [hRS_eq k (Matrix.single t s' (1 : ℂ))]
      simp only [Matrix.smul_apply, smul_eq_mul, rankOneMat_apply, dotProduct, Pi.star_apply, hmv]
      have hsum_t : (∑ i : Fin d, star (x k i) * if i = t then x k s' else 0) =
          star (x k t) * x k s' := by
        rw [Finset.sum_eq_single t]
        · simp
        · intro i _ hi; simp [hi]
        · intro ht; exact False.elim (ht (Finset.mem_univ t))
      rw [hsum_t, star_mul']
      ring
    have htr_id : (Matrix.single t s' (1 : ℂ)).trace = if t = s' then (1 : ℂ) else 0 := by
      by_cases hts' : t = s'
      · subst hts'; simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
      · simp [Matrix.trace, Matrix.diag, Matrix.single_apply, hts', Ne.symm hts']
    simp only [Matrix.sum_apply, hRHS, pandeyChannel_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, smul_eq_mul, htr_id] at hX
    have hscaled := congrArg (fun z : ℂ ↦ (((d : ℂ) + 1) / 2) * z) hX
    have hd1 : ((d : ℂ) + 1) ≠ 0 :=
      by exact_mod_cast (by positivity : (0 : ℝ) < (d : ℝ) + 1).ne'
    have hLHS_eq : (((d : ℂ) + 1) / 2) * ((1 / ((d : ℂ) + 1)) *
        ((if t = s' then (1 : ℂ) else 0) * (if s = t' then 1 else 0) +
          if t = s ∧ s' = t' then 1 else 0)) =
        (1 / 2 : ℂ) *
          ((if s = t ∧ s' = t' then (1 : ℂ) else 0) +
            (if s = t' ∧ s' = t then (1 : ℂ) else 0)) := by
      have hif : ((if t = s' then (1 : ℂ) else 0) * (if s = t' then 1 else 0) +
          if t = s ∧ s' = t' then 1 else 0) =
          ((if s = t ∧ s' = t' then (1 : ℂ) else 0) +
            (if s = t' ∧ s' = t then (1 : ℂ) else 0)) := by
        have heq1 : (if t = s' then (1 : ℂ) else 0) * (if s = t' then 1 else 0) =
            if s = t' ∧ s' = t then 1 else 0 := by
          by_cases h1 : s = t' <;> by_cases h2 : s' = t <;> simp [h1, h2, eq_comm]
        have heq2 : (if t = s ∧ s' = t' then (1 : ℂ) else 0) =
            if s = t ∧ s' = t' then 1 else 0 := by
          by_cases h1 : s = t <;> by_cases h2 : s' = t' <;> simp [h1, h2, eq_comm]
        rw [heq1, heq2, add_comm]
      rw [hif, ← mul_assoc]
      congr 1
      field_simp [hd1]
    have hRHS_eq : (((d : ℂ) + 1) / 2) *
        (∑ k : Fin n, (c k : ℂ) * (x k s * x k s') * star (x k t * x k t')) =
        ∑ k : Fin n, (w k : ℂ) * (x k s * x k s') * star (x k t * x k t') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [w]
      push_cast
      ring
    exact (hRHS_eq.symm.trans hscaled.symm).trans hLHS_eq
  rw [minWeightedTwoDesignSize_def]
  exact Nat.sInf_le ⟨x, w, hdes⟩

/-- For every `1 ≤ d`, the entanglement breaking rank of `pandeyChannel d` equals
`minWeightedTwoDesignSize d` (`ebr(Φ_d) = n(d)`). -/
theorem entanglementBreakingRank_pandeyChannel_eq_minWeightedTwoDesignSize {d : ℕ}
    (hd : 1 ≤ d) :
    entanglementBreakingRank (pandeyChannel d) = minWeightedTwoDesignSize d := by
  have hne : {n : ℕ | IsEntanglementBreakingWithRank (pandeyChannel d) n}.Nonempty := by
    obtain ⟨n, x, w, hxw⟩ := exists_isWeightedTwoDesign_of_pos hd
    exact ⟨n, isEntanglementBreakingWithRank_pandeyChannel_of_isWeightedTwoDesign hxw⟩
  have hle : entanglementBreakingRank (pandeyChannel d) ≤ minWeightedTwoDesignSize d := by
    obtain ⟨x, w, hxw⟩ := exists_isWeightedTwoDesign_minWeightedTwoDesignSize hd
    rw [entanglementBreakingRank_def]
    exact Nat.sInf_le (isEntanglementBreakingWithRank_pandeyChannel_of_isWeightedTwoDesign hxw)
  have hge : minWeightedTwoDesignSize d ≤ entanglementBreakingRank (pandeyChannel d) := by
    have hmem := Nat.sInf_mem hne
    rw [← entanglementBreakingRank_def] at hmem
    exact minWeightedTwoDesignSize_le_of_isEntanglementBreakingWithRank_pandeyChannel hd hmem
  exact le_antisymm hle hge

end ChannelRankProof

end Papers.arxiv_2501_14938
