module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Masoudi, Davod Khojasteh Salkuyeh,
   "Positive semidefinite and positive semidefinite splitting iteration methods for solving
   nonsingular positive semidefinite systems", arXiv:2503.02361,
   https://arxiv.org/abs/2503.02361, DOI: https://doi.org/10.4208/nmtma.OA-2025-0134. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2503_02361.Convergence

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Shift Selection, Splitting Choices, and SPPS Preconditioners

This module formalizes Sections 4–5 and the splitting/preconditioner theory of Section 6 from
Masoudi and Salkuyeh (2026) on top of `Papers/arxiv_2503_02361/Convergence.lean`.

## Main declarations

- `posDef_fromBlocks_diag`, `isAccretive_fromBlocks_diag`, `posDef_diagonal_of_posDef`: block
  diagonal HPD/PSD closure and diagonal extraction from HPD matrices.
- `ppsIterMatrix_self_left`, `spectralRadius_ppsIterMatrix_self_left`, `ppsStep_self_left`,
  `mulVec_ppsStep_self_left`, `ppsHalfStep_self_left`, `mulVec_ppsHalfStep_self_left`,
  `ppsHalfStep_self_right`, `hermitianPart_add_hermitianPart_eq`,
  `posSemidef_hermitianPart_of_isAccretive`, `posDef_hermitianPart_of_isStrictlyAccretive`,
  `posDef_real_smul_one_add_posSemidef`: Section 4 ideal shift $\Sigma = \mathcal{P}_1$ and
  Hermitian-part shift $\frac{1}{2}(\mathcal{H}_1 + \mathcal{H}_2) = \frac{1}{4}(\mathcal{A} +
  \mathcal{A}^*)$ (Eq. (24)).
- `ppsN_real_smul`, `two_mul_alpha_smul_ppsN_real_smul`, `ppsN_real_smul_eq_zero_iff`,
  `phiOptAlpha`, `optAlphaStar`, `isMinOn_phiOptAlpha_optAlphaStar`,
  `phiOptAlpha_optAlphaStar_lt_of_ne`, `optAlphaStar_pos`, `optAlphaStar_real_smul_left`,
  `optAlphaStar_smul_eq_invariant`, `optAlphaStar_smul_eq_normalized`: scalar-shift remainder
  equation Eq. (25), optimal parameter Eq. (26), and scaling invariance.
- `choice_i_isPPSplitting`, `choice_i_spectralRadius_lt_one`, `choice_ii_isPPSplitting`,
  `choice_ii_ghss_isPPSplitting`, `choice_ii_ghss_spectralRadius_lt_one`,
  `choice_iii_isPPSplitting`, `choice_iii_I_smul_isPPSplitting`,
  `exists_choice_iii_strictly_reduces_spectralRadius_fin_two`: Section 5 splitting choices
  (i)–(ii) and strict spectral-radius reduction under skew-Hermitian transfer.
- `strictLowerPart`, `strictUpperPart`, `blockDiagPart`, `blockStrictLowerPart`,
  `blockStrictUpperPart`, `split1P1`, `split1P2`, `split2P1`, `split2P2`, `split3P1`, `split3P2`,
  `isPPSplitting_split1`, `isPPSplitting_split2`, `isPPSplitting_split3`,
  `spectralRadius_ppsIterMatrix_split1_lt_one`, `spectralRadius_ppsIterMatrix_split2_lt_one`,
  `spectralRadius_ppsIterMatrix_split3_lt_one`, `btss_reduces_to_pss_hss_of_skew_offDiag`:
  Section 6 `Split1`–`Split3` splittings and BTSS/PSS/HSS reductions.
- `spps1P1`, `spps1P2`, `spps2P1`, `spps2P2`, `blockScalarHpdSigma`, `spps1Schur`, `spps2Schur`,
  `spps1Precond`, `spps2Precond`, `posDef_blockScalarHpdSigma`, `isPPSplitting_spps1`,
  `isPPSplitting_spps2`, `isUnit_spps1Schur`, `isUnit_spps2Schur`, `inv_spps1Precond_eq`,
  `inv_spps2Precond_eq`, `algPPS1Solve`, `algPPS2Solve`, `algPPS1Solve_eq_inv_spps1Precond_mulVec`,
  `algPPS2Solve_eq_inv_spps2Precond_mulVec`, `approxHermitianShift`,
  `posDef_approxHermitianShift`, `posDef_spps1_approxSigma`, `posDef_diagPartialApproxSigma`,
  `posDef_spps1_diagApproxSigma`, `posDef_spps2_diagApproxSigma`: `SPPS1`/`SPPS2` four-factor
  Schur inverses, Algorithms 6.1–6.2, and approximate Hermitian shifts.

## Source correspondence

- `NMTA0134.tex` (`arXiv:2503.02361v2`):
  - Section 4, Equations (24)–(26): `IdealAndHermitianShift`, `ShiftMatrixSelection`.
  - Section 5, items (i)–(ii) and skew-shift reduction: `SplittingChoices`.
  - Section 6, Equation (28), splittings (1)–(4), `SPPS1`/`SPPS2`, Algorithms 6.1–6.2, and
    approximate shifts `\Sigma`: `TriangularAndBlockSplittings`, `SPPSFactorizationsAndAlgorithms`.
-/

public section

noncomputable section

open Filter
open scoped ComplexOrder ENNReal MatrixOrder InnerProductSpace Matrix

namespace Papers.arxiv_2503_02361

section CoreAndConvergenceBridge

private lemma inv_smul_matrix {c : ℂ} (hc : c ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv M hM]
  · have hdet : ¬ IsUnit (c • M).det := by
      rw [Matrix.det_smul]; exact fun hu ↦ hM (IsUnit.mul_iff.mp hu).2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      smul_zero]

private lemma real_smul_posDef {r : ℝ} (hr : 0 < r) {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.PosDef) : ((r : ℂ) • A).PosDef := by
  simpa [RCLike.real_smul_eq_coe_smul] using hA.smul hr

private lemma real_smul_posSemidef {r : ℝ} (hr : 0 ≤ r) {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : ((r : ℂ) • A).PosSemidef := by
  simpa [RCLike.real_smul_eq_coe_smul] using hA.smul hr

private lemma fromBlocks_diag_quad {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (D : Matrix κ κ ℂ) (v : ι ⊕ κ → ℂ) :
    star v ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ v =
      star (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) + star (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
  conv_lhs => rw [show v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) by ext x; cases x <;> rfl]
  simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]

/-- Block diagonal matrix formed from two HPD matrices is HPD. -/
theorem posDef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ] {A : Matrix ι ι ℂ}
    {D : Matrix κ κ ℂ} (hA : A.PosDef) (hD : D.PosDef) : (Matrix.fromBlocks A 0 0 D).PosDef := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
    ext (i | i) (j | j)
    · exact hA.isHermitian.apply i j
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply]
    · exact hD.isHermitian.apply i j) fun v hv ↦ ?_
  rw [fromBlocks_diag_quad]
  by_cases hl : v ∘ Sum.inl = 0
  · have hr : v ∘ Sum.inr ≠ 0 :=
      fun h0 ↦ hv (by ext (i | j) <;> [exact congrFun hl i; exact congrFun h0 j])
    rw [hl, Matrix.mulVec_zero, dotProduct_zero, zero_add]; exact hD.dotProduct_mulVec_pos hr
  · by_cases hr : v ∘ Sum.inr = 0
    · rw [hr, Matrix.mulVec_zero, dotProduct_zero, add_zero]; exact hA.dotProduct_mulVec_pos hl
    · exact add_pos (hA.dotProduct_mulVec_pos hl) (hD.dotProduct_mulVec_pos hr)

/-- Block diagonal matrix formed from two accretive (PSD) matrices is accretive. -/
theorem isAccretive_fromBlocks_diag {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℂ} {D : Matrix κ κ ℂ} (hA : A.IsAccretive)
    (hD : D.IsAccretive) : (Matrix.fromBlocks A 0 0 D).IsAccretive := by
  rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose] at hA hD ⊢
  rw [show Matrix.fromBlocks A 0 0 D + (Matrix.fromBlocks A 0 0 D)ᴴ =
      Matrix.fromBlocks (A + Aᴴ) 0 0 (D + Dᴴ) by
    ext (i | i) (j | j) <;> simp [Matrix.conjTranspose_apply]]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext (i | i) (j | j) <;> simp [Matrix.conjTranspose_apply, add_comm]) fun v ↦ ?_
  rw [fromBlocks_diag_quad]; exact add_nonneg (hA.dotProduct_mulVec_nonneg _)
    (hD.dotProduct_mulVec_nonneg _)

/-- The diagonal matrix extracted from an HPD matrix `M` is HPD. -/
theorem posDef_diagonal_of_posDef {ι : Type*} [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.PosDef) : (Matrix.diagonal M.diag).PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ hM.diag_pos

private lemma spectralRadius_ppsIterMatrix_lt_one_of_ker_hermitianPart {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A P₁ P₂ Sigma : Matrix ι ι ℂ} (hsplit : IsPPSplitting A P₁ P₂)
    (hA : A.IsStrictlyAccretive) (hSigma : Sigma.PosDef)
    (hker : ∀ v : ι → ℂ, (P₁ + P₁ᴴ) *ᵥ v = 0 → P₁ *ᵥ v = 0) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 := by
  rw [spectralRadius_ppsIterMatrix_swap hSigma hsplit.isAccretive_left hsplit.isAccretive_right]
  exact spectralRadius_lt_one_of_ker_hermitianPart_subset_ker
    (isPPSplitting_iff.mpr ⟨hsplit.eq_add.trans (add_comm _ _),
      hsplit.isAccretive_right, hsplit.isAccretive_left⟩)
    hSigma hA fun v _ hv ↦ hker v hv

end CoreAndConvergenceBridge

section IdealAndHermitianShift

variable {ι : Type*}

/-- Ideal shift `Sigma = P₁` collapses `ppsIterMatrix P₁ P₁ P₂` to `0`. -/
theorem ppsIterMatrix_self_left [Fintype ι] [DecidableEq ι] (P₁ P₂ : Matrix ι ι ℂ) :
    ppsIterMatrix P₁ P₁ P₂ = 0 := by simp [ppsIterMatrix_def]

/-- With ideal shift `Sigma = P₁`, the spectral radius of `ppsIterMatrix` is `0`. -/
theorem spectralRadius_ppsIterMatrix_self_left [Fintype ι] [DecidableEq ι] (P₁ P₂ : Matrix ι ι ℂ) :
    spectralRadius ℂ (ppsIterMatrix P₁ P₁ P₂) = 0 := by rw [ppsIterMatrix_self_left]; simp

/-- Ideal shift `Sigma = P₁` gives `ppsStep P₁ P₁ P₂ b u = (P₁ + P₂)⁻¹ *ᵥ b`. -/
theorem ppsStep_self_left [Fintype ι] [DecidableEq ι] (P₁ P₂ : Matrix ι ι ℂ) (b u : ι → ℂ) :
    ppsStep P₁ P₁ P₂ b u = (P₁ + P₂)⁻¹ *ᵥ b := by simp [ppsStep_def]

/-- Under ideal shift `Sigma = P₁`, the second step solves `A *ᵥ u^{k+1} = b` directly. -/
theorem mulVec_ppsStep_self_left [Fintype ι] [DecidableEq ι] {A P₁ P₂ : Matrix ι ι ℂ}
    (hA_eq : A = P₁ + P₂) (hA : IsUnit A) (b u : ι → ℂ) :
    A *ᵥ ppsStep P₁ P₁ P₂ b u = b ∧ ppsStep P₁ P₁ P₂ b u = A⁻¹ *ᵥ b := by
  rw [ppsStep_self_left, ← hA_eq]
  exact ⟨by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
    (A.isUnit_iff_isUnit_det.mp hA), Matrix.one_mulVec], rfl⟩

/-- Ideal shift `Sigma = P₁` gives
`ppsHalfStep P₁ P₁ P₂ b u = ((2 : ℂ) • P₁)⁻¹ *ᵥ ((P₁ - P₂) *ᵥ u + b)`. -/
theorem ppsHalfStep_self_left [Fintype ι] [DecidableEq ι] (P₁ P₂ : Matrix ι ι ℂ) (b u : ι → ℂ) :
    ppsHalfStep P₁ P₁ P₂ b u = ((2 : ℂ) • P₁)⁻¹ *ᵥ ((P₁ - P₂) *ᵥ u + b) := by
  simp [ppsHalfStep_def, two_smul]

/-- Under ideal shift `Sigma = P₁` with `IsUnit P₁`, the half-step satisfies
`((2 : ℂ) • P₁) *ᵥ ppsHalfStep P₁ P₁ P₂ b u = (P₁ - P₂) *ᵥ u + b`, and for `A = P₁ + P₂`
it fixes `u` iff `A *ᵥ u = b`. -/
theorem mulVec_ppsHalfStep_self_left [Fintype ι] [DecidableEq ι] {A P₁ P₂ : Matrix ι ι ℂ}
    (hA_eq : A = P₁ + P₂) (hP₁ : IsUnit P₁) (b u : ι → ℂ) :
    ((2 : ℂ) • P₁) *ᵥ ppsHalfStep P₁ P₁ P₂ b u = (P₁ - P₂) *ᵥ u + b ∧
      (ppsHalfStep P₁ P₁ P₂ b u = u ↔ A *ᵥ u = b) := by
  have h2P₁ : IsUnit ((2 : ℂ) • P₁) := by
    rw [Algebra.smul_def]
    exact ((Units.mk0 (2 : ℂ) two_ne_zero).isUnit.map (algebraMap ℂ (Matrix ι ι ℂ))).mul hP₁
  have hdet : IsUnit ((2 : ℂ) • P₁).det := ((2 : ℂ) • P₁).isUnit_iff_isUnit_det.mp h2P₁
  have hmul : ((2 : ℂ) • P₁) *ᵥ ppsHalfStep P₁ P₁ P₂ b u = (P₁ - P₂) *ᵥ u + b := by
    rw [ppsHalfStep_self_left, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv ((2 : ℂ) • P₁) hdet, Matrix.one_mulVec]
  refine ⟨hmul, ?_⟩
  constructor
  · intro hfix
    have h1 := congrArg (((2 : ℂ) • P₁) *ᵥ ·) hfix
    rw [hmul, two_smul, Matrix.add_mulVec, Matrix.sub_mulVec] at h1
    have h2 : (P₁ + P₂) *ᵥ u = b := by
      rw [Matrix.add_mulVec]
      ext i
      simp only [Pi.add_apply]
      have hi := congrFun h1 i
      dsimp at hi
      linear_combination -hi
    rwa [hA_eq]
  · intro hAu
    apply Matrix.mulVec_injective_of_isUnit h2P₁
    rw [hmul, two_smul, Matrix.add_mulVec, Matrix.sub_mulVec, ← hAu, hA_eq, Matrix.add_mulVec]
    abel

/-- Ideal shift `Sigma = P₂` gives `ppsHalfStep P₂ P₁ P₂ b u = (P₁ + P₂)⁻¹ *ᵥ b`. -/
theorem ppsHalfStep_self_right [Fintype ι] [DecidableEq ι] (P₁ P₂ : Matrix ι ι ℂ) (b u : ι → ℂ) :
    ppsHalfStep P₂ P₁ P₂ b u = (P₁ + P₂)⁻¹ *ᵥ b := by simp [ppsHalfStep_def, add_comm]

/-- Average of Hermitian parts (Eq. (24)):
`(1 / 2) • (H₁ + H₂) = (1 / 4) • (A + Aᴴ)` when `A = P₁ + P₂`. -/
theorem hermitianPart_add_hermitianPart_eq {A P₁ P₂ : Matrix ι ι ℂ} (hA : A = P₁ + P₂) :
    let H₁ : Matrix ι ι ℂ := (1 / 2 : ℂ) • (P₁ + P₁ᴴ)
    let H₂ : Matrix ι ι ℂ := (1 / 2 : ℂ) • (P₂ + P₂ᴴ)
    (1 / 2 : ℂ) • (H₁ + H₂) = (1 / 4 : ℂ) • (A + Aᴴ) := by ext i j; simp [hA]; ring

/-- Hermitian part `(1 / 2) • (P + Pᴴ)` of an accretive matrix is HPSD. -/
theorem posSemidef_hermitianPart_of_isAccretive [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : P.IsAccretive) : ((1 / 2 : ℂ) • (P + Pᴴ)).PosSemidef := by
  rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose] at hP
  simpa [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num] using
    real_smul_posSemidef (r := 1 / 2) (by norm_num) hP

/-- Hermitian part `(1 / 2) • (P + Pᴴ)` of a strictly accretive matrix is HPD. -/
theorem posDef_hermitianPart_of_isStrictlyAccretive [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsStrictlyAccretive) : ((1 / 2 : ℂ) • (P + Pᴴ)).PosDef := by
  rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose] at hP
  simpa [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num] using
    real_smul_posDef (r := 1 / 2) (by norm_num) hP

/-- Regularized Hermitian shift `ε • 1 + H` is HPD for `0 < ε` and HPSD `H`. -/
theorem posDef_real_smul_one_add_posSemidef [DecidableEq ι] {ε : ℝ} (hε : 0 < ε)
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) : ((ε : ℂ) • (1 : Matrix ι ι ℂ) + H).PosDef :=
  (real_smul_posDef hε (Matrix.PosDef.one (n := ι) (R := ℂ))).add_posSemidef hH

end IdealAndHermitianShift

section ShiftMatrixSelection

open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι]

/-- Splitting remainder for scaled shift `Sigma = (α : ℂ) • Q` (`α ≠ 0`, `IsUnit Q`). -/
theorem ppsN_real_smul [DecidableEq ι] {α : ℝ} (hα : α ≠ 0) {Q : Matrix ι ι ℂ} (hQ : IsUnit Q)
    {A P₁ P₂ : Matrix ι ι ℂ} (hA : A = P₁ + P₂) :
    ppsN ((α : ℂ) • Q) P₁ P₂ =
      ((α / 2 : ℝ) : ℂ) • Q - (1 / 2 : ℂ) • A + ((1 / (2 * α) : ℝ) : ℂ) • (P₁ * Q⁻¹ * P₂) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hdetQ := Q.isUnit_iff_isUnit_det.mp hQ
  simp only [ppsN_def, inv_smul_matrix hαc, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hdetQ, Matrix.one_mul,
    Matrix.nonsing_inv_mul Q hdetQ, Matrix.mul_one, hA]
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  push_cast; field_simp; ring

/-- Cleared remainder identity `2α • ppsN (α • Q) P₁ P₂ = α² Q + P₁ Q⁻¹ P₂ - α A`. -/
theorem two_mul_alpha_smul_ppsN_real_smul [DecidableEq ι] {α : ℝ} (hα : α ≠ 0)
    {Q : Matrix ι ι ℂ} (hQ : IsUnit Q) {A P₁ P₂ : Matrix ι ι ℂ} (hA : A = P₁ + P₂) :
    ((2 * α : ℝ) : ℂ) • ppsN ((α : ℂ) • Q) P₁ P₂ =
      ((α ^ 2 : ℝ) : ℂ) • Q + P₁ * Q⁻¹ * P₂ - (α : ℂ) • A := by
  rw [ppsN_real_smul hα hQ hA]
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  push_cast; field_simp; ring

/-- Equivalence (Eq. (25)): `ppsN (α • Q) P₁ P₂ = 0` iff
`α² Q + P₁ Q⁻¹ P₂ = α A` (`α ≠ 0`, `IsUnit Q`). -/
theorem ppsN_real_smul_eq_zero_iff [DecidableEq ι] {α : ℝ} (hα : α ≠ 0) {Q : Matrix ι ι ℂ}
    (hQ : IsUnit Q) {A P₁ P₂ : Matrix ι ι ℂ} (hA : A = P₁ + P₂) :
    ppsN ((α : ℂ) • Q) P₁ P₂ = 0 ↔ ((α ^ 2 : ℝ) : ℂ) • Q + P₁ * Q⁻¹ * P₂ = (α : ℂ) • A := by
  have h2α : ((2 * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hα)
  rw [← smul_eq_zero_iff_right h2α, two_mul_alpha_smul_ppsN_real_smul hα hQ hA, sub_eq_zero]

/-- Frobenius-norm scalar objective `φ(α) := α² ‖Q‖_F + ‖P₁ Q⁻¹ P₂‖_F - α ‖A‖_F`. -/
def phiOptAlpha [DecidableEq ι] (Q P₁ P₂ A : Matrix ι ι ℂ) (α : ℝ) : ℝ :=
  α ^ 2 * ‖Q‖ + ‖P₁ * Q⁻¹ * P₂‖ - α * ‖A‖

/-- Definitional formula for `phiOptAlpha`. -/
theorem phiOptAlpha_def [DecidableEq ι] (Q P₁ P₂ A : Matrix ι ι ℂ) (α : ℝ) :
    phiOptAlpha Q P₁ P₂ A α = α ^ 2 * ‖Q‖ + ‖P₁ * Q⁻¹ * P₂‖ - α * ‖A‖ := by rfl

/-- Optimal shift scalar (Eq. (26)): `α_* := ‖A‖_F / (2 ‖Q‖_F)`. -/
def optAlphaStar (Q A : Matrix ι ι ℂ) : ℝ := ‖A‖ / (2 * ‖Q‖)

/-- Definitional formula for `optAlphaStar`. -/
theorem optAlphaStar_def (Q A : Matrix ι ι ℂ) : optAlphaStar Q A = ‖A‖ / (2 * ‖Q‖) := by rfl

/-- Completing-the-square identity `φ(α) = φ(α_*) + ‖Q‖_F (α - α_*)²` (`Q ≠ 0`). -/
theorem phiOptAlpha_eq_min_add_sq [DecidableEq ι] {Q : Matrix ι ι ℂ} (hQ : Q ≠ 0)
    (P₁ P₂ A : Matrix ι ι ℂ) (α : ℝ) : phiOptAlpha Q P₁ P₂ A α =
      phiOptAlpha Q P₁ P₂ A (optAlphaStar Q A) + ‖Q‖ * (α - optAlphaStar Q A) ^ 2 := by
  have hQnorm : ‖Q‖ ≠ 0 := norm_ne_zero_iff.mpr hQ
  simp only [phiOptAlpha_def, optAlphaStar_def]; field_simp; ring

/-- Global optimality of `optAlphaStar Q A` for `phiOptAlpha Q P₁ P₂ A` when `Q ≠ 0`. -/
theorem isMinOn_phiOptAlpha_optAlphaStar [DecidableEq ι] {Q : Matrix ι ι ℂ} (hQ : Q ≠ 0)
    (P₁ P₂ A : Matrix ι ι ℂ) : IsMinOn (phiOptAlpha Q P₁ P₂ A) Set.univ (optAlphaStar Q A) := by
  intro α _; change phiOptAlpha Q P₁ P₂ A (optAlphaStar Q A) ≤ phiOptAlpha Q P₁ P₂ A α
  rw [phiOptAlpha_eq_min_add_sq hQ P₁ P₂ A α]
  exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg Q) (sq_nonneg _))

/-- Strict minimality of `optAlphaStar Q A` away from `optAlphaStar Q A` when `Q ≠ 0`. -/
theorem phiOptAlpha_optAlphaStar_lt_of_ne [DecidableEq ι] {Q : Matrix ι ι ℂ} (hQ : Q ≠ 0)
    (P₁ P₂ A : Matrix ι ι ℂ) {α : ℝ} (hα : α ≠ optAlphaStar Q A) :
    phiOptAlpha Q P₁ P₂ A (optAlphaStar Q A) < phiOptAlpha Q P₁ P₂ A α := by
  rw [phiOptAlpha_eq_min_add_sq hQ P₁ P₂ A α]
  exact lt_add_of_pos_right _ (mul_pos (norm_pos_iff.mpr hQ)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hα)))

/-- Positivity `0 < optAlphaStar Q A` when `Q ≠ 0` and `A ≠ 0`. -/
theorem optAlphaStar_pos {Q A : Matrix ι ι ℂ} (hQ : Q ≠ 0) (hA : A ≠ 0) :
    0 < optAlphaStar Q A :=
  div_pos (norm_pos_iff.mpr hA) (mul_pos two_pos (norm_pos_iff.mpr hQ))

/-- Scaling law `optAlphaStar (k • Q) A = k⁻¹ * optAlphaStar Q A` for `0 < k`. -/
theorem optAlphaStar_real_smul_left {k : ℝ} (hk : 0 < k) (Q A : Matrix ι ι ℂ) :
    optAlphaStar ((k : ℂ) • Q) A = k⁻¹ * optAlphaStar Q A := by
  rw [optAlphaStar_def, optAlphaStar_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hk.le]; field_simp

/-- Invariance of `Σ = α_* • Q` under positive scaling `Q ↦ k • Q` (`0 < k`). -/
theorem optAlphaStar_smul_eq_invariant {k : ℝ} (hk : 0 < k) (Q A : Matrix ι ι ℂ) :
    (optAlphaStar ((k : ℂ) • Q) A : ℂ) • ((k : ℂ) • Q) = (optAlphaStar Q A : ℂ) • Q := by
  rw [optAlphaStar_real_smul_left hk Q A, smul_smul, ← Complex.ofReal_mul]
  exact congrArg (fun r : ℝ ↦ (r : ℂ) • Q) (by field_simp)

/-- Normalized identity `(‖A‖_F / 2) • (‖Q‖_F⁻¹ • Q) = optAlphaStar Q A • Q`. -/
theorem optAlphaStar_smul_eq_normalized (Q A : Matrix ι ι ℂ) :
    ((‖A‖ / 2 : ℝ) : ℂ) • ((‖Q‖⁻¹ : ℂ) • Q) = (optAlphaStar Q A : ℂ) • Q := by
  rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, optAlphaStar_def]
  exact congrArg (fun r : ℝ ↦ (r : ℂ) • Q) (by ring)

end ShiftMatrixSelection

section SplittingChoices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eq_zero_of_add_conjTranspose_mulVec {X : Matrix ι ι ℂ} (hX : X.IsStrictlyAccretive)
    {v : ι → ℂ} (hv : (X + Xᴴ) *ᵥ v = 0) : v = 0 := by
  by_contra hne
  have hpos :=
    (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hX).dotProduct_mulVec_pos hne
  rw [hv, dotProduct_zero] at hpos; exact lt_irrefl _ hpos

omit [Fintype ι] [DecidableEq ι] in
private lemma isSkewHermitian_add_of_eq_neg_conjTranspose {L U : Matrix ι ι ℂ} (hLU : L = -Uᴴ) :
    (L + U)ᴴ = -(L + U) := by
  rw [Matrix.conjTranspose_add, hLU, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose]
  abel

/-- Choice (i) PP splitting: when `A = L + D + U` with `L = -Uᴴ` and `D = D₁ + D₂` into accretive
summands, `(D₁, L + D₂ + U)` is a PP splitting of `A`. -/
theorem choice_i_isPPSplitting {A L D U D₁ D₂ : Matrix ι ι ℂ} (hA_eq : A = L + D + U)
    (hLU : L = -Uᴴ) (hD_eq : D = D₁ + D₂) (hD₁ : D₁.IsAccretive) (hD₂ : D₂.IsAccretive) :
    IsPPSplitting A D₁ (L + D₂ + U) := by
  refine isPPSplitting_iff.mpr ⟨by rw [hA_eq, hD_eq]; abel, hD₁, ?_⟩
  rw [show L + D₂ + U = D₂ + (L + U) by abel]
  exact isAccretive_add hD₂
    (isAccretive_of_skewHermitian (isSkewHermitian_add_of_eq_neg_conjTranspose hLU))

/-- Choice (i) convergence: when `A = L + D + U` with `L = -Uᴴ`, `D` PD, `D = D₁ + D₂` accretive,
and `nul(D₁) ∪ nul(D₂ + D₂ᴴ) = ℂⁿ`, `A` is PD and `ρ(Γ_PPS) < 1` for every HPD `Sigma`. -/
theorem choice_i_spectralRadius_lt_one {A L D U D₁ D₂ Sigma : Matrix ι ι ℂ}
    (hA_eq : A = L + D + U) (hLU : L = -Uᴴ) (hD : D.IsStrictlyAccretive) (hD_eq : D = D₁ + D₂)
    (hD₁ : D₁.IsAccretive) (hD₂ : D₂.IsAccretive)
    (hker : ∀ x : ι → ℂ, D₁ *ᵥ x = 0 ∨ (D₂ + D₂ᴴ) *ᵥ x = 0) (hSigma : Sigma.PosDef) :
    A.IsStrictlyAccretive ∧ spectralRadius ℂ (ppsIterMatrix Sigma D₁ (L + D₂ + U)) < 1 := by
  have hA_sum : A + Aᴴ = D + Dᴴ := by
    rw [hA_eq, show L + D + U = D + (L + U) by abel, Matrix.conjTranspose_add,
      isSkewHermitian_add_of_eq_neg_conjTranspose hLU]; abel
  have hA_str : A.IsStrictlyAccretive := by
    rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, hA_sum]
    exact Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hD
  refine ⟨hA_str, spectralRadius_ppsIterMatrix_lt_one_of_ker_hermitianPart
    (choice_i_isPPSplitting hA_eq hLU hD_eq hD₁ hD₂) hA_str hSigma fun v hv ↦ ?_⟩
  rcases hker v with h1 | h2
  · exact h1
  · have hv0 := eq_zero_of_add_conjTranspose_mulVec hA_str (by
      rw [hA_sum, hD_eq, Matrix.conjTranspose_add,
        show D₁ + D₂ + (D₁ᴴ + D₂ᴴ) = (D₁ + D₁ᴴ) + (D₂ + D₂ᴴ) by abel,
        Matrix.add_mulVec, hv, h2, add_zero])
    simp [hv0]

/-- Choice (ii) reassociation: if `(P₁', P₂')` is a PP splitting of `A` and `P₁' = P₃ + P₄` into
accretive summands, then `(P₃, P₂' + P₄)` is a PP splitting of `A`. -/
theorem choice_ii_isPPSplitting {A P₁' P₂' P₃ P₄ : Matrix ι ι ℂ}
    (hsplit : IsPPSplitting A P₁' P₂') (hP₁' : P₁' = P₃ + P₄) (hP₃ : P₃.IsAccretive)
    (hP₄ : P₄.IsAccretive) : IsPPSplitting A P₃ (P₂' + P₄) :=
  isPPSplitting_iff.mpr
    ⟨by rw [hsplit.eq_add, hP₁']; abel, hP₃, isAccretive_add hsplit.isAccretive_right hP₄⟩

/-- Generalized HSS specialization of choice (ii): when `(1 / 2) • (A + Aᴴ) = G + K` with `G, K`
accretive, `(G, K + (1 / 2) • (A - Aᴴ))` is a PP splitting of `A`. -/
theorem choice_ii_ghss_isPPSplitting {A G K : Matrix ι ι ℂ}
    (hH : (1 / 2 : ℂ) • (A + Aᴴ) = G + K) (hG : G.IsAccretive) (hK : K.IsAccretive) :
    IsPPSplitting A G (K + (1 / 2 : ℂ) • (A - Aᴴ)) := by
  have hS : ((1 / 2 : ℂ) • (A - Aᴴ))ᴴ = -((1 / 2 : ℂ) • (A - Aᴴ)) := by ext i j; simp; ring
  refine isPPSplitting_iff.mpr ⟨?_, hG, isAccretive_add hK (isAccretive_of_skewHermitian hS)⟩
  calc A = (1 / 2 : ℂ) • (A + Aᴴ) + (1 / 2 : ℂ) • (A - Aᴴ) := by ext i j; simp; ring
    _ = G + (K + (1 / 2 : ℂ) • (A - Aᴴ)) := by rw [hH, add_assoc]

/-- Convergence of the generalized HSS splitting in choice (ii): when `A` is PD,
`(1 / 2) • (A + Aᴴ) = G + K` with `G, K` accretive, and either `G` is HPSD, `K` is skew-Hermitian,
`G` is PD, or `K` is PD, `ρ(Γ_PPS) < 1` for every HPD `Sigma`. -/
theorem choice_ii_ghss_spectralRadius_lt_one {A G K Sigma : Matrix ι ι ℂ}
    (hA : A.IsStrictlyAccretive) (hH : (1 / 2 : ℂ) • (A + Aᴴ) = G + K) (hG : G.IsAccretive)
    (hK : K.IsAccretive)
    (hcond : G.PosSemidef ∨ Kᴴ = -K ∨ G.IsStrictlyAccretive ∨ K.IsStrictlyAccretive)
    (hSigma : Sigma.PosDef) :
    spectralRadius ℂ (ppsIterMatrix Sigma G (K + (1 / 2 : ℂ) • (A - Aᴴ))) < 1 := by
  let S := (1 / 2 : ℂ) • (A - Aᴴ)
  have hS : Sᴴ = -S := by ext i j; simp [S]; ring
  have hsplit := choice_ii_ghss_isPPSplitting hH hG hK
  rcases hcond with hG_psd | hK_skew | hG_pd | hK_pd
  · refine spectralRadius_ppsIterMatrix_lt_one_of_ker_hermitianPart hsplit hA hSigma fun v hv ↦ ?_
    rw [hG_psd.isHermitian.eq, ← two_smul ℂ G, Matrix.smul_mulVec] at hv
    exact (smul_eq_zero.mp hv).resolve_left (by norm_num)
  · refine spectralRadius_ppsIterMatrix_lt_one_of_ker_hermitianPart hsplit hA hSigma fun v hv ↦ ?_
    have hA_eq : A + Aᴴ = G + Gᴴ := by
      rw [hsplit.eq_add, Matrix.conjTranspose_add,
        show G + (K + S) + (Gᴴ + (K + S)ᴴ) = (G + Gᴴ) + ((K + S) + (K + S)ᴴ) by abel,
        Matrix.conjTranspose_add, hK_skew, hS]; abel
    simp [eq_zero_of_add_conjTranspose_mulVec hA (by rwa [hA_eq])]
  · refine spectralRadius_ppsIterMatrix_lt_one_of_ker_hermitianPart hsplit hA hSigma fun v hv ↦ ?_
    simp [eq_zero_of_add_conjTranspose_mulVec hG_pd hv]
  · refine spectralRadius_lt_one_of_isStrictlyAccretive_right hsplit hSigma ?_
    rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, Matrix.conjTranspose_add, hS,
      show K + S + (Kᴴ + -S) = K + Kᴴ by abel]
    exact Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hK_pd

/-- Skew-Hermitian transfer (retained beyond Section 5 (i)–(ii) of `NMTA0134.tex`): if
`(P₁', P₂')` is a PP splitting of `A` and `S` is skew-Hermitian, then `(P₁' + S, P₂' - S)` is also
a PP splitting of `A`. -/
theorem choice_iii_isPPSplitting {A P₁' P₂' S : Matrix ι ι ℂ}
    (hsplit : IsPPSplitting A P₁' P₂') (hS : Sᴴ = -S) :
    IsPPSplitting A (P₁' + S) (P₂' - S) := by
  have hnegS : (-S)ᴴ = -(-S) := by rw [Matrix.conjTranspose_neg, hS, neg_neg]
  refine isPPSplitting_iff.mpr ⟨by rw [hsplit.eq_add]; abel,
    isAccretive_add hsplit.isAccretive_left (isAccretive_of_skewHermitian hS), ?_⟩
  rw [sub_eq_add_neg]
  exact isAccretive_add hsplit.isAccretive_right (isAccretive_of_skewHermitian hnegS)

/-- Skew-Hermitian transfer with `S = i • H` for any Hermitian matrix `H` (retained beyond Section 5
(i)–(ii) of `NMTA0134.tex`). -/
theorem choice_iii_I_smul_isPPSplitting {A P₁' P₂' H : Matrix ι ι ℂ}
    (hsplit : IsPPSplitting A P₁' P₂') (hH : H.IsHermitian) :
    IsPPSplitting A (P₁' + Complex.I • H) (P₂' - Complex.I • H) :=
  choice_iii_isPPSplitting hsplit
    (by rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hH.eq, neg_smul])

/-- Concrete `Fin 2` witness demonstrating that shifting a PP splitting by a skew-Hermitian matrix
via skew-Hermitian transfer can strictly reduce `ρ(Γ_PPS)`. -/
theorem exists_choice_iii_strictly_reduces_spectralRadius_fin_two :
    ∃ A P₁' P₂' S : Matrix (Fin 2) (Fin 2) ℂ,
      IsPPSplitting A P₁' P₂' ∧ Sᴴ = -S ∧ IsPPSplitting A (P₁' + S) (P₂' - S) ∧
      spectralRadius ℂ (ppsIterMatrix 1 (P₁' + S) (P₂' - S)) <
        spectralRadius ℂ (ppsIterMatrix 1 P₁' P₂') := by
  let S : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then -1 else 1
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1 - S
  have hS_skew : Sᴴ = -S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.conjTranspose_apply]
  have hnegS_skew : (-S)ᴴ = -(-S) := by rw [Matrix.conjTranspose_neg, hS_skew, neg_neg]
  have hsplit : IsPPSplitting A A 0 := isPPSplitting_iff.mpr ⟨(add_zero A).symm,
    isAccretive_add isAccretive_one (isAccretive_of_skewHermitian hnegS_skew), isAccretive_zero⟩
  have h1A_inv : (1 + A)⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = j then 2 / 5 else if i = 0 then -1 / 5 else 1 / 5 := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, S, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hiter_old : ppsIterMatrix 1 A 0 = Matrix.of fun i j : Fin 2 ↦
      if i = j then -1 / 5 else if i = 0 then -2 / 5 else 2 / 5 := by
    rw [ppsIterMatrix_def, h1A_inv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, S, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hμ_mem : ((-1 + 2 * Complex.I) / 5 : ℂ) ∈ spectrum ℂ (ppsIterMatrix 1 A 0) := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![1, -Complex.I], fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
    ext i; fin_cases i <;> apply Complex.ext <;>
      simp [hiter_old, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hrho_pos : (0 : ℝ≥0∞) < spectralRadius ℂ (ppsIterMatrix 1 A 0) := by
    rw [spectralRadius_eq_of_unital]
    refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ (ppsIterMatrix 1 A 0)) ↦
      (‖μ‖₊ : ℝ≥0∞)) _ hμ_mem)
    rw [ENNReal.coe_pos, nnNorm_pos]; intro h0; have := congrArg Complex.re h0; norm_num at this
  exact ⟨A, A, 0, S, hsplit, hS_skew, choice_iii_isPPSplitting hsplit hS_skew,
    by rw [show A + S = 1 by simp [A], ppsIterMatrix_self_left]; simpa using hrho_pos⟩

end SplittingChoices

section TriangularAndBlockSplittings

variable {ι κ R : Type*}

/-- Strictly lower triangular part `L_A` of a matrix indexed by a linear order. -/
def strictLowerPart [LinearOrder ι] [Zero R] (A : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if j < i then A i j else 0

/-- Definitional formula for `strictLowerPart`. -/
theorem strictLowerPart_def [LinearOrder ι] [Zero R] (A : Matrix ι ι R) :
    strictLowerPart A = Matrix.of fun i j ↦ if j < i then A i j else 0 := by rfl

/-- Entry formula for `strictLowerPart`. -/
@[simp, grind =] theorem strictLowerPart_apply [LinearOrder ι] [Zero R] (A : Matrix ι ι R)
    (i j : ι) : strictLowerPart A i j = if j < i then A i j else 0 := by rfl

/-- Strictly upper triangular part `U_A` of a matrix indexed by a linear order. -/
def strictUpperPart [LinearOrder ι] [Zero R] (A : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if i < j then A i j else 0

/-- Definitional formula for `strictUpperPart`. -/
theorem strictUpperPart_def [LinearOrder ι] [Zero R] (A : Matrix ι ι R) :
    strictUpperPart A = Matrix.of fun i j ↦ if i < j then A i j else 0 := by rfl

/-- Entry formula for `strictUpperPart`. -/
@[simp, grind =] theorem strictUpperPart_apply [LinearOrder ι] [Zero R] (A : Matrix ι ι R)
    (i j : ι) : strictUpperPart A i j = if i < j then A i j else 0 := by rfl

/-- Relationship between `strictLowerPart` and `Matrix.strictLowerNegPart`. -/
theorem strictLowerPart_eq_neg_strictLowerNegPart [LinearOrder ι] [AddGroup R]
    (A : Matrix ι ι R) : strictLowerPart A = -A.strictLowerNegPart := by
  ext i j; by_cases h : j < i <;> simp [h]

/-- Relationship between `strictUpperPart` and `Matrix.strictUpperNegPart`. -/
theorem strictUpperPart_eq_neg_strictUpperNegPart [LinearOrder ι] [AddGroup R]
    (A : Matrix ι ι R) : strictUpperPart A = -A.strictUpperNegPart := by
  ext i j; by_cases h : i < j <;> simp [h]

/-- `strictLowerPart A` is lower triangular. -/
theorem isLowerTriangular_strictLowerPart [LinearOrder ι] [Zero R] (A : Matrix ι ι R) :
    (strictLowerPart A).IsLowerTriangular := fun i j hij ↦ by
  change i < j at hij; simp [not_lt_of_gt hij]

/-- `strictUpperPart A` is upper triangular. -/
theorem isUpperTriangular_strictUpperPart [LinearOrder ι] [Zero R] (A : Matrix ι ι R) :
    (strictUpperPart A).IsUpperTriangular := fun i j hji ↦ by
  change j < i at hji; simp [not_lt_of_gt hji]

/-- Conjugate transpose of `strictLowerPart A` is `strictUpperPart Aᴴ`. -/
@[simp, grind =] theorem strictLowerPart_conjTranspose [LinearOrder ι] [AddGroup R]
    [StarAddMonoid R] (A : Matrix ι ι R) : (strictLowerPart A)ᴴ = strictUpperPart Aᴴ := by
  ext i j; by_cases h : i < j <;> simp [Matrix.conjTranspose_apply, h]

/-- Conjugate transpose of `strictUpperPart A` is `strictLowerPart Aᴴ`. -/
@[simp, grind =] theorem strictUpperPart_conjTranspose [LinearOrder ι] [AddGroup R]
    [StarAddMonoid R] (A : Matrix ι ι R) : (strictUpperPart A)ᴴ = strictLowerPart Aᴴ := by
  ext i j; by_cases h : j < i <;> simp [Matrix.conjTranspose_apply, h]

/-- Decomposition `A = diagPart A + strictLowerPart A + strictUpperPart A`. -/
theorem eq_diagPart_add_strictLowerPart_add_strictUpperPart [LinearOrder ι] [AddCommGroup R]
    (A : Matrix ι ι R) : A = A.diagPart + strictLowerPart A + strictUpperPart A := by
  rw [strictLowerPart_eq_neg_strictLowerNegPart, strictUpperPart_eq_neg_strictUpperNegPart,
    ← sub_eq_add_neg, ← sub_eq_add_neg]
  exact A.eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart

/-- Block diagonal part `BD_M = [[M₁₁, 0], [0, M₂₂]]` of a `2 × 2` block matrix. -/
def blockDiagPart [Zero R] (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂

/-- Definitional formula for `blockDiagPart`. -/
theorem blockDiagPart_def [Zero R] (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    blockDiagPart M = Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by rfl

/-- Block strictly lower part `BL_M = [[0, 0], [M₂₁, 0]]` of a `2 × 2` block matrix. -/
def blockStrictLowerPart [Zero R] (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  Matrix.fromBlocks 0 0 M.toBlocks₂₁ 0

/-- Definitional formula for `blockStrictLowerPart`. -/
theorem blockStrictLowerPart_def [Zero R] (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    blockStrictLowerPart M = Matrix.fromBlocks 0 0 M.toBlocks₂₁ 0 := by rfl

/-- Block strictly upper part `BU_M = [[0, M₁₂], [0, 0]]` of a `2 × 2` block matrix. -/
def blockStrictUpperPart [Zero R] (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  Matrix.fromBlocks 0 M.toBlocks₁₂ 0 0

/-- Definitional formula for `blockStrictUpperPart`. -/
theorem blockStrictUpperPart_def [Zero R] (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    blockStrictUpperPart M = Matrix.fromBlocks 0 M.toBlocks₁₂ 0 0 := by rfl

/-- Evaluation of `blockDiagPart` on `Matrix.fromBlocks`. -/
@[simp, grind =] theorem blockDiagPart_fromBlocks [Zero R] (A : Matrix ι ι R) (B : Matrix ι κ R)
    (C : Matrix κ ι R) (D : Matrix κ κ R) :
    blockDiagPart (Matrix.fromBlocks A B C D) = Matrix.fromBlocks A 0 0 D := by rfl

/-- Evaluation of `blockStrictLowerPart` on `Matrix.fromBlocks`. -/
@[simp, grind =] theorem blockStrictLowerPart_fromBlocks [Zero R] (A : Matrix ι ι R)
    (B : Matrix ι κ R) (C : Matrix κ ι R) (D : Matrix κ κ R) :
    blockStrictLowerPart (Matrix.fromBlocks A B C D) = Matrix.fromBlocks 0 0 C 0 := by rfl

/-- Evaluation of `blockStrictUpperPart` on `Matrix.fromBlocks`. -/
@[simp, grind =] theorem blockStrictUpperPart_fromBlocks [Zero R] (A : Matrix ι ι R)
    (B : Matrix ι κ R) (C : Matrix κ ι R) (D : Matrix κ κ R) :
    blockStrictUpperPart (Matrix.fromBlocks A B C D) = Matrix.fromBlocks 0 B 0 0 := by rfl

/-- Block decomposition `M = blockDiagPart M + blockStrictLowerPart M + blockStrictUpperPart M`. -/
theorem eq_blockDiagPart_add_blockStrictLowerPart_add_blockStrictUpperPart [AddCommMonoid R]
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    M = blockDiagPart M + blockStrictLowerPart M + blockStrictUpperPart M := by
  ext x y; cases x <;> cases y <;> simp [blockDiagPart_def, blockStrictLowerPart_def,
    blockStrictUpperPart_def, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
    Matrix.toBlocks₂₂]

/-- First factor `D_A + L_A + U_Aᴴ` of the `Split1` (TSS-type) splitting. -/
def split1P1 [LinearOrder ι] (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A.diagPart + strictLowerPart A + (strictUpperPart A)ᴴ

/-- Second factor `U_A - U_Aᴴ` of the `Split1` (TSS-type) splitting. -/
def split1P2 [LinearOrder ι] (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  strictUpperPart A - (strictUpperPart A)ᴴ

/-- First factor `BD_M + BL_M + BU_Mᴴ` of the `Split2` (BTSS-type) splitting. -/
def split2P1 (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  blockDiagPart M + blockStrictLowerPart M + (blockStrictUpperPart M)ᴴ

/-- Second factor `BU_M - BU_Mᴴ` of the `Split2` (BTSS-type) splitting. -/
def split2P2 (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  blockStrictUpperPart M - (blockStrictUpperPart M)ᴴ

/-- First factor `A` of the `Split3` (SS-type) splitting. -/
def split3P1 (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := A

/-- Second factor `0` of the `Split3` (SS-type) splitting. -/
def split3P2 (_A : Matrix ι ι ℂ) : Matrix ι ι ℂ := 0

/-- Definitional formula for `split1P1`. -/
theorem split1P1_def [LinearOrder ι] (A : Matrix ι ι ℂ) :
    split1P1 A = A.diagPart + strictLowerPart A + (strictUpperPart A)ᴴ := by rfl

/-- Definitional formula for `split1P2`. -/
theorem split1P2_def [LinearOrder ι] (A : Matrix ι ι ℂ) :
    split1P2 A = strictUpperPart A - (strictUpperPart A)ᴴ := by rfl

/-- Definitional formula for `split2P1`. -/
theorem split2P1_def (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :
    split2P1 M = blockDiagPart M + blockStrictLowerPart M + (blockStrictUpperPart M)ᴴ := by rfl

/-- Definitional formula for `split2P2`. -/
theorem split2P2_def (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :
    split2P2 M = blockStrictUpperPart M - (blockStrictUpperPart M)ᴴ := by rfl

/-- Definitional formula for `split3P1`. -/
theorem split3P1_def (A : Matrix ι ι ℂ) : split3P1 A = A := by rfl

/-- Definitional formula for `split3P2`. -/
theorem split3P2_def (A : Matrix ι ι ℂ) : split3P2 A = 0 := by rfl

/-- Additive identity `split1P1 A + split1P2 A = A`. -/
theorem split1P1_add_split1P2 [LinearOrder ι] (A : Matrix ι ι ℂ) :
    split1P1 A + split1P2 A = A := by
  calc split1P1 A + split1P2 A = A.diagPart + strictLowerPart A + strictUpperPart A := by
        rw [split1P1_def, split1P2_def]; abel
    _ = A := (eq_diagPart_add_strictLowerPart_add_strictUpperPart A).symm

/-- `split1P2 A` is skew-Hermitian. -/
theorem split1P2_skewHermitian [LinearOrder ι] (A : Matrix ι ι ℂ) :
    (split1P2 A)ᴴ = -split1P2 A := by
  rw [split1P2_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]; abel

/-- Additive identity `split2P1 M + split2P2 M = M`. -/
theorem split2P1_add_split2P2 (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) : split2P1 M + split2P2 M = M := by
  calc split2P1 M + split2P2 M = blockDiagPart M + blockStrictLowerPart M +
        blockStrictUpperPart M := by rw [split2P1_def, split2P2_def]; abel
    _ = M := (eq_blockDiagPart_add_blockStrictLowerPart_add_blockStrictUpperPart M).symm

/-- `split2P2 M` is skew-Hermitian. -/
theorem split2P2_skewHermitian (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) : (split2P2 M)ᴴ = -split2P2 M := by
  rw [split2P2_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]; abel

private lemma isAccretive_of_skew_split [Fintype ι] [DecidableEq ι] {A P₁ P₂ : Matrix ι ι ℂ}
    (hadd : P₁ + P₂ = A) (hskew : P₂ᴴ = -P₂) :
    (A.IsAccretive → IsPPSplitting A P₁ P₂) ∧ (A.IsStrictlyAccretive → P₁.IsStrictlyAccretive) := by
  have hsum : P₁ + P₁ᴴ = A + Aᴴ := by
    calc P₁ + P₁ᴴ = (P₁ + P₂) + (P₁ + P₂)ᴴ := by rw [Matrix.conjTranspose_add, hskew]; abel
      _ = A + Aᴴ := by rw [hadd]
  refine ⟨fun hA ↦ isPPSplitting_iff.mpr ⟨hadd.symm, ?_, isAccretive_of_skewHermitian hskew⟩,
    fun hA ↦ ?_⟩
  · rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose, hsum]
    exact Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp hA
  · rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, hsum]
    exact Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hA

/-- `Split1` yields a PP splitting whenever `A` is accretive. -/
theorem isPPSplitting_split1 [Fintype ι] [LinearOrder ι] {A : Matrix ι ι ℂ} (hA : A.IsAccretive) :
    IsPPSplitting A (split1P1 A) (split1P2 A) :=
  (isAccretive_of_skew_split (split1P1_add_split1P2 A) (split1P2_skewHermitian A)).1 hA

/-- `Split2` yields a PP splitting whenever `M` is accretive. -/
theorem isPPSplitting_split2 [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (hM : M.IsAccretive) :
    IsPPSplitting M (split2P1 M) (split2P2 M) :=
  (isAccretive_of_skew_split (split2P1_add_split2P2 M) (split2P2_skewHermitian M)).1 hM

/-- `Split3` yields a PP splitting whenever `A` is accretive. -/
theorem isPPSplitting_split3 [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsAccretive) :
    IsPPSplitting A (split3P1 A) (split3P2 A) :=
  isPPSplitting_iff.mpr ⟨(add_zero A).symm, hA, isAccretive_zero⟩

/-- Convergence `ρ(Γ_PPS) < 1` for `Split1` when `A` is strictly accretive and `Sigma` is HPD. -/
theorem spectralRadius_ppsIterMatrix_split1_lt_one [Fintype ι] [LinearOrder ι]
    {A Sigma : Matrix ι ι ℂ} (hA : A.IsStrictlyAccretive) (hSigma : Sigma.PosDef) :
    spectralRadius ℂ (ppsIterMatrix Sigma (split1P1 A) (split1P2 A)) < 1 :=
  spectralRadius_ppsIterMatrix_lt_one_of_ker_hermitianPart (isPPSplitting_split1 hA.isAccretive) hA
    hSigma fun v hv ↦ by simp [eq_zero_of_add_conjTranspose_mulVec ((isAccretive_of_skew_split
      (split1P1_add_split1P2 A) (split1P2_skewHermitian A)).2 hA) hv]

/-- Convergence `ρ(Γ_PPS) < 1` for `Split2` when `M` is strictly accretive and `Sigma` is HPD. -/
theorem spectralRadius_ppsIterMatrix_split2_lt_one [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {M Sigma : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (hM : M.IsStrictlyAccretive)
    (hSigma : Sigma.PosDef) :
    spectralRadius ℂ (ppsIterMatrix Sigma (split2P1 M) (split2P2 M)) < 1 :=
  spectralRadius_ppsIterMatrix_lt_one_of_ker_hermitianPart (isPPSplitting_split2 hM.isAccretive) hM
    hSigma fun v hv ↦ by simp [eq_zero_of_add_conjTranspose_mulVec ((isAccretive_of_skew_split
      (split2P1_add_split2P2 M) (split2P2_skewHermitian M)).2 hM) hv]

/-- Convergence `ρ(Γ_PPS) < 1` for `Split3` when `A` is strictly accretive and `Sigma` is HPD. -/
theorem spectralRadius_ppsIterMatrix_split3_lt_one [Fintype ι] [DecidableEq ι]
    {A Sigma : Matrix ι ι ℂ} (hA : A.IsStrictlyAccretive) (hSigma : Sigma.PosDef) :
    spectralRadius ℂ (ppsIterMatrix Sigma (split3P1 A) (split3P2 A)) < 1 :=
  spectralRadius_ppsIterMatrix_lt_one_of_ker_hermitianPart (isPPSplitting_split3 hA.isAccretive) hA
    hSigma fun v hv ↦ by simp [split3P1_def, eq_zero_of_add_conjTranspose_mulVec hA hv]

/-- When `M = [[A, B], [-Bᴴ, D]]` with skew-symmetric off-diagonal blocks, `Split2` gives the PSS
block-diagonal/skew-Hermitian splitting, and reduces to HSS if `A` and `D` are Hermitian. -/
theorem btss_reduces_to_pss_hss_of_skew_offDiag [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ) :
    let M := Matrix.fromBlocks A B (-Bᴴ) D
    split2P1 M = Matrix.fromBlocks A 0 0 D ∧ split2P2 M = Matrix.fromBlocks 0 B (-Bᴴ) 0 ∧
      (∀ α : ℝ, 0 < α → ppsPrecond ((α : ℂ) • 1) (split2P1 M) (split2P2 M) =
        (α⁻¹ : ℂ) • (((α : ℂ) • 1 + split2P1 M) * ((α : ℂ) • 1 + split2P2 M))) ∧
      (A.IsHermitian → D.IsHermitian →
        split2P1 M = (1 / 2 : ℂ) • (M + Mᴴ) ∧ split2P2 M = (1 / 2 : ℂ) • (M - Mᴴ)) := by
  intro M
  have h1 : split2P1 M = Matrix.fromBlocks A 0 0 D := by
    rw [split2P1_def, blockDiagPart_fromBlocks, blockStrictLowerPart_fromBlocks,
      blockStrictUpperPart_fromBlocks, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_add, Matrix.fromBlocks_add]; simp
  have h2 : split2P2 M = Matrix.fromBlocks 0 B (-Bᴴ) 0 := by
    rw [split2P2_def, blockStrictUpperPart_fromBlocks, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]; simp
  refine ⟨h1, h2, fun α hα ↦ ppsPrecond_real_smul_one hα _ _, fun hAh hDh ↦ ?_⟩
  have hMh : Mᴴ = Matrix.fromBlocks Aᴴ (-B) Bᴴ Dᴴ := by simp [M, Matrix.fromBlocks_conjTranspose]
  constructor
  · rw [h1, hMh, hAh.eq, hDh.eq, Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
    ext (i | i) (j | j) <;> simp <;> ring
  · rw [h2, hMh, hAh.eq, hDh.eq, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add,
      Matrix.fromBlocks_smul]
    ext (i | i) (j | j) <;> simp <;> ring

end TriangularAndBlockSplittings

section SPPSFactorizationsAndAlgorithms

variable {ι κ : Type*}

/-- First summand `[[0, 0], [0, D]]` of the SPPS1 splitting. -/
def spps1P1 (D : Matrix κ κ ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks 0 0 0 D

/-- Second summand `[[A, B], [C, 0]]` of the SPPS1 splitting. -/
def spps1P2 (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks A B C 0

/-- First summand `[[A, 0], [0, 0]]` of the SPPS2 splitting. -/
def spps2P1 (A : Matrix ι ι ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks A 0 0 0

/-- Second summand `[[0, B], [C, D]]` of the SPPS2 splitting. -/
def spps2P2 (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks 0 B C D

/-- Block-diagonal shift matrix `diag(α Q₁, α Q₂)`. -/
def blockScalarHpdSigma (α : ℝ) (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks ((α : ℂ) • Q₁) 0 0 ((α : ℂ) • Q₂)

/-- Schur complement `S₁ := A + α Q₁ - α⁻¹ B Q₂⁻¹ C` for SPPS1. -/
def spps1Schur [Fintype κ] [DecidableEq κ] (α : ℝ) (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  A + (α : ℂ) • Q₁ - (α⁻¹ : ℂ) • (B * Q₂⁻¹ * C)

/-- Schur complement `S₂ := D + α Q₂ - α⁻¹ C Q₁⁻¹ B` for SPPS2. -/
def spps2Schur [Fintype ι] [DecidableEq ι] (α : ℝ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (D : Matrix κ κ ℂ) (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  D + (α : ℂ) • Q₂ - (α⁻¹ : ℂ) • (C * Q₁⁻¹ * B)

/-- Preconditioner `P_SPPS1` induced by SPPS1. -/
def spps1Precond [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (α : ℝ)
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  ppsPrecond (blockScalarHpdSigma α Q₁ Q₂) (spps1P1 D) (spps1P2 A B C)

/-- Preconditioner `P_SPPS2` induced by SPPS2. -/
def spps2Precond [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (α : ℝ)
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  ppsPrecond (blockScalarHpdSigma α Q₁ Q₂) (spps2P1 A) (spps2P2 B C D)

/-- Definitional formula for `spps1P1`. -/
theorem spps1P1_def (D : Matrix κ κ ℂ) : spps1P1 (ι := ι) D = Matrix.fromBlocks 0 0 0 D := by rfl

/-- Definitional formula for `spps1P2`. -/
theorem spps1P2_def (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) :
    spps1P2 A B C = Matrix.fromBlocks A B C 0 := by rfl

/-- Definitional formula for `spps2P1`. -/
theorem spps2P1_def (A : Matrix ι ι ℂ) : spps2P1 (κ := κ) A = Matrix.fromBlocks A 0 0 0 := by rfl

/-- Definitional formula for `spps2P2`. -/
theorem spps2P2_def (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    spps2P2 B C D = Matrix.fromBlocks 0 B C D := by rfl

/-- Definitional formula for `blockScalarHpdSigma`. -/
theorem blockScalarHpdSigma_def (α : ℝ) (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) :
    blockScalarHpdSigma α Q₁ Q₂ = Matrix.fromBlocks ((α : ℂ) • Q₁) 0 0 ((α : ℂ) • Q₂) := by rfl

/-- Definitional formula for `spps1Schur`. -/
theorem spps1Schur_def [Fintype κ] [DecidableEq κ] (α : ℝ) (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) :
    spps1Schur α A B C Q₁ Q₂ = A + (α : ℂ) • Q₁ - (α⁻¹ : ℂ) • (B * Q₂⁻¹ * C) := by rfl

/-- Definitional formula for `spps2Schur`. -/
theorem spps2Schur_def [Fintype ι] [DecidableEq ι] (α : ℝ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (D : Matrix κ κ ℂ) (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) :
    spps2Schur α B C D Q₁ Q₂ = D + (α : ℂ) • Q₂ - (α⁻¹ : ℂ) • (C * Q₁⁻¹ * B) := by rfl

/-- Definitional formula for `spps1Precond`. -/
theorem spps1Precond_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (α : ℝ)
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) : spps1Precond α A B C D Q₁ Q₂ =
      ppsPrecond (blockScalarHpdSigma α Q₁ Q₂) (spps1P1 D) (spps1P2 A B C) := by rfl

/-- Definitional formula for `spps2Precond`. -/
theorem spps2Precond_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (α : ℝ)
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) : spps2Precond α A B C D Q₁ Q₂ =
      ppsPrecond (blockScalarHpdSigma α Q₁ Q₂) (spps2P1 A) (spps2P2 B C D) := by rfl

/-- `blockScalarHpdSigma α Q₁ Q₂` is HPD when `0 < α` and `Q₁, Q₂` are HPD. -/
theorem posDef_blockScalarHpdSigma [Finite ι] [Finite κ] {α : ℝ} (hα : 0 < α)
    {Q₁ : Matrix ι ι ℂ} {Q₂ : Matrix κ κ ℂ} (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef) :
    (blockScalarHpdSigma α Q₁ Q₂).PosDef :=
  posDef_fromBlocks_diag (real_smul_posDef hα hQ₁) (real_smul_posDef hα hQ₂)

/-- SPPS1 gives a PP splitting of `[[A, B], [C, D]]` whenever `D` and `[[A, B], [C, 0]]` are
accretive. -/
theorem isPPSplitting_spps1 [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix ι κ ℂ} {C : Matrix κ ι ℂ} {D : Matrix κ κ ℂ}
    (hD : D.IsAccretive) (h2 : (spps1P2 A B C).IsAccretive) :
    IsPPSplitting (Matrix.fromBlocks A B C D) (spps1P1 D) (spps1P2 A B C) :=
  isPPSplitting_iff.mpr ⟨by ext (i | i) (j | j) <;> simp [spps1P1, spps1P2], by
    simpa [spps1P1] using isAccretive_fromBlocks_diag (isAccretive_zero (ι := ι)) hD, h2⟩

/-- SPPS2 gives a PP splitting of `[[A, B], [C, D]]` whenever `A` and `[[0, B], [C, D]]` are
accretive. -/
theorem isPPSplitting_spps2 [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix ι κ ℂ} {C : Matrix κ ι ℂ} {D : Matrix κ κ ℂ}
    (hA : A.IsAccretive) (h2 : (spps2P2 B C D).IsAccretive) :
    IsPPSplitting (Matrix.fromBlocks A B C D) (spps2P1 A) (spps2P2 B C D) :=
  isPPSplitting_iff.mpr ⟨by ext (i | i) (j | j) <;> simp [spps2P1, spps2P2], by
    simpa [spps2P1] using isAccretive_fromBlocks_diag hA (isAccretive_zero (ι := κ)), h2⟩

/-- Invertibility of the SPPS1 Schur complement `spps1Schur α A B C Q₁ Q₂`. -/
theorem isUnit_spps1Schur [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α : ℝ} (hα : 0 < α) {A : Matrix ι ι ℂ} {B : Matrix ι κ ℂ} {C : Matrix κ ι ℂ}
    {Q₁ : Matrix ι ι ℂ} {Q₂ : Matrix κ κ ℂ} (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef)
    (h2 : (spps1P2 A B C).IsAccretive) : IsUnit (spps1Schur α A B C Q₁ Q₂) := by
  have hU := isUnit_posDef_add_isAccretive (posDef_blockScalarHpdSigma hα hQ₁ hQ₂) h2
  obtain ⟨_⟩ := (isStrictlyAccretive_of_posDef (real_smul_posDef hα hQ₂)).isUnit.nonempty_invertible
  have hblk : blockScalarHpdSigma α Q₁ Q₂ + spps1P2 A B C =
      Matrix.fromBlocks (A + (α : ℂ) • Q₁) B C ((α : ℂ) • Q₂) := by
    ext (i | i) (j | j) <;> simp [blockScalarHpdSigma, spps1P2, add_comm]
  rw [hblk, Matrix.isUnit_fromBlocks_iff_of_invertible₂₂, Matrix.invOf_eq_nonsing_inv,
    inv_smul_matrix (Complex.ofReal_ne_zero.mpr hα.ne'), Matrix.mul_smul, Matrix.smul_mul] at hU
  exact hU

/-- Invertibility of the SPPS2 Schur complement `spps2Schur α B C D Q₁ Q₂`. -/
theorem isUnit_spps2Schur [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α : ℝ} (hα : 0 < α) {B : Matrix ι κ ℂ} {C : Matrix κ ι ℂ} {D : Matrix κ κ ℂ}
    {Q₁ : Matrix ι ι ℂ} {Q₂ : Matrix κ κ ℂ} (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef)
    (h2 : (spps2P2 B C D).IsAccretive) : IsUnit (spps2Schur α B C D Q₁ Q₂) := by
  have hU := isUnit_posDef_add_isAccretive (posDef_blockScalarHpdSigma hα hQ₁ hQ₂) h2
  obtain ⟨_⟩ := (isStrictlyAccretive_of_posDef (real_smul_posDef hα hQ₁)).isUnit.nonempty_invertible
  have hblk : blockScalarHpdSigma α Q₁ Q₂ + spps2P2 B C D =
      Matrix.fromBlocks ((α : ℂ) • Q₁) B C (D + (α : ℂ) • Q₂) := by
    ext (i | i) (j | j) <;> simp [blockScalarHpdSigma, spps2P2, add_comm]
  rw [hblk, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, Matrix.invOf_eq_nonsing_inv,
    inv_smul_matrix (Complex.ofReal_ne_zero.mpr hα.ne'), Matrix.mul_smul, Matrix.smul_mul] at hU
  exact hU

private lemma inv_fromBlocks_diag [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {D₁ : Matrix ι ι ℂ} {D₂ : Matrix κ κ ℂ} (h₁ : IsUnit D₁) (h₂ : IsUnit D₂) :
    (Matrix.fromBlocks D₁ 0 0 D₂)⁻¹ = Matrix.fromBlocks D₁⁻¹ 0 0 D₂⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.fromBlocks_multiply]
  rw [Matrix.mul_nonsing_inv _ (D₁.isUnit_iff_isUnit_det.mp h₁),
    Matrix.mul_nonsing_inv _ (D₂.isUnit_iff_isUnit_det.mp h₂)]; simp

private lemma mul_inv_smul_left_eq [Fintype ι] [DecidableEq ι] {α : ℝ} (hα : 0 < α)
    {Q : Matrix ι ι ℂ} (hQ : Q.PosDef) {κ : Type*} (X : Matrix ι κ ℂ) :
    (α : ℂ) • Q * ((α⁻¹ : ℂ) • (Q⁻¹ * X)) = X := by
  have hdetQ := Q.isUnit_iff_isUnit_det.mp (isStrictlyAccretive_of_posDef hQ).isUnit
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hα.ne'), one_smul, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv Q hdetQ, Matrix.one_mul]

/-- Four-factor block LDU inverse factorization of `spps1Precond`. -/
theorem inv_spps1Precond_eq [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α : ℝ} (hα : 0 < α) (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    {D : Matrix κ κ ℂ} {Q₁ : Matrix ι ι ℂ} {Q₂ : Matrix κ κ ℂ}
    (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef) (hD : D.IsAccretive)
    (h2 : (spps1P2 A B C).IsAccretive) :
    (spps1Precond α A B C D Q₁ Q₂)⁻¹ =
      Matrix.fromBlocks 1 0 (-(α⁻¹ : ℂ) • (Q₂⁻¹ * C)) 1 *
      Matrix.fromBlocks (spps1Schur α A B C Q₁ Q₂)⁻¹ 0 0 1 *
      Matrix.fromBlocks 1 (-B) 0 1 * Matrix.fromBlocks 1 0 0 (D + (α : ℂ) • Q₂)⁻¹ := by
  let S := blockScalarHpdSigma α Q₁ Q₂; let P₁ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := spps1P1 D
  let P₂ := spps1P2 A B C
  have hSig := posDef_blockScalarHpdSigma hα hQ₁ hQ₂
  have hP₁ : P₁.IsAccretive := by
    simpa [P₁, spps1P1] using isAccretive_fromBlocks_diag (isAccretive_zero (ι := ι)) hD
  have hdet₂ := (S + P₂).isUnit_iff_isUnit_det.mp (isUnit_posDef_add_isAccretive hSig h2)
  have hU₁ := (isStrictlyAccretive_of_posDef (real_smul_posDef hα hQ₁)).isUnit
  have hU_D : IsUnit (D + (α : ℂ) • Q₂) := by
    rw [add_comm]
    exact (isStrictlyAccretive_posDef_add_isAccretive (real_smul_posDef hα hQ₂) hD).isUnit
  have hdetS₁ := (spps1Schur α A B C Q₁ Q₂).isUnit_iff_isUnit_det.mp
    (isUnit_spps1Schur hα hQ₁ hQ₂ h2)
  have hinv₁ :
      S * (S + P₁)⁻¹ = Matrix.fromBlocks 1 0 0 (((α : ℂ) • Q₂) * (D + (α : ℂ) • Q₂)⁻¹) := by
    rw [show S + P₁ = Matrix.fromBlocks ((α : ℂ) • Q₁) 0 0 (D + (α : ℂ) • Q₂) by
      ext (i | i) (j | j) <;> simp [S, P₁, blockScalarHpdSigma, spps1P1, add_comm],
      inv_fromBlocks_diag hU₁ hU_D]
    dsimp only [S]; rw [blockScalarHpdSigma_def, Matrix.fromBlocks_multiply,
      Matrix.mul_nonsing_inv _ (((α : ℂ) • Q₁).isUnit_iff_isUnit_det.mp hU₁)]; simp
  have hprod : (S + P₂) * (Matrix.fromBlocks 1 0 (-(α⁻¹ : ℂ) • (Q₂⁻¹ * C)) 1 *
      Matrix.fromBlocks (spps1Schur α A B C Q₁ Q₂)⁻¹ 0 0 1 *
      Matrix.fromBlocks 1 (-B) 0 1) = Matrix.fromBlocks 1 0 0 ((α : ℂ) • Q₂) := by
    have hQ₂C := mul_inv_smul_left_eq hα hQ₂ C
    have hsch : (A + (α : ℂ) • Q₁) * (spps1Schur α A B C Q₁ Q₂)⁻¹ -
        B * ((α⁻¹ : ℂ) • (Q₂⁻¹ * C) * (spps1Schur α A B C Q₁ Q₂)⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc B (Q₂⁻¹ * C),
        ← Matrix.mul_assoc B Q₂⁻¹ C, ← Matrix.smul_mul, ← Matrix.sub_mul, ← spps1Schur_def,
        Matrix.mul_nonsing_inv _ hdetS₁]
    rw [show S + P₂ = Matrix.fromBlocks (A + (α : ℂ) • Q₁) B C ((α : ℂ) • Q₂) by
      ext (i | i) (j | j) <;> simp [S, P₂, blockScalarHpdSigma, spps1P2, add_comm]]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul,
      add_zero, zero_add, Matrix.mul_neg]
    congr 1
    · rw [neg_smul, Matrix.neg_mul, Matrix.mul_neg, ← sub_eq_add_neg, hsch]
    · simp only [neg_smul, Matrix.neg_mul, neg_neg, Matrix.mul_add, Matrix.mul_one]
      rw [← Matrix.mul_assoc (A + (α : ℂ) • Q₁),
        ← Matrix.mul_assoc B (((α⁻¹ : ℂ) • (Q₂⁻¹ * C)) * (spps1Schur α A B C Q₁ Q₂)⁻¹) B]
      calc -((A + (α : ℂ) • Q₁) * (spps1Schur α A B C Q₁ Q₂)⁻¹ * B) +
            (B * ((α⁻¹ : ℂ) • (Q₂⁻¹ * C) * (spps1Schur α A B C Q₁ Q₂)⁻¹) * B + B)
          = -(((A + (α : ℂ) • Q₁) * (spps1Schur α A B C Q₁ Q₂)⁻¹ -
                B * ((α⁻¹ : ℂ) • (Q₂⁻¹ * C) * (spps1Schur α A B C Q₁ Q₂)⁻¹)) * B) + B := by
              rw [Matrix.sub_mul]; abel
        _ = 0 := by rw [hsch, Matrix.one_mul, neg_add_cancel]
    · rw [neg_smul, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hQ₂C, add_neg_cancel]
    · simp only [neg_smul, Matrix.neg_mul, neg_neg, Matrix.mul_add, Matrix.mul_one]
      rw [← Matrix.mul_assoc ((α : ℂ) • Q₂), ← Matrix.mul_assoc ((α : ℂ) • Q₂), hQ₂C,
        ← Matrix.mul_assoc C, neg_add_cancel_left]
  rw [spps1Precond_def, inv_ppsPrecond_eq hSig hP₁ h2, Matrix.mul_assoc _ S, hinv₁,
    show Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 (((α : ℂ) • Q₂) * (D + (α : ℂ) • Q₂)⁻¹) =
      Matrix.fromBlocks 1 0 0 ((α : ℂ) • Q₂) * Matrix.fromBlocks 1 0 0 (D + (α : ℂ) • Q₂)⁻¹ by
        simp [Matrix.fromBlocks_multiply], ← Matrix.mul_assoc,
    show (S + P₂)⁻¹ * Matrix.fromBlocks 1 0 0 ((α : ℂ) • Q₂) = _ from by
      rw [← hprod, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet₂, Matrix.one_mul]]

/-- Four-factor block UDL inverse factorization of `spps2Precond`. -/
theorem inv_spps2Precond_eq [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α : ℝ} (hα : 0 < α) {A : Matrix ι ι ℂ} (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (D : Matrix κ κ ℂ) {Q₁ : Matrix ι ι ℂ} {Q₂ : Matrix κ κ ℂ}
    (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef) (hA : A.IsAccretive)
    (h2 : (spps2P2 B C D).IsAccretive) :
    (spps2Precond α A B C D Q₁ Q₂)⁻¹ =
      Matrix.fromBlocks 1 (-(α⁻¹ : ℂ) • (Q₁⁻¹ * B)) 0 1 *
      Matrix.fromBlocks 1 0 0 (spps2Schur α B C D Q₁ Q₂)⁻¹ *
      Matrix.fromBlocks 1 0 (-C) 1 * Matrix.fromBlocks (A + (α : ℂ) • Q₁)⁻¹ 0 0 1 := by
  let S := blockScalarHpdSigma α Q₁ Q₂; let P₁ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := spps2P1 A
  let P₂ := spps2P2 B C D
  have hSig := posDef_blockScalarHpdSigma hα hQ₁ hQ₂
  have hP₁ : P₁.IsAccretive := by
    simpa [P₁, spps2P1] using isAccretive_fromBlocks_diag hA (isAccretive_zero (ι := κ))
  have hdet₂ := (S + P₂).isUnit_iff_isUnit_det.mp (isUnit_posDef_add_isAccretive hSig h2)
  have hU₂ := (isStrictlyAccretive_of_posDef (real_smul_posDef hα hQ₂)).isUnit
  have hU_A : IsUnit (A + (α : ℂ) • Q₁) := by
    rw [add_comm]
    exact (isStrictlyAccretive_posDef_add_isAccretive (real_smul_posDef hα hQ₁) hA).isUnit
  have hdetS₂ := (spps2Schur α B C D Q₁ Q₂).isUnit_iff_isUnit_det.mp
    (isUnit_spps2Schur hα hQ₁ hQ₂ h2)
  have hinv₁ :
      S * (S + P₁)⁻¹ = Matrix.fromBlocks (((α : ℂ) • Q₁) * (A + (α : ℂ) • Q₁)⁻¹) 0 0 1 := by
    rw [show S + P₁ = Matrix.fromBlocks (A + (α : ℂ) • Q₁) 0 0 ((α : ℂ) • Q₂) by
      ext (i | i) (j | j) <;> simp [S, P₁, blockScalarHpdSigma, spps2P1, add_comm],
      inv_fromBlocks_diag hU_A hU₂]
    dsimp only [S]; rw [blockScalarHpdSigma_def, Matrix.fromBlocks_multiply,
      Matrix.mul_nonsing_inv _ (((α : ℂ) • Q₂).isUnit_iff_isUnit_det.mp hU₂)]; simp
  have hprod : (S + P₂) * (Matrix.fromBlocks 1 (-(α⁻¹ : ℂ) • (Q₁⁻¹ * B)) 0 1 *
      Matrix.fromBlocks 1 0 0 (spps2Schur α B C D Q₁ Q₂)⁻¹ *
      Matrix.fromBlocks 1 0 (-C) 1) = Matrix.fromBlocks ((α : ℂ) • Q₁) 0 0 1 := by
    have hQ₁B := mul_inv_smul_left_eq hα hQ₁ B
    have hsch : (D + (α : ℂ) • Q₂) * (spps2Schur α B C D Q₁ Q₂)⁻¹ -
        C * ((α⁻¹ : ℂ) • (Q₁⁻¹ * B) * (spps2Schur α B C D Q₁ Q₂)⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc C (Q₁⁻¹ * B),
        ← Matrix.mul_assoc C Q₁⁻¹ B, ← Matrix.smul_mul, ← Matrix.sub_mul, ← spps2Schur_def,
        Matrix.mul_nonsing_inv _ hdetS₂]
    rw [show S + P₂ = Matrix.fromBlocks ((α : ℂ) • Q₁) B C (D + (α : ℂ) • Q₂) by
      ext (i | i) (j | j) <;> simp [S, P₂, blockScalarHpdSigma, spps2P2, add_comm]]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul,
      add_zero, zero_add, Matrix.mul_neg]
    congr 1
    · simp only [Matrix.mul_add, Matrix.mul_one, neg_smul, Matrix.neg_mul, neg_neg,
        ← Matrix.mul_assoc _ _ C, ← Matrix.mul_assoc ((α : ℂ) • Q₁), hQ₁B, add_assoc,
        add_neg_cancel, add_zero]
    · rw [neg_smul, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hQ₁B, neg_add_cancel]
    · simp only [Matrix.mul_add, Matrix.mul_one, neg_smul, Matrix.neg_mul, neg_neg]
      rw [add_comm C, add_neg_eq_zero,
        ← Matrix.mul_assoc C (((α⁻¹ : ℂ) • (Q₁⁻¹ * B)) * (spps2Schur α B C D Q₁ Q₂)⁻¹) C]
      calc (C * ((α⁻¹ : ℂ) • (Q₁⁻¹ * B) * (spps2Schur α B C D Q₁ Q₂)⁻¹)) * C + C
          = ((D + (α : ℂ) • Q₂) * (spps2Schur α B C D Q₁ Q₂)⁻¹ -
              ((D + (α : ℂ) • Q₂) * (spps2Schur α B C D Q₁ Q₂)⁻¹ -
                C * ((α⁻¹ : ℂ) • (Q₁⁻¹ * B) * (spps2Schur α B C D Q₁ Q₂)⁻¹))) * C + C := by
              rw [sub_sub_cancel]
        _ = ((D + (α : ℂ) • Q₂) * (spps2Schur α B C D Q₁ Q₂)⁻¹ - 1) * C + C := by rw [hsch]
        _ = (D + (α : ℂ) • Q₂) * ((spps2Schur α B C D Q₁ Q₂)⁻¹ * C) := by
              rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_add_cancel]
    · rw [neg_smul, Matrix.neg_mul, Matrix.mul_neg, ← sub_eq_neg_add, hsch]
  rw [spps2Precond_def, inv_ppsPrecond_eq hSig hP₁ h2, Matrix.mul_assoc _ S, hinv₁,
    show Matrix.fromBlocks (((α : ℂ) • Q₁) * (A + (α : ℂ) • Q₁)⁻¹) 0 0 (1 : Matrix κ κ ℂ) =
      Matrix.fromBlocks ((α : ℂ) • Q₁) 0 0 1 * Matrix.fromBlocks (A + (α : ℂ) • Q₁)⁻¹ 0 0 1 by
        simp [Matrix.fromBlocks_multiply], ← Matrix.mul_assoc,
    show (S + P₂)⁻¹ * Matrix.fromBlocks ((α : ℂ) • Q₁) 0 0 1 = _ from by
      rw [← hprod, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet₂, Matrix.one_mul]]

/-- Four-step Schur-complement solver corresponding to Algorithm 6.1. -/
def algPPS1Solve [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (α : ℝ)
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) (r : ι ⊕ κ → ℂ) : ι ⊕ κ → ℂ :=
  let y := (D + (α : ℂ) • Q₂)⁻¹ *ᵥ (r ∘ Sum.inr)
  let z₁ := (spps1Schur α A B C Q₁ Q₂)⁻¹ *ᵥ (r ∘ Sum.inl - B *ᵥ y)
  Sum.elim z₁ (y - (α⁻¹ : ℂ) • (Q₂⁻¹ *ᵥ (C *ᵥ z₁)))

/-- Four-step Schur-complement solver corresponding to Algorithm 6.2. -/
def algPPS2Solve [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (α : ℝ)
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) (r : ι ⊕ κ → ℂ) : ι ⊕ κ → ℂ :=
  let x := (A + (α : ℂ) • Q₁)⁻¹ *ᵥ (r ∘ Sum.inl)
  let z₂ := (spps2Schur α B C D Q₁ Q₂)⁻¹ *ᵥ (r ∘ Sum.inr - C *ᵥ x)
  Sum.elim (x - (α⁻¹ : ℂ) • (Q₁⁻¹ *ᵥ (B *ᵥ z₂))) z₂

/-- Definitional formula for `algPPS1Solve`. -/
theorem algPPS1Solve_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (α : ℝ)
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) (r : ι ⊕ κ → ℂ) :
    algPPS1Solve α A B C D Q₁ Q₂ r =
      let y := (D + (α : ℂ) • Q₂)⁻¹ *ᵥ (r ∘ Sum.inr)
      let z₁ := (spps1Schur α A B C Q₁ Q₂)⁻¹ *ᵥ (r ∘ Sum.inl - B *ᵥ y)
      Sum.elim z₁ (y - (α⁻¹ : ℂ) • (Q₂⁻¹ *ᵥ (C *ᵥ z₁))) := by rfl

/-- Definitional formula for `algPPS2Solve`. -/
theorem algPPS2Solve_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (α : ℝ)
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (Q₁ : Matrix ι ι ℂ) (Q₂ : Matrix κ κ ℂ) (r : ι ⊕ κ → ℂ) :
    algPPS2Solve α A B C D Q₁ Q₂ r =
      let x := (A + (α : ℂ) • Q₁)⁻¹ *ᵥ (r ∘ Sum.inl)
      let z₂ := (spps2Schur α B C D Q₁ Q₂)⁻¹ *ᵥ (r ∘ Sum.inr - C *ᵥ x)
      Sum.elim (x - (α⁻¹ : ℂ) • (Q₁⁻¹ *ᵥ (B *ᵥ z₂))) z₂ := by rfl

/-- Exact equivalence `algPPS1Solve α A B C D Q₁ Q₂ r = (spps1Precond α A B C D Q₁ Q₂)⁻¹ *ᵥ r`. -/
theorem algPPS1Solve_eq_inv_spps1Precond_mulVec [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {α : ℝ} (hα : 0 < α) (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) {D : Matrix κ κ ℂ} {Q₁ : Matrix ι ι ℂ} {Q₂ : Matrix κ κ ℂ}
    (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef) (hD : D.IsAccretive)
    (h2 : (spps1P2 A B C).IsAccretive) (r : ι ⊕ κ → ℂ) :
    algPPS1Solve α A B C D Q₁ Q₂ r = (spps1Precond α A B C D Q₁ Q₂)⁻¹ *ᵥ r := by
  rw [inv_spps1Precond_eq hα A B C hQ₁ hQ₂ hD h2, algPPS1Solve_def]
  conv_rhs => rw [show r = Sum.elim (r ∘ Sum.inl) (r ∘ Sum.inr) by ext x; cases x <;> rfl]
  simp only [← Matrix.mulVec_mulVec, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec,
    Matrix.smul_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec,
    Matrix.zero_mulVec, zero_add, add_zero, sub_eq_add_neg, neg_smul]
  ext x; cases x <;> simp [add_comm]

/-- Exact equivalence `algPPS2Solve α A B C D Q₁ Q₂ r = (spps2Precond α A B C D Q₁ Q₂)⁻¹ *ᵥ r`. -/
theorem algPPS2Solve_eq_inv_spps2Precond_mulVec [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {α : ℝ} (hα : 0 < α) {A : Matrix ι ι ℂ} (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) {Q₁ : Matrix ι ι ℂ} {Q₂ : Matrix κ κ ℂ}
    (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef) (hA : A.IsAccretive)
    (h2 : (spps2P2 B C D).IsAccretive) (r : ι ⊕ κ → ℂ) :
    algPPS2Solve α A B C D Q₁ Q₂ r = (spps2Precond α A B C D Q₁ Q₂)⁻¹ *ᵥ r := by
  rw [inv_spps2Precond_eq hα B C D hQ₁ hQ₂ hA h2, algPPS2Solve_def]
  conv_rhs => rw [show r = Sum.elim (r ∘ Sum.inl) (r ∘ Sum.inr) by ext x; cases x <;> rfl]
  simp only [← Matrix.mulVec_mulVec, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec,
    Matrix.smul_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec,
    Matrix.zero_mulVec, zero_add, add_zero, sub_eq_add_neg, neg_smul]
  ext x; cases x <;> simp [add_comm]

/-- Regularized Hermitian part `(1 / 2) • (A + Aᴴ) + ε • 1`. -/
def approxHermitianShift [DecidableEq ι] (ε : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (A + Aᴴ) + (ε : ℂ) • 1

/-- Definitional formula for `approxHermitianShift`. -/
theorem approxHermitianShift_def [DecidableEq ι] (ε : ℝ) (A : Matrix ι ι ℂ) :
    approxHermitianShift ε A = (1 / 2 : ℂ) • (A + Aᴴ) + (ε : ℂ) • 1 := by rfl

/-- `approxHermitianShift ε A` is HPD whenever `0 < ε` and `A` is accretive. -/
theorem posDef_approxHermitianShift [Fintype ι] [DecidableEq ι] {ε : ℝ} (hε : 0 < ε)
    {A : Matrix ι ι ℂ} (hA : A.IsAccretive) : (approxHermitianShift ε A).PosDef := by
  rw [approxHermitianShift_def, add_comm]
  exact posDef_real_smul_one_add_posSemidef hε (posSemidef_hermitianPart_of_isAccretive hA)

/-- Regularized block shift `blockScalarHpdSigma α (H_A + ε I) (H_D + ε I)` is HPD whenever
`0 < α`, `0 < ε`, and `A, D` are accretive. -/
theorem posDef_spps1_approxSigma [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {A : Matrix ι ι ℂ} {D : Matrix κ κ ℂ}
    (hA : A.IsAccretive) (hD : D.IsAccretive) :
    (blockScalarHpdSigma α (approxHermitianShift ε A) (approxHermitianShift ε D)).PosDef :=
  posDef_blockScalarHpdSigma hα (posDef_approxHermitianShift hε hA)
    (posDef_approxHermitianShift hε hD)

/-- Block-diagonal shift `D_A = α diag(diag(H_A), diag(H_D))` is HPD when `0 < α` and `A, D` are
strictly accretive. -/
theorem posDef_diagPartialApproxSigma [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α : ℝ} (hα : 0 < α) {A : Matrix ι ι ℂ} {D : Matrix κ κ ℂ}
    (hA : A.IsStrictlyAccretive) (hD : D.IsStrictlyAccretive) :
    (blockScalarHpdSigma α (Matrix.diagonal ((1 / 2 : ℂ) • (A + Aᴴ)).diag)
      (Matrix.diagonal ((1 / 2 : ℂ) • (D + Dᴴ)).diag)).PosDef :=
  posDef_blockScalarHpdSigma hα
    (posDef_diagonal_of_posDef (posDef_hermitianPart_of_isStrictlyAccretive hA))
    (posDef_diagonal_of_posDef (posDef_hermitianPart_of_isStrictlyAccretive hD))

/-- SPPS1 / `D_N` shift `α diag(H_A, diag(H_D + ε I))` is HPD when `0 < α`, `0 < ε`, `A` is PD,
and `D` is accretive. -/
theorem posDef_spps1_diagApproxSigma [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {A : Matrix ι ι ℂ} {D : Matrix κ κ ℂ}
    (hA : A.IsStrictlyAccretive) (hD : D.IsAccretive) :
    (blockScalarHpdSigma α ((1 / 2 : ℂ) • (A + Aᴴ))
      (Matrix.diagonal (approxHermitianShift ε D).diag)).PosDef :=
  posDef_blockScalarHpdSigma hα (posDef_hermitianPart_of_isStrictlyAccretive hA)
    (posDef_diagonal_of_posDef (posDef_approxHermitianShift hε hD))

/-- SPPS2 shift `α diag(diag(H_A), H_D + ε I)` is HPD when `0 < α`, `0 < ε`, `A` is PD, and `D`
is accretive. -/
theorem posDef_spps2_diagApproxSigma [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {A : Matrix ι ι ℂ} {D : Matrix κ κ ℂ}
    (hA : A.IsStrictlyAccretive) (hD : D.IsAccretive) :
    (blockScalarHpdSigma α (Matrix.diagonal ((1 / 2 : ℂ) • (A + Aᴴ)).diag)
      (approxHermitianShift ε D)).PosDef :=
  posDef_blockScalarHpdSigma hα
    (posDef_diagonal_of_posDef (posDef_hermitianPart_of_isStrictlyAccretive hA))
    (posDef_approxHermitianShift hε hD)

end SPPSFactorizationsAndAlgorithms

end Papers.arxiv_2503_02361

end
