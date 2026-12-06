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

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt

import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# The PPS Iterative Method, Shift Similarity, Stationary Splitting, and Specializations

This module formalizes Section 2 (together with the normalized similarity transfer of Section 3)
of Masoudi and Salkuyeh (2026) on the Positive semidefinite/Positive semidefinite Splitting (PPS)
iteration method for solving nonsingular non-Hermitian positive semidefinite linear systems
$\mathcal{A} u = b$.

## Main declarations

- `isAccretive_of_posSemidef`, `isStrictlyAccretive_of_posDef`, `isAccretive_zero`,
  `IsPPSplitting`: positive semidefinite/positive semidefinite splitting
  $\mathcal{A} = \mathcal{P}_1 + \mathcal{P}_2$, built directly on `Matrix.IsAccretive` (PSD) and
  `Matrix.IsStrictlyAccretive` (PD), together with the auxiliary splittings
  $\mathcal{A} = (\Sigma + \mathcal{P}_1) - (\Sigma - \mathcal{P}_2) =
  (\Sigma + \mathcal{P}_2) - (\Sigma - \mathcal{P}_1)$.
- `ppsHalfStep`, `ppsStep`, `ppsIterMatrix`, `ppsConstVec`: the two-step PPS iteration, the
  iteration matrix $\Gamma_{\mathrm{PPS}}$, and elimination of $u^{k+1/2}$.
- `tildeMat`, `tildePlus`, `tildeMinus`: normalized matrices via Mathlib's `CFC.sqrt Sigma`
  ($\Sigma^{1/2}$) and `(CFC.sqrt Sigma)⁻¹` ($\Sigma^{-1/2}$), congruence preservation of
  PSD/PD/Hermitian/skew-Hermitian structure, similarity formulas for $\Gamma_{\mathrm{PPS}}$, and
  spectrum, spectral radius, and eigenvector equivalence.
- `ppsM`, `ppsN`, `ppsPrecond`: stationary matrix splitting
  $\mathcal{A} = \mathcal{M}_{\mathrm{PPS}} - \mathcal{N}_{\mathrm{PPS}}$, preconditioner
  $\mathcal{P}_{\mathrm{PPS}}$, equivalence with `Matrix.splittingStep`, and global convergence
  iff $\rho(\Gamma_{\mathrm{PPS}}) < 1$.
- Section 2 specializations to PHSS, EPSS, SS, HSS, PSS, NSS, and GHSS, and a concrete
  non-Hermitian `Fin 2` witness with non-scalar HPD shift and PSD-not-PD summands.

## Source correspondence

- `NMTA0134.tex` (`arXiv:2503.02361v2`):
  - Section 1: PSD/PD definitions via `Matrix.IsAccretive` and `Matrix.IsStrictlyAccretive`.
  - Section 2, Equations (2)–(3): `IsPPSplitting`, auxiliary splittings, `ppsHalfStep`,
    `ppsStep`.
  - Section 2: PHSS, EPSS, SS, HSS, PSS, NSS, and GHSS specialization theorems.
  - Section 2, Equations (5)–(8): `ppsIterMatrix`, `ppsConstVec`,
    `ppsStep_eq_ppsIterMatrix_mulVec_add`, `tildeMat` (via `CFC.sqrt`), and similarity formulas.
  - Section 2, Equations (9)–(10): `ppsM`, `ppsN`, `ppsPrecond`, `isMatrixSplitting_pps`,
    `ppsIterMatrix_eq_splittingIterMatrix`, `ppsStep_eq_splittingStep`, and
    `forall_tendsto_ppsStep_iff_spectralRadius_lt_one`.
  - Section 3 (normalized similarity): `tildePlus`, `tildeMinus`,
    `ppsIterMatrix_eq_conj_tildePlus_inv_mul_tildeMinus`,
    `spectrum_ppsIterMatrix_eq_spectrum_tilde`, `spectralRadius_ppsIterMatrix_eq_tilde`, and
    `eigenvector_ppsIterMatrix_iff_tilde`.
-/

public section

noncomputable section

open Filter
open scoped ComplexOrder MatrixOrder InnerProductSpace Matrix

namespace Papers.arxiv_2503_02361

section CorePositivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma real_smul_two_eq (A : Matrix ι ι ℂ) : ((2 : ℝ) • A) = (2 : ℂ) • A := by
  ext i j; simp

omit [Fintype ι] [DecidableEq ι] in
private lemma real_smul_half_eq (A : Matrix ι ι ℂ) : ((1 / 2 : ℝ) • A) = (1 / 2 : ℂ) • A := by
  ext i j; simp

private lemma inv_smul_matrix {c : ℂ} (hc : c ≠ 0) (X : Matrix ι ι ℂ) :
    (c • X)⁻¹ = c⁻¹ • X⁻¹ := by
  by_cases hX : IsUnit X
  · exact Matrix.inv_eq_right_inv (by
      rw [_root_.smul_mul_smul_comm, mul_inv_cancel₀ hc,
        Matrix.mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX), one_smul])
  · have hnotX : ¬ IsUnit X.det := mt X.isUnit_iff_isUnit_det.mpr hX
    have hdet0 : X.det = 0 := by by_contra hne; exact hnotX (Ne.isUnit hne)
    rw [Matrix.nonsing_inv_apply_not_isUnit X hnotX, Matrix.nonsing_inv_apply_not_isUnit (c • X)
      (by rw [Matrix.det_smul, hdet0, mul_zero]; exact not_isUnit_zero), smul_zero]

private lemma isUnit_smul_of_ne_zero {c : ℂ} (hc : c ≠ 0) {X : Matrix ι ι ℂ} (hX : IsUnit X) :
    IsUnit (c • X) :=
  isUnit_iff_exists_inv.mpr ⟨c⁻¹ • X⁻¹, by
    rw [_root_.smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX)]⟩

/-- Every Hermitian positive semidefinite matrix is accretive (PSD in the paper's sense). -/
theorem isAccretive_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : A.IsAccretive := by
  rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose, hA.isHermitian.eq]; exact hA.add hA

/-- Every Hermitian positive definite matrix is strictly accretive (PD in the paper's sense). -/
theorem isStrictlyAccretive_of_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    A.IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, hA.isHermitian.eq]; exact hA.add hA

/-- A Hermitian matrix is positive semidefinite iff it is accretive. -/
theorem isHermitian_posSemidef_iff_isAccretive {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.PosSemidef ↔ A.IsAccretive := by
  rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose, hA.eq, ← two_smul ℂ A,
    ← real_smul_two_eq]
  refine ⟨fun h ↦ h.smul (by positivity : (0 : ℝ) ≤ 2), fun h ↦ ?_⟩
  simpa [smul_smul] using h.smul (by positivity : (0 : ℝ) ≤ 1 / 2)

/-- A Hermitian matrix is positive definite iff it is strictly accretive. -/
theorem isHermitian_posDef_iff_isStrictlyAccretive {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.PosDef ↔ A.IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, hA.eq, ← two_smul ℂ A,
    ← real_smul_two_eq]
  refine ⟨fun h ↦ h.smul (by positivity : (0 : ℝ) < 2), fun h ↦ ?_⟩
  simpa [smul_smul] using h.smul (by positivity : (0 : ℝ) < 1 / 2)

/-- The zero matrix is accretive. -/
theorem isAccretive_zero : (0 : Matrix ι ι ℂ).IsAccretive := by
  rw [Matrix.isAccretive_iff]; intro x; simp

/-- The identity matrix is strictly accretive. -/
theorem isStrictlyAccretive_one : (1 : Matrix ι ι ℂ).IsStrictlyAccretive :=
  isStrictlyAccretive_of_posDef Matrix.PosDef.one

/-- The identity matrix is accretive. -/
theorem isAccretive_one : (1 : Matrix ι ι ℂ).IsAccretive := isStrictlyAccretive_one.isAccretive

/-- The sum of two accretive matrices is accretive. -/
theorem isAccretive_add {A B : Matrix ι ι ℂ} (hA : A.IsAccretive) (hB : B.IsAccretive) :
    (A + B).IsAccretive := by
  rw [Matrix.isAccretive_iff] at hA hB ⊢; intro x
  rw [map_add, LinearMap.add_apply, inner_add_right, map_add]; exact add_nonneg (hA x) (hB x)

/-- The sum of a strictly accretive matrix and an accretive matrix is strictly accretive. -/
theorem isStrictlyAccretive_add_isAccretive {A B : Matrix ι ι ℂ} (hA : A.IsStrictlyAccretive)
    (hB : B.IsAccretive) : (A + B).IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff] at hA ⊢; rw [Matrix.isAccretive_iff] at hB
  intro x hx; rw [map_add, LinearMap.add_apply, inner_add_right, map_add]
  exact add_pos_of_pos_of_nonneg (hA x hx) (hB x)

/-- The sum of an accretive matrix and a strictly accretive matrix is strictly accretive. -/
theorem isAccretive_add_isStrictlyAccretive {A B : Matrix ι ι ℂ} (hA : A.IsAccretive)
    (hB : B.IsStrictlyAccretive) : (A + B).IsStrictlyAccretive :=
  add_comm A B ▸ isStrictlyAccretive_add_isAccretive hB hA

/-- Conjugate transposition preserves accretivity. -/
theorem isAccretive_conjTranspose {A : Matrix ι ι ℂ} (hA : A.IsAccretive) : Aᴴ.IsAccretive := by
  rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose, Matrix.conjTranspose_conjTranspose,
    add_comm]
  exact Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp hA

/-- Conjugate transposition preserves and reflects accretivity. -/
theorem isAccretive_conjTranspose_iff {A : Matrix ι ι ℂ} :
    Aᴴ.IsAccretive ↔ A.IsAccretive :=
  ⟨fun h ↦ by simpa using isAccretive_conjTranspose h, isAccretive_conjTranspose⟩

/-- Conjugate transposition preserves strict accretivity. -/
theorem isStrictlyAccretive_conjTranspose {A : Matrix ι ι ℂ} (hA : A.IsStrictlyAccretive) :
    Aᴴ.IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, Matrix.conjTranspose_conjTranspose,
    add_comm]
  exact Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hA

/-- Conjugate transposition preserves and reflects strict accretivity. -/
theorem isStrictlyAccretive_conjTranspose_iff {A : Matrix ι ι ℂ} :
    Aᴴ.IsStrictlyAccretive ↔ A.IsStrictlyAccretive :=
  ⟨fun h ↦ by simpa using isStrictlyAccretive_conjTranspose h, isStrictlyAccretive_conjTranspose⟩

/-- Every skew-Hermitian matrix is accretive. -/
theorem isAccretive_of_skewHermitian {S : Matrix ι ι ℂ} (hS : Sᴴ = -S) : S.IsAccretive := by
  rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose, hS, add_neg_cancel]
  exact Matrix.PosSemidef.zero

/-- Nonnegative real scaling preserves accretivity. -/
theorem isAccretive_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) {A : Matrix ι ι ℂ}
    (hA : A.IsAccretive) : ((r : ℂ) • A).IsAccretive := by
  rw [Matrix.isAccretive_iff] at hA ⊢; intro x
  have hre : RCLike.re ((r : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ) =
      r * RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ := RCLike.re_ofReal_mul r _
  rw [map_smul, LinearMap.smul_apply, inner_smul_right, hre]
  exact mul_nonneg hr (hA x)

/-- Strictly positive real scaling preserves strict accretivity. -/
theorem isStrictlyAccretive_smul_of_pos {r : ℝ} (hr : 0 < r) {A : Matrix ι ι ℂ}
    (hA : A.IsStrictlyAccretive) : ((r : ℂ) • A).IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff] at hA ⊢; intro x hx
  have hre : RCLike.re ((r : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ) =
      r * RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ := RCLike.re_ofReal_mul r _
  rw [map_smul, LinearMap.smul_apply, inner_smul_right, hre]
  exact mul_pos hr (hA x hx)

/-- If `Sigma` is HPD and `P` is accretive, then `Sigma + P` is strictly accretive. -/
theorem isStrictlyAccretive_posDef_add_isAccretive {Sigma P : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP : P.IsAccretive) : (Sigma + P).IsStrictlyAccretive :=
  isStrictlyAccretive_add_isAccretive (isStrictlyAccretive_of_posDef hSigma) hP

/-- If `Sigma` is HPD and `P` is accretive, then `Sigma + P` is invertible. -/
theorem isUnit_posDef_add_isAccretive {Sigma P : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP : P.IsAccretive) : IsUnit (Sigma + P) :=
  (isStrictlyAccretive_posDef_add_isAccretive hSigma hP).isUnit

end CorePositivity

section PPSplitting

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(P₁, P₂)` is a Positive semidefinite/Positive semidefinite (PP) splitting of `A` if
`A = P₁ + P₂` and both `P₁` and `P₂` are accretive (PSD). -/
def IsPPSplitting (A P₁ P₂ : Matrix ι ι ℂ) : Prop :=
  A = P₁ + P₂ ∧ P₁.IsAccretive ∧ P₂.IsAccretive

/-- Definitional unfolding of `IsPPSplitting`. -/
theorem isPPSplitting_def (A P₁ P₂ : Matrix ι ι ℂ) :
    IsPPSplitting A P₁ P₂ ↔ A = P₁ + P₂ ∧ P₁.IsAccretive ∧ P₂.IsAccretive := by rfl

/-- Characterization of `IsPPSplitting`. -/
@[grind =] theorem isPPSplitting_iff {A P₁ P₂ : Matrix ι ι ℂ} :
    IsPPSplitting A P₁ P₂ ↔ A = P₁ + P₂ ∧ P₁.IsAccretive ∧ P₂.IsAccretive := by rfl

/-- A PP splitting satisfies `A = P₁ + P₂`. -/
theorem IsPPSplitting.eq_add {A P₁ P₂ : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂) :
    A = P₁ + P₂ := h.1

/-- The first summand `P₁` in a PP splitting is accretive. -/
theorem IsPPSplitting.isAccretive_left {A P₁ P₂ : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂) :
    P₁.IsAccretive := h.2.1

/-- The second summand `P₂` in a PP splitting is accretive. -/
theorem IsPPSplitting.isAccretive_right {A P₁ P₂ : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂) :
    P₂.IsAccretive := h.2.2

/-- Symmetry of PP splittings: if `(P₁, P₂)` is a PP splitting of `A`, so is `(P₂, P₁)`. -/
theorem IsPPSplitting.symm {A P₁ P₂ : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂) :
    IsPPSplitting A P₂ P₁ :=
  ⟨h.eq_add.trans (add_comm P₁ P₂), h.isAccretive_right, h.isAccretive_left⟩

/-- If `A` admits a PP splitting, then `A` is accretive. -/
theorem IsPPSplitting.isAccretive {A P₁ P₂ : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂) :
    A.IsAccretive := h.eq_add ▸ isAccretive_add h.isAccretive_left h.isAccretive_right

/-- For a PP splitting `(P₁, P₂)` and HPD shift `Sigma`, `Sigma + P₁` is invertible. -/
theorem IsPPSplitting.isUnit_add_left {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) : IsUnit (Sigma + P₁) :=
  isUnit_posDef_add_isAccretive hSigma h.isAccretive_left

/-- For a PP splitting `(P₁, P₂)` and HPD shift `Sigma`, `Sigma + P₂` is invertible. -/
theorem IsPPSplitting.isUnit_add_right {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) : IsUnit (Sigma + P₂) :=
  isUnit_posDef_add_isAccretive hSigma h.isAccretive_right

/-- First auxiliary splitting identity `A = (Sigma + P₁) - (Sigma - P₂)`. -/
theorem IsPPSplitting.eq_sub_left {A P₁ P₂ : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂)
    (Sigma : Matrix ι ι ℂ) : A = (Sigma + P₁) - (Sigma - P₂) := by
  rw [h.eq_add]; abel

/-- Second auxiliary splitting identity `A = (Sigma + P₂) - (Sigma - P₁)`. -/
theorem IsPPSplitting.eq_sub_right {A P₁ P₂ : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂)
    (Sigma : Matrix ι ι ℂ) : A = (Sigma + P₂) - (Sigma - P₁) := by
  rw [h.eq_add, add_comm P₁ P₂]; abel

/-- First auxiliary `Matrix.IsMatrixSplitting` associated with the half-step of PPS. -/
theorem IsPPSplitting.isMatrixSplitting_left {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) :
    A.IsMatrixSplitting (Sigma + P₁) (Sigma - P₂) :=
  A.isMatrixSplitting_iff.mpr ⟨h.isUnit_add_left hSigma, h.eq_sub_left Sigma⟩

/-- Second auxiliary `Matrix.IsMatrixSplitting` associated with the full step of PPS. -/
theorem IsPPSplitting.isMatrixSplitting_right {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) :
    A.IsMatrixSplitting (Sigma + P₂) (Sigma - P₁) :=
  A.isMatrixSplitting_iff.mpr ⟨h.isUnit_add_right hSigma, h.eq_sub_right Sigma⟩

end PPSplitting

section Iteration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Half-step map `u ↦ (Sigma + P₁)⁻¹ *ᵥ ((Sigma - P₂) *ᵥ u + b)` of the PPS iteration. -/
noncomputable def ppsHalfStep (Sigma P₁ P₂ : Matrix ι ι ℂ) (b u : ι → ℂ) : ι → ℂ :=
  (Sigma + P₁)⁻¹ *ᵥ ((Sigma - P₂) *ᵥ u + b)

/-- Definitional formula for `ppsHalfStep`. -/
theorem ppsHalfStep_def (Sigma P₁ P₂ : Matrix ι ι ℂ) (b u : ι → ℂ) :
    ppsHalfStep Sigma P₁ P₂ b u = (Sigma + P₁)⁻¹ *ᵥ ((Sigma - P₂) *ᵥ u + b) := by rfl

/-- Evaluating `ppsHalfStep` at `u = 0` yields `(Sigma + P₁)⁻¹ *ᵥ b`. -/
@[simp, grind =] theorem ppsHalfStep_zero_vec (Sigma P₁ P₂ : Matrix ι ι ℂ) (b : ι → ℂ) :
    ppsHalfStep Sigma P₁ P₂ b 0 = (Sigma + P₁)⁻¹ *ᵥ b := by simp [ppsHalfStep_def]

/-- `ppsHalfStep` agrees with `Matrix.splittingStep (Sigma + P₁) (Sigma - P₂)`. -/
theorem ppsHalfStep_eq_splittingStep (Sigma P₁ P₂ : Matrix ι ι ℂ) (b u : ι → ℂ) :
    ppsHalfStep Sigma P₁ P₂ b u = Matrix.splittingStep (Sigma + P₁) (Sigma - P₂) b u := by
  rw [ppsHalfStep_def, Matrix.splittingStep_def]

/-- Full-step map `u ↦ (Sigma + P₂)⁻¹ *ᵥ ((Sigma - P₁) *ᵥ ppsHalfStep Sigma P₁ P₂ b u + b)`
of the PPS iteration. -/
noncomputable def ppsStep (Sigma P₁ P₂ : Matrix ι ι ℂ) (b u : ι → ℂ) : ι → ℂ :=
  (Sigma + P₂)⁻¹ *ᵥ ((Sigma - P₁) *ᵥ ppsHalfStep Sigma P₁ P₂ b u + b)

/-- Definitional formula for `ppsStep`. -/
theorem ppsStep_def (Sigma P₁ P₂ : Matrix ι ι ℂ) (b u : ι → ℂ) :
    ppsStep Sigma P₁ P₂ b u =
      (Sigma + P₂)⁻¹ *ᵥ ((Sigma - P₁) *ᵥ ppsHalfStep Sigma P₁ P₂ b u + b) := by rfl

/-- `ppsStep` as the composition of the two auxiliary `Matrix.splittingStep` maps. -/
theorem ppsStep_eq_splittingStep_comp (Sigma P₁ P₂ : Matrix ι ι ℂ) (b u : ι → ℂ) :
    ppsStep Sigma P₁ P₂ b u =
      Matrix.splittingStep (Sigma + P₂) (Sigma - P₁) b
        (Matrix.splittingStep (Sigma + P₁) (Sigma - P₂) b u) := by
  rw [ppsStep_def, ppsHalfStep_def]; simp only [Matrix.splittingStep_def]

/-- The PPS iteration matrix `(Sigma + P₂)⁻¹ * (Sigma - P₁) * (Sigma + P₁)⁻¹ * (Sigma - P₂)`. -/
noncomputable def ppsIterMatrix (Sigma P₁ P₂ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Sigma + P₂)⁻¹ * (Sigma - P₁) * (Sigma + P₁)⁻¹ * (Sigma - P₂)

/-- Definitional formula for `ppsIterMatrix`. -/
theorem ppsIterMatrix_def (Sigma P₁ P₂ : Matrix ι ι ℂ) :
    ppsIterMatrix Sigma P₁ P₂ =
      (Sigma + P₂)⁻¹ * (Sigma - P₁) * (Sigma + P₁)⁻¹ * (Sigma - P₂) := by rfl

/-- Parenthesized two-factor association of `ppsIterMatrix`. -/
theorem ppsIterMatrix_eq_assoc (Sigma P₁ P₂ : Matrix ι ι ℂ) :
    ppsIterMatrix Sigma P₁ P₂ =
      ((Sigma + P₂)⁻¹ * (Sigma - P₁)) * ((Sigma + P₁)⁻¹ * (Sigma - P₂)) := by
  simp only [ppsIterMatrix_def, Matrix.mul_assoc]

/-- `ppsIterMatrix` is the product of the two auxiliary `Matrix.splittingIterMatrix` matrices. -/
theorem ppsIterMatrix_eq_mul_splittingIterMatrix (Sigma P₁ P₂ : Matrix ι ι ℂ) :
    ppsIterMatrix Sigma P₁ P₂ =
      Matrix.splittingIterMatrix (Sigma + P₂) (Sigma - P₁) *
        Matrix.splittingIterMatrix (Sigma + P₁) (Sigma - P₂) := by
  simp only [ppsIterMatrix_eq_assoc, Matrix.splittingIterMatrix_def]

/-- Constant affine vector `2 • ((Sigma + P₂)⁻¹ *ᵥ (Sigma *ᵥ ((Sigma + P₁)⁻¹ *ᵥ b)))`
of the eliminated PPS iteration. -/
noncomputable def ppsConstVec (Sigma P₁ P₂ : Matrix ι ι ℂ) (b : ι → ℂ) : ι → ℂ :=
  (2 : ℂ) • ((Sigma + P₂)⁻¹ *ᵥ (Sigma *ᵥ ((Sigma + P₁)⁻¹ *ᵥ b)))

/-- Definitional formula for `ppsConstVec`. -/
theorem ppsConstVec_def (Sigma P₁ P₂ : Matrix ι ι ℂ) (b : ι → ℂ) :
    ppsConstVec Sigma P₁ P₂ b =
      (2 : ℂ) • ((Sigma + P₂)⁻¹ *ᵥ (Sigma *ᵥ ((Sigma + P₁)⁻¹ *ᵥ b))) := by rfl

/-- Evaluating `ppsConstVec` at `b = 0` yields `0`. -/
@[simp, grind =] theorem ppsConstVec_zero (Sigma P₁ P₂ : Matrix ι ι ℂ) :
    ppsConstVec Sigma P₁ P₂ 0 = 0 := by simp [ppsConstVec_def]

/-- Elimination of `u^{k+1/2}` under `IsUnit (Sigma + P₁)`. -/
theorem ppsStep_eq_ppsIterMatrix_mulVec_add_of_isUnit {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hU₁ : IsUnit (Sigma + P₁)) (b u : ι → ℂ) :
    ppsStep Sigma P₁ P₂ b u = ppsIterMatrix Sigma P₁ P₂ *ᵥ u + ppsConstVec Sigma P₁ P₂ b := by
  have hdet₁ : IsUnit (Sigma + P₁).det := (Sigma + P₁).isUnit_iff_isUnit_det.mp hU₁
  have hsum : (Sigma - P₁) * (Sigma + P₁)⁻¹ + 1 = ((2 : ℂ) • Sigma) * (Sigma + P₁)⁻¹ := by
    have htwo : (Sigma - P₁) + (Sigma + P₁) = (2 : ℂ) • Sigma := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    nth_rw 1 [← Matrix.mul_nonsing_inv (Sigma + P₁) hdet₁]; rw [← Matrix.add_mul, htwo]
  have h1 : (Sigma - P₁) *ᵥ ((Sigma + P₁)⁻¹ *ᵥ ((Sigma - P₂) *ᵥ u + b)) + b =
      ((Sigma - P₁) * (Sigma + P₁)⁻¹) *ᵥ ((Sigma - P₂) *ᵥ u) +
        ((Sigma - P₁) * (Sigma + P₁)⁻¹ + 1) *ᵥ b := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_add, add_assoc, Matrix.add_mulVec, Matrix.one_mulVec]
  have hconst : ((Sigma + P₂)⁻¹ * (((2 : ℂ) • Sigma) * (Sigma + P₁)⁻¹)) *ᵥ b =
      ppsConstVec Sigma P₁ P₂ b := by
    rw [ppsConstVec_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [ppsStep_def, ppsHalfStep_def, h1, hsum, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconst, ppsIterMatrix_def]
  simp only [Matrix.mul_assoc]

/-- Elimination of `u^{k+1/2}` for an HPD shift `Sigma` and accretive `P₁`:
`ppsStep Sigma P₁ P₂ b u = ppsIterMatrix Sigma P₁ P₂ *ᵥ u + ppsConstVec Sigma P₁ P₂ b`. -/
theorem ppsStep_eq_ppsIterMatrix_mulVec_add {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive) (b u : ι → ℂ) :
    ppsStep Sigma P₁ P₂ b u = ppsIterMatrix Sigma P₁ P₂ *ᵥ u + ppsConstVec Sigma P₁ P₂ b :=
  ppsStep_eq_ppsIterMatrix_mulVec_add_of_isUnit (isUnit_posDef_add_isAccretive hSigma hP₁) b u

/-- Evaluating `ppsStep` at `u = 0` yields `ppsConstVec` when `Sigma` is HPD and `P₁` is
accretive. -/
theorem ppsStep_zero_vec {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (b : ι → ℂ) :
    ppsStep Sigma P₁ P₂ b 0 = ppsConstVec Sigma P₁ P₂ b := by
  rw [ppsStep_eq_ppsIterMatrix_mulVec_add hSigma hP₁, Matrix.mulVec_zero, zero_add]

end Iteration

section ShiftSimilarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isUnit_cfcSqrt {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) :
    IsUnit (CFC.sqrt Sigma) :=
  hSigma.isStrictlyPositive.isUnit_cfcSqrt Sigma

private lemma posSemidef_inv_cfcSqrt (Sigma : Matrix ι ι ℂ) :
    ((CFC.sqrt Sigma)⁻¹).PosSemidef :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Sigma)).inv

private lemma isHermitian_inv_cfcSqrt (Sigma : Matrix ι ι ℂ) :
    ((CFC.sqrt Sigma)⁻¹).IsHermitian :=
  (posSemidef_inv_cfcSqrt Sigma).isHermitian

private lemma isUnit_inv_cfcSqrt {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) :
    IsUnit ((CFC.sqrt Sigma)⁻¹) :=
  Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_cfcSqrt hSigma)

private lemma inv_cfcSqrt_mul_cfcSqrt {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) :
    (CFC.sqrt Sigma)⁻¹ * CFC.sqrt Sigma = 1 :=
  Matrix.nonsing_inv_mul _
    ((CFC.sqrt Sigma).isUnit_iff_isUnit_det.mp (hSigma.isStrictlyPositive.isUnit_cfcSqrt Sigma))

private lemma cfcSqrt_mul_inv_cfcSqrt {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) :
    CFC.sqrt Sigma * (CFC.sqrt Sigma)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((CFC.sqrt Sigma).isUnit_iff_isUnit_det.mp (hSigma.isStrictlyPositive.isUnit_cfcSqrt Sigma))

private lemma inv_cfcSqrt_mul_inv_cfcSqrt {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) :
    (CFC.sqrt Sigma)⁻¹ * (CFC.sqrt Sigma)⁻¹ = Sigma⁻¹ := by
  rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self Sigma hSigma.posSemidef.nonneg]

private lemma inv_cfcSqrt_mul_self_mul_inv_cfcSqrt {Sigma : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) :
    (CFC.sqrt Sigma)⁻¹ * Sigma * (CFC.sqrt Sigma)⁻¹ = 1 := by
  calc (CFC.sqrt Sigma)⁻¹ * Sigma * (CFC.sqrt Sigma)⁻¹
      = (CFC.sqrt Sigma)⁻¹ * (CFC.sqrt Sigma * CFC.sqrt Sigma) * (CFC.sqrt Sigma)⁻¹ := by
        rw [CFC.sqrt_mul_sqrt_self Sigma hSigma.posSemidef.nonneg]
    _ = ((CFC.sqrt Sigma)⁻¹ * CFC.sqrt Sigma) * (CFC.sqrt Sigma * (CFC.sqrt Sigma)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [inv_cfcSqrt_mul_cfcSqrt hSigma, cfcSqrt_mul_inv_cfcSqrt hSigma, Matrix.one_mul]

private lemma isAccretive_congr_inv_cfcSqrt {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P : Matrix ι ι ℂ) :
    P.IsAccretive ↔ ((CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹).IsAccretive := by
  rw [Matrix.isAccretive_iff_dotProduct, Matrix.isAccretive_iff_dotProduct]
  let H : Matrix ι ι ℂ := (CFC.sqrt Sigma)⁻¹
  have hHh : H.IsHermitian := isHermitian_inv_cfcSqrt Sigma
  have hquad (v : ι → ℂ) : star v ⬝ᵥ (H * P * H) *ᵥ v = star (H *ᵥ v) ⬝ᵥ P *ᵥ (H *ᵥ v) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec, hHh.eq]
  refine ⟨fun hP v ↦ hquad v ▸ hP (H *ᵥ v), fun hHPH v ↦ ?_⟩
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp (isUnit_inv_cfcSqrt hSigma)
  have hv : H *ᵥ (H⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
  have hval := hHPH (H⁻¹ *ᵥ v); rwa [hquad, hv] at hval

private lemma isStrictlyAccretive_congr_inv_cfcSqrt {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P : Matrix ι ι ℂ) :
    P.IsStrictlyAccretive ↔ ((CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹).IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff_dotProduct, Matrix.isStrictlyAccretive_iff_dotProduct]
  let H : Matrix ι ι ℂ := (CFC.sqrt Sigma)⁻¹
  have hHh : H.IsHermitian := isHermitian_inv_cfcSqrt Sigma
  have hinj : Function.Injective H.mulVec :=
    Matrix.mulVec_injective_of_isUnit (isUnit_inv_cfcSqrt hSigma)
  have hquad (v : ι → ℂ) : star v ⬝ᵥ (H * P * H) *ᵥ v = star (H *ᵥ v) ⬝ᵥ P *ᵥ (H *ᵥ v) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec, hHh.eq]
  refine ⟨fun hP v hv ↦ ?_, fun hHPH v hv ↦ ?_⟩
  · rw [hquad]; exact hP (H *ᵥ v) fun h0 ↦ hv (hinj (h0.trans (Matrix.mulVec_zero H).symm))
  · have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp (isUnit_inv_cfcSqrt hSigma)
    have hv' : H *ᵥ (H⁻¹ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
    have hinv_ne : H⁻¹ *ᵥ v ≠ 0 := fun h0 ↦ hv (by rw [← hv', h0, Matrix.mulVec_zero])
    have hval := hHPH (H⁻¹ *ᵥ v) hinv_ne; rwa [hquad, hv'] at hval

private lemma posDef_congr_inv_cfcSqrt {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P : Matrix ι ι ℂ) : P.PosDef ↔ ((CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹).PosDef := by
  have heq : (CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹ =
      star ((CFC.sqrt Sigma)⁻¹) * P * (CFC.sqrt Sigma)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, (isHermitian_inv_cfcSqrt Sigma).eq]
  rw [heq]; exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (isUnit_inv_cfcSqrt hSigma)).symm

private lemma posSemidef_congr_inv_cfcSqrt {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P : Matrix ι ι ℂ) :
    P.PosSemidef ↔ ((CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹).PosSemidef := by
  have heq : (CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹ =
      star ((CFC.sqrt Sigma)⁻¹) * P * (CFC.sqrt Sigma)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, (isHermitian_inv_cfcSqrt Sigma).eq]
  rw [heq]
  exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff (isUnit_inv_cfcSqrt hSigma)).symm

private lemma isHermitian_congr_inv_cfcSqrt {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P : Matrix ι ι ℂ) :
    P.IsHermitian ↔ ((CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹).IsHermitian := by
  have hmul : ((CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹)ᴴ =
      (CFC.sqrt Sigma)⁻¹ * Pᴴ * (CFC.sqrt Sigma)⁻¹ := by
    simp only [Matrix.conjTranspose_mul, (isHermitian_inv_cfcSqrt Sigma).eq, Matrix.mul_assoc]
  refine ⟨fun hP ↦ ?_, fun hHPH ↦ ?_⟩
  · change ((CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹)ᴴ =
        (CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹
    rw [hmul, hP.eq]
  · have hHPH' : ((CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹)ᴴ =
        (CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹ := hHPH.eq
    rw [hmul] at hHPH'
    have hconj := congrArg (fun X ↦ CFC.sqrt Sigma * X * CFC.sqrt Sigma) hHPH'
    simp only [← Matrix.mul_assoc, cfcSqrt_mul_inv_cfcSqrt hSigma, Matrix.one_mul] at hconj
    simp only [Matrix.mul_assoc, inv_cfcSqrt_mul_cfcSqrt hSigma, Matrix.mul_one] at hconj
    exact hconj

private lemma skewHermitian_congr_inv_cfcSqrt {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P : Matrix ι ι ℂ) :
    Pᴴ = -P ↔ ((CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹)ᴴ =
      -((CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹) := by
  have hmul : ((CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹)ᴴ =
      (CFC.sqrt Sigma)⁻¹ * Pᴴ * (CFC.sqrt Sigma)⁻¹ := by
    simp only [Matrix.conjTranspose_mul, (isHermitian_inv_cfcSqrt Sigma).eq, Matrix.mul_assoc]
  rw [hmul]
  refine ⟨fun hP ↦ by rw [hP, Matrix.mul_neg, Matrix.neg_mul], fun hHPH ↦ ?_⟩
  have hconj := congrArg (fun X ↦ CFC.sqrt Sigma * X * CFC.sqrt Sigma) hHPH
  simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
    cfcSqrt_mul_inv_cfcSqrt hSigma, Matrix.one_mul] at hconj
  simp only [Matrix.mul_assoc, inv_cfcSqrt_mul_cfcSqrt hSigma, Matrix.mul_one] at hconj
  exact hconj

/-- Normalized matrix `tildeMat Sigma P := (CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹`. -/
noncomputable def tildeMat (Sigma P : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹

/-- Definitional formula for `tildeMat`. -/
theorem tildeMat_def (Sigma P : Matrix ι ι ℂ) :
    tildeMat Sigma P = (CFC.sqrt Sigma)⁻¹ * P * (CFC.sqrt Sigma)⁻¹ := by rfl

/-- `tildeMat Sigma 0 = 0`. -/
@[simp, grind =] theorem tildeMat_zero (Sigma : Matrix ι ι ℂ) : tildeMat Sigma 0 = 0 := by
  simp [tildeMat_def]

/-- `tildeMat` is additive in its second argument. -/
theorem tildeMat_add (Sigma P₁ P₂ : Matrix ι ι ℂ) :
    tildeMat Sigma (P₁ + P₂) = tildeMat Sigma P₁ + tildeMat Sigma P₂ := by
  simp [tildeMat_def, Matrix.mul_add, Matrix.add_mul]

/-- `tildeMat` is homogeneous in its second argument. -/
theorem tildeMat_smul (Sigma : Matrix ι ι ℂ) (c : ℂ) (P : Matrix ι ι ℂ) :
    tildeMat Sigma (c • P) = c • tildeMat Sigma P := by simp [tildeMat_def]

/-- `tildeMat` commutes with conjugate transposition. -/
@[simp, grind =] theorem tildeMat_conjTranspose (Sigma P : Matrix ι ι ℂ) :
    (tildeMat Sigma P)ᴴ = tildeMat Sigma Pᴴ := by
  simp only [tildeMat_def, Matrix.conjTranspose_mul, (isHermitian_inv_cfcSqrt Sigma).eq,
    Matrix.mul_assoc]

/-- For HPD `Sigma`, `tildeMat Sigma Sigma = 1`. -/
theorem tildeMat_self {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) :
    tildeMat Sigma Sigma = 1 := inv_cfcSqrt_mul_self_mul_inv_cfcSqrt hSigma

/-- For HPD `Sigma`, `tildeMat Sigma 1 = Sigma⁻¹`. -/
theorem tildeMat_one {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) :
    tildeMat Sigma 1 = Sigma⁻¹ := by
  rw [tildeMat_def, Matrix.mul_one, inv_cfcSqrt_mul_inv_cfcSqrt hSigma]

/-- Product formula `tildeMat Sigma A * tildeMat Sigma B = tildeMat Sigma (A * Sigma⁻¹ * B)`
for HPD `Sigma`. -/
theorem tildeMat_mul {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) (A B : Matrix ι ι ℂ) :
    tildeMat Sigma A * tildeMat Sigma B = tildeMat Sigma (A * Sigma⁻¹ * B) := by
  simp only [tildeMat_def, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((CFC.sqrt Sigma)⁻¹) ((CFC.sqrt Sigma)⁻¹),
    inv_cfcSqrt_mul_inv_cfcSqrt hSigma]

/-- `(tildeMat Sigma P).IsAccretive ↔ P.IsAccretive` when `Sigma` is HPD. -/
theorem isAccretive_tildeMat_iff {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P : Matrix ι ι ℂ) : (tildeMat Sigma P).IsAccretive ↔ P.IsAccretive := by
  rw [tildeMat_def]; exact (isAccretive_congr_inv_cfcSqrt hSigma P).symm

/-- `(tildeMat Sigma P).IsStrictlyAccretive ↔ P.IsStrictlyAccretive` when `Sigma` is HPD. -/
theorem isStrictlyAccretive_tildeMat_iff {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P : Matrix ι ι ℂ) : (tildeMat Sigma P).IsStrictlyAccretive ↔ P.IsStrictlyAccretive := by
  rw [tildeMat_def]; exact (isStrictlyAccretive_congr_inv_cfcSqrt hSigma P).symm

/-- `(tildeMat Sigma P).PosDef ↔ P.PosDef` when `Sigma` is HPD. -/
theorem posDef_tildeMat_iff {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) (P : Matrix ι ι ℂ) :
    (tildeMat Sigma P).PosDef ↔ P.PosDef := by
  rw [tildeMat_def]; exact (posDef_congr_inv_cfcSqrt hSigma P).symm

/-- `(tildeMat Sigma P).PosSemidef ↔ P.PosSemidef` when `Sigma` is HPD. -/
theorem posSemidef_tildeMat_iff {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P : Matrix ι ι ℂ) : (tildeMat Sigma P).PosSemidef ↔ P.PosSemidef := by
  rw [tildeMat_def]; exact (posSemidef_congr_inv_cfcSqrt hSigma P).symm

/-- `(tildeMat Sigma P).IsHermitian ↔ P.IsHermitian` when `Sigma` is HPD. -/
theorem isHermitian_tildeMat_iff {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P : Matrix ι ι ℂ) : (tildeMat Sigma P).IsHermitian ↔ P.IsHermitian := by
  rw [tildeMat_def]; exact (isHermitian_congr_inv_cfcSqrt hSigma P).symm

/-- `(tildeMat Sigma P)ᴴ = -(tildeMat Sigma P) ↔ Pᴴ = -P` when `Sigma` is HPD. -/
theorem skewHermitian_tildeMat_iff {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P : Matrix ι ι ℂ) : (tildeMat Sigma P)ᴴ = -(tildeMat Sigma P) ↔ Pᴴ = -P := by
  rw [tildeMat_def]; exact (skewHermitian_congr_inv_cfcSqrt hSigma P).symm

/-- Product `(1 + tildeMat Sigma P₁) * (1 + tildeMat Sigma P₂)`. -/
noncomputable def tildePlus (Sigma P₁ P₂ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 + tildeMat Sigma P₁) * (1 + tildeMat Sigma P₂)

/-- Definitional formula for `tildePlus`. -/
theorem tildePlus_def (Sigma P₁ P₂ : Matrix ι ι ℂ) :
    tildePlus Sigma P₁ P₂ = (1 + tildeMat Sigma P₁) * (1 + tildeMat Sigma P₂) := by rfl

/-- Product `(1 - tildeMat Sigma P₁) * (1 - tildeMat Sigma P₂)`. -/
noncomputable def tildeMinus (Sigma P₁ P₂ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 - tildeMat Sigma P₁) * (1 - tildeMat Sigma P₂)

/-- Definitional formula for `tildeMinus`. -/
theorem tildeMinus_def (Sigma P₁ P₂ : Matrix ι ι ℂ) :
    tildeMinus Sigma P₁ P₂ = (1 - tildeMat Sigma P₁) * (1 - tildeMat Sigma P₂) := by rfl

/-- `1 + tildeMat Sigma P` is invertible when `Sigma` is HPD and `P` is accretive. -/
theorem isUnit_one_add_tildeMat {Sigma P : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP : P.IsAccretive) : IsUnit (1 + tildeMat Sigma P) :=
  ((isAccretive_tildeMat_iff hSigma P).mpr hP).isUnit_one_add

/-- `tildePlus Sigma P₁ P₂` is invertible when `Sigma` is HPD and `P₁, P₂` are accretive. -/
theorem isUnit_tildePlus {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) : IsUnit (tildePlus Sigma P₁ P₂) := by
  rw [tildePlus_def]
  exact (isUnit_one_add_tildeMat hSigma hP₁).mul (isUnit_one_add_tildeMat hSigma hP₂)

/-- Similarity formula
`1 + tildeMat Sigma P = (CFC.sqrt Sigma)⁻¹ * (Sigma + P) * (CFC.sqrt Sigma)⁻¹` for HPD `Sigma`. -/
theorem one_add_tildeMat_eq {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) (P : Matrix ι ι ℂ) :
    1 + tildeMat Sigma P = (CFC.sqrt Sigma)⁻¹ * (Sigma + P) * (CFC.sqrt Sigma)⁻¹ := by
  rw [Matrix.mul_add, Matrix.add_mul, inv_cfcSqrt_mul_self_mul_inv_cfcSqrt hSigma, tildeMat_def]

/-- Similarity formula
`1 - tildeMat Sigma P = (CFC.sqrt Sigma)⁻¹ * (Sigma - P) * (CFC.sqrt Sigma)⁻¹` for HPD `Sigma`. -/
theorem one_sub_tildeMat_eq {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) (P : Matrix ι ι ℂ) :
    1 - tildeMat Sigma P = (CFC.sqrt Sigma)⁻¹ * (Sigma - P) * (CFC.sqrt Sigma)⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, inv_cfcSqrt_mul_self_mul_inv_cfcSqrt hSigma, tildeMat_def]

/-- Inverse congruence
`(1 + tildeMat Sigma P)⁻¹ = CFC.sqrt Sigma * (Sigma + P)⁻¹ * CFC.sqrt Sigma` when `Sigma` is HPD
and `P` is accretive. -/
theorem inv_one_add_tildeMat_eq {Sigma P : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP : P.IsAccretive) :
    (1 + tildeMat Sigma P)⁻¹ = CFC.sqrt Sigma * (Sigma + P)⁻¹ * CFC.sqrt Sigma := by
  have hdetSP : IsUnit (Sigma + P).det :=
    (Sigma + P).isUnit_iff_isUnit_det.mp (isUnit_posDef_add_isAccretive hSigma hP)
  refine Matrix.inv_eq_right_inv ?_
  rw [one_add_tildeMat_eq hSigma]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((CFC.sqrt Sigma)⁻¹) (CFC.sqrt Sigma), inv_cfcSqrt_mul_cfcSqrt hSigma,
    Matrix.one_mul, ← Matrix.mul_assoc (Sigma + P), Matrix.mul_nonsing_inv (Sigma + P) hdetSP,
    Matrix.one_mul, inv_cfcSqrt_mul_cfcSqrt hSigma]

/-- Inverse factorization `(tildePlus Sigma P₁ P₂)⁻¹ = (1 + tildeMat Sigma P₂)⁻¹ *
(1 + tildeMat Sigma P₁)⁻¹`. -/
theorem inv_tildePlus_eq (Sigma P₁ P₂ : Matrix ι ι ℂ) :
    (tildePlus Sigma P₁ P₂)⁻¹ = (1 + tildeMat Sigma P₂)⁻¹ * (1 + tildeMat Sigma P₁)⁻¹ := by
  rw [tildePlus_def, Matrix.mul_inv_rev]

private lemma inv_add_eq_conj_inv_cfcSqrt {Sigma P : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP : P.IsAccretive) :
    (Sigma + P)⁻¹ = (CFC.sqrt Sigma)⁻¹ * (1 + tildeMat Sigma P)⁻¹ * (CFC.sqrt Sigma)⁻¹ := by
  rw [inv_one_add_tildeMat_eq hSigma hP]
  simp only [← Matrix.mul_assoc, inv_cfcSqrt_mul_cfcSqrt hSigma, Matrix.one_mul]
  simp only [Matrix.mul_assoc, cfcSqrt_mul_inv_cfcSqrt hSigma, Matrix.mul_one]

private lemma sub_eq_conj_cfcSqrt {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P : Matrix ι ι ℂ) :
    Sigma - P = CFC.sqrt Sigma * (1 - tildeMat Sigma P) * CFC.sqrt Sigma := by
  rw [one_sub_tildeMat_eq hSigma P]
  simp only [← Matrix.mul_assoc, cfcSqrt_mul_inv_cfcSqrt hSigma, Matrix.one_mul]
  simp only [Matrix.mul_assoc, inv_cfcSqrt_mul_cfcSqrt hSigma, Matrix.mul_one]

private lemma commute_inv_left {A B : Matrix ι ι ℂ} (hAB : Commute A B) (hA : IsUnit A) :
    Commute A⁻¹ B := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  change A⁻¹ * B = B * A⁻¹
  calc A⁻¹ * B = A⁻¹ * (B * A) * A⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet, Matrix.mul_one]
    _ = A⁻¹ * (A * B) * A⁻¹ := by rw [← hAB.eq]
    _ = B * A⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]

private lemma commute_inv_right {A B : Matrix ι ι ℂ} (hAB : Commute A B) (hB : IsUnit B) :
    Commute A B⁻¹ := (commute_inv_left hAB.symm hB).symm

/-- First similarity formula for `ppsIterMatrix` in normalized coordinates (`tildeMat`). -/
theorem ppsIterMatrix_eq_conj_tilde {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    ppsIterMatrix Sigma P₁ P₂ =
      (CFC.sqrt Sigma)⁻¹ *
        ((1 + tildeMat Sigma P₂)⁻¹ * (1 - tildeMat Sigma P₁) *
          (1 + tildeMat Sigma P₁)⁻¹ * (1 - tildeMat Sigma P₂)) *
        CFC.sqrt Sigma := by
  rw [ppsIterMatrix_def, inv_add_eq_conj_inv_cfcSqrt hSigma hP₂, sub_eq_conj_cfcSqrt hSigma P₁,
    inv_add_eq_conj_inv_cfcSqrt hSigma hP₁, sub_eq_conj_cfcSqrt hSigma P₂]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((CFC.sqrt Sigma)⁻¹) (CFC.sqrt Sigma), inv_cfcSqrt_mul_cfcSqrt hSigma,
    Matrix.one_mul, ← Matrix.mul_assoc (CFC.sqrt Sigma) ((CFC.sqrt Sigma)⁻¹),
    cfcSqrt_mul_inv_cfcSqrt hSigma, Matrix.one_mul,
    ← Matrix.mul_assoc ((CFC.sqrt Sigma)⁻¹) (CFC.sqrt Sigma), inv_cfcSqrt_mul_cfcSqrt hSigma,
    Matrix.one_mul]

/-- Normalized similarity formula `\Gamma_{\mathrm{PPS}} = \Sigma^{-1/2}
(\tilde{\mathcal{P}}_+^{-1} \tilde{\mathcal{P}}_-) \Sigma^{1/2}`. -/
theorem ppsIterMatrix_eq_conj_tildePlus_inv_mul_tildeMinus {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    ppsIterMatrix Sigma P₁ P₂ =
      (CFC.sqrt Sigma)⁻¹ * ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂) *
        CFC.sqrt Sigma := by
  rw [ppsIterMatrix_eq_conj_tilde hSigma hP₁ hP₂, inv_tildePlus_eq, tildeMinus_def]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (1 - tildeMat Sigma P₁) (1 + tildeMat Sigma P₁)⁻¹,
    Matrix.one_sub_mul_inv_one_add (tildeMat Sigma P₁), Matrix.mul_assoc]

/-- Direct `(CFC.sqrt Sigma)⁻¹`-conjugation formula via `(tildeMat Sigma P₁).accretiveCayley`. -/
theorem ppsIterMatrix_eq_conj_inv_one_add_accretiveCayley {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    ppsIterMatrix Sigma P₁ P₂ =
      (CFC.sqrt Sigma)⁻¹ *
        ((1 + tildeMat Sigma P₂)⁻¹ * (tildeMat Sigma P₁).accretiveCayley *
          (1 - tildeMat Sigma P₂)) *
        CFC.sqrt Sigma := by
  rw [ppsIterMatrix_eq_conj_tilde hSigma hP₁ hP₂, Matrix.accretiveCayley_def]
  simp only [Matrix.mul_assoc]

/-- Conjugacy of `ppsIterMatrix` to the product of the two normalized accretive Cayley
transforms `(tildeMat Sigma P₁).accretiveCayley * (tildeMat Sigma P₂).accretiveCayley` via the
invertible similarity `(Sigma + P₂)⁻¹ * CFC.sqrt Sigma`. -/
theorem ppsIterMatrix_eq_conj_cayley {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    ppsIterMatrix Sigma P₁ P₂ =
      ((Sigma + P₂)⁻¹ * CFC.sqrt Sigma) *
        ((tildeMat Sigma P₁).accretiveCayley * (tildeMat Sigma P₂).accretiveCayley) *
        ((CFC.sqrt Sigma)⁻¹ * (Sigma + P₂)) := by
  have hdetU₂ : IsUnit (1 + tildeMat Sigma P₂).det :=
    (1 + tildeMat Sigma P₂).isUnit_iff_isUnit_det.mp (isUnit_one_add_tildeMat hSigma hP₂)
  have hmul_left :
      (Sigma + P₂)⁻¹ * CFC.sqrt Sigma = (CFC.sqrt Sigma)⁻¹ * (1 + tildeMat Sigma P₂)⁻¹ := by
    rw [inv_add_eq_conj_inv_cfcSqrt hSigma hP₂]
    simp only [Matrix.mul_assoc, inv_cfcSqrt_mul_cfcSqrt hSigma, Matrix.mul_one]
  have hmul_right :
      (CFC.sqrt Sigma)⁻¹ * (Sigma + P₂) = (1 + tildeMat Sigma P₂) * CFC.sqrt Sigma := by
    rw [one_add_tildeMat_eq hSigma P₂, Matrix.mul_assoc, Matrix.mul_assoc,
      inv_cfcSqrt_mul_cfcSqrt hSigma, Matrix.mul_one]
  rw [ppsIterMatrix_eq_conj_inv_one_add_accretiveCayley hSigma hP₁ hP₂, hmul_left, hmul_right]
  simp only [Matrix.accretiveCayley_def, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (1 + tildeMat Sigma P₂)⁻¹ (1 + tildeMat Sigma P₂),
    Matrix.nonsing_inv_mul (1 + tildeMat Sigma P₂) hdetU₂, Matrix.one_mul]

/-- Commuting special case: when `P₁ * Sigma⁻¹ * P₂ = P₂ * Sigma⁻¹ * P₁`, `ppsIterMatrix` is
`(CFC.sqrt Sigma)⁻¹`-conjugate to the product of the two normalized Cayley transforms. -/
theorem ppsIterMatrix_eq_conj_cayley_of_commute {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive)
    (hcomm : P₁ * Sigma⁻¹ * P₂ = P₂ * Sigma⁻¹ * P₁) :
    ppsIterMatrix Sigma P₁ P₂ =
      (CFC.sqrt Sigma)⁻¹ *
        ((tildeMat Sigma P₁).accretiveCayley * (tildeMat Sigma P₂).accretiveCayley) *
        CFC.sqrt Sigma := by
  have hTcomm : Commute (tildeMat Sigma P₁) (tildeMat Sigma P₂) := by
    have hmul (A B : Matrix ι ι ℂ) :
        tildeMat Sigma A * tildeMat Sigma B =
          (CFC.sqrt Sigma)⁻¹ * (A * Sigma⁻¹ * B) * (CFC.sqrt Sigma)⁻¹ := by
      simp only [tildeMat_def, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((CFC.sqrt Sigma)⁻¹) ((CFC.sqrt Sigma)⁻¹),
        inv_cfcSqrt_mul_inv_cfcSqrt hSigma]
    change tildeMat Sigma P₁ * tildeMat Sigma P₂ = tildeMat Sigma P₂ * tildeMat Sigma P₁
    rw [hmul P₁ P₂, hmul P₂ P₁, hcomm]
  have hC1 : Commute (tildeMat Sigma P₁) (1 + tildeMat Sigma P₂)⁻¹ :=
    commute_inv_right ((Commute.one_right _).add_right hTcomm) (isUnit_one_add_tildeMat hSigma hP₂)
  have hC2 : Commute (1 - tildeMat Sigma P₁) (1 + tildeMat Sigma P₂)⁻¹ :=
    (Commute.one_left _).sub_left hC1
  have hC3 : Commute (1 + tildeMat Sigma P₁)⁻¹ (1 + tildeMat Sigma P₂)⁻¹ :=
    commute_inv_left ((Commute.one_left _).add_left hC1) (isUnit_one_add_tildeMat hSigma hP₁)
  have hC4 : Commute (tildeMat Sigma P₁).accretiveCayley (1 + tildeMat Sigma P₂)⁻¹ := by
    rw [Matrix.accretiveCayley_def]; exact hC2.mul_left hC3
  have hmid :
      (1 + tildeMat Sigma P₂)⁻¹ * (tildeMat Sigma P₁).accretiveCayley * (1 - tildeMat Sigma P₂) =
        (tildeMat Sigma P₁).accretiveCayley * (tildeMat Sigma P₂).accretiveCayley := by
    rw [← hC4.eq, Matrix.mul_assoc, ← Matrix.one_sub_mul_inv_one_add, ← Matrix.accretiveCayley_def]
  rw [ppsIterMatrix_eq_conj_inv_one_add_accretiveCayley hSigma hP₁ hP₂, hmid]

/-- Unnormalized `Sigma`-factorization of `ppsIterMatrix`:
`ppsIterMatrix Sigma P₁ P₂ = (Sigma + P₂)⁻¹ * Sigma * (Sigma + P₁)⁻¹ * (Sigma - P₁) *
Sigma⁻¹ * (Sigma - P₂)`. -/
theorem ppsIterMatrix_eq_sigma_factor_of_isUnit {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : IsUnit Sigma) (hU₁ : IsUnit (Sigma + P₁)) :
    ppsIterMatrix Sigma P₁ P₂ =
      (Sigma + P₂)⁻¹ * Sigma * (Sigma + P₁)⁻¹ * (Sigma - P₁) * Sigma⁻¹ * (Sigma - P₂) := by
  have hdetS : IsUnit Sigma.det := Sigma.isUnit_iff_isUnit_det.mp hSigma
  have hdet₁ : IsUnit (Sigma + P₁).det := (Sigma + P₁).isUnit_iff_isUnit_det.mp hU₁
  let X : Matrix ι ι ℂ := P₁ * Sigma⁻¹
  have h1X : 1 + X = (Sigma + P₁) * Sigma⁻¹ := by
    rw [Matrix.add_mul, Matrix.mul_nonsing_inv Sigma hdetS]
  have h1sX : 1 - X = (Sigma - P₁) * Sigma⁻¹ := by
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv Sigma hdetS]
  have h1X_inv : (1 + X)⁻¹ = Sigma * (Sigma + P₁)⁻¹ := Matrix.inv_eq_right_inv (by
    rw [h1X, Matrix.mul_assoc, ← Matrix.mul_assoc Sigma⁻¹ Sigma, Matrix.nonsing_inv_mul Sigma hdetS,
      Matrix.one_mul, Matrix.mul_nonsing_inv (Sigma + P₁) hdet₁])
  have hcomm : Sigma * (Sigma + P₁)⁻¹ * (Sigma - P₁) * Sigma⁻¹ = (Sigma - P₁) * (Sigma + P₁)⁻¹ := by
    calc Sigma * (Sigma + P₁)⁻¹ * (Sigma - P₁) * Sigma⁻¹
        = (1 + X)⁻¹ * (1 - X) := by
          rw [← h1X_inv, Matrix.mul_assoc (1 + X)⁻¹ (Sigma - P₁) Sigma⁻¹, ← h1sX]
      _ = (1 - X) * (1 + X)⁻¹ := (Matrix.one_sub_mul_inv_one_add X).symm
      _ = (Sigma - P₁) * (Sigma + P₁)⁻¹ := by
          rw [h1sX, h1X_inv]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Sigma⁻¹ Sigma, Matrix.nonsing_inv_mul Sigma hdetS, Matrix.one_mul]
  rw [ppsIterMatrix_def]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Sigma - P₁) (Sigma + P₁)⁻¹ (Sigma - P₂), ← hcomm]
  simp only [Matrix.mul_assoc]

/-- Unnormalized `Sigma`-factorization of `ppsIterMatrix` for HPD `Sigma` and accretive `P₁`. -/
theorem ppsIterMatrix_eq_sigma_factor {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) :
    ppsIterMatrix Sigma P₁ P₂ =
      (Sigma + P₂)⁻¹ * Sigma * (Sigma + P₁)⁻¹ * (Sigma - P₁) * Sigma⁻¹ * (Sigma - P₂) :=
  ppsIterMatrix_eq_sigma_factor_of_isUnit hSigma.isUnit (isUnit_posDef_add_isAccretive hSigma hP₁)

/-- Spectrum equality `spectrum ℂ (ppsIterMatrix Sigma P₁ P₂) =
spectrum ℂ ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂)`. -/
theorem spectrum_ppsIterMatrix_eq_spectrum_tilde {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    spectrum ℂ (ppsIterMatrix Sigma P₁ P₂) =
      spectrum ℂ ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂) := by
  let u : (Matrix ι ι ℂ)ˣ := (isUnit_cfcSqrt hSigma).unit
  have hu : (u : Matrix ι ι ℂ) = CFC.sqrt Sigma := rfl
  have hu_inv : (↑u⁻¹ : Matrix ι ι ℂ) = (CFC.sqrt Sigma)⁻¹ := by
    rw [Matrix.coe_units_inv, hu]
  rw [ppsIterMatrix_eq_conj_tildePlus_inv_mul_tildeMinus hSigma hP₁ hP₂, ← hu_inv, ← hu]
  exact spectrum.units_conjugate'

/-- Spectrum equality `spectrum ℂ (ppsIterMatrix Sigma P₁ P₂) =
spectrum ℂ ((tildeMat Sigma P₁).accretiveCayley * (tildeMat Sigma P₂).accretiveCayley)`. -/
theorem spectrum_ppsIterMatrix_eq_spectrum_cayley {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    spectrum ℂ (ppsIterMatrix Sigma P₁ P₂) =
      spectrum ℂ ((tildeMat Sigma P₁).accretiveCayley * (tildeMat Sigma P₂).accretiveCayley) := by
  have hunitL : IsUnit ((Sigma + P₂)⁻¹ * CFC.sqrt Sigma) :=
    (Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_posDef_add_isAccretive hSigma hP₂)).mul
      (isUnit_cfcSqrt hSigma)
  let u : (Matrix ι ι ℂ)ˣ := hunitL.unit
  have hu : (u : Matrix ι ι ℂ) = (Sigma + P₂)⁻¹ * CFC.sqrt Sigma := rfl
  have hu_inv : (↑u⁻¹ : Matrix ι ι ℂ) = (CFC.sqrt Sigma)⁻¹ * (Sigma + P₂) := by
    rw [Matrix.coe_units_inv, hu, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _
        ((Sigma + P₂).isUnit_iff_isUnit_det.mp (isUnit_posDef_add_isAccretive hSigma hP₂))]
  rw [ppsIterMatrix_eq_conj_cayley hSigma hP₁ hP₂, ← hu, ← hu_inv]
  exact spectrum.units_conjugate

/-- Spectral radius equality `spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) =
spectralRadius ℂ ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂)`. -/
theorem spectralRadius_ppsIterMatrix_eq_tilde {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) =
      spectralRadius ℂ ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    spectrum_ppsIterMatrix_eq_spectrum_tilde hSigma hP₁ hP₂]

/-- Spectral radius equality `spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) =
spectralRadius ℂ ((tildeMat Sigma P₁).accretiveCayley * (tildeMat Sigma P₂).accretiveCayley)`. -/
theorem spectralRadius_ppsIterMatrix_eq_cayley {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) =
      spectralRadius ℂ
        ((tildeMat Sigma P₁).accretiveCayley * (tildeMat Sigma P₂).accretiveCayley) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    spectrum_ppsIterMatrix_eq_spectrum_cayley hSigma hP₁ hP₂]

/-- Eigenvector equivalence between `ppsIterMatrix Sigma P₁ P₂` and
`(tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂` under `v ↦ CFC.sqrt Sigma *ᵥ v`. -/
theorem eigenvector_ppsIterMatrix_iff_tilde {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) (v : ι → ℂ)
    (μ : ℂ) :
    v ≠ 0 ∧ ppsIterMatrix Sigma P₁ P₂ *ᵥ v = μ • v ↔
      CFC.sqrt Sigma *ᵥ v ≠ 0 ∧
        ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂) *ᵥ (CFC.sqrt Sigma *ᵥ v) =
          μ • (CFC.sqrt Sigma *ᵥ v) := by
  have hinj : Function.Injective (CFC.sqrt Sigma).mulVec :=
    Matrix.mulVec_injective_of_isUnit (isUnit_cfcSqrt hSigma)
  have hv_ne : v ≠ 0 ↔ CFC.sqrt Sigma *ᵥ v ≠ 0 :=
    not_congr ⟨fun h0 ↦ by rw [h0, Matrix.mulVec_zero],
      fun h0 ↦ hinj (h0.trans (Matrix.mulVec_zero _).symm)⟩
  rw [hv_ne, ppsIterMatrix_eq_conj_tildePlus_inv_mul_tildeMinus hSigma hP₁ hP₂]
  set T := (tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hleft := congrArg (CFC.sqrt Sigma *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul, ← Matrix.mul_assoc] at hleft
    rw [cfcSqrt_mul_inv_cfcSqrt hSigma, Matrix.one_mul, ← Matrix.mulVec_mulVec] at hleft
    exact hleft
  · have hleft := congrArg ((CFC.sqrt Sigma)⁻¹ *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at hleft
    rw [inv_cfcSqrt_mul_cfcSqrt hSigma, Matrix.one_mulVec, ← Matrix.mul_assoc] at hleft
    exact hleft

end ShiftSimilarity

section SplittingAndPreconditioner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Stationary splitting matrix `M_PPS := (1 / 2) • ((Sigma + P₁) * Sigma⁻¹ * (Sigma + P₂))`. -/
noncomputable def ppsM (Sigma P₁ P₂ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • ((Sigma + P₁) * Sigma⁻¹ * (Sigma + P₂))

/-- Definitional formula for `ppsM`. -/
theorem ppsM_def (Sigma P₁ P₂ : Matrix ι ι ℂ) :
    ppsM Sigma P₁ P₂ = (1 / 2 : ℂ) • ((Sigma + P₁) * Sigma⁻¹ * (Sigma + P₂)) := by rfl

/-- Stationary splitting remainder `N_PPS := (1 / 2) • ((Sigma - P₁) * Sigma⁻¹ * (Sigma - P₂))`. -/
noncomputable def ppsN (Sigma P₁ P₂ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • ((Sigma - P₁) * Sigma⁻¹ * (Sigma - P₂))

/-- Definitional formula for `ppsN`. -/
theorem ppsN_def (Sigma P₁ P₂ : Matrix ι ι ℂ) :
    ppsN Sigma P₁ P₂ = (1 / 2 : ℂ) • ((Sigma - P₁) * Sigma⁻¹ * (Sigma - P₂)) := by rfl

/-- The PPS preconditioner `P_PPS := (Sigma + P₁) * Sigma⁻¹ * (Sigma + P₂)`. -/
noncomputable def ppsPrecond (Sigma P₁ P₂ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Sigma + P₁) * Sigma⁻¹ * (Sigma + P₂)

/-- Definitional formula for `ppsPrecond`. -/
theorem ppsPrecond_def (Sigma P₁ P₂ : Matrix ι ι ℂ) :
    ppsPrecond Sigma P₁ P₂ = (Sigma + P₁) * Sigma⁻¹ * (Sigma + P₂) := by rfl

/-- `ppsPrecond = (2 : ℂ) • ppsM`. -/
theorem ppsPrecond_eq_two_smul_ppsM (Sigma P₁ P₂ : Matrix ι ι ℂ) :
    ppsPrecond Sigma P₁ P₂ = (2 : ℂ) • ppsM Sigma P₁ P₂ := by
  rw [ppsM_def, smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul, ppsPrecond_def]

/-- `ppsM = (1 / 2 : ℂ) • ppsPrecond`. -/
theorem ppsM_eq_half_smul_ppsPrecond (Sigma P₁ P₂ : Matrix ι ι ℂ) :
    ppsM Sigma P₁ P₂ = (1 / 2 : ℂ) • ppsPrecond Sigma P₁ P₂ := by rfl

/-- Difference identity `ppsM Sigma P₁ P₂ - ppsN Sigma P₁ P₂ = P₁ + P₂` for any unit `Sigma`. -/
theorem ppsM_sub_ppsN_eq_of_isUnit {Sigma : Matrix ι ι ℂ} (hSigma : IsUnit Sigma)
    (P₁ P₂ : Matrix ι ι ℂ) : ppsM Sigma P₁ P₂ - ppsN Sigma P₁ P₂ = P₁ + P₂ := by
  have hdet : IsUnit Sigma.det := Sigma.isUnit_iff_isUnit_det.mp hSigma
  have h1 : (Sigma + P₁) * Sigma⁻¹ * (Sigma + P₂) = Sigma + P₁ + P₂ + P₁ * Sigma⁻¹ * P₂ := by
    rw [Matrix.add_mul, Matrix.mul_nonsing_inv Sigma hdet, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_assoc P₁ Sigma⁻¹ Sigma, Matrix.nonsing_inv_mul Sigma hdet,
      Matrix.mul_one]; abel
  have h2 : (Sigma - P₁) * Sigma⁻¹ * (Sigma - P₂) = Sigma - P₁ - P₂ + P₁ * Sigma⁻¹ * P₂ := by
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv Sigma hdet, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_assoc P₁ Sigma⁻¹ Sigma, Matrix.nonsing_inv_mul Sigma hdet,
      Matrix.mul_one]; abel
  rw [ppsM_def, ppsN_def, ← smul_sub, h1, h2]
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring

/-- Difference identity `ppsM Sigma P₁ P₂ - ppsN Sigma P₁ P₂ = P₁ + P₂` for HPD `Sigma`. -/
theorem ppsM_sub_ppsN_eq {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) (P₁ P₂ : Matrix ι ι ℂ) :
    ppsM Sigma P₁ P₂ - ppsN Sigma P₁ P₂ = P₁ + P₂ :=
  ppsM_sub_ppsN_eq_of_isUnit hSigma.isUnit P₁ P₂

/-- For a PP splitting `A = P₁ + P₂` and HPD `Sigma`, `ppsM Sigma P₁ P₂ - ppsN Sigma P₁ P₂ = A`. -/
theorem ppsM_sub_ppsN_eq_self {A P₁ P₂ Sigma : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂)
    (hSigma : Sigma.PosDef) : ppsM Sigma P₁ P₂ - ppsN Sigma P₁ P₂ = A := by
  rw [ppsM_sub_ppsN_eq hSigma, h.eq_add]

/-- Invertibility of `ppsPrecond` under HPD `Sigma` and accretive `P₁, P₂`. -/
theorem isUnit_ppsPrecond {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) : IsUnit (ppsPrecond Sigma P₁ P₂) := by
  rw [ppsPrecond_def]
  exact ((isUnit_posDef_add_isAccretive hSigma hP₁).mul
    (Matrix.isUnit_nonsing_inv_iff.mpr hSigma.isUnit)).mul
      (isUnit_posDef_add_isAccretive hSigma hP₂)

/-- Invertibility of `ppsM` under HPD `Sigma` and accretive `P₁, P₂`. -/
theorem isUnit_ppsM {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) : IsUnit (ppsM Sigma P₁ P₂) :=
  isUnit_smul_of_ne_zero (by norm_num) (isUnit_ppsPrecond hSigma hP₁ hP₂)

/-- Explicit inverse of `ppsPrecond`. -/
theorem inv_ppsPrecond_eq_of_isUnit {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : IsUnit Sigma)
    (hU₁ : IsUnit (Sigma + P₁)) (hU₂ : IsUnit (Sigma + P₂)) :
    (ppsPrecond Sigma P₁ P₂)⁻¹ = (Sigma + P₂)⁻¹ * Sigma * (Sigma + P₁)⁻¹ := by
  have hdetS : IsUnit Sigma.det := Sigma.isUnit_iff_isUnit_det.mp hSigma
  have hdet₁ : IsUnit (Sigma + P₁).det := (Sigma + P₁).isUnit_iff_isUnit_det.mp hU₁
  have hdet₂ : IsUnit (Sigma + P₂).det := (Sigma + P₂).isUnit_iff_isUnit_det.mp hU₂
  refine Matrix.inv_eq_right_inv ?_
  calc ppsPrecond Sigma P₁ P₂ * ((Sigma + P₂)⁻¹ * Sigma * (Sigma + P₁)⁻¹)
      = (Sigma + P₁) * Sigma⁻¹ * ((Sigma + P₂) * (Sigma + P₂)⁻¹) * Sigma * (Sigma + P₁)⁻¹ := by
        simp only [ppsPrecond_def, Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv (Sigma + P₂) hdet₂, Matrix.mul_one]
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Sigma⁻¹ Sigma,
          Matrix.nonsing_inv_mul Sigma hdetS, Matrix.one_mul,
          Matrix.mul_nonsing_inv (Sigma + P₁) hdet₁]

/-- Explicit inverse of `ppsPrecond` for HPD `Sigma` and accretive `P₁, P₂`. -/
theorem inv_ppsPrecond_eq {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    (ppsPrecond Sigma P₁ P₂)⁻¹ = (Sigma + P₂)⁻¹ * Sigma * (Sigma + P₁)⁻¹ :=
  inv_ppsPrecond_eq_of_isUnit hSigma.isUnit (isUnit_posDef_add_isAccretive hSigma hP₁)
    (isUnit_posDef_add_isAccretive hSigma hP₂)

/-- Explicit inverse of `ppsM`. -/
theorem inv_ppsM_eq_of_isUnit {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : IsUnit Sigma)
    (hU₁ : IsUnit (Sigma + P₁)) (hU₂ : IsUnit (Sigma + P₂)) :
    (ppsM Sigma P₁ P₂)⁻¹ = (2 : ℂ) • ((Sigma + P₂)⁻¹ * Sigma * (Sigma + P₁)⁻¹) := by
  rw [ppsM_eq_half_smul_ppsPrecond, inv_smul_matrix (by norm_num),
    show (1 / 2 : ℂ)⁻¹ = (2 : ℂ) by norm_num, inv_ppsPrecond_eq_of_isUnit hSigma hU₁ hU₂]

/-- Explicit inverse of `ppsM` for HPD `Sigma` and accretive `P₁, P₂`. -/
theorem inv_ppsM_eq {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    (ppsM Sigma P₁ P₂)⁻¹ = (2 : ℂ) • ((Sigma + P₂)⁻¹ * Sigma * (Sigma + P₁)⁻¹) :=
  inv_ppsM_eq_of_isUnit hSigma.isUnit (isUnit_posDef_add_isAccretive hSigma hP₁)
    (isUnit_posDef_add_isAccretive hSigma hP₂)

/-- Normalized congruence `ppsPrecond Sigma P₁ P₂ = CFC.sqrt Sigma * tildePlus Sigma P₁ P₂ *
CFC.sqrt Sigma` for HPD `Sigma`. -/
theorem ppsPrecond_eq_conj_tildePlus {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P₁ P₂ : Matrix ι ι ℂ) :
    ppsPrecond Sigma P₁ P₂ = CFC.sqrt Sigma * tildePlus Sigma P₁ P₂ * CFC.sqrt Sigma := by
  have hadd (P : Matrix ι ι ℂ) :
      Sigma + P = CFC.sqrt Sigma * (1 + tildeMat Sigma P) * CFC.sqrt Sigma := by
    rw [one_add_tildeMat_eq hSigma P]
    simp only [← Matrix.mul_assoc, cfcSqrt_mul_inv_cfcSqrt hSigma, Matrix.one_mul]
    simp only [Matrix.mul_assoc, inv_cfcSqrt_mul_cfcSqrt hSigma, Matrix.mul_one]
  rw [ppsPrecond_def, hadd P₁, hadd P₂, tildePlus_def, ← inv_cfcSqrt_mul_inv_cfcSqrt hSigma]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt Sigma) ((CFC.sqrt Sigma)⁻¹), cfcSqrt_mul_inv_cfcSqrt hSigma,
    Matrix.one_mul, ← Matrix.mul_assoc ((CFC.sqrt Sigma)⁻¹) (CFC.sqrt Sigma),
    inv_cfcSqrt_mul_cfcSqrt hSigma, Matrix.one_mul]

/-- `(ppsM Sigma P₁ P₂, ppsN Sigma P₁ P₂)` is a `Matrix.IsMatrixSplitting` of `A`. -/
theorem isMatrixSplitting_pps {A P₁ P₂ Sigma : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂)
    (hSigma : Sigma.PosDef) :
    A.IsMatrixSplitting (ppsM Sigma P₁ P₂) (ppsN Sigma P₁ P₂) :=
  A.isMatrixSplitting_iff.mpr
    ⟨isUnit_ppsM hSigma h.isAccretive_left h.isAccretive_right,
      (ppsM_sub_ppsN_eq_self h hSigma).symm⟩

/-- `ppsIterMatrix Sigma P₁ P₂` equals `Matrix.splittingIterMatrix (ppsM ...) (ppsN ...)`. -/
theorem ppsIterMatrix_eq_splittingIterMatrix {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    ppsIterMatrix Sigma P₁ P₂ =
      Matrix.splittingIterMatrix (ppsM Sigma P₁ P₂) (ppsN Sigma P₁ P₂) := by
  rw [Matrix.splittingIterMatrix_def, inv_ppsM_eq hSigma hP₁ hP₂, ppsN_def,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
    one_smul, ppsIterMatrix_eq_sigma_factor hSigma hP₁]
  simp only [Matrix.mul_assoc]

/-- Residual representation `ppsIterMatrix Sigma P₁ P₂ = 1 - (ppsM Sigma P₁ P₂)⁻¹ * A`. -/
theorem ppsIterMatrix_eq_one_sub_inv_ppsM_mul {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) :
    ppsIterMatrix Sigma P₁ P₂ = 1 - (ppsM Sigma P₁ P₂)⁻¹ * A := by
  have hsplit := isMatrixSplitting_pps h hSigma
  rw [ppsIterMatrix_eq_splittingIterMatrix hSigma h.isAccretive_left h.isAccretive_right,
    ← Matrix.one_sub_splittingIterMatrix hsplit, sub_sub_cancel]

/-- Preconditioner residual representation
`ppsIterMatrix Sigma P₁ P₂ = 1 - (2 : ℂ) • ((ppsPrecond Sigma P₁ P₂)⁻¹ * A)`. -/
theorem ppsIterMatrix_eq_one_sub_two_smul_inv_ppsPrecond_mul {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) :
    ppsIterMatrix Sigma P₁ P₂ = 1 - (2 : ℂ) • ((ppsPrecond Sigma P₁ P₂)⁻¹ * A) := by
  rw [ppsIterMatrix_eq_one_sub_inv_ppsM_mul h hSigma, ppsM_eq_half_smul_ppsPrecond,
    inv_smul_matrix (by norm_num), show (1 / 2 : ℂ)⁻¹ = (2 : ℂ) by norm_num, Matrix.smul_mul]

/-- One step of the PPS iteration coincides with `Matrix.splittingStep` for `(ppsM, ppsN)`. -/
theorem ppsStep_eq_splittingStep {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) (b u : ι → ℂ) :
    ppsStep Sigma P₁ P₂ b u = Matrix.splittingStep (ppsM Sigma P₁ P₂) (ppsN Sigma P₁ P₂) b u := by
  have hU₁ := isUnit_posDef_add_isAccretive hSigma hP₁
  have hU₂ := isUnit_posDef_add_isAccretive hSigma hP₂
  rw [ppsStep_eq_ppsIterMatrix_mulVec_add hSigma hP₁,
    Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add,
    ppsIterMatrix_eq_splittingIterMatrix hSigma hP₁ hP₂,
    inv_ppsM_eq_of_isUnit hSigma.isUnit hU₁ hU₂, ppsConstVec_def, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Fixed points of `ppsStep Sigma P₁ P₂ b` coincide with solutions of `A *ᵥ u = b`. -/
theorem ppsStep_fixed_iff {A P₁ P₂ Sigma : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂)
    (hSigma : Sigma.PosDef) (b u : ι → ℂ) : ppsStep Sigma P₁ P₂ b u = u ↔ A *ᵥ u = b := by
  rw [ppsStep_eq_splittingStep hSigma h.isAccretive_left h.isAccretive_right]
  exact Matrix.splittingStep_fixed_iff (isMatrixSplitting_pps h hSigma) b u

/-- Exact error recurrence for the PPS iteration:
`(ppsStep Sigma P₁ P₂ b)^[k] u₀ - A⁻¹ *ᵥ b = (ppsIterMatrix Sigma P₁ P₂) ^ k *ᵥ (u₀ - A⁻¹ *ᵥ b)`. -/
theorem ppsStep_iterate_sub_inv_mulVec {A P₁ P₂ Sigma : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂)
    (hA : IsUnit A) (hSigma : Sigma.PosDef) (b u₀ : ι → ℂ) (k : ℕ) :
    (ppsStep Sigma P₁ P₂ b)^[k] u₀ - A⁻¹ *ᵥ b =
      (ppsIterMatrix Sigma P₁ P₂) ^ k *ᵥ (u₀ - A⁻¹ *ᵥ b) := by
  have hstep : ppsStep Sigma P₁ P₂ b =
      Matrix.splittingStep (ppsM Sigma P₁ P₂) (ppsN Sigma P₁ P₂) b := funext fun u ↦
    ppsStep_eq_splittingStep hSigma h.isAccretive_left h.isAccretive_right b u
  rw [hstep, ppsIterMatrix_eq_splittingIterMatrix hSigma h.isAccretive_left h.isAccretive_right]
  exact Matrix.splittingStep_iterate_sub_inv_mulVec (isMatrixSplitting_pps h hSigma) hA b u₀ k

/-- **Global PPS convergence equivalence**: for any PP splitting `A = P₁ + P₂` of a nonsingular
matrix `A` and any HPD shift `Sigma`, the PPS iteration converges to `A⁻¹ *ᵥ b` for every `b` and
initial guess `u₀` iff `spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1`. -/
theorem forall_tendsto_ppsStep_iff_spectralRadius_lt_one {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hA : IsUnit A) (hSigma : Sigma.PosDef) :
    (∀ b u₀ : ι → ℂ,
      Tendsto (fun k : ℕ ↦ (ppsStep Sigma P₁ P₂ b)^[k] u₀) atTop (nhds (A⁻¹ *ᵥ b))) ↔
      spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 := by
  have hstep : ∀ b : ι → ℂ, ppsStep Sigma P₁ P₂ b =
      Matrix.splittingStep (ppsM Sigma P₁ P₂) (ppsN Sigma P₁ P₂) b := fun b ↦ funext fun u ↦
    ppsStep_eq_splittingStep hSigma h.isAccretive_left h.isAccretive_right b u
  simp_rw [hstep]
  rw [ppsIterMatrix_eq_splittingIterMatrix hSigma h.isAccretive_left h.isAccretive_right]
  exact Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
    (isMatrixSplitting_pps h hSigma) hA

end SplittingAndPreconditioner

section Specializations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Positive scalar multiple `(α : ℂ) • 1` is HPD whenever `0 < α`. -/
theorem posDef_real_smul_one {α : ℝ} (hα : 0 < α) :
    ((α : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  have h : ((α : ℂ) • (1 : Matrix ι ι ℂ)) = α • (1 : Matrix ι ι ℂ) :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) α 1).symm
  rw [h]; exact Matrix.PosDef.one.smul hα

private lemma cfcSqrt_real_smul_one {α : ℝ} (hα : 0 ≤ α) :
    CFC.sqrt ((α : ℂ) • (1 : Matrix ι ι ℂ)) = (Real.sqrt α : ℂ) • 1 := by
  have hnonneg : (0 : Matrix ι ι ℂ) ≤ (Real.sqrt α : ℂ) • 1 := by
    have hsmul : ((Real.sqrt α : ℂ) • (1 : Matrix ι ι ℂ)) =
        (Real.sqrt α) • (1 : Matrix ι ι ℂ) :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.sqrt α) 1).symm
    rw [Matrix.nonneg_iff_posSemidef, hsmul]; exact Matrix.PosSemidef.one.smul (Real.sqrt_nonneg α)
  have hsq : ((Real.sqrt α : ℂ) • (1 : Matrix ι ι ℂ)) * ((Real.sqrt α : ℂ) • 1) = (α : ℂ) • 1 := by
    rw [_root_.smul_mul_smul_comm, Matrix.mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt hα]
  exact CFC.sqrt_unique hsq hnonneg

private lemma inv_cfcSqrt_real_smul_one {α : ℝ} (hα : 0 < α) :
    (CFC.sqrt ((α : ℂ) • (1 : Matrix ι ι ℂ)))⁻¹ = ((Real.sqrt α)⁻¹ : ℂ) • 1 := by
  rw [cfcSqrt_real_smul_one hα.le,
    inv_smul_matrix (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'), inv_one]

/-- Normalized matrix for scalar shift `Sigma = (α : ℂ) • 1`:
`tildeMat ((α : ℂ) • 1) P = (α⁻¹ : ℂ) • P`. -/
theorem tildeMat_real_smul_one {α : ℝ} (hα : 0 < α) (P : Matrix ι ι ℂ) :
    tildeMat ((α : ℂ) • 1) P = (α⁻¹ : ℂ) • P := by
  rw [tildeMat_def, inv_cfcSqrt_real_smul_one hα, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt hα.le, Complex.ofReal_inv]

/-- Preconditioner formula for scalar shift `Sigma = (α : ℂ) • 1`:
`ppsPrecond ((α : ℂ) • 1) P₁ P₂ = (α⁻¹ : ℂ) • (((α : ℂ) • 1 + P₁) * ((α : ℂ) • 1 + P₂))`. -/
theorem ppsPrecond_real_smul_one {α : ℝ} (hα : 0 < α) (P₁ P₂ : Matrix ι ι ℂ) :
    ppsPrecond ((α : ℂ) • 1) P₁ P₂ =
      (α⁻¹ : ℂ) • (((α : ℂ) • 1 + P₁) * ((α : ℂ) • 1 + P₂)) := by
  rw [ppsPrecond_def, inv_smul_matrix (Complex.ofReal_ne_zero.mpr hα.ne'), inv_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- The Cayley transform of any skew-Hermitian matrix is unitary. -/
theorem accretiveCayley_mem_unitaryGroup_of_skewHermitian {S : Matrix ι ι ℂ} (hS : Sᴴ = -S) :
    S.accretiveCayley ∈ Matrix.unitaryGroup ι ℂ := by
  have hdet : IsUnit (1 + S).det :=
    (1 + S).isUnit_iff_isUnit_det.mp (isAccretive_of_skewHermitian hS).isUnit_one_add
  have hnegS : (-S)ᴴ = -(-S) := by rw [Matrix.conjTranspose_neg, hS, neg_neg]
  have hdet_sub : IsUnit (1 - S).det := by
    rw [sub_eq_add_neg]
    exact (1 + -S).isUnit_iff_isUnit_det.mp (isAccretive_of_skewHermitian hnegS).isUnit_one_add
  have hstar_add : star (1 + S) = 1 - S := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hS,
      sub_eq_add_neg]
  have hstar_sub : star (1 - S) = 1 + S := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS,
      sub_neg_eq_add]
  have hstar_inv : star (1 + S)⁻¹ = (1 - S)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, hstar_add]
  rw [Matrix.mem_unitaryGroup_iff']
  calc star S.accretiveCayley * S.accretiveCayley
      = (star (1 + S)⁻¹ * star (1 - S)) * ((1 + S)⁻¹ * (1 - S)) := by
        nth_rw 1 [Matrix.accretiveCayley_def]; rw [star_mul, Matrix.accretiveCayley_eq_inv_mul]
    _ = (1 - S)⁻¹ * ((1 + S) * (1 + S)⁻¹) * (1 - S) := by
        rw [hstar_inv, hstar_sub]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv (1 + S) hdet, Matrix.mul_one,
          Matrix.nonsing_inv_mul (1 - S) hdet_sub]

/-- **PHSS specialization**: if `A = H + S` with `H` Hermitian positive definite and `S`
skew-Hermitian, then `(H, S)` is a PP splitting with `H = (1 / 2) • (A + Aᴴ)`,
`S = (1 / 2) • (A - Aᴴ)`, and `(tildeMat Sigma S).accretiveCayley` unitary for any HPD `Sigma`. -/
theorem phss_specialization {A H S Sigma : Matrix ι ι ℂ} (hA : A = H + S) (hH : H.PosDef)
    (hS : Sᴴ = -S) (hSigma : Sigma.PosDef) :
    IsPPSplitting A H S ∧
      H = (1 / 2 : ℂ) • (A + Aᴴ) ∧
      S = (1 / 2 : ℂ) • (A - Aᴴ) ∧
      (tildeMat Sigma S).accretiveCayley ∈ Matrix.unitaryGroup ι ℂ := by
  have hA_conj : Aᴴ = H - S := by
    rw [hA, Matrix.conjTranspose_add, hH.isHermitian.eq, hS, sub_eq_add_neg]
  refine ⟨⟨hA, (isStrictlyAccretive_of_posDef hH).isAccretive, isAccretive_of_skewHermitian hS⟩,
    ?_, ?_, accretiveCayley_mem_unitaryGroup_of_skewHermitian
      ((skewHermitian_tildeMat_iff hSigma S).mpr hS)⟩
  · rw [hA_conj, hA]; ext i j; simp; ring
  · rw [hA_conj, hA]; ext i j; simp; ring

/-- **EPSS specialization**: if `A = P₁ + P₂` with `P₁` strictly accretive (PD) and `P₂`
skew-Hermitian, then `(P₁, P₂)` is a PP splitting, `(tildeMat Sigma P₂).accretiveCayley` is
unitary, and `P₁ + P₁ᴴ = A + Aᴴ`. -/
theorem epss_specialization {A P₁ P₂ Sigma : Matrix ι ι ℂ} (hA : A = P₁ + P₂)
    (hP₁ : P₁.IsStrictlyAccretive) (hP₂ : P₂ᴴ = -P₂) (hSigma : Sigma.PosDef) :
    IsPPSplitting A P₁ P₂ ∧ P₁ + P₁ᴴ = A + Aᴴ ∧
      (tildeMat Sigma P₂).accretiveCayley ∈ Matrix.unitaryGroup ι ℂ :=
  ⟨⟨hA, hP₁.isAccretive, isAccretive_of_skewHermitian hP₂⟩,
    by rw [hA, Matrix.conjTranspose_add, hP₂]; abel,
    accretiveCayley_mem_unitaryGroup_of_skewHermitian
      ((skewHermitian_tildeMat_iff hSigma P₂).mpr hP₂)⟩

/-- **Shift-splitting (SS) specialization**: taking `Sigma = (α : ℂ) • 1` (`0 < α`), `P₁ = A`
(accretive), and `P₂ = 0` yields the shift-splitting method. -/
theorem ss_specialization {A : Matrix ι ι ℂ} (hA : A.IsAccretive) {α : ℝ} (hα : 0 < α)
    (b u : ι → ℂ) :
    IsPPSplitting A A 0 ∧
      ppsIterMatrix ((α : ℂ) • 1) A 0 = ((α : ℂ) • 1 + A)⁻¹ * ((α : ℂ) • 1 - A) ∧
      ppsStep ((α : ℂ) • 1) A 0 b u =
        ((α : ℂ) • 1 + A)⁻¹ *ᵥ (((α : ℂ) • 1 - A) *ᵥ u + (2 : ℂ) • b) ∧
      ppsM ((α : ℂ) • 1) A 0 = (1 / 2 : ℂ) • ((α : ℂ) • 1 + A) ∧
      ppsN ((α : ℂ) • 1) A 0 = (1 / 2 : ℂ) • ((α : ℂ) • 1 - A) ∧
      ppsPrecond ((α : ℂ) • 1) A 0 = (α : ℂ) • 1 + A := by
  have hSdet : IsUnit ((α : ℂ) • (1 : Matrix ι ι ℂ)).det :=
    ((α : ℂ) • (1 : Matrix ι ι ℂ)).isUnit_iff_isUnit_det.mp (posDef_real_smul_one hα).isUnit
  have hU_A : IsUnit ((α : ℂ) • (1 : Matrix ι ι ℂ) + A) :=
    isUnit_posDef_add_isAccretive (posDef_real_smul_one hα) hA
  have hcomm_sub : Commute ((α : ℂ) • (1 : Matrix ι ι ℂ) - A) ((α : ℂ) • 1 + A) := by
    have hs : Commute ((α : ℂ) • (1 : Matrix ι ι ℂ)) A := by
      simp [Commute, SemiconjBy]
    exact ((Commute.refl _).sub_left hs.symm).add_right (hs.sub_left (Commute.refl A))
  have hcomm_inv : ((α : ℂ) • (1 : Matrix ι ι ℂ) - A) * ((α : ℂ) • 1 + A)⁻¹ =
      ((α : ℂ) • 1 + A)⁻¹ * ((α : ℂ) • 1 - A) :=
    (commute_inv_right hcomm_sub hU_A).eq
  have hIter : ppsIterMatrix ((α : ℂ) • 1) A 0 = ((α : ℂ) • 1 + A)⁻¹ * ((α : ℂ) • 1 - A) := by
    rw [ppsIterMatrix_def, add_zero, sub_zero,
      inv_smul_matrix (Complex.ofReal_ne_zero.mpr hα.ne'), inv_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hα.ne'), one_smul, hcomm_inv]
  have hConst : ppsConstVec ((α : ℂ) • 1) A 0 b = (2 : ℂ) • (((α : ℂ) • 1 + A)⁻¹ *ᵥ b) := by
    have hSinv : ((α : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ
        (((α : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ (((α : ℂ) • 1 + A)⁻¹ *ᵥ b)) =
        ((α : ℂ) • 1 + A)⁻¹ *ᵥ b := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul ((α : ℂ) • 1) hSdet, Matrix.one_mulVec]
    rw [ppsConstVec_def, add_zero, hSinv]
  refine ⟨⟨(add_zero A).symm, hA, isAccretive_zero⟩, hIter, ?_, ?_, ?_, ?_⟩
  · rw [ppsStep_eq_ppsIterMatrix_mulVec_add (posDef_real_smul_one hα) hA, hIter,
      hConst, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
  · rw [ppsM_def, add_zero, Matrix.mul_assoc, Matrix.nonsing_inv_mul ((α : ℂ) • 1) hSdet,
      Matrix.mul_one]
  · rw [ppsN_def, sub_zero, Matrix.mul_assoc, Matrix.nonsing_inv_mul ((α : ℂ) • 1) hSdet,
      Matrix.mul_one]
  · rw [ppsPrecond_def, add_zero, Matrix.mul_assoc, Matrix.nonsing_inv_mul ((α : ℂ) • 1) hSdet,
      Matrix.mul_one]

/-- **HSS specialization**: for `A` accretive, `H := (1 / 2) • (A + Aᴴ)` and
`S := (1 / 2) • (A - Aᴴ)` form a PP splitting of `A`, and with `Sigma = (α : ℂ) • 1` (`0 < α`),
`ppsPrecond` reduces to `(α⁻¹ : ℂ) • (((α : ℂ) • 1 + H) * ((α : ℂ) • 1 + S))` and
`(tildeMat ((α : ℂ) • 1) S).accretiveCayley` is unitary; moreover
`H.PosDef ↔ A.IsStrictlyAccretive`. -/
theorem hss_specialization {A : Matrix ι ι ℂ} (hA : A.IsAccretive) {α : ℝ} (hα : 0 < α) :
    let H : Matrix ι ι ℂ := (1 / 2 : ℂ) • (A + Aᴴ)
    let S : Matrix ι ι ℂ := (1 / 2 : ℂ) • (A - Aᴴ)
    IsPPSplitting A H S ∧ H.IsHermitian ∧ Sᴴ = -S ∧ (H.PosDef ↔ A.IsStrictlyAccretive) ∧
      ppsPrecond ((α : ℂ) • 1) H S =
        (α⁻¹ : ℂ) • (((α : ℂ) • 1 + H) * ((α : ℂ) • 1 + S)) ∧
      (tildeMat ((α : ℂ) • 1) S).accretiveCayley ∈ Matrix.unitaryGroup ι ℂ := by
  intro H S
  have hadd : H + S = A := by
    ext i j; simp only [H, S, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hHh : H.IsHermitian := by
    ext i j
    simp [H, Matrix.conjTranspose_apply, smul_eq_mul]; ring
  have hSh : Sᴴ = -S := by
    ext i j
    simp [S, Matrix.conjTranspose_apply, smul_eq_mul]; ring
  have hH_real : H = (1 / 2 : ℝ) • (A + Aᴴ) := (real_smul_half_eq (A + Aᴴ)).symm
  have hHpsd : H.PosSemidef := by
    rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose] at hA
    rw [hH_real]; exact hA.smul (by positivity : (0 : ℝ) ≤ 1 / 2)
  have hHpd : H.PosDef ↔ A.IsStrictlyAccretive := by
    rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, hH_real]
    refine ⟨fun h ↦ ?_, fun h ↦ h.smul (by positivity : (0 : ℝ) < 1 / 2)⟩
    simpa [smul_smul] using h.smul (by positivity : (0 : ℝ) < 2)
  exact ⟨⟨hadd.symm, isAccretive_of_posSemidef hHpsd, isAccretive_of_skewHermitian hSh⟩,
    hHh, hSh, hHpd, ppsPrecond_real_smul_one hα H S,
    accretiveCayley_mem_unitaryGroup_of_skewHermitian
      ((skewHermitian_tildeMat_iff (posDef_real_smul_one hα) S).mpr hSh)⟩

/-- **PSS specialization**: taking `Sigma = (α : ℂ) • 1` (`0 < α`), strictly accretive `P₁`,
and skew-Hermitian `P₂` yields the PSS method. -/
theorem pss_specialization {A P₁ P₂ : Matrix ι ι ℂ} (hA : A = P₁ + P₂)
    (hP₁ : P₁.IsStrictlyAccretive) (hP₂ : P₂ᴴ = -P₂) {α : ℝ} (hα : 0 < α) :
    IsPPSplitting A P₁ P₂ ∧
      ppsPrecond ((α : ℂ) • 1) P₁ P₂ =
        (α⁻¹ : ℂ) • (((α : ℂ) • 1 + P₁) * ((α : ℂ) • 1 + P₂)) ∧
      (tildeMat ((α : ℂ) • 1) P₂).accretiveCayley ∈ Matrix.unitaryGroup ι ℂ :=
  ⟨⟨hA, hP₁.isAccretive, isAccretive_of_skewHermitian hP₂⟩, ppsPrecond_real_smul_one hα P₁ P₂,
    accretiveCayley_mem_unitaryGroup_of_skewHermitian
      ((skewHermitian_tildeMat_iff (posDef_real_smul_one hα) P₂).mpr hP₂)⟩

/-- Scalar scaling preserves normality (`IsStarNormal`). -/
theorem isStarNormal_tildeMat_real_smul_one {α : ℝ} (hα : 0 < α) {P : Matrix ι ι ℂ}
    [hP : IsStarNormal P] : IsStarNormal (tildeMat ((α : ℂ) • 1) P) := by
  rw [tildeMat_real_smul_one hα]; refine ⟨?_⟩
  have hcomm := hP.star_comm_self.eq
  simp only [Commute, SemiconjBy, star_smul, smul_mul_assoc, mul_smul_comm, hcomm]
  rw [smul_comm]

/-- **NSS specialization**: taking `Sigma = (α : ℂ) • 1` (`0 < α`), strictly accretive normal
`P₁`, and skew-Hermitian `P₂` preserves normality of `tildeMat ((α : ℂ) • 1) P₁` and yields the
NSS method. -/
theorem nss_specialization {A P₁ P₂ : Matrix ι ι ℂ} (hA : A = P₁ + P₂)
    (hP₁ : P₁.IsStrictlyAccretive) [IsStarNormal P₁] (hP₂ : P₂ᴴ = -P₂) {α : ℝ} (hα : 0 < α) :
    IsPPSplitting A P₁ P₂ ∧
      IsStarNormal (tildeMat ((α : ℂ) • 1) P₁) ∧
      ppsPrecond ((α : ℂ) • 1) P₁ P₂ =
        (α⁻¹ : ℂ) • (((α : ℂ) • 1 + P₁) * ((α : ℂ) • 1 + P₂)) :=
  ⟨⟨hA, hP₁.isAccretive, isAccretive_of_skewHermitian hP₂⟩,
    isStarNormal_tildeMat_real_smul_one hα, ppsPrecond_real_smul_one hα P₁ P₂⟩

/-- **GHSS specialization**: for `A = H₁ + H₂ + S` with `H₁, H₂` HPSD and `S` skew-Hermitian,
setting `P₁ = H₁`, `P₂ = H₂ + S`, and `Sigma = (α : ℂ) • 1` (`0 < α`) gives a PP splitting of
`A` matching the GHSS half-steps and preconditioner. -/
theorem ghss_specialization {A H₁ H₂ S : Matrix ι ι ℂ} (hA : A = H₁ + H₂ + S)
    (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef) (hS : Sᴴ = -S) {α : ℝ} (hα : 0 < α) :
    IsPPSplitting A H₁ (H₂ + S) ∧
      ppsPrecond ((α : ℂ) • 1) H₁ (H₂ + S) =
        (α⁻¹ : ℂ) • (((α : ℂ) • 1 + H₁) * ((α : ℂ) • 1 + (H₂ + S))) := by
  have hP₂ : (H₂ + S).IsAccretive :=
    isAccretive_add (isAccretive_of_posSemidef hH₂) (isAccretive_of_skewHermitian hS)
  refine ⟨⟨by rw [hA, add_assoc], isAccretive_of_posSemidef hH₁, hP₂⟩, ?_⟩
  rw [ppsPrecond_real_smul_one hα]

end Specializations

section FinTwoWitness

/-- Concrete `Fin 2` non-vacuity witness: genuinely non-Hermitian `A = P₁ + P₂` with PSD-not-PD
non-Hermitian summands `P₁`, `P₂` and non-scalar HPD shift `Sigma = diagonal ![4, 9]`, verifying
`IsPPSplitting`, nonsingularity of `A`, and all PPS splitting and iteration identities. -/
theorem exists_pps_witness_fin_two :
    ∃ A P₁ P₂ Sigma : Matrix (Fin 2) (Fin 2) ℂ,
      Sigma.PosDef ∧
      (¬ ∃ c : ℂ, Sigma = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ¬ A.IsHermitian ∧ ¬ P₁.IsHermitian ∧ ¬ P₂.IsHermitian ∧
      ¬ P₁.IsStrictlyAccretive ∧ ¬ P₂.IsStrictlyAccretive ∧
      IsPPSplitting A P₁ P₂ ∧
      A.IsStrictlyAccretive ∧ IsUnit A ∧
      A.IsMatrixSplitting (ppsM Sigma P₁ P₂) (ppsN Sigma P₁ P₂) ∧
      ppsIterMatrix Sigma P₁ P₂ =
        Matrix.splittingIterMatrix (ppsM Sigma P₁ P₂) (ppsN Sigma P₁ P₂) := by
  let Sigma : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(4 : ℂ), 9]
  let P₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (1 : ℂ) else if j = 0 then (-1 : ℂ) else 0
  let P₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else (-2 : ℂ)) else if j = 0 then (2 : ℂ) else 1
  let A : Matrix (Fin 2) (Fin 2) ℂ := P₁ + P₂
  have hSigma : Sigma.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hSigma_nsc : ¬ ∃ c : ℂ, Sigma = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rintro ⟨c, hc⟩
    have h00 := congr_fun (congr_fun hc 0) 0; have h11 := congr_fun (congr_fun hc 1) 1
    simp only [Sigma, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
    norm_num [← h00] at h11
  have hAh : ¬ A.IsHermitian := fun h ↦ by
    have h01 := h.apply 0 1; simp [A, P₁, P₂] at h01; norm_num at h01
  have hP₁h : ¬ P₁.IsHermitian := fun h ↦ by
    have h01 := h.apply 0 1; simp [P₁] at h01; norm_num at h01
  have hP₂h : ¬ P₂.IsHermitian := fun h ↦ by
    have h01 := h.apply 0 1; simp [P₂] at h01; norm_num at h01
  have hP₁_sum : P₁ + P₁ᴴ = Matrix.diagonal ![(2 : ℂ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₁, Matrix.conjTranspose_apply]; norm_num
  have hP₂_sum : P₂ + P₂ᴴ = Matrix.diagonal ![(0 : ℂ), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₂, Matrix.conjTranspose_apply]; norm_num
  have hA_sum : A + Aᴴ = Matrix.diagonal ![(2 : ℂ), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, P₁, P₂, Matrix.conjTranspose_apply] <;> norm_num
  have hP₁_acc : P₁.IsAccretive := by
    rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose, hP₁_sum,
      Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hP₂_acc : P₂.IsAccretive := by
    rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose, hP₂_sum,
      Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hP₁_npd : ¬ P₁.IsStrictlyAccretive := fun h ↦ by
    rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, hP₁_sum,
      Matrix.posDef_diagonal_iff] at h; have h1 := h 1; norm_num at h1
  have hP₂_npd : ¬ P₂.IsStrictlyAccretive := fun h ↦ by
    rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, hP₂_sum,
      Matrix.posDef_diagonal_iff] at h; have h0 := h 0; norm_num at h0
  have hA_pd : A.IsStrictlyAccretive := by
    rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, hA_sum, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hsplit : IsPPSplitting A P₁ P₂ := ⟨rfl, hP₁_acc, hP₂_acc⟩
  exact ⟨A, P₁, P₂, Sigma, hSigma, hSigma_nsc, hAh, hP₁h, hP₂h, hP₁_npd, hP₂_npd, hsplit, hA_pd,
    hA_pd.isUnit, isMatrixSplitting_pps hsplit hSigma,
    ppsIterMatrix_eq_splittingIterMatrix hSigma hP₁_acc hP₂_acc⟩

end FinTwoWitness

end Papers.arxiv_2503_02361

end
