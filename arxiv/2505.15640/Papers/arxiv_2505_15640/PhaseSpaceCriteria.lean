module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ninoslav Truhar, Krešimir Veselić,
   "Damping optimization of discrete mechanical systems -- rod/string model", arXiv:2505.15640v1,
   https://arxiv.org/abs/2505.15640. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15640.Prerequisites.Analysis.Matrix.CompanionLyapunov
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Sqrt

/-!
# Phase-Space Optimization Criteria for Mechanical Vibrations

Formalization of Sections 1 and 2 of Ninoslav Truhar and Krešimir Veselić,
*Damping optimization of discrete mechanical systems -- rod/string model* (`arXiv:2505.15640v1`):

1. **Phase-space ODE reduction, spectral truncation, and energy norm**: reduction of
   `M x'' + v D x' + K x = 0` via `phaseSpaceTransform` to `y' = phaseSpaceMatrix Ω C *ᵥ y`
   (`hasDerivAt_phaseSpaceTransform`), the total-energy Euclidean norm identity
   (`dotProduct_phaseSpaceTransform_self`), and spectral truncation matrices (`freqCutDiag`,
   `energyCutMatrix`).
2. **Trace duality for Lyapunov equations**: `trace_mul_lyapunov_duality`,
   `trace_dual_lyapunov_eq`, `trace_infiniteControllabilityGramian_eq`, and
   `trace_infiniteControllabilityGramian_eq_lyapunovTransposeSolve`.
3. **Displacement criterion, `$J$`-symmetry, and Proposition 1**: `dispRightHandSide`,
   `displacementWeightMatrix`, `posDef_dispWeightBlock`, `displacementGramian`, continuous
   Lyapunov equation and uniqueness (`lyapunov_displacementGramian`,
   `eq_displacementGramian_of_lyapunov`), improper integral form
   (`dotProduct_displacementGramian_mulVec`), positive definiteness (`posDef_of_lyapunov_disp`,
   `posDef_displacementGramian_of_isUnit_toBlocks₁₂`, `posDef_displacementGramian`), and
   `$J$`-symmetry trace identities (`phaseSpaceJ`, `isSymm_phaseSpaceJ`, `phaseSpaceJ_mul_self`,
   `phaseSpaceJ_conj_phaseSpaceMatrix`, `commute_phaseSpaceJ_fromBlocks_diag`,
   `trace_displacement_mul_proj_eq`, `trace_displacement_eq_trace_mul_primal`).
4. **One-dimensional damped oscillator**: `oscillatorMatrix1D`, `oscillatorLyap1D`, Hurwitz
   stability, explicit Lyapunov solution, and unique minimizers for the energy and displacement
   criteria.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `phaseSpaceMatrix`, `freqCutDiag`, `energyCutMatrix`, `phaseSpaceTransform`,
  `hasDerivAt_phaseSpaceTransform`, `dotProduct_phaseSpaceTransform_self`.
- `trace_mul_lyapunov_duality`, `trace_dual_lyapunov_eq`,
  `trace_infiniteControllabilityGramian_eq`,
  `trace_infiniteControllabilityGramian_eq_lyapunovTransposeSolve`.
- `dispRightHandSide`, `displacementWeightMatrix`, `posDef_dispWeightBlock`,
  `displacementGramian`, `lyapunov_displacementGramian`, `eq_displacementGramian_of_lyapunov`,
  `dotProduct_displacementGramian_mulVec`, `posDef_of_lyapunov_disp`,
  `posDef_displacementGramian_of_isUnit_toBlocks₁₂`, `posDef_displacementGramian`.
- `phaseSpaceJ`, `isSymm_phaseSpaceJ`, `phaseSpaceJ_mul_self`,
  `phaseSpaceJ_conj_phaseSpaceMatrix`, `commute_phaseSpaceJ_fromBlocks_diag`,
  `phaseSpaceJ_conj_fromBlocks_diag`, `trace_displacement_mul_proj_eq`,
  `trace_displacement_eq_trace_mul_primal`.
- `oscillatorMatrix1D`, `oscillatorLyap1D`, `isHurwitzStable_oscillatorMatrix1D`,
  `lyapunov_oscillatorLyap1D`, `trace_oscillatorLyap1D_energy`,
  `trace_oscillatorLyap1D_energy_ge`, `trace_oscillatorLyap1D_energy_min_iff`,
  `trace_oscillatorLyap1D_displacement`, `trace_oscillatorLyap1D_displacement_ge`,
  `trace_oscillatorLyap1D_displacement_min_iff`.

## Source correspondence

Corresponds to `OptDampPositMC2025.tex`, Sections 1 and 2 (lines 316–602):
- Eq. (1) and Eqs. (6)–(10) (lines 109–112, 322–355): `phaseSpaceMatrix`, `phaseSpaceTransform`,
  `hasDerivAt_phaseSpaceTransform`, `dotProduct_phaseSpaceTransform_self`.
- Eq. (13) (lines 195, 378–380): `freqCutDiag`, `energyCutMatrix`.
- Eqs. (11)–(15) (lines 366–394): `trace_dual_lyapunov_eq`,
  `trace_infiniteControllabilityGramian_eq`.
- Eqs. (18)–(22) (lines 445–479): `dispRightHandSide`, `displacementWeightMatrix`,
  `posDef_dispWeightBlock`, `displacementGramian`, `lyapunov_displacementGramian`,
  `dotProduct_displacementGramian_mulVec`.
- Proposition 1 (lines 480–490): `posDef_of_lyapunov_disp`, `posDef_displacementGramian`.
- Lines 492–525: `phaseSpaceJ`, `isSymm_phaseSpaceJ`, `phaseSpaceJ_mul_self`,
  `phaseSpaceJ_conj_phaseSpaceMatrix`, `commute_phaseSpaceJ_fromBlocks_diag`,
  `trace_displacement_eq_trace_mul_primal`, `trace_displacement_mul_proj_eq`.
- Example 1 (lines 532–602): `oscillatorMatrix1D`, `oscillatorLyap1D`, `lyapunov_oscillatorLyap1D`,
  `trace_oscillatorLyap1D_energy_min_iff`, `trace_oscillatorLyap1D_displacement_min_iff`.
-/

public section

namespace Papers.arxiv_2505_15640

noncomputable section

open Matrix

/-! ### 1. Phase-Space Reduction and Total Energy Norm -/

section PhaseSpaceMatrix

variable {ι : Type*}

/-- Block phase-space system matrix `[[0, Ω], [-Ω, -C]]` on `ι ⊕ ι` associated with modal
frequency matrix `Ω` and modal damping matrix `C`. -/
@[expose] def phaseSpaceMatrix (Ω C : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 0 Ω (-Ω) (-C)

/-- Definitional expansion of `phaseSpaceMatrix`. -/
theorem phaseSpaceMatrix_def (Ω C : Matrix ι ι ℝ) :
    phaseSpaceMatrix Ω C = Matrix.fromBlocks 0 Ω (-Ω) (-C) := rfl

@[simp, grind =] theorem toBlocks₁₁_phaseSpaceMatrix (Ω C : Matrix ι ι ℝ) :
    (phaseSpaceMatrix Ω C).toBlocks₁₁ = 0 := rfl
@[simp, grind =] theorem toBlocks₁₂_phaseSpaceMatrix (Ω C : Matrix ι ι ℝ) :
    (phaseSpaceMatrix Ω C).toBlocks₁₂ = Ω := rfl
@[simp, grind =] theorem toBlocks₂₁_phaseSpaceMatrix (Ω C : Matrix ι ι ℝ) :
    (phaseSpaceMatrix Ω C).toBlocks₂₁ = -Ω := rfl
@[simp, grind =] theorem toBlocks₂₂_phaseSpaceMatrix (Ω C : Matrix ι ι ℝ) :
    (phaseSpaceMatrix Ω C).toBlocks₂₂ = -C := rfl

@[simp, grind =] theorem phaseSpaceMatrix_apply₁₁ (Ω C : Matrix ι ι ℝ) (i j : ι) :
    phaseSpaceMatrix Ω C (Sum.inl i) (Sum.inl j) = 0 := rfl
@[simp, grind =] theorem phaseSpaceMatrix_apply₁₂ (Ω C : Matrix ι ι ℝ) (i j : ι) :
    phaseSpaceMatrix Ω C (Sum.inl i) (Sum.inr j) = Ω i j := rfl
@[simp, grind =] theorem phaseSpaceMatrix_apply₂₁ (Ω C : Matrix ι ι ℝ) (i j : ι) :
    phaseSpaceMatrix Ω C (Sum.inr i) (Sum.inl j) = -Ω i j := rfl
@[simp, grind =] theorem phaseSpaceMatrix_apply₂₂ (Ω C : Matrix ι ι ℝ) (i j : ι) :
    phaseSpaceMatrix Ω C (Sum.inr i) (Sum.inr j) = -C i j := rfl

@[simp, grind =] theorem transpose_phaseSpaceMatrix (Ω C : Matrix ι ι ℝ) :
    (phaseSpaceMatrix Ω C)ᵀ = Matrix.fromBlocks 0 (-Ωᵀ) Ωᵀ (-Cᵀ) := by
  rw [phaseSpaceMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_neg, Matrix.transpose_neg]

end PhaseSpaceMatrix

section SpectralCutoff

/-- Spectral cutoff indicator selecting the first `s` modes `0, …, s - 1` of `Fin n`. -/
@[expose] def freqCutDiag (n s : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.1 < s then 1 else 0

/-- Definitional expansion of `freqCutDiag`. -/
theorem freqCutDiag_def (n s : ℕ) :
    freqCutDiag n s = fun i : Fin n ↦ if i.1 < s then 1 else 0 := rfl

@[simp, grind =] theorem freqCutDiag_apply (n s : ℕ) (i : Fin n) :
    freqCutDiag n s i = if i.1 < s then 1 else 0 := rfl

/-- Spectral cutoff projection `Z = Z_s ⊕ Z_s` (Eq. (13)) for calming the first `s`
undamped eigenfrequencies. -/
@[expose] def energyCutMatrix (n s : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal (freqCutDiag n s)) 0 0 (Matrix.diagonal (freqCutDiag n s))

/-- Definitional expansion of `energyCutMatrix`. -/
theorem energyCutMatrix_def (n s : ℕ) :
    energyCutMatrix n s =
      Matrix.fromBlocks (Matrix.diagonal (freqCutDiag n s)) 0 0
        (Matrix.diagonal (freqCutDiag n s)) := rfl

@[simp, grind =] theorem toBlocks₁₁_energyCutMatrix (n s : ℕ) :
    (energyCutMatrix n s).toBlocks₁₁ = Matrix.diagonal (freqCutDiag n s) := rfl
@[simp, grind =] theorem toBlocks₁₂_energyCutMatrix (n s : ℕ) :
    (energyCutMatrix n s).toBlocks₁₂ = 0 := rfl
@[simp, grind =] theorem toBlocks₂₁_energyCutMatrix (n s : ℕ) :
    (energyCutMatrix n s).toBlocks₂₁ = 0 := rfl
@[simp, grind =] theorem toBlocks₂₂_energyCutMatrix (n s : ℕ) :
    (energyCutMatrix n s).toBlocks₂₂ = Matrix.diagonal (freqCutDiag n s) := rfl

@[simp] theorem isSymm_energyCutMatrix (n s : ℕ) :
    (energyCutMatrix n s).IsSymm := by
  rw [Matrix.IsSymm, energyCutMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.diagonal_transpose]

end SpectralCutoff

section PhaseSpaceReduction

variable {ι : Type*} [Fintype ι]

/-- Action of `phaseSpaceMatrix Ω C` on a block state vector `y : ι ⊕ ι → ℝ`. -/
theorem phaseSpaceMatrix_mulVec (Ω C : Matrix ι ι ℝ) (y : ι ⊕ ι → ℝ) :
    phaseSpaceMatrix Ω C *ᵥ y =
      Sum.elim (Ω *ᵥ (y ∘ Sum.inr)) (-Ω *ᵥ (y ∘ Sum.inl) - C *ᵥ (y ∘ Sum.inr)) := by
  rw [phaseSpaceMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add]
  simp only [sub_eq_add_neg, Matrix.neg_mulVec]

variable [DecidableEq ι]

/-- Phase-space state transformation `(x, x') ↦ (Ω *ᵥ (Φ⁻¹ *ᵥ x), Φ⁻¹ *ᵥ x')` on `ι ⊕ ι → ℝ`. -/
@[expose] def phaseSpaceTransform (Ω Φ : Matrix ι ι ℝ) (x x' : ι → ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (Ω *ᵥ (Φ⁻¹ *ᵥ x)) (Φ⁻¹ *ᵥ x')

/-- Definitional expansion of `phaseSpaceTransform`. -/
theorem phaseSpaceTransform_def (Ω Φ : Matrix ι ι ℝ) (x x' : ι → ℝ) :
    phaseSpaceTransform Ω Φ x x' = Sum.elim (Ω *ᵥ (Φ⁻¹ *ᵥ x)) (Φ⁻¹ *ᵥ x') := rfl

@[simp, grind =] theorem phaseSpaceTransform_inl (Ω Φ : Matrix ι ι ℝ) (x x' : ι → ℝ) (i : ι) :
    phaseSpaceTransform Ω Φ x x' (Sum.inl i) = (Ω *ᵥ (Φ⁻¹ *ᵥ x)) i := rfl
@[simp, grind =] theorem phaseSpaceTransform_inr (Ω Φ : Matrix ι ι ℝ) (x x' : ι → ℝ) (i : ι) :
    phaseSpaceTransform Ω Φ x x' (Sum.inr i) = (Φ⁻¹ *ᵥ x') i := rfl
@[simp, grind =] theorem phaseSpaceTransform_comp_inl (Ω Φ : Matrix ι ι ℝ) (x x' : ι → ℝ) :
    phaseSpaceTransform Ω Φ x x' ∘ Sum.inl = Ω *ᵥ (Φ⁻¹ *ᵥ x) := rfl
@[simp, grind =] theorem phaseSpaceTransform_comp_inr (Ω Φ : Matrix ι ι ℝ) (x x' : ι → ℝ) :
    phaseSpaceTransform Ω Φ x x' ∘ Sum.inr = Φ⁻¹ *ᵥ x' := rfl

private lemma hasDerivAt_mulVec_coord {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    {x : ℝ → n → ℝ} {x' : n → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) (i : m) :
    HasDerivAt (fun s ↦ (M *ᵥ x s) i) ((M *ᵥ x') i) t := by
  have hcoord : ∀ j, HasDerivAt (fun s ↦ x s j) (x' j) t := hasDerivAt_pi.mp hx
  simpa only [Matrix.mulVec, dotProduct] using
    HasDerivAt.fun_sum fun j _ ↦ (hcoord j).const_mul (M i j)

private lemma mul_inv_mulVec_eq {M : Matrix ι ι ℝ} (hM : IsUnit M) (x : ι → ℝ) :
    M *ᵥ (M⁻¹ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.one_mulVec]

/-- **First-order phase-space reduction of the damped mechanical ODE**: given simultaneous
congruence `Φᵀ * K * Φ = Ω ^ 2`, `Φᵀ * M * Φ = 1` with invertible `Φ` and modal damping
`C = v • (Φᵀ * D * Φ)`, any solution `(x, x', x'')` of `M *ᵥ x'' + (v • D) *ᵥ x' + K *ᵥ x = 0`
transforms via `phaseSpaceTransform Ω Φ` into a solution of `y' = phaseSpaceMatrix Ω C *ᵥ y`. -/
theorem hasDerivAt_phaseSpaceTransform {M K D Φ Ω C : Matrix ι ι ℝ} {v : ℝ}
    {x x' x'' : ℝ → ι → ℝ} (hK : Φᵀ * K * Φ = Ω ^ 2) (hM : Φᵀ * M * Φ = 1)
    (hΦ : IsUnit Φ) (hC : C = v • (Φᵀ * D * Φ))
    (hx : ∀ t, HasDerivAt x (x' t) t) (hx' : ∀ t, HasDerivAt x' (x'' t) t)
    (hode : ∀ t, M *ᵥ x'' t + (v • D) *ᵥ x' t + K *ᵥ x t = 0) :
    ∀ t, HasDerivAt (fun s ↦ phaseSpaceTransform Ω Φ (x s) (x' s))
      (phaseSpaceMatrix Ω C *ᵥ phaseSpaceTransform Ω Φ (x t) (x' t)) t := by
  intro t
  rw [hasDerivAt_pi]
  rintro (i | i) <;> rw [phaseSpaceMatrix_mulVec]
  · simpa only [phaseSpaceTransform_inl, phaseSpaceTransform_comp_inr, Sum.elim_inl,
      Matrix.mulVec_mulVec] using hasDerivAt_mulVec_coord (Ω * Φ⁻¹) (hx t) i
  · have hacc : Φ⁻¹ *ᵥ x'' t = -Ω *ᵥ (Ω *ᵥ (Φ⁻¹ *ᵥ x t)) - C *ᵥ (Φ⁻¹ *ᵥ x' t) := by
      have h0 : Φᵀ *ᵥ (M *ᵥ x'' t + (v • D) *ᵥ x' t + K *ᵥ x t) = 0 := by
        rw [hode t, Matrix.mulVec_zero]
      have hΦ_inv : Φ⁻¹ * Φ = 1 :=
        Matrix.nonsing_inv_mul Φ ((Matrix.isUnit_iff_isUnit_det Φ).mp hΦ)
      have h1 : Φᵀ *ᵥ (M *ᵥ x'' t) = Φ⁻¹ *ᵥ x'' t := by
        rw [← mul_inv_mulVec_eq hΦ (x'' t)]
        simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hM, Matrix.one_mul, hΦ_inv]
      have h2 : Φᵀ *ᵥ ((v • D) *ᵥ x' t) = C *ᵥ (Φ⁻¹ *ᵥ x' t) := by
        rw [← mul_inv_mulVec_eq hΦ (x' t)]
        simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
        rw [hC]
        simp only [Matrix.smul_mul, Matrix.mul_assoc, hΦ_inv, Matrix.mul_one]
      have h3 : Φᵀ *ᵥ (K *ᵥ x t) = Ω *ᵥ (Ω *ᵥ (Φ⁻¹ *ᵥ x t)) := by
        rw [← mul_inv_mulVec_eq hΦ (x t)]
        simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hK, sq]
        rw [Matrix.mul_assoc (Ω * Ω) Φ⁻¹ Φ, hΦ_inv, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, h3] at h0
      rw [Matrix.neg_mulVec]
      ext j
      have hj := congrFun h0 j
      simp only [Pi.add_apply, Pi.zero_apply] at hj
      simp only [Pi.sub_apply, Pi.neg_apply]
      linarith
    simpa only [phaseSpaceTransform_inr, phaseSpaceTransform_comp_inl, phaseSpaceTransform_comp_inr,
      Sum.elim_inr, hacc] using hasDerivAt_mulVec_coord Φ⁻¹ (hx' t) i

/-- **Total energy quadratic form identity**: under `Φᵀ * K * Φ = Ω ^ 2`, `Φᵀ * M * Φ = 1`,
`IsUnit Φ`, and `Ω.IsSymm`, the squared Euclidean norm of `y = phaseSpaceTransform Ω Φ x x'`
equals `x ⬝ᵥ (K *ᵥ x) + x' ⬝ᵥ (M *ᵥ x')`, i.e., twice the total mechanical energy. -/
theorem dotProduct_phaseSpaceTransform_self {M K Φ Ω : Matrix ι ι ℝ} {x x' : ι → ℝ}
    (hK : Φᵀ * K * Φ = Ω ^ 2) (hM : Φᵀ * M * Φ = 1) (hΦ : IsUnit Φ) (hΩ : Ω.IsSymm) :
    phaseSpaceTransform Ω Φ x x' ⬝ᵥ phaseSpaceTransform Ω Φ x x' =
      x ⬝ᵥ (K *ᵥ x) + x' ⬝ᵥ (M *ᵥ x') := by
  rw [Matrix.dotProduct_block, phaseSpaceTransform_comp_inl, phaseSpaceTransform_comp_inr]
  have hΦ_mul : Φ * Φ⁻¹ = 1 := Matrix.mul_nonsing_inv Φ ((Matrix.isUnit_iff_isUnit_det Φ).mp hΦ)
  have hx_eq : Φ *ᵥ (Φ⁻¹ *ᵥ x) = x := mul_inv_mulVec_eq hΦ x
  have hx'_eq : Φ *ᵥ (Φ⁻¹ *ᵥ x') = x' := mul_inv_mulVec_eq hΦ x'
  have hquad : ∀ (S : Matrix ι ι ℝ) (u : ι → ℝ),
      (Φ⁻¹ *ᵥ u) ⬝ᵥ ((Φᵀ * S * Φ) *ᵥ (Φ⁻¹ *ᵥ u)) = u ⬝ᵥ (S *ᵥ u) := fun S u ↦ by
    calc (Φ⁻¹ *ᵥ u) ⬝ᵥ ((Φᵀ * S * Φ) *ᵥ (Φ⁻¹ *ᵥ u))
        = (Φ⁻¹ *ᵥ u) ⬝ᵥ (Φᵀ *ᵥ (S *ᵥ (Φ *ᵥ (Φ⁻¹ *ᵥ u)))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hΦ_mul, Matrix.mul_one]
      _ = ((Φᵀ)ᵀ *ᵥ (Φ⁻¹ *ᵥ u)) ⬝ᵥ (S *ᵥ u) := by
            rw [mul_inv_mulVec_eq hΦ u, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = u ⬝ᵥ (S *ᵥ u) := by rw [Matrix.transpose_transpose, mul_inv_mulVec_eq hΦ u]
  have h1 : (Ω *ᵥ (Φ⁻¹ *ᵥ x)) ⬝ᵥ (Ω *ᵥ (Φ⁻¹ *ᵥ x)) = x ⬝ᵥ (K *ᵥ x) := by
    calc (Ω *ᵥ (Φ⁻¹ *ᵥ x)) ⬝ᵥ (Ω *ᵥ (Φ⁻¹ *ᵥ x))
        = (Ωᵀ *ᵥ (Ω *ᵥ (Φ⁻¹ *ᵥ x))) ⬝ᵥ (Φ⁻¹ *ᵥ x) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = (Φ⁻¹ *ᵥ x) ⬝ᵥ ((Φᵀ * K * Φ) *ᵥ (Φ⁻¹ *ᵥ x)) := by
            rw [dotProduct_comm, Matrix.mulVec_mulVec, hΩ.eq, ← sq, hK]
      _ = x ⬝ᵥ (K *ᵥ x) := hquad K x
  have h2 : (Φ⁻¹ *ᵥ x') ⬝ᵥ (Φ⁻¹ *ᵥ x') = x' ⬝ᵥ (M *ᵥ x') := by
    calc (Φ⁻¹ *ᵥ x') ⬝ᵥ (Φ⁻¹ *ᵥ x')
        = (Φ⁻¹ *ᵥ x') ⬝ᵥ ((Φᵀ * M * Φ) *ᵥ (Φ⁻¹ *ᵥ x')) := by rw [hM, Matrix.one_mulVec]
      _ = x' ⬝ᵥ (M *ᵥ x') := hquad M x'
  rw [h1, h2]

end PhaseSpaceReduction

/-! ### 2. Trace Duality for Primal and Dual Lyapunov Equations -/

section LyapunovTraceDuality

/-- **General Lyapunov trace duality**: if `Aᵀ * X + X * A = -Z` and `A * Y + Y * Aᵀ = -P`, then
`(X * P).trace = (Z * Y).trace`. -/
theorem trace_mul_lyapunov_duality {κ : Type*} [Fintype κ] {A X Y P Z : Matrix κ κ ℝ}
    (hX : Aᵀ * X + X * A = -Z) (hY : A * Y + Y * Aᵀ = -P) :
    (X * P).trace = (Z * Y).trace := by
  calc (X * P).trace
      = -(X * (-P)).trace := by rw [Matrix.mul_neg, Matrix.trace_neg, neg_neg]
    _ = -((X * A * Y).trace + (X * Y * Aᵀ).trace) := by
          rw [← hY]; simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_assoc]
    _ = -(((Aᵀ * X + X * A) * Y).trace) := by
          rw [Matrix.trace_mul_cycle X Y Aᵀ, Matrix.add_mul, Matrix.trace_add,
            add_comm (X * A * Y).trace]
    _ = (Z * Y).trace := by rw [hX, Matrix.neg_mul, Matrix.trace_neg, neg_neg]

/-- **Primal/dual Lyapunov trace identity**: if `Aᵀ * X + X * A = -1` and `A * Y + Y * Aᵀ = -Z`,
then `Y.trace = (Z * X).trace`. -/
theorem trace_dual_lyapunov_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {A X Y Z : Matrix κ κ ℝ}
    (hX : Aᵀ * X + X * A = -1) (hY : A * Y + Y * Aᵀ = -Z) :
    Y.trace = (Z * X).trace := by
  have h := trace_mul_lyapunov_duality hX hY
  rw [Matrix.one_mul] at h
  rw [Matrix.trace_mul_comm Z X, ← h, Matrix.trace_mul_comm]

/-- **Controllability Gramian trace duality**: when `A` is Hurwitz stable and `Aᵀ * X + X * A = -1`,
the trace of `Matrix.infiniteControllabilityGramian A B` equals `((B * Bᵀ) * X).trace`. -/
theorem trace_infiniteControllabilityGramian_eq {κ m : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype m] {A X : Matrix κ κ ℝ} (hA : A.IsHurwitzStable) (B : Matrix κ m ℝ)
    (hX : Aᵀ * X + X * A = -1) :
    (Matrix.infiniteControllabilityGramian A B).trace = ((B * Bᵀ) * X).trace :=
  trace_dual_lyapunov_eq hX (hA.mul_infiniteControllabilityGramian_add_mul_transpose B)

/-- **Controllability Gramian trace formula via `Matrix.lyapunovTransposeSolve`**: for
Hurwitz-stable `A`, `(Matrix.infiniteControllabilityGramian A B).trace` equals
`((B * Bᵀ) * Matrix.lyapunovTransposeSolve A (-1)).trace`. -/
theorem trace_infiniteControllabilityGramian_eq_lyapunovTransposeSolve {κ m : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype m] {A : Matrix κ κ ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix κ m ℝ) :
    (Matrix.infiniteControllabilityGramian A B).trace =
      ((B * Bᵀ) * Matrix.lyapunovTransposeSolve A (-1)).trace := by
  refine trace_infiniteControllabilityGramian_eq hA B ?_
  rw [add_comm]
  exact hA.mul_lyapunovTransposeSolve_add (-1)

end LyapunovTraceDuality

/-! ### 3. Displacement Criterion, Positive Definiteness, and `$J$`-Symmetry -/

section DisplacementCriterion

section DispRHS

variable {ι : Type*}

/-- Displacement right-hand side `fromBlocks KhatInv 0 0 0` on `ι ⊕ ι` (Eq. (21)). -/
@[expose] def dispRightHandSide (KhatInv : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks KhatInv 0 0 0

/-- Definitional expansion of `dispRightHandSide`. -/
theorem dispRightHandSide_def (KhatInv : Matrix ι ι ℝ) :
    dispRightHandSide KhatInv = Matrix.fromBlocks KhatInv 0 0 0 := rfl

@[simp, grind =] theorem toBlocks₁₁_dispRightHandSide (KhatInv : Matrix ι ι ℝ) :
    (dispRightHandSide KhatInv).toBlocks₁₁ = KhatInv := rfl
@[simp, grind =] theorem toBlocks₁₂_dispRightHandSide (KhatInv : Matrix ι ι ℝ) :
    (dispRightHandSide KhatInv).toBlocks₁₂ = 0 := rfl
@[simp, grind =] theorem toBlocks₂₁_dispRightHandSide (KhatInv : Matrix ι ι ℝ) :
    (dispRightHandSide KhatInv).toBlocks₂₁ = 0 := rfl
@[simp, grind =] theorem toBlocks₂₂_dispRightHandSide (KhatInv : Matrix ι ι ℝ) :
    (dispRightHandSide KhatInv).toBlocks₂₂ = 0 := rfl

end DispRHS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Block displacement weight matrix `fromBlocks (Ω⁻¹ * Φᵀ * Φ * Ω⁻¹) 0 0 0` on `ι ⊕ ι`. -/
@[expose] def displacementWeightMatrix (Ω Φ : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (Ω⁻¹ * Φᵀ * Φ * Ω⁻¹) 0 0 0

/-- Definitional expansion of `displacementWeightMatrix`. -/
theorem displacementWeightMatrix_def (Ω Φ : Matrix ι ι ℝ) :
    displacementWeightMatrix Ω Φ = Matrix.fromBlocks (Ω⁻¹ * Φᵀ * Φ * Ω⁻¹) 0 0 0 := rfl

theorem displacementWeightMatrix_eq_dispRightHandSide (Ω Φ : Matrix ι ι ℝ) :
    displacementWeightMatrix Ω Φ = dispRightHandSide (Ω⁻¹ * Φᵀ * Φ * Ω⁻¹) := rfl

@[simp, grind =] theorem toBlocks₁₁_displacementWeightMatrix (Ω Φ : Matrix ι ι ℝ) :
    (displacementWeightMatrix Ω Φ).toBlocks₁₁ = Ω⁻¹ * Φᵀ * Φ * Ω⁻¹ := rfl
@[simp, grind =] theorem toBlocks₁₂_displacementWeightMatrix (Ω Φ : Matrix ι ι ℝ) :
    (displacementWeightMatrix Ω Φ).toBlocks₁₂ = 0 := rfl
@[simp, grind =] theorem toBlocks₂₁_displacementWeightMatrix (Ω Φ : Matrix ι ι ℝ) :
    (displacementWeightMatrix Ω Φ).toBlocks₂₁ = 0 := rfl
@[simp, grind =] theorem toBlocks₂₂_displacementWeightMatrix (Ω Φ : Matrix ι ι ℝ) :
    (displacementWeightMatrix Ω Φ).toBlocks₂₂ = 0 := rfl

/-- Symmetry of `displacementWeightMatrix Ω Φ` when `Ω` is symmetric. -/
theorem isSymm_displacementWeightMatrix {Ω : Matrix ι ι ℝ} (hΩ : Ω.IsSymm) (Φ : Matrix ι ι ℝ) :
    (displacementWeightMatrix Ω Φ).IsSymm := by
  rw [Matrix.IsSymm, displacementWeightMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hΩ.eq, Matrix.mul_assoc,
    Matrix.mul_assoc]

private lemma isUnit_nonsing_inv {M : Matrix ι ι ℝ} (hM : IsUnit M) : IsUnit M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  exact ⟨⟨M⁻¹, M, Matrix.nonsing_inv_mul M hdet, Matrix.mul_nonsing_inv M hdet⟩, rfl⟩

/-- Positive definiteness of the upper-left displacement weight block `Ω⁻¹ * Φᵀ * Φ * Ω⁻¹` when `Ω`
and `Φ` are invertible and `Ω` is symmetric. -/
theorem posDef_dispWeightBlock {Ω Φ : Matrix ι ι ℝ} (hΩ : IsUnit Ω) (hΩ_symm : Ω.IsSymm)
    (hΦ : IsUnit Φ) : (Ω⁻¹ * Φᵀ * Φ * Ω⁻¹).PosDef := by
  have hB : IsUnit (Φ * Ω⁻¹) := hΦ.mul (isUnit_nonsing_inv hΩ)
  have hsymm : (Ω⁻¹ * Φᵀ * Φ * Ω⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hΩ_symm.eq, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  have hBx : (Φ * Ω⁻¹) *ᵥ x ≠ 0 := by
    intro h0
    exact hx ((Matrix.mulVec_injective_iff_isUnit.mpr hB) (by simpa using h0))
  have hquad : x ⬝ᵥ ((Ω⁻¹ * Φᵀ * Φ * Ω⁻¹) *ᵥ x) = ((Φ * Ω⁻¹) *ᵥ x) ⬝ᵥ ((Φ * Ω⁻¹) *ᵥ x) := by
    calc x ⬝ᵥ ((Ω⁻¹ * Φᵀ * Φ * Ω⁻¹) *ᵥ x)
        = x ⬝ᵥ (Ω⁻¹ *ᵥ (Φᵀ *ᵥ ((Φ * Ω⁻¹) *ᵥ x))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((Ω⁻¹)ᵀ *ᵥ x) ⬝ᵥ (Φᵀ *ᵥ ((Φ * Ω⁻¹) *ᵥ x)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (Φ *ᵥ ((Ω⁻¹)ᵀ *ᵥ x)) ⬝ᵥ ((Φ * Ω⁻¹) *ᵥ x) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = ((Φ * Ω⁻¹) *ᵥ x) ⬝ᵥ ((Φ * Ω⁻¹) *ᵥ x) := by
            rw [Matrix.transpose_nonsing_inv, hΩ_symm.eq, Matrix.mulVec_mulVec]
  rw [star_trivial, hquad]
  exact dotProduct_self_star_pos_iff.mpr hBx

/-- Infinite-horizon displacement observability Gramian on `ι ⊕ ι`, defined as
`Matrix.infiniteControllabilityGramian Aᵀ (Matrix.fromBlocks (Φ * Ω⁻¹) 0 0 0)ᵀ`. -/
@[expose] def displacementGramian (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (Ω Φ : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.infiniteControllabilityGramian Aᵀ
    (Matrix.fromBlocks (Φ * Ω⁻¹) 0 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)ᵀ

/-- Definitional expansion of `displacementGramian`. -/
theorem displacementGramian_def (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (Ω Φ : Matrix ι ι ℝ) :
    displacementGramian A Ω Φ =
      Matrix.infiniteControllabilityGramian Aᵀ
        (Matrix.fromBlocks (Φ * Ω⁻¹) 0 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)ᵀ := rfl

/-- Symmetry of `displacementGramian A Ω Φ`. -/
theorem isSymm_displacementGramian (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (Ω Φ : Matrix ι ι ℝ) :
    (displacementGramian A Ω Φ).IsSymm :=
  Matrix.isSymm_infiniteControllabilityGramian _ _

private lemma displacement_output_mul_transpose {Ω : Matrix ι ι ℝ} (hΩ : Ω.IsSymm)
    (Φ : Matrix ι ι ℝ) :
    (Matrix.fromBlocks (Φ * Ω⁻¹) 0 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)ᵀ *
        (Matrix.fromBlocks (Φ * Ω⁻¹) 0 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)ᵀᵀ =
      displacementWeightMatrix Ω Φ := by
  rw [Matrix.transpose_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hΩ.eq,
    displacementWeightMatrix_def]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_assoc]

/-- **Continuous Lyapunov equation for `displacementGramian`**: when `A` is Hurwitz stable and `Ω`
is symmetric, `Xhat = displacementGramian A Ω Φ` satisfies
`Aᵀ * Xhat + Xhat * A = -displacementWeightMatrix Ω Φ`. -/
theorem lyapunov_displacementGramian {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} {Ω : Matrix ι ι ℝ}
    (hA : A.IsHurwitzStable) (hΩ : Ω.IsSymm) (Φ : Matrix ι ι ℝ) :
    Aᵀ * displacementGramian A Ω Φ + displacementGramian A Ω Φ * A =
      -displacementWeightMatrix Ω Φ := by
  have hgram := hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose
    (Matrix.fromBlocks (Φ * Ω⁻¹) 0 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)ᵀ
  rw [Matrix.transpose_transpose, displacement_output_mul_transpose hΩ Φ] at hgram
  exact hgram

/-- `Matrix.lyapunovTransposeMap` form of `lyapunov_displacementGramian`. -/
theorem lyapunovTransposeMap_displacementGramian {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {Ω : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (hΩ : Ω.IsSymm) (Φ : Matrix ι ι ℝ) :
    Matrix.lyapunovTransposeMap A (displacementGramian A Ω Φ) = -displacementWeightMatrix Ω Φ := by
  rw [Matrix.lyapunovTransposeMap_apply]
  exact lyapunov_displacementGramian hA hΩ Φ

/-- **Lyapunov uniqueness for `displacementGramian`**: any solution `Xhat` to
`Aᵀ * Xhat + Xhat * A = -displacementWeightMatrix Ω Φ` for Hurwitz-stable `A` and symmetric `Ω`
coincides with `displacementGramian A Ω Φ`. -/
theorem eq_displacementGramian_of_lyapunov {A Xhat : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} {Ω : Matrix ι ι ℝ}
    (hA : A.IsHurwitzStable) (hΩ : Ω.IsSymm) (Φ : Matrix ι ι ℝ)
    (hXhat : Aᵀ * Xhat + Xhat * A = -displacementWeightMatrix Ω Φ) :
    Xhat = displacementGramian A Ω Φ := by
  refine hA.transpose.eq_of_mul_add_mul_transpose_eq ?_
  rw [Matrix.transpose_transpose]
  exact hXhat.trans (lyapunov_displacementGramian hA hΩ Φ).symm

/-- Solver representation `displacementGramian A Ω Φ = lyapunovTransposeSolve A (-Z)`. -/
theorem displacementGramian_eq_lyapunovTransposeSolve {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {Ω : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (hΩ : Ω.IsSymm) (Φ : Matrix ι ι ℝ) :
    displacementGramian A Ω Φ =
      Matrix.lyapunovTransposeSolve A (-displacementWeightMatrix Ω Φ) := by
  symm
  refine hA.lyapunovTransposeSolve_eq_of_eq ?_
  rw [add_comm]
  exact lyapunov_displacementGramian hA hΩ Φ

/-- **Total squared displacement integral**: for Hurwitz-stable `A` and initial state `y₀`,
`y₀ ⬝ᵥ (displacementGramian A Ω Φ *ᵥ y₀)` equals the improper integral of `‖x(t)‖₂ ^ 2` over
`[0, ∞)` where `y(t) = NormedSpace.exp (t • A) *ᵥ y₀` and
`x(t) = Φ *ᵥ (Ω⁻¹ *ᵥ (y(t) ∘ Sum.inl))`. -/
theorem dotProduct_displacementGramian_mulVec {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hA : A.IsHurwitzStable) (Ω Φ : Matrix ι ι ℝ) (y₀ : ι ⊕ ι → ℝ) :
    y₀ ⬝ᵥ (displacementGramian A Ω Φ *ᵥ y₀) =
      ∫ t in Set.Ici (0 : ℝ),
        ‖(WithLp.toLp 2 (Φ *ᵥ (Ω⁻¹ *ᵥ ((NormedSpace.exp (t • A) *ᵥ y₀) ∘ Sum.inl))) :
          EuclideanSpace ℝ ι)‖ ^ 2 := by
  rw [displacementGramian_def, hA.transpose.dotProduct_infiniteControllabilityGramian_mulVec]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  rw [Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.fromBlocks_mulVec,
    EuclideanSpace.norm_sq_eq]
  simp only [Matrix.zero_mulVec, add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, Real.norm_eq_abs, abs_mul_abs_self,
    Matrix.mulVec_mulVec, dotProduct, sq]

private lemma mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero {κ : Type*} [Fintype κ]
    {X : Matrix κ κ ℝ} (hX : X.PosSemidef) {z : κ → ℝ} (hz : z ⬝ᵥ (X *ᵥ z) = 0) :
    X *ᵥ z = 0 := by
  classical
  have hpsd : ∀ v : κ → ℝ, 0 ≤ v ⬝ᵥ (X *ᵥ v) := fun v ↦ by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 v
  ext i
  let w : κ → ℝ := Pi.single i 1
  have hsymm : X.IsSymm := hX.1
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (w ⬝ᵥ (X *ᵥ z)) + t ^ 2 * (w ⬝ᵥ (X *ᵥ w)) := by
    intro t
    have hnonneg : 0 ≤ (z + t • w) ⬝ᵥ (X *ᵥ (z + t • w)) := hpsd (z + t • w)
    have hzw : z ⬝ᵥ (X *ᵥ w) = w ⬝ᵥ (X *ᵥ z) := by
      calc z ⬝ᵥ (X *ᵥ w) = (Xᵀ *ᵥ z) ⬝ᵥ w := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = w ⬝ᵥ (X *ᵥ z) := by rw [hsymm.eq, dotProduct_comm]
    have hexp : (z + t • w) ⬝ᵥ (X *ᵥ (z + t • w)) =
        z ⬝ᵥ (X *ᵥ z) + 2 * t * (w ⬝ᵥ (X *ᵥ z)) + t ^ 2 * (w ⬝ᵥ (X *ᵥ w)) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hzw]
      ring
    linarith
  have hwz : w ⬝ᵥ (X *ᵥ z) = 0 := by
    by_contra hne
    let a := w ⬝ᵥ (X *ᵥ w)
    let b := w ⬝ᵥ (X *ᵥ z)
    have ha : 0 ≤ a := hpsd w
    by_cases ha0 : a = 0
    · have h1 := hquad (-b)
      simp only [a, b, ha0] at h1
      nlinarith [sq_pos_of_ne_zero hne]
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 := hquad (-b / a)
      have hcalc : 2 * (-b / a) * b + (-b / a) ^ 2 * a = -(b ^ 2 / a) := by
        field_simp [hapos.ne']; ring
      have hpos : 0 < b ^ 2 / a := div_pos (sq_pos_of_ne_zero hne) hapos
      linarith
  simpa [w, dotProduct, Pi.single_apply] using hwz

/-- **Proposition 1 (algebraic Lyapunov form)**: any positive semidefinite solution `Xhat` to
`Aᵀ * Xhat + Xhat * A = -dispRightHandSide KhatInv` with `A = phaseSpaceMatrix Ω C`,
`KhatInv.PosDef`, and `IsUnit Ω` is symmetric positive definite. -/
theorem posDef_of_lyapunov_disp {Ω C KhatInv : Matrix ι ι ℝ}
    {Xhat : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hXhat : Xhat.PosSemidef)
    (hlyap : (phaseSpaceMatrix Ω C)ᵀ * Xhat + Xhat * phaseSpaceMatrix Ω C =
      -dispRightHandSide KhatInv)
    (hKhat : KhatInv.PosDef) (hΩ : IsUnit Ω) :
    Xhat.PosDef := by
  let A := phaseSpaceMatrix Ω C
  have hpsd : ∀ v : ι ⊕ ι → ℝ, 0 ≤ v ⬝ᵥ (Xhat *ᵥ v) := fun v ↦ by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hXhat).2 v
  have hcomp_inl : ∀ w : ι ⊕ ι → ℝ,
      w ⬝ᵥ (Xhat *ᵥ w) = 0 → w ∘ Sum.inl = 0 := by
    intro w hw
    have hXw : Xhat *ᵥ w = 0 := mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero hXhat hw
    have hlyap_w : w ⬝ᵥ ((Aᵀ * Xhat + Xhat * A) *ᵥ w) = 0 := by
      have hXhatT : Xhatᵀ = Xhat := hXhat.1.eq
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hXw,
        Matrix.mulVec_zero, zero_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hXhatT, hXw, zero_dotProduct]
    rw [hlyap, Matrix.neg_mulVec, dotProduct_neg, neg_eq_zero, dispRightHandSide_def,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Matrix.dotProduct_block,
      Sum.elim_comp_inl, Sum.elim_comp_inr] at hlyap_w
    simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero] at hlyap_w
    by_contra hinl
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hKhat).2 (x := w ∘ Sum.inl) hinl
    rw [star_trivial] at hpos
    exact absurd hlyap_w (ne_of_gt hpos)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hXhat.1, fun z hz ↦ ?_⟩
  rw [star_trivial]
  refine lt_of_le_of_ne (hpsd z) fun hzero ↦ ?_
  have hz0 : z ⬝ᵥ (Xhat *ᵥ z) = 0 := hzero.symm
  have hz_inl : z ∘ Sum.inl = 0 := hcomp_inl z hz0
  have hXz : Xhat *ᵥ z = 0 := mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero hXhat hz0
  have hZ_z : dispRightHandSide KhatInv *ᵥ z = 0 := by
    rw [dispRightHandSide_def, Matrix.fromBlocks_mulVec, hz_inl, Matrix.mulVec_zero,
      Matrix.zero_mulVec, add_zero]
    ext k; rcases k with i | i <;> simp
  have hXAz : Xhat *ᵥ (A *ᵥ z) = 0 := by
    have h1 := congrArg (· *ᵥ z) hlyap
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hXz,
      Matrix.mulVec_zero, zero_add, Matrix.neg_mulVec, hZ_z, neg_zero] at h1
    exact h1
  have hAz_inl : (A *ᵥ z) ∘ Sum.inl = 0 := hcomp_inl (A *ᵥ z) (by rw [hXAz, dotProduct_zero])
  have hz_inr : z ∘ Sum.inr = 0 := by
    have hmul : (A *ᵥ z) ∘ Sum.inl = Ω *ᵥ (z ∘ Sum.inr) := by
      simp [A, phaseSpaceMatrix_mulVec]
    rw [hmul] at hAz_inl
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hΩ) (by simpa using hAz_inl)
  apply hz
  ext k
  rcases k with i | i
  · exact congrFun hz_inl i
  · exact congrFun hz_inr i

/-- **Positive definiteness of `displacementGramian` (general upper-right unit block)**: if `A` is
Hurwitz stable and `A.toBlocks₁₂`, `Ω`, and `Φ` are units, then
`(displacementGramian A Ω Φ).PosDef`. -/
theorem posDef_displacementGramian_of_isUnit_toBlocks₁₂ {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {Ω Φ : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (h12 : IsUnit A.toBlocks₁₂)
    (hΩ : IsUnit Ω) (hΦ : IsUnit Φ) :
    (displacementGramian A Ω Φ).PosDef := by
  rw [displacementGramian_def]
  refine hA.transpose.posDef_infiniteControllabilityGramian ?_
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  have hmul_inj : Function.Injective (Φ * Ω⁻¹).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (hΦ.mul (isUnit_nonsing_inv hΩ))
  have hv_inl : ∀ w : ι ⊕ ι → ℝ,
      (Matrix.fromBlocks (Φ * Ω⁻¹) 0 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *ᵥ w = 0 →
        w ∘ Sum.inl = 0 := by
    intro w hw
    have hinl :
        ((Matrix.fromBlocks (Φ * Ω⁻¹) 0 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *ᵥ w) ∘ Sum.inl = 0 := by
      rw [hw]; rfl
    rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero] at hinl
    exact hmul_inj (by simpa using hinl)
  have hv1 : v ∘ Sum.inl = 0 := hv_inl v (by simpa only [pow_zero, Matrix.mul_one] using hv 0)
  have hAv1 : (A *ᵥ v) ∘ Sum.inl = 0 :=
    hv_inl (A *ᵥ v) (by simpa only [pow_one, ← Matrix.mulVec_mulVec] using hv 1)
  have hv2 : v ∘ Sum.inr = 0 := by
    have hblock : A *ᵥ v =
        Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ *ᵥ v := by
      rw [Matrix.fromBlocks_toBlocks]
    rw [hblock, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, hv1, Matrix.mulVec_zero, zero_add]
      at hAv1
    exact (Matrix.mulVec_injective_iff_isUnit.mpr h12) (by simpa using hAv1)
  ext k
  rcases k with i | i
  · exact congrFun hv1 i
  · exact congrFun hv2 i

/-- **Positive definiteness of `displacementGramian` for phase-space matrices**: whenever
`phaseSpaceMatrix Ω C` is Hurwitz stable and `Ω`, `Φ` are invertible,
`displacementGramian (phaseSpaceMatrix Ω C) Ω Φ` is positive definite. -/
theorem posDef_displacementGramian {Ω C Φ : Matrix ι ι ℝ}
    (hA : (phaseSpaceMatrix Ω C).IsHurwitzStable) (hΩ : IsUnit Ω) (hΦ : IsUnit Φ) :
    (displacementGramian (phaseSpaceMatrix Ω C) Ω Φ).PosDef :=
  posDef_displacementGramian_of_isUnit_toBlocks₁₂ hA
    (by simpa only [toBlocks₁₂_phaseSpaceMatrix] using hΩ) hΩ hΦ

end DisplacementCriterion

section PhaseSpaceJ

variable {ι : Type*} [DecidableEq ι]

variable (ι) in
/-- Phase-space signature involution `J = fromBlocks 1 0 0 (-1)` on `ι ⊕ ι`. -/
@[expose] def phaseSpaceJ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 0 (-1)

/-- Definitional expansion of `phaseSpaceJ`. -/
theorem phaseSpaceJ_def :
    phaseSpaceJ ι = Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 0 (-1) := rfl

@[simp, grind =] theorem toBlocks₁₁_phaseSpaceJ : (phaseSpaceJ ι).toBlocks₁₁ = 1 := rfl
@[simp, grind =] theorem toBlocks₁₂_phaseSpaceJ : (phaseSpaceJ ι).toBlocks₁₂ = 0 := rfl
@[simp, grind =] theorem toBlocks₂₁_phaseSpaceJ : (phaseSpaceJ ι).toBlocks₂₁ = 0 := rfl
@[simp, grind =] theorem toBlocks₂₂_phaseSpaceJ : (phaseSpaceJ ι).toBlocks₂₂ = -1 := rfl

@[simp, grind =] theorem transpose_phaseSpaceJ : (phaseSpaceJ ι)ᵀ = phaseSpaceJ ι := by
  rw [phaseSpaceJ_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_neg,
    Matrix.transpose_one]

@[simp] theorem isSymm_phaseSpaceJ : (phaseSpaceJ ι).IsSymm :=
  transpose_phaseSpaceJ

variable [Fintype ι]

/-- `phaseSpaceJ ι` is an involution: `phaseSpaceJ ι * phaseSpaceJ ι = 1`. -/
@[simp]
theorem phaseSpaceJ_mul_self : phaseSpaceJ ι * phaseSpaceJ ι = 1 := by
  rw [phaseSpaceJ_def, Matrix.fromBlocks_multiply]
  simp

/-- **`J`-symmetry of `phaseSpaceMatrix`**: if `Ω` and `C` are symmetric, then
`phaseSpaceJ ι * phaseSpaceMatrix Ω C * phaseSpaceJ ι = (phaseSpaceMatrix Ω C)ᵀ`. -/
theorem phaseSpaceJ_conj_phaseSpaceMatrix {Ω C : Matrix ι ι ℝ} (hΩ : Ω.IsSymm) (hC : C.IsSymm) :
    phaseSpaceJ ι * phaseSpaceMatrix Ω C * phaseSpaceJ ι = (phaseSpaceMatrix Ω C)ᵀ := by
  rw [phaseSpaceJ_def, phaseSpaceMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_transpose]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, neg_zero, add_zero, zero_add, Matrix.transpose_zero,
    Matrix.transpose_neg, hΩ.eq, hC.eq]

/-- `phaseSpaceJ ι` commutes with every block-diagonal matrix `fromBlocks D₁ 0 0 D₂`. -/
theorem commute_phaseSpaceJ_fromBlocks_diag (D₁ D₂ : Matrix ι ι ℝ) :
    Commute (phaseSpaceJ ι) (Matrix.fromBlocks D₁ 0 0 D₂) := by
  change phaseSpaceJ ι * Matrix.fromBlocks D₁ 0 0 D₂ =
    Matrix.fromBlocks D₁ 0 0 D₂ * phaseSpaceJ ι
  rw [phaseSpaceJ_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- Conjugation by `phaseSpaceJ ι` fixes every block-diagonal matrix `fromBlocks D₁ 0 0 D₂`. -/
theorem phaseSpaceJ_conj_fromBlocks_diag (D₁ D₂ : Matrix ι ι ℝ) :
    phaseSpaceJ ι * Matrix.fromBlocks D₁ 0 0 D₂ * phaseSpaceJ ι = Matrix.fromBlocks D₁ 0 0 D₂ := by
  rw [(commute_phaseSpaceJ_fromBlocks_diag D₁ D₂).eq, Matrix.mul_assoc, phaseSpaceJ_mul_self,
    Matrix.mul_one]

/-- **Frequency-cut displacement trace identity**: for Hurwitz-stable `A = phaseSpaceMatrix Ω C`
with symmetric `Ω`, `C`, any `J`-invariant weight `P` (`J * P * J = P`), and any solution
`Ytilde` of `Aᵀ * Ytilde + Ytilde * A = -P`,
`(displacementGramian A Ω Φ * P).trace = (displacementWeightMatrix Ω Φ * Ytilde).trace`. -/
theorem trace_displacement_mul_proj_eq {Ω C Φ : Matrix ι ι ℝ}
    {P Ytilde : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hA : (phaseSpaceMatrix Ω C).IsHurwitzStable) (hΩ : Ω.IsSymm) (hC : C.IsSymm)
    (hP : phaseSpaceJ ι * P * phaseSpaceJ ι = P)
    (hY : (phaseSpaceMatrix Ω C)ᵀ * Ytilde + Ytilde * phaseSpaceMatrix Ω C = -P) :
    (displacementGramian (phaseSpaceMatrix Ω C) Ω Φ * P).trace =
      (displacementWeightMatrix Ω Φ * Ytilde).trace := by
  let A := phaseSpaceMatrix Ω C
  let J := phaseSpaceJ ι
  let Z := displacementWeightMatrix Ω Φ
  have hXhat : Aᵀ * displacementGramian A Ω Φ + displacementGramian A Ω Φ * A = -Z :=
    lyapunov_displacementGramian hA hΩ Φ
  have hJA : J * A * J = Aᵀ := phaseSpaceJ_conj_phaseSpaceMatrix hΩ hC
  have hJAT : J * Aᵀ * J = A := by
    calc J * Aᵀ * J = J * (J * A * J) * J := by rw [hJA]
      _ = (J * J) * A * (J * J) := by simp only [Matrix.mul_assoc]
      _ = A := by simp only [J, phaseSpaceJ_mul_self, Matrix.one_mul, Matrix.mul_one]
  have hYhat : A * (J * Ytilde * J) + (J * Ytilde * J) * Aᵀ = -P := by
    calc A * (J * Ytilde * J) + (J * Ytilde * J) * Aᵀ
        = (J * Aᵀ * J) * (J * Ytilde * J) + (J * Ytilde * J) * (J * A * J) := by
            rw [hJAT, hJA]
      _ = J * (Aᵀ * Ytilde + Ytilde * A) * J := by
            simp only [Matrix.mul_assoc, J]
            simp only [← Matrix.mul_assoc, phaseSpaceJ_mul_self, Matrix.one_mul, Matrix.mul_add,
              Matrix.add_mul]
      _ = -P := by rw [hY, Matrix.mul_neg, Matrix.neg_mul, hP]
  have hdual := trace_mul_lyapunov_duality hXhat hYhat
  have hJZ : J * Z * J = Z := phaseSpaceJ_conj_fromBlocks_diag _ _
  calc (displacementGramian A Ω Φ * P).trace
      = (Z * (J * Ytilde * J)).trace := hdual
    _ = ((J * Z * J) * Ytilde).trace := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc Z J Ytilde,
            Matrix.trace_mul_cycle (Z * J) Ytilde J, Matrix.mul_assoc J Z J]
    _ = (Z * Ytilde).trace := by rw [hJZ]

/-- **Unit-sphere displacement trace identity**: for Hurwitz-stable `A = phaseSpaceMatrix Ω C`
with symmetric `Ω`, `C`, and any solution `X` of `Aᵀ * X + X * A = -1`,
`(displacementGramian A Ω Φ).trace = (X * displacementWeightMatrix Ω Φ).trace`. -/
theorem trace_displacement_eq_trace_mul_primal {Ω C Φ : Matrix ι ι ℝ}
    {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hA : (phaseSpaceMatrix Ω C).IsHurwitzStable) (hΩ : Ω.IsSymm) (hC : C.IsSymm)
    (hX : (phaseSpaceMatrix Ω C)ᵀ * X + X * phaseSpaceMatrix Ω C = -1) :
    (displacementGramian (phaseSpaceMatrix Ω C) Ω Φ).trace =
      (X * displacementWeightMatrix Ω Φ).trace := by
  have h1 : phaseSpaceJ ι * (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) * phaseSpaceJ ι = 1 := by
    rw [Matrix.mul_one, phaseSpaceJ_mul_self]
  have h := trace_displacement_mul_proj_eq (Φ := Φ) hA hΩ hC h1 hX
  rw [Matrix.mul_one, Matrix.trace_mul_comm] at h
  exact h

end PhaseSpaceJ

/-! ### 4. One-Dimensional Damped Oscillator -/

section Oscillator1D

/-- Phase-space matrix `[[0, √(k/m)], [-√(k/m), -c/m]]` of the one-dimensional damped harmonic
oscillator `m x'' + c x' + k x = 0`. -/
@[expose] def oscillatorMatrix1D (m k c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => Real.sqrt (k / m)
    | 1, 0 => -Real.sqrt (k / m)
    | 1, 1 => -c / m

/-- Definitional expansion of `oscillatorMatrix1D`. -/
theorem oscillatorMatrix1D_def (m k c : ℝ) :
    oscillatorMatrix1D m k c = Matrix.of fun
      | 0, 0 => 0 | 0, 1 => Real.sqrt (k / m) | 1, 0 => -Real.sqrt (k / m) | 1, 1 => -c / m :=
  rfl

@[simp, grind =] theorem oscillatorMatrix1D_zero_zero (m k c : ℝ) :
    oscillatorMatrix1D m k c 0 0 = 0 := rfl
@[simp, grind =] theorem oscillatorMatrix1D_zero_one (m k c : ℝ) :
    oscillatorMatrix1D m k c 0 1 = Real.sqrt (k / m) := rfl
@[simp, grind =] theorem oscillatorMatrix1D_one_zero (m k c : ℝ) :
    oscillatorMatrix1D m k c 1 0 = -Real.sqrt (k / m) := rfl
@[simp, grind =] theorem oscillatorMatrix1D_one_one (m k c : ℝ) :
    oscillatorMatrix1D m k c 1 1 = -c / m := rfl

/-- Closed-form symmetric solution of `Aᵀ * X + X * A = -diagonal ![a, b]` for the
one-dimensional damped harmonic oscillator. -/
@[expose] def oscillatorLyap1D (m k c a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => ((a + b) / 2) * (m / c) + a * c / (2 * k)
    | 0, 1 => a / 2 * Real.sqrt (m / k)
    | 1, 0 => a / 2 * Real.sqrt (m / k)
    | 1, 1 => ((a + b) / 2) * (m / c)

/-- Definitional expansion of `oscillatorLyap1D`. -/
theorem oscillatorLyap1D_def (m k c a b : ℝ) :
    oscillatorLyap1D m k c a b = Matrix.of fun
      | 0, 0 => ((a + b) / 2) * (m / c) + a * c / (2 * k)
      | 0, 1 => a / 2 * Real.sqrt (m / k)
      | 1, 0 => a / 2 * Real.sqrt (m / k)
      | 1, 1 => ((a + b) / 2) * (m / c) := rfl

@[simp, grind =] theorem oscillatorLyap1D_zero_zero (m k c a b : ℝ) :
    oscillatorLyap1D m k c a b 0 0 = ((a + b) / 2) * (m / c) + a * c / (2 * k) := rfl
@[simp, grind =] theorem oscillatorLyap1D_zero_one (m k c a b : ℝ) :
    oscillatorLyap1D m k c a b 0 1 = a / 2 * Real.sqrt (m / k) := rfl
@[simp, grind =] theorem oscillatorLyap1D_one_zero (m k c a b : ℝ) :
    oscillatorLyap1D m k c a b 1 0 = a / 2 * Real.sqrt (m / k) := rfl
@[simp, grind =] theorem oscillatorLyap1D_one_one (m k c a b : ℝ) :
    oscillatorLyap1D m k c a b 1 1 = ((a + b) / 2) * (m / c) := rfl

/-- Symmetry of `oscillatorLyap1D`. -/
theorem isSymm_oscillatorLyap1D (m k c a b : ℝ) : (oscillatorLyap1D m k c a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For `m, k, c > 0`, `oscillatorMatrix1D m k c` is Hurwitz stable. -/
theorem isHurwitzStable_oscillatorMatrix1D {m k c : ℝ} (hm : 0 < m) (hk : 0 < k) (hc : 0 < c) :
    (oscillatorMatrix1D m k c).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_fin_two]
    simp only [oscillatorMatrix1D_zero_zero, oscillatorMatrix1D_one_one, zero_add]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hm
  · rw [Matrix.det_fin_two]
    simp only [oscillatorMatrix1D_zero_zero, oscillatorMatrix1D_one_one, zero_mul,
      oscillatorMatrix1D_zero_one, oscillatorMatrix1D_one_zero, mul_neg, sub_neg_eq_add, zero_add]
    rw [← sq, Real.sq_sqrt (div_pos hk hm).le]
    exact div_pos hk hm

/-- **Explicit Lyapunov solution for the 1D damped oscillator**: for `m, k, c > 0` and any
`a, b : ℝ`, `X = oscillatorLyap1D m k c a b` satisfies
`Aᵀ * X + X * A = -Matrix.diagonal ![a, b]` where `A = oscillatorMatrix1D m k c`. -/
theorem lyapunov_oscillatorLyap1D {m k c : ℝ} (hm : 0 < m) (hk : 0 < k) (hc : 0 < c) (a b : ℝ) :
    (oscillatorMatrix1D m k c)ᵀ * oscillatorLyap1D m k c a b +
        oscillatorLyap1D m k c a b * oscillatorMatrix1D m k c =
      -Matrix.diagonal ![a, b] := by
  have hprod : Real.sqrt (k / m) * Real.sqrt (m / k) = 1 := by
    rw [← Real.sqrt_mul (div_pos hk hm).le, show (k / m) * (m / k) = 1 by
      field_simp [hm.ne', hk.ne'], Real.sqrt_one]
  have hratio : Real.sqrt (k / m) / k = Real.sqrt (m / k) / m := by
    rw [div_eq_div_iff hk.ne' hm.ne']
    have hL : Real.sqrt (k / m) * m = Real.sqrt (k * m) := by
      calc Real.sqrt (k / m) * m = Real.sqrt (k / m) * Real.sqrt (m ^ 2) := by
            rw [Real.sqrt_sq hm.le]
        _ = Real.sqrt (k / m * m ^ 2) := (Real.sqrt_mul (div_pos hk hm).le _).symm
        _ = Real.sqrt (k * m) := by congr 1; field_simp [hm.ne']
    have hR : Real.sqrt (m / k) * k = Real.sqrt (k * m) := by
      calc Real.sqrt (m / k) * k = Real.sqrt (m / k) * Real.sqrt (k ^ 2) := by
            rw [Real.sqrt_sq hk.le]
        _ = Real.sqrt (m / k * k ^ 2) := (Real.sqrt_mul (div_pos hm hk).le _).symm
        _ = Real.sqrt (k * m) := by congr 1; field_simp [hk.ne']
    rw [hL, hR]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.neg_apply, Matrix.diagonal]
  · change (0 : ℝ) * (((a + b) / 2) * (m / c) + a * c / (2 * k)) +
        (-Real.sqrt (k / m)) * (a / 2 * Real.sqrt (m / k)) +
        ((((a + b) / 2) * (m / c) + a * c / (2 * k)) * 0 +
          (a / 2 * Real.sqrt (m / k)) * (-Real.sqrt (k / m))) = -a
    linear_combination -a * hprod
  · change (0 : ℝ) * (a / 2 * Real.sqrt (m / k)) +
        (-Real.sqrt (k / m)) * (((a + b) / 2) * (m / c)) +
        ((((a + b) / 2) * (m / c) + a * c / (2 * k)) * Real.sqrt (k / m) +
          (a / 2 * Real.sqrt (m / k)) * (-c / m)) = -0
    linear_combination (a * c / 2) * hratio
  · change Real.sqrt (k / m) * (((a + b) / 2) * (m / c) + a * c / (2 * k)) +
        (-c / m) * (a / 2 * Real.sqrt (m / k)) +
        ((a / 2 * Real.sqrt (m / k)) * 0 +
          (((a + b) / 2) * (m / c)) * (-Real.sqrt (k / m))) = -0
    linear_combination (a * c / 2) * hratio
  · change Real.sqrt (k / m) * (a / 2 * Real.sqrt (m / k)) +
        (-c / m) * (((a + b) / 2) * (m / c)) +
        ((a / 2 * Real.sqrt (m / k)) * Real.sqrt (k / m) +
          (((a + b) / 2) * (m / c)) * (-c / m)) = -b
    have hmc : (m / c) * (c / m) = 1 := by field_simp [hm.ne', hc.ne']
    linear_combination a * hprod - (a + b) * hmc

/-- Trace formula `(oscillatorLyap1D m k c 1 1).trace = 2 * m / c + c / (2 * k)` for the
average energy criterion (`a = b = 1`). -/
theorem trace_oscillatorLyap1D_energy (m k c : ℝ) :
    (oscillatorLyap1D m k c 1 1).trace = 2 * m / c + c / (2 * k) := by
  rw [Matrix.trace_fin_two]
  simp only [oscillatorLyap1D_zero_zero, oscillatorLyap1D_one_one]
  ring

private lemma trace_oscillatorLyap1D_energy_sub_eq {m k c : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hc : 0 < c) :
    (oscillatorLyap1D m k c 1 1).trace - 2 * Real.sqrt (m / k) =
      (Real.sqrt (2 * m / c) - Real.sqrt (c / (2 * k))) ^ 2 := by
  rw [trace_oscillatorLyap1D_energy]
  have h1 : 0 ≤ 2 * m / c := by positivity
  have h2 : 0 ≤ c / (2 * k) := by positivity
  have hprod : Real.sqrt (2 * m / c) * Real.sqrt (c / (2 * k)) = Real.sqrt (m / k) := by
    rw [← Real.sqrt_mul h1]
    congr 1
    field_simp [hc.ne', hk.ne']
  rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_assoc 2, hprod]
  ring

/-- Lower bound for the average-energy trace of the 1D oscillator: for `m, k, c > 0`,
`2 * √(m / k) ≤ (oscillatorLyap1D m k c 1 1).trace`. -/
theorem trace_oscillatorLyap1D_energy_ge {m k c : ℝ} (hm : 0 < m) (hk : 0 < k) (hc : 0 < c) :
    2 * Real.sqrt (m / k) ≤ (oscillatorLyap1D m k c 1 1).trace := by
  rw [← sub_nonneg, trace_oscillatorLyap1D_energy_sub_eq hm hk hc]
  exact sq_nonneg _

/-- **Unique critical-damping minimizer for the average energy criterion**: for `m, k, c > 0`,
`(oscillatorLyap1D m k c 1 1).trace = 2 * √(m / k)` if and only if `c = 2 * √(m * k)`. -/
theorem trace_oscillatorLyap1D_energy_min_iff {m k c : ℝ} (hm : 0 < m) (hk : 0 < k) (hc : 0 < c) :
    (oscillatorLyap1D m k c 1 1).trace = 2 * Real.sqrt (m / k) ↔ c = 2 * Real.sqrt (m * k) := by
  rw [← sub_eq_zero, trace_oscillatorLyap1D_energy_sub_eq hm hk hc, sq_eq_zero_iff, sub_eq_zero,
    Real.sqrt_inj (by positivity) (by positivity)]
  constructor
  · intro heq
    have hsq : c ^ 2 = (2 * Real.sqrt (m * k)) ^ 2 := by
      have hcross : 2 * m * (2 * k) = c * c := (div_eq_div_iff hc.ne' (by positivity)).mp heq
      rw [mul_pow, Real.sq_sqrt (mul_pos hm hk).le]
      linarith
    exact (sq_eq_sq₀ hc.le (by positivity)).mp hsq
  · intro hceq
    rw [hceq, div_eq_div_iff (by positivity) (by positivity)]
    have hsq : Real.sqrt (m * k) * Real.sqrt (m * k) = m * k :=
      Real.mul_self_sqrt (mul_pos hm hk).le
    linear_combination -4 * hsq

/-- Trace formula `(oscillatorLyap1D m k c (1 / k) 0).trace = m / (k * c) + c / (2 * k ^ 2)`
for the average displacement criterion (`a = 1 / k`, `b = 0`). -/
theorem trace_oscillatorLyap1D_displacement (m k c : ℝ) :
    (oscillatorLyap1D m k c (1 / k) 0).trace = m / (k * c) + c / (2 * k ^ 2) := by
  rw [Matrix.trace_fin_two]
  simp only [oscillatorLyap1D_zero_zero, oscillatorLyap1D_one_one, div_eq_mul_inv, mul_inv, pow_two]
  ring

private lemma two_mul_sqrt_eq_sqrt_div_rpow {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    2 * Real.sqrt (m / (2 * k ^ 3)) = Real.sqrt (2 * m) / k ^ ((3 : ℝ) / 2) := by
  have hrpow : k ^ ((3 : ℝ) / 2) = k * Real.sqrt k := by
    have hsplit : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
    rw [hsplit, Real.rpow_add hk, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow]
  have hsq : (2 * Real.sqrt (m / (2 * k ^ 3))) ^ 2 =
      (Real.sqrt (2 * m) / (k * Real.sqrt k)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hk.le]
    field_simp [hk.ne']
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

private lemma trace_oscillatorLyap1D_displacement_sub_eq {m k c : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hc : 0 < c) :
    (oscillatorLyap1D m k c (1 / k) 0).trace - Real.sqrt (2 * m) / k ^ ((3 : ℝ) / 2) =
      (Real.sqrt (m / (k * c)) - Real.sqrt (c / (2 * k ^ 2))) ^ 2 := by
  rw [trace_oscillatorLyap1D_displacement, ← two_mul_sqrt_eq_sqrt_div_rpow hm hk]
  have h1 : 0 ≤ m / (k * c) := by positivity
  have h2 : 0 ≤ c / (2 * k ^ 2) := by positivity
  have hprod : Real.sqrt (m / (k * c)) * Real.sqrt (c / (2 * k ^ 2)) =
      Real.sqrt (m / (2 * k ^ 3)) := by
    rw [← Real.sqrt_mul h1]
    congr 1
    field_simp [hk.ne', hc.ne']
  rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_assoc 2, hprod]
  ring

/-- Lower bound for the average-displacement trace of the 1D oscillator: for `m, k, c > 0`,
`√(2 * m) / k ^ ((3 : ℝ) / 2) ≤ (oscillatorLyap1D m k c (1 / k) 0).trace`. -/
theorem trace_oscillatorLyap1D_displacement_ge {m k c : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hc : 0 < c) :
    Real.sqrt (2 * m) / k ^ ((3 : ℝ) / 2) ≤ (oscillatorLyap1D m k c (1 / k) 0).trace := by
  rw [← sub_nonneg, trace_oscillatorLyap1D_displacement_sub_eq hm hk hc]
  exact sq_nonneg _

/-- **Unique minimizer for the average displacement criterion**: for `m, k, c > 0`,
`(oscillatorLyap1D m k c (1 / k) 0).trace = √(2 * m) / k ^ ((3 : ℝ) / 2)` if and only if
`c = √(2 * m * k)`. -/
theorem trace_oscillatorLyap1D_displacement_min_iff {m k c : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hc : 0 < c) :
    (oscillatorLyap1D m k c (1 / k) 0).trace = Real.sqrt (2 * m) / k ^ ((3 : ℝ) / 2) ↔
      c = Real.sqrt (2 * m * k) := by
  rw [← sub_eq_zero, trace_oscillatorLyap1D_displacement_sub_eq hm hk hc, sq_eq_zero_iff,
    sub_eq_zero, Real.sqrt_inj (by positivity) (by positivity)]
  constructor
  · intro heq
    have hsq : c ^ 2 = (Real.sqrt (2 * m * k)) ^ 2 := by
      have hcross : m * (2 * k ^ 2) = c * (k * c) :=
        (div_eq_div_iff (mul_pos hk hc).ne' (by positivity)).mp heq
      rw [Real.sq_sqrt (by positivity)]
      have hdiff : k * (c ^ 2 - 2 * m * k) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hk.ne')
    exact (sq_eq_sq₀ hc.le (by positivity)).mp hsq
  · intro hceq
    rw [hceq, div_eq_div_iff (by positivity) (by positivity)]
    have hsq : Real.sqrt (2 * m * k) * Real.sqrt (2 * m * k) = 2 * m * k :=
      Real.mul_self_sqrt (by positivity)
    linear_combination -k * hsq

end Oscillator1D

end

end Papers.arxiv_2505_15640
