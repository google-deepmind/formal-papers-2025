module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Apetrii, Emilian Bulgariu,
   Ionel-Dumitrel Ghiba, Hassam Khan, Patrizio Neff, "Propagation of Love waves in linear
   elastic isotropic Cosserat materials", arXiv:2505.11103, https://arxiv.org/abs/2505.11103,
   DOI: https://doi.org/10.1098/rspa.2025.0433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.PDE.PiolaNullLagrangian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Elastic Isotropic Cosserat Continuum Model

Foundational kinematics, constitutive relations, energy positive-definiteness equivalences, and
equations of motion for linear elastic isotropic Cosserat solids (`arXiv:2505.11103v2`), proved
under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Elasticity.deviatoric`, `Matrix.Norms.Frobenius`, `Matrix.leviCivita3`,
`TauCeti.crossProductMatrix`).

## Main declarations

- **Appendix A — `gl(3)` Cartan decomposition, `axl`, and Levi-Civita**:
  - `cartan_decomp_fin3`, `frobenius_norm_sq_cartan_decomp`, `cartanDevWitness`.
  - `axlVec`, `crossProductMatrix_apply_leviCivita`, `axlVec_apply_leviCivita`,
    `axlVec_crossProductMatrix`, `crossProductMatrix_axlVec`,
    `crossProductMatrix_axlVec_eq_self_iff`, `skew_mulVec_eq_crossProduct_axlVec`.
- **Section 2.1 — Cosserat material parameters & positivity regimes**:
  - `CosseratMaterial`, `CosseratMaterial.microInertia`, `CosseratMaterial.HasPositiveInertia`,
    `CosseratMaterial.HasPositiveEnergy`, `CosseratMaterial.HasPlanarStaticPositivity`,
    `CosseratMaterial.HasWaveConditions`, `unitCosseratMaterial`, `foamCosseratMaterial`.
- **Section 2.1 (Eqs. (2.1), (2.3)) — Energy density & stress Fréchet derivatives**:
  - `macroEnergyDensity`, `microEnergyDensity`, `elasticEnergyDensity`,
    `hasPositiveEnergy_iff_elasticEnergyDensity_pos`.
  - `forceStress`, `coupleStress`, `frobeniusInnerCLM`, `hasFDerivAt_macroEnergyDensity`,
    `hasFDerivAt_microEnergyDensity`.
- **Sections 2.1, 2.2, 3 & 4 (Eqs. (2.6), (3.8), (3.9), (4.20))**:
  - `partialDeriv`, `spatialGrad`, `tensorDiv`, `cosseratStrain`, `cosseratCurvature`,
    `SatisfiesCosseratPDE`, `tensorDiv_forceStress_cosseratStrain`,
    `tensorDiv_coupleStress_cosseratCurvature`, `satisfiesCosseratPDE_iff_tensorDiv`.
  - `SatisfiesLovePDE`, `SatisfiesLoveBC`, `inertiaMatrixHat`, `inertiaSqrtMatrix`,
    `inertiaInvSqrtMatrix`, `acousticMatrixQ2`, `acousticMatrixTildeQ2`.

## Source correspondence

- `Revised-Nou-Love_waves-CosseratMilkeMethod.tex` (`arXiv:2505.11103v2`):
  Section 2.1 (Eqs. (2.1), (2.3), (2.4), (2.6)), Section 2.2 (Eq. (2.11)),
  Section 3 (Eqs. (3.8), (3.9)), Section 4.1 (Eq. (4.20)), Section 5 (Eq. (5.1)),
  and Appendix A.

## Formalization Notes

- `HasPositiveInertia` makes `0 < L_c` and `0 < τ_c` explicit alongside `0 < ρ` and `0 < j`.
- `foamCosseratMaterial` uses `ρ = 34 / 100` (`g/cm³` normalization matching Section 5's
  numerical outputs) and positive `λ_e = 104` (absent from Eq. (5.1) and the Love system).
-/

public section

namespace Papers.arxiv_2505_11103

open Matrix
open TauCeti (crossProductMatrix_apply transpose_crossProductMatrix crossProductMatrix_mulVec)

/-! ### Appendix A: `gl(3)` Cartan Decomposition, `axl`, & Levi-Civita -/

/-- Orthogonal Cartan decomposition of `gl(3)`: every `3 × 3` real matrix decomposes into its
symmetric trace-free part (`Elasticity.deviatoric X.infinitesimalStrain`), its skew-symmetric part
(`X.infinitesimalRotation`), and its spherical trace part. -/
theorem cartan_decomp_fin3 (X : Matrix (Fin 3) (Fin 3) ℝ) :
    X = Elasticity.deviatoric X.infinitesimalStrain + X.infinitesimalRotation +
      (X.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  simp only [Matrix.add_apply, Elasticity.deviatoric_apply, Fintype.card_fin, Nat.cast_ofNat,
    trace_infinitesimalStrain, infinitesimalStrain_apply, infinitesimalRotation_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm-square identity for the orthogonal `gl(3)` Cartan decomposition. -/
theorem frobenius_norm_sq_cartan_decomp (X : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖X‖ ^ 2 = ‖Elasticity.deviatoric X.infinitesimalStrain‖ ^ 2 +
      ‖X.infinitesimalRotation‖ ^ 2 + X.trace ^ 2 / 3 := by
  have hdev := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric X.infinitesimalStrain
  simp only [Fintype.card_fin, Nat.cast_ofNat, trace_infinitesimalStrain] at hdev
  have hsplit : ‖X‖ ^ 2 = ‖X.infinitesimalStrain‖ ^ 2 + ‖X.infinitesimalRotation‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul,
      infinitesimalStrain_apply, infinitesimalRotation_apply, Fin.sum_univ_three, Fin.isValue]
    ring
  linarith

/-- Canonical nonzero symmetric trace-free `3 × 3` matrix `diag(1, -1, 0)`. -/
@[nolint defsWithUnderscore]
def cartanDevWitness : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 0]
theorem cartanDevWitness_def : cartanDevWitness = Matrix.diagonal ![1, -1, 0] := by rfl

theorem cartanDevWitness_ne_zero : cartanDevWitness ≠ 0 := by
  intro h; have h00 : cartanDevWitness 0 0 = 0 := by rw [h]; rfl
  norm_num [cartanDevWitness_def] at h00

@[simp, grind =] theorem infinitesimalStrain_cartanDevWitness :
    cartanDevWitness.infinitesimalStrain = cartanDevWitness :=
  infinitesimalStrain_eq_self_of_isSymm (by rw [cartanDevWitness_def]; exact isSymm_diagonal _)
@[simp, grind =] theorem infinitesimalRotation_cartanDevWitness :
    cartanDevWitness.infinitesimalRotation = 0 :=
  infinitesimalRotation_eq_zero_of_isSymm (by rw [cartanDevWitness_def]; exact isSymm_diagonal _)
@[simp, grind =] theorem trace_cartanDevWitness : cartanDevWitness.trace = 0 := by
  norm_num [cartanDevWitness_def, Matrix.trace, Fin.sum_univ_three]
@[simp, grind =] theorem deviatoric_cartanDevWitness :
    Elasticity.deviatoric cartanDevWitness = cartanDevWitness := by
  rw [Elasticity.deviatoric_def, trace_cartanDevWitness]; norm_num

open scoped Matrix.Norms.Frobenius in
@[simp, grind =] theorem norm_sq_cartanDevWitness : ‖cartanDevWitness‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  norm_num [cartanDevWitness_def, Fin.sum_univ_three, Matrix.diagonal_apply]

/-- Coordinate Levi-Civita representation `(Anti(a))_{ij} = -∑_k ε_{ijk} a_k` for
`TauCeti.crossProductMatrix ℝ a`. -/
theorem crossProductMatrix_apply_leviCivita (a : Fin 3 → ℝ) (i j : Fin 3) :
    TauCeti.crossProductMatrix ℝ a i j = -∑ k : Fin 3, Matrix.leviCivita3 i j k * a k := by
  rw [crossProductMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

private lemma infinitesimalStrain_crossProductMatrix (a : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ a).infinitesimalStrain = 0 :=
  infinitesimalStrain_eq_zero_of_transpose_eq_neg (transpose_crossProductMatrix a)

private lemma infinitesimalRotation_crossProductMatrix (a : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ a).infinitesimalRotation = TauCeti.crossProductMatrix ℝ a :=
  infinitesimalRotation_eq_self_of_transpose_eq_neg (transpose_crossProductMatrix a)

private lemma trace_crossProductMatrix (a : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ a).trace = 0 := by
  rw [crossProductMatrix_apply]
  simp [Matrix.trace, Fin.sum_univ_three]

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm `‖Anti(a)‖² = 2 ∑_i a_i²`. -/
theorem norm_sq_crossProductMatrix (a : Fin 3 → ℝ) :
    ‖TauCeti.crossProductMatrix ℝ a‖ ^ 2 = 2 * ∑ i : Fin 3, a i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul,
    crossProductMatrix_apply]
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma crossProductMatrix_eq_zero_iff (a : Fin 3 → ℝ) :
    TauCeti.crossProductMatrix ℝ a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [crossProductMatrix_apply] at h
  ext i
  have h0 : (!![0, -a 2, a 1; a 2, 0, -a 0; -a 1, a 0, 0] :
      Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 0 := by rw [h]; rfl
  have h1 : (!![0, -a 2, a 1; a 2, 0, -a 0; -a 1, a 0, 0] :
      Matrix (Fin 3) (Fin 3) ℝ) 0 2 = 0 := by rw [h]; rfl
  have h2 : (!![0, -a 2, a 1; a 2, 0, -a 0; -a 1, a 0, 0] :
      Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0 := by rw [h]; rfl
  fin_cases i <;> simpa using ‹_›

/-- The axial vector operator `axl : gl(3) →ₗ[ℝ] ℝ³` projecting a `3 × 3` matrix onto the axial
vector of its skew-symmetric part. -/
@[nolint defsWithUnderscore]
noncomputable def axlVec : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![(A 2 1 - A 1 2) / 2, (A 0 2 - A 2 0) / 2, (A 1 0 - A 0 1) / 2]
  map_add' A B := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c A := by ext i; fin_cases i <;> simp <;> ring

theorem axlVec_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axlVec A = ![(A 2 1 - A 1 2) / 2, (A 0 2 - A 2 0) / 2, (A 1 0 - A 0 1) / 2] := by rfl

@[simp, grind =] theorem axlVec_apply_zero (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axlVec A 0 = (A 2 1 - A 1 2) / 2 := by rfl
@[simp, grind =] theorem axlVec_apply_one (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axlVec A 1 = (A 0 2 - A 2 0) / 2 := by rfl
@[simp, grind =] theorem axlVec_apply_two (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axlVec A 2 = (A 1 0 - A 0 1) / 2 := by rfl

/-- Coordinate Levi-Civita representation `(axl A)_k = -(1/2) ∑_{i,j} ε_{ijk} A_{ij}`. -/
theorem axlVec_apply_leviCivita (A : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    axlVec A k = -(1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, Matrix.leviCivita3 i j k * A i j := by
  fin_cases k <;> simp [Fin.sum_univ_three] <;> ring

/-- `axlVec` is a left inverse to `TauCeti.crossProductMatrix ℝ`. -/
@[simp, grind =] theorem axlVec_crossProductMatrix (a : Fin 3 → ℝ) :
    axlVec (TauCeti.crossProductMatrix ℝ a) = a := by
  rw [crossProductMatrix_apply]
  ext i; fin_cases i <;> simp

/-- `axlVec` factors through the skew-symmetric part `infinitesimalRotation`. -/
@[simp, grind =] theorem axlVec_infinitesimalRotation (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axlVec A.infinitesimalRotation = axlVec A := by
  ext i; fin_cases i <;> simp [infinitesimalRotation_apply] <;> ring

@[simp, grind =] theorem axlVec_infinitesimalStrain (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axlVec A.infinitesimalStrain = 0 := by
  ext i; fin_cases i <;> simp [infinitesimalStrain_apply] <;> ring

theorem axlVec_eq_zero_of_isSymm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) : axlVec A = 0 := by
  rw [← infinitesimalStrain_eq_self_of_isSymm hA, axlVec_infinitesimalStrain]

@[simp, grind =] theorem axlVec_one : axlVec 1 = 0 := axlVec_eq_zero_of_isSymm isSymm_one

/-- Applying `TauCeti.crossProductMatrix ℝ` to `axlVec A` recovers the skew-symmetric part of
`A`. -/
@[simp, grind =] theorem crossProductMatrix_axlVec (A : Matrix (Fin 3) (Fin 3) ℝ) :
    TauCeti.crossProductMatrix ℝ (axlVec A) = A.infinitesimalRotation := by
  rw [crossProductMatrix_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [infinitesimalRotation_apply] <;> ring

/-- `TauCeti.crossProductMatrix ℝ (axlVec A) = A` holds if and only if `A` is skew-symmetric
(`Aᵀ = -A`). -/
theorem crossProductMatrix_axlVec_eq_self_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    TauCeti.crossProductMatrix ℝ (axlVec A) = A ↔ Aᵀ = -A :=
  ⟨fun h ↦ by rw [← h, transpose_crossProductMatrix],
    fun h ↦ by rw [crossProductMatrix_axlVec, infinitesimalRotation_eq_self_of_transpose_eq_neg h]⟩

/-- For skew-symmetric `A`, `A *ᵥ v = axlVec A × v`. -/
theorem skew_mulVec_eq_crossProduct_axlVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A)
    (v : Fin 3 → ℝ) : A *ᵥ v = crossProduct (axlVec A) v := by
  conv_lhs => rw [← crossProductMatrix_axlVec_eq_self_iff.mpr hA]
  exact crossProductMatrix_mulVec (axlVec A) v

/-! ### Section 2.1: Cosserat Elastic Medium & Parameter Regimes -/

/-- Constitutive elastic moduli and inertia parameters of a homogeneous linear isotropic Cosserat
medium. -/
@[ext]
structure CosseratMaterial where
  /-- Classical meso-scale shear modulus `μ_e`. -/
  μ_e : ℝ
  /-- Classical meso-scale Lamé parameter `λ_e`. -/
  «λ_e» : ℝ
  /-- Cosserat couple modulus `μ_c`. -/
  μ_c : ℝ
  /-- Characteristic internal length scale `L_c`. -/
  L_c : ℝ
  /-- First dimensionless isotropic curvature weight `α₁`. -/
  α₁ : ℝ
  /-- Second dimensionless isotropic curvature weight `α₂`. -/
  α₂ : ℝ
  /-- Third dimensionless isotropic curvature weight `α₃`. -/
  α₃ : ℝ
  /-- Macroscopic mass density `ρ`. -/
  ρ : ℝ
  /-- Dimensionless micro-inertia weight `j`. -/
  j : ℝ
  /-- Characteristic internal time scale `τ_c`. -/
  τ_c : ℝ

attribute [nolint defsWithUnderscore]
  CosseratMaterial.μ_e CosseratMaterial.«λ_e» CosseratMaterial.μ_c CosseratMaterial.L_c
  CosseratMaterial.α₁ CosseratMaterial.α₂ CosseratMaterial.α₃ CosseratMaterial.ρ
  CosseratMaterial.j CosseratMaterial.τ_c

namespace CosseratMaterial

/-- Effective micro-inertia coefficient `J = j μ_e τ_c²`. -/
@[nolint defsWithUnderscore]
def microInertia (M : CosseratMaterial) : ℝ := M.j * M.μ_e * M.τ_c ^ 2

theorem microInertia_def (M : CosseratMaterial) :
    M.microInertia = M.j * M.μ_e * M.τ_c ^ 2 := by rfl

/-- Positivity of mass density, micro-inertia weight, and characteristic length and time scales. -/
@[nolint defsWithUnderscore]
def HasPositiveInertia (M : CosseratMaterial) : Prop :=
  0 < M.ρ ∧ 0 < M.j ∧ 0 < M.L_c ∧ 0 < M.τ_c
theorem hasPositiveInertia_def (M : CosseratMaterial) :
    M.HasPositiveInertia = (0 < M.ρ ∧ 0 < M.j ∧ 0 < M.L_c ∧ 0 < M.τ_c) := by rfl
@[simp, grind =] theorem hasPositiveInertia_iff (M : CosseratMaterial) :
    M.HasPositiveInertia ↔ 0 < M.ρ ∧ 0 < M.j ∧ 0 < M.L_c ∧ 0 < M.τ_c := by rfl

/-- Strict positive-definiteness conditions on the 3D Cosserat elastic moduli:
`μ_e > 0`, `μ_c > 0`, `2 μ_e + 3 λ_e > 0`, `α₁ > 0`, `α₂ > 0`, and `2 α₁ + 3 α₃ > 0`. -/
@[nolint defsWithUnderscore]
def HasPositiveEnergy (M : CosseratMaterial) : Prop :=
  0 < M.μ_e ∧ 0 < M.μ_c ∧ 0 < 2 * M.μ_e + 3 * M.«λ_e» ∧
    0 < M.α₁ ∧ 0 < M.α₂ ∧ 0 < 2 * M.α₁ + 3 * M.α₃
theorem hasPositiveEnergy_def (M : CosseratMaterial) : M.HasPositiveEnergy =
    (0 < M.μ_e ∧ 0 < M.μ_c ∧ 0 < 2 * M.μ_e + 3 * M.«λ_e» ∧
      0 < M.α₁ ∧ 0 < M.α₂ ∧ 0 < 2 * M.α₁ + 3 * M.α₃) := by rfl
@[simp, grind =] theorem hasPositiveEnergy_iff (M : CosseratMaterial) : M.HasPositiveEnergy ↔
    0 < M.μ_e ∧ 0 < M.μ_c ∧ 0 < 2 * M.μ_e + 3 * M.«λ_e» ∧
      0 < M.α₁ ∧ 0 < M.α₂ ∧ 0 < 2 * M.α₁ + 3 * M.α₃ := by rfl

/-- Planar static energy positivity conditions for antiplane Love deformations:
`μ_e > 0`, `μ_c > 0`, `α₁ > 0`, `α₂ > 0`, and `α₁ + α₃ > 0`. -/
@[nolint defsWithUnderscore]
def HasPlanarStaticPositivity (M : CosseratMaterial) : Prop :=
  0 < M.μ_e ∧ 0 < M.μ_c ∧ 0 < M.α₁ ∧ 0 < M.α₂ ∧ 0 < M.α₁ + M.α₃
theorem hasPlanarStaticPositivity_def (M : CosseratMaterial) : M.HasPlanarStaticPositivity =
    (0 < M.μ_e ∧ 0 < M.μ_c ∧ 0 < M.α₁ ∧ 0 < M.α₂ ∧ 0 < M.α₁ + M.α₃) := by rfl
@[simp, grind =] theorem hasPlanarStaticPositivity_iff (M : CosseratMaterial) :
    M.HasPlanarStaticPositivity ↔
      0 < M.μ_e ∧ 0 < M.μ_c ∧ 0 < M.α₁ ∧ 0 < M.α₂ ∧ 0 < M.α₁ + M.α₃ := by rfl

/-- Real bulk plane-wave propagation conditions for antiplane Cosserat waves:
`μ_e > 0`, `μ_c > 0`, `α₁ + α₂ > 0`, and `2 α₁ + α₃ > 0`. -/
@[nolint defsWithUnderscore]
def HasWaveConditions (M : CosseratMaterial) : Prop :=
  0 < M.μ_e ∧ 0 < M.μ_c ∧ 0 < M.α₁ + M.α₂ ∧ 0 < 2 * M.α₁ + M.α₃
theorem hasWaveConditions_def (M : CosseratMaterial) : M.HasWaveConditions =
    (0 < M.μ_e ∧ 0 < M.μ_c ∧ 0 < M.α₁ + M.α₂ ∧ 0 < 2 * M.α₁ + M.α₃) := by rfl
@[simp, grind =] theorem hasWaveConditions_iff (M : CosseratMaterial) : M.HasWaveConditions ↔
    0 < M.μ_e ∧ 0 < M.μ_c ∧ 0 < M.α₁ + M.α₂ ∧ 0 < 2 * M.α₁ + M.α₃ := by rfl

/-- Full 3D energy positivity implies planar static positivity (`3(α₁ + α₃) = (2α₁ + 3α₃) + α₁`). -/
theorem HasPositiveEnergy.hasPlanarStaticPositivity {M : CosseratMaterial}
    (h : M.HasPositiveEnergy) : M.HasPlanarStaticPositivity := by
  rcases h with ⟨hμe, hμc, _, hα₁, hα₂, hα₃⟩; exact ⟨hμe, hμc, hα₁, hα₂, by linarith⟩

/-- Planar static positivity implies the antiplane real bulk-wave conditions. -/
theorem HasPlanarStaticPositivity.hasWaveConditions {M : CosseratMaterial}
    (h : M.HasPlanarStaticPositivity) : M.HasWaveConditions := by
  rcases h with ⟨hμe, hμc, hα₁, hα₂, hα₁₃⟩; exact ⟨hμe, hμc, by linarith, by linarith⟩

/-- Full 3D energy positivity implies the antiplane real bulk-wave conditions. -/
theorem HasPositiveEnergy.hasWaveConditions {M : CosseratMaterial}
    (h : M.HasPositiveEnergy) : M.HasWaveConditions :=
  h.hasPlanarStaticPositivity.hasWaveConditions

/-- Under `HasPositiveInertia` and `0 < M.μ_e`, the micro-inertia `M.microInertia` is positive. -/
theorem HasPositiveInertia.microInertia_pos {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hμ : 0 < M.μ_e) : 0 < M.microInertia := by
  rcases hI with ⟨_, hj, _, hτ⟩; rw [microInertia_def]; positivity

end CosseratMaterial

/-- Canonical unit Cosserat material satisfying all strict 3D and planar positivity regimes. -/
@[nolint defsWithUnderscore]
def unitCosseratMaterial : CosseratMaterial := ⟨1, 1, 1, 1, 2, 2, 1, 1, 1, 1⟩
theorem unitCosseratMaterial_def : unitCosseratMaterial = ⟨1, 1, 1, 1, 2, 2, 1, 1, 1, 1⟩ := by rfl
@[simp, grind =] theorem unitCosseratMaterial_μ_e : unitCosseratMaterial.μ_e = 1 := by rfl
@[simp, grind =] theorem unitCosseratMaterial_lame : unitCosseratMaterial.«λ_e» = 1 := by rfl
@[simp, grind =] theorem unitCosseratMaterial_μ_c : unitCosseratMaterial.μ_c = 1 := by rfl
@[simp, grind =] theorem unitCosseratMaterial_L_c : unitCosseratMaterial.L_c = 1 := by rfl
@[simp, grind =] theorem unitCosseratMaterial_α₁ : unitCosseratMaterial.α₁ = 2 := by rfl
@[simp, grind =] theorem unitCosseratMaterial_α₂ : unitCosseratMaterial.α₂ = 2 := by rfl
@[simp, grind =] theorem unitCosseratMaterial_α₃ : unitCosseratMaterial.α₃ = 1 := by rfl
@[simp, grind =] theorem unitCosseratMaterial_ρ : unitCosseratMaterial.ρ = 1 := by rfl
@[simp, grind =] theorem unitCosseratMaterial_j : unitCosseratMaterial.j = 1 := by rfl
@[simp, grind =] theorem unitCosseratMaterial_τ_c : unitCosseratMaterial.τ_c = 1 := by rfl
@[simp, grind =] theorem unitCosseratMaterial_microInertia :
    unitCosseratMaterial.microInertia = 1 := by norm_num [CosseratMaterial.microInertia_def]
theorem unitCosseratMaterial_hasPositiveInertia :
    unitCosseratMaterial.HasPositiveInertia := by norm_num [CosseratMaterial.hasPositiveInertia_iff]
theorem unitCosseratMaterial_hasPositiveEnergy :
    unitCosseratMaterial.HasPositiveEnergy := by norm_num [CosseratMaterial.hasPositiveEnergy_iff]
theorem unitCosseratMaterial_hasPlanarStaticPositivity :
    unitCosseratMaterial.HasPlanarStaticPositivity :=
  unitCosseratMaterial_hasPositiveEnergy.hasPlanarStaticPositivity
theorem unitCosseratMaterial_hasWaveConditions :
    unitCosseratMaterial.HasWaveConditions :=
  unitCosseratMaterial_hasPositiveEnergy.hasWaveConditions

/-- Experimental Lakes dense polyurethane `Foam@0.18mm` Cosserat material parameters
(Eq. (5.1) in Section 5, using `ρ = 34 / 100` in the `g/cm³` unit normalization of the
Section 5 numerical computations rather than `340 · 10⁻⁶ g/mm³`, and `«λ_e» = 104` positive bulk
choice since `λ_e` is omitted from Eq. (5.1) and cancels out of the Love-wave system). -/
@[nolint defsWithUnderscore]
noncomputable def foamCosseratMaterial : CosseratMaterial :=
  ⟨104, 104, 43331 / 10000, 1, 799552 / (104 * 10000), 106496 / (104 * 10000),
    -533035 / (104 * 10000), 34 / 100, 10 / 104, 1⟩
theorem foamCosseratMaterial_def : foamCosseratMaterial =
    ⟨104, 104, 43331 / 10000, 1, 799552 / (104 * 10000), 106496 / (104 * 10000),
      -533035 / (104 * 10000), 34 / 100, 10 / 104, 1⟩ := by rfl
@[simp, grind =] theorem foamCosseratMaterial_μ_e : foamCosseratMaterial.μ_e = 104 := by rfl
@[simp, grind =] theorem foamCosseratMaterial_lame : foamCosseratMaterial.«λ_e» = 104 := by rfl
@[simp, grind =] theorem foamCosseratMaterial_μ_c :
    foamCosseratMaterial.μ_c = 43331 / 10000 := by rfl
@[simp, grind =] theorem foamCosseratMaterial_L_c : foamCosseratMaterial.L_c = 1 := by rfl
@[simp, grind =] theorem foamCosseratMaterial_α₁ :
    foamCosseratMaterial.α₁ = 799552 / (104 * 10000) := by rfl
@[simp, grind =] theorem foamCosseratMaterial_α₂ :
    foamCosseratMaterial.α₂ = 106496 / (104 * 10000) := by rfl
@[simp, grind =] theorem foamCosseratMaterial_α₃ :
    foamCosseratMaterial.α₃ = -533035 / (104 * 10000) := by rfl
@[simp, grind =] theorem foamCosseratMaterial_ρ : foamCosseratMaterial.ρ = 34 / 100 := by rfl
@[simp, grind =] theorem foamCosseratMaterial_j : foamCosseratMaterial.j = 10 / 104 := by rfl
@[simp, grind =] theorem foamCosseratMaterial_τ_c : foamCosseratMaterial.τ_c = 1 := by rfl
@[simp, grind =] theorem foamCosseratMaterial_microInertia :
    foamCosseratMaterial.microInertia = 10 := by norm_num [CosseratMaterial.microInertia_def]
theorem foamCosseratMaterial_hasPositiveInertia :
    foamCosseratMaterial.HasPositiveInertia := by norm_num [CosseratMaterial.hasPositiveInertia_iff]
theorem foamCosseratMaterial_hasPlanarStaticPositivity :
    foamCosseratMaterial.HasPlanarStaticPositivity := by
  norm_num [CosseratMaterial.hasPlanarStaticPositivity_iff]
theorem foamCosseratMaterial_hasWaveConditions :
    foamCosseratMaterial.HasWaveConditions :=
  foamCosseratMaterial_hasPlanarStaticPositivity.hasWaveConditions

/-- Dense polyurethane `Foam@0.18mm` satisfies `HasPlanarStaticPositivity` while violating full 3D
`HasPositiveEnergy` (`2 α₁ + 3 α₃ < 0`). -/
theorem not_foamCosseratMaterial_hasPositiveEnergy : ¬ foamCosseratMaterial.HasPositiveEnergy := by
  norm_num [CosseratMaterial.hasPositiveEnergy_iff]

/-! ### Section 2.1 (Eqs. (2.1), (2.3)): Energy Density & Stress-Strain Relations -/

section EnergySection

open scoped Matrix.Norms.Frobenius

/-- Macroscopic strain energy density `W₁(e)` of a linear isotropic Cosserat solid. -/
@[nolint defsWithUnderscore]
noncomputable def macroEnergyDensity (M : CosseratMaterial) (e : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  M.μ_e * ‖Elasticity.deviatoric e.infinitesimalStrain‖ ^ 2 +
    M.μ_c * ‖e.infinitesimalRotation‖ ^ 2 + ((2 * M.μ_e + 3 * M.«λ_e») / 6) * e.trace ^ 2
theorem macroEnergyDensity_def (M : CosseratMaterial) (e : Matrix (Fin 3) (Fin 3) ℝ) :
    macroEnergyDensity M e = M.μ_e * ‖Elasticity.deviatoric e.infinitesimalStrain‖ ^ 2 +
      M.μ_c * ‖e.infinitesimalRotation‖ ^ 2 +
      ((2 * M.μ_e + 3 * M.«λ_e») / 6) * e.trace ^ 2 := by rfl
@[simp, grind =] theorem macroEnergyDensity_zero (M : CosseratMaterial) :
    macroEnergyDensity M 0 = 0 := by simp [macroEnergyDensity_def]

/-- Equivalent Lamé form `W₁(e) = μ_e ‖sym e‖² + μ_c ‖skew e‖² + (λ_e / 2) (tr e)²`. -/
theorem macroEnergyDensity_eq_sym_skew_trace (M : CosseratMaterial)
    (e : Matrix (Fin 3) (Fin 3) ℝ) :
    macroEnergyDensity M e = M.μ_e * ‖e.infinitesimalStrain‖ ^ 2 +
      M.μ_c * ‖e.infinitesimalRotation‖ ^ 2 + (M.«λ_e» / 2) * e.trace ^ 2 := by
  have hS := frobenius_norm_sq_cartan_decomp e.infinitesimalStrain
  rw [infinitesimalStrain_eq_self_of_isSymm (isSymm_infinitesimalStrain e),
    infinitesimalRotation_eq_zero_of_isSymm (isSymm_infinitesimalStrain e), norm_zero,
    zero_pow two_ne_zero, trace_infinitesimalStrain] at hS
  rw [macroEnergyDensity_def M, hS]; ring

/-- Microscopic curvature energy density `W₂(K)` of a linear isotropic Cosserat solid. -/
@[nolint defsWithUnderscore]
noncomputable def microEnergyDensity (M : CosseratMaterial) (K : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  M.μ_e * M.L_c ^ 2 * (M.α₁ * ‖Elasticity.deviatoric K.infinitesimalStrain‖ ^ 2 +
    M.α₂ * ‖K.infinitesimalRotation‖ ^ 2 + ((2 * M.α₁ + 3 * M.α₃) / 6) * K.trace ^ 2)
theorem microEnergyDensity_def (M : CosseratMaterial) (K : Matrix (Fin 3) (Fin 3) ℝ) :
    microEnergyDensity M K = M.μ_e * M.L_c ^ 2 *
      (M.α₁ * ‖Elasticity.deviatoric K.infinitesimalStrain‖ ^ 2 +
        M.α₂ * ‖K.infinitesimalRotation‖ ^ 2 +
        ((2 * M.α₁ + 3 * M.α₃) / 6) * K.trace ^ 2) := by rfl
@[simp, grind =] theorem microEnergyDensity_zero (M : CosseratMaterial) :
    microEnergyDensity M 0 = 0 := by simp [microEnergyDensity_def]

/-- Equivalent curvature form `W₂(K) = μ_e L_c² [α₁ ‖sym K‖² + α₂ ‖skew K‖² + (α₃ / 2) (tr K)²]`. -/
theorem microEnergyDensity_eq_sym_skew_trace (M : CosseratMaterial)
    (K : Matrix (Fin 3) (Fin 3) ℝ) :
    microEnergyDensity M K = M.μ_e * M.L_c ^ 2 *
      (M.α₁ * ‖K.infinitesimalStrain‖ ^ 2 + M.α₂ * ‖K.infinitesimalRotation‖ ^ 2 +
        (M.α₃ / 2) * K.trace ^ 2) := by
  have hS := frobenius_norm_sq_cartan_decomp K.infinitesimalStrain
  rw [infinitesimalStrain_eq_self_of_isSymm (isSymm_infinitesimalStrain K),
    infinitesimalRotation_eq_zero_of_isSymm (isSymm_infinitesimalStrain K), norm_zero,
    zero_pow two_ne_zero, trace_infinitesimalStrain] at hS
  rw [microEnergyDensity_def M, hS]; ring

/-- Total internal elastic energy density `W(e, K) = W₁(e) + W₂(K)`. -/
@[nolint defsWithUnderscore]
noncomputable def elasticEnergyDensity (M : CosseratMaterial)
    (e K : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := macroEnergyDensity M e + microEnergyDensity M K
theorem elasticEnergyDensity_def (M : CosseratMaterial) (e K : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticEnergyDensity M e K = macroEnergyDensity M e + microEnergyDensity M K := by rfl
@[simp, grind =] theorem elasticEnergyDensity_apply (M : CosseratMaterial)
    (e K : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticEnergyDensity M e K = macroEnergyDensity M e + microEnergyDensity M K := by rfl

/-- When `M.L_c ≠ 0`, strict positive-definiteness of `elasticEnergyDensity M` on all nonzero
`(e, K)` pairs is equivalent to `M.HasPositiveEnergy`. -/
theorem hasPositiveEnergy_iff_elasticEnergyDensity_pos {M : CosseratMaterial} (hL : M.L_c ≠ 0) :
    M.HasPositiveEnergy ↔
      ∀ e K : Matrix (Fin 3) (Fin 3) ℝ, (e ≠ 0 ∨ K ≠ 0) → 0 < elasticEnergyDensity M e K := by
  have hL2 : 0 < M.L_c ^ 2 := sq_pos_of_ne_zero hL
  refine ⟨fun hM e K heK ↦ ?_, fun hpos ↦ ?_⟩
  · rcases hM with ⟨hμe, hμc, hbulk, hα₁, hα₂, hαbulk⟩
    have hμL : 0 < M.μ_e * M.L_c ^ 2 := mul_pos hμe hL2
    have hW1_nonneg : 0 ≤ macroEnergyDensity M e := by
      rw [macroEnergyDensity_def]; positivity
    have hW2_nonneg : 0 ≤ microEnergyDensity M K := by
      rw [microEnergyDensity_def]; positivity
    rcases heK with he | hK
    · have he_pos : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he)
      rw [frobenius_norm_sq_cartan_decomp] at he_pos
      have := sq_nonneg ‖Elasticity.deviatoric e.infinitesimalStrain‖
      have := sq_nonneg ‖e.infinitesimalRotation‖
      have := sq_nonneg e.trace
      have hW1_pos : 0 < macroEnergyDensity M e := by
        rw [macroEnergyDensity_def]; by_contra! hle
        have : ‖Elasticity.deviatoric e.infinitesimalStrain‖ ^ 2 = 0 := by nlinarith
        have : ‖e.infinitesimalRotation‖ ^ 2 = 0 := by nlinarith
        have : e.trace ^ 2 = 0 := by nlinarith
        linarith
      rw [elasticEnergyDensity_def]; linarith
    · have hK_pos : 0 < ‖K‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hK)
      rw [frobenius_norm_sq_cartan_decomp] at hK_pos
      have := sq_nonneg ‖Elasticity.deviatoric K.infinitesimalStrain‖
      have := sq_nonneg ‖K.infinitesimalRotation‖
      have := sq_nonneg K.trace
      have hinner_pos : 0 < M.α₁ * ‖Elasticity.deviatoric K.infinitesimalStrain‖ ^ 2 +
          M.α₂ * ‖K.infinitesimalRotation‖ ^ 2 +
          ((2 * M.α₁ + 3 * M.α₃) / 6) * K.trace ^ 2 := by
        by_contra! hle
        have : ‖Elasticity.deviatoric K.infinitesimalStrain‖ ^ 2 = 0 := by nlinarith
        have : ‖K.infinitesimalRotation‖ ^ 2 = 0 := by nlinarith
        have : K.trace ^ 2 = 0 := by nlinarith
        linarith
      rw [elasticEnergyDensity_def]; linarith [mul_pos hμL hinner_pos, microEnergyDensity_def M K]
  · have hskew_ne : TauCeti.crossProductMatrix ℝ ![1, 0, 0] ≠ 0 := by
      rw [Ne, crossProductMatrix_eq_zero_iff]; intro h
      have h0 : (![1, 0, 0] : Fin 3 → ℝ) 0 = 0 := by rw [h]; rfl
      norm_num at h0
    have hskew_frob : ‖TauCeti.crossProductMatrix ℝ ![1, 0, 0]‖ ^ 2 = 2 := by
      norm_num [norm_sq_crossProductMatrix, Fin.sum_univ_three]
    have hone_ne : (1 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 0 := by
      intro h; have h00 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 0 := by rw [h]; rfl
      norm_num at h00
    have h1sym := infinitesimalStrain_eq_self_of_isSymm (isSymm_one (n := Fin 3) (α := ℝ))
    have h1rot := infinitesimalRotation_eq_zero_of_isSymm (isSymm_one (n := Fin 3) (α := ℝ))
    have h1 := hpos cartanDevWitness 0 (Or.inl cartanDevWitness_ne_zero)
    simp only [elasticEnergyDensity_def, microEnergyDensity_zero, add_zero, macroEnergyDensity_def,
      infinitesimalStrain_cartanDevWitness, deviatoric_cartanDevWitness,
      norm_sq_cartanDevWitness, infinitesimalRotation_cartanDevWitness, norm_zero,
      zero_pow two_ne_zero, trace_cartanDevWitness] at h1
    have hμe : 0 < M.μ_e := by linarith
    have h2 := hpos (TauCeti.crossProductMatrix ℝ ![1, 0, 0]) 0 (Or.inl hskew_ne)
    simp only [elasticEnergyDensity_def, microEnergyDensity_zero, add_zero, macroEnergyDensity_def,
      infinitesimalStrain_crossProductMatrix, Elasticity.deviatoric_zero, norm_zero,
      zero_pow two_ne_zero, infinitesimalRotation_crossProductMatrix, hskew_frob,
      trace_crossProductMatrix] at h2
    have hμc : 0 < M.μ_c := by linarith
    have h3 := hpos 1 0 (Or.inl hone_ne)
    simp only [elasticEnergyDensity_def, microEnergyDensity_zero, add_zero, macroEnergyDensity_def,
      h1sym, Elasticity.deviatoric_one, norm_zero, zero_pow two_ne_zero, h1rot, trace_one,
      Fintype.card_fin, Nat.cast_ofNat] at h3
    have hbulk : 0 < 2 * M.μ_e + 3 * M.«λ_e» := by linarith
    have hμL : 0 < M.μ_e * M.L_c ^ 2 := mul_pos hμe hL2
    have h4 := hpos 0 cartanDevWitness (Or.inr cartanDevWitness_ne_zero)
    simp only [elasticEnergyDensity_def, macroEnergyDensity_zero, zero_add, microEnergyDensity_def,
      infinitesimalStrain_cartanDevWitness, deviatoric_cartanDevWitness,
      norm_sq_cartanDevWitness, infinitesimalRotation_cartanDevWitness, norm_zero,
      zero_pow two_ne_zero, trace_cartanDevWitness] at h4
    have h5 := hpos 0 (TauCeti.crossProductMatrix ℝ ![1, 0, 0]) (Or.inr hskew_ne)
    simp only [elasticEnergyDensity_def, macroEnergyDensity_zero, zero_add, microEnergyDensity_def,
      infinitesimalStrain_crossProductMatrix, Elasticity.deviatoric_zero, norm_zero,
      zero_pow two_ne_zero, infinitesimalRotation_crossProductMatrix, hskew_frob,
      trace_crossProductMatrix] at h5
    have h6 := hpos 0 1 (Or.inr hone_ne)
    simp only [elasticEnergyDensity_def, macroEnergyDensity_zero, zero_add, microEnergyDensity_def,
      h1sym, Elasticity.deviatoric_one, norm_zero, zero_pow two_ne_zero, h1rot, trace_one,
      Fintype.card_fin, Nat.cast_ofNat] at h6
    exact ⟨hμe, hμc, hbulk, by linarith [pos_of_mul_pos_right h4 hμL.le],
      by linarith [pos_of_mul_pos_right h5 hμL.le], by linarith [pos_of_mul_pos_right h6 hμL.le]⟩

/-- Non-symmetric force stress tensor `σ(e) = 2 μ_e sym(e) + 2 μ_c skew(e) + λ_e tr(e) 1`. -/
@[nolint defsWithUnderscore]
noncomputable def forceStress (M : CosseratMaterial)
    (e : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 * M.μ_e) • e.infinitesimalStrain + (2 * M.μ_c) • e.infinitesimalRotation +
    (M.«λ_e» * e.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem forceStress_def (M : CosseratMaterial) (e : Matrix (Fin 3) (Fin 3) ℝ) :
    forceStress M e = (2 * M.μ_e) • e.infinitesimalStrain + (2 * M.μ_c) • e.infinitesimalRotation +
      (M.«λ_e» * e.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

@[simp, grind =] theorem forceStress_apply (M : CosseratMaterial) (e : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) : forceStress M e i j = (M.μ_e + M.μ_c) * e i j + (M.μ_e - M.μ_c) * e j i +
      M.«λ_e» * e.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp only [forceStress_def, Matrix.add_apply, Matrix.smul_apply, infinitesimalStrain_apply,
    infinitesimalRotation_apply, smul_eq_mul]; ring

@[simp, grind =] theorem forceStress_zero (M : CosseratMaterial) : forceStress M 0 = 0 := by
  ext i j; simp

@[simp, grind =] theorem axlVec_forceStress (M : CosseratMaterial) (e : Matrix (Fin 3) (Fin 3) ℝ) :
    axlVec (forceStress M e) = (2 * M.μ_c) • axlVec e := by
  simp only [forceStress_def, map_add, map_smul, axlVec_infinitesimalStrain,
    axlVec_infinitesimalRotation, axlVec_one, smul_zero, add_zero, zero_add]

/-- Non-symmetric couple stress tensor
`m(K) = μ_e L_c² [2 α₁ sym(K) + 2 α₂ skew(K) + α₃ tr(K) 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def coupleStress (M : CosseratMaterial)
    (K : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (M.μ_e * M.L_c ^ 2) • ((2 * M.α₁) • K.infinitesimalStrain + (2 * M.α₂) • K.infinitesimalRotation +
    (M.α₃ * K.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

theorem coupleStress_def (M : CosseratMaterial) (K : Matrix (Fin 3) (Fin 3) ℝ) :
    coupleStress M K = (M.μ_e * M.L_c ^ 2) •
      ((2 * M.α₁) • K.infinitesimalStrain + (2 * M.α₂) • K.infinitesimalRotation +
        (M.α₃ * K.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rfl

@[simp, grind =] theorem coupleStress_apply (M : CosseratMaterial) (K : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) : coupleStress M K i j = M.μ_e * M.L_c ^ 2 *
      ((M.α₁ + M.α₂) * K i j + (M.α₁ - M.α₂) * K j i +
        M.α₃ * K.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  simp only [coupleStress_def, Matrix.smul_apply, Matrix.add_apply, infinitesimalStrain_apply,
    infinitesimalRotation_apply, smul_eq_mul]; ring

@[simp, grind =] theorem coupleStress_zero (M : CosseratMaterial) : coupleStress M 0 = 0 := by
  ext i j; simp

private lemma norm_sq_fin3_eq_sum (X : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖X‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, X i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (X i j)).symm

private lemma norm_sq_fin3_smul (c : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖c • X‖ ^ 2 = c ^ 2 * ‖X‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Exact quadratic expansion `W₁(e + δe) = W₁(e) + tr(σ(e) δeᵀ) + W₁(δe)`. -/
theorem macroEnergyDensity_add (M : CosseratMaterial) (e δe : Matrix (Fin 3) (Fin 3) ℝ) :
    macroEnergyDensity M (e + δe) =
      macroEnergyDensity M e + (forceStress M e * δeᵀ).trace + macroEnergyDensity M δe := by
  simp only [macroEnergyDensity_eq_sym_skew_trace M, norm_sq_fin3_eq_sum, infinitesimalStrain_apply,
    infinitesimalRotation_apply, forceStress_apply, trace, diag_apply, Matrix.mul_apply,
    transpose_apply, Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_three, Fin.isValue]
  norm_num; ring

/-- Exact quadratic expansion `W₂(K + δK) = W₂(K) + tr(m(K) δKᵀ) + W₂(δK)`. -/
theorem microEnergyDensity_add (M : CosseratMaterial) (K δK : Matrix (Fin 3) (Fin 3) ℝ) :
    microEnergyDensity M (K + δK) =
      microEnergyDensity M K + (coupleStress M K * δKᵀ).trace + microEnergyDensity M δK := by
  simp only [microEnergyDensity_eq_sym_skew_trace M, norm_sq_fin3_eq_sum, infinitesimalStrain_apply,
    infinitesimalRotation_apply, coupleStress_apply, trace, diag_apply, Matrix.mul_apply,
    transpose_apply, Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_three, Fin.isValue]
  norm_num; ring

/-- Homogeneous quadratic identity `W₁(e) = (1/2) tr(σ(e) eᵀ)`. -/
theorem macroEnergyDensity_eq_half_trace_forceStress (M : CosseratMaterial)
    (e : Matrix (Fin 3) (Fin 3) ℝ) :
    macroEnergyDensity M e = (1 / 2 : ℝ) * (forceStress M e * eᵀ).trace := by
  have h := macroEnergyDensity_add M e e
  have h2 : macroEnergyDensity M (e + e) = 4 * macroEnergyDensity M e := by
    have hs : ((2 : ℝ) • e).infinitesimalStrain = (2 : ℝ) • e.infinitesimalStrain := by
      ext i j; simp [infinitesimalStrain_apply]; ring
    have hr : ((2 : ℝ) • e).infinitesimalRotation = (2 : ℝ) • e.infinitesimalRotation := by
      ext i j; simp [infinitesimalRotation_apply]; ring
    rw [(two_smul ℝ e).symm, macroEnergyDensity_eq_sym_skew_trace,
      macroEnergyDensity_eq_sym_skew_trace, hs, hr, norm_sq_fin3_smul, norm_sq_fin3_smul,
      trace_smul, smul_eq_mul]; ring
  linarith

/-- Homogeneous quadratic identity `W₂(K) = (1/2) tr(m(K) Kᵀ)`. -/
theorem microEnergyDensity_eq_half_trace_coupleStress (M : CosseratMaterial)
    (K : Matrix (Fin 3) (Fin 3) ℝ) :
    microEnergyDensity M K = (1 / 2 : ℝ) * (coupleStress M K * Kᵀ).trace := by
  have h := microEnergyDensity_add M K K
  have h2 : microEnergyDensity M (K + K) = 4 * microEnergyDensity M K := by
    have hs : ((2 : ℝ) • K).infinitesimalStrain = (2 : ℝ) • K.infinitesimalStrain := by
      ext i j; simp [infinitesimalStrain_apply]; ring
    have hr : ((2 : ℝ) • K).infinitesimalRotation = (2 : ℝ) • K.infinitesimalRotation := by
      ext i j; simp [infinitesimalRotation_apply]; ring
    rw [(two_smul ℝ K).symm, microEnergyDensity_eq_sym_skew_trace,
      microEnergyDensity_eq_sym_skew_trace, hs, hr, norm_sq_fin3_smul, norm_sq_fin3_smul,
      trace_smul, smul_eq_mul]; ring
  linarith

/-- Continuous linear functional `δX ↦ tr(A * δXᵀ)` representing Frobenius pairing with `A`. -/
@[nolint defsWithUnderscore]
def frobeniusInnerCLM (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ where
  toFun δX := (A * δXᵀ).trace
  map_add' X Y := by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by simp [Matrix.transpose_smul, Matrix.trace_smul]
  cont := by
    have h : (fun δX : Matrix (Fin 3) (Fin 3) ℝ ↦ (A * δXᵀ).trace) =
        fun δX ↦ ∑ i : Fin 3, ∑ j : Fin 3, A i j * δX i j := by
      ext δX; simp [Matrix.trace, Matrix.mul_apply]
    rw [h]; fun_prop

@[simp, grind =] theorem frobeniusInnerCLM_apply (A δX : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInnerCLM A δX = (A * δXᵀ).trace := by rfl

private lemma isLittleO_of_abs_le_mul_norm_sq {f : Matrix (Fin 3) (Fin 3) ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ h, |f h| ≤ C * ‖h‖ ^ 2) :
    f =o[nhds (0 : Matrix (Fin 3) (Fin 3) ℝ)] fun h ↦ h := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  by_cases hC0 : C = 0
  · refine Filter.Eventually.of_forall fun h ↦ ?_
    have h0 := hf h; rw [hC0, zero_mul] at h0; rw [Real.norm_eq_abs]
    exact le_trans h0 (mul_nonneg hε.le (norm_nonneg h))
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin 3) (Fin 3) ℝ) (div_pos hε hCpos)]
      with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh; rw [Real.norm_eq_abs]
    calc |f h| ≤ C * ‖h‖ ^ 2 := hf h
      _ = (C * ‖h‖) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := by gcongr; exact ((lt_div_iff₀' hCpos).mp hh).le

private lemma cartan_weighted_abs_le (a b c : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    |a * ‖Elasticity.deviatoric h.infinitesimalStrain‖ ^ 2 +
        b * ‖h.infinitesimalRotation‖ ^ 2 + (c / 6) * h.trace ^ 2| ≤
      (|a| + |b| + |c| / 2) * ‖h‖ ^ 2 := by
  have hc := frobenius_norm_sq_cartan_decomp h
  have hd_nn : 0 ≤ ‖Elasticity.deviatoric h.infinitesimalStrain‖ ^ 2 := sq_nonneg _
  have hr_nn : 0 ≤ ‖h.infinitesimalRotation‖ ^ 2 := sq_nonneg _
  have ht_nn := sq_nonneg h.trace
  have hd_le : ‖Elasticity.deviatoric h.infinitesimalStrain‖ ^ 2 ≤ ‖h‖ ^ 2 := by linarith
  have hr_le : ‖h.infinitesimalRotation‖ ^ 2 ≤ ‖h‖ ^ 2 := by linarith
  have ht_le : h.trace ^ 2 ≤ 3 * ‖h‖ ^ 2 := by linarith
  calc |a * ‖Elasticity.deviatoric h.infinitesimalStrain‖ ^ 2 +
          b * ‖h.infinitesimalRotation‖ ^ 2 + (c / 6) * h.trace ^ 2|
      ≤ |a * ‖Elasticity.deviatoric h.infinitesimalStrain‖ ^ 2 +
            b * ‖h.infinitesimalRotation‖ ^ 2| +
          |(c / 6) * h.trace ^ 2| := abs_add_le _ _
    _ ≤ |a * ‖Elasticity.deviatoric h.infinitesimalStrain‖ ^ 2| +
          |b * ‖h.infinitesimalRotation‖ ^ 2| + |(c / 6) * h.trace ^ 2| := by
        gcongr; exact abs_add_le _ _
    _ = |a| * ‖Elasticity.deviatoric h.infinitesimalStrain‖ ^ 2 +
          |b| * ‖h.infinitesimalRotation‖ ^ 2 + (|c| / 6) * h.trace ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_nonneg hd_nn, abs_of_nonneg hr_nn,
          abs_of_nonneg ht_nn, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6)]
    _ ≤ |a| * ‖h‖ ^ 2 + |b| * ‖h‖ ^ 2 + (|c| / 6) * (3 * ‖h‖ ^ 2) := by gcongr
    _ = (|a| + |b| + |c| / 2) * ‖h‖ ^ 2 := by ring

/-- Constitutive Fréchet derivative `∂W₁/∂e = σ(e)`: the Fréchet derivative of
`macroEnergyDensity M` at `e` is `frobeniusInnerCLM (forceStress M e)`. -/
theorem hasFDerivAt_macroEnergyDensity (M : CosseratMaterial) (e : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (macroEnergyDensity M) (frobeniusInnerCLM (forceStress M e)) e := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (isLittleO_of_abs_le_mul_norm_sq
    (C := |M.μ_e| + |M.μ_c| + |2 * M.μ_e + 3 * M.«λ_e»| / 2) (by positivity) fun h ↦ ?_)
  have hrem : macroEnergyDensity M (e + h) - macroEnergyDensity M e -
      frobeniusInnerCLM (forceStress M e) h = macroEnergyDensity M h := by
    rw [frobeniusInnerCLM_apply, macroEnergyDensity_add]; ring
  exact (congrArg abs hrem).le.trans
    (cartan_weighted_abs_le M.μ_e M.μ_c (2 * M.μ_e + 3 * M.«λ_e») h)

/-- Constitutive Fréchet derivative `∂W₂/∂K = m(K)`: the Fréchet derivative of
`microEnergyDensity M` at `K` is `frobeniusInnerCLM (coupleStress M K)`. -/
theorem hasFDerivAt_microEnergyDensity (M : CosseratMaterial) (K : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (microEnergyDensity M) (frobeniusInnerCLM (coupleStress M K)) K := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (isLittleO_of_abs_le_mul_norm_sq
    (C := |M.μ_e * M.L_c ^ 2| * (|M.α₁| + |M.α₂| + |2 * M.α₁ + 3 * M.α₃| / 2))
    (by positivity) fun h ↦ ?_)
  have hrem : microEnergyDensity M (K + h) - microEnergyDensity M K -
      frobeniusInnerCLM (coupleStress M K) h = microEnergyDensity M h := by
    rw [frobeniusInnerCLM_apply, microEnergyDensity_add]; ring
  refine (congrArg abs hrem).le.trans ?_
  rw [microEnergyDensity_def, abs_mul]
  calc |M.μ_e * M.L_c ^ 2| *
        |M.α₁ * ‖Elasticity.deviatoric h.infinitesimalStrain‖ ^ 2 +
          M.α₂ * ‖h.infinitesimalRotation‖ ^ 2 + (2 * M.α₁ + 3 * M.α₃) / 6 * h.trace ^ 2|
      ≤ |M.μ_e * M.L_c ^ 2| * ((|M.α₁| + |M.α₂| + |2 * M.α₁ + 3 * M.α₃| / 2) * ‖h‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (cartan_weighted_abs_le M.α₁ M.α₂ (2 * M.α₁ + 3 * M.α₃) h)
          (abs_nonneg _)
    _ = |M.μ_e * M.L_c ^ 2| * (|M.α₁| + |M.α₂| + |2 * M.α₁ + 3 * M.α₃| / 2) * ‖h‖ ^ 2 := by ring

/-- Partial Fréchet derivative `∂W(e, K)/∂e = σ(e)` of the total elastic energy density. -/
theorem hasFDerivAt_elasticEnergyDensity_left (M : CosseratMaterial)
    (e K : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (fun e' ↦ elasticEnergyDensity M e' K) (frobeniusInnerCLM (forceStress M e)) e :=
  (hasFDerivAt_macroEnergyDensity M e).add_const (microEnergyDensity M K)

/-- Partial Fréchet derivative `∂W(e, K)/∂K = m(K)` of the total elastic energy density. -/
theorem hasFDerivAt_elasticEnergyDensity_right (M : CosseratMaterial)
    (e K : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (fun K' ↦ elasticEnergyDensity M e K') (frobeniusInnerCLM (coupleStress M K)) K :=
  (hasFDerivAt_microEnergyDensity M K).const_add (macroEnergyDensity M e)

end EnergySection

/-! ### Section 2.1, 3 & 4: 3D Kinematics, Cosserat PDE, Reduced Love System & Acoustic Matrix -/

/-- Coordinate partial derivative `∂g/∂x_l` of a scalar field `g : (Fin 3 → ℝ) → ℝ` at `x`. -/
@[nolint defsWithUnderscore]
noncomputable def partialDeriv (l : Fin 3) (g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun s ↦ g (Function.update x l s)) (x l)

theorem partialDeriv_def (l : Fin 3) (g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    partialDeriv l g x = deriv (fun s ↦ g (Function.update x l s)) (x l) := by rfl

@[simp, grind =] theorem partialDeriv_apply (l : Fin 3) (g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    partialDeriv l g x = deriv (fun s ↦ g (Function.update x l s)) (x l) := by rfl

private lemma update_eq_add_sub_smul_single (x : Fin 3 → ℝ) (l : Fin 3) (s : ℝ) :
    Function.update x l s = x + (s - x l) • Pi.single l 1 := by
  ext j
  by_cases hj : j = l
  · subst hj; simp
  · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]

private lemma hasDerivAt_update_coord (x : Fin 3 → ℝ) (l : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ Function.update x l s) (Pi.single l 1) (x l) := by
  have hfun : (fun s : ℝ ↦ Function.update x l s) = fun s ↦ x + (s - x l) • Pi.single l 1 := by
    ext s j; exact congrFun (update_eq_add_sub_smul_single x l s) j
  rw [hfun]
  have hsub : HasDerivAt (fun s : ℝ ↦ s - x l) 1 (x l) := (hasDerivAt_id (x l)).sub_const (x l)
  have hsmul : HasDerivAt (fun s : ℝ ↦ (s - x l) • Pi.single l (1 : ℝ))
      ((1 : ℝ) • Pi.single l 1) (x l) := hsub.smul_const (Pi.single l 1)
  have hadd := hsmul.const_add x
  rw [one_smul] at hadd
  simpa only [sub_self, zero_smul, add_zero] using hadd

/-- If `g` has Fréchet derivative `L` at `x`, then `s ↦ g (update x l s)` has derivative
`L (Pi.single l 1)` at `x l`. -/
theorem hasDerivAt_update_of_hasFDerivAt {g : (Fin 3 → ℝ) → ℝ} {L : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {x : Fin 3 → ℝ} (hg : HasFDerivAt g L x) (l : Fin 3) :
    HasDerivAt (fun s ↦ g (Function.update x l s)) (L (Pi.single l 1)) (x l) := by
  have hx : Function.update x l (x l) = x := Function.update_eq_self l x
  have hg' : HasFDerivAt g L (Function.update x l (x l)) := hx.symm ▸ hg
  exact hg'.comp_hasDerivAt (x l) (hasDerivAt_update_coord x l)

/-- For differentiable `g`, `partialDeriv l g x` equals `fderiv ℝ g x (Pi.single l 1)`. -/
theorem partialDeriv_eq_fderiv_single {g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hg : DifferentiableAt ℝ g x) (l : Fin 3) :
    partialDeriv l g x = fderiv ℝ g x (Pi.single l 1) :=
  (hasDerivAt_update_of_hasFDerivAt hg.hasFDerivAt l).deriv

/-- Schwarz symmetry of mixed second partial derivatives for `C²` scalar fields on `ℝ³`. -/
theorem partialDeriv_comm {g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (l i : Fin 3) :
    partialDeriv l (partialDeriv i g) x = partialDeriv i (partialDeriv l g) x := by
  have hsymm : IsSymmSndFDerivAt ℝ g x := hg.isSymmSndFDerivAt (by simp)
  have hdiff_fg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : ∀ᶠ y in nhds x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hcongr : ∀ k : Fin 3,
      partialDeriv k g =ᶠ[nhds x] fun y ↦ fderiv ℝ g y (Pi.single k 1) :=
    fun k ↦ hev.mono fun y hy ↦ partialDeriv_eq_fderiv_single hy k
  have hcalc : ∀ k m : Fin 3,
      partialDeriv k (partialDeriv m g) x =
        fderiv ℝ (fderiv ℝ g) x (Pi.single k 1) (Pi.single m 1) := by
    intro k m
    have hpull : (fun s ↦ partialDeriv m g (Function.update x k s)) =ᶠ[nhds (x k)]
        fun s ↦ fderiv ℝ g (Function.update x k s) (Pi.single m 1) := by
      have hcont : ContinuousAt (fun s ↦ Function.update x k s) (x k) :=
        (hasDerivAt_update_coord x k).continuousAt
      have hx : Function.update x k (x k) = x := Function.update_eq_self k x
      exact hcont.eventually (hx.symm ▸ hcongr m)
    rw [partialDeriv_def, Filter.EventuallyEq.deriv_eq hpull]
    have hclm := hdiff_fg.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single m (1 : ℝ)) x)
    rw [(hasDerivAt_update_of_hasFDerivAt hclm k).deriv]
    simp
  rw [hcalc l i, hcalc i l, hsymm.eq]

/-- Spatial Jacobian `(Du)_{il} = ∂u_i/∂x_l` with row gradients `(∇u₁ | ∇u₂ | ∇u₃)ᵀ`. -/
@[nolint defsWithUnderscore]
noncomputable def spatialGrad (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i l ↦ deriv (fun s ↦ f (Function.update x l s) i) (x l)
theorem spatialGrad_def (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    spatialGrad f x = Matrix.of fun i l ↦ deriv (fun s ↦ f (Function.update x l s) i) (x l) := by
  rfl
@[simp, grind =] theorem spatialGrad_apply (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ)
    (i l : Fin 3) : spatialGrad f x i l = deriv (fun s ↦ f (Function.update x l s) i) (x l) := by
  rfl
theorem spatialGrad_apply_eq_partialDeriv (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ)
    (i l : Fin 3) : spatialGrad f x i l = partialDeriv l (fun y ↦ f y i) x := by rfl

/-- Row-wise tensor divergence `(Div P)_i = ∑_l ∂P_{il}/∂x_l`. -/
@[nolint defsWithUnderscore]
noncomputable def tensorDiv (P : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ ∑ l : Fin 3, deriv (fun s ↦ P (Function.update x l s) i l) (x l)
theorem tensorDiv_def (P : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    tensorDiv P x = fun i ↦ ∑ l : Fin 3, deriv (fun s ↦ P (Function.update x l s) i l) (x l) := by
  rfl
@[simp, grind =] theorem tensorDiv_apply (P : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) :
    tensorDiv P x i = ∑ l : Fin 3, deriv (fun s ↦ P (Function.update x l s) i l) (x l) := by rfl

/-- Non-symmetric Cosserat strain tensor `e(x) = Du(x) - Anti(ϑ(x))`. -/
@[nolint defsWithUnderscore]
noncomputable def cosseratStrain (u ϑ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  spatialGrad u x - TauCeti.crossProductMatrix ℝ (ϑ x)
theorem cosseratStrain_def (u ϑ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    cosseratStrain u ϑ x = spatialGrad u x - TauCeti.crossProductMatrix ℝ (ϑ x) := by rfl
@[simp, grind =] theorem cosseratStrain_apply (u ϑ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ)
    (i l : Fin 3) :
    cosseratStrain u ϑ x i l = spatialGrad u x i l - TauCeti.crossProductMatrix ℝ (ϑ x) i l := by
  rfl

/-- Cosserat wryness / curvature tensor `K(x) = Dϑ(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def cosseratCurvature (ϑ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := spatialGrad ϑ x
theorem cosseratCurvature_def (ϑ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    cosseratCurvature ϑ x = spatialGrad ϑ x := by rfl
@[simp, grind =] theorem cosseratCurvature_apply (ϑ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ)
    (i l : Fin 3) : cosseratCurvature ϑ x i l = spatialGrad ϑ x i l := by rfl

/-- Full 3D isotropic Cosserat equations of motion on a spatial domain `Ω ⊆ ℝ³`. -/
@[nolint defsWithUnderscore]
def SatisfiesCosseratPDE (M : CosseratMaterial)
    (u ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (Ω : Set (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
    M.ρ * deriv (deriv (fun τ ↦ u x τ i)) t =
      (M.μ_e + M.μ_c) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y t i)) x) +
        (M.μ_e - M.μ_c + M.«λ_e») *
          (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ u y t l)) x) +
        2 * M.μ_c * (∑ l : Fin 3, ∑ s : Fin 3,
          Matrix.leviCivita3 i l s * partialDeriv l (fun y ↦ ϑ y t s) x) ∧
    M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ x τ i)) t =
      M.μ_e * M.L_c ^ 2 *
        ((M.α₁ + M.α₂) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ ϑ y t i)) x) +
          (M.α₁ - M.α₂ + M.α₃) *
            (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ ϑ y t l)) x)) +
        2 * M.μ_c * (∑ l : Fin 3, ∑ s : Fin 3,
          Matrix.leviCivita3 i s l * partialDeriv s (fun y ↦ u y t l) x) -
        4 * M.μ_c * ϑ x t i

theorem satisfiesCosseratPDE_def (M : CosseratMaterial)
    (u ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (Ω : Set (Fin 3 → ℝ)) :
    SatisfiesCosseratPDE M u ϑ Ω = ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
      M.ρ * deriv (deriv (fun τ ↦ u x τ i)) t =
        (M.μ_e + M.μ_c) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y t i)) x) +
          (M.μ_e - M.μ_c + M.«λ_e») *
            (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ u y t l)) x) +
          2 * M.μ_c * (∑ l : Fin 3, ∑ s : Fin 3,
            Matrix.leviCivita3 i l s * partialDeriv l (fun y ↦ ϑ y t s) x) ∧
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ x τ i)) t =
        M.μ_e * M.L_c ^ 2 *
          ((M.α₁ + M.α₂) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ ϑ y t i)) x) +
            (M.α₁ - M.α₂ + M.α₃) *
              (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ ϑ y t l)) x)) +
          2 * M.μ_c * (∑ l : Fin 3, ∑ s : Fin 3,
            Matrix.leviCivita3 i s l * partialDeriv s (fun y ↦ u y t l) x) -
          4 * M.μ_c * ϑ x t i := by rfl

@[simp, grind =] theorem satisfiesCosseratPDE_iff (M : CosseratMaterial)
    (u ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (Ω : Set (Fin 3 → ℝ)) :
    SatisfiesCosseratPDE M u ϑ Ω ↔ ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
      M.ρ * deriv (deriv (fun τ ↦ u x τ i)) t =
        (M.μ_e + M.μ_c) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y t i)) x) +
          (M.μ_e - M.μ_c + M.«λ_e») *
            (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ u y t l)) x) +
          2 * M.μ_c * (∑ l : Fin 3, ∑ s : Fin 3,
            Matrix.leviCivita3 i l s * partialDeriv l (fun y ↦ ϑ y t s) x) ∧
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ x τ i)) t =
        M.μ_e * M.L_c ^ 2 *
          ((M.α₁ + M.α₂) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ ϑ y t i)) x) +
            (M.α₁ - M.α₂ + M.α₃) *
              (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ ϑ y t l)) x)) +
          2 * M.μ_c * (∑ l : Fin 3, ∑ s : Fin 3,
            Matrix.leviCivita3 i s l * partialDeriv s (fun y ↦ u y t l) x) -
          4 * M.μ_c * ϑ x t i := by rfl

private lemma contDiffAt_coord {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (k : Fin 3) : ContDiffAt ℝ 2 (fun y ↦ f y k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff.contDiffAt.comp x hf

private lemma differentiableAt_partialDeriv_coord {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hf : ContDiffAt ℝ 2 f x) (k m : Fin 3) :
    DifferentiableAt ℝ (partialDeriv m (fun y ↦ f y k)) x := by
  have hfk := contDiffAt_coord hf k
  have hdiff_fg : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ f y k)) x :=
    (hfk.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ f z k) y :=
    (hfk.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hcongr : partialDeriv m (fun y ↦ f y k) =ᶠ[nhds x]
      fun y ↦ fderiv ℝ (fun z ↦ f z k) y (Pi.single m 1) :=
    hev.mono fun y hy ↦ partialDeriv_eq_fderiv_single hy m
  exact ((hdiff_fg.hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single m (1 : ℝ)) x)).differentiableAt).congr_of_eventuallyEq hcongr

private lemma differentiableAt_update_of_differentiableAt {g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hg : DifferentiableAt ℝ g x) (l : Fin 3) :
    DifferentiableAt ℝ (fun s ↦ g (Function.update x l s)) (x l) :=
  (hasDerivAt_update_of_hasFDerivAt hg.hasFDerivAt l).differentiableAt

private lemma sum_one_mul_comm_partialDeriv {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (c : ℝ) (i : Fin 3) :
    (∑ l : Fin 3, (c * if i = l then (1 : ℝ) else 0) *
        (∑ k : Fin 3, partialDeriv l (partialDeriv k (fun y ↦ f y k)) x)) =
      c * ∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ f y l)) x := by
  have h1 : (∑ l : Fin 3, (c * if i = l then (1 : ℝ) else 0) *
      (∑ k : Fin 3, partialDeriv l (partialDeriv k (fun y ↦ f y k)) x)) =
      c * ∑ k : Fin 3, partialDeriv i (partialDeriv k (fun y ↦ f y k)) x := by
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  rw [h1]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ partialDeriv_comm (contDiffAt_coord hf k) i k

/-- Divergence of the force stress `Div(σ(Du - Anti(ϑ)))` for `C²` displacement `u` and
differentiable microrotation `ϑ`. -/
theorem tensorDiv_forceStress_cosseratStrain (M : CosseratMaterial)
    {u ϑ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hϑ : DifferentiableAt ℝ ϑ x) (i : Fin 3) :
    tensorDiv (fun y ↦ forceStress M (cosseratStrain u ϑ y)) x i =
      (M.μ_e + M.μ_c) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y i)) x) +
        (M.μ_e - M.μ_c + M.«λ_e») *
          (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ u y l)) x) +
        2 * M.μ_c * (∑ l : Fin 3, ∑ s : Fin 3,
          Matrix.leviCivita3 i l s * partialDeriv l (fun y ↦ ϑ y s) x) := by
  have hd_u : ∀ k m l : Fin 3,
      DifferentiableAt ℝ (fun s ↦ partialDeriv m (fun y ↦ u y k) (Function.update x l s)) (x l) :=
    fun k m l ↦ differentiableAt_update_of_differentiableAt
      (differentiableAt_partialDeriv_coord hu k m) l
  have hd_ϑ : ∀ s l : Fin 3,
      DifferentiableAt ℝ (fun r ↦ ϑ (Function.update x l r) s) (x l) := fun s l ↦
    differentiableAt_update_of_differentiableAt
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) s).differentiableAt.comp x hϑ) l
  have hsigma : ∀ y (l : Fin 3),
      forceStress M (cosseratStrain u ϑ y) i l =
        (M.μ_e + M.μ_c) * partialDeriv l (fun z ↦ u z i) y +
          (M.μ_e - M.μ_c) * partialDeriv i (fun z ↦ u z l) y +
          (M.«λ_e» * if i = l then (1 : ℝ) else 0) *
            (∑ k : Fin 3, partialDeriv k (fun z ↦ u z k) y) +
          2 * M.μ_c * (∑ s : Fin 3, Matrix.leviCivita3 i l s * ϑ y s) := by
    intro y l
    have htr : (cosseratStrain u ϑ y).trace = ∑ k : Fin 3, partialDeriv k (fun z ↦ u z k) y := by
      rw [cosseratStrain_def, trace_sub, trace_crossProductMatrix, sub_zero]; rfl
    rw [forceStress_apply, Matrix.one_apply, htr, cosseratStrain_apply, cosseratStrain_apply,
      spatialGrad_apply_eq_partialDeriv, spatialGrad_apply_eq_partialDeriv,
      crossProductMatrix_apply_leviCivita, crossProductMatrix_apply_leviCivita]
    have hswap : ∑ s : Fin 3, Matrix.leviCivita3 l i s * ϑ y s =
        -(∑ s : Fin 3, Matrix.leviCivita3 i l s * ϑ y s) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.leviCivita3_swap_left]; ring
    rw [hswap]; ring
  rw [tensorDiv_apply]
  have hterm : ∀ l : Fin 3,
      deriv (fun s ↦ forceStress M (cosseratStrain u ϑ (Function.update x l s)) i l) (x l) =
        (M.μ_e + M.μ_c) * partialDeriv l (partialDeriv l (fun y ↦ u y i)) x +
          (M.μ_e - M.μ_c) * partialDeriv l (partialDeriv i (fun y ↦ u y l)) x +
          (M.«λ_e» * if i = l then (1 : ℝ) else 0) *
            (∑ k : Fin 3, partialDeriv l (partialDeriv k (fun y ↦ u y k)) x) +
          2 * M.μ_c *
            (∑ s : Fin 3, Matrix.leviCivita3 i l s * partialDeriv l (fun y ↦ ϑ y s) x) := by
    intro l; simp only [hsigma _ l]
    have hsum_u := DifferentiableAt.fun_sum (u := Finset.univ) fun k _ ↦ hd_u k k l
    have hsum_ϑ := DifferentiableAt.fun_sum (u := Finset.univ) fun r _ ↦
      (hd_ϑ r l).const_mul (Matrix.leviCivita3 i l r)
    have hd1 := (hd_u i l l).const_mul (M.μ_e + M.μ_c)
    have hd2 := (hd_u l i l).const_mul (M.μ_e - M.μ_c)
    have hd3 := hsum_u.const_mul (M.«λ_e» * if i = l then (1 : ℝ) else 0)
    have hd4 := hsum_ϑ.const_mul (2 * M.μ_c)
    rw [deriv_fun_add ((hd1.fun_add hd2).fun_add hd3) hd4, deriv_fun_add (hd1.fun_add hd2) hd3,
      deriv_fun_add hd1 hd2, deriv_const_mul _ (hd_u i l l), deriv_const_mul _ (hd_u l i l),
      deriv_const_mul _ hsum_u, deriv_const_mul _ hsum_ϑ,
      deriv_fun_sum fun k _ ↦ hd_u k k l, deriv_fun_sum fun r _ ↦ (hd_ϑ r l).const_mul _]
    have hinnerϑ : (∑ r : Fin 3, deriv (fun s ↦ Matrix.leviCivita3 i l r *
        ϑ (Function.update x l s) r) (x l)) =
        ∑ r : Fin 3, Matrix.leviCivita3 i l r * partialDeriv l (fun y ↦ ϑ y r) x :=
      Finset.sum_congr rfl fun r _ ↦ deriv_const_mul _ (hd_ϑ r l)
    rw [hinnerϑ]; rfl
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_one_mul_comm_partialDeriv hu M.«λ_e» i]
  ring

/-- Divergence of the couple stress `Div(m(Dϑ))` for `C²` microrotation `ϑ`. -/
theorem tensorDiv_coupleStress_cosseratCurvature (M : CosseratMaterial)
    {ϑ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hϑ : ContDiffAt ℝ 2 ϑ x) (i : Fin 3) :
    tensorDiv (fun y ↦ coupleStress M (cosseratCurvature ϑ y)) x i =
      M.μ_e * M.L_c ^ 2 *
        ((M.α₁ + M.α₂) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ ϑ y i)) x) +
          (M.α₁ - M.α₂ + M.α₃) *
            (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ ϑ y l)) x)) := by
  have hd_ϑ : ∀ k m l : Fin 3,
      DifferentiableAt ℝ (fun s ↦ partialDeriv m (fun y ↦ ϑ y k) (Function.update x l s)) (x l) :=
    fun k m l ↦ differentiableAt_update_of_differentiableAt
      (differentiableAt_partialDeriv_coord hϑ k m) l
  have hm : ∀ y (l : Fin 3),
      coupleStress M (cosseratCurvature ϑ y) i l =
        M.μ_e * M.L_c ^ 2 * (M.α₁ + M.α₂) * partialDeriv l (fun z ↦ ϑ z i) y +
          M.μ_e * M.L_c ^ 2 * (M.α₁ - M.α₂) * partialDeriv i (fun z ↦ ϑ z l) y +
          (M.μ_e * M.L_c ^ 2 * M.α₃ * if i = l then (1 : ℝ) else 0) *
            (∑ k : Fin 3, partialDeriv k (fun z ↦ ϑ z k) y) := by
    intro y l
    have htr : (cosseratCurvature ϑ y).trace = ∑ k : Fin 3, partialDeriv k (fun z ↦ ϑ z k) y := rfl
    rw [coupleStress_apply, Matrix.one_apply, htr, cosseratCurvature_apply,
      cosseratCurvature_apply, spatialGrad_apply_eq_partialDeriv,
      spatialGrad_apply_eq_partialDeriv]
    ring
  rw [tensorDiv_apply]
  have hterm : ∀ l : Fin 3,
      deriv (fun s ↦ coupleStress M (cosseratCurvature ϑ (Function.update x l s)) i l) (x l) =
        M.μ_e * M.L_c ^ 2 * (M.α₁ + M.α₂) * partialDeriv l (partialDeriv l (fun y ↦ ϑ y i)) x +
          M.μ_e * M.L_c ^ 2 * (M.α₁ - M.α₂) * partialDeriv l (partialDeriv i (fun y ↦ ϑ y l)) x +
          (M.μ_e * M.L_c ^ 2 * M.α₃ * if i = l then (1 : ℝ) else 0) *
            (∑ k : Fin 3, partialDeriv l (partialDeriv k (fun y ↦ ϑ y k)) x) := by
    intro l; simp only [hm _ l]
    have hsum := DifferentiableAt.fun_sum (u := Finset.univ) fun k _ ↦ hd_ϑ k k l
    have hd1 := (hd_ϑ i l l).const_mul (M.μ_e * M.L_c ^ 2 * (M.α₁ + M.α₂))
    have hd2 := (hd_ϑ l i l).const_mul (M.μ_e * M.L_c ^ 2 * (M.α₁ - M.α₂))
    have hd3 := hsum.const_mul (M.μ_e * M.L_c ^ 2 * M.α₃ * if i = l then (1 : ℝ) else 0)
    rw [deriv_fun_add (hd1.fun_add hd2) hd3, deriv_fun_add hd1 hd2,
      deriv_const_mul _ (hd_ϑ i l l), deriv_const_mul _ (hd_ϑ l i l),
      deriv_const_mul _ hsum, deriv_fun_sum fun k _ ↦ hd_ϑ k k l]; rfl
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_one_mul_comm_partialDeriv hϑ (M.μ_e * M.L_c ^ 2 * M.α₃) i]
  ring

/-- Pointwise axial force-stress identity matching the algebraic coupling term in the angular
momentum equation. -/
theorem two_mul_axlVec_forceStress_cosseratStrain (M : CosseratMaterial)
    (u ϑ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (i : Fin 3) :
    2 * axlVec (forceStress M (cosseratStrain u ϑ x)) i =
      2 * M.μ_c * (∑ l : Fin 3, ∑ s : Fin 3,
        Matrix.leviCivita3 i s l * partialDeriv s (fun y ↦ u y l) x) -
        4 * M.μ_c * ϑ x i := by
  rw [axlVec_forceStress M, Pi.smul_apply, smul_eq_mul, cosseratStrain_def, map_sub, Pi.sub_apply,
    axlVec_crossProductMatrix]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- For spatially `C²` displacement and microrotation fields, `SatisfiesCosseratPDE` is equivalent
to the tensorial balance laws `ρ u_{tt} = Div σ` and `ρ J ϑ_{tt} = Div m + 2 axl(σ)`. -/
theorem satisfiesCosseratPDE_iff_tensorDiv (M : CosseratMaterial)
    {u ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {Ω : Set (Fin 3 → ℝ)}
    (hu : ∀ x ∈ Ω, ∀ t : ℝ, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hϑ : ∀ x ∈ Ω, ∀ t : ℝ, ContDiffAt ℝ 2 (fun y ↦ ϑ y t) x) :
    SatisfiesCosseratPDE M u ϑ Ω ↔ ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
      M.ρ * deriv (deriv (fun τ ↦ u x τ i)) t =
        tensorDiv (fun y ↦ forceStress M (cosseratStrain (fun z ↦ u z t) (fun z ↦ ϑ z t) y)) x i ∧
      M.ρ * M.microInertia * deriv (deriv (fun τ ↦ ϑ x τ i)) t =
        tensorDiv (fun y ↦ coupleStress M (cosseratCurvature (fun z ↦ ϑ z t) y)) x i +
          2 * axlVec (forceStress M (cosseratStrain (fun z ↦ u z t) (fun z ↦ ϑ z t) x)) i := by
  rw [satisfiesCosseratPDE_iff]
  refine forall₂_congr fun x hx ↦ forall_congr' fun t ↦ forall_congr' fun i ↦ ?_
  have hϑ_diff := (hϑ x hx t).differentiableAt (by norm_num)
  rw [tensorDiv_forceStress_cosseratStrain M (hu x hx t) hϑ_diff i,
    tensorDiv_coupleStress_cosseratCurvature M (hϑ x hx t) i,
    two_mul_axlVec_forceStress_cosseratStrain]
  have hJ : M.ρ * M.microInertia = M.ρ * M.j * M.μ_e * M.τ_c ^ 2 := by
    rw [CosseratMaterial.microInertia_def]; ring
  rw [hJ]; exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Reduced 2D Love-wave system of partial differential equations on the half-space `x₂ ≥ 0` for
`(u₃, ϑ₁, ϑ₂)` as functions of `(x₁, x₂, t)`. -/
@[nolint defsWithUnderscore]
def SatisfiesLovePDE (M : CosseratMaterial) (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x₁ x₂ t : ℝ, 0 ≤ x₂ →
    M.ρ * deriv (deriv (fun τ ↦ u₃ x₁ x₂ τ)) t =
      (M.μ_e + M.μ_c) *
        (deriv (deriv (fun s ↦ u₃ s x₂ t)) x₁ + deriv (deriv (fun s ↦ u₃ x₁ s t)) x₂) -
        2 * M.μ_c * deriv (fun s ↦ ϑ₂ s x₂ t) x₁ + 2 * M.μ_c * deriv (fun s ↦ ϑ₁ x₁ s t) x₂ ∧
    M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₁ x₁ x₂ τ)) t =
      M.μ_e * M.L_c ^ 2 *
        ((2 * M.α₁ + M.α₃) * deriv (deriv (fun s ↦ ϑ₁ s x₂ t)) x₁ +
          (M.α₁ + M.α₂) * deriv (deriv (fun s ↦ ϑ₁ x₁ s t)) x₂ +
          (M.α₁ - M.α₂ + M.α₃) * deriv (fun s₁ ↦ deriv (fun s₂ ↦ ϑ₂ s₁ s₂ t) x₂) x₁) -
        2 * M.μ_c * deriv (fun s ↦ u₃ x₁ s t) x₂ - 4 * M.μ_c * ϑ₁ x₁ x₂ t ∧
    M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₂ x₁ x₂ τ)) t =
      M.μ_e * M.L_c ^ 2 *
        ((M.α₁ + M.α₂) * deriv (deriv (fun s ↦ ϑ₂ s x₂ t)) x₁ +
          (2 * M.α₁ + M.α₃) * deriv (deriv (fun s ↦ ϑ₂ x₁ s t)) x₂ +
          (M.α₁ - M.α₂ + M.α₃) * deriv (fun s₁ ↦ deriv (fun s₂ ↦ ϑ₁ s₁ s₂ t) x₂) x₁) +
        2 * M.μ_c * deriv (fun s ↦ u₃ s x₂ t) x₁ - 4 * M.μ_c * ϑ₂ x₁ x₂ t

theorem satisfiesLovePDE_def (M : CosseratMaterial) (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesLovePDE M u₃ ϑ₁ ϑ₂ = ∀ x₁ x₂ t : ℝ, 0 ≤ x₂ →
      M.ρ * deriv (deriv (fun τ ↦ u₃ x₁ x₂ τ)) t =
        (M.μ_e + M.μ_c) *
          (deriv (deriv (fun s ↦ u₃ s x₂ t)) x₁ + deriv (deriv (fun s ↦ u₃ x₁ s t)) x₂) -
          2 * M.μ_c * deriv (fun s ↦ ϑ₂ s x₂ t) x₁ + 2 * M.μ_c * deriv (fun s ↦ ϑ₁ x₁ s t) x₂ ∧
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₁ x₁ x₂ τ)) t =
        M.μ_e * M.L_c ^ 2 *
          ((2 * M.α₁ + M.α₃) * deriv (deriv (fun s ↦ ϑ₁ s x₂ t)) x₁ +
            (M.α₁ + M.α₂) * deriv (deriv (fun s ↦ ϑ₁ x₁ s t)) x₂ +
            (M.α₁ - M.α₂ + M.α₃) * deriv (fun s₁ ↦ deriv (fun s₂ ↦ ϑ₂ s₁ s₂ t) x₂) x₁) -
          2 * M.μ_c * deriv (fun s ↦ u₃ x₁ s t) x₂ - 4 * M.μ_c * ϑ₁ x₁ x₂ t ∧
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₂ x₁ x₂ τ)) t =
        M.μ_e * M.L_c ^ 2 *
          ((M.α₁ + M.α₂) * deriv (deriv (fun s ↦ ϑ₂ s x₂ t)) x₁ +
            (2 * M.α₁ + M.α₃) * deriv (deriv (fun s ↦ ϑ₂ x₁ s t)) x₂ +
            (M.α₁ - M.α₂ + M.α₃) * deriv (fun s₁ ↦ deriv (fun s₂ ↦ ϑ₁ s₁ s₂ t) x₂) x₁) +
          2 * M.μ_c * deriv (fun s ↦ u₃ s x₂ t) x₁ - 4 * M.μ_c * ϑ₂ x₁ x₂ t := by rfl

@[simp, grind =] theorem satisfiesLovePDE_iff (M : CosseratMaterial) (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesLovePDE M u₃ ϑ₁ ϑ₂ ↔ ∀ x₁ x₂ t : ℝ, 0 ≤ x₂ →
      M.ρ * deriv (deriv (fun τ ↦ u₃ x₁ x₂ τ)) t =
        (M.μ_e + M.μ_c) *
          (deriv (deriv (fun s ↦ u₃ s x₂ t)) x₁ + deriv (deriv (fun s ↦ u₃ x₁ s t)) x₂) -
          2 * M.μ_c * deriv (fun s ↦ ϑ₂ s x₂ t) x₁ + 2 * M.μ_c * deriv (fun s ↦ ϑ₁ x₁ s t) x₂ ∧
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₁ x₁ x₂ τ)) t =
        M.μ_e * M.L_c ^ 2 *
          ((2 * M.α₁ + M.α₃) * deriv (deriv (fun s ↦ ϑ₁ s x₂ t)) x₁ +
            (M.α₁ + M.α₂) * deriv (deriv (fun s ↦ ϑ₁ x₁ s t)) x₂ +
            (M.α₁ - M.α₂ + M.α₃) * deriv (fun s₁ ↦ deriv (fun s₂ ↦ ϑ₂ s₁ s₂ t) x₂) x₁) -
          2 * M.μ_c * deriv (fun s ↦ u₃ x₁ s t) x₂ - 4 * M.μ_c * ϑ₁ x₁ x₂ t ∧
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₂ x₁ x₂ τ)) t =
        M.μ_e * M.L_c ^ 2 *
          ((M.α₁ + M.α₂) * deriv (deriv (fun s ↦ ϑ₂ s x₂ t)) x₁ +
            (2 * M.α₁ + M.α₃) * deriv (deriv (fun s ↦ ϑ₂ x₁ s t)) x₂ +
            (M.α₁ - M.α₂ + M.α₃) * deriv (fun s₁ ↦ deriv (fun s₂ ↦ ϑ₁ s₁ s₂ t) x₂) x₁) +
          2 * M.μ_c * deriv (fun s ↦ u₃ s x₂ t) x₁ - 4 * M.μ_c * ϑ₂ x₁ x₂ t := by rfl

/-- Traction-free surface boundary conditions at `x₂ = 0` (`σ₂₃ = m₂₁ = m₂₂ = 0`) for the reduced
Love-wave system. -/
@[nolint defsWithUnderscore]
def SatisfiesLoveBC (M : CosseratMaterial) (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x₁ t : ℝ,
    (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ x₁ s t) 0 + 2 * M.μ_c * ϑ₁ x₁ 0 t = 0 ∧
    M.μ_e * M.L_c ^ 2 * (M.α₁ + M.α₂) * deriv (fun s ↦ ϑ₁ x₁ s t) 0 +
      M.μ_e * M.L_c ^ 2 * (M.α₁ - M.α₂) * deriv (fun s ↦ ϑ₂ s 0 t) x₁ = 0 ∧
    M.μ_e * M.L_c ^ 2 * M.α₃ * deriv (fun s ↦ ϑ₁ s 0 t) x₁ +
      M.μ_e * M.L_c ^ 2 * (2 * M.α₁ + M.α₃) * deriv (fun s ↦ ϑ₂ x₁ s t) 0 = 0

theorem satisfiesLoveBC_def (M : CosseratMaterial) (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesLoveBC M u₃ ϑ₁ ϑ₂ = ∀ x₁ t : ℝ,
      (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ x₁ s t) 0 + 2 * M.μ_c * ϑ₁ x₁ 0 t = 0 ∧
      M.μ_e * M.L_c ^ 2 * (M.α₁ + M.α₂) * deriv (fun s ↦ ϑ₁ x₁ s t) 0 +
        M.μ_e * M.L_c ^ 2 * (M.α₁ - M.α₂) * deriv (fun s ↦ ϑ₂ s 0 t) x₁ = 0 ∧
      M.μ_e * M.L_c ^ 2 * M.α₃ * deriv (fun s ↦ ϑ₁ s 0 t) x₁ +
        M.μ_e * M.L_c ^ 2 * (2 * M.α₁ + M.α₃) * deriv (fun s ↦ ϑ₂ x₁ s t) 0 = 0 := by rfl

@[simp, grind =] theorem satisfiesLoveBC_iff (M : CosseratMaterial) (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesLoveBC M u₃ ϑ₁ ϑ₂ ↔ ∀ x₁ t : ℝ,
      (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ x₁ s t) 0 + 2 * M.μ_c * ϑ₁ x₁ 0 t = 0 ∧
      M.μ_e * M.L_c ^ 2 * (M.α₁ + M.α₂) * deriv (fun s ↦ ϑ₁ x₁ s t) 0 +
        M.μ_e * M.L_c ^ 2 * (M.α₁ - M.α₂) * deriv (fun s ↦ ϑ₂ s 0 t) x₁ = 0 ∧
      M.μ_e * M.L_c ^ 2 * M.α₃ * deriv (fun s ↦ ϑ₁ s 0 t) x₁ +
        M.μ_e * M.L_c ^ 2 * (2 * M.α₁ + M.α₃) * deriv (fun s ↦ ϑ₂ x₁ s t) 0 = 0 := by rfl

/-- Diagonal antiplane Cosserat inertia matrix `Î = diag(ρ, ρ j μ_e τ_c², ρ j μ_e τ_c²)`. -/
@[nolint defsWithUnderscore]
def inertiaMatrixHat (M : CosseratMaterial) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![M.ρ, M.ρ * M.j * M.μ_e * M.τ_c ^ 2, M.ρ * M.j * M.μ_e * M.τ_c ^ 2]
theorem inertiaMatrixHat_def (M : CosseratMaterial) : inertiaMatrixHat M =
    Matrix.diagonal ![M.ρ, M.ρ * M.j * M.μ_e * M.τ_c ^ 2, M.ρ * M.j * M.μ_e * M.τ_c ^ 2] := by rfl
@[simp, grind =] theorem inertiaMatrixHat_apply_00 (M : CosseratMaterial) :
    inertiaMatrixHat M 0 0 = M.ρ := by rfl
@[simp, grind =] theorem inertiaMatrixHat_apply_11 (M : CosseratMaterial) :
    inertiaMatrixHat M 1 1 = M.ρ * M.j * M.μ_e * M.τ_c ^ 2 := by rfl
@[simp, grind =] theorem inertiaMatrixHat_apply_22 (M : CosseratMaterial) :
    inertiaMatrixHat M 2 2 = M.ρ * M.j * M.μ_e * M.τ_c ^ 2 := by rfl
theorem inertiaMatrixHat_apply_of_ne (M : CosseratMaterial) {i j : Fin 3} (h : i ≠ j) :
    inertiaMatrixHat M i j = 0 := by rw [inertiaMatrixHat_def M]; exact diagonal_apply_ne _ h
theorem isSymm_inertiaMatrixHat (M : CosseratMaterial) : (inertiaMatrixHat M).IsSymm := by
  rw [inertiaMatrixHat_def M]; exact isSymm_diagonal _

/-- Positive square root `Î^{1/2}` of the diagonal antiplane inertia matrix. -/
@[nolint defsWithUnderscore]
noncomputable def inertiaSqrtMatrix (M : CosseratMaterial) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![√M.ρ, √(M.ρ * M.j * M.μ_e * M.τ_c ^ 2), √(M.ρ * M.j * M.μ_e * M.τ_c ^ 2)]
theorem inertiaSqrtMatrix_def (M : CosseratMaterial) : inertiaSqrtMatrix M = Matrix.diagonal
    ![√M.ρ, √(M.ρ * M.j * M.μ_e * M.τ_c ^ 2), √(M.ρ * M.j * M.μ_e * M.τ_c ^ 2)] := by rfl
@[simp, grind =] theorem inertiaSqrtMatrix_apply_00 (M : CosseratMaterial) :
    inertiaSqrtMatrix M 0 0 = √M.ρ := by rfl
@[simp, grind =] theorem inertiaSqrtMatrix_apply_11 (M : CosseratMaterial) :
    inertiaSqrtMatrix M 1 1 = √(M.ρ * M.j * M.μ_e * M.τ_c ^ 2) := by rfl
@[simp, grind =] theorem inertiaSqrtMatrix_apply_22 (M : CosseratMaterial) :
    inertiaSqrtMatrix M 2 2 = √(M.ρ * M.j * M.μ_e * M.τ_c ^ 2) := by rfl
theorem inertiaSqrtMatrix_apply_of_ne (M : CosseratMaterial) {i j : Fin 3} (h : i ≠ j) :
    inertiaSqrtMatrix M i j = 0 := by rw [inertiaSqrtMatrix_def M]; exact diagonal_apply_ne _ h
theorem isSymm_inertiaSqrtMatrix (M : CosseratMaterial) : (inertiaSqrtMatrix M).IsSymm := by
  rw [inertiaSqrtMatrix_def M]; exact isSymm_diagonal _

/-- Inverse square root `Î^{-1/2}` of the diagonal antiplane inertia matrix. -/
@[nolint defsWithUnderscore]
noncomputable def inertiaInvSqrtMatrix (M : CosseratMaterial) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal
    ![(√M.ρ)⁻¹, (√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹, (√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹]
theorem inertiaInvSqrtMatrix_def (M : CosseratMaterial) :
    inertiaInvSqrtMatrix M = Matrix.diagonal
      ![(√M.ρ)⁻¹, (√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹,
        (√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹] := by rfl
@[simp, grind =] theorem inertiaInvSqrtMatrix_apply_00 (M : CosseratMaterial) :
    inertiaInvSqrtMatrix M 0 0 = (√M.ρ)⁻¹ := by rfl
@[simp, grind =] theorem inertiaInvSqrtMatrix_apply_11 (M : CosseratMaterial) :
    inertiaInvSqrtMatrix M 1 1 = (√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹ := by rfl
@[simp, grind =] theorem inertiaInvSqrtMatrix_apply_22 (M : CosseratMaterial) :
    inertiaInvSqrtMatrix M 2 2 = (√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹ := by rfl
theorem inertiaInvSqrtMatrix_apply_of_ne (M : CosseratMaterial) {i j : Fin 3} (h : i ≠ j) :
    inertiaInvSqrtMatrix M i j = 0 := by
  rw [inertiaInvSqrtMatrix_def M]; exact diagonal_apply_ne _ h
theorem isSymm_inertiaInvSqrtMatrix (M : CosseratMaterial) : (inertiaInvSqrtMatrix M).IsSymm := by
  rw [inertiaInvSqrtMatrix_def M]; exact isSymm_diagonal _

/-- Under `HasPositiveInertia` and `0 < M.μ_e`, `(Î^{1/2})² = Î`. -/
theorem inertiaSqrtMatrix_mul_self {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hμ : 0 < M.μ_e) : inertiaSqrtMatrix M * inertiaSqrtMatrix M = inertiaMatrixHat M := by
  rcases hI with ⟨hρ, hj, _, hτ⟩
  have hJ : 0 ≤ M.ρ * M.j * M.μ_e * M.τ_c ^ 2 := by positivity
  rw [inertiaSqrtMatrix_def, diagonal_mul_diagonal, inertiaMatrixHat_def]
  congr 1; ext i; fin_cases i <;> simp [Real.mul_self_sqrt hρ.le, Real.mul_self_sqrt hJ]

/-- Under `HasPositiveInertia` and `0 < M.μ_e`, `Î^{1/2} * Î^{-1/2} = 1`. -/
theorem inertiaSqrtMatrix_mul_invSqrt {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hμ : 0 < M.μ_e) : inertiaSqrtMatrix M * inertiaInvSqrtMatrix M = 1 := by
  rcases hI with ⟨hρ, hj, _, hτ⟩
  have hρs : √M.ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have hJs : √(M.ρ * M.j * M.μ_e * M.τ_c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [inertiaSqrtMatrix_def, inertiaInvSqrtMatrix_def, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; fin_cases i <;> simp [mul_inv_cancel₀ hρs, mul_inv_cancel₀ hJs]

/-- Under `HasPositiveInertia` and `0 < M.μ_e`, `Î^{-1/2} * Î^{1/2} = 1`. -/
theorem inertiaInvSqrtMatrix_mul_sqrt {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hμ : 0 < M.μ_e) : inertiaInvSqrtMatrix M * inertiaSqrtMatrix M = 1 := by
  rcases hI with ⟨hρ, hj, _, hτ⟩
  have hρs : √M.ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have hJs : √(M.ρ * M.j * M.μ_e * M.τ_c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [inertiaInvSqrtMatrix_def, inertiaSqrtMatrix_def, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; fin_cases i <;> simp [inv_mul_cancel₀ hρs, inv_mul_cancel₀ hJs]

/-- Unscaled `3 × 3` antiplane acoustic dispersion matrix `Q₂(ξ, k)` for propagation direction
`ξ = (ξ₀, ξ₁, 0)` and wave number `k`. -/
@[nolint defsWithUnderscore]
def acousticMatrixQ2 (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![k ^ 2 * (M.μ_e + M.μ_c), -2 * M.μ_c * k * ξ 1, 2 * M.μ_c * k * ξ 0],
      ![-2 * M.μ_c * k * ξ 1,
        M.μ_e * M.L_c ^ 2 * k ^ 2 * ((2 * M.α₁ + M.α₃) * ξ 0 ^ 2 + (M.α₁ + M.α₂) * ξ 1 ^ 2) +
          4 * M.μ_c, M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ - M.α₂ + M.α₃) * ξ 0 * ξ 1],
      ![2 * M.μ_c * k * ξ 0, M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ - M.α₂ + M.α₃) * ξ 0 * ξ 1,
        M.μ_e * M.L_c ^ 2 * k ^ 2 * ((M.α₁ + M.α₂) * ξ 0 ^ 2 + (2 * M.α₁ + M.α₃) * ξ 1 ^ 2) +
          4 * M.μ_c]]

theorem acousticMatrixQ2_def (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    acousticMatrixQ2 M ξ k = Matrix.of
      ![![k ^ 2 * (M.μ_e + M.μ_c), -2 * M.μ_c * k * ξ 1, 2 * M.μ_c * k * ξ 0],
        ![-2 * M.μ_c * k * ξ 1,
          M.μ_e * M.L_c ^ 2 * k ^ 2 * ((2 * M.α₁ + M.α₃) * ξ 0 ^ 2 + (M.α₁ + M.α₂) * ξ 1 ^ 2) +
            4 * M.μ_c, M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ - M.α₂ + M.α₃) * ξ 0 * ξ 1],
        ![2 * M.μ_c * k * ξ 0, M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ - M.α₂ + M.α₃) * ξ 0 * ξ 1,
          M.μ_e * M.L_c ^ 2 * k ^ 2 * ((M.α₁ + M.α₂) * ξ 0 ^ 2 + (2 * M.α₁ + M.α₃) * ξ 1 ^ 2) +
            4 * M.μ_c]] := by rfl

@[simp, grind =] theorem acousticMatrixQ2_apply_00 (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    acousticMatrixQ2 M ξ k 0 0 = k ^ 2 * (M.μ_e + M.μ_c) := by rfl
@[simp, grind =] theorem acousticMatrixQ2_apply_01 (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    acousticMatrixQ2 M ξ k 0 1 = -2 * M.μ_c * k * ξ 1 := by rfl
@[simp, grind =] theorem acousticMatrixQ2_apply_02 (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    acousticMatrixQ2 M ξ k 0 2 = 2 * M.μ_c * k * ξ 0 := by rfl
@[simp, grind =] theorem acousticMatrixQ2_apply_10 (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    acousticMatrixQ2 M ξ k 1 0 = -2 * M.μ_c * k * ξ 1 := by rfl
@[simp, grind =] theorem acousticMatrixQ2_apply_11 (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    acousticMatrixQ2 M ξ k 1 1 = M.μ_e * M.L_c ^ 2 * k ^ 2 *
      ((2 * M.α₁ + M.α₃) * ξ 0 ^ 2 + (M.α₁ + M.α₂) * ξ 1 ^ 2) + 4 * M.μ_c := by rfl
@[simp, grind =] theorem acousticMatrixQ2_apply_12 (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    acousticMatrixQ2 M ξ k 1 2 =
      M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ - M.α₂ + M.α₃) * ξ 0 * ξ 1 := by rfl
@[simp, grind =] theorem acousticMatrixQ2_apply_20 (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    acousticMatrixQ2 M ξ k 2 0 = 2 * M.μ_c * k * ξ 0 := by rfl
@[simp, grind =] theorem acousticMatrixQ2_apply_21 (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    acousticMatrixQ2 M ξ k 2 1 =
      M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ - M.α₂ + M.α₃) * ξ 0 * ξ 1 := by rfl
@[simp, grind =] theorem acousticMatrixQ2_apply_22 (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    acousticMatrixQ2 M ξ k 2 2 = M.μ_e * M.L_c ^ 2 * k ^ 2 *
      ((M.α₁ + M.α₂) * ξ 0 ^ 2 + (2 * M.α₁ + M.α₃) * ξ 1 ^ 2) + 4 * M.μ_c := by rfl

/-- `acousticMatrixQ2 M ξ k` is symmetric. -/
theorem isSymm_acousticMatrixQ2 (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    (acousticMatrixQ2 M ξ k).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Inertia-normalized antiplane acoustic dispersion matrix
`Q̃₂(ξ, k) = Î^{-1/2} Q₂(ξ, k) Î^{-1/2}`. -/
@[nolint defsWithUnderscore]
noncomputable def acousticMatrixTildeQ2 (M : CosseratMaterial) (ξ : Fin 3 → ℝ)
    (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  inertiaInvSqrtMatrix M * acousticMatrixQ2 M ξ k * inertiaInvSqrtMatrix M

theorem acousticMatrixTildeQ2_def (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    acousticMatrixTildeQ2 M ξ k =
      inertiaInvSqrtMatrix M * acousticMatrixQ2 M ξ k * inertiaInvSqrtMatrix M := by rfl

@[simp, grind =] theorem acousticMatrixTildeQ2_apply (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ)
    (i j : Fin 3) : acousticMatrixTildeQ2 M ξ k i j =
      inertiaInvSqrtMatrix M i i * acousticMatrixQ2 M ξ k i j * inertiaInvSqrtMatrix M j j := by
  rw [acousticMatrixTildeQ2_def, Matrix.mul_apply,
    Finset.sum_eq_single j (fun b _ hb ↦ by rw [inertiaInvSqrtMatrix_apply_of_ne M hb, mul_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
    Matrix.mul_apply,
    Finset.sum_eq_single i
      (fun a _ ha ↦ by rw [inertiaInvSqrtMatrix_apply_of_ne M ha.symm, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]

/-- `acousticMatrixTildeQ2 M ξ k` is symmetric. -/
theorem isSymm_acousticMatrixTildeQ2 (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    (acousticMatrixTildeQ2 M ξ k).IsSymm := by
  ext i j
  rw [transpose_apply, acousticMatrixTildeQ2_apply, acousticMatrixTildeQ2_apply,
    (isSymm_acousticMatrixQ2 M ξ k).apply j i]
  ring

end Papers.arxiv_2505_11103
