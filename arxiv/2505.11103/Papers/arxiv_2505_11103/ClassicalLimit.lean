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

public import PaperLib.Analysis.Matrix.ImpedanceMonotonicity
public import PaperLib.Analysis.Matrix.StrohPencil
public import PaperLib.Analysis.Matrix.SurfaceImpedance
public import Papers.arxiv_2505_11103.CosseratModel
public import Papers.arxiv_2505_11103.DecoupledSecularLimit
public import Papers.arxiv_2505_11103.LimitingSpeed
public import Papers.arxiv_2505_11103.PlaneWaves

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Elasticity Limit and Decoupled Microrotation Surface Waves

Formalizes Section 6 (lines 965–1199) of `arXiv:2505.11103v2` under standard
Lean axioms (re-exporting Subsection 6.2 results from `DecoupledImpedance` and
`DecoupledSecularLimit`): the decoupling of the Cosserat elastic energy and equations of motion
into the classical Lamé equations and the uncoupled microrotation equations when `μ_c = 0`, the
vanishing curvature and micro-inertia limits as `L_c → +∞` and `τ_c → 0`, Achenbach's
non-existence of classical SH surface waves on a homogeneous isotropic half-space, Proposition 6.1
(exact necessary and sufficient conditions for real decoupled plane waves),
the explicit decoupled limiting speed and `1 ⊕ 2` block factorization of the surface-impedance
matrix, the exact closed-form expressions for the macroscopic `(1,1)` block and `2 × 2`
microrotation impedance `decoupledMicroImpedanceN` via Fu–Mielke Riccati uniqueness, and the
`L_c → +∞` (`c → +∞`) asymptotic limit of the decoupled secular determinant.

## Main declarations

- **Subsection 6.1 — Energy & Lamé PDE decoupling (Eq. (6.4))**:
  `classicElasticEnergyDensity`, `classicStressTensor`, `microrotationCoupleStress`,
  `SatisfiesLamePDE`, `SatisfiesDecoupledMicrorotationPDE`,
  `elasticEnergyDensity_of_μ_c_eq_zero`,
  `satisfiesCosseratPDE_iff_lame_and_microrotation_of_μ_c_eq_zero`,
  `eq_zero_of_microEnergyDensity_bounded_atTop`, `tendsto_microInertia_coeff_zero`.
- **Subsection 6.1 — Achenbach classical SH non-existence (Eq. (6.11))**:
  `classicSHAnsatz`, `satisfiesLamePDE_classicSHAnsatz_iff`, `classicSHAnsatz_r_sq_eq`,
  `classicSHAnsatz_eq_zero_of_traction_free` (with `classicShearSpeed` from `DecoupledImpedance`).
- **Proposition 6.1**:
  `SatisfiesComplexLamePDE`, `SatisfiesComplexDecoupledMicrorotationPDE`, `decoupledPlaneWaveU`,
  `decoupledPlaneWaveTheta`, `AdmitsOnlyRealPositiveDecoupledPlaneWaves`,
  `prop_decoupled_real_plane_waves_iff` (with `CosseratMaterial.HasDecoupledWaveConditions` from
  `DecoupledImpedance`).
- **Subsection 6.2 (re-exported via `DecoupledSecularLimit`)**:
  `decoupledMicroSpeedC`, `decoupledLimitingSpeed`, `isLimitingSpeed_decoupledLimitingSpeed`,
  `decoupledMicroImpedanceN`, `surfaceImpedance_love_eq_blockDiag12_of_μ_c_eq_zero`,
  `surfaceImpedance_love_apply_00_of_μ_c_eq_zero`, `decoupledMicroImpedanceN_eq_closedForm`,
  `barnettLotheH_decoupledMicro_eq_diagonal`, `decoupledWitnessMaterial`,
  `re_det_surfaceImpedance_decoupledWitnessMaterial_neg`,
  `tendsto_re_det_decoupledMicroImpedanceN_atTop`.

## Source correspondence

- `Revised-Nou-Love_waves-CosseratMilkeMethod.tex` (`arXiv:2505.11103v2`):
  Section 6 (Eqs. (6.4), (6.6), (6.11), Proposition 6.1, Eqs. (6.18)–(6.24)).

## Formalization Notes

1. **Equation (6.19) (`arXiv:2505.11103v2`, Section 6, lines 1153–1155)**: For
   `0 ≤ v < classicShearSpeed M`, the `(1,1)` surface-impedance entry is the real positive scalar
   `(k ^ 2 / M.ρ) * √(M.μ_e * (M.μ_e - M.ρ * v ^ 2))` rather than the printed fraction
   `(2 i k^2 √μ_e √(ρ v^2 - μ_e)) / (ρ (2 μ_e - ρ v^2 + 2 π))`
   (refuted at `μ_e = 4, ρ = 1, k = 2, v = 1` in `counterexample_printed_notz_formula`).
2. **Displayed matrix (6.21) (`arXiv:2505.11103v2`, Section 6, lines 1163–1170)**: In entry
   `(1,2)` of `\boldsymbol{\mathcal{N}}`, the factor `2 α₁` is placed outside `(c^2 - √(...) - v^2)`
   instead of multiplying `c^2 - √(...)` alone (with wavenumber specialized to `k = 1`), making
   the printed matrix non-Hermitian (refuted at `c = 1, α₁ = 3, α₂ = 1, α₃ = 2, v = 3 / 2` in
   `not_isHermitian_printedMicroImpedance620`).
3. **Asymptotic limit `\lim_{c → ∞} f_c(v) = +∞` (`arXiv:2505.11103v2`, Section 6, lines
   1197–1198)**: Under Eq. (6.23) / Eq. (2.11) alone, `\lim_{c → ∞} \det \mathcal{N}(v)`
   need not be `+∞`: at `(α₁, α₂, α₃) = (-5, 6, 11)` and subsonic `v = 1 / 2` it tends to `-∞`
   (`tendsto_re_det_decoupledMicroImpedanceN_atBot_counterexample`), whereas it tends to `+∞`
   whenever `0 < α₁ * (2 * (α₁ + α₂) * (2 * α₁ + α₃) - (3 * α₁ + α₂ + α₃) * α₁)` (in particular
   under planar static or 3D energy positivity; `tendsto_re_det_decoupledMicroImpedanceN_atTop`).
-/

public section

namespace Papers.arxiv_2505_11103

open Filter Matrix MeasureTheory Topology
open TauCeti (crossProductMatrix_apply)
open scoped Matrix.Norms.Frobenius

/-! ### Section 6.1 (Eq. (6.4)): Energy & Lamé PDE Decoupling -/

/-- Classical isotropic linear elastic strain energy density
`W_classic(Du) = μ_e ‖dev₃ sym Du‖² + ((2 μ_e + 3 λ_e) / 6) (tr Du)²`. -/
@[nolint defsWithUnderscore]
noncomputable def classicElasticEnergyDensity (M : CosseratMaterial)
    (Du : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  M.μ_e * ‖Elasticity.deviatoric Du.infinitesimalStrain‖ ^ 2 +
    ((2 * M.μ_e + 3 * M.«λ_e») / 6) * Du.trace ^ 2

theorem classicElasticEnergyDensity_def (M : CosseratMaterial)
    (Du : Matrix (Fin 3) (Fin 3) ℝ) :
    classicElasticEnergyDensity M Du =
      M.μ_e * ‖Elasticity.deviatoric Du.infinitesimalStrain‖ ^ 2 +
        ((2 * M.μ_e + 3 * M.«λ_e») / 6) * Du.trace ^ 2 := by rfl

@[simp, grind =]
theorem classicElasticEnergyDensity_zero (M : CosseratMaterial) :
    classicElasticEnergyDensity M 0 = 0 := by
  simp [classicElasticEnergyDensity_def M]

/-- When `M.μ_c = 0`, the macroscopic Cosserat strain energy `W₁(Du - Anti(ϑ))` reduces to
`classicElasticEnergyDensity M Du`, independent of the microrotation `ϑ`. -/
theorem macroEnergyDensity_of_μ_c_eq_zero {M : CosseratMaterial} (hμc : M.μ_c = 0)
    (Du : Matrix (Fin 3) (Fin 3) ℝ) (ϑ : Fin 3 → ℝ) :
    macroEnergyDensity M (Du - TauCeti.crossProductMatrix ℝ ϑ) =
      classicElasticEnergyDensity M Du := by
  have hsym : (Du - TauCeti.crossProductMatrix ℝ ϑ).infinitesimalStrain =
      Du.infinitesimalStrain := by
    ext i j
    rw [crossProductMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [infinitesimalStrain_apply]
  have htr : (Du - TauCeti.crossProductMatrix ℝ ϑ).trace = Du.trace := by
    rw [trace_sub, crossProductMatrix_apply]
    simp [Matrix.trace, Fin.sum_univ_three]
  rw [macroEnergyDensity_def, classicElasticEnergyDensity_def, hsym, htr, hμc, zero_mul, add_zero]

/-- Exact decoupling of the total Cosserat elastic energy at `M.μ_c = 0` into classical
macro-displacement strain energy and microrotation curvature energy. -/
theorem elasticEnergyDensity_of_μ_c_eq_zero {M : CosseratMaterial} (hμc : M.μ_c = 0)
    (Du Dϑ : Matrix (Fin 3) (Fin 3) ℝ) (ϑ : Fin 3 → ℝ) :
    elasticEnergyDensity M (Du - TauCeti.crossProductMatrix ℝ ϑ) Dϑ =
      classicElasticEnergyDensity M Du + microEnergyDensity M Dϑ := by
  rw [elasticEnergyDensity_def, macroEnergyDensity_of_μ_c_eq_zero hμc]

/-- Classical symmetric Cauchy stress tensor
`σ_classic(Du) = 2 μ_e sym(Du) + λ_e tr(sym Du) 1`. -/
@[nolint defsWithUnderscore]
noncomputable def classicStressTensor (M : CosseratMaterial)
    (Du : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 * M.μ_e) • Du.infinitesimalStrain +
    (M.«λ_e» * Du.infinitesimalStrain.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem classicStressTensor_def (M : CosseratMaterial) (Du : Matrix (Fin 3) (Fin 3) ℝ) :
    classicStressTensor M Du =
      (2 * M.μ_e) • Du.infinitesimalStrain +
        (M.«λ_e» * Du.infinitesimalStrain.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

@[simp, grind =]
theorem classicStressTensor_apply (M : CosseratMaterial) (Du : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    classicStressTensor M Du i j =
      M.μ_e * (Du i j + Du j i) + M.«λ_e» * Du.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp only [classicStressTensor_def M, Matrix.add_apply, Matrix.smul_apply,
    infinitesimalStrain_apply, trace_infinitesimalStrain, smul_eq_mul]
  ring

theorem isSymm_classicStressTensor (M : CosseratMaterial) (Du : Matrix (Fin 3) (Fin 3) ℝ) :
    (classicStressTensor M Du).IsSymm := by
  rw [classicStressTensor_def M]
  exact ((isSymm_infinitesimalStrain Du).smul _).add ((isSymm_one (n := Fin 3) (α := ℝ)).smul _)

/-- When `M.μ_c = 0`, the Cosserat force stress `forceStress M (Du - Anti(ϑ))` coincides with
`classicStressTensor M Du`. -/
theorem forceStress_of_μ_c_eq_zero {M : CosseratMaterial} (hμc : M.μ_c = 0)
    (Du : Matrix (Fin 3) (Fin 3) ℝ) (ϑ : Fin 3 → ℝ) :
    forceStress M (Du - TauCeti.crossProductMatrix ℝ ϑ) = classicStressTensor M Du := by
  ext i j
  rw [crossProductMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [forceStress_apply, classicStressTensor_apply, hμc] <;> ring

/-- Couple stress tensor `m_microrotation(Dϑ)` of the microrotation gradient `Dϑ`. -/
@[nolint defsWithUnderscore]
noncomputable def microrotationCoupleStress (M : CosseratMaterial)
    (Dϑ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  coupleStress M Dϑ

theorem microrotationCoupleStress_def (M : CosseratMaterial)
    (Dϑ : Matrix (Fin 3) (Fin 3) ℝ) :
    microrotationCoupleStress M Dϑ = coupleStress M Dϑ := by rfl

@[simp, grind =]
theorem microrotationCoupleStress_apply (M : CosseratMaterial)
    (Dϑ : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    microrotationCoupleStress M Dϑ i j = coupleStress M Dϑ i j := by rfl

/-- Classical 3D isotropic Lamé equations of motion `ρ u_{tt} = μ_e Δu + (μ_e + λ_e) ∇(div u)`
on `Ω ⊆ ℝ³`. -/
@[nolint defsWithUnderscore]
def SatisfiesLamePDE (M : CosseratMaterial)
    (u : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (Ω : Set (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
    M.ρ * deriv (deriv (fun τ ↦ u x τ i)) t =
      M.μ_e * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y t i)) x) +
        (M.μ_e + M.«λ_e») * (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ u y t l)) x)

theorem satisfiesLamePDE_def (M : CosseratMaterial)
    (u : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (Ω : Set (Fin 3 → ℝ)) :
    SatisfiesLamePDE M u Ω = ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
      M.ρ * deriv (deriv (fun τ ↦ u x τ i)) t =
        M.μ_e * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y t i)) x) +
          (M.μ_e + M.«λ_e») *
            (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ u y t l)) x) := by rfl

@[simp, grind =]
theorem satisfiesLamePDE_iff (M : CosseratMaterial)
    (u : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (Ω : Set (Fin 3 → ℝ)) :
    SatisfiesLamePDE M u Ω ↔ ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
      M.ρ * deriv (deriv (fun τ ↦ u x τ i)) t =
        M.μ_e * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y t i)) x) +
          (M.μ_e + M.«λ_e») *
            (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ u y t l)) x) := by rfl

/-- Decoupled 3D isotropic microrotation equations of motion (Eq. (6.4)) on `Ω ⊆ ℝ³`. -/
@[nolint defsWithUnderscore]
def SatisfiesDecoupledMicrorotationPDE (M : CosseratMaterial)
    (ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (Ω : Set (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
    M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ x τ i)) t =
      M.μ_e * M.L_c ^ 2 *
        ((M.α₁ + M.α₂) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ ϑ y t i)) x) +
          (M.α₁ - M.α₂ + M.α₃) *
            (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ ϑ y t l)) x))

theorem satisfiesDecoupledMicrorotationPDE_def (M : CosseratMaterial)
    (ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (Ω : Set (Fin 3 → ℝ)) :
    SatisfiesDecoupledMicrorotationPDE M ϑ Ω = ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ x τ i)) t =
        M.μ_e * M.L_c ^ 2 *
          ((M.α₁ + M.α₂) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ ϑ y t i)) x) +
            (M.α₁ - M.α₂ + M.α₃) *
              (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ ϑ y t l)) x)) := by rfl

@[simp, grind =]
theorem satisfiesDecoupledMicrorotationPDE_iff (M : CosseratMaterial)
    (ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (Ω : Set (Fin 3 → ℝ)) :
    SatisfiesDecoupledMicrorotationPDE M ϑ Ω ↔ ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ x τ i)) t =
        M.μ_e * M.L_c ^ 2 *
          ((M.α₁ + M.α₂) * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ ϑ y t i)) x) +
            (M.α₁ - M.α₂ + M.α₃) *
              (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ ϑ y t l)) x)) := by rfl

/-- Divergence of the classical Cauchy stress `Div(σ_classic(Du))` for `C²` displacement `u`. -/
theorem tensorDiv_classicStressTensor (M : CosseratMaterial)
    {u : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hu : ContDiffAt ℝ 2 u x) (i : Fin 3) :
    tensorDiv (fun y ↦ classicStressTensor M (spatialGrad u y)) x i =
      M.μ_e * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y i)) x) +
        (M.μ_e + M.«λ_e») * (∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ u y l)) x) := by
  let M₀ : CosseratMaterial := { M with μ_c := 0 }
  have hfun : (fun y ↦ classicStressTensor M (spatialGrad u y)) =
      fun y ↦ forceStress M₀ (cosseratStrain u (fun _ ↦ 0) y) := by
    funext y
    rw [cosseratStrain_def, forceStress_of_μ_c_eq_zero (M := M₀) rfl]
    ext p q; simp [M₀, classicStressTensor_apply]
  rw [hfun, tensorDiv_forceStress_cosseratStrain M₀ hu (differentiableAt_const 0) i]
  simp [M₀]

/-- When `M.μ_c = 0`, the coupled Cosserat PDE system `SatisfiesCosseratPDE M u ϑ Ω` decouples
into `SatisfiesLamePDE M u Ω` and `SatisfiesDecoupledMicrorotationPDE M ϑ Ω`. -/
theorem satisfiesCosseratPDE_iff_lame_and_microrotation_of_μ_c_eq_zero
    {M : CosseratMaterial} (hμc : M.μ_c = 0)
    (u ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (Ω : Set (Fin 3 → ℝ)) :
    SatisfiesCosseratPDE M u ϑ Ω ↔
      SatisfiesLamePDE M u Ω ∧ SatisfiesDecoupledMicrorotationPDE M ϑ Ω := by
  rw [satisfiesCosseratPDE_iff, satisfiesLamePDE_iff, satisfiesDecoupledMicrorotationPDE_iff]
  simp only [hμc, add_zero, sub_zero, mul_zero, zero_mul]
  exact ⟨fun h ↦ ⟨fun x hx t i ↦ (h x hx t i).1, fun x hx t i ↦ (h x hx t i).2⟩,
    fun ⟨hu, hϑ⟩ x hx t i ↦ ⟨hu x hx t i, hϑ x hx t i⟩⟩

/-- **Large internal length limit (`L_c → +∞`)**: under positive curvature moduli
(`0 < M.μ_e`, `0 < M.α₁`, `0 < M.α₂`, `0 < 2 * M.α₁ + 3 * M.α₃`), uniform boundedness of
`microEnergyDensity { M with L_c := L_c } Dϑ` for all `L_c > 0` forces `Dϑ = 0`. -/
theorem eq_zero_of_microEnergyDensity_bounded_atTop {M : CosseratMaterial}
    (hμe : 0 < M.μ_e) (hα₁ : 0 < M.α₁) (hα₂ : 0 < M.α₂) (hα₃ : 0 < 2 * M.α₁ + 3 * M.α₃)
    {Dϑ : Matrix (Fin 3) (Fin 3) ℝ}
    (hbdd : ∃ C : ℝ, ∀ L_c : ℝ, 0 < L_c → microEnergyDensity { M with L_c := L_c } Dϑ ≤ C) :
    Dϑ = 0 := by
  rcases hbdd with ⟨C, hC⟩
  by_contra hne
  set q : ℝ := M.α₁ * ‖Elasticity.deviatoric Dϑ.infinitesimalStrain‖ ^ 2 +
    M.α₂ * ‖Dϑ.infinitesimalRotation‖ ^ 2 +
    ((2 * M.α₁ + 3 * M.α₃) / 6) * Dϑ.trace ^ 2
  have hpos_frob : 0 < ‖Dϑ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [frobenius_norm_sq_cartan_decomp] at hpos_frob
  have hd_nn := sq_nonneg ‖Elasticity.deviatoric Dϑ.infinitesimalStrain‖
  have hr_nn := sq_nonneg ‖Dϑ.infinitesimalRotation‖
  have ht_nn := sq_nonneg Dϑ.trace
  have hq_pos : 0 < q := by
    dsimp [q]; by_contra! hle
    have : ‖Elasticity.deviatoric Dϑ.infinitesimalStrain‖ ^ 2 = 0 := by nlinarith
    have : ‖Dϑ.infinitesimalRotation‖ ^ 2 = 0 := by nlinarith
    have : Dϑ.trace ^ 2 = 0 := by nlinarith
    linarith
  have hμq_pos : 0 < M.μ_e * q := mul_pos hμe hq_pos
  let L₀ : ℝ := max 1 (Real.sqrt ((|C| + 1) / (M.μ_e * q)))
  have hL₀_pos : 0 < L₀ := lt_max_of_lt_left zero_lt_one
  have hL₀_ge : Real.sqrt ((|C| + 1) / (M.μ_e * q)) ≤ L₀ := le_max_right _ _
  have hL₀_sq : (|C| + 1) / (M.μ_e * q) ≤ L₀ ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hL₀_ge 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hlow : |C| + 1 ≤ M.μ_e * L₀ ^ 2 * q := by
    have hmul := mul_le_mul_of_nonneg_left hL₀_sq hμq_pos.le
    calc |C| + 1 = (M.μ_e * q) * ((|C| + 1) / (M.μ_e * q)) :=
          (mul_div_cancel₀ _ hμq_pos.ne').symm
      _ ≤ (M.μ_e * q) * L₀ ^ 2 := hmul
      _ = M.μ_e * L₀ ^ 2 * q := by ring
  have hup : M.μ_e * L₀ ^ 2 * q ≤ C := by
    simpa only [microEnergyDensity_def] using hC L₀ hL₀_pos
  linarith [le_abs_self C]

/-- **Vanishing internal time-scale limit (`τ_c → 0`)**: the microrotation inertia coefficient
`ρ j μ_e τ_c²` tends to `0` as `τ_c → 0`. -/
theorem tendsto_microInertia_coeff_zero (M : CosseratMaterial) :
    Tendsto (fun τ_c : ℝ ↦ M.ρ * M.j * M.μ_e * τ_c ^ 2) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (fun τ_c : ℝ ↦ M.ρ * M.j * M.μ_e * τ_c ^ 2) := by fun_prop
  simpa using hcont.tendsto 0

/-! ### Section 6.1 (Eq. (6.11)): Achenbach Classical Isotropic Half-Space SH Non-Existence -/

/-- Classical antiplane SH surface-wave ansatz (Eq. (6.11)):
`u(x, t) = (0, 0, Re(d₃ exp(i r k x₂) exp(i k (x₁ - v t))))ᵀ`. -/
@[nolint defsWithUnderscore]
noncomputable def classicSHAnsatz (d₃ r : ℂ) (k v : ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![0, 0,
    (d₃ * Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ)))).re]

theorem classicSHAnsatz_def (d₃ r : ℂ) (k v : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    classicSHAnsatz d₃ r k v x t =
      ![0, 0,
        (d₃ * Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ)))).re] := by rfl

@[simp, grind =]
theorem classicSHAnsatz_apply_zero (d₃ r : ℂ) (k v : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    classicSHAnsatz d₃ r k v x t 0 = 0 := by rfl

@[simp, grind =]
theorem classicSHAnsatz_apply_one (d₃ r : ℂ) (k v : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    classicSHAnsatz d₃ r k v x t 1 = 0 := by rfl

@[simp, grind =]
theorem classicSHAnsatz_apply_two (d₃ r : ℂ) (k v : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    classicSHAnsatz d₃ r k v x t 2 =
      (d₃ * Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ)))).re := by rfl

private lemma eq_zero_of_re_mul_exp_phase_eq_zero {w : ℂ} {k v t : ℝ} (hk : k ≠ 0)
    (h : ∀ x₀ : ℝ,
      (w * Complex.exp (Complex.I * (k : ℂ) * ((x₀ : ℂ) - (v : ℂ) * (t : ℂ)))).re = 0) :
    w = 0 := by
  have hre : w.re = 0 := by simpa [sub_self] using h (v * t)
  have him : w.im = 0 := by
    have h1 := h (v * t - Real.pi / (2 * k))
    have harg : Complex.I * (k : ℂ) * (((v * t - Real.pi / (2 * k) : ℝ) : ℂ) -
        (v : ℂ) * (t : ℂ)) = -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
      push_cast; field_simp [hkC]; ring
    rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
    simpa [Complex.mul_re] using h1
  exact Complex.ext hre him

private lemma hasDerivAt_re_cexp_linear (a b c : ℂ) (s : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ (a * Complex.exp (b * (ξ : ℂ) + c)).re)
      ((a * b * Complex.exp (b * (s : ℂ) + c)).re) s := by
  have harg : HasDerivAt (fun ξ : ℝ ↦ b * (ξ : ℂ) + c) b s := by
    simpa [mul_one] using ((hasDerivAt_id' s).ofReal_comp.const_mul b).add_const c
  have hexp := (harg.cexp).const_mul a
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hexp
  dsimp [Function.comp_def] at hre
  convert hre using 1
  congr 1; ring

private lemma deriv_re_cexp_linear (a b c : ℂ) (s : ℝ) :
    deriv (fun ξ : ℝ ↦ (a * Complex.exp (b * (ξ : ℂ) + c)).re) s =
      (a * b * Complex.exp (b * (s : ℂ) + c)).re :=
  (hasDerivAt_re_cexp_linear a b c s).deriv

private lemma deriv2_re_cexp_linear (a b c : ℂ) (s : ℝ) :
    deriv (deriv (fun ξ : ℝ ↦ (a * Complex.exp (b * (ξ : ℂ) + c)).re)) s =
      (a * b ^ 2 * Complex.exp (b * (s : ℂ) + c)).re := by
  rw [funext fun ξ ↦ deriv_re_cexp_linear a b c ξ, deriv_re_cexp_linear]; congr 1; ring

private lemma partialDeriv_classicSHAnsatz_two_zero (d₃ r : ℂ) (k v : ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    partialDeriv 0 (fun y ↦ classicSHAnsatz d₃ r k v y t 2) x =
      (Complex.I * (k : ℂ) * d₃ * Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ)))).re := by
  rw [partialDeriv_def]
  have hfun : (fun s : ℝ ↦ classicSHAnsatz d₃ r k v (Function.update x 0 s) t 2) =
      fun s : ℝ ↦ ((d₃ * Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ))) *
        Complex.exp ((Complex.I * (k : ℂ)) * (s : ℂ) +
          (-Complex.I * (k : ℂ) * (v : ℂ) * (t : ℂ)))).re := by
    ext s; simp only [classicSHAnsatz_apply_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    congr 1; rw [mul_sub]; ring_nf
  rw [hfun, deriv_re_cexp_linear]; congr 1; rw [mul_sub]; ring_nf

private lemma partialDeriv_classicSHAnsatz_two_one (d₃ r : ℂ) (k v : ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    partialDeriv 1 (fun y ↦ classicSHAnsatz d₃ r k v y t 2) x =
      (Complex.I * r * (k : ℂ) * d₃ * Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ)))).re := by
  rw [partialDeriv_def]
  have hfun : (fun s : ℝ ↦ classicSHAnsatz d₃ r k v (Function.update x 1 s) t 2) =
      fun s : ℝ ↦ ((d₃ * Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ)))) *
        Complex.exp ((Complex.I * r * (k : ℂ)) * (s : ℂ) + 0)).re := by
    ext s; simp only [classicSHAnsatz_apply_two, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), add_zero]
    congr 1; ring
  rw [hfun, deriv_re_cexp_linear]; congr 1; simp only [add_zero]; ring

private lemma partialDeriv_classicSHAnsatz_two_two (d₃ r : ℂ) (k v : ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    partialDeriv 2 (fun y ↦ classicSHAnsatz d₃ r k v y t 2) x = 0 := by
  rw [partialDeriv_def, show (fun s : ℝ ↦ classicSHAnsatz d₃ r k v (Function.update x 2 s) t 2) =
    fun _ ↦ classicSHAnsatz d₃ r k v x t 2 from
      funext fun _ ↦ by simp [classicSHAnsatz_apply_two],
    deriv_const]

/-- Dispersion equivalence for the classical SH ansatz (Eqs. (6.11)–(6.12)): on the half-space
`{x | 0 ≤ x 1}` with `k ≠ 0`, `classicSHAnsatz d₃ r k v` satisfies `SatisfiesLamePDE M` if and
only if either `d₃ = 0` or `μ_e (1 + r²) = ρ v²`. -/
theorem satisfiesLamePDE_classicSHAnsatz_iff (M : CosseratMaterial) {d₃ r : ℂ} {k v : ℝ}
    (hk : k ≠ 0) :
    SatisfiesLamePDE M (classicSHAnsatz d₃ r k v) {x : Fin 3 → ℝ | 0 ≤ x 1} ↔
      d₃ = 0 ∨ (M.μ_e : ℂ) * (1 + r ^ 2) = (M.ρ : ℂ) * (v : ℂ) ^ 2 := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hpd_zero : ∀ (j l : Fin 3), j ≠ 2 → ∀ y t,
      partialDeriv l (fun z ↦ classicSHAnsatz d₃ r k v z t j) y = 0 := by
    intro j l hj y t; rw [partialDeriv_def]; fin_cases j <;> simp at hj ⊢
  have hpd2_00 : ∀ x t,
      partialDeriv 0 (partialDeriv 0 (fun y ↦ classicSHAnsatz d₃ r k v y t 2)) x =
        (-(k : ℂ) ^ 2 * d₃ * Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ)))).re := by
    intro x t
    rw [show partialDeriv 0 (fun y ↦ classicSHAnsatz d₃ r k v y t 2) =
      fun y ↦ classicSHAnsatz (Complex.I * (k : ℂ) * d₃) r k v y t 2 from
        funext fun y ↦ partialDeriv_classicSHAnsatz_two_zero d₃ r k v y t,
      partialDeriv_classicSHAnsatz_two_zero]; congr 1
    linear_combination (k : ℂ) ^ 2 * d₃ *
      Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ))) * Complex.I_sq
  have hpd2_11 : ∀ x t,
      partialDeriv 1 (partialDeriv 1 (fun y ↦ classicSHAnsatz d₃ r k v y t 2)) x =
        (-(k : ℂ) ^ 2 * r ^ 2 * d₃ * Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ)))).re := by
    intro x t
    rw [show partialDeriv 1 (fun y ↦ classicSHAnsatz d₃ r k v y t 2) =
      fun y ↦ classicSHAnsatz (Complex.I * r * (k : ℂ) * d₃) r k v y t 2 from
        funext fun y ↦ partialDeriv_classicSHAnsatz_two_one d₃ r k v y t,
      partialDeriv_classicSHAnsatz_two_one]; congr 1
    linear_combination (k : ℂ) ^ 2 * r ^ 2 * d₃ *
      Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ))) * Complex.I_sq
  have hpd2_from_two : ∀ (l : Fin 3) x t,
      partialDeriv l (partialDeriv 2 (fun y ↦ classicSHAnsatz d₃ r k v y t 2)) x = 0 := by
    intro l x t
    rw [show partialDeriv 2 (fun y ↦ classicSHAnsatz d₃ r k v y t 2) = fun _ ↦ 0 from
      funext fun y ↦ partialDeriv_classicSHAnsatz_two_two d₃ r k v y t,
      partialDeriv_def, deriv_const]
  have hpd2_2l : ∀ (i : Fin 3) x t,
      partialDeriv 2 (partialDeriv i (fun y ↦ classicSHAnsatz d₃ r k v y t 2)) x = 0 := by
    intro i x t; fin_cases i <;> dsimp
    · rw [show partialDeriv 0 (fun y ↦ classicSHAnsatz d₃ r k v y t 2) =
        fun y ↦ classicSHAnsatz (Complex.I * (k : ℂ) * d₃) r k v y t 2 from
          funext fun y ↦ partialDeriv_classicSHAnsatz_two_zero d₃ r k v y t,
        partialDeriv_classicSHAnsatz_two_two]
    · rw [show partialDeriv 1 (fun y ↦ classicSHAnsatz d₃ r k v y t 2) =
        fun y ↦ classicSHAnsatz (Complex.I * r * (k : ℂ) * d₃) r k v y t 2 from
          funext fun y ↦ partialDeriv_classicSHAnsatz_two_one d₃ r k v y t,
        partialDeriv_classicSHAnsatz_two_two]
    · exact hpd2_from_two 2 x t
  have hdiv : ∀ (i : Fin 3) x t,
      ∑ l : Fin 3, partialDeriv l (partialDeriv i (fun y ↦ classicSHAnsatz d₃ r k v y t l)) x =
        0 := by
    intro i x t; simp only [Fin.sum_univ_three, Fin.isValue]
    have hz : ∀ (j : Fin 3), j ≠ 2 →
        partialDeriv j (partialDeriv i (fun y ↦ classicSHAnsatz d₃ r k v y t j)) x = 0 :=
      fun j hj ↦ by rw [funext fun y ↦ hpd_zero j i hj y t, partialDeriv_def, deriv_const]
    rw [hz 0 (by decide), hz 1 (by decide), hpd2_2l i x t]; ring
  have hdt2 : ∀ x t,
      deriv (deriv (fun τ ↦ classicSHAnsatz d₃ r k v x τ 2)) t =
        (-(k : ℂ) ^ 2 * (v : ℂ) ^ 2 * d₃ * Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ)))).re := by
    intro x t
    have hfun : (fun τ : ℝ ↦ classicSHAnsatz d₃ r k v x τ 2) =
        fun τ : ℝ ↦ ((d₃ * Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ))) *
          Complex.exp ((-Complex.I * (k : ℂ) * (v : ℂ)) * (τ : ℂ) +
            Complex.I * (k : ℂ) * (x 0 : ℂ))).re := by
      ext τ; simp only [classicSHAnsatz_apply_two]; congr 1; rw [mul_sub]; ring_nf
    rw [hfun, deriv2_re_cexp_linear]; congr 1
    rw [show -Complex.I * (k : ℂ) * (v : ℂ) * (t : ℂ) + Complex.I * (k : ℂ) * (x 0 : ℂ) =
      Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ)) by ring]
    linear_combination (k : ℂ) ^ 2 * (v : ℂ) ^ 2 * d₃ *
      Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ))) * Complex.I_sq
  rw [satisfiesLamePDE_iff]
  constructor
  · intro hpde
    have hrow : ∀ x₀ : ℝ,
        ((((M.μ_e : ℂ) * (1 + r ^ 2) - (M.ρ : ℂ) * (v : ℂ) ^ 2) * (k : ℂ) ^ 2 * d₃) *
          Complex.exp (Complex.I * (k : ℂ) * ((x₀ : ℂ) - (v : ℂ) * (0 : ℂ)))).re = 0 := by
      intro x₀
      have h2 := hpde ![x₀, 0, 0] (by simp) 0 2
      rw [hdiv 2, mul_zero, add_zero, Fin.sum_univ_three, hdt2, hpd2_00, hpd2_11, hpd2_2l,
        add_zero] at h2
      simp only [Fin.isValue, cons_val_zero, cons_val_one, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one] at h2 ⊢
      set E₀ := Complex.exp (Complex.I * (k : ℂ) * ((x₀ : ℂ) - 0))
      have hsub : ((M.μ_e : ℂ) * (1 + r ^ 2) - (M.ρ : ℂ) * (v : ℂ) ^ 2) * (k : ℂ) ^ 2 * d₃ * E₀ =
          (M.ρ : ℂ) * (-(k : ℂ) ^ 2 * (v : ℂ) ^ 2 * d₃ * E₀) -
            (M.μ_e : ℂ) * (-(k : ℂ) ^ 2 * d₃ * E₀ + -(k : ℂ) ^ 2 * r ^ 2 * d₃ * E₀) := by ring
      rw [hsub, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re]
      linarith
    rcases mul_eq_zero.mp (eq_zero_of_re_mul_exp_phase_eq_zero hk hrow) with hkd | hd₃
    · exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp hkd).resolve_right (pow_ne_zero 2 hkC)))
    · exact Or.inl hd₃
  · intro hdisp x _ t i
    rw [hdiv i, mul_zero, add_zero]
    fin_cases i <;> dsimp
    · have hlap0 : ∑ l : Fin 3,
          partialDeriv l (partialDeriv l (fun y ↦ classicSHAnsatz d₃ r k v y t 0)) x = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [funext fun y ↦ hpd_zero 0 l (by decide) y t, partialDeriv_def, deriv_const]
      rw [hlap0]; simp
    · have hlap1 : ∑ l : Fin 3,
          partialDeriv l (partialDeriv l (fun y ↦ classicSHAnsatz d₃ r k v y t 1)) x = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [funext fun y ↦ hpd_zero 1 l (by decide) y t, partialDeriv_def, deriv_const]
      rw [hlap1]; simp
    · rw [Fin.sum_univ_three, hdt2, hpd2_00, hpd2_11, hpd2_2l 2 x t, add_zero]
      rcases hdisp with rfl | hrel
      · simp
      · set E₁ := Complex.exp (Complex.I * r * (k : ℂ) * (x 1 : ℂ))
        set E₂ := Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) - (v : ℂ) * (t : ℂ)))
        have hc : (M.ρ : ℂ) * (-(k : ℂ) ^ 2 * (v : ℂ) ^ 2 * d₃ * E₁ * E₂) =
            (M.μ_e : ℂ) *
              (-(k : ℂ) ^ 2 * d₃ * E₁ * E₂ + -(k : ℂ) ^ 2 * r ^ 2 * d₃ * E₁ * E₂) := by
          linear_combination (k : ℂ) ^ 2 * d₃ * E₁ * E₂ * hrel
        simpa only [Complex.re_ofReal_mul, Complex.add_re] using congrArg Complex.re hc

/-- For a nontrivial SH mode (`d₃ ≠ 0`, `k ≠ 0`, `0 < M.μ_e`, `0 < M.ρ`), `SatisfiesLamePDE`
implies Achenbach's relation `r² = (v / classicShearSpeed M)² - 1`. -/
theorem classicSHAnsatz_r_sq_eq {M : CosseratMaterial} {d₃ r : ℂ} {k v : ℝ}
    (hμ : 0 < M.μ_e) (hρ : 0 < M.ρ) (hk : k ≠ 0) (hd₃ : d₃ ≠ 0)
    (hpde : SatisfiesLamePDE M (classicSHAnsatz d₃ r k v) {x : Fin 3 → ℝ | 0 ≤ x 1}) :
    r ^ 2 = ((v / classicShearSpeed M : ℝ) : ℂ) ^ 2 - 1 := by
  have hrel := ((satisfiesLamePDE_classicSHAnsatz_iff M hk).mp hpde).resolve_left hd₃
  have hμC : (M.μ_e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hρC : (M.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hcT : ((classicShearSpeed M : ℝ) : ℂ) ^ 2 = (M.μ_e : ℂ) / (M.ρ : ℂ) := by
    norm_cast; exact classicShearSpeed_sq hμ.le hρ.le
  push_cast; rw [div_pow, hcT]; field_simp [hμC, hρC]; linear_combination hrel

/-- **Achenbach classical SH surface-wave non-existence (lines 1100–1104)**: any classical SH mode
`classicSHAnsatz d₃ r k v` with `0 < r.im` (depth attenuation as `x₂ → +∞`), `k ≠ 0`, and
`0 < M.μ_e` satisfying the traction-free boundary condition `σ_classic(Du) · n = 0` on `x₂ = 0`
(`n = (0, -1, 0)ᵀ`) has `d₃ = 0` and vanishes identically. -/
theorem classicSHAnsatz_eq_zero_of_traction_free {M : CosseratMaterial} {d₃ r : ℂ} {k v : ℝ}
    (hμ : 0 < M.μ_e) (hk : k ≠ 0) (hr : 0 < r.im)
    (hbc : ∀ x : Fin 3 → ℝ, x 1 = 0 → ∀ t : ℝ,
      classicStressTensor M
        (spatialGrad (fun y ↦ classicSHAnsatz d₃ r k v y t) x) *ᵥ ![0, -1, 0] = 0) :
    d₃ = 0 ∧ classicSHAnsatz d₃ r k v = 0 := by
  have hr_ne : r ≠ 0 := fun h0 ↦ by simp [h0] at hr
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hphase : ∀ x₀ : ℝ,
      ((Complex.I * r * (k : ℂ) * d₃) *
        Complex.exp (Complex.I * (k : ℂ) * ((x₀ : ℂ) - (v : ℂ) * (0 : ℂ)))).re = 0 := by
    intro x₀
    have htrac := congrFun (hbc ![x₀, 0, 0] rfl 0) 2
    have hgrad12 : spatialGrad (fun y ↦ classicSHAnsatz d₃ r k v y 0) ![x₀, 0, 0] 1 2 = 0 := by
      rw [spatialGrad_apply]; simp
    have hgrad21 : spatialGrad (fun y ↦ classicSHAnsatz d₃ r k v y 0) ![x₀, 0, 0] 2 1 =
        ((Complex.I * r * (k : ℂ) * d₃) *
          Complex.exp (Complex.I * (k : ℂ) * ((x₀ : ℂ) - (v : ℂ) * (0 : ℂ)))).re := by
      rw [spatialGrad_apply_eq_partialDeriv, partialDeriv_classicSHAnsatz_two_one]
      simp [mul_assoc]
    have hv2 : (![0, -1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, cons_val_zero,
      cons_val_one, hv2, mul_zero, zero_add, add_zero, Pi.zero_apply, classicStressTensor_apply,
      Matrix.one_apply, Fin.reduceEq, ↓reduceIte, hgrad21, hgrad12] at htrac
    have h0 : M.μ_e *
        ((Complex.I * r * (k : ℂ) * d₃) *
          Complex.exp (Complex.I * (k : ℂ) * ((x₀ : ℂ) - (v : ℂ) * (0 : ℂ)))).re = 0 := by
      simpa using htrac
    exact (mul_eq_zero.mp h0).resolve_left hμ.ne'
  have hd₃ : d₃ = 0 := by
    have hprod := eq_zero_of_re_mul_exp_phase_eq_zero hk hphase
    exact (mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hr_ne) hkC)
  exact ⟨hd₃, by ext x t i; fin_cases i <;> simp [hd₃]⟩

/-! ### Proposition 6.1: Decoupled Real Plane Waves -/

/-- Complexified 3D Lamé equations of motion (Eq. (6.4)) on `Ω ⊆ ℝ³`. -/
@[nolint defsWithUnderscore]
def SatisfiesComplexLamePDE (M : CosseratMaterial)
    (u : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℂ)) (Ω : Set (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
    (M.ρ : ℂ) * deriv (deriv (fun τ : ℝ ↦ u x τ i)) t =
      (M.μ_e : ℂ) *
          (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex l (fun y ↦ u y t i)) x) +
        ((M.μ_e + M.«λ_e» : ℝ) : ℂ) *
          (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex i (fun y ↦ u y t l)) x)

theorem satisfiesComplexLamePDE_def (M : CosseratMaterial)
    (u : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℂ)) (Ω : Set (Fin 3 → ℝ)) :
    SatisfiesComplexLamePDE M u Ω = ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
      (M.ρ : ℂ) * deriv (deriv (fun τ : ℝ ↦ u x τ i)) t =
        (M.μ_e : ℂ) *
            (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex l (fun y ↦ u y t i)) x) +
          ((M.μ_e + M.«λ_e» : ℝ) : ℂ) *
            (∑ l : Fin 3,
              partialDerivComplex l (partialDerivComplex i (fun y ↦ u y t l)) x) := by rfl

@[simp, grind =]
theorem satisfiesComplexLamePDE_iff (M : CosseratMaterial)
    (u : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℂ)) (Ω : Set (Fin 3 → ℝ)) :
    SatisfiesComplexLamePDE M u Ω ↔ ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
      (M.ρ : ℂ) * deriv (deriv (fun τ : ℝ ↦ u x τ i)) t =
        (M.μ_e : ℂ) *
            (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex l (fun y ↦ u y t i)) x) +
          ((M.μ_e + M.«λ_e» : ℝ) : ℂ) *
            (∑ l : Fin 3,
              partialDerivComplex l (partialDerivComplex i (fun y ↦ u y t l)) x) := by rfl

/-- Complexified 3D decoupled microrotation equations of motion (Eq. (6.4)) on `Ω ⊆ ℝ³`. -/
@[nolint defsWithUnderscore]
def SatisfiesComplexDecoupledMicrorotationPDE (M : CosseratMaterial)
    (ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℂ)) (Ω : Set (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
    ((M.ρ * M.j * M.μ_e * M.τ_c ^ 2 : ℝ) : ℂ) * deriv (deriv (fun τ : ℝ ↦ ϑ x τ i)) t =
      ((M.μ_e * M.L_c ^ 2 : ℝ) : ℂ) *
        (((M.α₁ + M.α₂ : ℝ) : ℂ) *
            (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex l (fun y ↦ ϑ y t i)) x) +
          ((M.α₁ - M.α₂ + M.α₃ : ℝ) : ℂ) *
            (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex i (fun y ↦ ϑ y t l)) x))

theorem satisfiesComplexDecoupledMicrorotationPDE_def (M : CosseratMaterial)
    (ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℂ)) (Ω : Set (Fin 3 → ℝ)) :
    SatisfiesComplexDecoupledMicrorotationPDE M ϑ Ω = ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
      ((M.ρ * M.j * M.μ_e * M.τ_c ^ 2 : ℝ) : ℂ) * deriv (deriv (fun τ : ℝ ↦ ϑ x τ i)) t =
        ((M.μ_e * M.L_c ^ 2 : ℝ) : ℂ) *
          (((M.α₁ + M.α₂ : ℝ) : ℂ) *
              (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex l (fun y ↦ ϑ y t i)) x) +
            ((M.α₁ - M.α₂ + M.α₃ : ℝ) : ℂ) *
              (∑ l : Fin 3,
                partialDerivComplex l (partialDerivComplex i (fun y ↦ ϑ y t l)) x)) := by rfl

@[simp, grind =]
theorem satisfiesComplexDecoupledMicrorotationPDE_iff (M : CosseratMaterial)
    (ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℂ)) (Ω : Set (Fin 3 → ℝ)) :
    SatisfiesComplexDecoupledMicrorotationPDE M ϑ Ω ↔ ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
      ((M.ρ * M.j * M.μ_e * M.τ_c ^ 2 : ℝ) : ℂ) * deriv (deriv (fun τ : ℝ ↦ ϑ x τ i)) t =
        ((M.μ_e * M.L_c ^ 2 : ℝ) : ℂ) *
          (((M.α₁ + M.α₂ : ℝ) : ℂ) *
              (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex l (fun y ↦ ϑ y t i)) x) +
            ((M.α₁ - M.α₂ + M.α₃ : ℝ) : ℂ) *
              (∑ l : Fin 3,
                partialDerivComplex l (partialDerivComplex i (fun y ↦ ϑ y t l)) x)) := by rfl

/-- Complex antiplane displacement plane-wave ansatz
`u(x, t) = (0, 0, w₀)ᵀ exp(i (k ⟨ξ, x⟩ - ω t))` from Eq. (2.7). -/
@[nolint defsWithUnderscore]
noncomputable def decoupledPlaneWaveU (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℂ :=
  ![0, 0, w 0 * Complex.exp (Complex.I *
    ((k : ℂ) * (∑ l : Fin 3, (ξ l : ℂ) * (x l : ℂ)) - ω * (t : ℂ)))]

theorem decoupledPlaneWaveU_def (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    decoupledPlaneWaveU ξ k ω w x t =
      ![0, 0, w 0 * Complex.exp (Complex.I *
        ((k : ℂ) * (∑ l : Fin 3, (ξ l : ℂ) * (x l : ℂ)) - ω * (t : ℂ)))] := by rfl
@[simp, grind =] theorem decoupledPlaneWaveU_apply_zero (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ)
    (w : Fin 3 → ℂ) (x : Fin 3 → ℝ) (t : ℝ) : decoupledPlaneWaveU ξ k ω w x t 0 = 0 := by rfl
@[simp, grind =] theorem decoupledPlaneWaveU_apply_one (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ)
    (w : Fin 3 → ℂ) (x : Fin 3 → ℝ) (t : ℝ) : decoupledPlaneWaveU ξ k ω w x t 1 = 0 := by rfl
@[simp, grind =] theorem decoupledPlaneWaveU_apply_two (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ)
    (w : Fin 3 → ℂ) (x : Fin 3 → ℝ) (t : ℝ) :
    decoupledPlaneWaveU ξ k ω w x t 2 = w 0 * Complex.exp (Complex.I *
      ((k : ℂ) * (∑ l : Fin 3, (ξ l : ℂ) * (x l : ℂ)) - ω * (t : ℂ))) := by rfl

/-- Complex planar microrotation plane-wave ansatz
`ϑ(x, t) = i (w₁, w₂, 0)ᵀ exp(i (k ⟨ξ, x⟩ - ω t))` from Eq. (2.7). -/
@[nolint defsWithUnderscore]
noncomputable def decoupledPlaneWaveTheta (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℂ :=
  ![Complex.I * w 1 * Complex.exp (Complex.I *
      ((k : ℂ) * (∑ l : Fin 3, (ξ l : ℂ) * (x l : ℂ)) - ω * (t : ℂ))),
    Complex.I * w 2 * Complex.exp (Complex.I *
      ((k : ℂ) * (∑ l : Fin 3, (ξ l : ℂ) * (x l : ℂ)) - ω * (t : ℂ))),
    0]

theorem decoupledPlaneWaveTheta_def (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    decoupledPlaneWaveTheta ξ k ω w x t =
      ![Complex.I * w 1 * Complex.exp (Complex.I *
          ((k : ℂ) * (∑ l : Fin 3, (ξ l : ℂ) * (x l : ℂ)) - ω * (t : ℂ))),
        Complex.I * w 2 * Complex.exp (Complex.I *
          ((k : ℂ) * (∑ l : Fin 3, (ξ l : ℂ) * (x l : ℂ)) - ω * (t : ℂ))),
        0] := by rfl
@[simp, grind =] theorem decoupledPlaneWaveTheta_apply_zero (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ)
    (w : Fin 3 → ℂ) (x : Fin 3 → ℝ) (t : ℝ) :
    decoupledPlaneWaveTheta ξ k ω w x t 0 = Complex.I * w 1 * Complex.exp (Complex.I *
      ((k : ℂ) * (∑ l : Fin 3, (ξ l : ℂ) * (x l : ℂ)) - ω * (t : ℂ))) := by rfl
@[simp, grind =] theorem decoupledPlaneWaveTheta_apply_one (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ)
    (w : Fin 3 → ℂ) (x : Fin 3 → ℝ) (t : ℝ) :
    decoupledPlaneWaveTheta ξ k ω w x t 1 = Complex.I * w 2 * Complex.exp (Complex.I *
      ((k : ℂ) * (∑ l : Fin 3, (ξ l : ℂ) * (x l : ℂ)) - ω * (t : ℂ))) := by rfl
@[simp, grind =] theorem decoupledPlaneWaveTheta_apply_two (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ)
    (w : Fin 3 → ℂ) (x : Fin 3 → ℝ) (t : ℝ) :
    decoupledPlaneWaveTheta ξ k ω w x t 2 = 0 := by rfl

/-- Existence of nontrivial plane waves of the form Eq. (2.7) for the decoupled system
(Eq. (6.4) / microrotation PDE, lines 998–1004) for every wavenumber `k > 0` exclusively for real
strictly positive squared frequencies `ω²`. -/
@[nolint defsWithUnderscore]
def AdmitsOnlyRealPositiveDecoupledPlaneWaves (M : CosseratMaterial) (ξ : Fin 3 → ℝ) : Prop :=
  (∀ k : ℝ, 0 < k → ∃ ω : ℂ, ∃ w : Fin 3 → ℂ, w ≠ 0 ∧
    SatisfiesComplexLamePDE M (decoupledPlaneWaveU ξ k ω w) Set.univ ∧
    SatisfiesComplexDecoupledMicrorotationPDE M (decoupledPlaneWaveTheta ξ k ω w) Set.univ) ∧
  (∀ k : ℝ, 0 < k → ∀ ω : ℂ, ∀ w : Fin 3 → ℂ, w ≠ 0 →
    SatisfiesComplexLamePDE M (decoupledPlaneWaveU ξ k ω w) Set.univ →
    SatisfiesComplexDecoupledMicrorotationPDE M (decoupledPlaneWaveTheta ξ k ω w) Set.univ →
    (ω ^ 2).im = 0 ∧ 0 < (ω ^ 2).re)

theorem admitsOnlyRealPositiveDecoupledPlaneWaves_def (M : CosseratMaterial) (ξ : Fin 3 → ℝ) :
    AdmitsOnlyRealPositiveDecoupledPlaneWaves M ξ =
      ((∀ k : ℝ, 0 < k → ∃ ω : ℂ, ∃ w : Fin 3 → ℂ, w ≠ 0 ∧
        SatisfiesComplexLamePDE M (decoupledPlaneWaveU ξ k ω w) Set.univ ∧
        SatisfiesComplexDecoupledMicrorotationPDE M (decoupledPlaneWaveTheta ξ k ω w) Set.univ) ∧
      (∀ k : ℝ, 0 < k → ∀ ω : ℂ, ∀ w : Fin 3 → ℂ, w ≠ 0 →
        SatisfiesComplexLamePDE M (decoupledPlaneWaveU ξ k ω w) Set.univ →
        SatisfiesComplexDecoupledMicrorotationPDE M (decoupledPlaneWaveTheta ξ k ω w) Set.univ →
        (ω ^ 2).im = 0 ∧ 0 < (ω ^ 2).re)) := by rfl

@[simp, grind =]
theorem admitsOnlyRealPositiveDecoupledPlaneWaves_iff (M : CosseratMaterial) (ξ : Fin 3 → ℝ) :
    AdmitsOnlyRealPositiveDecoupledPlaneWaves M ξ ↔
      (∀ k : ℝ, 0 < k → ∃ ω : ℂ, ∃ w : Fin 3 → ℂ, w ≠ 0 ∧
        SatisfiesComplexLamePDE M (decoupledPlaneWaveU ξ k ω w) Set.univ ∧
        SatisfiesComplexDecoupledMicrorotationPDE M (decoupledPlaneWaveTheta ξ k ω w) Set.univ) ∧
      (∀ k : ℝ, 0 < k → ∀ ω : ℂ, ∀ w : Fin 3 → ℂ, w ≠ 0 →
        SatisfiesComplexLamePDE M (decoupledPlaneWaveU ξ k ω w) Set.univ →
        SatisfiesComplexDecoupledMicrorotationPDE M (decoupledPlaneWaveTheta ξ k ω w) Set.univ →
        (ω ^ 2).im = 0 ∧ 0 < (ω ^ 2).re) := by rfl

private noncomputable def pwExp (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (x : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k : ℂ) * (∑ l : Fin 3, (ξ l : ℂ) * (x l : ℂ)) - ω * (t : ℂ)))

private lemma deriv_cexp_linear_complex (a b c : ℂ) (s : ℝ) :
    deriv (fun τ : ℝ ↦ a * Complex.exp (b * (τ : ℂ) + c)) s =
      a * b * Complex.exp (b * (s : ℂ) + c) := by
  have harg : HasDerivAt (fun τ : ℝ ↦ b * (τ : ℂ) + c) b s := by
    simpa [mul_one] using ((hasDerivAt_id' s).ofReal_comp.const_mul b).add_const c
  rw [((harg.cexp).const_mul a).deriv]; ring

private lemma deriv2_cexp_linear_complex (a b c : ℂ) (s : ℝ) :
    deriv (deriv (fun τ : ℝ ↦ a * Complex.exp (b * (τ : ℂ) + c))) s =
      a * b ^ 2 * Complex.exp (b * (s : ℂ) + c) := by
  rw [funext fun τ ↦ deriv_cexp_linear_complex a b c τ, deriv_cexp_linear_complex]; ring

private lemma partialDerivComplex_pwExp (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (a : ℂ) (l : Fin 3)
    (x : Fin 3 → ℝ) (t : ℝ) :
    partialDerivComplex l (fun y ↦ a * pwExp ξ k ω y t) x =
      (a * (Complex.I * (k : ℂ) * (ξ l : ℂ))) * pwExp ξ k ω x t := by
  rw [partialDerivComplex_def]
  let rest : ℂ := ∑ m ∈ Finset.univ.erase l, (ξ m : ℂ) * (x m : ℂ)
  have hsum : ∀ y : Fin 3 → ℝ, (∀ m ≠ l, y m = x m) →
      (∑ m : Fin 3, (ξ m : ℂ) * (y m : ℂ)) = (ξ l : ℂ) * (y l : ℂ) + rest := fun y hy ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    exact congrArg _ (Finset.sum_congr rfl fun m hm ↦ by rw [hy m (Finset.ne_of_mem_erase hm)])
  have hfun : (fun s : ℝ ↦ a * pwExp ξ k ω (Function.update x l s) t) =
      fun s : ℝ ↦ a * Complex.exp ((Complex.I * (k : ℂ) * (ξ l : ℂ)) * (s : ℂ) +
        Complex.I * ((k : ℂ) * rest - ω * (t : ℂ))) := by
    ext s; dsimp [pwExp]
    rw [hsum (Function.update x l s) (fun m hm ↦ Function.update_of_ne hm s x),
      Function.update_self]; congr 2; ring
  rw [hfun, deriv_cexp_linear_complex]; dsimp [pwExp]; rw [hsum x (fun _ _ ↦ rfl)]; congr 2; ring

private lemma partialDerivComplex2_pwExp (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (a : ℂ) (l m : Fin 3)
    (x : Fin 3 → ℝ) (t : ℝ) :
    partialDerivComplex l (partialDerivComplex m (fun y ↦ a * pwExp ξ k ω y t)) x =
      (-(a * (k : ℂ) ^ 2 * (ξ m : ℂ) * (ξ l : ℂ))) * pwExp ξ k ω x t := by
  rw [funext fun y ↦ partialDerivComplex_pwExp ξ k ω a m y t, partialDerivComplex_pwExp]
  congr 1
  linear_combination a * (k : ℂ) ^ 2 * (ξ m : ℂ) * (ξ l : ℂ) * Complex.I_sq

private lemma deriv2_pwExp_time (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (a : ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    deriv (deriv (fun τ : ℝ ↦ a * pwExp ξ k ω x τ)) t = (-a * ω ^ 2) * pwExp ξ k ω x t := by
  have hfun : (fun τ : ℝ ↦ a * pwExp ξ k ω x τ) =
      fun τ : ℝ ↦ a * Complex.exp ((-Complex.I * ω) * (τ : ℂ) +
        Complex.I * (k : ℂ) * (∑ l : Fin 3, (ξ l : ℂ) * (x l : ℂ))) := by
    ext τ; dsimp [pwExp]; congr 2; ring
  rw [hfun, deriv2_cexp_linear_complex]; dsimp [pwExp]; congr 1
  · linear_combination a * ω ^ 2 * Complex.I_sq
  · congr 1; ring

private lemma satisfiesComplexDecoupledPlaneWave_iff (M : CosseratMaterial) {ξ : Fin 3 → ℝ}
    (hξ2 : ξ 2 = 0) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ) :
    (SatisfiesComplexLamePDE M (decoupledPlaneWaveU ξ k ω w) Set.univ ∧
      SatisfiesComplexDecoupledMicrorotationPDE M (decoupledPlaneWaveTheta ξ k ω w) Set.univ) ↔
      (M.ρ : ℂ) * ω ^ 2 * w 0 = (M.μ_e : ℂ) * (k : ℂ) ^ 2 *
          ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2) * w 0 ∧
      ((M.ρ * M.j * M.μ_e * M.τ_c ^ 2 : ℝ) : ℂ) * ω ^ 2 * w 1 =
        ((M.μ_e * M.L_c ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 *
          ((((2 * M.α₁ + M.α₃ : ℝ) : ℂ) * (ξ 0 : ℂ) ^ 2 +
              ((M.α₁ + M.α₂ : ℝ) : ℂ) * (ξ 1 : ℂ) ^ 2) * w 1 +
            ((M.α₁ - M.α₂ + M.α₃ : ℝ) : ℂ) * (ξ 0 : ℂ) * (ξ 1 : ℂ) * w 2) ∧
      ((M.ρ * M.j * M.μ_e * M.τ_c ^ 2 : ℝ) : ℂ) * ω ^ 2 * w 2 =
        ((M.μ_e * M.L_c ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 *
          (((M.α₁ - M.α₂ + M.α₃ : ℝ) : ℂ) * (ξ 0 : ℂ) * (ξ 1 : ℂ) * w 1 +
            (((M.α₁ + M.α₂ : ℝ) : ℂ) * (ξ 0 : ℂ) ^ 2 +
              ((2 * M.α₁ + M.α₃ : ℝ) : ℂ) * (ξ 1 : ℂ) ^ 2) * w 2) := by
  have hexp_ne : ∀ x t, pwExp ξ k ω x t ≠ 0 := fun _ _ ↦ Complex.exp_ne_zero _
  have hu2 : ∀ x t, decoupledPlaneWaveU ξ k ω w x t 2 = w 0 * pwExp ξ k ω x t := fun _ _ ↦ rfl
  have hθ0 : ∀ x t, decoupledPlaneWaveTheta ξ k ω w x t 0 = (Complex.I * w 1) * pwExp ξ k ω x t :=
    fun _ _ ↦ rfl
  have hθ1 : ∀ x t, decoupledPlaneWaveTheta ξ k ω w x t 1 = (Complex.I * w 2) * pwExp ξ k ω x t :=
    fun _ _ ↦ rfl
  have hcpd_const : ∀ l m x, partialDerivComplex l (partialDerivComplex m (fun _ ↦ (0 : ℂ))) x =
      0 := fun l m x ↦ by
    rw [show partialDerivComplex m (fun _ : Fin 3 → ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 from
      funext fun _ ↦ by simp, partialDerivComplex_def, deriv_const]
  have hlame : SatisfiesComplexLamePDE M (decoupledPlaneWaveU ξ k ω w) Set.univ ↔
      (M.ρ : ℂ) * ω ^ 2 * w 0 =
        (M.μ_e : ℂ) * (k : ℂ) ^ 2 * ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2) * w 0 := by
    rw [satisfiesComplexLamePDE_iff]
    refine ⟨fun h ↦ mul_right_cancel₀ (hexp_ne 0 0) ?_, fun hrel x _ t i ↦ ?_⟩
    · have h2 := h 0 trivial 0 2
      simp only [Fin.isValue, Fin.sum_univ_three, hu2, decoupledPlaneWaveU_apply_zero,
        decoupledPlaneWaveU_apply_one, deriv2_pwExp_time, partialDerivComplex2_pwExp, hcpd_const,
        hξ2, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, add_zero] at h2
      linear_combination -h2
    · fin_cases i <;> dsimp
      · simp only [Fin.isValue, Fin.sum_univ_three, hu2, decoupledPlaneWaveU_apply_zero,
          decoupledPlaneWaveU_apply_one, deriv_const', partialDerivComplex2_pwExp, hcpd_const,
          hξ2, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, add_zero]
      · simp only [Fin.isValue, Fin.sum_univ_three, hu2, decoupledPlaneWaveU_apply_zero,
          decoupledPlaneWaveU_apply_one, deriv_const', partialDerivComplex2_pwExp, hcpd_const,
          hξ2, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, add_zero]
      · simp only [Fin.isValue, Fin.sum_univ_three, hu2, decoupledPlaneWaveU_apply_zero,
          decoupledPlaneWaveU_apply_one, deriv2_pwExp_time, partialDerivComplex2_pwExp,
          hcpd_const, hξ2, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, add_zero]
        linear_combination -pwExp ξ k ω x t * hrel
  have hmicro : SatisfiesComplexDecoupledMicrorotationPDE M
      (decoupledPlaneWaveTheta ξ k ω w) Set.univ ↔
      ((M.ρ * M.j * M.μ_e * M.τ_c ^ 2 : ℝ) : ℂ) * ω ^ 2 * w 1 =
        ((M.μ_e * M.L_c ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 *
          ((((2 * M.α₁ + M.α₃ : ℝ) : ℂ) * (ξ 0 : ℂ) ^ 2 +
              ((M.α₁ + M.α₂ : ℝ) : ℂ) * (ξ 1 : ℂ) ^ 2) * w 1 +
            ((M.α₁ - M.α₂ + M.α₃ : ℝ) : ℂ) * (ξ 0 : ℂ) * (ξ 1 : ℂ) * w 2) ∧
      ((M.ρ * M.j * M.μ_e * M.τ_c ^ 2 : ℝ) : ℂ) * ω ^ 2 * w 2 =
        ((M.μ_e * M.L_c ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 *
          (((M.α₁ - M.α₂ + M.α₃ : ℝ) : ℂ) * (ξ 0 : ℂ) * (ξ 1 : ℂ) * w 1 +
            (((M.α₁ + M.α₂ : ℝ) : ℂ) * (ξ 0 : ℂ) ^ 2 +
              ((2 * M.α₁ + M.α₃ : ℝ) : ℂ) * (ξ 1 : ℂ) ^ 2) * w 2) := by
    rw [satisfiesComplexDecoupledMicrorotationPDE_iff]
    constructor
    · intro h
      have he0 : Complex.I * pwExp ξ k ω 0 0 ≠ 0 := mul_ne_zero Complex.I_ne_zero (hexp_ne 0 0)
      have h0 := h 0 trivial 0 0; have h1 := h 0 trivial 0 1
      simp only [Fin.isValue, Fin.sum_univ_three, hθ0, hθ1, decoupledPlaneWaveTheta_apply_two,
        deriv2_pwExp_time, partialDerivComplex2_pwExp, hcpd_const, hξ2, Complex.ofReal_zero,
        mul_zero, neg_zero, zero_mul, add_zero] at h0 h1
      push_cast at h0 h1 ⊢
      exact ⟨mul_right_cancel₀ he0 (by linear_combination -h0),
        mul_right_cancel₀ he0 (by linear_combination -h1)⟩
    · rintro ⟨hr1, hr2⟩ x _ t i
      push_cast at hr1 hr2 ⊢
      fin_cases i <;> dsimp
      · simp only [Fin.isValue, Fin.sum_univ_three, hθ0, hθ1, decoupledPlaneWaveTheta_apply_two,
          deriv2_pwExp_time, partialDerivComplex2_pwExp, hcpd_const, hξ2, Complex.ofReal_zero,
          mul_zero, neg_zero, zero_mul, add_zero]
        linear_combination -Complex.I * pwExp ξ k ω x t * hr1
      · simp only [Fin.isValue, Fin.sum_univ_three, hθ0, hθ1, decoupledPlaneWaveTheta_apply_two,
          deriv2_pwExp_time, partialDerivComplex2_pwExp, hcpd_const, hξ2, Complex.ofReal_zero,
          mul_zero, neg_zero, zero_mul, add_zero]
        linear_combination -Complex.I * pwExp ξ k ω x t * hr2
      · simp only [Fin.isValue, Fin.sum_univ_three, hθ0, hθ1, decoupledPlaneWaveTheta_apply_two,
          deriv_const', partialDerivComplex2_pwExp, hcpd_const, hξ2, Complex.ofReal_zero,
          mul_zero, neg_zero, zero_mul, add_zero]
  exact and_congr hlame hmicro

private lemma exists_complex_sq_eq_ofReal (r : ℝ) : ∃ ω : ℂ, ω ^ 2 = (r : ℂ) := by
  by_cases hr : 0 ≤ r
  · exact ⟨(Real.sqrt r : ℂ), by norm_cast; exact Real.sq_sqrt hr⟩
  · refine ⟨Complex.I * (Real.sqrt (-r) : ℂ), ?_⟩
    have hsq : (Real.sqrt (-r) : ℂ) ^ 2 = ((-r : ℝ) : ℂ) := by
      norm_cast; exact Real.sq_sqrt (by linarith)
    calc (Complex.I * (Real.sqrt (-r) : ℂ)) ^ 2
        = Complex.I ^ 2 * (Real.sqrt (-r) : ℂ) ^ 2 := by ring
      _ = (r : ℂ) := by rw [Complex.I_sq, hsq]; push_cast; ring


/-- **Proposition 6.1**: under `M.HasPositiveInertia`, for every nonzero
horizontal propagation direction `ξ = (ξ₀, ξ₁, 0)ᵀ ∈ ℝ³`, the decoupled system
(Eq. (6.4) / microrotation PDE, lines 998–1004) admits nontrivial plane waves of the form
Eq. (2.7) for every `k > 0` exclusively for real positive values of `ω²` if and only if
`M.HasDecoupledWaveConditions` (`2 α₁ + α₃ > 0`, `μ_e > 0`, `α₁ + α₂ > 0`). -/
theorem prop_decoupled_real_plane_waves_iff {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    {ξ : Fin 3 → ℝ} (hξ2 : ξ 2 = 0) (hξ : ξ ≠ 0) :
    AdmitsOnlyRealPositiveDecoupledPlaneWaves M ξ ↔ M.HasDecoupledWaveConditions := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, hj, hL, hτ⟩
  have hρC : (M.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hjC : (M.j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj.ne'
  have hτC : (M.τ_c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hξ_pos : 0 < ξ 0 ^ 2 + ξ 1 ^ 2 := by
    by_contra! hle
    have h0 : ξ 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)])
    have h1 : ξ 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)])
    exact hξ (by ext i; fin_cases i <;> assumption)
  rw [admitsOnlyRealPositiveDecoupledPlaneWaves_iff,
    CosseratMaterial.hasDecoupledWaveConditions_iff]
  constructor
  · rintro ⟨_, honly⟩
    have hμe : 0 < M.μ_e := by
      obtain ⟨ω, hω⟩ := exists_complex_sq_eq_ofReal ((M.μ_e / M.ρ) * (ξ 0 ^ 2 + ξ 1 ^ 2))
      have hw_ne : (![(1 : ℂ), 0, 0] : Fin 3 → ℂ) ≠ 0 := fun h ↦ by
        have := congrFun h 0; norm_num at this
      have hsol : SatisfiesComplexLamePDE M (decoupledPlaneWaveU ξ 1 ω ![1, 0, 0]) Set.univ ∧
          SatisfiesComplexDecoupledMicrorotationPDE M
            (decoupledPlaneWaveTheta ξ 1 ω ![1, 0, 0]) Set.univ := by
        rw [satisfiesComplexDecoupledPlaneWave_iff M hξ2]
        refine ⟨?_, by simp, by simp⟩
        rw [hω]; simp only [cons_val_zero, Complex.ofReal_one, one_pow, mul_one]
        push_cast; field_simp [hρC]
      have hpos := (honly 1 zero_lt_one ω ![1, 0, 0] hw_ne hsol.1 hsol.2).2
      rw [hω, Complex.ofReal_re] at hpos
      exact (div_pos_iff_of_pos_right hρ).mp (pos_of_mul_pos_left hpos hξ_pos.le)
    have hα₁₃ : 0 < 2 * M.α₁ + M.α₃ := by
      let eig₁ : ℝ := (M.L_c ^ 2 / (M.ρ * M.j * M.τ_c ^ 2)) *
        (ξ 0 ^ 2 + ξ 1 ^ 2) * (2 * M.α₁ + M.α₃)
      obtain ⟨ω, hω⟩ := exists_complex_sq_eq_ofReal eig₁
      let w₁ : Fin 3 → ℂ := ![0, (ξ 0 : ℂ), (ξ 1 : ℂ)]
      have hw₁_ne : w₁ ≠ 0 := fun h ↦ by
        have h0 : ξ 0 = 0 := by simpa [w₁] using congrFun h 1
        have h1 : ξ 1 = 0 := by simpa [w₁] using congrFun h 2
        nlinarith
      have hsol : SatisfiesComplexLamePDE M (decoupledPlaneWaveU ξ 1 ω w₁) Set.univ ∧
          SatisfiesComplexDecoupledMicrorotationPDE M
            (decoupledPlaneWaveTheta ξ 1 ω w₁) Set.univ := by
        rw [satisfiesComplexDecoupledPlaneWave_iff M hξ2]
        refine ⟨by simp [w₁], ?_, ?_⟩
        · rw [hω]; dsimp [w₁, eig₁]; push_cast; field_simp [hρC, hjC, hτC]; ring
        · rw [hω]; dsimp [w₁, eig₁]; push_cast; field_simp [hρC, hjC, hτC]; ring
      have hpos := (honly 1 zero_lt_one ω w₁ hw₁_ne hsol.1 hsol.2).2
      rw [hω, Complex.ofReal_re] at hpos
      exact pos_of_mul_pos_right hpos (by positivity)
    have hα₁₂ : 0 < M.α₁ + M.α₂ := by
      let eig₂ : ℝ := (M.L_c ^ 2 / (M.ρ * M.j * M.τ_c ^ 2)) *
        (ξ 0 ^ 2 + ξ 1 ^ 2) * (M.α₁ + M.α₂)
      obtain ⟨ω, hω⟩ := exists_complex_sq_eq_ofReal eig₂
      let w₂ : Fin 3 → ℂ := ![0, -(ξ 1 : ℂ), (ξ 0 : ℂ)]
      have hw₂_ne : w₂ ≠ 0 := fun h ↦ by
        have h1 : ξ 1 = 0 := by have := congrFun h 1; simpa [w₂] using this
        have h0 : ξ 0 = 0 := by simpa [w₂] using congrFun h 2
        nlinarith
      have hsol : SatisfiesComplexLamePDE M (decoupledPlaneWaveU ξ 1 ω w₂) Set.univ ∧
          SatisfiesComplexDecoupledMicrorotationPDE M
            (decoupledPlaneWaveTheta ξ 1 ω w₂) Set.univ := by
        rw [satisfiesComplexDecoupledPlaneWave_iff M hξ2]
        refine ⟨by simp [w₂], ?_, ?_⟩
        · rw [hω]; dsimp [w₂, eig₂]; push_cast; field_simp [hρC, hjC, hτC]; ring
        · rw [hω]; dsimp [w₂, eig₂]; push_cast; field_simp [hρC, hjC, hτC]; ring
      have hpos := (honly 1 zero_lt_one ω w₂ hw₂_ne hsol.1 hsol.2).2
      rw [hω, Complex.ofReal_re] at hpos
      exact pos_of_mul_pos_right hpos (by positivity)
    exact ⟨hα₁₃, hμe, hα₁₂⟩
  · rintro ⟨hα₁₃, hμe, hα₁₂⟩
    refine ⟨fun k hk ↦ ?_, fun k hk ω w hw hlame hmicro ↦ ?_⟩
    · let r₀ : ℝ := (M.μ_e / M.ρ) * k ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2)
      refine ⟨(Real.sqrt r₀ : ℂ), ![1, 0, 0],
        fun h ↦ by have := congrFun h 0; norm_num at this, ?_⟩
      rw [satisfiesComplexDecoupledPlaneWave_iff M hξ2]
      refine ⟨?_, by simp, by simp⟩
      have hsq : (Real.sqrt r₀ : ℂ) ^ 2 = (r₀ : ℂ) := by
        norm_cast; exact Real.sq_sqrt (by positivity)
      rw [hsq]; dsimp [r₀]; simp only [mul_one]; push_cast; field_simp [hρC]
    · obtain ⟨hr0, hr1, hr2⟩ :=
        (satisfiesComplexDecoupledPlaneWave_iff M hξ2 k ω w).mp ⟨hlame, hmicro⟩
      by_cases hw0 : w 0 ≠ 0
      · have hω2 : ω ^ 2 = (((M.μ_e / M.ρ) * k ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) : ℝ) : ℂ) := by
          apply mul_left_cancel₀ hρC
          rw [mul_right_cancel₀ hw0 hr0]; push_cast; field_simp [hρC]
        rw [hω2, Complex.ofReal_im, Complex.ofReal_re]
        exact ⟨rfl, by positivity⟩
      · push Not at hw0
        have hw12 : w 1 ≠ 0 ∨ w 2 ≠ 0 := by
          by_contra! hboth
          exact hw (by ext i; fin_cases i <;> simp [hw0, hboth.1, hboth.2])
        have hnorm_pos : 0 < Complex.normSq (w 1) + Complex.normSq (w 2) := by
          rcases hw12 with h1 | h2
          · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h1) (Complex.normSq_nonneg _)
          · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h2)
        let u₁ : ℂ := (ξ 0 : ℂ) * w 1 + (ξ 1 : ℂ) * w 2
        let u₂ : ℂ := (ξ 0 : ℂ) * w 2 - (ξ 1 : ℂ) * w 1
        have hu_sum : Complex.normSq u₁ + Complex.normSq u₂ =
            (ξ 0 ^ 2 + ξ 1 ^ 2) * (Complex.normSq (w 1) + Complex.normSq (w 2)) := by
          simp only [u₁, u₂, Complex.normSq_apply, Complex.add_re, Complex.add_im,
            Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          ring
        have hu_pos : 0 < Complex.normSq u₁ + Complex.normSq u₂ := by rw [hu_sum]; positivity
        have hquad : (((M.ρ * M.j * M.μ_e * M.τ_c ^ 2) *
              (Complex.normSq (w 1) + Complex.normSq (w 2)) : ℝ) : ℂ) * ω ^ 2 =
            ((M.μ_e * M.L_c ^ 2 * k ^ 2 *
              ((2 * M.α₁ + M.α₃) * Complex.normSq u₁ +
                (M.α₁ + M.α₂) * Complex.normSq u₂) : ℝ) : ℂ) := by
          have hc1 : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z ↦ by
            rw [mul_comm, Complex.star_def, Complex.mul_conj]
          have hcomb := congrArg₂ (· + ·) (congrArg (star (w 1) * ·) hr1)
            (congrArg (star (w 2) * ·) hr2)
          have hlhs : star (w 1) * (((M.ρ * M.j * M.μ_e * M.τ_c ^ 2 : ℝ) : ℂ) * ω ^ 2 * w 1) +
              star (w 2) * (((M.ρ * M.j * M.μ_e * M.τ_c ^ 2 : ℝ) : ℂ) * ω ^ 2 * w 2) =
              (((M.ρ * M.j * M.μ_e * M.τ_c ^ 2) *
                (Complex.normSq (w 1) + Complex.normSq (w 2)) : ℝ) : ℂ) * ω ^ 2 := by
            push_cast
            linear_combination ((M.ρ : ℂ) * (M.j : ℂ) * (M.μ_e : ℂ) * (M.τ_c : ℂ) ^ 2 * ω ^ 2) *
              (hc1 (w 1)) +
              ((M.ρ : ℂ) * (M.j : ℂ) * (M.μ_e : ℂ) * (M.τ_c : ℂ) ^ 2 * ω ^ 2) * (hc1 (w 2))
          have hrhs_u : ((2 * M.α₁ + M.α₃ : ℝ) : ℂ) * (Complex.normSq u₁ : ℂ) +
              ((M.α₁ + M.α₂ : ℝ) : ℂ) * (Complex.normSq u₂ : ℂ) =
              ((2 * M.α₁ + M.α₃ : ℝ) : ℂ) * (star u₁ * u₁) +
                ((M.α₁ + M.α₂ : ℝ) : ℂ) * (star u₂ * u₂) := by rw [hc1 u₁, hc1 u₂]
          rw [hlhs] at hcomb; rw [hcomb]
          push_cast at hrhs_u ⊢
          dsimp [u₁, u₂] at hrhs_u
          simp only [Complex.star_def, map_add, map_sub, map_mul, Complex.conj_ofReal]
            at hrhs_u ⊢
          linear_combination -((M.μ_e : ℂ) * (M.L_c : ℂ) ^ 2 * (k : ℂ) ^ 2) * hrhs_u
        set denom : ℝ := (M.ρ * M.j * M.μ_e * M.τ_c ^ 2) *
          (Complex.normSq (w 1) + Complex.normSq (w 2))
        set numer : ℝ := M.μ_e * M.L_c ^ 2 * k ^ 2 *
          ((2 * M.α₁ + M.α₃) * Complex.normSq u₁ + (M.α₁ + M.α₂) * Complex.normSq u₂)
        have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
        have hnumer_pos : 0 < numer := by
          dsimp [numer]
          have hinner : 0 < (2 * M.α₁ + M.α₃) * Complex.normSq u₁ +
              (M.α₁ + M.α₂) * Complex.normSq u₂ := by
            by_contra! hle
            have : Complex.normSq u₁ = 0 := by
              nlinarith [Complex.normSq_nonneg u₁, Complex.normSq_nonneg u₂]
            have : Complex.normSq u₂ = 0 := by
              nlinarith [Complex.normSq_nonneg u₁, Complex.normSq_nonneg u₂]
            linarith
          positivity
        have hω2 : ω ^ 2 = ((numer / denom : ℝ) : ℂ) := by
          have hdC : (denom : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
          apply mul_left_cancel₀ hdC; rw [hquad]; push_cast; field_simp [hdC]
        rw [hω2, Complex.ofReal_im, Complex.ofReal_re]
        exact ⟨rfl, div_pos hnumer_pos hdenom_pos⟩

end Papers.arxiv_2505_11103

