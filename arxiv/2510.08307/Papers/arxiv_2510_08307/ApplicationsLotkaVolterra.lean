module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Sardón, X. Zhao, "(Quasi) Hamiltonian
   Systems and Non-Decomposable Poisson Geometry", arXiv:2510.08307 (v1),
   https://arxiv.org/abs/2510.08307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08307.OddOrderCriteria
public import Papers.arxiv_2510_08307.SchoutenGradedIdentities
public import Papers.arxiv_2510_08307.CoordinateSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PaperLib.LinearAlgebra.ExteriorPower.WeitzenbockDecomposability
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# 4D Cyclic Lotka–Volterra System with Two Spectators in Quasi-Hamiltonian Form

Complete formalization of Subsection 4.2 (`main.tex:957-1052`) of C. Sardón and X. Zhao,
*(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry* (`arXiv:2510.08307v1`), on
`Fin 6 → ℝ` (`𝓘(ℝ, Fin 6 → ℝ)`) with coordinates `(x₀, x₁, x₂, x₃, y₀, y₁)`:

- Dynamical vector field `lotkaVolterraGamma`, first integrals `lotkaVolterraSumIntegral` (`h_Σ`)
  and `lotkaVolterraProdIntegral` (`h_𝒩`, logarithmic invariance on `{xᵢ ≠ 0}` and product
  invariance everywhere), Euler scaling vector field `lotkaVolterraEuler` (`X_s`), and spectator
  vector fields `lotkaVolterraSpectator₁` (`Y₁ = ∂_{y₁}`) and
  `lotkaVolterraSpectator₂` (`Y₂ = ∂_{y₂}`).
- Commutator identities `[X_s, Γ] = Γ ≠ 0` (`mlieBracket_lotkaVolterraEuler_gamma` and
  `lotkaVolterraGamma_ne_zero`), `(Γ ∧ X_s)(df, dh_Σ) = -h_Σ Γ(f)`, and spectator commutators.
- Non-decomposable bivector `lotkaVolterraBivector = Γ ∧ Y₁ + Γ ∧ X_s + Y₁ ∧ Y₂`, its explicit
  coordinate expansion `lotkaVolterraBivector_eq_coord_sum` with polynomials `B_{ij}`, vanishing
  self-Schouten bracket (`IsGeneralizedPoisson` and `IsNambuPoisson` despite `[X_s, Γ] = Γ ≠ 0`),
  non-decomposability, and quasi-Hamiltonian realization with multiplier `h_Σ`.

## Main declarations

- `Papers.«arxiv-2510.08307».lotkaVolterraGamma`
- `Papers.«arxiv-2510.08307».lotkaVolterraSumIntegral`
- `Papers.«arxiv-2510.08307».lotkaVolterraProdIntegral`
- `Papers.«arxiv-2510.08307».lotkaVolterraEuler`
- `Papers.«arxiv-2510.08307».lotkaVolterraSpectator₁`
- `Papers.«arxiv-2510.08307».lotkaVolterraSpectator₂`
- `Papers.«arxiv-2510.08307».lotkaVolterraBivector`
- `Papers.«arxiv-2510.08307».mlieBracket_lotkaVolterraEuler_gamma`
- `Papers.«arxiv-2510.08307».lotkaVolterraBivector_eq_coord_sum`
- `Papers.«arxiv-2510.08307».schoutenBracket_lotkaVolterraBivector_self`
- `Papers.«arxiv-2510.08307».isGeneralizedPoisson_lotkaVolterraBivector`
- `Papers.«arxiv-2510.08307».not_isDecomposable_lotkaVolterraBivector`
- `Papers.«arxiv-2510.08307».bracket_lotkaVolterraBivector_sum`
- `Papers.«arxiv-2510.08307».isQuasiGeneralizedHamiltonian_lotkaVolterraBivector`

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Subsection 4.2,
  `main.tex:957-1052`).
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

open SmoothMultivector

noncomputable section

section PrivateHelpers

private abbrev SmoothFun6 := C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯

private abbrev SmoothVec6 :=
  Cₛ^∞⟮𝓘(ℝ, Fin 6 → ℝ); Fin 6 → ℝ, (TangentSpace 𝓘(ℝ, Fin 6 → ℝ) : (Fin 6 → ℝ) → Type _)⟯

private lemma lv_vfd_smul_smooth (φ : SmoothFun6) (X : SmoothVec6) (f : SmoothFun6) :
    vectorFieldDerivation (φ • X) f = φ * vectorFieldDerivation X f := by
  ext x
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffSection.smul_apply, map_smul,
    smul_eq_mul, ← ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply]

private lemma lv_vfd_add_vf (X Y : SmoothVec6) (f : SmoothFun6) :
    vectorFieldDerivation (X + Y) f =
      vectorFieldDerivation X f + vectorFieldDerivation Y f := by
  rw [map_add, add_apply]

private lemma lv_vfd_sub_vf (X Y : SmoothVec6) (f : SmoothFun6) :
    vectorFieldDerivation (X - Y) f =
      vectorFieldDerivation X f - vectorFieldDerivation Y f := by
  rw [map_sub, sub_apply]

private lemma lv_vfd_fun_add (X : SmoothVec6) (f g : SmoothFun6) :
    vectorFieldDerivation X (f + g) = vectorFieldDerivation X f + vectorFieldDerivation X g :=
  map_add (vectorFieldDerivation X) f g

private lemma lv_vfd_fun_sub (X : SmoothVec6) (f g : SmoothFun6) :
    vectorFieldDerivation X (f - g) = vectorFieldDerivation X f - vectorFieldDerivation X g :=
  map_sub (vectorFieldDerivation X) f g

private lemma lv_vfd_fun_mul (X : SmoothVec6) (f g : SmoothFun6) :
    vectorFieldDerivation X (f * g) =
      f * vectorFieldDerivation X g + g * vectorFieldDerivation X f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private lemma lv_vfd_coordVec_coordFun_eval (i j : Fin 6) (x : Fin 6 → ℝ) :
    vectorFieldDerivation (coordVec 6 i) (coordFun 6 j) x = if j = i then 1 else 0 := by
  rw [vectorFieldDerivation_coordVec_coordFun]
  split_ifs <;> rfl

private lemma lv_linearIndependent_at_of_coordFun {m : ℕ} (V : Fin m → SmoothVec6)
    (x₀ : Fin 6 → ℝ)
    (h : LinearIndependent ℝ
      (fun r : Fin m ↦ fun i : Fin 6 ↦ vectorFieldDerivation (V r) (coordFun 6 i) x₀)) :
    LinearIndependent ℝ (fun r : Fin m ↦ V r x₀) := by
  refine LinearIndependent.of_comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).toLinearEquiv.toLinearMap ?_
  convert h using 1
  ext r i
  exact (vectorFieldDerivation_coordFun_apply (V r) i x₀).symm

private lemma lv_mlieBracket_symm_zero {U V : SmoothVec6}
    (h : VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) U V = 0) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) V U = 0 := by
  rw [mlieBracket_eq_zero_iff_forall_coordFun] at h ⊢
  intro j
  exact (h j).symm

end PrivateHelpers

/-! ### 4D cyclic Lotka–Volterra vector field, integrals, Euler field, and spectators -/

/-- The `i`-th component (`i = 0, 1, 2, 3`) of the 4D cyclic Lotka–Volterra vector field on `ℝ⁶`:
`Γ₀ = x₀(x₁ - x₃)`, `Γ₁ = x₁(x₂ - x₀)`, `Γ₂ = x₂(x₃ - x₁)`, `Γ₃ = x₃(x₀ - x₂)`. -/
def lotkaVolterraComp (i : Fin 4) : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯ :=
  ![coordFun 6 0 * (coordFun 6 1 - coordFun 6 3),
    coordFun 6 1 * (coordFun 6 2 - coordFun 6 0),
    coordFun 6 2 * (coordFun 6 3 - coordFun 6 1),
    coordFun 6 3 * (coordFun 6 0 - coordFun 6 2)] i

@[simp]
theorem lotkaVolterraComp_zero :
    lotkaVolterraComp 0 = coordFun 6 0 * (coordFun 6 1 - coordFun 6 3) := by rfl

@[simp]
theorem lotkaVolterraComp_one :
    lotkaVolterraComp 1 = coordFun 6 1 * (coordFun 6 2 - coordFun 6 0) := by rfl

@[simp]
theorem lotkaVolterraComp_two :
    lotkaVolterraComp 2 = coordFun 6 2 * (coordFun 6 3 - coordFun 6 1) := by rfl

@[simp]
theorem lotkaVolterraComp_three :
    lotkaVolterraComp 3 = coordFun 6 3 * (coordFun 6 0 - coordFun 6 2) := by rfl

/-- 4D cyclic Lotka–Volterra vector field `Γ = ∑_{i=0}^3 Γᵢ ∂_{xᵢ}` lifted trivially to `ℝ⁶`. -/
def lotkaVolterraGamma :
    Cₛ^∞⟮𝓘(ℝ, Fin 6 → ℝ); Fin 6 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 6 → ℝ) : (Fin 6 → ℝ) → Type _)⟯ :=
  ∑ i : Fin 4, lotkaVolterraComp i • coordVec 6 (Fin.castAdd 2 i)

/-- Definitional expansion of `lotkaVolterraGamma`. -/
theorem lotkaVolterraGamma_def :
    lotkaVolterraGamma =
      ∑ i : Fin 4, lotkaVolterraComp i • coordVec 6 (Fin.castAdd 2 i) := by
  rfl

/-- Additive first integral `h_Σ = x₀ + x₁ + x₂ + x₃` of the 4D cyclic Lotka–Volterra system. -/
def lotkaVolterraSumIntegral : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯ :=
  coordFun 6 0 + coordFun 6 1 + coordFun 6 2 + coordFun 6 3

/-- Definitional expansion of `lotkaVolterraSumIntegral`. -/
theorem lotkaVolterraSumIntegral_def :
    lotkaVolterraSumIntegral =
      coordFun 6 0 + coordFun 6 1 + coordFun 6 2 + coordFun 6 3 := by
  rfl

/-- Multiplicative first integral `h_𝒩 = x₀ x₁ x₂ x₃` of the 4D cyclic Lotka–Volterra system. -/
def lotkaVolterraProdIntegral : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯ :=
  coordFun 6 0 * coordFun 6 1 * coordFun 6 2 * coordFun 6 3

/-- Definitional expansion of `lotkaVolterraProdIntegral`. -/
theorem lotkaVolterraProdIntegral_def :
    lotkaVolterraProdIntegral =
      coordFun 6 0 * coordFun 6 1 * coordFun 6 2 * coordFun 6 3 := by
  rfl

/-- Euler scaling vector field `X_s = ∑_{i=0}^3 xᵢ ∂_{xᵢ}` in the Lotka–Volterra variables. -/
def lotkaVolterraEuler :
    Cₛ^∞⟮𝓘(ℝ, Fin 6 → ℝ); Fin 6 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 6 → ℝ) : (Fin 6 → ℝ) → Type _)⟯ :=
  ∑ i : Fin 4, coordFun 6 (Fin.castAdd 2 i) • coordVec 6 (Fin.castAdd 2 i)

/-- Definitional expansion of `lotkaVolterraEuler`. -/
theorem lotkaVolterraEuler_def :
    lotkaVolterraEuler =
      ∑ i : Fin 4, coordFun 6 (Fin.castAdd 2 i) • coordVec 6 (Fin.castAdd 2 i) := by
  rfl

/-- First spectator coordinate vector field `Y₁ = ∂_{y₁}` (`coordVec 6 4`) on `ℝ⁶`. -/
def lotkaVolterraSpectator₁ :
    Cₛ^∞⟮𝓘(ℝ, Fin 6 → ℝ); Fin 6 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 6 → ℝ) : (Fin 6 → ℝ) → Type _)⟯ :=
  coordVec 6 4

/-- Definitional expansion of `lotkaVolterraSpectator₁`. -/
theorem lotkaVolterraSpectator₁_def : lotkaVolterraSpectator₁ = coordVec 6 4 := by rfl

/-- Second spectator coordinate vector field `Y₂ = ∂_{y₂}` (`coordVec 6 5`) on `ℝ⁶`. -/
def lotkaVolterraSpectator₂ :
    Cₛ^∞⟮𝓘(ℝ, Fin 6 → ℝ); Fin 6 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 6 → ℝ) : (Fin 6 → ℝ) → Type _)⟯ :=
  coordVec 6 5

/-- Definitional expansion of `lotkaVolterraSpectator₂`. -/
theorem lotkaVolterraSpectator₂_def : lotkaVolterraSpectator₂ = coordVec 6 5 := by rfl

/-- Non-decomposable Poisson bivector field `𝒩 = Γ ∧ Y₁ + Γ ∧ X_s + Y₁ ∧ Y₂` on `ℝ⁶`. -/
def lotkaVolterraBivector : SmoothMultivector 𝓘(ℝ, Fin 6 → ℝ) (Fin 6 → ℝ) 2 :=
  wedgeVectorFields ![lotkaVolterraGamma, lotkaVolterraSpectator₁] +
    wedgeVectorFields ![lotkaVolterraGamma, lotkaVolterraEuler] +
    wedgeVectorFields ![lotkaVolterraSpectator₁, lotkaVolterraSpectator₂]

/-- Definitional expansion of `lotkaVolterraBivector`. -/
theorem lotkaVolterraBivector_def :
    lotkaVolterraBivector =
      wedgeVectorFields ![lotkaVolterraGamma, lotkaVolterraSpectator₁] +
        wedgeVectorFields ![lotkaVolterraGamma, lotkaVolterraEuler] +
        wedgeVectorFields ![lotkaVolterraSpectator₁, lotkaVolterraSpectator₂] := by
  rfl

@[simp]
private lemma vfd_lotkaVolterraGamma_coordFun (k : Fin 6) :
    vectorFieldDerivation lotkaVolterraGamma (coordFun 6 k) =
      ∑ i : Fin 4,
        if k = Fin.castAdd 2 i then lotkaVolterraComp i else 0 := by
  rw [lotkaVolterraGamma_def, Fin.sum_univ_four, lv_vfd_add_vf, lv_vfd_add_vf, lv_vfd_add_vf]
  simp only [lv_vfd_smul_smooth, vectorFieldDerivation_coordVec_coordFun]
  rw [Fin.sum_univ_four]
  split_ifs <;> simp

@[simp]
private lemma vfd_lotkaVolterraEuler_coordFun (k : Fin 6) :
    vectorFieldDerivation lotkaVolterraEuler (coordFun 6 k) =
      ∑ i : Fin 4,
        if k = Fin.castAdd 2 i then coordFun 6 (Fin.castAdd 2 i) else 0 := by
  rw [lotkaVolterraEuler_def, Fin.sum_univ_four, lv_vfd_add_vf, lv_vfd_add_vf, lv_vfd_add_vf]
  simp only [lv_vfd_smul_smooth, vectorFieldDerivation_coordVec_coordFun]
  rw [Fin.sum_univ_four]
  split_ifs <;> simp

private lemma lv_castAdd_zero : (Fin.castAdd 2 (0 : Fin 4) : Fin 6) = 0 := rfl
private lemma lv_castAdd_one : (Fin.castAdd 2 (1 : Fin 4) : Fin 6) = 1 := rfl
private lemma lv_castAdd_two : (Fin.castAdd 2 (2 : Fin 4) : Fin 6) = 2 := rfl
private lemma lv_castAdd_three : (Fin.castAdd 2 (3 : Fin 4) : Fin 6) = 3 := rfl

/-- The sum `h_Σ = x₀ + x₁ + x₂ + x₃` is a constant of motion of `lotkaVolterraGamma`. -/
theorem isConstantOfMotion_lotkaVolterraGamma_sum :
    IsConstantOfMotion lotkaVolterraGamma lotkaVolterraSumIntegral := by
  change vectorFieldDerivation lotkaVolterraGamma lotkaVolterraSumIntegral = 0
  rw [lotkaVolterraSumIntegral_def]
  simp only [lv_vfd_fun_add, vfd_lotkaVolterraGamma_coordFun, Fin.sum_univ_four]
  ext x
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_zero, Pi.add_apply, Pi.zero_apply,
    lv_castAdd_zero, lv_castAdd_one, lv_castAdd_two, lv_castAdd_three, ↓reduceIte,
    lotkaVolterraComp_zero, lotkaVolterraComp_one, lotkaVolterraComp_two,
    lotkaVolterraComp_three, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply,
    Pi.mul_apply, coordFun_apply]
  simp only [Fin.reduceEq, ↓reduceIte, ContMDiffMap.coe_zero, Pi.zero_apply]
  ring

/-- The product `h_𝒩 = x₀ x₁ x₂ x₃` is a constant of motion of `lotkaVolterraGamma`, and
consequently `Γ(log h_𝒩) = Γ(h_𝒩) / h_𝒩 = 0` wherever `x₀ x₁ x₂ x₃ ≠ 0`. -/
theorem isConstantOfMotion_lotkaVolterraGamma_prod :
    IsConstantOfMotion lotkaVolterraGamma lotkaVolterraProdIntegral := by
  change vectorFieldDerivation lotkaVolterraGamma lotkaVolterraProdIntegral = 0
  rw [lotkaVolterraProdIntegral_def]
  simp only [lv_vfd_fun_mul, vfd_lotkaVolterraGamma_coordFun, Fin.sum_univ_four]
  ext x
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_zero, Pi.add_apply,
    Pi.mul_apply, Pi.zero_apply, lv_castAdd_zero, lv_castAdd_one, lv_castAdd_two,
    lv_castAdd_three, ↓reduceIte, lotkaVolterraComp_zero, lotkaVolterraComp_one,
    lotkaVolterraComp_two, lotkaVolterraComp_three, ContMDiffMap.coe_sub, Pi.sub_apply,
    coordFun_apply]
  simp only [Fin.reduceEq, ↓reduceIte, ContMDiffMap.coe_zero, Pi.zero_apply]
  ring

/-- On the open positive orthant `{x : Fin 6 → ℝ | ∀ i : Fin 4, 0 < x (Fin.castAdd 2 i)}`, the
logarithmic first integral `log (x₀ x₁ x₂ x₃)` has vanishing directional derivative along
`lotkaVolterraGamma`: `Γ(log h_𝒩) = 0` (`main.tex:986`). -/
theorem fderiv_log_lotkaVolterraProdIntegral_eq_zero (x : Fin 6 → ℝ)
    (hx : ∀ i : Fin 4, 0 < x (Fin.castAdd 2 i)) :
    fderiv ℝ (fun y ↦ Real.log (lotkaVolterraProdIntegral y)) x
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (lotkaVolterraGamma x)) = 0 := by
  have hprod_pos : 0 < lotkaVolterraProdIntegral x := by
    rw [lotkaVolterraProdIntegral_def]
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, coordFun_apply]
    exact mul_pos (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)) (hx 3)
  have hdiff_p : DifferentiableAt ℝ (lotkaVolterraProdIntegral : (Fin 6 → ℝ) → ℝ) x :=
    ((contMDiff_iff_contDiff.mp lotkaVolterraProdIntegral.contMDiff).differentiable
      (by simp)).differentiableAt
  have hlog : HasFDerivAt (fun y ↦ Real.log (lotkaVolterraProdIntegral y))
      ((ContinuousLinearMap.toSpanSingleton ℝ (lotkaVolterraProdIntegral x)⁻¹).comp
        (fderiv ℝ (lotkaVolterraProdIntegral : (Fin 6 → ℝ) → ℝ) x)) x :=
    (Real.hasDerivAt_log hprod_pos.ne').hasFDerivAt.comp x hdiff_p.hasFDerivAt
  rw [hlog.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  have hzero : fderiv ℝ (lotkaVolterraProdIntegral : (Fin 6 → ℝ) → ℝ) x
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (lotkaVolterraGamma x)) = 0 := by
    have hv := DFunLike.congr_fun isConstantOfMotion_lotkaVolterraGamma_prod x
    change vectorFieldDerivation lotkaVolterraGamma lotkaVolterraProdIntegral x = 0 at hv
    rwa [ContMDiffSection.vectorFieldDerivation_apply_apply,
      TauCeti.mvfderiv_eq_fderiv_apply] at hv
  rw [hzero, zero_mul]

private lemma lv_vfd_gamma_coord_eval :
    vectorFieldDerivation lotkaVolterraGamma (coordFun 6 0) = lotkaVolterraComp 0 ∧
      vectorFieldDerivation lotkaVolterraGamma (coordFun 6 1) = lotkaVolterraComp 1 ∧
      vectorFieldDerivation lotkaVolterraGamma (coordFun 6 2) = lotkaVolterraComp 2 ∧
      vectorFieldDerivation lotkaVolterraGamma (coordFun 6 3) = lotkaVolterraComp 3 ∧
      vectorFieldDerivation lotkaVolterraGamma (coordFun 6 4) = 0 ∧
      vectorFieldDerivation lotkaVolterraGamma (coordFun 6 5) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [vfd_lotkaVolterraGamma_coordFun, Fin.sum_univ_four,
        lv_castAdd_zero, lv_castAdd_one, lv_castAdd_two, lv_castAdd_three]
      simp

private lemma lv_vfd_euler_coord_eval :
    vectorFieldDerivation lotkaVolterraEuler (coordFun 6 0) = coordFun 6 0 ∧
      vectorFieldDerivation lotkaVolterraEuler (coordFun 6 1) = coordFun 6 1 ∧
      vectorFieldDerivation lotkaVolterraEuler (coordFun 6 2) = coordFun 6 2 ∧
      vectorFieldDerivation lotkaVolterraEuler (coordFun 6 3) = coordFun 6 3 ∧
      vectorFieldDerivation lotkaVolterraEuler (coordFun 6 4) = 0 ∧
      vectorFieldDerivation lotkaVolterraEuler (coordFun 6 5) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [vfd_lotkaVolterraEuler_coordFun, Fin.sum_univ_four,
        lv_castAdd_zero, lv_castAdd_one, lv_castAdd_two, lv_castAdd_three]
      simp

/-- Action of `Γ`, `Y₁`, `Y₂`, and `X_s` on the Hamiltonian `h_Σ`:
`Γ(h_Σ) = Y₁(h_Σ) = Y₂(h_Σ) = 0` and `X_s(h_Σ) = h_Σ`. -/
theorem deriv_lotkaVolterraSumIntegral :
    vectorFieldDerivation lotkaVolterraGamma lotkaVolterraSumIntegral = 0 ∧
      vectorFieldDerivation lotkaVolterraSpectator₁ lotkaVolterraSumIntegral = 0 ∧
      vectorFieldDerivation lotkaVolterraSpectator₂ lotkaVolterraSumIntegral = 0 ∧
      vectorFieldDerivation lotkaVolterraEuler lotkaVolterraSumIntegral =
        lotkaVolterraSumIntegral := by
  refine ⟨isConstantOfMotion_lotkaVolterraGamma_sum, ?_, ?_, ?_⟩
  · rw [lotkaVolterraSpectator₁_def, lotkaVolterraSumIntegral_def]
    simp only [lv_vfd_fun_add, vectorFieldDerivation_coordVec_coordFun]
    ext x
    simp
  · rw [lotkaVolterraSpectator₂_def, lotkaVolterraSumIntegral_def]
    simp only [lv_vfd_fun_add, vectorFieldDerivation_coordVec_coordFun]
    ext x
    simp
  · rw [lotkaVolterraSumIntegral_def, lv_vfd_fun_add, lv_vfd_fun_add, lv_vfd_fun_add,
      lv_vfd_euler_coord_eval.1, lv_vfd_euler_coord_eval.2.1,
      lv_vfd_euler_coord_eval.2.2.1, lv_vfd_euler_coord_eval.2.2.2.1]

/-- The cyclic Lotka–Volterra vector field `lotkaVolterraGamma` is nonzero on `ℝ⁶`. -/
theorem lotkaVolterraGamma_ne_zero : lotkaVolterraGamma ≠ 0 := by
  intro h0
  have hcoord := DFunLike.congr_fun
    (congrArg (fun V : SmoothVec6 ↦ vectorFieldDerivation V (coordFun 6 0)) h0)
    ![1, 2, 1, 0, 0, 0]
  rw [lv_vfd_gamma_coord_eval.1, map_zero, zero_apply, lotkaVolterraComp_zero] at hcoord
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply,
    coordFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcoord
  norm_num at hcoord

/-- **Non-vanishing scaling bracket (`main.tex:991`)**: the Euler scaling vector field `X_s` and the
quadratic Lotka–Volterra field `Γ` do **not** commute; rather, `[X_s, Γ] = Γ ≠ 0`. -/
theorem mlieBracket_lotkaVolterraEuler_gamma :
    VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) lotkaVolterraEuler lotkaVolterraGamma =
      ⇑lotkaVolterraGamma := by
  rw [mlieBracket_eq_iff_forall_coordFun]
  intro k
  fin_cases k
  · change vectorFieldDerivation lotkaVolterraEuler
        (vectorFieldDerivation lotkaVolterraGamma (coordFun 6 0)) -
      vectorFieldDerivation lotkaVolterraGamma
        (vectorFieldDerivation lotkaVolterraEuler (coordFun 6 0)) =
      vectorFieldDerivation lotkaVolterraGamma (coordFun 6 0)
    rw [lv_vfd_gamma_coord_eval.1, lv_vfd_euler_coord_eval.1, lotkaVolterraComp_zero,
      lv_vfd_fun_mul, lv_vfd_fun_sub, lv_vfd_euler_coord_eval.1,
      lv_vfd_euler_coord_eval.2.1, lv_vfd_euler_coord_eval.2.2.2.1, lv_vfd_gamma_coord_eval.1,
      lotkaVolterraComp_zero]
    ext x
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.sub_apply,
      Pi.add_apply, Pi.mul_apply]
    ring
  · change vectorFieldDerivation lotkaVolterraEuler
        (vectorFieldDerivation lotkaVolterraGamma (coordFun 6 1)) -
      vectorFieldDerivation lotkaVolterraGamma
        (vectorFieldDerivation lotkaVolterraEuler (coordFun 6 1)) =
      vectorFieldDerivation lotkaVolterraGamma (coordFun 6 1)
    rw [lv_vfd_gamma_coord_eval.2.1, lv_vfd_euler_coord_eval.2.1, lotkaVolterraComp_one,
      lv_vfd_fun_mul, lv_vfd_fun_sub, lv_vfd_euler_coord_eval.1,
      lv_vfd_euler_coord_eval.2.1, lv_vfd_euler_coord_eval.2.2.1, lv_vfd_gamma_coord_eval.2.1,
      lotkaVolterraComp_one]
    ext x
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.sub_apply,
      Pi.add_apply, Pi.mul_apply]
    ring
  · change vectorFieldDerivation lotkaVolterraEuler
        (vectorFieldDerivation lotkaVolterraGamma (coordFun 6 2)) -
      vectorFieldDerivation lotkaVolterraGamma
        (vectorFieldDerivation lotkaVolterraEuler (coordFun 6 2)) =
      vectorFieldDerivation lotkaVolterraGamma (coordFun 6 2)
    rw [lv_vfd_gamma_coord_eval.2.2.1, lv_vfd_euler_coord_eval.2.2.1, lotkaVolterraComp_two,
      lv_vfd_fun_mul, lv_vfd_fun_sub, lv_vfd_euler_coord_eval.2.1,
      lv_vfd_euler_coord_eval.2.2.1, lv_vfd_euler_coord_eval.2.2.2.1,
      lv_vfd_gamma_coord_eval.2.2.1, lotkaVolterraComp_two]
    ext x
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.sub_apply,
      Pi.add_apply, Pi.mul_apply]
    ring
  · change vectorFieldDerivation lotkaVolterraEuler
        (vectorFieldDerivation lotkaVolterraGamma (coordFun 6 3)) -
      vectorFieldDerivation lotkaVolterraGamma
        (vectorFieldDerivation lotkaVolterraEuler (coordFun 6 3)) =
      vectorFieldDerivation lotkaVolterraGamma (coordFun 6 3)
    rw [lv_vfd_gamma_coord_eval.2.2.2.1, lv_vfd_euler_coord_eval.2.2.2.1,
      lotkaVolterraComp_three, lv_vfd_fun_mul, lv_vfd_fun_sub, lv_vfd_euler_coord_eval.1,
      lv_vfd_euler_coord_eval.2.2.1, lv_vfd_euler_coord_eval.2.2.2.1,
      lv_vfd_gamma_coord_eval.2.2.2.1, lotkaVolterraComp_three]
    ext x
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.sub_apply,
      Pi.add_apply, Pi.mul_apply]
    ring
  · change vectorFieldDerivation lotkaVolterraEuler
        (vectorFieldDerivation lotkaVolterraGamma (coordFun 6 4)) -
      vectorFieldDerivation lotkaVolterraGamma
        (vectorFieldDerivation lotkaVolterraEuler (coordFun 6 4)) =
      vectorFieldDerivation lotkaVolterraGamma (coordFun 6 4)
    rw [lv_vfd_gamma_coord_eval.2.2.2.2.1, lv_vfd_euler_coord_eval.2.2.2.2.1, map_zero,
      map_zero, sub_self]
  · change vectorFieldDerivation lotkaVolterraEuler
        (vectorFieldDerivation lotkaVolterraGamma (coordFun 6 5)) -
      vectorFieldDerivation lotkaVolterraGamma
        (vectorFieldDerivation lotkaVolterraEuler (coordFun 6 5)) =
      vectorFieldDerivation lotkaVolterraGamma (coordFun 6 5)
    rw [lv_vfd_gamma_coord_eval.2.2.2.2.2, lv_vfd_euler_coord_eval.2.2.2.2.2, map_zero,
      map_zero, sub_self]

/-- Pairing `Γ ∧ X_s` with `(df, dh_Σ)` yields `+h_Σ Γ(f)`, whereas pairing with `(dh_Σ, df)`
yields `-h_Σ Γ(f)` (`main.tex:993`). -/
theorem bracket_lotkaVolterraGamma_euler (f : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) :
    (wedgeVectorFields ![lotkaVolterraGamma, lotkaVolterraEuler]).bracket
        ![lotkaVolterraSumIntegral, f] =
      -(lotkaVolterraSumIntegral * vectorFieldDerivation lotkaVolterraGamma f) := by
  ext x
  rw [bracket_wedgeVectorFields_apply, Matrix.det_fin_two, ContMDiffMap.coe_neg,
    ContMDiffMap.coe_mul, Pi.neg_apply, Pi.mul_apply]
  have h1 := DFunLike.congr_fun deriv_lotkaVolterraSumIntegral.1 x
  have h4 := DFunLike.congr_fun deriv_lotkaVolterraSumIntegral.2.2.2 x
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show vectorFieldDerivation lotkaVolterraGamma lotkaVolterraSumIntegral x = 0 from h1,
    show vectorFieldDerivation lotkaVolterraEuler lotkaVolterraSumIntegral x =
      lotkaVolterraSumIntegral x from h4]
  ring

/-- The spectator vector fields `Y₁, Y₂` commute with `Γ`, `X_s`, and each other
(`main.tex:1009`). -/
theorem mlieBracket_lotkaVolterraSpectators :
    VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) lotkaVolterraSpectator₁ lotkaVolterraGamma = 0 ∧
      VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) lotkaVolterraSpectator₂ lotkaVolterraGamma = 0 ∧
      VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) lotkaVolterraSpectator₁ lotkaVolterraEuler = 0 ∧
      VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) lotkaVolterraSpectator₂ lotkaVolterraEuler = 0 ∧
      VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ)
        lotkaVolterraSpectator₁ lotkaVolterraSpectator₂ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, mlieBracket_coordVec 6 4 5⟩ <;>
    rw [mlieBracket_eq_zero_iff_forall_coordFun] <;>
    intro k <;>
    simp only [lotkaVolterraSpectator₁_def, lotkaVolterraSpectator₂_def,
      vfd_lotkaVolterraGamma_coordFun, vfd_lotkaVolterraEuler_coordFun, Fin.sum_univ_four,
      map_add]
  all_goals
    · ext x
      fin_cases k <;>
        simp [lotkaVolterraComp_zero, lotkaVolterraComp_one, lotkaVolterraComp_two,
          lotkaVolterraComp_three]

/-- Explicit off-diagonal quadratic-cubic coefficients `B_{ij} = Γᵢ xⱼ - Γⱼ xᵢ` (`0 ≤ i < j < 4`)
appearing in the coordinate expansion of `lotkaVolterraBivector` (`main.tex:1037-1042`). -/
def lotkaVolterraB (i j : Fin 4) : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯ :=
  lotkaVolterraComp i * coordFun 6 (Fin.castAdd 2 j) -
    lotkaVolterraComp j * coordFun 6 (Fin.castAdd 2 i)

/-- Explicit polynomial formulas (`main.tex:1037-1042`) for the six coefficients `B_{ij}`
(`0 ≤ i < j < 4`). -/
theorem lotkaVolterraB_formulas :
    lotkaVolterraB 0 1 = coordFun 6 0 * coordFun 6 1 *
        (coordFun 6 0 + coordFun 6 1 - coordFun 6 2 - coordFun 6 3) ∧
      lotkaVolterraB 0 2 =
        (2 : ℝ) • (coordFun 6 0 * coordFun 6 2 * (coordFun 6 1 - coordFun 6 3)) ∧
      lotkaVolterraB 0 3 = coordFun 6 0 * coordFun 6 3 *
        (-coordFun 6 0 + coordFun 6 1 + coordFun 6 2 - coordFun 6 3) ∧
      lotkaVolterraB 1 2 = coordFun 6 1 * coordFun 6 2 *
        (-coordFun 6 0 + coordFun 6 1 + coordFun 6 2 - coordFun 6 3) ∧
      lotkaVolterraB 1 3 =
        (2 : ℝ) • (coordFun 6 1 * coordFun 6 3 * (coordFun 6 2 - coordFun 6 0)) ∧
      lotkaVolterraB 2 3 = coordFun 6 2 * coordFun 6 3 *
        (-coordFun 6 0 - coordFun 6 1 + coordFun 6 2 + coordFun 6 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext x
      simp only [lotkaVolterraB, lv_castAdd_zero, lv_castAdd_one, lv_castAdd_two, lv_castAdd_three,
        lotkaVolterraComp_zero, lotkaVolterraComp_one, lotkaVolterraComp_two,
        lotkaVolterraComp_three, ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
        ContMDiffMap.coe_neg, ContMDiffMap.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul, coordFun_apply]
      ring

private lemma lv_smul_wedge_two (g : SmoothFun6) (U V : SmoothVec6) :
    g • wedgeVectorFields ![U, V] = wedgeVectorFields ![g • U, V] := by
  ext x
  rw [coe_smul_smooth, wedgeVectorFields_apply, wedgeVectorFields_apply]
  have h1 : (fun j : Fin 2 ↦ (![g • U, V] : Fin 2 → SmoothVec6) j x) =
      Function.update (![U x, V x] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x) 0 (g x • U x) := by
    ext j; fin_cases j <;> simp
  have h2 : (fun j : Fin 2 ↦ (![U, V] : Fin 2 → SmoothVec6) j x) =
      Function.update (![U x, V x] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x) 0 (U x) := by
    ext j; fin_cases j <;> rfl
  rw [h1, h2, (exteriorPower.ιMulti ℝ 2).map_update_smul]

private lemma lv_wedge_two_add_left (U₁ U₂ V : SmoothVec6) :
    wedgeVectorFields ![U₁ + U₂, V] =
      wedgeVectorFields ![U₁, V] + wedgeVectorFields ![U₂, V] := by
  ext x
  rw [coe_add, wedgeVectorFields_apply, wedgeVectorFields_apply, wedgeVectorFields_apply]
  have h12 : (fun j : Fin 2 ↦ (![U₁ + U₂, V] : Fin 2 → SmoothVec6) j x) =
      Function.update (![U₁ x, V x] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x) 0
        (U₁ x + U₂ x) := by
    ext j; fin_cases j <;> simp
  have h1 : (fun j : Fin 2 ↦ (![U₁, V] : Fin 2 → SmoothVec6) j x) =
      Function.update (![U₁ x, V x] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x) 0 (U₁ x) := by
    ext j; fin_cases j <;> rfl
  have h2 : (fun j : Fin 2 ↦ (![U₂, V] : Fin 2 → SmoothVec6) j x) =
      Function.update (![U₁ x, V x] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x) 0 (U₂ x) := by
    ext j; fin_cases j <;> rfl
  rw [h12, h1, h2, ← (exteriorPower.ιMulti ℝ 2).map_update_add]

private lemma lv_wedge_two_add_right (U V₁ V₂ : SmoothVec6) :
    wedgeVectorFields ![U, V₁ + V₂] =
      wedgeVectorFields ![U, V₁] + wedgeVectorFields ![U, V₂] := by
  ext x
  rw [coe_add, wedgeVectorFields_apply, wedgeVectorFields_apply, wedgeVectorFields_apply]
  have h12 : (fun j : Fin 2 ↦ (![U, V₁ + V₂] : Fin 2 → SmoothVec6) j x) =
      Function.update (![U x, V₁ x] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x) 1
        (V₁ x + V₂ x) := by
    ext j; fin_cases j <;> simp
  have h1 : (fun j : Fin 2 ↦ (![U, V₁] : Fin 2 → SmoothVec6) j x) =
      Function.update (![U x, V₁ x] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x) 1 (V₁ x) := by
    ext j; fin_cases j <;> rfl
  have h2 : (fun j : Fin 2 ↦ (![U, V₂] : Fin 2 → SmoothVec6) j x) =
      Function.update (![U x, V₁ x] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x) 1 (V₂ x) := by
    ext j; fin_cases j <;> rfl
  rw [h12, h1, h2, ← (exteriorPower.ιMulti ℝ 2).map_update_add]

private lemma lv_wedge_two_smul_right (U V : SmoothVec6) (g : SmoothFun6) :
    wedgeVectorFields ![U, g • V] = g • wedgeVectorFields ![U, V] := by
  ext x
  rw [coe_smul_smooth, wedgeVectorFields_apply, wedgeVectorFields_apply]
  have h1 : (fun j : Fin 2 ↦ (![U, g • V] : Fin 2 → SmoothVec6) j x) =
      Function.update (![U x, V x] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x) 1 (g x • V x) := by
    ext j; fin_cases j <;> simp
  have h2 : (fun j : Fin 2 ↦ (![U, V] : Fin 2 → SmoothVec6) j x) =
      Function.update (![U x, V x] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x) 1 (V x) := by
    ext j; fin_cases j <;> rfl
  rw [h1, h2, (exteriorPower.ιMulti ℝ 2).map_update_smul]

private lemma lv_wedge_two_skew (U V : SmoothVec6) :
    wedgeVectorFields ![V, U] = -wedgeVectorFields ![U, V] := by
  ext x
  rw [coe_neg, wedgeVectorFields_apply, wedgeVectorFields_apply]
  have hsw : (fun j : Fin 2 ↦ (![V, U] : Fin 2 → SmoothVec6) j x) =
      (fun j : Fin 2 ↦ (![U, V] : Fin 2 → SmoothVec6) j x) ∘ Equiv.swap 0 1 := by
    ext j; fin_cases j <;> rfl
  rw [hsw, (exteriorPower.ιMulti ℝ 2).map_perm,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp

private lemma lv_wedge_two_self (U : SmoothVec6) :
    wedgeVectorFields ![U, U] = 0 := by
  ext x
  rw [coe_zero_apply, wedgeVectorFields_apply]
  exact congrArg Subtype.val
    ((exteriorPower.ιMulti ℝ 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide))

private lemma lv_wedge_two_sum_left {ι : Type*} (s : Finset ι) (U : ι → SmoothVec6)
    (V : SmoothVec6) :
    wedgeVectorFields ![∑ i ∈ s, U i, V] = ∑ i ∈ s, wedgeVectorFields ![U i, V] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    ext x
    rw [coe_zero_apply, wedgeVectorFields_apply]
    have hz : (fun j : Fin 2 ↦ (![(0 : SmoothVec6), V] : Fin 2 → SmoothVec6) j x) 0 = 0 := by
      simp
    exact congrArg Subtype.val ((exteriorPower.ιMulti ℝ 2).map_coord_zero 0 hz)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lv_wedge_two_add_left, ih]

private lemma lv_wedge_two_sum_right {ι : Type*} (s : Finset ι) (U : SmoothVec6)
    (V : ι → SmoothVec6) :
    wedgeVectorFields ![U, ∑ i ∈ s, V i] = ∑ i ∈ s, wedgeVectorFields ![U, V i] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    ext x
    rw [coe_zero_apply, wedgeVectorFields_apply]
    have hz : (fun j : Fin 2 ↦ (![U, (0 : SmoothVec6)] : Fin 2 → SmoothVec6) j x) 1 = 0 := by
      simp
    exact congrArg Subtype.val ((exteriorPower.ιMulti ℝ 2).map_coord_zero 1 hz)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lv_wedge_two_add_right, ih]

/-- Full coordinate expansion of `lotkaVolterraBivector` (`main.tex:1022-1028`):
`𝒩 = ∑_{i<4} Γᵢ ∂_{xᵢ} ∧ ∂_{y₁} + ∑_{i<j<4} B_{ij} ∂_{xᵢ} ∧ ∂_{xⱼ} + ∂_{y₁} ∧ ∂_{y₂}`. -/
theorem lotkaVolterraBivector_eq_coord_sum :
    lotkaVolterraBivector =
      (∑ i : Fin 4,
        lotkaVolterraComp i • wedgeVectorFields ![coordVec 6 (Fin.castAdd 2 i), coordVec 6 4]) +
      (∑ i : Fin 4, ∑ j : Fin 4,
        if i < j then
          lotkaVolterraB i j •
            wedgeVectorFields ![coordVec 6 (Fin.castAdd 2 i), coordVec 6 (Fin.castAdd 2 j)]
        else 0) +
      wedgeVectorFields ![coordVec 6 4, coordVec 6 5] := by
  have h1 : wedgeVectorFields ![lotkaVolterraGamma, lotkaVolterraSpectator₁] =
      ∑ i : Fin 4,
        lotkaVolterraComp i • wedgeVectorFields ![coordVec 6 (Fin.castAdd 2 i), coordVec 6 4] := by
    rw [lotkaVolterraGamma_def, lotkaVolterraSpectator₁_def, lv_wedge_two_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← lv_smul_wedge_two]
  have h2 : wedgeVectorFields ![lotkaVolterraGamma, lotkaVolterraEuler] =
      ∑ i : Fin 4, ∑ j : Fin 4,
        if i < j then
          lotkaVolterraB i j •
            wedgeVectorFields ![coordVec 6 (Fin.castAdd 2 i), coordVec 6 (Fin.castAdd 2 j)]
        else 0 := by
    rw [lotkaVolterraGamma_def, lotkaVolterraEuler_def, lv_wedge_two_sum_left]
    simp_rw [lv_wedge_two_sum_right, ← lv_smul_wedge_two, lv_wedge_two_smul_right, smul_smul]
    rw [Fin.sum_univ_four]
    simp_rw [Fin.sum_univ_four]
    have hlt00 : ¬ ((0 : Fin 4) < 0) := by decide
    have hlt01 : (0 : Fin 4) < 1 := by decide
    have hlt02 : (0 : Fin 4) < 2 := by decide
    have hlt03 : (0 : Fin 4) < 3 := by decide
    have hlt10 : ¬ ((1 : Fin 4) < 0) := by decide
    have hlt11 : ¬ ((1 : Fin 4) < 1) := by decide
    have hlt12 : (1 : Fin 4) < 2 := by decide
    have hlt13 : (1 : Fin 4) < 3 := by decide
    have hlt20 : ¬ ((2 : Fin 4) < 0) := by decide
    have hlt21 : ¬ ((2 : Fin 4) < 1) := by decide
    have hlt22 : ¬ ((2 : Fin 4) < 2) := by decide
    have hlt23 : (2 : Fin 4) < 3 := by decide
    have hlt30 : ¬ ((3 : Fin 4) < 0) := by decide
    have hlt31 : ¬ ((3 : Fin 4) < 1) := by decide
    have hlt32 : ¬ ((3 : Fin 4) < 2) := by decide
    have hlt33 : ¬ ((3 : Fin 4) < 3) := by decide
    simp only [hlt00, hlt01, hlt02, hlt03, hlt10, hlt11, hlt12, hlt13, hlt20, hlt21, hlt22, hlt23,
      hlt30, hlt31, hlt32, hlt33, ite_true, ite_false, add_zero, zero_add]
    rw [lv_castAdd_zero, lv_castAdd_one, lv_castAdd_two, lv_castAdd_three]
    simp only [lv_wedge_two_self, smul_zero, add_zero, zero_add,
      lv_wedge_two_skew (coordVec 6 0) (coordVec 6 1),
      lv_wedge_two_skew (coordVec 6 0) (coordVec 6 2),
      lv_wedge_two_skew (coordVec 6 0) (coordVec 6 3),
      lv_wedge_two_skew (coordVec 6 1) (coordVec 6 2),
      lv_wedge_two_skew (coordVec 6 1) (coordVec 6 3),
      lv_wedge_two_skew (coordVec 6 2) (coordVec 6 3),
      smul_neg, lotkaVolterraB]
    simp only [lv_castAdd_zero, lv_castAdd_one, lv_castAdd_two, lv_castAdd_three, sub_smul]
    abel
  rw [lotkaVolterraBivector_def, h1, h2, lotkaVolterraSpectator₁_def, lotkaVolterraSpectator₂_def]

private lemma lv_schoutenBracket_swap_zero {P Q : SmoothMultivector 𝓘(ℝ, Fin 6 → ℝ) (Fin 6 → ℝ) 2}
    (h : P.schoutenBracket Q = 0) : Q.schoutenBracket P = 0 := by
  rw [schoutenBracket_skew P Q, h, smul_zero]

private lemma lv_schoutenBracket_wedge_comm_zero (U₁ U₂ V₁ V₂ : SmoothVec6)
    (h11 : VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) U₁ V₁ = 0)
    (h12 : VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) U₁ V₂ = 0)
    (h21 : VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) U₂ V₁ = 0)
    (h22 : VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) U₂ V₂ = 0) :
    (wedgeVectorFields ![U₁, U₂]).schoutenBracket (wedgeVectorFields ![V₁, V₂]) = 0 := by
  refine schoutenBracket_wedgeVectorFields_eq_zero ![U₁, U₂] ![V₁, V₂] fun a b ↦ ?_
  fin_cases a <;> fin_cases b
  · exact h11
  · exact h12
  · exact h21
  · exact h22

private lemma mlieBracket_lotkaVolterraGamma_euler :
    VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) lotkaVolterraGamma lotkaVolterraEuler =
      ⇑(-lotkaVolterraGamma) := by
  rw [mlieBracket_eq_iff_forall_coordFun]
  intro k
  have hg := (mlieBracket_eq_iff_forall_coordFun lotkaVolterraEuler lotkaVolterraGamma
    lotkaVolterraGamma).mp mlieBracket_lotkaVolterraEuler_gamma k
  have hneg : vectorFieldDerivation (-lotkaVolterraGamma) (coordFun 6 k) =
      -vectorFieldDerivation lotkaVolterraGamma (coordFun 6 k) := by
    ext x
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffSection.coe_neg,
      Pi.neg_apply, map_neg, ContMDiffMap.coe_neg, Pi.neg_apply,
      ← ContMDiffSection.vectorFieldDerivation_apply_apply]
  rw [hneg]
  ext x
  have hx := DFunLike.congr_fun hg x
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, Pi.sub_apply, Pi.neg_apply] at hx ⊢
  linarith

private lemma lv_schoutenBracket_gamma_spectator_gamma_euler :
    (wedgeVectorFields ![lotkaVolterraGamma, lotkaVolterraSpectator₁]).schoutenBracket
      (wedgeVectorFields ![lotkaVolterraGamma, lotkaVolterraEuler]) = 0 := by
  rw [schoutenBracket_wedgeVectorFields]
  have h10 : VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ)
      lotkaVolterraSpectator₁ lotkaVolterraGamma = 0 :=
    mlieBracket_lotkaVolterraSpectators.1
  have h11 : VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ)
      lotkaVolterraSpectator₁ lotkaVolterraEuler = 0 :=
    mlieBracket_lotkaVolterraSpectators.2.2.1
  have hterm (a b : Fin 2) :
      ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) •
        wedgeVectorFields
          (Fin.cons ⟨VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ)
              (![lotkaVolterraGamma, lotkaVolterraSpectator₁] a)
              (![lotkaVolterraGamma, lotkaVolterraEuler] b),
              contMDiff_mlieBracket
                (![lotkaVolterraGamma, lotkaVolterraSpectator₁] a).contMDiff
                (![lotkaVolterraGamma, lotkaVolterraEuler] b).contMDiff⟩
            (Fin.append (a.removeNth ![lotkaVolterraGamma, lotkaVolterraSpectator₁])
              (b.removeNth ![lotkaVolterraGamma, lotkaVolterraEuler]))) = 0 := by
    let bracketVec : SmoothVec6 :=
      ⟨VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ)
          (![lotkaVolterraGamma, lotkaVolterraSpectator₁] a)
          (![lotkaVolterraGamma, lotkaVolterraEuler] b),
        contMDiff_mlieBracket
          (![lotkaVolterraGamma, lotkaVolterraSpectator₁] a).contMDiff
          (![lotkaVolterraGamma, lotkaVolterraEuler] b).contMDiff⟩
    let W : Fin 3 → SmoothVec6 :=
      Fin.cons bracketVec
        (Fin.append (a.removeNth ![lotkaVolterraGamma, lotkaVolterraSpectator₁])
          (b.removeNth ![lotkaVolterraGamma, lotkaVolterraEuler]))
    change ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) • wedgeVectorFields W = 0
    refine SmoothMultivector.ext (funext fun x ↦ ?_)
    rw [SmoothMultivector.coe_smul_real, SmoothMultivector.coe_zero_apply, wedgeVectorFields_apply]
    let w : Fin 3 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x := fun j ↦ W j x
    change ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) • exteriorPower.ιMulti ℝ 3 w = 0
    fin_cases a <;> fin_cases b
    · have hz : w 0 = 0 := by
        dsimp [w, W, bracketVec]
        simp [VectorField.mlieBracket_self]
      rw [(exteriorPower.ιMulti ℝ 3).map_coord_zero 0 hz, smul_zero]
    · have h01' : VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ)
          lotkaVolterraGamma lotkaVolterraEuler x = -lotkaVolterraGamma x := by
        have hx := congrFun mlieBracket_lotkaVolterraGamma_euler x
        simpa using hx
      have hv0 : w 0 = (-1 : ℝ) • lotkaVolterraGamma x := by
        change bracketVec x = (-1 : ℝ) • lotkaVolterraGamma x
        simp [bracketVec, h01']
      have hv2 : w 2 = lotkaVolterraGamma x := rfl
      have hupd : w = Function.update (Function.update w 0 (lotkaVolterraGamma x)) 0
          ((-1 : ℝ) • lotkaVolterraGamma x) := by
        ext j; by_cases hj : j = 0 <;> simp [hj, hv0]
      rw [hupd, (exteriorPower.ιMulti ℝ 3).map_update_smul, Function.update_idem]
      have hdup : Function.update w 0 (lotkaVolterraGamma x) 0 =
          Function.update w 0 (lotkaVolterraGamma x) 2 := by
        simp [hv2]
      rw [(exteriorPower.ιMulti ℝ 3).map_eq_zero_of_eq _ hdup (by decide), smul_zero, smul_zero]
    · have hz : w 0 = 0 := by
        dsimp [w, W, bracketVec]
        simp [h10]
      rw [(exteriorPower.ιMulti ℝ 3).map_coord_zero 0 hz, smul_zero]
    · have hz : w 0 = 0 := by
        dsimp [w, W, bracketVec]
        simp [h11]
      rw [(exteriorPower.ιMulti ℝ 3).map_coord_zero 0 hz, smul_zero]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1]
  simp

private lemma lv_schoutenBracket_gamma_euler_self :
    (wedgeVectorFields ![lotkaVolterraGamma, lotkaVolterraEuler]).schoutenBracket
      (wedgeVectorFields ![lotkaVolterraGamma, lotkaVolterraEuler]) = 0 := by
  rw [schoutenBracket_wedgeVectorFields]
  have hterm (a b : Fin 2) :
      ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) •
        wedgeVectorFields
          (Fin.cons ⟨VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ)
              (![lotkaVolterraGamma, lotkaVolterraEuler] a)
              (![lotkaVolterraGamma, lotkaVolterraEuler] b),
              contMDiff_mlieBracket
                (![lotkaVolterraGamma, lotkaVolterraEuler] a).contMDiff
                (![lotkaVolterraGamma, lotkaVolterraEuler] b).contMDiff⟩
            (Fin.append (a.removeNth ![lotkaVolterraGamma, lotkaVolterraEuler])
              (b.removeNth ![lotkaVolterraGamma, lotkaVolterraEuler]))) = 0 := by
    let bracketVec : SmoothVec6 :=
      ⟨VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ)
          (![lotkaVolterraGamma, lotkaVolterraEuler] a)
          (![lotkaVolterraGamma, lotkaVolterraEuler] b),
        contMDiff_mlieBracket
          (![lotkaVolterraGamma, lotkaVolterraEuler] a).contMDiff
          (![lotkaVolterraGamma, lotkaVolterraEuler] b).contMDiff⟩
    let W : Fin 3 → SmoothVec6 :=
      Fin.cons bracketVec
        (Fin.append (a.removeNth ![lotkaVolterraGamma, lotkaVolterraEuler])
          (b.removeNth ![lotkaVolterraGamma, lotkaVolterraEuler]))
    change ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) • wedgeVectorFields W = 0
    refine SmoothMultivector.ext (funext fun x ↦ ?_)
    rw [SmoothMultivector.coe_smul_real, SmoothMultivector.coe_zero_apply, wedgeVectorFields_apply]
    let w : Fin 3 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x := fun j ↦ W j x
    change ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) • exteriorPower.ιMulti ℝ 3 w = 0
    fin_cases a <;> fin_cases b
    · have hz : w 0 = 0 := by
        dsimp [w, W, bracketVec]
        simp [VectorField.mlieBracket_self]
      rw [(exteriorPower.ιMulti ℝ 3).map_coord_zero 0 hz, smul_zero]
    · have h01' : VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ)
          lotkaVolterraGamma lotkaVolterraEuler x = -lotkaVolterraGamma x := by
        have hx := congrFun mlieBracket_lotkaVolterraGamma_euler x
        simpa using hx
      have hv0 : w 0 = (-1 : ℝ) • lotkaVolterraGamma x := by
        change bracketVec x = (-1 : ℝ) • lotkaVolterraGamma x
        simp [bracketVec, h01']
      have hv2 : w 2 = lotkaVolterraGamma x := rfl
      have hupd : w = Function.update (Function.update w 0 (lotkaVolterraGamma x)) 0
          ((-1 : ℝ) • lotkaVolterraGamma x) := by
        ext j; by_cases hj : j = 0 <;> simp [hj, hv0]
      rw [hupd, (exteriorPower.ιMulti ℝ 3).map_update_smul, Function.update_idem]
      have hdup : Function.update w 0 (lotkaVolterraGamma x) 0 =
          Function.update w 0 (lotkaVolterraGamma x) 2 := by
        simp [hv2]
      rw [(exteriorPower.ιMulti ℝ 3).map_eq_zero_of_eq _ hdup (by decide), smul_zero, smul_zero]
    · have h10' : VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ)
          lotkaVolterraEuler lotkaVolterraGamma x = lotkaVolterraGamma x :=
        congrFun mlieBracket_lotkaVolterraEuler_gamma x
      have hdup : w 0 = w 1 := by
        change bracketVec x = lotkaVolterraGamma x
        dsimp [bracketVec]
        exact h10'
      rw [(exteriorPower.ιMulti ℝ 3).map_eq_zero_of_eq _ hdup (by decide), smul_zero]
    · have hz : w 0 = 0 := by
        dsimp [w, W, bracketVec]
        simp [VectorField.mlieBracket_self]
      rw [(exteriorPower.ιMulti ℝ 3).map_coord_zero 0 hz, smul_zero]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1]
  simp

/-- The self-Schouten–Nijenhuis bracket `[𝒩, 𝒩]_S` of `lotkaVolterraBivector` vanishes
identically despite `[X_s, Γ] = Γ ≠ 0`, because every non-commuting term contains `Γ ∧ Γ = 0`. -/
theorem schoutenBracket_lotkaVolterraBivector_self :
    lotkaVolterraBivector.schoutenBracket lotkaVolterraBivector = 0 := by
  let P₁ := wedgeVectorFields ![lotkaVolterraGamma, lotkaVolterraSpectator₁]
  let P₂ := wedgeVectorFields ![lotkaVolterraGamma, lotkaVolterraEuler]
  let P₃ := wedgeVectorFields ![lotkaVolterraSpectator₁, lotkaVolterraSpectator₂]
  have hY1G := mlieBracket_lotkaVolterraSpectators.1
  have hY2G := mlieBracket_lotkaVolterraSpectators.2.1
  have hY1E := mlieBracket_lotkaVolterraSpectators.2.2.1
  have hY2E := mlieBracket_lotkaVolterraSpectators.2.2.2.1
  have hY12 := mlieBracket_lotkaVolterraSpectators.2.2.2.2
  have hGY1 := lv_mlieBracket_symm_zero hY1G
  have hGY2 := lv_mlieBracket_symm_zero hY2G
  have hEY1 := lv_mlieBracket_symm_zero hY1E
  have hEY2 := lv_mlieBracket_symm_zero hY2E
  have hY21 := lv_mlieBracket_symm_zero hY12
  have h11 : P₁.schoutenBracket P₁ = 0 :=
    lv_schoutenBracket_wedge_comm_zero _ _ _ _
      VectorField.mlieBracket_self hGY1 hY1G VectorField.mlieBracket_self
  have h12 : P₁.schoutenBracket P₂ = 0 := lv_schoutenBracket_gamma_spectator_gamma_euler
  have h21 : P₂.schoutenBracket P₁ = 0 := lv_schoutenBracket_swap_zero h12
  have h13 : P₁.schoutenBracket P₃ = 0 :=
    lv_schoutenBracket_wedge_comm_zero _ _ _ _ hGY1 hGY2 VectorField.mlieBracket_self hY12
  have h31 : P₃.schoutenBracket P₁ = 0 := lv_schoutenBracket_swap_zero h13
  have h22 : P₂.schoutenBracket P₂ = 0 := lv_schoutenBracket_gamma_euler_self
  have h23 : P₂.schoutenBracket P₃ = 0 :=
    lv_schoutenBracket_wedge_comm_zero _ _ _ _ hGY1 hGY2 hEY1 hEY2
  have h32 : P₃.schoutenBracket P₂ = 0 := lv_schoutenBracket_swap_zero h23
  have h33 : P₃.schoutenBracket P₃ = 0 :=
    lv_schoutenBracket_wedge_comm_zero _ _ _ _
      VectorField.mlieBracket_self hY12 hY21 VectorField.mlieBracket_self
  change (P₁ + P₂ + P₃).schoutenBracket (P₁ + P₂ + P₃) = 0
  rw [schoutenBracket_add_left, schoutenBracket_add_left, schoutenBracket_add_right,
    schoutenBracket_add_right, schoutenBracket_add_right, schoutenBracket_add_right,
    schoutenBracket_add_right, schoutenBracket_add_right,
    h11, h12, h13, h21, h22, h23, h31, h32, h33]
  simp

/-- `lotkaVolterraBivector` defines a generalized `2`-Poisson (Poisson bivector) structure on
`ℝ⁶`. -/
theorem isGeneralizedPoisson_lotkaVolterraBivector :
    lotkaVolterraBivector.IsGeneralizedPoisson :=
  (isGeneralizedPoisson_iff_schoutenBracket_eq_zero (by decide : Odd 1) _).mpr
    schoutenBracket_lotkaVolterraBivector_self

/-- `lotkaVolterraBivector` also satisfies the binary Nambu–Poisson Fundamental Identity on
`ℝ⁶` (since in degree `m = 2`, the binary Fundamental Identity agrees with the Jacobi identity). -/
theorem isNambuPoisson_lotkaVolterraBivector :
    lotkaVolterraBivector.IsNambuPoisson := by
  have hP := (SmoothMultivector.isGeneralizedPoisson_two_iff lotkaVolterraBivector).mp
    isGeneralizedPoisson_lotkaVolterraBivector
  intro f g
  have hbin := hP.jacobi (f 0) (g 0) (g 1)
  have hf : Fin.snoc f (lotkaVolterraBivector.bracket g) =
      ![f 0, lotkaVolterraBivector.bracket g] := by
    ext i; fin_cases i <;> rfl
  have hg : g = ![g 0, g 1] := by ext i; fin_cases i <;> rfl
  have hs0 : Fin.snoc f (g 0) = ![f 0, g 0] := by ext i; fin_cases i <;> rfl
  have hs1 : Fin.snoc f (g 1) = ![f 0, g 1] := by ext i; fin_cases i <;> rfl
  rw [hf, Fin.sum_univ_two]
  have hu0 : Function.update g 0 (lotkaVolterraBivector.bracket (Fin.snoc f (g 0))) =
      ![lotkaVolterraBivector.bracket ![f 0, g 0], g 1] := by
    ext i; fin_cases i <;> simp [hs0]
  have hu1 : Function.update g 1 (lotkaVolterraBivector.bracket (Fin.snoc f (g 1))) =
      ![g 0, lotkaVolterraBivector.bracket ![f 0, g 1]] := by
    ext i; fin_cases i <;> simp [hs1]
  rw [hu0, hu1, hg]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← SmoothMultivector.toBiderivation_apply]
  have hskew (u v) : lotkaVolterraBivector.toBiderivation u v =
      -lotkaVolterraBivector.toBiderivation v u :=
    lotkaVolterraBivector.isAlternatingBiderivation_toBiderivation.skew u v
  ext x
  have hx := DFunLike.congr_fun hbin x
  have hsu1 := DFunLike.congr_fun
    (hskew (g 1) (lotkaVolterraBivector.toBiderivation (f 0) (g 0))) x
  have hsu2 := DFunLike.congr_fun (hskew (g 0) (g 1)) x
  have hsu3 := DFunLike.congr_fun
    (hskew (lotkaVolterraBivector.toBiderivation (g 1) (f 0)) (g 0)) x
  have hsu4 := DFunLike.congr_fun (hskew (g 1) (f 0)) x
  have hmap1 : lotkaVolterraBivector.toBiderivation (g 0)
      (lotkaVolterraBivector.toBiderivation (g 1) (f 0)) x =
      -(lotkaVolterraBivector.toBiderivation (g 0)
        (lotkaVolterraBivector.toBiderivation (f 0) (g 1)) x) := by
    have hneg : lotkaVolterraBivector.toBiderivation (g 0)
        (-lotkaVolterraBivector.toBiderivation (f 0) (g 1)) =
        -lotkaVolterraBivector.toBiderivation (g 0)
          (lotkaVolterraBivector.toBiderivation (f 0) (g 1)) := map_neg _ _
    have hnegx := DFunLike.congr_fun hneg x
    rw [hskew (g 1) (f 0)]
    simpa only [ContMDiffMap.coe_neg, Pi.neg_apply] using hnegx
  have hmap2 : lotkaVolterraBivector.toBiderivation (f 0)
      (lotkaVolterraBivector.toBiderivation (g 0) (g 1)) x =
      -(lotkaVolterraBivector.toBiderivation (f 0)
        (lotkaVolterraBivector.toBiderivation (g 1) (g 0)) x) := by
    have hneg : lotkaVolterraBivector.toBiderivation (f 0)
        (-lotkaVolterraBivector.toBiderivation (g 1) (g 0)) =
        -lotkaVolterraBivector.toBiderivation (f 0)
          (lotkaVolterraBivector.toBiderivation (g 1) (g 0)) := map_neg _ _
    have hnegx := DFunLike.congr_fun hneg x
    rw [hskew (g 0) (g 1)]
    simpa only [ContMDiffMap.coe_neg, Pi.neg_apply] using hnegx
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_zero, Pi.add_apply,
    Pi.neg_apply, Pi.zero_apply] at hx hsu1 hsu3 ⊢
  linarith

private lemma linearIndependent_lotkaVolterra_at_witness :
    let x₀ : Fin 6 → ℝ := ![1, 2, 1, 0, 0, 0]
    LinearIndependent ℝ
      (fun r : Fin 4 ↦
        (![lotkaVolterraGamma, lotkaVolterraSpectator₁, lotkaVolterraSpectator₂,
            lotkaVolterraEuler] : Fin 4 → SmoothVec6) r x₀) := by
  intro x₀
  refine lv_linearIndependent_at_of_coordFun _ x₀ ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  have hcoord (k : Fin 6) :
      g 0 * vectorFieldDerivation lotkaVolterraGamma (coordFun 6 k) x₀ +
        g 1 * vectorFieldDerivation lotkaVolterraSpectator₁ (coordFun 6 k) x₀ +
        g 2 * vectorFieldDerivation lotkaVolterraSpectator₂ (coordFun 6 k) x₀ +
        g 3 * vectorFieldDerivation lotkaVolterraEuler (coordFun 6 k) x₀ = 0 := by
    have h0 := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four, Pi.zero_apply] at h0
    have c0 : (![lotkaVolterraGamma, lotkaVolterraSpectator₁, lotkaVolterraSpectator₂,
        lotkaVolterraEuler] : Fin 4 → SmoothVec6) 0 = lotkaVolterraGamma := rfl
    have c1 : (![lotkaVolterraGamma, lotkaVolterraSpectator₁, lotkaVolterraSpectator₂,
        lotkaVolterraEuler] : Fin 4 → SmoothVec6) 1 = lotkaVolterraSpectator₁ := rfl
    have c2 : (![lotkaVolterraGamma, lotkaVolterraSpectator₁, lotkaVolterraSpectator₂,
        lotkaVolterraEuler] : Fin 4 → SmoothVec6) 2 = lotkaVolterraSpectator₂ := rfl
    have c3 : (![lotkaVolterraGamma, lotkaVolterraSpectator₁, lotkaVolterraSpectator₂,
        lotkaVolterraEuler] : Fin 4 → SmoothVec6) 3 = lotkaVolterraEuler := rfl
    rw [c0, c1, c2, c3] at h0
    linarith
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h4 := hcoord 4
  have h5 := hcoord 5
  have hv4_0 : vectorFieldDerivation lotkaVolterraGamma (coordFun 6 4) x₀ = 0 := by
    rw [vfd_lotkaVolterraGamma_coordFun, Fin.sum_univ_four]
    simp [Fin.castAdd]
  have hv4_3 : vectorFieldDerivation lotkaVolterraEuler (coordFun 6 4) x₀ = 0 := by
    rw [vfd_lotkaVolterraEuler_coordFun, Fin.sum_univ_four]
    simp [Fin.castAdd]
  have hv5_0 : vectorFieldDerivation lotkaVolterraGamma (coordFun 6 5) x₀ = 0 := by
    rw [vfd_lotkaVolterraGamma_coordFun, Fin.sum_univ_four]
    simp [Fin.castAdd]
  have hv5_3 : vectorFieldDerivation lotkaVolterraEuler (coordFun 6 5) x₀ = 0 := by
    rw [vfd_lotkaVolterraEuler_coordFun, Fin.sum_univ_four]
    simp [Fin.castAdd]
  have hv0_0 : vectorFieldDerivation lotkaVolterraGamma (coordFun 6 0) x₀ = 2 := by
    rw [vfd_lotkaVolterraGamma_coordFun, Fin.sum_univ_four]
    simp [Fin.castAdd, x₀]
  have hv1_0 : vectorFieldDerivation lotkaVolterraGamma (coordFun 6 1) x₀ = 0 := by
    rw [vfd_lotkaVolterraGamma_coordFun, Fin.sum_univ_four]
    simp [Fin.castAdd, x₀]
  have hv0_3 : vectorFieldDerivation lotkaVolterraEuler (coordFun 6 0) x₀ = 1 := by
    rw [vfd_lotkaVolterraEuler_coordFun, Fin.sum_univ_four]
    simp [Fin.castAdd, x₀]
  have hv1_3 : vectorFieldDerivation lotkaVolterraEuler (coordFun 6 1) x₀ = 2 := by
    rw [vfd_lotkaVolterraEuler_coordFun, Fin.sum_univ_four]
    simp [Fin.castAdd, x₀]
  simp only [lotkaVolterraSpectator₁_def, lotkaVolterraSpectator₂_def,
    vectorFieldDerivation_coordVec_coordFun, ContMDiffMap.coe_zero, ContMDiffMap.coe_one,
    Pi.zero_apply, Pi.one_apply, mul_zero, mul_one, hv0_0, hv1_0, hv0_3, hv1_3, hv4_0, hv4_3,
    hv5_0, hv5_3, Fin.reduceEq, ↓reduceIte, add_zero, zero_add] at h0 h1 h4 h5
  fin_cases r
  · change g 0 = 0; linarith
  · change g 1 = 0; exact h4
  · change g 2 = 0; exact h5
  · change g 3 = 0; linarith

/-- `lotkaVolterraBivector` is non-decomposable on `ℝ⁶` (`main.tex:1051`). -/
theorem not_isDecomposable_lotkaVolterraBivector :
    ¬ lotkaVolterraBivector.IsDecomposable := by
  let x₀ : Fin 6 → ℝ := ![1, 2, 1, 0, 0, 0]
  refine not_isDecomposable_of_not_isPointwiseDecomposableAt (x := x₀) ?_
  intro hpt
  let v : Fin 4 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x₀ :=
    ![lotkaVolterraGamma x₀, lotkaVolterraSpectator₁ x₀,
      lotkaVolterraSpectator₂ x₀, lotkaVolterraEuler x₀]
  have hli : LinearIndependent ℝ v := by
    convert linearIndependent_lotkaVolterra_at_witness using 1
    ext r; fin_cases r <;> rfl
  have hmem :
      exteriorPower.ιMulti ℝ 2 ![v 0, v 1] +
        exteriorPower.ιMulti ℝ 2 ![v 0, v 3] +
        exteriorPower.ιMulti ℝ 2 ![v 1, v 2] ∈ Set.range (exteriorPower.ιMulti ℝ 2) := by
    have h01 : (![v 0, v 1] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x₀) =
        fun j ↦ (![lotkaVolterraGamma, lotkaVolterraSpectator₁] : Fin 2 → SmoothVec6) j x₀ := by
      ext j; fin_cases j <;> rfl
    have h03 : (![v 0, v 3] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x₀) =
        fun j ↦ (![lotkaVolterraGamma, lotkaVolterraEuler] : Fin 2 → SmoothVec6) j x₀ := by
      ext j; fin_cases j <;> rfl
    have h12 : (![v 1, v 2] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x₀) =
        fun j ↦
          (![lotkaVolterraSpectator₁, lotkaVolterraSpectator₂] : Fin 2 → SmoothVec6) j x₀ := by
      ext j; fin_cases j <;> rfl
    rw [h01, h03, h12, ← wedgeVectorFields_apply, ← wedgeVectorFields_apply,
      ← wedgeVectorFields_apply, ← SmoothMultivector.coe_add, ← SmoothMultivector.coe_add]
    exact hpt
  exact exteriorPower.bivector_three_term_not_mem_range_ιMulti hli hmem

private lemma bracket_wedgeVectorFields_two (U V : SmoothVec6) (f : Fin 2 → SmoothFun6) :
    (wedgeVectorFields ![U, V]).bracket f =
      vectorFieldDerivation U (f 0) * vectorFieldDerivation V (f 1) -
        vectorFieldDerivation V (f 0) * vectorFieldDerivation U (f 1) := by
  ext x
  rw [bracket_wedgeVectorFields_apply, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply]

/-- Contraction of `lotkaVolterraBivector` with `(df, dh_Σ)` (`main.tex:1049`):
`𝒩(df, dh_Σ) = X_s(h_Σ) Γ(f) = h_Σ Γ(f)`. -/
theorem bracket_lotkaVolterraBivector_sum (f : C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯) :
    lotkaVolterraBivector.bracket ![f, lotkaVolterraSumIntegral] =
      lotkaVolterraSumIntegral * vectorFieldDerivation lotkaVolterraGamma f := by
  rw [lotkaVolterraBivector_def, bracket_add, bracket_add, bracket_wedgeVectorFields_two,
    bracket_wedgeVectorFields_two, bracket_wedgeVectorFields_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, deriv_lotkaVolterraSumIntegral.1,
    deriv_lotkaVolterraSumIntegral.2.1, deriv_lotkaVolterraSumIntegral.2.2.1,
    deriv_lotkaVolterraSumIntegral.2.2.2]
  ring

/-- Hamiltonian vector field of `h_Σ` with respect to `lotkaVolterraBivector`:
`X_{h_Σ} = (-h_Σ) • Γ`. -/
theorem hamiltonianVectorFieldOf_lotkaVolterraBivector :
    (-lotkaVolterraSumIntegral) • lotkaVolterraGamma =
      lotkaVolterraBivector.hamiltonianVectorFieldOf ![lotkaVolterraSumIntegral] := by
  refine smoothVec_ext_coordFun fun k ↦ ?_
  have hsnoc : Fin.snoc ![lotkaVolterraSumIntegral] (coordFun 6 k) =
      ![lotkaVolterraSumIntegral, coordFun 6 k] := by
    ext i; fin_cases i <;> rfl
  have hswap : (![lotkaVolterraSumIntegral, coordFun 6 k] : Fin 2 → SmoothFun6) =
      ![coordFun 6 k, lotkaVolterraSumIntegral] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> rfl
  rw [vectorFieldDerivation_hamiltonianVectorFieldOf, hsnoc, hswap, bracket_comp_perm,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), bracket_lotkaVolterraBivector_sum,
    lv_vfd_smul_smooth]
  ext x
  simp

/-- The 4D cyclic Lotka–Volterra dynamics `lotkaVolterraGamma` is quasi-generalized Hamiltonian with
respect to `lotkaVolterraBivector` with conserved multiplier `-h_Σ` (`main.tex:1047-1051`). -/
theorem isQuasiGeneralizedHamiltonian_lotkaVolterraBivector :
    lotkaVolterraBivector.IsQuasiGeneralizedHamiltonian lotkaVolterraGamma := by
  have hdense : Dense {x : Fin 6 → ℝ | (-lotkaVolterraSumIntegral) x ≠ 0} := by
    rw [Metric.dense_iff]
    intro x ε hε
    by_cases hx : (-lotkaVolterraSumIntegral) x ≠ 0
    · exact ⟨x, Metric.mem_ball_self hε, hx⟩
    · refine ⟨Function.update x 0 (x 0 + ε / 2), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro j
        by_cases hj : j = 0
        · subst hj
          simp only [Function.update_self, Real.dist_eq, add_sub_cancel_left,
            abs_of_pos (half_pos hε)]
          linarith
        · simp [hj, hε]
      · have hx0 : x 0 + x 1 + x 2 + x 3 = 0 := by
          have h0 : (-lotkaVolterraSumIntegral) x = 0 := not_not.mp hx
          simp only [ContMDiffMap.coe_neg, Pi.neg_apply, neg_eq_zero, lotkaVolterraSumIntegral,
            ContMDiffMap.coe_add, Pi.add_apply, coordFun_apply] at h0
          linarith
        simp only [Set.mem_ofPred_eq, ContMDiffMap.coe_neg, Pi.neg_apply, neg_ne_zero,
          lotkaVolterraSumIntegral, ContMDiffMap.coe_add, Pi.add_apply, coordFun_apply,
          Function.update_self]
        rw [Function.update_of_ne (by decide : (1 : Fin 6) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 6) ≠ 0),
          Function.update_of_ne (by decide : (3 : Fin 6) ≠ 0)]
        linarith
  have hne : -lotkaVolterraSumIntegral ≠ 0 := by
    intro h0
    obtain ⟨x₀, hx₀⟩ := hdense.nonempty
    have hx := DFunLike.congr_fun h0 x₀
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply] at hx
    exact hx₀ hx
  refine ⟨-lotkaVolterraSumIntegral, ![lotkaVolterraSumIntegral], hne, hdense, fun i ↦ ?_,
    hamiltonianVectorFieldOf_lotkaVolterraBivector⟩
  fin_cases i
  exact isConstantOfMotion_lotkaVolterraGamma_sum

end

end Papers.arxiv_2510_08307
