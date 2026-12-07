module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamsahel Noureddine, Carole Rosier, "A
   Direct Approach for Detection of Bottom Topography in Shallow Water", arXiv:2510.03505 (v1),
   https://arxiv.org/abs/2510.03505, DOI: https://doi.org/10.1111/sapm.70290. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forward Shallow-Water Governing Equations and Spatially Integrated System

This module formalizes Section 2.1, the conservative-flux balance law of Section 4.1, and the
spatially integrated shallow-water formulation of Section 2.2 of Lamsahel Noureddine and Carole
Rosier, *"A Direct Approach for Detection of Bottom Topography in Shallow Water"*,
`arXiv:2510.03505v1`, under standard Lean axioms.

Given an open channel segment `I = (a₁, a₂)` and time horizon `(0, tf)` with gravitational
acceleration `g > 0`, free surface elevation `ζ = h + b`, water depth `h > 0`, horizontal velocity
`u`, and discharge `q = h u`, we establish:

1. Channel geometry, partial-derivative operators, single-instant free surface measurement triples,
   momentum-flux auxiliary variable `φ = q² / h`, and reconstructed bed profile `b = ζ - q² / φ`.
2. Exact equivalence between the velocity-elevation Saint-Venant system, the discharge-depth
   system, and the conservative-flux balance law with topographic source term.
3. Derivation of the spatially integrated continuity-momentum system on `(0, tf) × (a₁, a₂)`.

## Main declarations

* `Papers.«arxiv-2510.03505».channelInterval`, `Papers.«arxiv-2510.03505».channelOpens`: open
  channel segment `I = (a₁, a₂)` as a subset of `ℝ` and as an element of `TopologicalSpace.Opens ℝ`.
* `Papers.«arxiv-2510.03505».surfaceMeasurement`: single-instant free surface data
  `(ζ, ∂_t ζ, ∂_t² ζ)` at `t★`.
* `Papers.«arxiv-2510.03505».IsVelocitySurfaceSolution`,
  `Papers.«arxiv-2510.03505».IsDischargeDepthSolution`,
  `Papers.«arxiv-2510.03505».IsConservativeFluxSolution`: classical one-dimensional shallow-water
  formulations and their equivalences `isVelocitySurfaceSolution_iff_isDischargeDepthSolution` and
  `isDischargeDepthSolution_iff_isConservativeFluxSolution`.
* `Papers.«arxiv-2510.03505».IsIntegratedShallowWaterSystem`,
  `Papers.«arxiv-2510.03505».isIntegratedShallowWaterSystem_of_isDischargeDepthSolution`:
  spatially integrated shallow-water continuity-momentum system.

## Source correspondence

* `Inverse_p_SW.tex`, `arXiv:2510.03505v1`:
  - Equation (1) (L111–113): `surfaceMeasurement`.
  - Equation (2) (L134–139), Equation (3) (L143–148), Equation (33) (L514–525):
    `IsVelocitySurfaceSolution`, `IsDischargeDepthSolution`, `IsConservativeFluxSolution`,
    `isVelocitySurfaceSolution_iff_isDischargeDepthSolution`,
    `isDischargeDepthSolution_iff_isConservativeFluxSolution`.
  - Equation (4) (L164–169), Equation (7) (L238–240):
    `IsIntegratedShallowWaterSystem`, `isIntegratedShallowWaterSystem_of_isDischargeDepthSolution`,
    `momentumFlux`, `reconstructedBottom`.

## Formalization notes

None in Section 2.1 or Section 4.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03505

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

/-! ### Channel geometry, partial derivatives, and auxiliary fields -/

/-- The open spatial channel segment `I = (a₁, a₂) ⊆ ℝ`. -/
def channelInterval (a₁ a₂ : ℝ) : Set ℝ := Set.Ioo a₁ a₂

theorem channelInterval_def (a₁ a₂ : ℝ) : channelInterval a₁ a₂ = Set.Ioo a₁ a₂ := by rfl

@[simp, grind =]
theorem mem_channelInterval_iff {a₁ a₂ x : ℝ} :
    x ∈ channelInterval a₁ a₂ ↔ a₁ < x ∧ x < a₂ := by rfl

/-- The open channel segment `(a₁, a₂)` bundled as an element of `TopologicalSpace.Opens ℝ` for
canonical `TauCeti.W1p` Sobolev spaces. -/
@[expose]
def channelOpens (a₁ a₂ : ℝ) : Opens ℝ := ⟨Set.Ioo a₁ a₂, isOpen_Ioo⟩

theorem channelOpens_def (a₁ a₂ : ℝ) : channelOpens a₁ a₂ = ⟨Set.Ioo a₁ a₂, isOpen_Ioo⟩ := by rfl

@[simp]
theorem coe_channelOpens (a₁ a₂ : ℝ) : (channelOpens a₁ a₂ : Set ℝ) = Set.Ioo a₁ a₂ := by rfl

/-- First partial derivative with respect to time `t` of a space-time field `f(t, x)`. -/
def partialT (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun s ↦ f s x) t

theorem partialT_def (f : ℝ → ℝ → ℝ) : partialT f = fun t x ↦ deriv (fun s ↦ f s x) t := by rfl

@[simp, grind =]
theorem partialT_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    partialT f t x = deriv (fun s ↦ f s x) t := by rfl

/-- Second partial derivative with respect to time `t` of a space-time field `f(t, x)`. -/
def partialTT (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun s ↦ partialT f s x) t

theorem partialTT_def (f : ℝ → ℝ → ℝ) :
    partialTT f = fun t x ↦ deriv (fun s ↦ deriv (fun τ ↦ f τ x) s) t := by rfl

@[simp, grind =]
theorem partialTT_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    partialTT f t x = deriv (fun s ↦ deriv (fun τ ↦ f τ x) s) t := by rfl

/-- First partial derivative with respect to space `x` of a space-time field `f(t, x)`. -/
def partialX (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (f t) x

theorem partialX_def (f : ℝ → ℝ → ℝ) : partialX f = fun t x ↦ deriv (f t) x := by rfl

@[simp, grind =]
theorem partialX_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) : partialX f t x = deriv (f t) x := by rfl

/-- Single-instant free surface measurement triple `S_m(t★)(x) = (ζ, ∂_t ζ, ∂_t² ζ)(t★, x)`. -/
def surfaceMeasurement (ζ : ℝ → ℝ → ℝ) (tStar x : ℝ) : ℝ × ℝ × ℝ :=
  (ζ tStar x, partialT ζ tStar x, partialTT ζ tStar x)

theorem surfaceMeasurement_def (ζ : ℝ → ℝ → ℝ) (tStar : ℝ) :
    surfaceMeasurement ζ tStar =
      fun x ↦ (ζ tStar x, partialT ζ tStar x, partialTT ζ tStar x) := by rfl

@[simp, grind =]
theorem surfaceMeasurement_apply (ζ : ℝ → ℝ → ℝ) (tStar x : ℝ) :
    surfaceMeasurement ζ tStar x =
      (ζ tStar x, partialT ζ tStar x, partialTT ζ tStar x) := by rfl

/-- Auxiliary inverse-system variable `φ(t, x) = q(t, x)² / h(t, x)`. -/
def momentumFlux (q h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := (q t x) ^ 2 / h t x

theorem momentumFlux_def (q h : ℝ → ℝ → ℝ) :
    momentumFlux q h = fun t x ↦ (q t x) ^ 2 / h t x := by rfl

@[simp, grind =]
theorem momentumFlux_apply (q h : ℝ → ℝ → ℝ) (t x : ℝ) :
    momentumFlux q h t x = (q t x) ^ 2 / h t x := by rfl

/-- Direct bottom-topography reconstruction `b(x) = ζ(t★, x) - q(t★, x)² / φ(t★, x)`. -/
def reconstructedBottom (ζ q φ : ℝ → ℝ → ℝ) (tStar x : ℝ) : ℝ :=
  ζ tStar x - (q tStar x) ^ 2 / φ tStar x

theorem reconstructedBottom_def (ζ q φ : ℝ → ℝ → ℝ) (tStar : ℝ) :
    reconstructedBottom ζ q φ tStar = fun x ↦ ζ tStar x - (q tStar x) ^ 2 / φ tStar x := by rfl

@[simp, grind =]
theorem reconstructedBottom_apply (ζ q φ : ℝ → ℝ → ℝ) (tStar x : ℝ) :
    reconstructedBottom ζ q φ tStar x = ζ tStar x - (q tStar x) ^ 2 / φ tStar x := by rfl

/-- Conservative flux vector `F(U, b) = (q, q² / (ζ - b) + (g / 2) (ζ - b)²)` for `U = (ζ, q)`. -/
def shallowWaterFlux (g : ℝ) (ζ q : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (t x : ℝ) : ℝ × ℝ :=
  (q t x, (q t x) ^ 2 / (ζ t x - b x) + g / 2 * (ζ t x - b x) ^ 2)

theorem shallowWaterFlux_def (g : ℝ) (ζ q : ℝ → ℝ → ℝ) (b : ℝ → ℝ) :
    shallowWaterFlux g ζ q b =
      fun t x ↦ (q t x, (q t x) ^ 2 / (ζ t x - b x) + g / 2 * (ζ t x - b x) ^ 2) := by rfl

@[simp, grind =]
theorem shallowWaterFlux_apply (g : ℝ) (ζ q : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (t x : ℝ) :
    shallowWaterFlux g ζ q b t x =
      (q t x, (q t x) ^ 2 / (ζ t x - b x) + g / 2 * (ζ t x - b x) ^ 2) := by rfl

/-- Geometric bed-slope source vector `S(U, b) = (0, -g (ζ - b) b')` for `U = (ζ, q)`. -/
def shallowWaterSource (g : ℝ) (ζ : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (t x : ℝ) : ℝ × ℝ :=
  (0, -g * (ζ t x - b x) * deriv b x)

theorem shallowWaterSource_def (g : ℝ) (ζ : ℝ → ℝ → ℝ) (b : ℝ → ℝ) :
    shallowWaterSource g ζ b = fun t x ↦ (0, -g * (ζ t x - b x) * deriv b x) := by rfl

@[simp, grind =]
theorem shallowWaterSource_apply (g : ℝ) (ζ : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (t x : ℝ) :
    shallowWaterSource g ζ b t x = (0, -g * (ζ t x - b x) * deriv b x) := by rfl

/-! ### Forward shallow-water formulations and their equivalences -/

/-- Classical solution of the one-dimensional Saint-Venant system in `(ζ, u)` variables on
`(0, tf) × (a₁, a₂)`:
`∂_t ζ + ∂_x ((ζ - b) u) = 0` and `∂_t u + u ∂_x u + g ∂_x ζ = 0`, with explicit differentiability
guards on every partial derivative. -/
def IsVelocitySurfaceSolution (g a₁ a₂ tf : ℝ) (b : ℝ → ℝ) (ζ u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
  (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
    DifferentiableAt ℝ (fun s ↦ ζ s x) t ∧ DifferentiableAt ℝ (ζ t) x ∧
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x) ∧
  (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
    partialT ζ t x + deriv (fun y ↦ (ζ t y - b y) * u t y) x = 0) ∧
  (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
    partialT u t x + u t x * partialX u t x + g * partialX ζ t x = 0)

theorem isVelocitySurfaceSolution_def (g a₁ a₂ tf : ℝ) (b : ℝ → ℝ) (ζ u : ℝ → ℝ → ℝ) :
    IsVelocitySurfaceSolution g a₁ a₂ tf b ζ u =
      ((∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        DifferentiableAt ℝ (fun s ↦ ζ s x) t ∧ DifferentiableAt ℝ (ζ t) x ∧
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT ζ t x + deriv (fun y ↦ (ζ t y - b y) * u t y) x = 0) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT u t x + u t x * partialX u t x + g * partialX ζ t x = 0)) := by rfl

@[simp, grind =]
theorem isVelocitySurfaceSolution_iff {g a₁ a₂ tf : ℝ} {b : ℝ → ℝ} {ζ u : ℝ → ℝ → ℝ} :
    IsVelocitySurfaceSolution g a₁ a₂ tf b ζ u ↔
      (∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        DifferentiableAt ℝ (fun s ↦ ζ s x) t ∧ DifferentiableAt ℝ (ζ t) x ∧
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT ζ t x + deriv (fun y ↦ (ζ t y - b y) * u t y) x = 0) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT u t x + u t x * partialX u t x + g * partialX ζ t x = 0) := by rfl

/-- Classical solution of the one-dimensional Saint-Venant system in `(h, q)` variables on
`(0, tf) × (a₁, a₂)`:
`∂_t h + ∂_x q = 0` and `∂_t q + ∂_x (q² / h) + g h ∂_x (h + b) = 0`, with explicit
differentiability guards on every partial derivative. -/
def IsDischargeDepthSolution (g a₁ a₂ tf : ℝ) (b : ℝ → ℝ) (h q : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
  (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
    DifferentiableAt ℝ (fun s ↦ h s x) t ∧ DifferentiableAt ℝ (h t) x ∧
    DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (q t) x) ∧
  (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
    partialT h t x + partialX q t x = 0) ∧
  (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
    partialT q t x + deriv (fun y ↦ (q t y) ^ 2 / h t y) x +
      g * h t x * deriv (fun y ↦ h t y + b y) x = 0)

theorem isDischargeDepthSolution_def (g a₁ a₂ tf : ℝ) (b : ℝ → ℝ) (h q : ℝ → ℝ → ℝ) :
    IsDischargeDepthSolution g a₁ a₂ tf b h q =
      ((∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        DifferentiableAt ℝ (fun s ↦ h s x) t ∧ DifferentiableAt ℝ (h t) x ∧
        DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (q t) x) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT h t x + partialX q t x = 0) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT q t x + deriv (fun y ↦ (q t y) ^ 2 / h t y) x +
          g * h t x * deriv (fun y ↦ h t y + b y) x = 0)) := by rfl

@[simp, grind =]
theorem isDischargeDepthSolution_iff {g a₁ a₂ tf : ℝ} {b : ℝ → ℝ} {h q : ℝ → ℝ → ℝ} :
    IsDischargeDepthSolution g a₁ a₂ tf b h q ↔
      (∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        DifferentiableAt ℝ (fun s ↦ h s x) t ∧ DifferentiableAt ℝ (h t) x ∧
        DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (q t) x) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT h t x + partialX q t x = 0) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT q t x + deriv (fun y ↦ (q t y) ^ 2 / h t y) x +
          g * h t x * deriv (fun y ↦ h t y + b y) x = 0) := by rfl

/-- Classical solution of the conservative-flux balance law `∂_t U + ∂_x F(U, b) = S(U, b)` for
`U = (ζ, q)` on `(0, tf) × (a₁, a₂)`. -/
def IsConservativeFluxSolution (g a₁ a₂ tf : ℝ) (b : ℝ → ℝ) (ζ q : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
  (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
    DifferentiableAt ℝ (fun s ↦ ζ s x) t ∧ DifferentiableAt ℝ (ζ t) x ∧
    DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (q t) x) ∧
  (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
    partialT ζ t x + deriv (fun y ↦ (shallowWaterFlux g ζ q b t y).1) x =
      (shallowWaterSource g ζ b t x).1) ∧
  (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
    partialT q t x + deriv (fun y ↦ (shallowWaterFlux g ζ q b t y).2) x =
      (shallowWaterSource g ζ b t x).2)

theorem isConservativeFluxSolution_def (g a₁ a₂ tf : ℝ) (b : ℝ → ℝ) (ζ q : ℝ → ℝ → ℝ) :
    IsConservativeFluxSolution g a₁ a₂ tf b ζ q =
      ((∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        DifferentiableAt ℝ (fun s ↦ ζ s x) t ∧ DifferentiableAt ℝ (ζ t) x ∧
        DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (q t) x) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT ζ t x + deriv (fun y ↦ (shallowWaterFlux g ζ q b t y).1) x =
          (shallowWaterSource g ζ b t x).1) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT q t x + deriv (fun y ↦ (shallowWaterFlux g ζ q b t y).2) x =
          (shallowWaterSource g ζ b t x).2)) := by rfl

@[simp, grind =]
theorem isConservativeFluxSolution_iff {g a₁ a₂ tf : ℝ} {b : ℝ → ℝ} {ζ q : ℝ → ℝ → ℝ} :
    IsConservativeFluxSolution g a₁ a₂ tf b ζ q ↔
      (∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        DifferentiableAt ℝ (fun s ↦ ζ s x) t ∧ DifferentiableAt ℝ (ζ t) x ∧
        DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (q t) x) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT ζ t x + deriv (fun y ↦ (shallowWaterFlux g ζ q b t y).1) x =
          (shallowWaterSource g ζ b t x).1) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT q t x + deriv (fun y ↦ (shallowWaterFlux g ζ q b t y).2) x =
          (shallowWaterSource g ζ b t x).2) := by rfl

/-- Under strictly positive water depth `h = ζ - b > 0` on `(0, tf) × (a₁, a₂)`, the
velocity-elevation shallow-water system and the discharge-depth system with `h = ζ - b` and
`q = (ζ - b) u` are mathematically equivalent. -/
theorem isVelocitySurfaceSolution_iff_isDischargeDepthSolution
    {g a₁ a₂ tf : ℝ} {b : ℝ → ℝ} {ζ u : ℝ → ℝ → ℝ}
    (hpos : ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, 0 < ζ t x - b x) :
    IsVelocitySurfaceSolution g a₁ a₂ tf b ζ u ↔
      IsDischargeDepthSolution g a₁ a₂ tf b
        (fun t x ↦ ζ t x - b x) (fun t x ↦ (ζ t x - b x) * u t x) := by
  constructor
  · rintro ⟨hb, hdiff, hmass, hmom⟩
    refine ⟨hb, ?_, ?_, ?_⟩
    · intro t ht x hx
      obtain ⟨hζt, hζx, hut, hux⟩ := hdiff t ht x hx
      exact ⟨hζt.sub_const (b x), hζx.sub (hb x hx),
        (hζt.sub_const (b x)).mul hut, (hζx.sub (hb x hx)).mul hux⟩
    · intro t ht x hx
      obtain ⟨hζt, _, _, _⟩ := hdiff t ht x hx
      have hth : deriv (fun s ↦ ζ s x - b x) t = deriv (fun s ↦ ζ s x) t :=
        (hζt.hasDerivAt.sub_const (b x)).deriv
      simpa only [partialT_apply, partialX_apply, hth] using hmass t ht x hx
    · intro t ht x hx
      obtain ⟨hζt, hζx, hut, hux⟩ := hdiff t ht x hx
      have hht : HasDerivAt (fun s ↦ ζ s x - b x) (deriv (fun s ↦ ζ s x) t) t :=
        hζt.hasDerivAt.sub_const (b x)
      have hhx : HasDerivAt (fun y ↦ ζ t y - b y) (deriv (ζ t) x - deriv b x) x :=
        hζx.hasDerivAt.sub (hb x hx).hasDerivAt
      have hqt : deriv (fun s ↦ (ζ s x - b x) * u s x) t =
          deriv (fun s ↦ ζ s x) t * u t x + (ζ t x - b x) * deriv (fun s ↦ u s x) t :=
        (hht.mul hut.hasDerivAt).deriv
      have hqx : deriv (fun y ↦ (ζ t y - b y) * u t y) x =
          (deriv (ζ t) x - deriv b x) * u t x + (ζ t x - b x) * deriv (u t) x :=
        (hhx.mul hux.hasDerivAt).deriv
      have hflux_ev : (fun y ↦ ((ζ t y - b y) * u t y) ^ 2 / (ζ t y - b y)) =ᶠ[𝓝 x]
          (fun y ↦ (ζ t y - b y) * (u t y) ^ 2) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have hne : ζ t y - b y ≠ 0 := (hpos t ht y hy).ne'
        field_simp [hne]
      have hflux_deriv : deriv (fun y ↦ ((ζ t y - b y) * u t y) ^ 2 / (ζ t y - b y)) x =
          (deriv (ζ t) x - deriv b x) * (u t x) ^ 2 +
            (ζ t x - b x) * (2 * u t x * deriv (u t) x) := by
        rw [hflux_ev.deriv_eq]
        have hu2 : HasDerivAt (fun y ↦ (u t y) ^ 2) (2 * u t x * deriv (u t) x) x := by
          convert hux.hasDerivAt.pow 2 using 1
          ring
        exact (hhx.mul hu2).deriv
      have hsum_deriv : deriv (fun y ↦ ζ t y - b y + b y) x = deriv (ζ t) x := by
        have heq : (fun y ↦ ζ t y - b y + b y) = ζ t := funext fun y ↦ sub_add_cancel _ _
        rw [heq]
      have hm := hmass t ht x hx
      have hmo := hmom t ht x hx
      simp only [partialT_apply, partialX_apply] at hm hmo ⊢
      rw [hqt, hflux_deriv, hsum_deriv]
      rw [hqx] at hm
      linear_combination u t x * hm + (ζ t x - b x) * hmo
  · rintro ⟨hb, hdiff, hmass, hmom⟩
    refine ⟨hb, ?_, ?_, ?_⟩
    · intro t ht x hx
      obtain ⟨hht, hhx, hqt, hqx⟩ := hdiff t ht x hx
      have hζt : DifferentiableAt ℝ (fun s ↦ ζ s x) t := by
        have heq : (fun s ↦ ζ s x) = fun s ↦ (ζ s x - b x) + b x :=
          funext fun s ↦ (sub_add_cancel _ _).symm
        rw [heq]
        exact hht.add_const (b x)
      have hζx : DifferentiableAt ℝ (ζ t) x := by
        have heq : ζ t = fun y ↦ (ζ t y - b y) + b y :=
          funext fun y ↦ (sub_add_cancel _ _).symm
        rw [heq]
        exact hhx.add (hb x hx)
      have hut_ev : (fun s ↦ u s x) =ᶠ[𝓝 t]
          fun s ↦ ((ζ s x - b x) * u s x) / (ζ s x - b x) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        have hne : ζ s x - b x ≠ 0 := (hpos s hs x hx).ne'
        field_simp [hne]
      have hux_ev : u t =ᶠ[𝓝 x]
          fun y ↦ ((ζ t y - b y) * u t y) / (ζ t y - b y) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have hne : ζ t y - b y ≠ 0 := (hpos t ht y hy).ne'
        field_simp [hne]
      have hne : ζ t x - b x ≠ 0 := (hpos t ht x hx).ne'
      exact ⟨hζt, hζx,
        (DifferentiableAt.div hqt hht hne).congr_of_eventuallyEq hut_ev,
        (DifferentiableAt.div hqx hhx hne).congr_of_eventuallyEq hux_ev⟩
    · intro t ht x hx
      obtain ⟨hht, _, _, _⟩ := hdiff t ht x hx
      have hζt_eq : deriv (fun s ↦ ζ s x) t = deriv (fun s ↦ ζ s x - b x) t := by
        have heq : (fun s ↦ ζ s x) = fun s ↦ (ζ s x - b x) + b x :=
          funext fun s ↦ (sub_add_cancel _ _).symm
        rw [heq]
        exact (hht.hasDerivAt.add_const (b x)).deriv
      simpa only [partialT_apply, partialX_apply, hζt_eq] using hmass t ht x hx
    · intro t ht x hx
      obtain ⟨hht, hhx, hqt, hqx⟩ := hdiff t ht x hx
      have hne : ζ t x - b x ≠ 0 := (hpos t ht x hx).ne'
      have hut_ev : (fun s ↦ u s x) =ᶠ[𝓝 t]
          fun s ↦ ((ζ s x - b x) * u s x) / (ζ s x - b x) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        have hsne : ζ s x - b x ≠ 0 := (hpos s hs x hx).ne'
        field_simp [hsne]
      have hux_ev : u t =ᶠ[𝓝 x]
          fun y ↦ ((ζ t y - b y) * u t y) / (ζ t y - b y) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have hyne : ζ t y - b y ≠ 0 := (hpos t ht y hy).ne'
        field_simp [hyne]
      have hut : DifferentiableAt ℝ (fun s ↦ u s x) t :=
        (DifferentiableAt.div hqt hht hne).congr_of_eventuallyEq hut_ev
      have hux : DifferentiableAt ℝ (u t) x :=
        (DifferentiableAt.div hqx hhx hne).congr_of_eventuallyEq hux_ev
      have hqt_eq : deriv (fun s ↦ (ζ s x - b x) * u s x) t =
          deriv (fun s ↦ ζ s x - b x) t * u t x +
            (ζ t x - b x) * deriv (fun s ↦ u s x) t :=
        (hht.hasDerivAt.mul hut.hasDerivAt).deriv
      have hqx_eq : deriv (fun y ↦ (ζ t y - b y) * u t y) x =
          deriv (fun y ↦ ζ t y - b y) x * u t x +
            (ζ t x - b x) * deriv (u t) x :=
        (hhx.hasDerivAt.mul hux.hasDerivAt).deriv
      have hflux_ev : (fun y ↦ ((ζ t y - b y) * u t y) ^ 2 / (ζ t y - b y)) =ᶠ[𝓝 x]
          (fun y ↦ (ζ t y - b y) * (u t y) ^ 2) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have hyne : ζ t y - b y ≠ 0 := (hpos t ht y hy).ne'
        field_simp [hyne]
      have hflux_deriv : deriv (fun y ↦ ((ζ t y - b y) * u t y) ^ 2 / (ζ t y - b y)) x =
          deriv (fun y ↦ ζ t y - b y) x * (u t x) ^ 2 +
            (ζ t x - b x) * (2 * u t x * deriv (u t) x) := by
        rw [hflux_ev.deriv_eq]
        have hu2 : HasDerivAt (fun y ↦ (u t y) ^ 2) (2 * u t x * deriv (u t) x) x := by
          convert hux.hasDerivAt.pow 2 using 1
          ring
        exact (hhx.hasDerivAt.mul hu2).deriv
      have hsum_deriv : deriv (fun y ↦ ζ t y - b y + b y) x = deriv (ζ t) x := by
        have heq : (fun y ↦ ζ t y - b y + b y) = ζ t := funext fun y ↦ sub_add_cancel _ _
        rw [heq]
      have hm := hmass t ht x hx
      have hmo := hmom t ht x hx
      simp only [partialT_apply, partialX_apply] at hm hmo ⊢
      rw [hqt_eq, hflux_deriv, hsum_deriv] at hmo
      rw [hqx_eq] at hm
      have hmul : (ζ t x - b x) *
          (deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + g * deriv (ζ t) x) = 0 := by
        linear_combination hmo - u t x * hm
      exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Under strictly positive water depth `h = ζ - b > 0` on `(0, tf) × (a₁, a₂)`, the
discharge-depth shallow-water system and the conservative-flux balance law with topographic
source term are mathematically equivalent. -/
theorem isDischargeDepthSolution_iff_isConservativeFluxSolution
    {g a₁ a₂ tf : ℝ} {b : ℝ → ℝ} {ζ q : ℝ → ℝ → ℝ}
    (hpos : ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, 0 < ζ t x - b x) :
    IsDischargeDepthSolution g a₁ a₂ tf b (fun t x ↦ ζ t x - b x) q ↔
      IsConservativeFluxSolution g a₁ a₂ tf b ζ q := by
  constructor
  · rintro ⟨hb, hdiff, hmass, hmom⟩
    refine ⟨hb, ?_, ?_, ?_⟩
    · intro t ht x hx
      obtain ⟨hht, hhx, hqt, hqx⟩ := hdiff t ht x hx
      have hζt : DifferentiableAt ℝ (fun s ↦ ζ s x) t := by
        have heq : (fun s ↦ ζ s x) = fun s ↦ (ζ s x - b x) + b x :=
          funext fun s ↦ (sub_add_cancel _ _).symm
        rw [heq]
        exact hht.add_const (b x)
      have hζx : DifferentiableAt ℝ (ζ t) x := by
        have heq : ζ t = fun y ↦ (ζ t y - b y) + b y :=
          funext fun y ↦ (sub_add_cancel _ _).symm
        rw [heq]
        exact hhx.add (hb x hx)
      exact ⟨hζt, hζx, hqt, hqx⟩
    · intro t ht x hx
      obtain ⟨hht, _, _, _⟩ := hdiff t ht x hx
      have hζt : deriv (fun s ↦ ζ s x) t = deriv (fun s ↦ ζ s x - b x) t := by
        have heq : (fun s ↦ ζ s x) = fun s ↦ (ζ s x - b x) + b x :=
          funext fun s ↦ (sub_add_cancel _ _).symm
        rw [heq]
        exact (hht.hasDerivAt.add_const (b x)).deriv
      simpa only [partialT_apply, partialX_apply, shallowWaterFlux_apply,
        shallowWaterSource_apply, hζt] using hmass t ht x hx
    · intro t ht x hx
      obtain ⟨_, hhx, _, hqx⟩ := hdiff t ht x hx
      have hne : ζ t x - b x ≠ 0 := (hpos t ht x hx).ne'
      have hq2h : DifferentiableAt ℝ (fun y ↦ (q t y) ^ 2 / (ζ t y - b y)) x :=
        DifferentiableAt.div (hqx.pow 2) hhx hne
      have hh2 : HasDerivAt (fun y ↦ g / 2 * (ζ t y - b y) ^ 2)
          (g * (ζ t x - b x) * deriv (fun y ↦ ζ t y - b y) x) x := by
        have hsq : HasDerivAt (fun y ↦ (ζ t y - b y) ^ 2)
            (2 * (ζ t x - b x) * deriv (fun y ↦ ζ t y - b y) x) x := by
          convert hhx.hasDerivAt.pow 2 using 1
          ring
        convert hsq.const_mul (g / 2) using 1
        ring
      have hf2 : deriv (fun y ↦ (shallowWaterFlux g ζ q b t y).2) x =
          deriv (fun y ↦ (q t y) ^ 2 / (ζ t y - b y)) x +
            g * (ζ t x - b x) * deriv (fun y ↦ ζ t y - b y) x := by
        simp only [shallowWaterFlux_apply]
        exact (hq2h.hasDerivAt.add hh2).deriv
      have hsum : deriv (fun y ↦ ζ t y - b y + b y) x =
          deriv (fun y ↦ ζ t y - b y) x + deriv b x :=
        (hhx.hasDerivAt.add (hb x hx).hasDerivAt).deriv
      have hmo := hmom t ht x hx
      simp only [partialT_apply, shallowWaterSource_apply] at hmo ⊢
      rw [hf2]
      rw [hsum] at hmo
      linarith
  · rintro ⟨hb, hdiff, hmass, hmom⟩
    refine ⟨hb, ?_, ?_, ?_⟩
    · intro t ht x hx
      obtain ⟨hζt, hζx, hqt, hqx⟩ := hdiff t ht x hx
      exact ⟨hζt.sub_const (b x), hζx.sub (hb x hx), hqt, hqx⟩
    · intro t ht x hx
      obtain ⟨hζt, _, _, _⟩ := hdiff t ht x hx
      have hht : deriv (fun s ↦ ζ s x - b x) t = deriv (fun s ↦ ζ s x) t :=
        (hζt.hasDerivAt.sub_const (b x)).deriv
      simpa only [partialT_apply, partialX_apply, shallowWaterFlux_apply,
        shallowWaterSource_apply, hht] using hmass t ht x hx
    · intro t ht x hx
      obtain ⟨_, hζx, _, hqx⟩ := hdiff t ht x hx
      have hhx : DifferentiableAt ℝ (fun y ↦ ζ t y - b y) x := hζx.sub (hb x hx)
      have hne : ζ t x - b x ≠ 0 := (hpos t ht x hx).ne'
      have hq2h : DifferentiableAt ℝ (fun y ↦ (q t y) ^ 2 / (ζ t y - b y)) x :=
        DifferentiableAt.div (hqx.pow 2) hhx hne
      have hh2 : HasDerivAt (fun y ↦ g / 2 * (ζ t y - b y) ^ 2)
          (g * (ζ t x - b x) * deriv (fun y ↦ ζ t y - b y) x) x := by
        have hsq : HasDerivAt (fun y ↦ (ζ t y - b y) ^ 2)
            (2 * (ζ t x - b x) * deriv (fun y ↦ ζ t y - b y) x) x := by
          convert hhx.hasDerivAt.pow 2 using 1
          ring
        convert hsq.const_mul (g / 2) using 1
        ring
      have hf2 : deriv (fun y ↦ (shallowWaterFlux g ζ q b t y).2) x =
          deriv (fun y ↦ (q t y) ^ 2 / (ζ t y - b y)) x +
            g * (ζ t x - b x) * deriv (fun y ↦ ζ t y - b y) x := by
        simp only [shallowWaterFlux_apply]
        exact (hq2h.hasDerivAt.add hh2).deriv
      have hsum : deriv (fun y ↦ ζ t y - b y + b y) x =
          deriv (fun y ↦ ζ t y - b y) x + deriv b x :=
        (hhx.hasDerivAt.add (hb x hx).hasDerivAt).deriv
      have hmo := hmom t ht x hx
      simp only [partialT_apply, shallowWaterSource_apply] at hmo ⊢
      rw [hf2] at hmo
      rw [hsum]
      linarith

/-! ### Spatially integrated shallow-water system -/

/-- Spatially integrated shallow-water system on `(0, tf) × (a₁, a₂)`:
`q(t, x) = q(t, a₁) - ∫_{a₁}^x ∂_t ζ(t, y) dy` and `∂_x (q² / h) = -g h ∂_x ζ - ∂_t q`. -/
def IsIntegratedShallowWaterSystem (g a₁ a₂ tf : ℝ) (h ζ q : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 tf,
    ContinuousOn (q t) (Set.Icc a₁ a₂) ∧
    IntervalIntegrable (partialT ζ t) volume a₁ a₂ ∧
    ∀ x ∈ Set.Ioo a₁ a₂,
      DifferentiableAt ℝ (h t) x ∧ DifferentiableAt ℝ (ζ t) x ∧
      DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (fun s ↦ q s x) t ∧ h t x ≠ 0) ∧
  (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
    q t x = q t a₁ - ∫ y in a₁..x, partialT ζ t y) ∧
  (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
    deriv (fun y ↦ (q t y) ^ 2 / h t y) x = -g * h t x * partialX ζ t x - partialT q t x)

theorem isIntegratedShallowWaterSystem_def (g a₁ a₂ tf : ℝ) (h ζ q : ℝ → ℝ → ℝ) :
    IsIntegratedShallowWaterSystem g a₁ a₂ tf h ζ q =
      ((∀ t ∈ Set.Ioo 0 tf,
        ContinuousOn (q t) (Set.Icc a₁ a₂) ∧
        IntervalIntegrable (partialT ζ t) volume a₁ a₂ ∧
        ∀ x ∈ Set.Ioo a₁ a₂,
          DifferentiableAt ℝ (h t) x ∧ DifferentiableAt ℝ (ζ t) x ∧
          DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (fun s ↦ q s x) t ∧ h t x ≠ 0) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        q t x = q t a₁ - ∫ y in a₁..x, partialT ζ t y) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        deriv (fun y ↦ (q t y) ^ 2 / h t y) x =
          -g * h t x * partialX ζ t x - partialT q t x)) := by rfl

@[simp, grind =]
theorem isIntegratedShallowWaterSystem_iff {g a₁ a₂ tf : ℝ} {h ζ q : ℝ → ℝ → ℝ} :
    IsIntegratedShallowWaterSystem g a₁ a₂ tf h ζ q ↔
      (∀ t ∈ Set.Ioo 0 tf,
        ContinuousOn (q t) (Set.Icc a₁ a₂) ∧
        IntervalIntegrable (partialT ζ t) volume a₁ a₂ ∧
        ∀ x ∈ Set.Ioo a₁ a₂,
          DifferentiableAt ℝ (h t) x ∧ DifferentiableAt ℝ (ζ t) x ∧
          DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (fun s ↦ q s x) t ∧ h t x ≠ 0) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        q t x = q t a₁ - ∫ y in a₁..x, partialT ζ t y) ∧
      (∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        deriv (fun y ↦ (q t y) ^ 2 / h t y) x =
          -g * h t x * partialX ζ t x - partialT q t x) := by rfl

/-- Any positive-depth solution `(h, q)` of the discharge-depth Saint-Venant system whose spatial
discharge profile is continuous up to `a₁` and whose surface time derivative `∂_t ζ` is interval
integrable satisfies the spatially integrated shallow-water system, where `ζ = h + b`. -/
theorem isIntegratedShallowWaterSystem_of_isDischargeDepthSolution
    {g a₁ a₂ tf : ℝ} {b : ℝ → ℝ} {h ζ q : ℝ → ℝ → ℝ} (hab : a₁ < a₂)
    (hsol : IsDischargeDepthSolution g a₁ a₂ tf b h q)
    (hζ : ∀ t x, ζ t x = h t x + b x)
    (hpos : ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, 0 < h t x)
    (hq_cont : ∀ t ∈ Set.Ioo 0 tf, ContinuousOn (q t) (Set.Icc a₁ a₂))
    (hζt_int : ∀ t ∈ Set.Ioo 0 tf, IntervalIntegrable (partialT ζ t) volume a₁ a₂) :
    IsIntegratedShallowWaterSystem g a₁ a₂ tf h ζ q := by
  obtain ⟨hb, hdiff, hmass, hmom⟩ := hsol
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    refine ⟨hq_cont t ht, hζt_int t ht, fun x hx ↦ ?_⟩
    obtain ⟨_, hhx, hqt, hqx⟩ := hdiff t ht x hx
    have hζx : DifferentiableAt ℝ (ζ t) x := by
      have heq : ζ t = fun y ↦ h t y + b y := funext (hζ t)
      rw [heq]
      exact hhx.add (hb x hx)
    exact ⟨hhx, hζx, hqx, hqt, (hpos t ht x hx).ne'⟩
  · intro t ht x hx
    have hsub : Set.uIcc a₁ x ⊆ Set.uIcc a₁ a₂ :=
      Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hab.le]; exact ⟨hx.1.le, hx.2.le⟩)
    have hint : IntervalIntegrable (fun y ↦ -partialT ζ t y) volume a₁ x :=
      ((hζt_int t ht).mono_set hsub).neg
    have hderiv : ∀ y ∈ Set.Ioo a₁ x, HasDerivAt (q t) (-partialT ζ t y) y := by
      intro y hy
      have hyI : y ∈ Set.Ioo a₁ a₂ := ⟨hy.1, hy.2.trans hx.2⟩
      obtain ⟨hht, _, _, hqx⟩ := hdiff t ht y hyI
      have hζt_eq : partialT ζ t y = partialT h t y := by
        simp only [partialT_apply, hζ]
        exact (hht.hasDerivAt.add_const (b y)).deriv
      have hqy : deriv (q t) y = -partialT ζ t y := by
        have hm := hmass t ht y hyI
        simp only [partialX_apply] at hm
        linarith [hζt_eq]
      exact hqy ▸ hqx.hasDerivAt
    have hcont_sub : ContinuousOn (q t) (Set.Icc a₁ x) :=
      (hq_cont t ht).mono (Set.Icc_subset_Icc_right hx.2.le)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le hcont_sub
      hderiv hint
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  · intro t ht x hx
    have hmo := hmom t ht x hx
    have hζ_eq : (fun y ↦ h t y + b y) = ζ t := funext fun y ↦ (hζ t y).symm
    rw [hζ_eq] at hmo
    simp only [partialT_apply, partialX_apply] at hmo ⊢
    linarith

end Papers.arxiv_2510_03505
