module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2508_04112.FormalJetCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kawahara Equations, Naive Relaxation Systems, and Hyperbolic System Structure

Formalizes the Kawahara and generalized Kawahara limit PDEs, the two naive fifth-order relaxation
systems and their sign-indefinite energy rates, the proposed energy-conservative five-component
hyperbolic Kawahara system, and global diagonalizability of its flux Jacobian over `ℝ` under
standard Lean axioms.

## Main declarations
* `IsGenKawaharaLimitSolution`, `IsKawaharaLimitSolution`, `genKawaharaFlux`,
  `isGenKawaharaLimitSolution_of_classical`.
* `kawaharaWeights`, `kawaharaNaive1Flux`, `kawaharaNaive1Source`,
  `hasDerivAt_kawaharaNaive1Energy_of_classical`, `kawaharaNaive2Flux`, `kawaharaNaive2Source`,
  `hasDerivAt_kawaharaNaive2Energy_of_classical`.
* `kawaharaFlux`, `kawaharaSource`, `kawaharaEntropyFlux`, `IsGenKawaharaEntropySolution`,
  `IsKawaharaEntropySolution`, `hasDerivAt_kawaharaEnergy_of_classical`,
  `isGenKawaharaEntropySolution_of_classical`.
* `kawaharaFluxJacobian`, `hasDerivAt_kawaharaFlux_eq_kawaharaFluxJacobian`, `kawaharaEigenval`,
  `kawaharaEigenvec`, `kawaharaFluxJacobian_mulVec_kawaharaEigenvec`,
  `linearIndependent_kawaharaEigenvec`.

## Source correspondence
* Section 3.2 of `arXiv:2508.04112v2` (lines 1107–1204, 1390–1399): Eq. (3.31),
  Eq. (3.35), Eq. (3.50), naive systems (lines
  1122–1155), energy conservation (line 1176), and eigenstructure (lines 1179–1203).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_04112

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal Topology

/-! ### Section 1: Kawahara limit PDE, naive systems, and proposed hyperbolic system -/

/-- Weak periodic solution on `(0, T) × AddCircle L` of the generalized Kawahara PDE
`∂_t u + f'(u) ∂_x u + ∂_x^3 u - ∂_x^5 u = 0` with `L^2` initial trace `u₀`. -/
def IsGenKawaharaLimitSolution (L T : ℝ) [Fact (0 < L)] (f : ℝ → ℝ)
    (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ) : Prop :=
  HasInitialL2Trace L u u₀ ∧
  ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
    weakPartial L T ⊤ 5 1 0 u z.1 z.2 +
      deriv f (u z.1 z.2) * weakPartial L T ⊤ 5 0 1 u z.1 z.2 +
      weakPartial L T ⊤ 5 0 3 u z.1 z.2 -
      weakPartial L T ⊤ 5 0 5 u z.1 z.2 = 0

theorem isGenKawaharaLimitSolution_def (L T : ℝ) [Fact (0 < L)] (f : ℝ → ℝ)
    (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ) :
    IsGenKawaharaLimitSolution L T f u₀ u = (HasInitialL2Trace L u u₀ ∧
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        weakPartial L T ⊤ 5 1 0 u z.1 z.2 +
          deriv f (u z.1 z.2) * weakPartial L T ⊤ 5 0 1 u z.1 z.2 +
          weakPartial L T ⊤ 5 0 3 u z.1 z.2 -
          weakPartial L T ⊤ 5 0 5 u z.1 z.2 = 0) := by rfl
@[simp] theorem isGenKawaharaLimitSolution_iff {L T : ℝ} [Fact (0 < L)] {f : ℝ → ℝ}
    {u₀ : AddCircle L → ℝ} {u : ℝ → AddCircle L → ℝ} :
    IsGenKawaharaLimitSolution L T f u₀ u ↔ HasInitialL2Trace L u u₀ ∧
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        weakPartial L T ⊤ 5 1 0 u z.1 z.2 +
          deriv f (u z.1 z.2) * weakPartial L T ⊤ 5 0 1 u z.1 z.2 +
          weakPartial L T ⊤ 5 0 3 u z.1 z.2 -
          weakPartial L T ⊤ 5 0 5 u z.1 z.2 = 0 := by rfl

/-- Classical `C^k` (`5 ≤ k`) periodic solutions satisfy `IsGenKawaharaLimitSolution`. -/
theorem isGenKawaharaLimitSolution_of_classical {L T : ℝ} [Fact (0 < L)] {k : WithTop ℕ∞}
    {f : ℝ → ℝ} {u₀ : AddCircle L → ℝ} {u : ℝ → AddCircle L → ℝ}
    (hu : ContDiff ℝ k (spacetimeCover u)) (hk : ((5 : ℕ) : WithTop ℕ∞) ≤ k)
    (hu₀ : ∀ x : AddCircle L, u 0 x = u₀ x)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x : AddCircle L,
      iteratedPeriodicPartial 1 0 u t x + deriv f (u t x) * iteratedPeriodicPartial 0 1 u t x +
        iteratedPeriodicPartial 0 3 u t x - iteratedPeriodicPartial 0 5 u t x = 0) :
    IsGenKawaharaLimitSolution L T f u₀ u := by
  refine ⟨(funext hu₀) ▸ hasInitialL2Trace_of_contDiff hu, ?_⟩
  rw [weakPartial_eq_iteratedPeriodicPartial_of_contDiff (p := ⊤) hu hk (by omega),
      weakPartial_eq_iteratedPeriodicPartial_of_contDiff (p := ⊤) hu hk (by omega),
      weakPartial_eq_iteratedPeriodicPartial_of_contDiff (p := ⊤) hu hk (by omega),
      weakPartial_eq_iteratedPeriodicPartial_of_contDiff (p := ⊤) hu hk (by omega)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (self_mem_ae_restrict measurableSet_Ioo)]
    with z hz using hpde z.1 hz z.2

/-- Weak periodic solution of the Kawahara equation with quadratic Burgers flux `f(u) = u^2 / 2`. -/
def IsKawaharaLimitSolution (L T : ℝ) [Fact (0 < L)] (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) : Prop := IsGenKawaharaLimitSolution L T burgersFlux u₀ u
theorem isKawaharaLimitSolution_def (L T : ℝ) [Fact (0 < L)] (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) :
    IsKawaharaLimitSolution L T u₀ u = IsGenKawaharaLimitSolution L T burgersFlux u₀ u := by rfl
@[simp] theorem isKawaharaLimitSolution_iff {L T : ℝ} [Fact (0 < L)] {u₀ : AddCircle L → ℝ}
    {u : ℝ → AddCircle L → ℝ} :
    IsKawaharaLimitSolution L T u₀ u ↔ IsGenKawaharaLimitSolution L T burgersFlux u₀ u := by rfl

/-- Explicit `u ∂_x u` characterization of `IsKawaharaLimitSolution`. -/
theorem isKawaharaLimitSolution_iff_explicit {L T : ℝ} [Fact (0 < L)] {u₀ : AddCircle L → ℝ}
    {u : ℝ → AddCircle L → ℝ} : IsKawaharaLimitSolution L T u₀ u ↔ HasInitialL2Trace L u u₀ ∧
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        weakPartial L T ⊤ 5 1 0 u z.1 z.2 + u z.1 z.2 * weakPartial L T ⊤ 5 0 1 u z.1 z.2 +
          weakPartial L T ⊤ 5 0 3 u z.1 z.2 - weakPartial L T ⊤ 5 0 5 u z.1 z.2 = 0 := by
  simp only [isKawaharaLimitSolution_iff, isGenKawaharaLimitSolution_iff, deriv_burgersFlux]

/-- Cubic-quadratic scalar flux `f(u) = σ u^2 / 2 + u^3 / 3` of generalized Kawahara. -/
def genKawaharaFlux (σ a : ℝ) : ℝ := σ * a ^ 2 / 2 + a ^ 3 / 3
theorem genKawaharaFlux_def (σ a : ℝ) : genKawaharaFlux σ a = σ * a ^ 2 / 2 + a ^ 3 / 3 := by rfl
@[simp] theorem genKawaharaFlux_apply (σ a : ℝ) :
    genKawaharaFlux σ a = σ * a ^ 2 / 2 + a ^ 3 / 3 := by rfl

theorem contDiff_genKawaharaFlux (σ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (genKawaharaFlux σ) := by
  rw [funext (genKawaharaFlux_apply σ)]
  exact ((contDiff_const.mul (contDiff_id.pow 2)).div_const 2).add ((contDiff_id.pow 3).div_const 3)

@[simp] theorem deriv_genKawaharaFlux (σ a : ℝ) : deriv (genKawaharaFlux σ) a = σ * a + a ^ 2 := by
  rw [funext (genKawaharaFlux_apply σ)]
  exact (((((hasDerivAt_id a).pow 2).const_mul σ).div_const 2).add
    (((hasDerivAt_id a).pow 3).div_const 3) |>.congr_deriv (by dsimp; ring)).deriv

/-- Quadratic relaxation energy weights `(1, τ, τ, τ, τ)` for the five-component Kawahara system. -/
def kawaharaWeights (τ : ℝ) : Fin 5 → ℝ := ![1, τ, τ, τ, τ]
theorem kawaharaWeights_def (τ : ℝ) : kawaharaWeights τ = ![1, τ, τ, τ, τ] := by rfl
@[simp] theorem kawaharaWeights_zero (τ : ℝ) : kawaharaWeights τ 0 = 1 := by rfl
@[simp] theorem kawaharaWeights_one (τ : ℝ) : kawaharaWeights τ 1 = τ := by rfl
@[simp] theorem kawaharaWeights_two (τ : ℝ) : kawaharaWeights τ 2 = τ := by rfl
@[simp] theorem kawaharaWeights_three (τ : ℝ) : kawaharaWeights τ 3 = τ := by rfl
@[simp] theorem kawaharaWeights_four (τ : ℝ) : kawaharaWeights τ 4 = τ := by rfl
theorem kawaharaWeights_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (j : Fin 5) : 0 ≤ kawaharaWeights τ j := by
  fin_cases j <;> simp [hτ]
theorem kawaharaWeights_pos {τ : ℝ} (hτ : 0 < τ) (j : Fin 5) : 0 < kawaharaWeights τ j := by
  fin_cases j <;> simp [hτ]

/-- Flux vector `(f(q₀) + q₂ - q₄, τ⁻¹ q₃, -τ⁻¹ q₂, τ⁻¹ q₁, -τ⁻¹ q₀)` of the first naive Kawahara
relaxation system approximating `∂_x^3 u` by `∂_x q₂`. -/
def kawaharaNaive1Flux (f : ℝ → ℝ) (τ : ℝ) : Fin 5 → (Fin 5 → ℝ) → ℝ :=
  ![fun q ↦ f (q 0) + q 2 - q 4, fun q ↦ τ⁻¹ * q 3, fun q ↦ -τ⁻¹ * q 2,
    fun q ↦ τ⁻¹ * q 1, fun q ↦ -τ⁻¹ * q 0]
theorem kawaharaNaive1Flux_def (f : ℝ → ℝ) (τ : ℝ) : kawaharaNaive1Flux f τ =
    ![fun q ↦ f (q 0) + q 2 - q 4, fun q ↦ τ⁻¹ * q 3, fun q ↦ -τ⁻¹ * q 2,
      fun q ↦ τ⁻¹ * q 1, fun q ↦ -τ⁻¹ * q 0] := by rfl
@[simp] theorem kawaharaNaive1Flux_zero (f : ℝ → ℝ) (τ : ℝ) (q : Fin 5 → ℝ) :
    kawaharaNaive1Flux f τ 0 q = f (q 0) + q 2 - q 4 := by rfl
@[simp] theorem kawaharaNaive1Flux_one (f τ q) : kawaharaNaive1Flux f τ 1 q = τ⁻¹ * q 3 := by rfl
@[simp] theorem kawaharaNaive1Flux_two (f τ q) : kawaharaNaive1Flux f τ 2 q = -τ⁻¹ * q 2 := by rfl
@[simp] theorem kawaharaNaive1Flux_three (f τ q) : kawaharaNaive1Flux f τ 3 q = τ⁻¹ * q 1 := by rfl
@[simp] theorem kawaharaNaive1Flux_four (f τ q) : kawaharaNaive1Flux f τ 4 q = -τ⁻¹ * q 0 := by rfl

/-- Source vector `(0, τ⁻¹ q₄, -τ⁻¹ q₃, τ⁻¹ q₂, -τ⁻¹ q₁)` of the first naive Kawahara system. -/
def kawaharaNaive1Source (τ : ℝ) : Fin 5 → (Fin 5 → ℝ) → ℝ :=
  ![fun _ ↦ 0, fun q ↦ τ⁻¹ * q 4, fun q ↦ -τ⁻¹ * q 3, fun q ↦ τ⁻¹ * q 2, fun q ↦ -τ⁻¹ * q 1]
theorem kawaharaNaive1Source_def (τ : ℝ) : kawaharaNaive1Source τ =
    ![fun _ ↦ 0, fun q ↦ τ⁻¹ * q 4, fun q ↦ -τ⁻¹ * q 3, fun q ↦ τ⁻¹ * q 2,
      fun q ↦ -τ⁻¹ * q 1] := by rfl
@[simp] theorem kawaharaNaive1Source_zero (τ q) : kawaharaNaive1Source τ 0 q = 0 := by rfl
@[simp] theorem kawaharaNaive1Source_one (τ q) : kawaharaNaive1Source τ 1 q = τ⁻¹ * q 4 := by rfl
@[simp] theorem kawaharaNaive1Source_two (τ q) : kawaharaNaive1Source τ 2 q = -τ⁻¹ * q 3 := by rfl
@[simp] theorem kawaharaNaive1Source_three (τ q) : kawaharaNaive1Source τ 3 q = τ⁻¹ * q 2 := by rfl
@[simp] theorem kawaharaNaive1Source_four (τ q) : kawaharaNaive1Source τ 4 q = -τ⁻¹ * q 1 := by rfl

/-- Flux vector `(f(q₀) - q₄, τ⁻¹ q₃, -τ⁻¹ q₂, τ⁻¹ q₁, -τ⁻¹ q₀)` of the second naive Kawahara
relaxation system approximating `∂_x^3 u` by `q₃`. -/
def kawaharaNaive2Flux (f : ℝ → ℝ) (τ : ℝ) : Fin 5 → (Fin 5 → ℝ) → ℝ :=
  ![fun q ↦ f (q 0) - q 4, fun q ↦ τ⁻¹ * q 3, fun q ↦ -τ⁻¹ * q 2,
    fun q ↦ τ⁻¹ * q 1, fun q ↦ -τ⁻¹ * q 0]
theorem kawaharaNaive2Flux_def (f : ℝ → ℝ) (τ : ℝ) : kawaharaNaive2Flux f τ =
    ![fun q ↦ f (q 0) - q 4, fun q ↦ τ⁻¹ * q 3, fun q ↦ -τ⁻¹ * q 2,
      fun q ↦ τ⁻¹ * q 1, fun q ↦ -τ⁻¹ * q 0] := by rfl
@[simp] theorem kawaharaNaive2Flux_zero (f τ q) :
    kawaharaNaive2Flux f τ 0 q = f (q 0) - q 4 := by rfl
@[simp] theorem kawaharaNaive2Flux_one (f τ q) : kawaharaNaive2Flux f τ 1 q = τ⁻¹ * q 3 := by rfl
@[simp] theorem kawaharaNaive2Flux_two (f τ q) : kawaharaNaive2Flux f τ 2 q = -τ⁻¹ * q 2 := by rfl
@[simp] theorem kawaharaNaive2Flux_three (f τ q) : kawaharaNaive2Flux f τ 3 q = τ⁻¹ * q 1 := by rfl
@[simp] theorem kawaharaNaive2Flux_four (f τ q) : kawaharaNaive2Flux f τ 4 q = -τ⁻¹ * q 0 := by rfl

/-- Source vector `(-q₃, τ⁻¹ q₄, -τ⁻¹ q₃, τ⁻¹ q₂, -τ⁻¹ q₁)` of the second naive Kawahara system. -/
def kawaharaNaive2Source (τ : ℝ) : Fin 5 → (Fin 5 → ℝ) → ℝ :=
  ![fun q ↦ -q 3, fun q ↦ τ⁻¹ * q 4, fun q ↦ -τ⁻¹ * q 3, fun q ↦ τ⁻¹ * q 2, fun q ↦ -τ⁻¹ * q 1]
theorem kawaharaNaive2Source_def (τ : ℝ) : kawaharaNaive2Source τ =
    ![fun q ↦ -q 3, fun q ↦ τ⁻¹ * q 4, fun q ↦ -τ⁻¹ * q 3, fun q ↦ τ⁻¹ * q 2,
      fun q ↦ -τ⁻¹ * q 1] := by rfl
@[simp] theorem kawaharaNaive2Source_zero (τ q) : kawaharaNaive2Source τ 0 q = -q 3 := by rfl
@[simp] theorem kawaharaNaive2Source_one (τ q) : kawaharaNaive2Source τ 1 q = τ⁻¹ * q 4 := by rfl
@[simp] theorem kawaharaNaive2Source_two (τ q) : kawaharaNaive2Source τ 2 q = -τ⁻¹ * q 3 := by rfl
@[simp] theorem kawaharaNaive2Source_three (τ q) : kawaharaNaive2Source τ 3 q = τ⁻¹ * q 2 := by rfl
@[simp] theorem kawaharaNaive2Source_four (τ q) : kawaharaNaive2Source τ 4 q = -τ⁻¹ * q 1 := by rfl

/-- Flux vector `(f(q₀) - q₄, -τ⁻¹ q₁ + τ⁻¹ q₃, -τ⁻¹ q₂, τ⁻¹ q₁, -τ⁻¹ q₀)` of the proposed
energy-conservative hyperbolic Kawahara system. -/
def kawaharaFlux (f : ℝ → ℝ) (τ : ℝ) : Fin 5 → (Fin 5 → ℝ) → ℝ :=
  ![fun q ↦ f (q 0) - q 4, fun q ↦ -τ⁻¹ * q 1 + τ⁻¹ * q 3, fun q ↦ -τ⁻¹ * q 2,
    fun q ↦ τ⁻¹ * q 1, fun q ↦ -τ⁻¹ * q 0]
theorem kawaharaFlux_def (f : ℝ → ℝ) (τ : ℝ) : kawaharaFlux f τ =
    ![fun q ↦ f (q 0) - q 4, fun q ↦ -τ⁻¹ * q 1 + τ⁻¹ * q 3, fun q ↦ -τ⁻¹ * q 2,
      fun q ↦ τ⁻¹ * q 1, fun q ↦ -τ⁻¹ * q 0] := by rfl
@[simp] theorem kawaharaFlux_zero (f τ q) : kawaharaFlux f τ 0 q = f (q 0) - q 4 := by rfl
@[simp] theorem kawaharaFlux_one (f : ℝ → ℝ) (τ : ℝ) (q : Fin 5 → ℝ) :
    kawaharaFlux f τ 1 q = -τ⁻¹ * q 1 + τ⁻¹ * q 3 := by rfl
@[simp] theorem kawaharaFlux_two (f τ q) : kawaharaFlux f τ 2 q = -τ⁻¹ * q 2 := by rfl
@[simp] theorem kawaharaFlux_three (f τ q) : kawaharaFlux f τ 3 q = τ⁻¹ * q 1 := by rfl
@[simp] theorem kawaharaFlux_four (f τ q) : kawaharaFlux f τ 4 q = -τ⁻¹ * q 0 := by rfl

/-- Source vector `(0, τ⁻¹ q₄, -τ⁻¹ q₃, τ⁻¹ q₂, -τ⁻¹ q₁)` of the hyperbolic Kawahara system. -/
def kawaharaSource (τ : ℝ) : Fin 5 → (Fin 5 → ℝ) → ℝ :=
  ![fun _ ↦ 0, fun q ↦ τ⁻¹ * q 4, fun q ↦ -τ⁻¹ * q 3, fun q ↦ τ⁻¹ * q 2, fun q ↦ -τ⁻¹ * q 1]
theorem kawaharaSource_def (τ : ℝ) : kawaharaSource τ =
    ![fun _ ↦ 0, fun q ↦ τ⁻¹ * q 4, fun q ↦ -τ⁻¹ * q 3, fun q ↦ τ⁻¹ * q 2,
      fun q ↦ -τ⁻¹ * q 1] := by rfl
@[simp] theorem kawaharaSource_zero (τ q) : kawaharaSource τ 0 q = 0 := by rfl
@[simp] theorem kawaharaSource_one (τ q) : kawaharaSource τ 1 q = τ⁻¹ * q 4 := by rfl
@[simp] theorem kawaharaSource_two (τ q) : kawaharaSource τ 2 q = -τ⁻¹ * q 3 := by rfl
@[simp] theorem kawaharaSource_three (τ q) : kawaharaSource τ 3 q = τ⁻¹ * q 2 := by rfl
@[simp] theorem kawaharaSource_four (τ q) : kawaharaSource τ 4 q = -τ⁻¹ * q 1 := by rfl

/-- Entropy flux `ψ(q) = ψ_f(q₀) - q₀ q₄ - q₁^2 / 2 + q₁ q₃ - q₂^2 / 2` paired with
`weightedQuadraticEntropy (kawaharaWeights τ)`. -/
def kawaharaEntropyFlux (f : ℝ → ℝ) (q : Fin 5 → ℝ) : ℝ :=
  scalarEntropyFlux f (q 0) - q 0 * q 4 - (q 1) ^ 2 / 2 + q 1 * q 3 - (q 2) ^ 2 / 2
theorem kawaharaEntropyFlux_def (f : ℝ → ℝ) (q : Fin 5 → ℝ) : kawaharaEntropyFlux f q =
    scalarEntropyFlux f (q 0) - q 0 * q 4 - (q 1) ^ 2 / 2 + q 1 * q 3 - (q 2) ^ 2 / 2 := by rfl
@[simp] theorem kawaharaEntropyFlux_apply (f : ℝ → ℝ) (q : Fin 5 → ℝ) : kawaharaEntropyFlux f q =
    scalarEntropyFlux f (q 0) - q 0 * q 4 - (q 1) ^ 2 / 2 + q 1 * q 3 - (q 2) ^ 2 / 2 := by rfl

/-- Dafermos periodic weak entropy solution of the generalized hyperbolic Kawahara system. -/
def IsGenKawaharaEntropySolution (L T : ℝ) [Fact (0 < L)] (f : ℝ → ℝ) (τ : ℝ)
    (qInit : Fin 5 → AddCircle L → ℝ) (q : Fin 5 → ℝ → AddCircle L → ℝ) : Prop :=
  IsPeriodicEntropySolution L T (kawaharaFlux f τ) (kawaharaSource τ)
    (weightedQuadraticEntropy (kawaharaWeights τ)) (kawaharaEntropyFlux f) (fun _ ↦ 0) qInit q
theorem isGenKawaharaEntropySolution_def (L T : ℝ) [Fact (0 < L)] (f : ℝ → ℝ) (τ : ℝ)
    (qInit : Fin 5 → AddCircle L → ℝ) (q : Fin 5 → ℝ → AddCircle L → ℝ) :
    IsGenKawaharaEntropySolution L T f τ qInit q = IsPeriodicEntropySolution L T (kawaharaFlux f τ)
      (kawaharaSource τ) (weightedQuadraticEntropy (kawaharaWeights τ)) (kawaharaEntropyFlux f)
      (fun _ ↦ 0) qInit q := by rfl
@[simp] theorem isGenKawaharaEntropySolution_iff {L T : ℝ} [Fact (0 < L)] {f : ℝ → ℝ} {τ : ℝ}
    {qInit : Fin 5 → AddCircle L → ℝ} {q : Fin 5 → ℝ → AddCircle L → ℝ} :
    IsGenKawaharaEntropySolution L T f τ qInit q ↔ IsPeriodicEntropySolution L T (kawaharaFlux f τ)
      (kawaharaSource τ) (weightedQuadraticEntropy (kawaharaWeights τ)) (kawaharaEntropyFlux f)
      (fun _ ↦ 0) qInit q := by rfl

/-- Dafermos periodic weak entropy solution of the hyperbolic Kawahara system with Burgers flux. -/
def IsKawaharaEntropySolution (L T : ℝ) [Fact (0 < L)] (τ : ℝ)
    (qInit : Fin 5 → AddCircle L → ℝ) (q : Fin 5 → ℝ → AddCircle L → ℝ) : Prop :=
  IsGenKawaharaEntropySolution L T burgersFlux τ qInit q
theorem isKawaharaEntropySolution_def (L T : ℝ) [Fact (0 < L)] (τ : ℝ)
    (qInit : Fin 5 → AddCircle L → ℝ) (q : Fin 5 → ℝ → AddCircle L → ℝ) :
    IsKawaharaEntropySolution L T τ qInit q =
      IsGenKawaharaEntropySolution L T burgersFlux τ qInit q := by rfl
@[simp] theorem isKawaharaEntropySolution_iff {L T : ℝ} [Fact (0 < L)] {τ : ℝ}
    {qInit : Fin 5 → AddCircle L → ℝ} {q : Fin 5 → ℝ → AddCircle L → ℝ} :
    IsKawaharaEntropySolution L T τ qInit q ↔
      IsGenKawaharaEntropySolution L T burgersFlux τ qInit q := by rfl

private lemma contDiff_coord5 (i : Fin 5) : ContDiff ℝ 1 (fun q : Fin 5 → ℝ ↦ q i) :=
  contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) i
private lemma contDiff_kawEntropy (τ : ℝ) :
    ContDiff ℝ 1 (weightedQuadraticEntropy (kawaharaWeights τ)) := by
  rw [funext (weightedQuadraticEntropy_apply (kawaharaWeights τ))]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_coord5 j).pow 2)
private lemma contDiff_kawEntropyFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (kawaharaEntropyFlux f) := by
  rw [funext (kawaharaEntropyFlux_apply f)]
  exact (((((contDiff_one_scalarEntropyFlux hf).comp (contDiff_coord5 0)).sub
    ((contDiff_coord5 0).mul (contDiff_coord5 4))).sub (((contDiff_coord5 1).pow 2).div_const 2))
    |>.add ((contDiff_coord5 1).mul (contDiff_coord5 3))).sub
    (((contDiff_coord5 2).pow 2).div_const 2)
private lemma hasDerivAt_kaw_fn {f : ℝ → ℝ} (g : ℝ → ℝ) {d x : ℝ} (h : HasDerivAt f d x)
    (heq : ∀ y, g y = f y) : HasDerivAt g d x := h.congr_of_eventuallyEq (.of_forall heq)

private lemma hasDerivAt_integral_c1_lift_kaw {L : ℝ} [Fact (0 < L)] {F : ℝ → AddCircle L → ℝ}
    (hF_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ F z.1 z.2)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x : AddCircle L, F t x)
      (∫ x : AddCircle L, periodicTestTimeDeriv F t₀ x) t₀ := by
  let F' : ℝ → AddCircle L → ℝ := fun t x ↦ periodicTestTimeDeriv F t x
  have hF_cont : Continuous (fun z : ℝ × AddCircle L ↦ F z.1 z.2) :=
    continuous_uncurry_lift hF_c1.continuous
  have hF'_cont : Continuous (fun z : ℝ × AddCircle L ↦ F' z.1 z.2) := by
    refine continuous_uncurry_lift ?_
    rw [show (fun z : ℝ × ℝ ↦ F' z.1 (z.2 : AddCircle L)) =
        fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ F w.1 w.2) z (1, 0) from funext fun ⟨s, y⟩ ↦ by
      dsimp only [F']; rw [periodicTestTimeDeriv_apply]
      have hfd : HasFDerivAt (fun w : ℝ × ℝ ↦ F w.1 w.2)
          (fderiv ℝ (fun w : ℝ × ℝ ↦ F w.1 w.2) (s, y)) (s, y) :=
        (hF_c1.differentiable one_ne_zero (s, y)).hasFDerivAt
      exact (hfd.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      (hF_c1.continuous_fderiv one_ne_zero)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ (X := AddCircle L)))
    |>.exists_bound_of_continuousOn (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ univ) hF'_cont.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Icc (t₀ - 1) (t₀ + 1)) (bound := fun _ ↦ C) (Icc_mem_nhds (by linarith) (by linarith))
    (.of_forall fun s ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall fun x s hs ↦ hC (s, x) ⟨hs, mem_univ x⟩) (integrable_const C)
    (.of_forall fun x s _ ↦ by
      induction x using QuotientAddGroup.induction_on with
      | H y =>
        dsimp only [F']; rw [periodicTestTimeDeriv_apply]
        exact (((hF_c1.comp (contDiff_id.prodMk (contDiff_const (c := y)))).differentiable
          one_ne_zero s).hasDerivAt.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)))).2

private def kawNaiveEntropyFlux (f : ℝ → ℝ) (q : Fin 5 → ℝ) : ℝ :=
  scalarEntropyFlux f (q 0) - q 0 * q 4 + q 1 * q 3 - (q 2) ^ 2 / 2

private lemma contDiff_kawNaiveEntropyFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (kawNaiveEntropyFlux f) := by
  rw [show kawNaiveEntropyFlux f = fun q ↦
    scalarEntropyFlux f (q 0) - q 0 * q 4 + q 1 * q 3 - (q 2) ^ 2 / 2 from rfl]
  exact ((((contDiff_one_scalarEntropyFlux hf).comp (contDiff_coord5 0)).sub
    ((contDiff_coord5 0).mul (contDiff_coord5 4))).add
    ((contDiff_coord5 1).mul (contDiff_coord5 3))).sub (((contDiff_coord5 2).pow 2).div_const 2)

private lemma hasDerivAt_kawEnergy_of_pt {L τ t₀ : ℝ} [Fact (0 < L)]
    {q : Fin 5 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 5, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2))
    {Ψf : (Fin 5 → ℝ) → ℝ} (hΨf : ContDiff ℝ 1 Ψf) {R : AddCircle L → ℝ} (hR : Continuous R)
    (hpt : ∀ y : ℝ, deriv (fun s ↦ weightedQuadraticEntropy (kawaharaWeights τ)
        (fun i ↦ q i s (y : AddCircle L))) t₀ +
      deriv (fun r : ℝ ↦ Ψf (fun i ↦ q i t₀ (r : AddCircle L))) y = R (y : AddCircle L)) :
    HasDerivAt (fun t ↦ ∫ x : AddCircle L,
        weightedQuadraticEntropy (kawaharaWeights τ) (fun i ↦ q i t x))
      (∫ x : AddCircle L, R x) t₀ := by
  have hQ_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ fun i : Fin 5 ↦ q i z.1 z.2) := contDiff_pi.2 hq_c1
  let F : ℝ → AddCircle L → ℝ := fun t x ↦
    weightedQuadraticEntropy (kawaharaWeights τ) (fun i ↦ q i t x)
  have hd_int := hasDerivAt_integral_c1_lift_kaw (F := F) ((contDiff_kawEntropy τ).comp hQ_c1) t₀
  let Ψ : AddCircle L → ℝ := fun x ↦ Ψf (fun i ↦ q i t₀ x)
  have hΨ_c1 : ContDiff ℝ 1 (spaceCover Ψ) := by
    rw [spaceCover_def]; exact (hΨf.comp hQ_c1).comp (contDiff_const.prodMk contDiff_id)
  have hpt' : ∀ x : AddCircle L, periodicTestTimeDeriv F t₀ x = R x - periodicSpaceDeriv Ψ x :=
    fun x ↦ by
      induction x using QuotientAddGroup.induction_on with
      | H y =>
        rw [periodicTestTimeDeriv_apply, periodicSpaceDeriv_coe, spaceCover_def]
        linarith [hpt y]
  have hi_R : Integrable R volume :=
    hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_Ψx : Integrable (periodicSpaceDeriv Ψ) volume := by
    refine ((QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples L)).isQuotientMap
      |>.continuous_iff.2 ?_).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show periodicSpaceDeriv Ψ ∘ QuotientAddGroup.mk = deriv (spaceCover Ψ) from
      funext (periodicSpaceDeriv_coe Ψ)]; exact hΨ_c1.continuous_deriv le_rfl
  rwa [integral_congr_ae (.of_forall hpt'), integral_sub hi_R hi_Ψx,
    integral_periodicSpaceDeriv_eq_zero hΨ_c1, sub_zero] at hd_int

private lemma deriv_kawEntropy_pt {L τ : ℝ} {q : Fin 5 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 5, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2)) (t y : ℝ) :
    deriv (fun s ↦ weightedQuadraticEntropy (kawaharaWeights τ)
        (fun i ↦ q i s (y : AddCircle L))) t =
      q 0 t y * deriv (fun s ↦ q 0 s (y : AddCircle L)) t +
        τ * q 1 t y * deriv (fun s ↦ q 1 s (y : AddCircle L)) t +
        τ * q 2 t y * deriv (fun s ↦ q 2 s (y : AddCircle L)) t +
        τ * q 3 t y * deriv (fun s ↦ q 3 s (y : AddCircle L)) t +
        τ * q 4 t y * deriv (fun s ↦ q 4 s (y : AddCircle L)) t := by
  have hdt (i : Fin 5) : HasDerivAt (fun s : ℝ ↦ q i s (y : AddCircle L))
      (deriv (fun s : ℝ ↦ q i s (y : AddCircle L)) t) t :=
    hasDerivAt_kaw_fn _ (((hq_c1 i).comp (contDiff_id.prodMk (contDiff_const (c := y))))
      |>.differentiable one_ne_zero t).hasDerivAt fun _ ↦ rfl
  have hd0 : HasDerivAt (fun s ↦ weightedQuadraticEntropy (kawaharaWeights τ)
      (fun i ↦ q i s (y : AddCircle L)))
      (∑ i : Fin 5, kawaharaWeights τ i * q i t y * deriv (fun s : ℝ ↦ q i s (y : AddCircle L)) t)
      t := hasDerivAt_kaw_fn _ (HasDerivAt.sum (u := Finset.univ) fun i _ ↦
        (((hdt i).pow 2).const_mul (kawaharaWeights τ i / 2)).congr_deriv (by ring))
      fun s ↦ by simp [weightedQuadraticEntropy_apply]
  rw [hd0.deriv, Fin.sum_univ_five]; simp

private lemma deriv_kawNaiveFlux_pt {L : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {q : Fin 5 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 5, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2)) (t y : ℝ) :
    deriv (fun r : ℝ ↦ kawNaiveEntropyFlux f (fun i ↦ q i t (r : AddCircle L))) y =
      q 0 t y * deriv f (q 0 t y) * deriv (fun r : ℝ ↦ q 0 t (r : AddCircle L)) y -
        deriv (fun r : ℝ ↦ q 0 t (r : AddCircle L)) y * q 4 t y -
        q 0 t y * deriv (fun r : ℝ ↦ q 4 t (r : AddCircle L)) y +
        deriv (fun r : ℝ ↦ q 1 t (r : AddCircle L)) y * q 3 t y +
        q 1 t y * deriv (fun r : ℝ ↦ q 3 t (r : AddCircle L)) y -
        q 2 t y * deriv (fun r : ℝ ↦ q 2 t (r : AddCircle L)) y := by
  have hdx (i : Fin 5) : HasDerivAt (fun r : ℝ ↦ q i t (r : AddCircle L))
      (deriv (fun r : ℝ ↦ q i t (r : AddCircle L)) y) y :=
    hasDerivAt_kaw_fn _ (((hq_c1 i).comp ((contDiff_const (c := t)).prodMk contDiff_id))
      |>.differentiable one_ne_zero y).hasDerivAt fun _ ↦ rfl
  have hd0 := hasDerivAt_kaw_fn
    (fun r : ℝ ↦ kawNaiveEntropyFlux f (fun i ↦ q i t (r : AddCircle L)))
    (((((hasDerivAt_scalarEntropyFlux hf (q 0 t y)).comp y (hdx 0)).sub
      ((hdx 0).mul (hdx 4))).add ((hdx 1).mul (hdx 3))).sub (((hdx 2).pow 2).div_const 2))
    fun _ ↦ rfl
  rw [hd0.deriv]; ring

private lemma kaw_hdx {L : ℝ} {q : Fin 5 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 5, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2)) (i : Fin 5) (t y : ℝ) :
    HasDerivAt (fun r : ℝ ↦ q i t (r : AddCircle L))
      (deriv (fun r : ℝ ↦ q i t (r : AddCircle L)) y) y :=
  hasDerivAt_kaw_fn _ (((hq_c1 i).comp ((contDiff_const (c := t)).prodMk contDiff_id))
    |>.differentiable one_ne_zero y).hasDerivAt fun _ ↦ rfl

private lemma kaw_aux234 {L τ : ℝ} (hτ : τ ≠ 0) {q : Fin 5 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 5, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2)) {t y : ℝ}
    (hb2 : deriv (fun s ↦ q 2 s (y : AddCircle L)) t +
      deriv (fun r : ℝ ↦ -τ⁻¹ * q 2 t (r : AddCircle L)) y = -τ⁻¹ * q 3 t y)
    (hb3 : deriv (fun s ↦ q 3 s (y : AddCircle L)) t +
      deriv (fun r : ℝ ↦ τ⁻¹ * q 1 t (r : AddCircle L)) y = τ⁻¹ * q 2 t y)
    (hb4 : deriv (fun s ↦ q 4 s (y : AddCircle L)) t +
      deriv (fun r : ℝ ↦ -τ⁻¹ * q 0 t (r : AddCircle L)) y = -τ⁻¹ * q 1 t y) :
    τ * deriv (fun s ↦ q 2 s (y : AddCircle L)) t =
        deriv (fun r : ℝ ↦ q 2 t (r : AddCircle L)) y - q 3 t y ∧
      τ * deriv (fun s ↦ q 3 s (y : AddCircle L)) t =
        -deriv (fun r : ℝ ↦ q 1 t (r : AddCircle L)) y + q 2 t y ∧
      τ * deriv (fun s ↦ q 4 s (y : AddCircle L)) t =
        deriv (fun r : ℝ ↦ q 0 t (r : AddCircle L)) y - q 1 t y := by
  rw [(hasDerivAt_kaw_fn _ ((kaw_hdx hq_c1 2 t y).const_mul (-τ⁻¹)) fun _ ↦ rfl).deriv] at hb2
  rw [(hasDerivAt_kaw_fn _ ((kaw_hdx hq_c1 1 t y).const_mul τ⁻¹) fun _ ↦ rfl).deriv] at hb3
  rw [(hasDerivAt_kaw_fn _ ((kaw_hdx hq_c1 0 t y).const_mul (-τ⁻¹)) fun _ ↦ rfl).deriv] at hb4
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (τ * ·) hb2; field_simp at h; linarith
  · have h := congrArg (τ * ·) hb3; field_simp at h; linarith
  · have h := congrArg (τ * ·) hb4; field_simp at h; linarith

/-- Classical energy rate `d/dt ∫_Ω η(q) dx = ∫_Ω (-q₀ ∂_x q₂) dx` for the first naive Kawahara
relaxation system. -/
theorem hasDerivAt_kawaharaNaive1Energy_of_classical {L τ t₀ : ℝ} [Fact (0 < L)] (hτ : τ ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {q : Fin 5 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 5, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2))
    (hbal : ∀ (j : Fin 5) (x : ℝ), deriv (fun s ↦ q j s (x : AddCircle L)) t₀ +
      deriv (fun y : ℝ ↦ kawaharaNaive1Flux f τ j (fun i ↦ q i t₀ (y : AddCircle L))) x =
        kawaharaNaive1Source τ j (fun i ↦ q i t₀ (x : AddCircle L))) :
    HasDerivAt (fun t ↦ ∫ x : AddCircle L,
        weightedQuadraticEntropy (kawaharaWeights τ) (fun i ↦ q i t x))
      (∫ x : AddCircle L, (-q 0 t₀ x * periodicSpaceDeriv (q 2 t₀) x)) t₀ := by
  have hq0_cont : Continuous (q 0 t₀) :=
    (continuous_uncurry_lift (hq_c1 0).continuous).comp (continuous_const.prodMk continuous_id)
  have hq2x_cont : Continuous (periodicSpaceDeriv (q 2 t₀)) := by
    rw [(QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples L)).isQuotientMap
      |>.continuous_iff, show periodicSpaceDeriv (q 2 t₀) ∘ QuotientAddGroup.mk =
        deriv ((fun z : ℝ × ℝ ↦ q 2 z.1 z.2) ∘ fun x : ℝ ↦ (t₀, id x)) from
        funext fun y ↦ by rw [Function.comp_apply, periodicSpaceDeriv_coe, spaceCover_def]; rfl]
    exact ((hq_c1 2).comp ((contDiff_const (c := t₀)).prodMk contDiff_id)).continuous_deriv le_rfl
  refine hasDerivAt_kawEnergy_of_pt hq_c1 (contDiff_kawNaiveEntropyFlux hf)
    (hq0_cont.neg.mul hq2x_cont) fun y ↦ ?_
  rw [deriv_kawEntropy_pt hq_c1 t₀ y, deriv_kawNaiveFlux_pt hf hq_c1 t₀ y, periodicSpaceDeriv_coe,
    spaceCover_def]
  obtain ⟨hm2, hm3, hm4⟩ := kaw_aux234 hτ hq_c1 (hbal 2 y) (hbal 3 y) (hbal 4 y)
  have hb0 := hbal 0 y; have hb1 := hbal 1 y
  rw [(hasDerivAt_kaw_fn (fun r : ℝ ↦ kawaharaNaive1Flux f τ 0 (fun i ↦ q i t₀ r))
    ((((hf.differentiable one_ne_zero (q 0 t₀ y)).hasDerivAt.comp y (kaw_hdx hq_c1 0 t₀ y)).add
      (kaw_hdx hq_c1 2 t₀ y)).sub (kaw_hdx hq_c1 4 t₀ y)) fun _ ↦ rfl).deriv,
    kawaharaNaive1Source_zero] at hb0
  rw [(hasDerivAt_kaw_fn (fun r : ℝ ↦ kawaharaNaive1Flux f τ 1 (fun i ↦ q i t₀ r))
    ((kaw_hdx hq_c1 3 t₀ y).const_mul τ⁻¹) fun _ ↦ rfl).deriv, kawaharaNaive1Source_one] at hb1
  have hm1 : τ * deriv (fun s : ℝ ↦ q 1 s (y : AddCircle L)) t₀ =
      -deriv (fun r : ℝ ↦ q 3 t₀ (r : AddCircle L)) y + q 4 t₀ y := by
    have h := congrArg (τ * ·) hb1; field_simp at h; linarith
  linear_combination q 0 t₀ y * hb0 + q 1 t₀ y * hm1 + q 2 t₀ y * hm2 +
    q 3 t₀ y * hm3 + q 4 t₀ y * hm4

/-- Classical energy rate `d/dt ∫_Ω η(q) dx = ∫_Ω (-q₀ q₃) dx` for the second naive Kawahara
relaxation system. -/
theorem hasDerivAt_kawaharaNaive2Energy_of_classical {L τ t₀ : ℝ} [Fact (0 < L)] (hτ : τ ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {q : Fin 5 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 5, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2))
    (hbal : ∀ (j : Fin 5) (x : ℝ), deriv (fun s ↦ q j s (x : AddCircle L)) t₀ +
      deriv (fun y : ℝ ↦ kawaharaNaive2Flux f τ j (fun i ↦ q i t₀ (y : AddCircle L))) x =
        kawaharaNaive2Source τ j (fun i ↦ q i t₀ (x : AddCircle L))) :
    HasDerivAt (fun t ↦ ∫ x : AddCircle L,
        weightedQuadraticEntropy (kawaharaWeights τ) (fun i ↦ q i t x))
      (∫ x : AddCircle L, (-q 0 t₀ x * q 3 t₀ x)) t₀ := by
  have hq0_cont : Continuous (q 0 t₀) :=
    (continuous_uncurry_lift (hq_c1 0).continuous).comp (continuous_const.prodMk continuous_id)
  have hq3_cont : Continuous (q 3 t₀) :=
    (continuous_uncurry_lift (hq_c1 3).continuous).comp (continuous_const.prodMk continuous_id)
  refine hasDerivAt_kawEnergy_of_pt hq_c1 (contDiff_kawNaiveEntropyFlux hf)
    (hq0_cont.neg.mul hq3_cont) fun y ↦ ?_
  rw [deriv_kawEntropy_pt hq_c1 t₀ y, deriv_kawNaiveFlux_pt hf hq_c1 t₀ y]
  obtain ⟨hm2, hm3, hm4⟩ := kaw_aux234 hτ hq_c1 (hbal 2 y) (hbal 3 y) (hbal 4 y)
  have hb0 := hbal 0 y; have hb1 := hbal 1 y
  rw [(hasDerivAt_kaw_fn (fun r : ℝ ↦ kawaharaNaive2Flux f τ 0 (fun i ↦ q i t₀ r))
    (((hf.differentiable one_ne_zero (q 0 t₀ y)).hasDerivAt.comp y (kaw_hdx hq_c1 0 t₀ y)).sub
      (kaw_hdx hq_c1 4 t₀ y)) fun _ ↦ rfl).deriv, kawaharaNaive2Source_zero] at hb0
  rw [(hasDerivAt_kaw_fn (fun r : ℝ ↦ kawaharaNaive2Flux f τ 1 (fun i ↦ q i t₀ r))
    ((kaw_hdx hq_c1 3 t₀ y).const_mul τ⁻¹) fun _ ↦ rfl).deriv, kawaharaNaive2Source_one] at hb1
  have hm1 : τ * deriv (fun s : ℝ ↦ q 1 s (y : AddCircle L)) t₀ =
      -deriv (fun r : ℝ ↦ q 3 t₀ (r : AddCircle L)) y + q 4 t₀ y := by
    have h := congrArg (τ * ·) hb1; field_simp at h; linarith
  linear_combination q 0 t₀ y * hb0 + q 1 t₀ y * hm1 + q 2 t₀ y * hm2 +
    q 3 t₀ y * hm3 + q 4 t₀ y * hm4

private lemma classical_kaw_entropy_eq {L τ : ℝ} (hτ : τ ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {q : Fin 5 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 5, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2)) {t y : ℝ}
    (hbal : ∀ j : Fin 5, deriv (fun s ↦ q j s (y : AddCircle L)) t +
      deriv (fun r : ℝ ↦ kawaharaFlux f τ j (fun i ↦ q i t (r : AddCircle L))) y =
        kawaharaSource τ j (fun i ↦ q i t (y : AddCircle L))) :
    deriv (fun s ↦ weightedQuadraticEntropy (kawaharaWeights τ)
        (fun i ↦ q i s (y : AddCircle L))) t +
      deriv (fun r : ℝ ↦ kawaharaEntropyFlux f (fun i ↦ q i t (r : AddCircle L))) y = 0 := by
  have hd_psi : deriv (fun r : ℝ ↦ kawaharaEntropyFlux f (fun i ↦ q i t (r : AddCircle L))) y =
      q 0 t y * deriv f (q 0 t y) * deriv (fun r : ℝ ↦ q 0 t (r : AddCircle L)) y -
        deriv (fun r : ℝ ↦ q 0 t (r : AddCircle L)) y * q 4 t y -
        q 0 t y * deriv (fun r : ℝ ↦ q 4 t (r : AddCircle L)) y -
        q 1 t y * deriv (fun r : ℝ ↦ q 1 t (r : AddCircle L)) y +
        deriv (fun r : ℝ ↦ q 1 t (r : AddCircle L)) y * q 3 t y +
        q 1 t y * deriv (fun r : ℝ ↦ q 3 t (r : AddCircle L)) y -
        q 2 t y * deriv (fun r : ℝ ↦ q 2 t (r : AddCircle L)) y := by
    have hd1 := hasDerivAt_kaw_fn
      (fun r : ℝ ↦ kawaharaEntropyFlux f (fun i ↦ q i t (r : AddCircle L)))
      ((((((hasDerivAt_scalarEntropyFlux hf (q 0 t y)).comp y (kaw_hdx hq_c1 0 t y)).sub
        ((kaw_hdx hq_c1 0 t y).mul (kaw_hdx hq_c1 4 t y))).sub
        (((kaw_hdx hq_c1 1 t y).pow 2).div_const 2)).add
        ((kaw_hdx hq_c1 1 t y).mul (kaw_hdx hq_c1 3 t y))).sub
        (((kaw_hdx hq_c1 2 t y).pow 2).div_const 2))
      fun _ ↦ by simp [kawaharaEntropyFlux_apply]
    rw [hd1.deriv]; ring
  obtain ⟨hm2, hm3, hm4⟩ := kaw_aux234 hτ hq_c1 (hbal 2) (hbal 3) (hbal 4)
  have hb0 := hbal 0; have hb1 := hbal 1
  rw [(hasDerivAt_kaw_fn (fun r : ℝ ↦ kawaharaFlux f τ 0 (fun i ↦ q i t r))
    (((hf.differentiable one_ne_zero (q 0 t y)).hasDerivAt.comp y (kaw_hdx hq_c1 0 t y)).sub
      (kaw_hdx hq_c1 4 t y)) fun _ ↦ rfl).deriv, kawaharaSource_zero] at hb0
  rw [(hasDerivAt_kaw_fn (fun r : ℝ ↦ kawaharaFlux f τ 1 (fun i ↦ q i t r))
    (((kaw_hdx hq_c1 1 t y).const_mul (-τ⁻¹)).add ((kaw_hdx hq_c1 3 t y).const_mul τ⁻¹))
    fun _ ↦ rfl).deriv, kawaharaSource_one] at hb1
  have hm1 : τ * deriv (fun s : ℝ ↦ q 1 s (y : AddCircle L)) t =
      deriv (fun r : ℝ ↦ q 1 t (r : AddCircle L)) y -
        deriv (fun r : ℝ ↦ q 3 t (r : AddCircle L)) y + q 4 t y := by
    have h := congrArg (τ * ·) hb1; field_simp at h; linarith
  rw [deriv_kawEntropy_pt hq_c1 t y, hd_psi]
  linear_combination q 0 t y * hb0 + q 1 t y * hm1 + q 2 t y * hm2 +
    q 3 t y * hm3 + q 4 t y * hm4

/-- Classical periodic energy conservation `d/dt ∫_Ω η(q) dx = 0` for the proposed hyperbolic
Kawahara system. -/
theorem hasDerivAt_kawaharaEnergy_of_classical {L τ t₀ : ℝ} [Fact (0 < L)] (hτ : τ ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {q : Fin 5 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 5, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2))
    (hbal : ∀ (j : Fin 5) (x : ℝ), deriv (fun s ↦ q j s (x : AddCircle L)) t₀ +
      deriv (fun y : ℝ ↦ kawaharaFlux f τ j (fun i ↦ q i t₀ (y : AddCircle L))) x =
        kawaharaSource τ j (fun i ↦ q i t₀ (x : AddCircle L))) :
    HasDerivAt (fun t ↦ ∫ x : AddCircle L,
        weightedQuadraticEntropy (kawaharaWeights τ) (fun i ↦ q i t x)) 0 t₀ := by
  simpa using hasDerivAt_kawEnergy_of_pt hq_c1 (contDiff_kawEntropyFlux hf)
    (continuous_const : Continuous (fun _ : AddCircle L ↦ (0 : ℝ)))
    fun y ↦ classical_kaw_entropy_eq hτ hf hq_c1 (fun j ↦ hbal j y)

/-- Every `C^1` classical periodic solution of the proposed hyperbolic Kawahara system with `τ ≠ 0`
satisfies `IsGenKawaharaEntropySolution`. -/
theorem isGenKawaharaEntropySolution_of_classical {L T τ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    (hτ : τ ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {qInit : Fin 5 → AddCircle L → ℝ}
    {q : Fin 5 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 5, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2))
    (hq_init : ∀ (j : Fin 5) (x : AddCircle L), q j 0 x = qInit j x)
    (hbal : ∀ (j : Fin 5), ∀ t ∈ Icc 0 T, ∀ x : ℝ, deriv (fun s ↦ q j s (x : AddCircle L)) t +
      deriv (fun y : ℝ ↦ kawaharaFlux f τ j (fun i ↦ q i t (y : AddCircle L))) x =
        kawaharaSource τ j (fun i ↦ q i t (x : AddCircle L))) :
    IsGenKawaharaEntropySolution L T f τ qInit q := by
  refine isPeriodicEntropySolution_of_classical hT hq_c1 ?_ ?_
    (contDiff_kawEntropy τ) (contDiff_kawEntropyFlux hf) continuous_const
    hq_init hbal fun t ht x ↦ (classical_kaw_entropy_eq hτ hf hq_c1 (fun j ↦ hbal j t ht x)).le
  · intro j; fin_cases j
    · exact (hf.comp (contDiff_coord5 0)).sub (contDiff_coord5 4)
    · exact (contDiff_const.mul (contDiff_coord5 1)).add (contDiff_const.mul (contDiff_coord5 3))
    · exact contDiff_const.mul (contDiff_coord5 2)
    · exact contDiff_const.mul (contDiff_coord5 1)
    · exact contDiff_const.mul (contDiff_coord5 0)
  · intro j; fin_cases j <;> first | exact continuous_const |
      exact continuous_const.mul (continuous_apply _)

/-! ### Section 2: Flux Jacobian, real eigenvalues, and global diagonalizability -/

/-- Five-by-five flux Jacobian matrix of `kawaharaFlux f τ` evaluated at `q₀ = f'(q 0)`. -/
def kawaharaFluxJacobian (q₀ τ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![q₀, 0, 0, 0, -1], ![0, -τ⁻¹, 0, τ⁻¹, 0], ![0, 0, -τ⁻¹, 0, 0],
    ![0, τ⁻¹, 0, 0, 0], ![-τ⁻¹, 0, 0, 0, 0]]
theorem kawaharaFluxJacobian_def (q₀ τ : ℝ) : kawaharaFluxJacobian q₀ τ =
    Matrix.of ![![q₀, 0, 0, 0, -1], ![0, -τ⁻¹, 0, τ⁻¹, 0], ![0, 0, -τ⁻¹, 0, 0],
      ![0, τ⁻¹, 0, 0, 0], ![-τ⁻¹, 0, 0, 0, 0]] := by rfl

/-- Coordinatewise `HasDerivAt` of `kawaharaFlux f τ` equals
`kawaharaFluxJacobian (deriv f (q 0)) τ`. -/
theorem hasDerivAt_kawaharaFlux_eq_kawaharaFluxJacobian {f : ℝ → ℝ} (q : Fin 5 → ℝ)
    (hf : DifferentiableAt ℝ f (q 0)) (τ : ℝ) (i j : Fin 5) :
    HasDerivAt (fun s : ℝ ↦ kawaharaFlux f τ i (Function.update q j s))
      (kawaharaFluxJacobian (deriv f (q 0)) τ i j) (q j) := by
  fin_cases i <;> fin_cases j <;> first
    | simpa [kawaharaFluxJacobian, Function.update] using hasDerivAt_const _ _
    | simpa [kawaharaFluxJacobian, Function.update] using hf.hasDerivAt.sub_const (q 4)
    | simpa [kawaharaFluxJacobian, Function.update] using
        hasDerivAt_kaw_fn (fun s : ℝ ↦ f (q 0) - s)
          ((hasDerivAt_const (q 4) (f (q 0))).sub (hasDerivAt_id (q 4)) |>.congr_deriv (by ring))
          fun _ ↦ rfl
    | simpa [kawaharaFluxJacobian, Function.update] using
        ((hasDerivAt_id (q 1)).const_mul (-τ⁻¹)).add_const (τ⁻¹ * q 3)
    | simpa [kawaharaFluxJacobian, Function.update] using
        ((hasDerivAt_id (q 3)).const_mul τ⁻¹).const_add (-τ⁻¹ * q 1)
    | simpa [kawaharaFluxJacobian, Function.update] using (hasDerivAt_id (q 2)).const_mul (-τ⁻¹)
    | simpa [kawaharaFluxJacobian, Function.update] using (hasDerivAt_id (q 1)).const_mul τ⁻¹
    | simpa [kawaharaFluxJacobian, Function.update] using (hasDerivAt_id (q 0)).const_mul (-τ⁻¹)

/-- Exact real eigenvalues of `kawaharaFluxJacobian q₀ τ`. -/
def kawaharaEigenval (q₀ τ : ℝ) : Fin 5 → ℝ :=
  ![-(1 + Real.sqrt 5) / (2 * τ), -1 / τ, (-1 + Real.sqrt 5) / (2 * τ),
    (q₀ - Real.sqrt (q₀ ^ 2 + 4 / τ)) / 2, (q₀ + Real.sqrt (q₀ ^ 2 + 4 / τ)) / 2]
theorem kawaharaEigenval_def (q₀ τ : ℝ) : kawaharaEigenval q₀ τ =
    ![-(1 + Real.sqrt 5) / (2 * τ), -1 / τ, (-1 + Real.sqrt 5) / (2 * τ),
      (q₀ - Real.sqrt (q₀ ^ 2 + 4 / τ)) / 2, (q₀ + Real.sqrt (q₀ ^ 2 + 4 / τ)) / 2] := by rfl
@[simp] theorem kawaharaEigenval_zero (q₀ τ : ℝ) :
    kawaharaEigenval q₀ τ 0 = -(1 + Real.sqrt 5) / (2 * τ) := by rfl
@[simp] theorem kawaharaEigenval_one (q₀ τ : ℝ) : kawaharaEigenval q₀ τ 1 = -1 / τ := by rfl
@[simp] theorem kawaharaEigenval_two (q₀ τ : ℝ) :
    kawaharaEigenval q₀ τ 2 = (-1 + Real.sqrt 5) / (2 * τ) := by rfl
@[simp] theorem kawaharaEigenval_three (q₀ τ : ℝ) :
    kawaharaEigenval q₀ τ 3 = (q₀ - Real.sqrt (q₀ ^ 2 + 4 / τ)) / 2 := by rfl
@[simp] theorem kawaharaEigenval_four (q₀ τ : ℝ) :
    kawaharaEigenval q₀ τ 4 = (q₀ + Real.sqrt (q₀ ^ 2 + 4 / τ)) / 2 := by rfl

/-- Right eigenvectors of `kawaharaFluxJacobian q₀ τ` associated with `kawaharaEigenval q₀ τ`. -/
def kawaharaEigenvec (q₀ τ : ℝ) : Fin 5 → (Fin 5 → ℝ) :=
  ![![0, τ * kawaharaEigenval q₀ τ 0, 0, 1, 0], ![0, 0, 1, 0, 0],
    ![0, τ * kawaharaEigenval q₀ τ 2, 0, 1, 0],
    ![-τ * kawaharaEigenval q₀ τ 3, 0, 0, 0, 1], ![-τ * kawaharaEigenval q₀ τ 4, 0, 0, 0, 1]]
theorem kawaharaEigenvec_def (q₀ τ : ℝ) : kawaharaEigenvec q₀ τ =
    ![![0, τ * kawaharaEigenval q₀ τ 0, 0, 1, 0], ![0, 0, 1, 0, 0],
      ![0, τ * kawaharaEigenval q₀ τ 2, 0, 1, 0],
      ![-τ * kawaharaEigenval q₀ τ 3, 0, 0, 0, 1],
      ![-τ * kawaharaEigenval q₀ τ 4, 0, 0, 0, 1]] := by rfl

/-- For every `q₀ : ℝ` and `τ > 0`, `kawaharaEigenvec q₀ τ k` is an eigenvector of
`kawaharaFluxJacobian q₀ τ` with eigenvalue `kawaharaEigenval q₀ τ k`. -/
theorem kawaharaFluxJacobian_mulVec_kawaharaEigenvec (q₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) (k : Fin 5) :
    (kawaharaFluxJacobian q₀ τ).mulVec (kawaharaEigenvec q₀ τ k) =
      kawaharaEigenval q₀ τ k • kawaharaEigenvec q₀ τ k := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : Real.sqrt (q₀ ^ 2 + 4 / τ) ^ 2 = q₀ ^ 2 + 4 / τ := Real.sq_sqrt (by positivity)
  have he0 : -kawaharaEigenval q₀ τ 0 + τ⁻¹ =
      kawaharaEigenval q₀ τ 0 * (τ * kawaharaEigenval q₀ τ 0) := by
    simp only [kawaharaEigenval_zero]; field_simp [hτ.ne']; ring_nf; linarith [h5]
  have he2 : -kawaharaEigenval q₀ τ 2 + τ⁻¹ =
      kawaharaEigenval q₀ τ 2 * (τ * kawaharaEigenval q₀ τ 2) := by
    simp only [kawaharaEigenval_two]; field_simp [hτ.ne']; ring_nf; linarith [h5]
  have he3 : -(q₀ * (τ * kawaharaEigenval q₀ τ 3)) + -1 =
      -(kawaharaEigenval q₀ τ 3 * (τ * kawaharaEigenval q₀ τ 3)) := by
    simp only [kawaharaEigenval_three]; generalize Real.sqrt (q₀ ^ 2 + 4 / τ) = r at hsq ⊢
    have hr : τ * r ^ 2 = q₀ ^ 2 * τ + 4 := by rw [hsq]; field_simp [hτ.ne']
    field_simp [hτ.ne']; ring_nf; linarith [hr]
  have he4 : -(q₀ * (τ * kawaharaEigenval q₀ τ 4)) + -1 =
      -(kawaharaEigenval q₀ τ 4 * (τ * kawaharaEigenval q₀ τ 4)) := by
    simp only [kawaharaEigenval_four]; generalize Real.sqrt (q₀ ^ 2 + 4 / τ) = r at hsq ⊢
    have hr : τ * r ^ 2 = q₀ ^ 2 * τ + 4 := by rw [hsq]; field_simp [hτ.ne']
    field_simp [hτ.ne']; ring_nf; linarith [hr]
  have hi (r : ℝ) : τ⁻¹ * (τ * r) = r := inv_mul_cancel_left₀ hτ.ne' r
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [kawaharaFluxJacobian, kawaharaEigenvec, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      -kawaharaEigenval_zero, -kawaharaEigenval_two, -kawaharaEigenval_three,
      -kawaharaEigenval_four, he0, he2, he3, he4, hi, div_eq_mul_inv]

/-- For every `q₀ : ℝ` and `τ > 0`, `kawaharaEigenvec q₀ τ` is linearly independent over `ℝ`, so
`kawaharaFluxJacobian q₀ τ` is globally diagonalizable over `ℝ`. -/
theorem linearIndependent_kawaharaEigenvec (q₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    LinearIndependent ℝ (kawaharaEigenvec q₀ τ) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc1 : c 1 = 0 := by simpa [kawaharaEigenvec, Fin.sum_univ_five] using congrFun hc 2
  have hc02 : c 0 + c 2 = 0 := by
    simpa [kawaharaEigenvec, Fin.sum_univ_five, hc1] using congrFun hc 3
  have hc_mid : c 0 * (τ * kawaharaEigenval q₀ τ 0) + c 2 * (τ * kawaharaEigenval q₀ τ 2) = 0 := by
    simpa [kawaharaEigenvec, Fin.sum_univ_five, hc1] using congrFun hc 1
  have hprod0 : Real.sqrt 5 * c 0 = 0 := by
    rw [show c 2 = -c 0 by linarith, kawaharaEigenval_zero, kawaharaEigenval_two] at hc_mid
    field_simp [hτ.ne'] at hc_mid; linarith
  have hc0 : c 0 = 0 := (mul_eq_zero.1 hprod0).resolve_left (Real.sqrt_pos.2 (by norm_num)).ne'
  have hc2 : c 2 = 0 := by linarith
  have hc34 : c 3 + c 4 = 0 := by
    simpa [kawaharaEigenvec, Fin.sum_univ_five, hc0, hc1, hc2] using congrFun hc 4
  have hc_top : c 3 * (-τ * kawaharaEigenval q₀ τ 3) +
      c 4 * (-τ * kawaharaEigenval q₀ τ 4) = 0 := by
    simpa [kawaharaEigenvec, Fin.sum_univ_five, hc0, hc1, hc2] using congrFun hc 0
  have hprod3 : τ * Real.sqrt (q₀ ^ 2 + 4 / τ) * c 3 = 0 := by
    rw [show c 4 = -c 3 by linarith, kawaharaEigenval_three, kawaharaEigenval_four] at hc_top
    linarith
  have hc3 : c 3 = 0 :=
    (mul_eq_zero.1 hprod3).resolve_left (mul_pos hτ (Real.sqrt_pos.2 (by positivity))).ne'
  intro k; fin_cases k <;> simp [hc0, hc1, hc2, hc3, show c 4 = 0 by linarith]

end Papers.arxiv_2508_04112
