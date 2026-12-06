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
# Kuramoto-Sivashinsky Equations, Hyperbolic Relaxation Systems, and Approximate Jet

Formalizes the Kuramoto-Sivashinsky limit equation, the Ketcheson-Biswas energy-rate obstruction,
the four-component hyperbolic relaxation system with controlled quadratic energy growth, global
diagonalizability of the flux Jacobian over `ℝ`, and the symbolic approximate jet `ksApproxJet`
under standard Lean axioms.

## Main declarations
* `IsGenKSLimitSolution`, `IsKSLimitSolution`, `isGenKSLimitSolution_of_classical`.
* `ksWeights`, `ketchesonBiswasKSFlux`, `ketchesonBiswasKSSource`,
  `hasDerivAt_ketchesonBiswasKSEnergy_of_classical`, `ksFlux`, `ksSource`, `ksEntropyFlux`,
  `ksEntropyProduction`, `ksEntropyProduction_le`, `IsGenKSEntropySolution`, `IsKSEntropySolution`,
  `hasDerivAt_ksEnergy_of_classical`, `ksEnergy_deriv_le_quarter_l2`,
  `isGenKSEntropySolution_of_classical`.
* `ksFluxJacobian`, `hasDerivAt_ksFlux_eq_ksFluxJacobian`, `ksEigenval`, `ksEigenvec`,
  `ksFluxJacobian_mulVec_ksEigenvec`, `linearIndependent_ksEigenvec`.
* `ksApproxJet`, `maxOrder_ksApproxJet`, `tauZeroPart_ksApproxJet`, `tauZeroPureSpace_ksApproxJet`,
  `evalJetPoly_ksApproxJet_eq_one`, `evalJetPoly_ksApproxJet_eq_two`,
  `evalJetPoly_ksApproxJet_eq_three`.

## Source correspondence
* Section 3.5 of `arXiv:2508.04112v2` (lines 1810–1896): Eq. (3.79),
  Eq. (3.81), Eq. (3.84).

## Formalization notes
* Line 1827 writes `\eta(q) := \int q_0^2 + \tau q_1^2 + \tau q_2^2 + \tau q_3^2 dx` without the
  factor `1/2`, whereas lines 1829, 1848, and 1897 differentiate the standard `1/2`-weighted
  quadratic energy `weightedQuadraticEntropy (ksWeights τ)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_04112

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal Topology

/-! ### Section 1: Kuramoto-Sivashinsky limit PDE and hyperbolic relaxation systems -/

/-- Weak periodic solution on `(0, T) × AddCircle L` of the generalized Kuramoto-Sivashinsky PDE
`∂_t u + f'(u) ∂_x u + ∂_x^2 u + ∂_x^4 u = 0` with `L^2` initial trace `u₀`. -/
def IsGenKSLimitSolution (L T : ℝ) [Fact (0 < L)] (f : ℝ → ℝ)
    (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ) : Prop :=
  HasInitialL2Trace L u u₀ ∧
  ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
    weakPartial L T ⊤ 4 1 0 u z.1 z.2 +
      deriv f (u z.1 z.2) * weakPartial L T ⊤ 4 0 1 u z.1 z.2 +
      weakPartial L T ⊤ 4 0 2 u z.1 z.2 +
      weakPartial L T ⊤ 4 0 4 u z.1 z.2 = 0

theorem isGenKSLimitSolution_def (L T : ℝ) [Fact (0 < L)] (f : ℝ → ℝ)
    (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ) :
    IsGenKSLimitSolution L T f u₀ u = (HasInitialL2Trace L u u₀ ∧
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        weakPartial L T ⊤ 4 1 0 u z.1 z.2 +
          deriv f (u z.1 z.2) * weakPartial L T ⊤ 4 0 1 u z.1 z.2 +
          weakPartial L T ⊤ 4 0 2 u z.1 z.2 +
          weakPartial L T ⊤ 4 0 4 u z.1 z.2 = 0) := by rfl
@[simp] theorem isGenKSLimitSolution_iff {L T : ℝ} [Fact (0 < L)] {f : ℝ → ℝ}
    {u₀ : AddCircle L → ℝ} {u : ℝ → AddCircle L → ℝ} :
    IsGenKSLimitSolution L T f u₀ u ↔ HasInitialL2Trace L u u₀ ∧
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        weakPartial L T ⊤ 4 1 0 u z.1 z.2 +
          deriv f (u z.1 z.2) * weakPartial L T ⊤ 4 0 1 u z.1 z.2 +
          weakPartial L T ⊤ 4 0 2 u z.1 z.2 +
          weakPartial L T ⊤ 4 0 4 u z.1 z.2 = 0 := by rfl

/-- Classical `C^k` (`4 ≤ k`) periodic solutions satisfy `IsGenKSLimitSolution`. -/
theorem isGenKSLimitSolution_of_classical {L T : ℝ} [Fact (0 < L)] {k : WithTop ℕ∞} {f : ℝ → ℝ}
    {u₀ : AddCircle L → ℝ} {u : ℝ → AddCircle L → ℝ} (hu : ContDiff ℝ k (spacetimeCover u))
    (hk : ((4 : ℕ) : WithTop ℕ∞) ≤ k) (hu₀ : ∀ x : AddCircle L, u 0 x = u₀ x)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x : AddCircle L,
      iteratedPeriodicPartial 1 0 u t x + deriv f (u t x) * iteratedPeriodicPartial 0 1 u t x +
        iteratedPeriodicPartial 0 2 u t x + iteratedPeriodicPartial 0 4 u t x = 0) :
    IsGenKSLimitSolution L T f u₀ u := by
  refine ⟨(funext hu₀) ▸ hasInitialL2Trace_of_contDiff hu, ?_⟩
  rw [weakPartial_eq_iteratedPeriodicPartial_of_contDiff (p := ⊤) hu hk (by omega),
      weakPartial_eq_iteratedPeriodicPartial_of_contDiff (p := ⊤) hu hk (by omega),
      weakPartial_eq_iteratedPeriodicPartial_of_contDiff (p := ⊤) hu hk (by omega),
      weakPartial_eq_iteratedPeriodicPartial_of_contDiff (p := ⊤) hu hk (by omega)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (self_mem_ae_restrict measurableSet_Ioo)]
    with z hz using hpde z.1 hz z.2

/-- Weak periodic solution of the Kuramoto-Sivashinsky PDE with quadratic Burgers flux
`f(u) = u^2 / 2`. -/
def IsKSLimitSolution (L T : ℝ) [Fact (0 < L)] (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) : Prop := IsGenKSLimitSolution L T burgersFlux u₀ u
theorem isKSLimitSolution_def (L T : ℝ) [Fact (0 < L)] (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) :
    IsKSLimitSolution L T u₀ u = IsGenKSLimitSolution L T burgersFlux u₀ u := by rfl
@[simp] theorem isKSLimitSolution_iff {L T : ℝ} [Fact (0 < L)] {u₀ : AddCircle L → ℝ}
    {u : ℝ → AddCircle L → ℝ} :
    IsKSLimitSolution L T u₀ u ↔ IsGenKSLimitSolution L T burgersFlux u₀ u := by rfl

/-- Explicit `u ∂_x u` characterization of `IsKSLimitSolution`. -/
theorem isKSLimitSolution_iff_explicit {L T : ℝ} [Fact (0 < L)] {u₀ : AddCircle L → ℝ}
    {u : ℝ → AddCircle L → ℝ} : IsKSLimitSolution L T u₀ u ↔ HasInitialL2Trace L u u₀ ∧
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        weakPartial L T ⊤ 4 1 0 u z.1 z.2 + u z.1 z.2 * weakPartial L T ⊤ 4 0 1 u z.1 z.2 +
          weakPartial L T ⊤ 4 0 2 u z.1 z.2 + weakPartial L T ⊤ 4 0 4 u z.1 z.2 = 0 := by
  simp only [isKSLimitSolution_iff, isGenKSLimitSolution_iff, deriv_burgersFlux]

/-- Quadratic relaxation energy weights `(1, τ, τ, τ)` for the four-component KS systems. -/
def ksWeights (τ : ℝ) : Fin 4 → ℝ := ![1, τ, τ, τ]
theorem ksWeights_def (τ : ℝ) : ksWeights τ = ![1, τ, τ, τ] := by rfl
@[simp] theorem ksWeights_zero (τ : ℝ) : ksWeights τ 0 = 1 := by rfl
@[simp] theorem ksWeights_one (τ : ℝ) : ksWeights τ 1 = τ := by rfl
@[simp] theorem ksWeights_two (τ : ℝ) : ksWeights τ 2 = τ := by rfl
@[simp] theorem ksWeights_three (τ : ℝ) : ksWeights τ 3 = τ := by rfl
theorem ksWeights_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (j : Fin 4) : 0 ≤ ksWeights τ j := by
  fin_cases j <;> simp [hτ]
theorem ksWeights_pos {τ : ℝ} (hτ : 0 < τ) (j : Fin 4) : 0 < ksWeights τ j := by
  fin_cases j <;> simp [hτ]

/-- Flux vector of the Ketcheson-Biswas four-component hyperbolic KS approximation
`(f(q₀) + q₁ + q₃, -τ⁻¹ q₂, -τ⁻¹ q₁, τ⁻¹ q₀)`. -/
def ketchesonBiswasKSFlux (f : ℝ → ℝ) (τ : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun q ↦ f (q 0) + q 1 + q 3, fun q ↦ -τ⁻¹ * q 2, fun q ↦ -τ⁻¹ * q 1, fun q ↦ τ⁻¹ * q 0]
theorem ketchesonBiswasKSFlux_def (f : ℝ → ℝ) (τ : ℝ) : ketchesonBiswasKSFlux f τ =
    ![fun q ↦ f (q 0) + q 1 + q 3, fun q ↦ -τ⁻¹ * q 2,
      fun q ↦ -τ⁻¹ * q 1, fun q ↦ τ⁻¹ * q 0] := by rfl
@[simp] theorem ketchesonBiswasKSFlux_zero (f : ℝ → ℝ) (τ : ℝ) (q : Fin 4 → ℝ) :
    ketchesonBiswasKSFlux f τ 0 q = f (q 0) + q 1 + q 3 := by rfl
@[simp] theorem ketchesonBiswasKSFlux_one (f : ℝ → ℝ) (τ : ℝ) (q : Fin 4 → ℝ) :
    ketchesonBiswasKSFlux f τ 1 q = -τ⁻¹ * q 2 := by rfl
@[simp] theorem ketchesonBiswasKSFlux_two (f : ℝ → ℝ) (τ : ℝ) (q : Fin 4 → ℝ) :
    ketchesonBiswasKSFlux f τ 2 q = -τ⁻¹ * q 1 := by rfl
@[simp] theorem ketchesonBiswasKSFlux_three (f : ℝ → ℝ) (τ : ℝ) (q : Fin 4 → ℝ) :
    ketchesonBiswasKSFlux f τ 3 q = τ⁻¹ * q 0 := by rfl

/-- Source vector `(0, -τ⁻¹ q₃, -τ⁻¹ q₂, τ⁻¹ q₁)` of the Ketcheson-Biswas KS approximation. -/
def ketchesonBiswasKSSource (τ : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun _ ↦ 0, fun q ↦ -τ⁻¹ * q 3, fun q ↦ -τ⁻¹ * q 2, fun q ↦ τ⁻¹ * q 1]
theorem ketchesonBiswasKSSource_def (τ : ℝ) : ketchesonBiswasKSSource τ =
    ![fun _ ↦ 0, fun q ↦ -τ⁻¹ * q 3, fun q ↦ -τ⁻¹ * q 2, fun q ↦ τ⁻¹ * q 1] := by rfl
@[simp] theorem ketchesonBiswasKSSource_zero (τ : ℝ) (q : Fin 4 → ℝ) :
    ketchesonBiswasKSSource τ 0 q = 0 := by rfl
@[simp] theorem ketchesonBiswasKSSource_one (τ : ℝ) (q : Fin 4 → ℝ) :
    ketchesonBiswasKSSource τ 1 q = -τ⁻¹ * q 3 := by rfl
@[simp] theorem ketchesonBiswasKSSource_two (τ : ℝ) (q : Fin 4 → ℝ) :
    ketchesonBiswasKSSource τ 2 q = -τ⁻¹ * q 2 := by rfl
@[simp] theorem ketchesonBiswasKSSource_three (τ : ℝ) (q : Fin 4 → ℝ) :
    ketchesonBiswasKSSource τ 3 q = τ⁻¹ * q 1 := by rfl

/-- Flux vector `(f(q₀) + q₃, -τ⁻¹ q₂, -τ⁻¹ q₁, τ⁻¹ q₀)` of the proposed hyperbolic KS system. -/
def ksFlux (f : ℝ → ℝ) (τ : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun q ↦ f (q 0) + q 3, fun q ↦ -τ⁻¹ * q 2, fun q ↦ -τ⁻¹ * q 1, fun q ↦ τ⁻¹ * q 0]
theorem ksFlux_def (f : ℝ → ℝ) (τ : ℝ) : ksFlux f τ =
    ![fun q ↦ f (q 0) + q 3, fun q ↦ -τ⁻¹ * q 2, fun q ↦ -τ⁻¹ * q 1, fun q ↦ τ⁻¹ * q 0] := by rfl
@[simp] theorem ksFlux_zero (f : ℝ → ℝ) (τ : ℝ) (q : Fin 4 → ℝ) :
    ksFlux f τ 0 q = f (q 0) + q 3 := by rfl
@[simp] theorem ksFlux_one (f : ℝ → ℝ) (τ : ℝ) (q : Fin 4 → ℝ) :
    ksFlux f τ 1 q = -τ⁻¹ * q 2 := by rfl
@[simp] theorem ksFlux_two (f : ℝ → ℝ) (τ : ℝ) (q : Fin 4 → ℝ) :
    ksFlux f τ 2 q = -τ⁻¹ * q 1 := by rfl
@[simp] theorem ksFlux_three (f : ℝ → ℝ) (τ : ℝ) (q : Fin 4 → ℝ) :
    ksFlux f τ 3 q = τ⁻¹ * q 0 := by rfl

/-- Source vector `(-q₂, -τ⁻¹ q₃, -τ⁻¹ q₂, τ⁻¹ q₁)` of the proposed hyperbolic KS system. -/
def ksSource (τ : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun q ↦ -q 2, fun q ↦ -τ⁻¹ * q 3, fun q ↦ -τ⁻¹ * q 2, fun q ↦ τ⁻¹ * q 1]
theorem ksSource_def (τ : ℝ) : ksSource τ =
    ![fun q ↦ -q 2, fun q ↦ -τ⁻¹ * q 3, fun q ↦ -τ⁻¹ * q 2, fun q ↦ τ⁻¹ * q 1] := by rfl
@[simp] theorem ksSource_zero (τ : ℝ) (q : Fin 4 → ℝ) : ksSource τ 0 q = -q 2 := by rfl
@[simp] theorem ksSource_one (τ : ℝ) (q : Fin 4 → ℝ) : ksSource τ 1 q = -τ⁻¹ * q 3 := by rfl
@[simp] theorem ksSource_two (τ : ℝ) (q : Fin 4 → ℝ) : ksSource τ 2 q = -τ⁻¹ * q 2 := by rfl
@[simp] theorem ksSource_three (τ : ℝ) (q : Fin 4 → ℝ) : ksSource τ 3 q = τ⁻¹ * q 1 := by rfl

/-- Entropy flux `ψ(q) = ψ_f(q₀) + q₀ q₃ - q₁ q₂` paired with
`weightedQuadraticEntropy (ksWeights τ)`. -/
def ksEntropyFlux (f : ℝ → ℝ) (q : Fin 4 → ℝ) : ℝ :=
  scalarEntropyFlux f (q 0) + q 0 * q 3 - q 1 * q 2
theorem ksEntropyFlux_def (f : ℝ → ℝ) (q : Fin 4 → ℝ) :
    ksEntropyFlux f q = scalarEntropyFlux f (q 0) + q 0 * q 3 - q 1 * q 2 := by rfl
@[simp] theorem ksEntropyFlux_apply (f : ℝ → ℝ) (q : Fin 4 → ℝ) :
    ksEntropyFlux f q = scalarEntropyFlux f (q 0) + q 0 * q 3 - q 1 * q 2 := by rfl

/-- Entropy production rate `D(q) = -q₀ q₂ - q₂^2` of the proposed hyperbolic KS system. -/
def ksEntropyProduction (q : Fin 4 → ℝ) : ℝ := -q 0 * q 2 - (q 2) ^ 2
theorem ksEntropyProduction_def (q : Fin 4 → ℝ) :
    ksEntropyProduction q = -q 0 * q 2 - (q 2) ^ 2 := by rfl
@[simp] theorem ksEntropyProduction_apply (q : Fin 4 → ℝ) :
    ksEntropyProduction q = -q 0 * q 2 - (q 2) ^ 2 := by rfl

/-- Pointwise quadratic growth bound `-q₀ q₂ - q₂^2 ≤ q₀^2 / 4`. -/
theorem ksEntropyProduction_le (q : Fin 4 → ℝ) : ksEntropyProduction q ≤ (q 0) ^ 2 / 4 := by
  rw [ksEntropyProduction_apply]; nlinarith [sq_nonneg (q 0 / 2 + q 2)]

/-- Dafermos periodic weak entropy solution of the generalized hyperbolic KS system. -/
def IsGenKSEntropySolution (L T : ℝ) [Fact (0 < L)] (f : ℝ → ℝ) (τ : ℝ)
    (qInit : Fin 4 → AddCircle L → ℝ) (q : Fin 4 → ℝ → AddCircle L → ℝ) : Prop :=
  IsPeriodicEntropySolution L T (ksFlux f τ) (ksSource τ)
    (weightedQuadraticEntropy (ksWeights τ)) (ksEntropyFlux f) ksEntropyProduction qInit q
theorem isGenKSEntropySolution_def (L T : ℝ) [Fact (0 < L)] (f : ℝ → ℝ) (τ : ℝ)
    (qInit : Fin 4 → AddCircle L → ℝ) (q : Fin 4 → ℝ → AddCircle L → ℝ) :
    IsGenKSEntropySolution L T f τ qInit q = IsPeriodicEntropySolution L T (ksFlux f τ)
      (ksSource τ) (weightedQuadraticEntropy (ksWeights τ)) (ksEntropyFlux f)
      ksEntropyProduction qInit q := by rfl
@[simp] theorem isGenKSEntropySolution_iff {L T : ℝ} [Fact (0 < L)] {f : ℝ → ℝ} {τ : ℝ}
    {qInit : Fin 4 → AddCircle L → ℝ} {q : Fin 4 → ℝ → AddCircle L → ℝ} :
    IsGenKSEntropySolution L T f τ qInit q ↔ IsPeriodicEntropySolution L T (ksFlux f τ)
      (ksSource τ) (weightedQuadraticEntropy (ksWeights τ)) (ksEntropyFlux f)
      ksEntropyProduction qInit q := by rfl

/-- Dafermos periodic weak entropy solution of the hyperbolic KS system with Burgers flux. -/
def IsKSEntropySolution (L T : ℝ) [Fact (0 < L)] (τ : ℝ)
    (qInit : Fin 4 → AddCircle L → ℝ) (q : Fin 4 → ℝ → AddCircle L → ℝ) : Prop :=
  IsGenKSEntropySolution L T burgersFlux τ qInit q
theorem isKSEntropySolution_def (L T : ℝ) [Fact (0 < L)] (τ : ℝ)
    (qInit : Fin 4 → AddCircle L → ℝ) (q : Fin 4 → ℝ → AddCircle L → ℝ) :
    IsKSEntropySolution L T τ qInit q = IsGenKSEntropySolution L T burgersFlux τ qInit q := by rfl
@[simp] theorem isKSEntropySolution_iff {L T : ℝ} [Fact (0 < L)] {τ : ℝ}
    {qInit : Fin 4 → AddCircle L → ℝ} {q : Fin 4 → ℝ → AddCircle L → ℝ} :
    IsKSEntropySolution L T τ qInit q ↔ IsGenKSEntropySolution L T burgersFlux τ qInit q := by rfl

private lemma contDiff_coord4 (i : Fin 4) : ContDiff ℝ 1 (fun q : Fin 4 → ℝ ↦ q i) :=
  contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) i
private lemma contDiff_ksEntropy (τ : ℝ) :
    ContDiff ℝ 1 (weightedQuadraticEntropy (ksWeights τ)) := by
  rw [funext (weightedQuadraticEntropy_apply (ksWeights τ))]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_coord4 j).pow 2)
private lemma contDiff_ksEntropyFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (ksEntropyFlux f) := by
  rw [funext (ksEntropyFlux_apply f)]
  exact (((contDiff_one_scalarEntropyFlux hf).comp (contDiff_coord4 0)).add
    ((contDiff_coord4 0).mul (contDiff_coord4 3))).sub
    ((contDiff_coord4 1).mul (contDiff_coord4 2))
private lemma continuous_ksEntropyProduction : Continuous ksEntropyProduction := by
  rw [funext ksEntropyProduction_apply]
  exact ((continuous_apply 0).neg.mul (continuous_apply 2)).sub ((continuous_apply 2).pow 2)

private lemma hasDerivAt_integral_c1_lift_ks {L : ℝ} [Fact (0 < L)] {F : ℝ → AddCircle L → ℝ}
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
      dsimp only [F']
      rw [periodicTestTimeDeriv_apply]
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
        dsimp only [F']
        rw [periodicTestTimeDeriv_apply]
        exact (((hF_c1.comp (contDiff_id.prodMk (contDiff_const (c := y)))).differentiable
          one_ne_zero s).hasDerivAt.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)))).2

private lemma hasDerivAt_fn {f : ℝ → ℝ} (g : ℝ → ℝ) {d x : ℝ} (h : HasDerivAt f d x)
    (heq : ∀ y, g y = f y) : HasDerivAt g d x :=
  h.congr_of_eventuallyEq (.of_forall heq)

/-- Classical energy identity for the Ketcheson-Biswas KS system: smooth periodic solutions
satisfy `d/dt ∫_Ω η(q) dx = ∫_Ω (-q₀ ∂_x q₁ - q₂^2) dx`. -/
theorem hasDerivAt_ketchesonBiswasKSEnergy_of_classical {L τ t₀ : ℝ} [Fact (0 < L)] (hτ : τ ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {q : Fin 4 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 4, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2))
    (hbal : ∀ (j : Fin 4) (x : ℝ), deriv (fun s ↦ q j s (x : AddCircle L)) t₀ +
      deriv (fun y : ℝ ↦ ketchesonBiswasKSFlux f τ j (fun i ↦ q i t₀ (y : AddCircle L))) x =
        ketchesonBiswasKSSource τ j (fun i ↦ q i t₀ (x : AddCircle L))) :
    HasDerivAt (fun t ↦ ∫ x : AddCircle L,
        weightedQuadraticEntropy (ksWeights τ) (fun i ↦ q i t x))
      (∫ x : AddCircle L, (-q 0 t₀ x * periodicSpaceDeriv (q 1 t₀) x - (q 2 t₀ x) ^ 2)) t₀ := by
  have hQ_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ fun i : Fin 4 ↦ q i z.1 z.2) := contDiff_pi.2 hq_c1
  let F : ℝ → AddCircle L → ℝ := fun t x ↦
    weightedQuadraticEntropy (ksWeights τ) (fun i ↦ q i t x)
  have hd_int := hasDerivAt_integral_c1_lift_ks (F := F) ((contDiff_ksEntropy τ).comp hQ_c1) t₀
  let Ψ : AddCircle L → ℝ := fun x ↦ ksEntropyFlux f (fun i ↦ q i t₀ x)
  have hΨ_c1 : ContDiff ℝ 1 (spaceCover Ψ) := by
    rw [spaceCover_def]
    exact ((contDiff_ksEntropyFlux hf).comp hQ_c1).comp (contDiff_const.prodMk contDiff_id)
  have hpt : ∀ x : AddCircle L, periodicTestTimeDeriv F t₀ x =
      (-q 0 t₀ x * periodicSpaceDeriv (q 1 t₀) x - (q 2 t₀ x) ^ 2) - periodicSpaceDeriv Ψ x := by
    intro x; induction x using QuotientAddGroup.induction_on with
    | H y =>
      rw [periodicTestTimeDeriv_apply, periodicSpaceDeriv_coe, periodicSpaceDeriv_coe,
        spaceCover_def, spaceCover_def]
      let qt (i : Fin 4) := deriv (fun s : ℝ ↦ q i s (y : AddCircle L)) t₀
      let qx (i : Fin 4) := deriv (fun r : ℝ ↦ q i t₀ (r : AddCircle L)) y
      have hdt (i : Fin 4) : HasDerivAt (fun s : ℝ ↦ q i s (y : AddCircle L)) (qt i) t₀ :=
        hasDerivAt_fn _ (((hq_c1 i).comp (contDiff_id.prodMk (contDiff_const (c := y))))
          |>.differentiable one_ne_zero t₀).hasDerivAt fun _ ↦ rfl
      have hdx (i : Fin 4) : HasDerivAt (fun r : ℝ ↦ q i t₀ (r : AddCircle L)) (qx i) y :=
        hasDerivAt_fn _ (((hq_c1 i).comp ((contDiff_const (c := t₀)).prodMk contDiff_id))
          |>.differentiable one_ne_zero y).hasDerivAt fun _ ↦ rfl
      have hdF : deriv (fun s ↦ F s (y : AddCircle L)) t₀ =
          q 0 t₀ y * qt 0 + τ * q 1 t₀ y * qt 1 + τ * q 2 t₀ y * qt 2 + τ * q 3 t₀ y * qt 3 := by
        have hdF0 : HasDerivAt (fun s ↦ F s (y : AddCircle L))
            (∑ i : Fin 4, ksWeights τ i * q i t₀ y * qt i) t₀ :=
          hasDerivAt_fn _ (HasDerivAt.sum (u := Finset.univ) fun i _ ↦
            (((hdt i).pow 2).const_mul (ksWeights τ i / 2)).congr_deriv (by ring))
            fun s ↦ by simp [F, weightedQuadraticEntropy_apply]
        rw [hdF0.deriv, Fin.sum_univ_four]; simp
      have hdΨ : deriv (fun r : ℝ ↦ Ψ (r : AddCircle L)) y =
          q 0 t₀ y * deriv f (q 0 t₀ y) * qx 0 + qx 0 * q 3 t₀ y + q 0 t₀ y * qx 3 -
            qx 1 * q 2 t₀ y - q 1 t₀ y * qx 2 := by
        have hdΨ0 := hasDerivAt_fn (fun r : ℝ ↦ Ψ (r : AddCircle L))
          ((((hasDerivAt_scalarEntropyFlux hf (q 0 t₀ y)).comp y (hdx 0)).add
            ((hdx 0).mul (hdx 3))).sub ((hdx 1).mul (hdx 2)))
          fun _ ↦ by simp [Ψ, ksEntropyFlux_apply]
        rw [hdΨ0.deriv]; ring
      have hb0 := hbal 0 y; have hb1 := hbal 1 y; have hb2 := hbal 2 y; have hb3 := hbal 3 y
      rw [(hasDerivAt_fn (fun r : ℝ ↦ ketchesonBiswasKSFlux f τ 0 (fun i ↦ q i t₀ r))
        ((((hf.differentiable one_ne_zero (q 0 t₀ y)).hasDerivAt.comp y (hdx 0)).add
          (hdx 1)).add (hdx 3)) fun _ ↦ rfl).deriv, ketchesonBiswasKSSource_zero] at hb0
      rw [(hasDerivAt_fn (fun r : ℝ ↦ ketchesonBiswasKSFlux f τ 1 (fun i ↦ q i t₀ r))
        ((hdx 2).const_mul (-τ⁻¹)) fun _ ↦ rfl).deriv, ketchesonBiswasKSSource_one] at hb1
      rw [(hasDerivAt_fn (fun r : ℝ ↦ ketchesonBiswasKSFlux f τ 2 (fun i ↦ q i t₀ r))
        ((hdx 1).const_mul (-τ⁻¹)) fun _ ↦ rfl).deriv, ketchesonBiswasKSSource_two] at hb2
      rw [(hasDerivAt_fn (fun r : ℝ ↦ ketchesonBiswasKSFlux f τ 3 (fun i ↦ q i t₀ r))
        ((hdx 0).const_mul τ⁻¹) fun _ ↦ rfl).deriv, ketchesonBiswasKSSource_three] at hb3
      have hm1 : τ * qt 1 = qx 2 - q 3 t₀ y := by
        have h := congrArg (τ * ·) hb1; dsimp [qt, qx] at h ⊢; field_simp at h; linarith
      have hm2 : τ * qt 2 = qx 1 - q 2 t₀ y := by
        have h := congrArg (τ * ·) hb2; dsimp [qt, qx] at h ⊢; field_simp at h; linarith
      have hm3 : τ * qt 3 = -qx 0 + q 1 t₀ y := by
        have h := congrArg (τ * ·) hb3; dsimp [qt, qx] at h ⊢; field_simp at h; linarith
      rw [hdF, hdΨ, show qt 0 = -(deriv f (q 0 t₀ y) * qx 0 + qx 1 + qx 3) by dsimp [qt]; linarith,
        show τ * q 1 t₀ y * qt 1 = q 1 t₀ y * (τ * qt 1) by ring, hm1,
        show τ * q 2 t₀ y * qt 2 = q 2 t₀ y * (τ * qt 2) by ring, hm2,
        show τ * q 3 t₀ y * qt 3 = q 3 t₀ y * (τ * qt 3) by ring, hm3]
      dsimp [qx]; ring
  have hq0_cont : Continuous (q 0 t₀) :=
    (continuous_uncurry_lift (hq_c1 0).continuous).comp (continuous_const.prodMk continuous_id)
  have hq2_cont : Continuous (q 2 t₀) :=
    (continuous_uncurry_lift (hq_c1 2).continuous).comp (continuous_const.prodMk continuous_id)
  have hq1x_cont : Continuous (periodicSpaceDeriv (q 1 t₀)) := by
    rw [(QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples L)).isQuotientMap
      |>.continuous_iff, show periodicSpaceDeriv (q 1 t₀) ∘ QuotientAddGroup.mk =
        deriv ((fun z : ℝ × ℝ ↦ q 1 z.1 z.2) ∘ fun x : ℝ ↦ (t₀, id x)) from
        funext fun y ↦ by rw [Function.comp_apply, periodicSpaceDeriv_coe, spaceCover_def]; rfl]
    exact ((hq_c1 1).comp ((contDiff_const (c := t₀)).prodMk contDiff_id)).continuous_deriv le_rfl
  have hi_rhs : Integrable
      (fun x : AddCircle L ↦ -q 0 t₀ x * periodicSpaceDeriv (q 1 t₀) x - (q 2 t₀ x) ^ 2) volume :=
    ((hq0_cont.neg.mul hq1x_cont).sub (hq2_cont.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_Ψx : Integrable (periodicSpaceDeriv Ψ) volume := by
    refine ((QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples L)).isQuotientMap
      |>.continuous_iff.2 ?_).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show periodicSpaceDeriv Ψ ∘ QuotientAddGroup.mk = deriv (spaceCover Ψ) from
      funext (periodicSpaceDeriv_coe Ψ)]
    exact hΨ_c1.continuous_deriv le_rfl
  have hint_eq : ∫ x : AddCircle L, periodicTestTimeDeriv F t₀ x =
      ∫ x : AddCircle L, (-q 0 t₀ x * periodicSpaceDeriv (q 1 t₀) x - (q 2 t₀ x) ^ 2) := by
    rw [integral_congr_ae (.of_forall hpt), integral_sub hi_rhs hi_Ψx,
      integral_periodicSpaceDeriv_eq_zero hΨ_c1, sub_zero]
  rwa [hint_eq] at hd_int

private lemma classical_ks_entropy_eq {L τ : ℝ} (hτ : τ ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {q : Fin 4 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 4, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2)) {t y : ℝ}
    (hbal : ∀ j : Fin 4, deriv (fun s ↦ q j s (y : AddCircle L)) t +
      deriv (fun r : ℝ ↦ ksFlux f τ j (fun i ↦ q i t (r : AddCircle L))) y =
        ksSource τ j (fun i ↦ q i t (y : AddCircle L))) :
    deriv (fun s ↦ weightedQuadraticEntropy (ksWeights τ) (fun i ↦ q i s (y : AddCircle L))) t +
      deriv (fun r : ℝ ↦ ksEntropyFlux f (fun i ↦ q i t (r : AddCircle L))) y =
      ksEntropyProduction (fun i ↦ q i t (y : AddCircle L)) := by
  let qt (i : Fin 4) := deriv (fun s : ℝ ↦ q i s (y : AddCircle L)) t
  let qx (i : Fin 4) := deriv (fun r : ℝ ↦ q i t (r : AddCircle L)) y
  have hdt (i : Fin 4) : HasDerivAt (fun s : ℝ ↦ q i s (y : AddCircle L)) (qt i) t :=
    hasDerivAt_fn _ (((hq_c1 i).comp (contDiff_id.prodMk (contDiff_const (c := y))))
      |>.differentiable one_ne_zero t).hasDerivAt fun _ ↦ rfl
  have hdx (i : Fin 4) : HasDerivAt (fun r : ℝ ↦ q i t (r : AddCircle L)) (qx i) y :=
    hasDerivAt_fn _ (((hq_c1 i).comp ((contDiff_const (c := t)).prodMk contDiff_id))
      |>.differentiable one_ne_zero y).hasDerivAt fun _ ↦ rfl
  have hd_eta : deriv (fun s ↦ weightedQuadraticEntropy (ksWeights τ)
      (fun i ↦ q i s (y : AddCircle L))) t =
      q 0 t y * qt 0 + τ * q 1 t y * qt 1 + τ * q 2 t y * qt 2 + τ * q 3 t y * qt 3 := by
    have hd0 : HasDerivAt (fun s ↦ weightedQuadraticEntropy (ksWeights τ)
        (fun i ↦ q i s (y : AddCircle L)))
        (∑ i : Fin 4, ksWeights τ i * q i t y * qt i) t :=
      hasDerivAt_fn _ (HasDerivAt.sum (u := Finset.univ) fun i _ ↦
        (((hdt i).pow 2).const_mul (ksWeights τ i / 2)).congr_deriv (by ring))
        fun s ↦ by simp [weightedQuadraticEntropy_apply]
    rw [hd0.deriv, Fin.sum_univ_four]; simp
  have hd_psi : deriv (fun r : ℝ ↦ ksEntropyFlux f (fun i ↦ q i t (r : AddCircle L))) y =
      q 0 t y * deriv f (q 0 t y) * qx 0 + qx 0 * q 3 t y + q 0 t y * qx 3 -
        qx 1 * q 2 t y - q 1 t y * qx 2 := by
    have hd1 := hasDerivAt_fn (fun r : ℝ ↦ ksEntropyFlux f (fun i ↦ q i t (r : AddCircle L)))
      ((((hasDerivAt_scalarEntropyFlux hf (q 0 t y)).comp y (hdx 0)).add
        ((hdx 0).mul (hdx 3))).sub ((hdx 1).mul (hdx 2)))
      fun _ ↦ by simp [ksEntropyFlux_apply]
    rw [hd1.deriv]; ring
  have hb0 := hbal 0; have hb1 := hbal 1; have hb2 := hbal 2; have hb3 := hbal 3
  rw [(hasDerivAt_fn (fun r : ℝ ↦ ksFlux f τ 0 (fun i ↦ q i t r))
    (((hf.differentiable one_ne_zero (q 0 t y)).hasDerivAt.comp y (hdx 0)).add (hdx 3))
    fun _ ↦ rfl).deriv, ksSource_zero] at hb0
  rw [(hasDerivAt_fn (fun r : ℝ ↦ ksFlux f τ 1 (fun i ↦ q i t r))
    ((hdx 2).const_mul (-τ⁻¹)) fun _ ↦ rfl).deriv, ksSource_one] at hb1
  rw [(hasDerivAt_fn (fun r : ℝ ↦ ksFlux f τ 2 (fun i ↦ q i t r))
    ((hdx 1).const_mul (-τ⁻¹)) fun _ ↦ rfl).deriv, ksSource_two] at hb2
  rw [(hasDerivAt_fn (fun r : ℝ ↦ ksFlux f τ 3 (fun i ↦ q i t r))
    ((hdx 0).const_mul τ⁻¹) fun _ ↦ rfl).deriv, ksSource_three] at hb3
  have hm1 : τ * qt 1 = qx 2 - q 3 t y := by
    have h := congrArg (τ * ·) hb1; dsimp [qt, qx] at h ⊢; field_simp at h; linarith
  have hm2 : τ * qt 2 = qx 1 - q 2 t y := by
    have h := congrArg (τ * ·) hb2; dsimp [qt, qx] at h ⊢; field_simp at h; linarith
  have hm3 : τ * qt 3 = -qx 0 + q 1 t y := by
    have h := congrArg (τ * ·) hb3; dsimp [qt, qx] at h ⊢; field_simp at h; linarith
  rw [hd_eta, hd_psi, ksEntropyProduction_apply,
    show qt 0 = -(deriv f (q 0 t y) * qx 0 + qx 3) - q 2 t y by dsimp [qt]; linarith,
    show τ * q 1 t y * qt 1 = q 1 t y * (τ * qt 1) by ring, hm1,
    show τ * q 2 t y * qt 2 = q 2 t y * (τ * qt 2) by ring, hm2,
    show τ * q 3 t y * qt 3 = q 3 t y * (τ * qt 3) by ring, hm3]
  ring

/-- Classical periodic energy rate `d/dt ∫_Ω η(q) dx = ∫_Ω (-q₀ q₂ - q₂^2) dx` for the proposed
hyperbolic KS system. -/
theorem hasDerivAt_ksEnergy_of_classical {L τ t₀ : ℝ} [Fact (0 < L)] (hτ : τ ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {q : Fin 4 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 4, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2))
    (hbal : ∀ (j : Fin 4) (x : ℝ), deriv (fun s ↦ q j s (x : AddCircle L)) t₀ +
      deriv (fun y : ℝ ↦ ksFlux f τ j (fun i ↦ q i t₀ (y : AddCircle L))) x =
        ksSource τ j (fun i ↦ q i t₀ (x : AddCircle L))) :
    HasDerivAt (fun t ↦ ∫ x : AddCircle L,
        weightedQuadraticEntropy (ksWeights τ) (fun i ↦ q i t x))
      (∫ x : AddCircle L, ksEntropyProduction (fun i ↦ q i t₀ x)) t₀ := by
  have hQ_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ fun i : Fin 4 ↦ q i z.1 z.2) := contDiff_pi.2 hq_c1
  let F : ℝ → AddCircle L → ℝ := fun t x ↦
    weightedQuadraticEntropy (ksWeights τ) (fun i ↦ q i t x)
  have hd_int := hasDerivAt_integral_c1_lift_ks (F := F) ((contDiff_ksEntropy τ).comp hQ_c1) t₀
  let Ψ : AddCircle L → ℝ := fun x ↦ ksEntropyFlux f (fun i ↦ q i t₀ x)
  have hΨ_c1 : ContDiff ℝ 1 (spaceCover Ψ) := by
    rw [spaceCover_def]
    exact ((contDiff_ksEntropyFlux hf).comp hQ_c1).comp (contDiff_const.prodMk contDiff_id)
  have hi_D : Integrable
      (fun x : AddCircle L ↦ ksEntropyProduction (fun i ↦ q i t₀ x)) volume := by
    refine (continuous_ksEntropyProduction.comp (continuous_pi fun i ↦ ?_))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (continuous_uncurry_lift (hq_c1 i).continuous).comp
      (continuous_const.prodMk continuous_id)
  have hi_Ψx : Integrable (periodicSpaceDeriv Ψ) volume := by
    refine ((QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples L)).isQuotientMap
      |>.continuous_iff.2 ?_).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show periodicSpaceDeriv Ψ ∘ QuotientAddGroup.mk = deriv (spaceCover Ψ) from
      funext (periodicSpaceDeriv_coe Ψ)]
    exact hΨ_c1.continuous_deriv le_rfl
  have hint_eq : ∫ x : AddCircle L, periodicTestTimeDeriv F t₀ x =
      ∫ x : AddCircle L, ksEntropyProduction (fun i ↦ q i t₀ x) := by
    have hpt : ∀ x : AddCircle L, periodicTestTimeDeriv F t₀ x =
        ksEntropyProduction (fun i ↦ q i t₀ x) - periodicSpaceDeriv Ψ x := fun x ↦ by
      induction x using QuotientAddGroup.induction_on with
      | H y =>
        rw [periodicTestTimeDeriv_apply, periodicSpaceDeriv_coe, spaceCover_def]
        linarith [classical_ks_entropy_eq hτ hf hq_c1 (fun j ↦ hbal j y)]
    rw [integral_congr_ae (.of_forall hpt), integral_sub hi_D hi_Ψx,
      integral_periodicSpaceDeriv_eq_zero hΨ_c1, sub_zero]
  rwa [hint_eq] at hd_int

/-- Controlled spatial energy growth bound `∫_Ω (-q₀ q₂ - q₂^2) dx ≤ (1/4) ∫_Ω q₀^2 dx`. -/
theorem ksEnergy_deriv_le_quarter_l2 {L : ℝ} [Fact (0 < L)] {q : Fin 4 → AddCircle L → ℝ}
    (hq : ∀ j : Fin 4, MemLp (q j) 2 volume) :
    ∫ x : AddCircle L, ksEntropyProduction (fun i ↦ q i x) ≤
      (1 / 4 : ℝ) * ∫ x : AddCircle L, (q 0 x) ^ 2 := by
  have hi_lhs : Integrable (fun x : AddCircle L ↦ ksEntropyProduction (fun i ↦ q i x)) volume :=
    ((((hq 0).neg.integrable_mul (hq 2)).sub (hq 2).integrable_sq)).congr
      (.of_forall fun _ ↦ by simp [ksEntropyProduction_apply])
  rw [← integral_const_mul]
  exact integral_mono hi_lhs ((hq 0).integrable_sq.const_mul (1 / 4)) fun x ↦ by
    simpa [div_eq_inv_mul, mul_comm] using ksEntropyProduction_le (fun i ↦ q i x)

/-- Every `C^1` classical periodic solution of the proposed hyperbolic KS system with `τ ≠ 0`
satisfies `IsGenKSEntropySolution`. -/
theorem isGenKSEntropySolution_of_classical {L T τ : ℝ} [Fact (0 < L)] (hT : 0 < T) (hτ : τ ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {qInit : Fin 4 → AddCircle L → ℝ}
    {q : Fin 4 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 4, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2))
    (hq_init : ∀ (j : Fin 4) (x : AddCircle L), q j 0 x = qInit j x)
    (hbal : ∀ (j : Fin 4), ∀ t ∈ Icc 0 T, ∀ x : ℝ, deriv (fun s ↦ q j s (x : AddCircle L)) t +
      deriv (fun y : ℝ ↦ ksFlux f τ j (fun i ↦ q i t (y : AddCircle L))) x =
        ksSource τ j (fun i ↦ q i t (x : AddCircle L))) :
    IsGenKSEntropySolution L T f τ qInit q := by
  refine isPeriodicEntropySolution_of_classical hT hq_c1 ?_ ?_
    (contDiff_ksEntropy τ) (contDiff_ksEntropyFlux hf) continuous_ksEntropyProduction
    hq_init hbal fun t ht x ↦ (classical_ks_entropy_eq hτ hf hq_c1 (fun j ↦ hbal j t ht x)).le
  · intro j; fin_cases j
    · exact (hf.comp (contDiff_coord4 0)).add (contDiff_coord4 3)
    · exact contDiff_const.mul (contDiff_coord4 2)
    · exact contDiff_const.mul (contDiff_coord4 1)
    · exact contDiff_const.mul (contDiff_coord4 0)
  · intro j; fin_cases j
    · exact (continuous_apply 2).neg
    · exact continuous_const.mul (continuous_apply 3)
    · exact continuous_const.mul (continuous_apply 2)
    · exact continuous_const.mul (continuous_apply 1)

/-! ### Section 2: Flux Jacobian, real eigenvalues, and global diagonalizability -/

/-- Four-by-four flux Jacobian matrix of `ksFlux f τ` evaluated at `q₀ = f'(q 0)`. -/
def ksFluxJacobian (q₀ τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![q₀, 0, 0, 1], ![0, 0, -τ⁻¹, 0], ![0, -τ⁻¹, 0, 0], ![τ⁻¹, 0, 0, 0]]

theorem ksFluxJacobian_def (q₀ τ : ℝ) : ksFluxJacobian q₀ τ =
    Matrix.of ![![q₀, 0, 0, 1], ![0, 0, -τ⁻¹, 0], ![0, -τ⁻¹, 0, 0], ![τ⁻¹, 0, 0, 0]] := by rfl

/-- Coordinatewise `HasDerivAt` of `ksFlux f τ` equals `ksFluxJacobian (deriv f (q 0)) τ`. -/
theorem hasDerivAt_ksFlux_eq_ksFluxJacobian {f : ℝ → ℝ} (q : Fin 4 → ℝ)
    (hf : DifferentiableAt ℝ f (q 0)) (τ : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s : ℝ ↦ ksFlux f τ i (Function.update q j s))
      (ksFluxJacobian (deriv f (q 0)) τ i j) (q j) := by
  fin_cases i <;> fin_cases j
  · simpa [ksFluxJacobian, Function.update] using hf.hasDerivAt.add_const (q 3)
  · simpa [ksFluxJacobian, Function.update] using hasDerivAt_const (q 1) (f (q 0) + q 3)
  · simpa [ksFluxJacobian, Function.update] using hasDerivAt_const (q 2) (f (q 0) + q 3)
  · simpa [ksFluxJacobian, Function.update] using (hasDerivAt_id (q 3)).const_add (f (q 0))
  · simpa [ksFluxJacobian, Function.update] using hasDerivAt_const (q 0) (-τ⁻¹ * q 2)
  · simpa [ksFluxJacobian, Function.update] using hasDerivAt_const (q 1) (-τ⁻¹ * q 2)
  · simpa [ksFluxJacobian, Function.update] using (hasDerivAt_id (q 2)).const_mul (-τ⁻¹)
  · simpa [ksFluxJacobian, Function.update] using hasDerivAt_const (q 3) (-τ⁻¹ * q 2)
  · simpa [ksFluxJacobian, Function.update] using hasDerivAt_const (q 0) (-τ⁻¹ * q 1)
  · simpa [ksFluxJacobian, Function.update] using (hasDerivAt_id (q 1)).const_mul (-τ⁻¹)
  · simpa [ksFluxJacobian, Function.update] using hasDerivAt_const (q 2) (-τ⁻¹ * q 1)
  · simpa [ksFluxJacobian, Function.update] using hasDerivAt_const (q 3) (-τ⁻¹ * q 1)
  · simpa [ksFluxJacobian, Function.update] using (hasDerivAt_id (q 0)).const_mul τ⁻¹
  · simpa [ksFluxJacobian, Function.update] using hasDerivAt_const (q 1) (τ⁻¹ * q 0)
  · simpa [ksFluxJacobian, Function.update] using hasDerivAt_const (q 2) (τ⁻¹ * q 0)
  · simpa [ksFluxJacobian, Function.update] using hasDerivAt_const (q 3) (τ⁻¹ * q 0)

/-- Exact real eigenvalues `(-1/τ, 1/τ, (q₀ - √(q₀^2 + 4/τ))/2, (q₀ + √(q₀^2 + 4/τ))/2)` of
`ksFluxJacobian q₀ τ`. -/
def ksEigenval (q₀ τ : ℝ) : Fin 4 → ℝ :=
  ![-1 / τ, 1 / τ, (q₀ - Real.sqrt (q₀ ^ 2 + 4 / τ)) / 2, (q₀ + Real.sqrt (q₀ ^ 2 + 4 / τ)) / 2]
theorem ksEigenval_def (q₀ τ : ℝ) : ksEigenval q₀ τ =
    ![-1 / τ, 1 / τ, (q₀ - Real.sqrt (q₀ ^ 2 + 4 / τ)) / 2,
      (q₀ + Real.sqrt (q₀ ^ 2 + 4 / τ)) / 2] := by rfl
@[simp] theorem ksEigenval_zero (q₀ τ : ℝ) : ksEigenval q₀ τ 0 = -1 / τ := by rfl
@[simp] theorem ksEigenval_one (q₀ τ : ℝ) : ksEigenval q₀ τ 1 = 1 / τ := by rfl
@[simp] theorem ksEigenval_two (q₀ τ : ℝ) :
    ksEigenval q₀ τ 2 = (q₀ - Real.sqrt (q₀ ^ 2 + 4 / τ)) / 2 := by rfl
@[simp] theorem ksEigenval_three (q₀ τ : ℝ) :
    ksEigenval q₀ τ 3 = (q₀ + Real.sqrt (q₀ ^ 2 + 4 / τ)) / 2 := by rfl

/-- Right eigenvectors of `ksFluxJacobian q₀ τ` associated with `ksEigenval q₀ τ`. -/
def ksEigenvec (q₀ τ : ℝ) : Fin 4 → (Fin 4 → ℝ) :=
  ![![0, 1, 1, 0], ![0, -1, 1, 0],
    ![τ * ksEigenval q₀ τ 2, 0, 0, 1], ![τ * ksEigenval q₀ τ 3, 0, 0, 1]]
theorem ksEigenvec_def (q₀ τ : ℝ) : ksEigenvec q₀ τ =
    ![![0, 1, 1, 0], ![0, -1, 1, 0],
      ![τ * ksEigenval q₀ τ 2, 0, 0, 1], ![τ * ksEigenval q₀ τ 3, 0, 0, 1]] := by rfl

/-- For every `q₀ : ℝ` and `τ > 0`, `ksEigenvec q₀ τ k` is an eigenvector of `ksFluxJacobian q₀ τ`
with eigenvalue `ksEigenval q₀ τ k`. -/
theorem ksFluxJacobian_mulVec_ksEigenvec (q₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) (k : Fin 4) :
    (ksFluxJacobian q₀ τ).mulVec (ksEigenvec q₀ τ k) =
      ksEigenval q₀ τ k • ksEigenvec q₀ τ k := by
  have hsq : Real.sqrt (q₀ ^ 2 + 4 / τ) ^ 2 = q₀ ^ 2 + 4 / τ := Real.sq_sqrt (by positivity)
  have h2 : q₀ * (τ * ksEigenval q₀ τ 2) + 1 = ksEigenval q₀ τ 2 * (τ * ksEigenval q₀ τ 2) := by
    simp only [ksEigenval_two]; generalize Real.sqrt (q₀ ^ 2 + 4 / τ) = r at hsq ⊢
    have hr : τ * r ^ 2 = q₀ ^ 2 * τ + 4 := by rw [hsq]; field_simp [hτ.ne']
    field_simp [hτ.ne']; ring_nf; linarith [hr]
  have h3 : q₀ * (τ * ksEigenval q₀ τ 3) + 1 = ksEigenval q₀ τ 3 * (τ * ksEigenval q₀ τ 3) := by
    simp only [ksEigenval_three]; generalize Real.sqrt (q₀ ^ 2 + 4 / τ) = r at hsq ⊢
    have hr : τ * r ^ 2 = q₀ ^ 2 * τ + 4 := by rw [hsq]; field_simp [hτ.ne']
    field_simp [hτ.ne']; ring_nf; linarith [hr]
  have hi2 : τ⁻¹ * (τ * ksEigenval q₀ τ 2) = ksEigenval q₀ τ 2 := inv_mul_cancel_left₀ hτ.ne' _
  have hi3 : τ⁻¹ * (τ * ksEigenval q₀ τ 3) = ksEigenval q₀ τ 3 := inv_mul_cancel_left₀ hτ.ne' _
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [ksFluxJacobian, ksEigenvec, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      -ksEigenval_two, -ksEigenval_three, h2, h3, hi2, hi3, div_eq_mul_inv]

/-- For every `q₀ : ℝ` and `τ > 0`, `ksEigenvec q₀ τ` is linearly independent over `ℝ`, so
`ksFluxJacobian q₀ τ` is globally diagonalizable over `ℝ`. -/
theorem linearIndependent_ksEigenvec (q₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    LinearIndependent ℝ (ksEigenvec q₀ τ) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc1a : c 0 - c 1 = 0 := by
    have h := congrFun hc 1; simp [ksEigenvec, Fin.sum_univ_four] at h; linarith
  have hc1b : c 0 + c 1 = 0 := by
    have h := congrFun hc 2; simp [ksEigenvec, Fin.sum_univ_four] at h; linarith
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc23 : c 2 + c 3 = 0 := by
    simpa [ksEigenvec, Fin.sum_univ_four, hc0, hc1] using congrFun hc 3
  have hc_top : c 2 * (τ * ksEigenval q₀ τ 2) + c 3 * (τ * ksEigenval q₀ τ 3) = 0 := by
    simpa [ksEigenvec, Fin.sum_univ_four, hc0, hc1] using congrFun hc 0
  have hpos : 0 < Real.sqrt (q₀ ^ 2 + 4 / τ) := Real.sqrt_pos.2 (by positivity)
  have hc3_eq : c 3 = -c 2 := by linarith
  have hprod : τ * Real.sqrt (q₀ ^ 2 + 4 / τ) * c 2 = 0 := by
    rw [hc3_eq] at hc_top; simp only [ksEigenval_two, ksEigenval_three] at hc_top; linarith
  have hc2 : c 2 = 0 := (mul_eq_zero.1 hprod).resolve_left (mul_pos hτ hpos).ne'
  have hc3 : c 3 = 0 := by linarith
  intro k; fin_cases k <;> simp [hc0, hc1, hc2, hc3]

/-! ### Section 3: Symbolic approximate jet `ksApproxJet` -/

private def ksJet2 : JetPoly := JetPoly.single 0 0 2 1
private def ksJet1 : JetPoly := (JetPoly.single 0 0 1 1).add (JetPoly.single 1 1 1 1)
private def ksJet3 : JetPoly := ksJet2.dx.sub ksJet1.tauDt
private def ksJet0 : JetPoly := (ksJet1.sub ksJet3.tauDt).antiDx

/-- Four-component symbolic approximate jet `q̄` of the hyperbolic KS system. -/
def ksApproxJet : Fin 4 → JetPoly := ![ksJet0, ksJet1, ksJet2, ksJet3]
theorem ksApproxJet_def : ksApproxJet =
    ![(((JetPoly.single 0 0 1 1).add (JetPoly.single 1 1 1 1)).sub
        ((JetPoly.single 0 0 2 1).dx.sub
          ((JetPoly.single 0 0 1 1).add (JetPoly.single 1 1 1 1)).tauDt).tauDt).antiDx,
      (JetPoly.single 0 0 1 1).add (JetPoly.single 1 1 1 1),
      JetPoly.single 0 0 2 1,
      (JetPoly.single 0 0 2 1).dx.sub
        ((JetPoly.single 0 0 1 1).add (JetPoly.single 1 1 1 1)).tauDt] := by rfl
private lemma ksApproxJet_zero_eq : ksApproxJet 0 = ksJet0 := by rfl
private lemma ksApproxJet_one_eq : ksApproxJet 1 = ksJet1 := by rfl
private lemma ksApproxJet_two_eq : ksApproxJet 2 = ksJet2 := by rfl
private lemma ksApproxJet_three_eq : ksApproxJet 3 = ksJet3 := by rfl

/-- Every component of `ksApproxJet` has total derivative order at most `3`. -/
theorem maxOrder_ksApproxJet (j : Fin 4) : JetPoly.MaxOrder 3 (ksApproxJet j) := by
  fin_cases j <;> simp [ksApproxJet, ksJet0, ksJet1, ksJet2, ksJet3, JetPoly.maxOrder_iff,
    JetPoly.single_def, JetPoly.add_def, JetPoly.sub_def, JetPoly.neg_def]
/-- For every `j : Fin 4`, the `τ^0` part of `ksApproxJet j` is `∂_x^j u`. -/
theorem tauZeroPart_ksApproxJet (j : Fin 4) :
    (ksApproxJet j).tauZeroPart = JetPoly.single 0 0 j.val 1 := by
  fin_cases j <;> simp [ksApproxJet, ksJet0, ksJet1, ksJet2, ksJet3, JetPoly.tauZeroPart_def,
    JetPoly.single_def, JetPoly.add_def, JetPoly.sub_def, JetPoly.neg_def]
/-- Every `τ^0` monomial in `ksApproxJet j` is purely spatial (`tOrd = 0`). -/
theorem tauZeroPureSpace_ksApproxJet (j : Fin 4) : JetPoly.TauZeroPureSpace (ksApproxJet j) := by
  fin_cases j <;> simp [ksApproxJet, ksJet0, ksJet1, ksJet2, ksJet3, JetPoly.tauZeroPureSpace_iff,
    JetPoly.single_def, JetPoly.add_def, JetPoly.sub_def, JetPoly.neg_def]

/-- Exact satisfaction of auxiliary equation `j = 1`: `τ ∂_t q̄₁ - (∂_x q̄₂ - q̄₃) = 0`. -/
theorem evalJetPoly_ksApproxJet_eq_one (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ)
    (τ t : ℝ) (x : AddCircle L) :
    τ * evalJetPoly L T 4 u τ (ksApproxJet 1).dt t x -
      (evalJetPoly L T 4 u τ (ksApproxJet 2).dx t x -
        evalJetPoly L T 4 u τ (ksApproxJet 3) t x) = 0 := by
  rw [ksApproxJet_one_eq, ksApproxJet_two_eq, ksApproxJet_three_eq, ksJet3]
  simp only [evalJetPoly_sub, evalJetPoly_tauDt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Exact satisfaction of auxiliary equation `j = 2`: `τ ∂_t q̄₂ - (∂_x q̄₁ - q̄₂) = 0`. -/
theorem evalJetPoly_ksApproxJet_eq_two (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ)
    (τ t : ℝ) (x : AddCircle L) :
    τ * evalJetPoly L T 4 u τ (ksApproxJet 2).dt t x -
      (evalJetPoly L T 4 u τ (ksApproxJet 1).dx t x -
        evalJetPoly L T 4 u τ (ksApproxJet 2) t x) = 0 := by
  rw [ksApproxJet_one_eq, ksApproxJet_two_eq]
  simp [ksJet1, ksJet2, JetPoly.single_def, JetPoly.add_def]

/-- Exact satisfaction of auxiliary equation `j = 3`: `τ ∂_t q̄₃ + (∂_x q̄₀ - q̄₁) = 0`. -/
theorem evalJetPoly_ksApproxJet_eq_three (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ)
    (τ t : ℝ) (x : AddCircle L) :
    τ * evalJetPoly L T 4 u τ (ksApproxJet 3).dt t x +
      (evalJetPoly L T 4 u τ (ksApproxJet 0).dx t x -
        evalJetPoly L T 4 u τ (ksApproxJet 1) t x) = 0 := by
  have hmin1 : JetPoly.MinXOrder 1 (ksJet1.sub ksJet3.tauDt) := by
    simp [ksJet1, ksJet3, ksJet2, JetPoly.minXOrder_iff, JetPoly.single_def, JetPoly.add_def,
      JetPoly.sub_def, JetPoly.neg_def]
  rw [ksApproxJet_zero_eq, ksApproxJet_one_eq, ksApproxJet_three_eq, ksJet0,
    JetPoly.dx_antiDx_eq hmin1]
  simp only [evalJetPoly_sub, evalJetPoly_tauDt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Papers.arxiv_2508_04112
