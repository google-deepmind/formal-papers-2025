module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Young-Pil Choi, Dowan Koo,
   Oliver Tse, "Exponential and algebraic decay in Euler--alignment system with nonlocal
   interaction forces", arXiv:2510.14123, https://arxiv.org/abs/2510.14123v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Shared Definitions for Euler--Alignment with Nonlocal Interaction Forces

Core mathematical definitions and definitional API lemmas for the formalization of
José A. Carrillo, Young-Pil Choi, Dowan Koo, and Oliver Tse, *Exponential and algebraic decay in
Euler--alignment system with nonlocal interaction forces* (`arXiv:2510.14123`).

All definitions are stated on canonical `Mathlib` and `TauCeti` carriers:
- Lebesgue densities as `MeasureTheory.Measure` via `volume.withDensity`,
- multi-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)` with its canonical Lebesgue measure,
- support diameters via `Metric.diam`,
- classical derivatives via `ContDiff`, `HasDerivAt`, `deriv`, `fderiv`, and `gradient`.

## Main declarations

- `densityMeasure`, `rhoAsympCoulomb`, `measureAsympCoulomb`: density-weighted measures and the
  asymptotic uniform profile `(1/2) 1_{[c - 1, c + 1]}` for the 1D Coulomb--quadratic potential.
- `IsLambdaConvex1D`, `IsLambdaLambdaConvex1D`, `IsLambdaLambdaConvex`: one- and multi-dimensional
  `(λ, Λ)`-convexity conditions `(1.3)`, `(1.7)`, `(1.8)`.
- `coulombQuadPotential`, `coulombQuadDeriv`: the 1D repulsive--attractive Coulomb--quadratic
  potential `W(x) = -|x| + x² / 2` and its odd force `W'(x) = x - sgn(x)`.
- `IsCommWeight`, `IsCommWeight1D`, `psiPrimitive`, `phiWeightIntegral`: radial communication
  weights, the primitive `Ψ(r) = ∫_0^r φ(|s|) ds`, and the radial weight integral
  `∫_0^r s φ(s) ds`.
- `interactionForce1D`, `alignmentForce1D`, `interactionForceMultiD`, `alignmentForceMultiD`:
  nonlocal interaction and velocity-alignment operators in `(1.1)`.
- `centerOfMass`, `asympVelocity`, `etaRef`, `etaAsympCoulomb`, `auxOmega`, `tildeEtaCoulomb`,
  `tildeOmegaCoulomb`: macroscopic observables, reference Lagrangian map, and 1D auxiliary
  variables.
- `IsLagrangianSol1D`, `IsLagrangianSolMultiD`, `IsClassicalEulerAlignment1D`,
  `IsClassicalEulerAlignmentMultiD`: global-in-time classical Lagrangian and Eulerian solution
  predicates for `(1.1)` and `(2.2)`.
-/

open MeasureTheory Set

public section

namespace Papers.arxiv_2510_14123

/-! ### Density measures and asymptotic profiles -/

/-- The measure `ρ(x) dx` associated with a real-valued density function `ρ` on a measure space
(typically `ℝ` or `EuclideanSpace ℝ (Fin d)` with Lebesgue `volume`). -/
noncomputable def densityMeasure {E : Type*} [MeasureSpace E] (ρ : E → ℝ) : Measure E :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))

/-- Unfolding identity for `densityMeasure`. -/
theorem densityMeasure_def {E : Type*} [MeasureSpace E] (ρ : E → ℝ) :
    densityMeasure ρ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  rfl

/-- The uniform density `(1 / 2) 1_{[c - 1, c + 1]}` centered at `c ∈ ℝ`, which is the asymptotic
flock profile `(1.9)` / `(2.5)` for the 1D Coulomb--quadratic potential. -/
noncomputable def rhoAsympCoulomb (c x : ℝ) : ℝ :=
  Set.indicator (Set.Icc (c - 1) (c + 1)) (fun _ ↦ (1 : ℝ) / 2) x

/-- Unfolding identity for `rhoAsympCoulomb`. -/
theorem rhoAsympCoulomb_def (c : ℝ) :
    rhoAsympCoulomb c = Set.indicator (Set.Icc (c - 1) (c + 1)) (fun _ ↦ (1 : ℝ) / 2) := by
  rfl

/-- Evaluation of `rhoAsympCoulomb` at a point `x`. -/
@[simp]
theorem rhoAsympCoulomb_apply (c x : ℝ) :
    rhoAsympCoulomb c x = Set.indicator (Set.Icc (c - 1) (c + 1)) (fun _ ↦ (1 : ℝ) / 2) x := by
  rfl

/-- The asymptotic uniform probability measure `ρ_∞(t)` on `[c - 1, c + 1]` in the 1D
Coulomb--quadratic case. -/
noncomputable def measureAsympCoulomb (c : ℝ) : Measure ℝ :=
  densityMeasure (rhoAsympCoulomb c)

/-- Unfolding identity for `measureAsympCoulomb`. -/
theorem measureAsympCoulomb_def (c : ℝ) :
    measureAsympCoulomb c = densityMeasure (rhoAsympCoulomb c) := by
  rfl

/-! ### Interaction potentials and convexity conditions -/

/-- One-dimensional `λ`-convexity `(1.8)` on the derivative `W'`: `λ > 0` and
`λ (x - y) ≤ W'(x) - W'(y)` for all `x > y`. -/
def IsLambdaConvex1D (W' : ℝ → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ x y : ℝ, y < x → lam * (x - y) ≤ W' x - W' y

/-- Characterizing equivalence for `IsLambdaConvex1D`. -/
theorem isLambdaConvex1D_iff (W' : ℝ → ℝ) (lam : ℝ) :
    IsLambdaConvex1D W' lam ↔ 0 < lam ∧ ∀ x y : ℝ, y < x → lam * (x - y) ≤ W' x - W' y := by
  rfl

/-- One-dimensional `(λ, Λ)`-convexity `(1.7)` on the derivative `W'`: `0 < λ ≤ Λ` and
`λ (x - y) ≤ W'(x) - W'(y) ≤ Λ (x - y)` for all `x > y`. -/
def IsLambdaLambdaConvex1D (W' : ℝ → ℝ) (lam Lam : ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧
    ∀ x y : ℝ, y < x → lam * (x - y) ≤ W' x - W' y ∧ W' x - W' y ≤ Lam * (x - y)

/-- Characterizing equivalence for `IsLambdaLambdaConvex1D`. -/
theorem isLambdaLambdaConvex1D_iff (W' : ℝ → ℝ) (lam Lam : ℝ) :
    IsLambdaLambdaConvex1D W' lam Lam ↔
      0 < lam ∧ lam ≤ Lam ∧
        ∀ x y : ℝ, y < x → lam * (x - y) ≤ W' x - W' y ∧ W' x - W' y ≤ Lam * (x - y) := by
  rfl

/-- Any `(λ, Λ)`-convex 1D potential derivative is in particular `λ`-convex. -/
theorem IsLambdaLambdaConvex1D.isLambdaConvex1D {W' : ℝ → ℝ} {lam Lam : ℝ}
    (h : IsLambdaLambdaConvex1D W' lam Lam) : IsLambdaConvex1D W' lam :=
  ⟨h.1, fun x y hxy ↦ (h.2.2 x y hxy).1⟩

/-- Multi-dimensional `(λ, Λ)`-convexity `(1.3)` for a symmetric `C¹` potential
`W : EuclideanSpace ℝ (Fin d) → ℝ`: `0 < λ ≤ Λ`, `W ∈ C¹`, `W(-x) = W(x)`, and
`λ ‖x - y‖² ≤ ⟨∇W(x) - ∇W(y), x - y⟩ ≤ Λ ‖x - y‖²` for all `x, y`. -/
def IsLambdaLambdaConvex {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ) (lam Lam : ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧ ContDiff ℝ 1 W ∧ (∀ x, W (-x) = W x) ∧
    ∀ x y : EuclideanSpace ℝ (Fin d),
      lam * ‖x - y‖ ^ 2 ≤ inner ℝ (gradient W x - gradient W y) (x - y) ∧
        inner ℝ (gradient W x - gradient W y) (x - y) ≤ Lam * ‖x - y‖ ^ 2

/-- Characterizing equivalence for `IsLambdaLambdaConvex`. -/
theorem isLambdaLambdaConvex_iff {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ) (lam Lam : ℝ) :
    IsLambdaLambdaConvex W lam Lam ↔
      0 < lam ∧ lam ≤ Lam ∧ ContDiff ℝ 1 W ∧ (∀ x, W (-x) = W x) ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          lam * ‖x - y‖ ^ 2 ≤ inner ℝ (gradient W x - gradient W y) (x - y) ∧
            inner ℝ (gradient W x - gradient W y) (x - y) ≤ Lam * ‖x - y‖ ^ 2 := by
  rfl

/-- The 1D repulsive--attractive Coulomb--quadratic potential `(1.4)` / `(1.9)`:
`W(x) = -|x| + x² / 2`. -/
noncomputable def coulombQuadPotential (x : ℝ) : ℝ :=
  -|x| + x ^ 2 / 2

/-- Unfolding identity for `coulombQuadPotential`. -/
theorem coulombQuadPotential_def :
    coulombQuadPotential = fun x : ℝ ↦ -|x| + x ^ 2 / 2 := by
  rfl

/-- Evaluation of `coulombQuadPotential`. -/
@[simp]
theorem coulombQuadPotential_apply (x : ℝ) :
    coulombQuadPotential x = -|x| + x ^ 2 / 2 := by
  rfl

/-- Symmetry `W(-x) = W(x)` of `coulombQuadPotential`. -/
theorem coulombQuadPotential_neg (x : ℝ) :
    coulombQuadPotential (-x) = coulombQuadPotential x := by
  simp [coulombQuadPotential_apply]

/-- The odd interaction force `W'(x) = x - sgn(x)` associated with the 1D Coulomb--quadratic
potential `W(x) = -|x| + x² / 2` (with `sgn(0) = 0`). -/
noncomputable def coulombQuadDeriv (x : ℝ) : ℝ :=
  x - Real.sign x

/-- Unfolding identity for `coulombQuadDeriv`. -/
theorem coulombQuadDeriv_def :
    coulombQuadDeriv = fun x : ℝ ↦ x - Real.sign x := by
  rfl

/-- Evaluation of `coulombQuadDeriv`. -/
@[simp]
theorem coulombQuadDeriv_apply (x : ℝ) :
    coulombQuadDeriv x = x - Real.sign x := by
  rfl

/-- `coulombQuadDeriv` is odd: `W'(-x) = -W'(x)`. -/
theorem coulombQuadDeriv_neg (x : ℝ) :
    coulombQuadDeriv (-x) = -coulombQuadDeriv x := by
  simp only [coulombQuadDeriv_apply, Real.sign_neg]
  ring

/-- `coulombQuadDeriv 0 = 0`. -/
theorem coulombQuadDeriv_zero : coulombQuadDeriv 0 = 0 := by
  simp [coulombQuadDeriv_apply]

/-- For every `x ≠ 0`, `coulombQuadPotential` has derivative `coulombQuadDeriv x` at `x`. -/
theorem hasDerivAt_coulombQuadPotential {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt coulombQuadPotential (coulombQuadDeriv x) x := by
  rw [coulombQuadPotential_def, coulombQuadDeriv_apply]
  have h1 : HasDerivAt (fun y : ℝ ↦ -|y|) (-Real.sign x) x := by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [Real.sign_of_neg hlt]
      have heq : (fun y : ℝ ↦ -|y|) =ᶠ[nhds x] (fun y : ℝ ↦ y) := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        rw [abs_of_neg hy, neg_neg]
      simpa using (hasDerivAt_id x).congr_of_eventuallyEq heq
    · rw [Real.sign_of_pos hgt]
      have heq : (fun y : ℝ ↦ -|y|) =ᶠ[nhds x] (fun y : ℝ ↦ -y) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        rw [abs_of_pos hy]
      simpa using (hasDerivAt_id x).neg.congr_of_eventuallyEq heq
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    have hp := (hasDerivAt_pow 2 x).div_const 2
    convert hp using 1
    ring
  convert h1.add h2 using 1
  ring

/-! ### Communication weights and their primitives -/

/-- A radial communication weight `φ : ℝ → ℝ`: nonnegative on `[0, ∞)` and nonincreasing on
`(0, ∞)` (allowing a weak singularity at `0`). -/
def IsCommWeight (φ : ℝ → ℝ) : Prop :=
  (∀ r ≥ 0, 0 ≤ φ r) ∧ AntitoneOn φ (Set.Ioi 0)

/-- Characterizing equivalence for `IsCommWeight`. -/
theorem isCommWeight_iff (φ : ℝ → ℝ) :
    IsCommWeight φ ↔ (∀ r ≥ 0, 0 ≤ φ r) ∧ AntitoneOn φ (Set.Ioi 0) := by
  rfl

/-- A 1D locally integrable radial communication weight: satisfies `IsCommWeight φ` and is
integrable on `[0, R]` for every `R > 0`. -/
def IsCommWeight1D (φ : ℝ → ℝ) : Prop :=
  IsCommWeight φ ∧ ∀ R > 0, IntervalIntegrable φ volume 0 R

/-- Characterizing equivalence for `IsCommWeight1D`. -/
theorem isCommWeight1D_iff (φ : ℝ → ℝ) :
    IsCommWeight1D φ ↔ IsCommWeight φ ∧ ∀ R > 0, IntervalIntegrable φ volume 0 R := by
  rfl

/-- The primitive `Ψ(r) = ∫_0^r φ(|s|) ds` of the radially extended 1D communication weight
`ψ(s) = φ(|s|)` (Section 2.2 / 2.4). -/
noncomputable def psiPrimitive (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, φ |s|

/-- Unfolding identity for `psiPrimitive`. -/
theorem psiPrimitive_def (φ : ℝ → ℝ) :
    psiPrimitive φ = fun r ↦ ∫ s in (0 : ℝ)..r, φ |s| := by
  rfl

/-- Evaluation of `psiPrimitive`. -/
@[simp]
theorem psiPrimitive_apply (φ : ℝ → ℝ) (r : ℝ) :
    psiPrimitive φ r = ∫ s in (0 : ℝ)..r, φ |s| := by
  rfl

/-- `Ψ(0) = 0`. -/
theorem psiPrimitive_zero (φ : ℝ → ℝ) : psiPrimitive φ 0 = 0 := by
  simp [psiPrimitive_apply]

/-- The radial weighted integral `Φ(r) = ∫_0^r s φ(s) ds` used in the multi-dimensional singular
Lyapunov functional `Ẽ_ξ` (Section 6.2). -/
noncomputable def phiWeightIntegral (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, s * φ s

/-- Unfolding identity for `phiWeightIntegral`. -/
theorem phiWeightIntegral_def (φ : ℝ → ℝ) :
    phiWeightIntegral φ = fun r ↦ ∫ s in (0 : ℝ)..r, s * φ s := by
  rfl

/-- Evaluation of `phiWeightIntegral`. -/
@[simp]
theorem phiWeightIntegral_apply (φ : ℝ → ℝ) (r : ℝ) :
    phiWeightIntegral φ r = ∫ s in (0 : ℝ)..r, s * φ s := by
  rfl

/-- `Φ(0) = 0`. -/
theorem phiWeightIntegral_zero (φ : ℝ → ℝ) : phiWeightIntegral φ 0 = 0 := by
  simp [phiWeightIntegral_apply]

/-! ### Nonlocal interaction and alignment forces -/

/-- The 1D nonlocal interaction convolution `(W' ⋆ μ)(z) = ∫ W'(z - y) dμ(y)`. -/
noncomputable def interactionForce1D (W' : ℝ → ℝ) (μ : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ y, W' (z - y) ∂μ

/-- Unfolding identity for `interactionForce1D`. -/
theorem interactionForce1D_def (W' : ℝ → ℝ) (μ : Measure ℝ) :
    interactionForce1D W' μ = fun z ↦ ∫ y, W' (z - y) ∂μ := by
  rfl

/-- Evaluation of `interactionForce1D`. -/
@[simp]
theorem interactionForce1D_apply (W' : ℝ → ℝ) (μ : Measure ℝ) (z : ℝ) :
    interactionForce1D W' μ z = ∫ y, W' (z - y) ∂μ := by
  rfl

/-- The 1D nonlocal velocity alignment operator `∫ φ(|z - y|) (u(z) - u(y)) dμ(y)`. -/
noncomputable def alignmentForce1D (φ : ℝ → ℝ) (μ : Measure ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ y, φ |z - y| * (u z - u y) ∂μ

/-- Unfolding identity for `alignmentForce1D`. -/
theorem alignmentForce1D_def (φ : ℝ → ℝ) (μ : Measure ℝ) (u : ℝ → ℝ) :
    alignmentForce1D φ μ u = fun z ↦ ∫ y, φ |z - y| * (u z - u y) ∂μ := by
  rfl

/-- Evaluation of `alignmentForce1D`. -/
@[simp]
theorem alignmentForce1D_apply (φ : ℝ → ℝ) (μ : Measure ℝ) (u : ℝ → ℝ) (z : ℝ) :
    alignmentForce1D φ μ u z = ∫ y, φ |z - y| * (u z - u y) ∂μ := by
  rfl

/-- The multi-dimensional nonlocal interaction convolution `(∇W ⋆ μ)(z) = ∫ ∇W(z - y) dμ(y)`. -/
noncomputable def interactionForceMultiD {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ y, gradient W (z - y) ∂μ

/-- Unfolding identity for `interactionForceMultiD`. -/
theorem interactionForceMultiD_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    interactionForceMultiD W μ = fun z ↦ ∫ y, gradient W (z - y) ∂μ := by
  rfl

/-- Evaluation of `interactionForceMultiD`. -/
@[simp]
theorem interactionForceMultiD_apply {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)) :
    interactionForceMultiD W μ z = ∫ y, gradient W (z - y) ∂μ := by
  rfl

/-- The multi-dimensional nonlocal velocity alignment operator
`∫ φ(‖z - y‖) • (u(z) - u(y)) dμ(y)`. -/
noncomputable def alignmentForceMultiD {d : ℕ} (φ : ℝ → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ y, φ ‖z - y‖ • (u z - u y) ∂μ

/-- Unfolding identity for `alignmentForceMultiD`. -/
theorem alignmentForceMultiD_def {d : ℕ} (φ : ℝ → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    alignmentForceMultiD φ μ u = fun z ↦ ∫ y, φ ‖z - y‖ • (u z - u y) ∂μ := by
  rfl

/-- Evaluation of `alignmentForceMultiD`. -/
@[simp]
theorem alignmentForceMultiD_apply {d : ℕ} (φ : ℝ → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    alignmentForceMultiD φ μ u z = ∫ y, φ ‖z - y‖ • (u z - u y) ∂μ := by
  rfl

/-! ### Center of mass, asymptotic velocity, reference map, and auxiliary variables -/

/-- Center of mass `η_c = ∫ x dμ(x)` of a probability measure `μ` on a real normed space. -/
noncomputable def centerOfMass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) : E :=
  ∫ x, x ∂μ

/-- Unfolding identity for `centerOfMass`. -/
theorem centerOfMass_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) :
    centerOfMass μ = ∫ x, x ∂μ := by
  rfl

/-- Asymptotic (mean) velocity `u_∞ = ∫ u_0(x) dμ_0(x)` under unit total mass `(1.5)`. -/
noncomputable def asympVelocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ₀ : Measure E) (u₀ : E → E) : E :=
  ∫ x, u₀ x ∂μ₀

/-- Unfolding identity for `asympVelocity`. -/
theorem asympVelocity_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ₀ : Measure E) (u₀ : E → E) :
    asympVelocity μ₀ u₀ = ∫ x, u₀ x ∂μ₀ := by
  rfl

/-- Stationary 1D reference profile `η_r(x) = 2 μ_0((-∞, x]) - 1` pushing an atomless probability
measure `μ_0` forward to `Uniform[-1, 1]` (Section 2.2 / Lemma 5.4). -/
noncomputable def etaRef (μ₀ : Measure ℝ) (x : ℝ) : ℝ :=
  2 * μ₀.real (Set.Iic x) - 1

/-- Unfolding identity for `etaRef`. -/
theorem etaRef_def (μ₀ : Measure ℝ) :
    etaRef μ₀ = fun x ↦ 2 * μ₀.real (Set.Iic x) - 1 := by
  rfl

/-- Evaluation of `etaRef`. -/
@[simp]
theorem etaRef_apply (μ₀ : Measure ℝ) (x : ℝ) :
    etaRef μ₀ x = 2 * μ₀.real (Set.Iic x) - 1 := by
  rfl

/-- Asymptotic Lagrangian map `η_∞(t, x) = η_c(0) + t u_∞ + η_r(x)` for the 1D
Coulomb--quadratic potential `(2.8)`. -/
noncomputable def etaAsympCoulomb (μ₀ : Measure ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  centerOfMass μ₀ + t * asympVelocity μ₀ u₀ + etaRef μ₀ x

/-- Unfolding identity for `etaAsympCoulomb`. -/
theorem etaAsympCoulomb_def (μ₀ : Measure ℝ) (u₀ : ℝ → ℝ) :
    etaAsympCoulomb μ₀ u₀ =
      fun t x ↦ centerOfMass μ₀ + t * asympVelocity μ₀ u₀ + etaRef μ₀ x := by
  rfl

/-- Evaluation of `etaAsympCoulomb`. -/
@[simp]
theorem etaAsympCoulomb_apply (μ₀ : Measure ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) :
    etaAsympCoulomb μ₀ u₀ t x =
      centerOfMass μ₀ + t * asympVelocity μ₀ u₀ + etaRef μ₀ x := by
  rfl

/-- The difference `η_∞(t, x) - η_∞(t, y)` is time-independent and equals `η_r(x) - η_r(y)`. -/
theorem etaAsympCoulomb_sub (μ₀ : Measure ℝ) (u₀ : ℝ → ℝ) (t x y : ℝ) :
    etaAsympCoulomb μ₀ u₀ t x - etaAsympCoulomb μ₀ u₀ t y = etaRef μ₀ x - etaRef μ₀ y := by
  simp only [etaAsympCoulomb_apply]
  ring

/-- The 1D auxiliary Lagrangian velocity `(2.3)`:
`ω(t, x) = v(t, x) + ∫ Ψ(η(t, x) - η(t, y)) dμ_0(y)`. -/
noncomputable def auxOmega (φ : ℝ → ℝ) (μ₀ : Measure ℝ) (η v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  v t x + ∫ y, psiPrimitive φ (η t x - η t y) ∂μ₀

/-- Unfolding identity for `auxOmega`. -/
theorem auxOmega_def (φ : ℝ → ℝ) (μ₀ : Measure ℝ) (η v : ℝ → ℝ → ℝ) :
    auxOmega φ μ₀ η v = fun t x ↦ v t x + ∫ y, psiPrimitive φ (η t x - η t y) ∂μ₀ := by
  rfl

/-- Evaluation of `auxOmega`. -/
@[simp]
theorem auxOmega_apply (φ : ℝ → ℝ) (μ₀ : Measure ℝ) (η v : ℝ → ℝ → ℝ) (t x : ℝ) :
    auxOmega φ μ₀ η v t x = v t x + ∫ y, psiPrimitive φ (η t x - η t y) ∂μ₀ := by
  rfl

/-- Perturbed Lagrangian position `η̃(t, x) = η(t, x) - η_∞(t, x)` around the Coulomb--quadratic
asymptotic profile `(2.8)`. -/
noncomputable def tildeEtaCoulomb (μ₀ : Measure ℝ) (u₀ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  η t x - etaAsympCoulomb μ₀ u₀ t x

/-- Unfolding identity for `tildeEtaCoulomb`. -/
theorem tildeEtaCoulomb_def (μ₀ : Measure ℝ) (u₀ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) :
    tildeEtaCoulomb μ₀ u₀ η = fun t x ↦ η t x - etaAsympCoulomb μ₀ u₀ t x := by
  rfl

/-- Evaluation of `tildeEtaCoulomb`. -/
@[simp]
theorem tildeEtaCoulomb_apply (μ₀ : Measure ℝ) (u₀ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x : ℝ) :
    tildeEtaCoulomb μ₀ u₀ η t x = η t x - etaAsympCoulomb μ₀ u₀ t x := by
  rfl

/-- Perturbed auxiliary variable `(2.7)` for the 1D Coulomb--quadratic potential:
`ω̃(t, x) = v(t, x) + ∫ (Ψ(η(t, x) - η(t, y)) - Ψ(η_r(x) - η_r(y))) dμ_0(y)`. -/
noncomputable def tildeOmegaCoulomb (φ : ℝ → ℝ) (μ₀ : Measure ℝ)
    (η v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  v t x + ∫ y,
    (psiPrimitive φ (η t x - η t y) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ y)) ∂μ₀

/-- Unfolding identity for `tildeOmegaCoulomb`. -/
theorem tildeOmegaCoulomb_def (φ : ℝ → ℝ) (μ₀ : Measure ℝ) (η v : ℝ → ℝ → ℝ) :
    tildeOmegaCoulomb φ μ₀ η v =
      fun t x ↦ v t x + ∫ y,
        (psiPrimitive φ (η t x - η t y) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ y)) ∂μ₀ := by
  rfl

/-- Evaluation of `tildeOmegaCoulomb`. -/
@[simp]
theorem tildeOmegaCoulomb_apply (φ : ℝ → ℝ) (μ₀ : Measure ℝ)
    (η v : ℝ → ℝ → ℝ) (t x : ℝ) :
    tildeOmegaCoulomb φ μ₀ η v t x =
      v t x + ∫ y,
        (psiPrimitive φ (η t x - η t y) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ y)) ∂μ₀ := by
  rfl

/-! ### Lagrangian and classical Eulerian solution predicates -/

/-- A global-in-time classical 1D Lagrangian solution `(η, v)` to `(2.2)` on `[0, ∞) × ℝ` with
initial probability density `ρ_0` (`μ_0 = densityMeasure ρ_0`). -/
structure IsLagrangianSol1D (W' φ : ℝ → ℝ) (ρ₀ : ℝ → ℝ) (η v : ℝ → ℝ → ℝ) : Prop where
  /-- Initial density is nonnegative. -/
  rho0_nonneg : ∀ x, 0 ≤ ρ₀ x
  /-- Initial density is continuous. -/
  rho0_cont : Continuous ρ₀
  /-- Total initial mass is normalized to `1`. -/
  rho0_mass : ∫ x, ρ₀ x = 1
  /-- Flow starts at the identity: `η(0, x) = x`. -/
  eta_zero : ∀ x, η 0 x = x
  /-- Joint continuity of the flow map `(t, x) ↦ η(t, x)`. -/
  eta_cont : Continuous (Function.uncurry η)
  /-- Joint continuity of the Lagrangian velocity `(t, x) ↦ v(t, x)`. -/
  v_cont : Continuous (Function.uncurry v)
  /-- Strictly positive, jointly continuous spatial derivative `∂_x η(t, x) > 0` for `t ≥ 0`. -/
  eta_deriv_x : ∃ ηx : ℝ → ℝ → ℝ, Continuous (Function.uncurry ηx) ∧
    (∀ t ≥ 0, ∀ x, 0 < ηx t x) ∧ ∀ t ≥ 0, ∀ x, HasDerivAt (η t) (ηx t x) x
  /-- Kinematic characteristic equation `∂_t η(t, x) = v(t, x)` for `t ≥ 0`. -/
  hasDerivAt_eta : ∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ η s x) (v t x) t
  /-- Lagrangian momentum equation `(2.2)_2` on `supp(ρ_0)` for `t ≥ 0`. -/
  hasDerivAt_v : ∀ t ≥ 0, ∀ x ∈ (densityMeasure ρ₀).support,
    HasDerivAt (fun s ↦ v s x)
      (-(∫ y, W' (η t x - η t y) ∂densityMeasure ρ₀) -
        ∫ y, φ |η t x - η t y| * (v t x - v t y) ∂densityMeasure ρ₀) t

/-- A global-in-time classical multi-dimensional Lagrangian solution `(η, v)` to `(2.2)` on
`[0, ∞) × ℝ^d` with initial probability density `ρ_0` (`μ_0 = densityMeasure ρ_0`). -/
structure IsLagrangianSolMultiD {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ → ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Initial density is nonnegative. -/
  rho0_nonneg : ∀ x, 0 ≤ ρ₀ x
  /-- Initial density is continuous. -/
  rho0_cont : Continuous ρ₀
  /-- Total initial mass is normalized to `1`. -/
  rho0_mass : ∫ x, ρ₀ x = 1
  /-- Flow starts at the identity: `η(0, x) = x`. -/
  eta_zero : ∀ x, η 0 x = x
  /-- The flow map `η(t, ·)` is injective for every `t ≥ 0`. -/
  eta_injective : ∀ t ≥ 0, Function.Injective (η t)
  /-- Joint continuity of `(t, x) ↦ η(t, x)`. -/
  eta_cont : Continuous (Function.uncurry η)
  /-- Joint continuity of `(t, x) ↦ v(t, x)`. -/
  v_cont : Continuous (Function.uncurry v)
  /-- Kinematic characteristic equation `∂_t η(t, x) = v(t, x)` for `t ≥ 0`. -/
  hasDerivAt_eta : ∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ η s x) (v t x) t
  /-- Lagrangian momentum equation `(2.2)_2` for all `x` with `ρ_0(x) > 0` and `t ≥ 0`. -/
  hasDerivAt_v : ∀ t ≥ 0, ∀ x, 0 < ρ₀ x →
    HasDerivAt (fun s ↦ v s x)
      (-(∫ y, gradient W (η t x - η t y) ∂densityMeasure ρ₀) -
        ∫ y, φ ‖η t x - η t y‖ • (v t x - v t y) ∂densityMeasure ρ₀) t
  /-- Locally uniform finite second moments in position and velocity on `[0, T]`. -/
  moment_bound : ∀ T ≥ 0, ∃ M : EuclideanSpace ℝ (Fin d) → ℝ,
    Integrable M (densityMeasure ρ₀) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ x, ‖η t x‖ ^ 2 + ‖v t x‖ ^ 2 ≤ M x
  /-- Locally uniform integrable domination of the weighted alignment flux on `[0, T]`. -/
  align_bound : ∀ T ≥ 0,
    ∃ G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ,
    Integrable G ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ x y,
      (1 + ‖η t x‖ + ‖v t x‖) * (φ ‖η t x - η t y‖ * ‖v t x - v t y‖) ≤ G (x, y)

/-- A global-in-time classical 1D Eulerian solution `(ρ, u)` to the Euler--alignment system
`(1.1)` on `[0, ∞) × ℝ` with unit initial mass and a global `C¹` characteristic flow. -/
structure IsClassicalEulerAlignment1D (W' φ : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) : Prop where
  /-- Density is nonnegative for all `t ≥ 0`. -/
  rho_nonneg : ∀ t ≥ 0, ∀ z, 0 ≤ ρ t z
  /-- Initial density has unit total mass. -/
  rho0_mass : ∫ z, ρ 0 z = 1
  /-- Density is jointly `C¹`. -/
  rho_contDiff : ContDiff ℝ 1 (Function.uncurry ρ)
  /-- Velocity field is jointly `C¹`. -/
  u_contDiff : ContDiff ℝ 1 (Function.uncurry u)
  /-- Continuity equation `(1.1)_1`: `∂_t ρ + ∂_z (ρ u) = 0`. -/
  continuity_eq : ∀ t ≥ 0, ∀ z,
    deriv (fun s ↦ ρ s z) t + deriv (fun y ↦ ρ t y * u t y) z = 0
  /-- Conservative momentum equation `(1.1)_2`:
  `∂_t (ρ u) + ∂_z (ρ u²) = -ρ (W' ⋆ ρ + A_φ[ρ, u])`. -/
  momentum_eq : ∀ t ≥ 0, ∀ z,
    deriv (fun s ↦ ρ s z * u s z) t + deriv (fun y ↦ ρ t y * u t y ^ 2) z =
      -ρ t z * (interactionForce1D W' (densityMeasure (ρ t)) z +
        alignmentForce1D φ (densityMeasure (ρ t)) (u t) z)
  /-- Existence of a global `C¹` forward characteristic flow `η` of `u` satisfying the kinematic
  ODE `∂_t η = u(t, η)` and variational ODE `∂_t (∂_x η) = (∂_z u(t, η)) ∂_x η`. -/
  exists_charFlow : ∃ η : ℝ → ℝ → ℝ,
    ContDiff ℝ 1 (Function.uncurry η) ∧
    (∀ x, η 0 x = x) ∧
    (∀ t ≥ 0, Function.Surjective (η t)) ∧
    (∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ η s x) (u t (η t x)) t) ∧
    (∀ t ≥ 0, ∀ x,
      HasDerivAt (fun s ↦ deriv (η s) x) (deriv (u t) (η t x) * deriv (η t) x) t)

/-- A global-in-time classical multi-dimensional Eulerian solution `(ρ, u)` to the
Euler--alignment system `(1.1)` on `[0, ∞) × ℝ^d` with unit initial mass and a global `C¹`
characteristic flow. -/
structure IsClassicalEulerAlignmentMultiD {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℝ → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Density is nonnegative for all `t ≥ 0`. -/
  rho_nonneg : ∀ t ≥ 0, ∀ z, 0 ≤ ρ t z
  /-- Initial density has unit total mass. -/
  rho0_mass : ∫ z, ρ 0 z = 1
  /-- Density is jointly `C¹`. -/
  rho_contDiff : ContDiff ℝ 1 (Function.uncurry ρ)
  /-- Velocity field is jointly `C¹`. -/
  u_contDiff : ContDiff ℝ 1 (Function.uncurry u)
  /-- Continuity equation `(1.1)_1`: `∂_t ρ + div_z (ρ u) = 0`. -/
  continuity_eq : ∀ t ≥ 0, ∀ z,
    deriv (fun s ↦ ρ s z) t +
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fun y ↦ ρ t y • u t y) z).toLinearMap = 0
  /-- Conservative momentum equation `(1.1)_2`:
  `∂_t (ρ u) + div_z (ρ u ⊗ u) = -ρ (∇W ⋆ ρ + A_φ[ρ, u])`. -/
  momentum_eq : ∀ t ≥ 0, ∀ z,
    deriv (fun s ↦ ρ s z • u s z) t +
      fderiv ℝ (fun y ↦ ρ t y • u t y) z (u t z) +
      (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (u t) z).toLinearMap) •
        (ρ t z • u t z) =
      -(ρ t z) • (interactionForceMultiD W (densityMeasure (ρ t)) z +
        alignmentForceMultiD φ (densityMeasure (ρ t)) (u t) z)
  /-- Existence of a global `C¹` bijective characteristic flow `η` of `u` with variational ODE
  `∂_t (D_x η) = D_z u(t, η) ∘ D_x η` and locally uniform moment and alignment-flux bounds. -/
  exists_charFlow : ∃ η : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    ContDiff ℝ 1 (Function.uncurry η) ∧
    (∀ x, η 0 x = x) ∧
    (∀ t ≥ 0, Function.Bijective (η t)) ∧
    (∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ η s x) (u t (η t x)) t) ∧
    (∀ t ≥ 0, ∀ x,
      HasDerivAt (fun s ↦ fderiv ℝ (η s) x)
        ((fderiv ℝ (u t) (η t x)).comp (fderiv ℝ (η t) x)) t) ∧
    (∀ T ≥ 0, ∃ M : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable M (densityMeasure (ρ 0)) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x, ‖η t x‖ ^ 2 + ‖u t (η t x)‖ ^ 2 ≤ M x) ∧
    (∀ T ≥ 0,
      ∃ G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable G ((densityMeasure (ρ 0)).prod (densityMeasure (ρ 0))) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x y,
        (1 + ‖η t x‖ + ‖u t (η t x)‖) *
          (φ ‖η t x - η t y‖ * ‖u t (η t x) - u t (η t y)‖) ≤ G (x, y))

end Papers.arxiv_2510_14123

end
