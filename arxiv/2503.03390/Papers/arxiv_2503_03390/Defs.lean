module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang,
   R. Magdalena-Benedicto, "Infinity Branches and Asymptotic Analysis of Algebraic Space Curves:
   New Techniques and Applications", arXiv:2503.03390v1, https://arxiv.org/abs/2503.03390v1.
   Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import PaperLib.Topology.Algebra.PlaneInfinityBranch.Basic
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.Bornology.Basic

/-!
# Core Definitions for Infinity Branches and Asymptotes of Algebraic Space Curves

This module defines the fundamental mathematical objects of Sonia Pérez-Díaz, Li-Yong Shen,
Xin-Yu Wang, and R. Magdalena-Benedicto (*Infinity Branches and Asymptotic Analysis of Algebraic
Space Curves: New Techniques and Applications*, `arXiv:2503.03390`) on canonical `Mathlib` and
`TauCeti` carriers:

* Compatible fractional roots at infinity `invRoot` and convergent Puiseux series
  `IsConvergentAtZero` on `TauCeti.puiseuxField ℂ` via `PowerSeries.radius` and
  `PowerSeries.evalAt`.
* Minimal ramification index `ramificationIndex` and non-negative-exponent truncation
  `truncNonneg` of Puiseux series.
* Affine algebraic space curves (`spaceCurveLocus`, `spaceCurveEuclidean`,
  `IsAlgebraicSpaceCurve`), projective closure (`projectiveClosure`,
  `HasAllInfinityPointsStandard`), plane curves (`planeCurveLocus`), and valid `x₃`-projections
  with birational lift (`IsValidX3Projection`).
* Infinity branches of plane and space curves (`PlaneInfinityBranch`, `SpaceInfinityBranch`,
  `IsPlaneInfinityBranchOf`, `IsSpaceInfinityBranchOf`), branch convergence (`BranchesConverge`),
  approaching curves (`ApproachesAt`, `CurvesApproach`) with respect to the unitary metric on
  `EuclideanSpace ℂ (Fin 3)` and `Metric.infDist`.
* Geometric hyperplane curve degree (`curveDegree`), branch ramification index
  (`branchRamificationIndex`), branch degree (`branchDegree`), perfect curves (`IsPerfectCurve`),
  and generalized asymptotes (`IsGAsymptote`).

## Main declarations

* `invRoot`, `puiseuxCoeff`, `IsConvergentAtZero`, `evalAtInv`, `branchEval`,
  `ramificationIndex`, `truncNonneg`.
* `PlaneInfinityBranch`, `SpaceInfinityBranch`, `spaceInfinityPoint`, `planeInfinityPoint`.
* `spaceCurveLocus`, `spaceCurveEuclidean`, `planeCurveLocus`, `projectiveClosure`,
  `IsAlgebraicSpaceCurve`, `HasAllInfinityPointsStandard`, `IsValidX3Projection`.
* `IsSpaceInfinityBranchOf`, `IsPlaneInfinityBranchOf`, `BranchesConverge`, `ApproachesAt`,
  `CurvesApproach`, `IsAffineHyperplane`, `curveDegree`, `branchRamificationIndex`,
  `branchDegree`, `IsPerfectCurve`, `IsGAsymptote`.

## Source correspondence

From `SpacialCurves-Method.tex` (`arXiv:2503.03390`):
* Definition 1: `SpaceInfinityBranch`, `IsSpaceInfinityBranchOf`.
* Definition 2: `BranchesConverge`.
* Definition 3: `ApproachesAt`, `CurvesApproach`.
* Subsection 2.1: `IsValidX3Projection`.
* Definition 4: `IsPerfectCurve`.
* Definition 5: `IsGAsymptote`.
* Definition 6: `branchDegree`.
-/

public section

open Filter Topology Bornology
open scoped LaurentSeries LinearAlgebra.Projectivization

namespace Papers.arxiv_2503_03390

/-! ### Compatible Fractional Roots at Infinity (aliased to PaperLib `AlgebraicGeometry`) -/

/-- Canonical compatible `N`-th root of `z⁻¹`: `exp (log z⁻¹ / N)`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev invRoot (N : ℕ+) (z : ℂ) : ℂ :=
  AlgebraicGeometry.invRoot N z

theorem invRoot_def (N : ℕ+) (z : ℂ) :
    invRoot N z = Complex.exp (Complex.log z⁻¹ / (N : ℂ)) :=
  AlgebraicGeometry.invRoot_def N z

/-- `invRoot N z` is never zero. -/
theorem invRoot_ne_zero (N : ℕ+) (z : ℂ) : invRoot N z ≠ 0 :=
  AlgebraicGeometry.invRoot_ne_zero N z

/-- Raising `invRoot N z` to the `N`-th power recovers `z⁻¹` for every `z ≠ 0`. -/
theorem invRoot_pow (N : ℕ+) {z : ℂ} (hz : z ≠ 0) :
    invRoot N z ^ (N : ℕ) = z⁻¹ :=
  AlgebraicGeometry.invRoot_pow N hz

/-- Compatibility across ramification towers: `(invRoot (N * d) z) ^ d = invRoot N z`. -/
theorem invRoot_mul_pow (N d : ℕ+) (z : ℂ) :
    invRoot (N * d) z ^ (d : ℕ) = invRoot N z :=
  AlgebraicGeometry.invRoot_mul_pow N d z

/-- At level `1`, `invRoot 1 z = z⁻¹` for `z ≠ 0`. -/
theorem invRoot_one {z : ℂ} (hz : z ≠ 0) : invRoot 1 z = z⁻¹ :=
  AlgebraicGeometry.invRoot_one hz

/-- The modulus of `invRoot N z` satisfies `‖invRoot N z‖ ^ N = ‖z‖⁻¹` for `z ≠ 0`. -/
theorem norm_invRoot_pow (N : ℕ+) {z : ℂ} (hz : z ≠ 0) :
    ‖invRoot N z‖ ^ (N : ℕ) = ‖z‖⁻¹ :=
  AlgebraicGeometry.norm_invRoot_pow N hz

/-- Explicit real-power formula for the modulus of `invRoot N z`. -/
theorem norm_invRoot (N : ℕ+) {z : ℂ} (hz : z ≠ 0) :
    ‖invRoot N z‖ = ‖z‖⁻¹ ^ ((N : ℝ)⁻¹) :=
  AlgebraicGeometry.norm_invRoot N hz

/-- On positive real numbers `x > 0`, `invRoot N x` is the positive real root `(x⁻¹) ^ (1 / N)`. -/
theorem invRoot_ofReal_pos (N : ℕ+) {x : ℝ} (hx : 0 < x) :
    invRoot N (x : ℂ) = (((x⁻¹) ^ ((N : ℝ)⁻¹) : ℝ) : ℂ) :=
  AlgebraicGeometry.invRoot_ofReal_pos N hx

/-! ### Puiseux Series Coefficients, Ramification Index, Convergence, and Truncation -/

/-- The `q`-th coefficient of a formal Puiseux series `φ ∈ TauCeti.puiseuxField ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev puiseuxCoeff (φ : TauCeti.puiseuxField ℂ) (q : ℚ) : ℂ :=
  AlgebraicGeometry.puiseuxCoeff φ q

theorem puiseuxCoeff_def (φ : TauCeti.puiseuxField ℂ) (q : ℚ) :
    puiseuxCoeff φ q = (φ : HahnSeries ℚ ℂ).coeff q :=
  AlgebraicGeometry.puiseuxCoeff_def φ q

/-- Two Puiseux series are equal iff all their rational coefficients agree. -/
theorem puiseuxField_ext {φ ψ : TauCeti.puiseuxField ℂ}
    (h : ∀ q : ℚ, puiseuxCoeff φ q = puiseuxCoeff ψ q) : φ = ψ :=
  AlgebraicGeometry.puiseuxField_ext h

theorem puiseuxCoeff_zero (q : ℚ) : puiseuxCoeff 0 q = 0 :=
  AlgebraicGeometry.puiseuxCoeff_zero q

theorem puiseuxCoeff_add (φ ψ : TauCeti.puiseuxField ℂ) (q : ℚ) :
    puiseuxCoeff (φ + ψ) q = puiseuxCoeff φ q + puiseuxCoeff ψ q :=
  AlgebraicGeometry.puiseuxCoeff_add φ ψ q

theorem puiseuxCoeff_sub (φ ψ : TauCeti.puiseuxField ℂ) (q : ℚ) :
    puiseuxCoeff (φ - ψ) q = puiseuxCoeff φ q - puiseuxCoeff ψ q :=
  AlgebraicGeometry.puiseuxCoeff_sub φ ψ q

theorem puiseuxCoeff_neg (φ : TauCeti.puiseuxField ℂ) (q : ℚ) :
    puiseuxCoeff (-φ) q = -puiseuxCoeff φ q :=
  AlgebraicGeometry.puiseuxCoeff_neg φ q

theorem puiseuxCoeff_single (q r : ℚ) (a : ℂ) :
    puiseuxCoeff (TauCeti.puiseuxField.single ℂ q a) r = if r = q then a else 0 :=
  AlgebraicGeometry.puiseuxCoeff_single q r a

theorem puiseuxCoeff_algebraMap (c : ℂ) (q : ℚ) :
    puiseuxCoeff (algebraMap ℂ (TauCeti.puiseuxField ℂ) c) q = if q = 0 then c else 0 :=
  AlgebraicGeometry.puiseuxCoeff_algebraMap c q

theorem puiseuxCoeff_levelEmbedding_intCast_div (N : ℕ+) (f : LaurentSeries ℂ) (k : ℤ) :
    puiseuxCoeff (TauCeti.puiseuxField.levelEmbedding ℂ N f) ((k : ℚ) / N) = f.coeff k :=
  AlgebraicGeometry.puiseuxCoeff_levelEmbedding_intCast_div N f k

theorem puiseuxCoeff_levelEmbedding_of_not_dvd (N : ℕ+) (f : LaurentSeries ℂ) {q : ℚ}
    (hq : ¬ q.den ∣ N) :
    puiseuxCoeff (TauCeti.puiseuxField.levelEmbedding ℂ N f) q = 0 :=
  AlgebraicGeometry.puiseuxCoeff_levelEmbedding_of_not_dvd N f hq

/-- Minimal ramification index `ν(φ) : ℕ+` of a Puiseux series `φ`: the least positive integer `N`
such that `φ` lies in the level-`N` embedding of `ℂ⸨X⸩`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev ramificationIndex (φ : TauCeti.puiseuxField ℂ) : ℕ+ :=
  AlgebraicGeometry.ramificationIndex φ

/-- Every Puiseux series lies in the level given by its `ramificationIndex`. -/
theorem mem_range_levelEmbedding_ramificationIndex (φ : TauCeti.puiseuxField ℂ) :
    φ ∈ (TauCeti.puiseuxField.levelEmbedding ℂ (ramificationIndex φ)).range :=
  AlgebraicGeometry.mem_range_levelEmbedding_ramificationIndex φ

/-- `φ` lies in level `N` if and only if `ramificationIndex φ ∣ N`. -/
theorem mem_range_levelEmbedding_iff_ramificationIndex_dvd {φ : TauCeti.puiseuxField ℂ}
    {N : ℕ+} :
    φ ∈ (TauCeti.puiseuxField.levelEmbedding ℂ N).range ↔ ramificationIndex φ ∣ N :=
  AlgebraicGeometry.mem_range_levelEmbedding_iff_ramificationIndex_dvd

/-- If `q` has nonzero coefficient in `φ`, then `q.den ∣ ramificationIndex φ`. -/
theorem den_dvd_ramificationIndex {φ : TauCeti.puiseuxField ℂ} {q : ℚ}
    (hq : puiseuxCoeff φ q ≠ 0) : q.den ∣ (ramificationIndex φ : ℕ) :=
  AlgebraicGeometry.den_dvd_ramificationIndex hq

/-- Truncation of a Puiseux series `φ(t)` to exponents `q ≤ 1`, corresponding to keeping only the
non-negative-exponent terms of `r(z) = z * φ(z⁻¹)`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev truncNonneg (φ : TauCeti.puiseuxField ℂ) : TauCeti.puiseuxField ℂ :=
  AlgebraicGeometry.truncNonneg φ

theorem puiseuxCoeff_truncNonneg (φ : TauCeti.puiseuxField ℂ) (q : ℚ) :
    puiseuxCoeff (truncNonneg φ) q = if q ≤ 1 then puiseuxCoeff φ q else 0 :=
  AlgebraicGeometry.puiseuxCoeff_truncNonneg φ q

theorem ramificationIndex_truncNonneg_dvd (φ : TauCeti.puiseuxField ℂ) :
    ramificationIndex (truncNonneg φ) ∣ ramificationIndex φ :=
  AlgebraicGeometry.ramificationIndex_truncNonneg_dvd φ

/-- A formal Puiseux series `φ ∈ TauCeti.puiseuxField ℂ` is **convergent at `0`** (with no
negative exponents) if it is the level-`N` embedding of a power series `g ∈ ℂ⟦X⟧` with strictly
positive radius of convergence `0 < g.radius`. -/
@[nolint defsWithUnderscore]
abbrev IsConvergentAtZero (φ : TauCeti.puiseuxField ℂ) : Prop :=
  AlgebraicGeometry.IsConvergentAtZero φ

theorem isConvergentAtZero_iff (φ : TauCeti.puiseuxField ℂ) :
    IsConvergentAtZero φ ↔
      ∃ (N : ℕ+) (g : PowerSeries ℂ), 0 < PowerSeries.radius g ∧
        TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g) = φ :=
  AlgebraicGeometry.isConvergentAtZero_iff φ

/-- Every negative-exponent coefficient of a series satisfying `IsConvergentAtZero` vanishes. -/
theorem puiseuxCoeff_eq_zero_of_lt_zero {φ : TauCeti.puiseuxField ℂ}
    (hφ : IsConvergentAtZero φ) {q : ℚ} (hq : q < 0) :
    puiseuxCoeff φ q = 0 :=
  AlgebraicGeometry.puiseuxCoeff_eq_zero_of_lt_zero hφ hq

/-- Evaluation of a convergent Puiseux series `φ` at `z⁻¹`, using the compatible root
`invRoot N z` and `PowerSeries.evalAt`. Returns `0` if `φ` is not `IsConvergentAtZero`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev evalAtInv (φ : TauCeti.puiseuxField ℂ) (z : ℂ) : ℂ :=
  AlgebraicGeometry.evalAtInv φ z

/-- `evalAtInv` is independent of the choice of ramification level `N` and representing power
series `g`: for any `N` and `g` representing a convergent `φ`,
`evalAtInv φ z = PowerSeries.evalAt g (invRoot N z)`. -/
theorem evalAtInv_eq_evalAt {φ : TauCeti.puiseuxField ℂ} (hφ : IsConvergentAtZero φ)
    {N : ℕ+} {g : PowerSeries ℂ}
    (hg : TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g) = φ) (z : ℂ) :
    evalAtInv φ z = PowerSeries.evalAt g (invRoot N z) :=
  AlgebraicGeometry.evalAtInv_eq_evalAt hφ hg z

theorem evalAtInv_of_not_convergent {φ : TauCeti.puiseuxField ℂ} (h : ¬ IsConvergentAtZero φ)
    (z : ℂ) : evalAtInv φ z = 0 :=
  AlgebraicGeometry.evalAtInv_of_not_convergent h z

/-- The Puiseux branch coordinate function `r(z) = z * φ(z⁻¹)` of equation (2.1). -/
@[nolint defsWithUnderscore]
noncomputable abbrev branchEval (φ : TauCeti.puiseuxField ℂ) (z : ℂ) : ℂ :=
  AlgebraicGeometry.branchEval φ z

theorem branchEval_def (φ : TauCeti.puiseuxField ℂ) (z : ℂ) :
    branchEval φ z = z * evalAtInv φ z :=
  AlgebraicGeometry.branchEval_def φ z

/-! ### Plane and Space Infinity Branches -/

/-- A planar Puiseux branch `r₂(z) = z * φ₂(z⁻¹)` with `φ₂` convergent at `0`. -/
@[nolint defsWithUnderscore]
abbrev PlaneInfinityBranch := AlgebraicGeometry.PlaneInfinityBranch

/-- A spatial Puiseux infinity branch `(z, r₂(z), r₃(z))` with `r_k(z) = z * φ_k(z⁻¹)` and
`φ₂, φ₃` convergent at `0` (Definition 1). -/
@[nolint defsWithUnderscore]
abbrev SpaceInfinityBranch := AlgebraicGeometry.SpaceInfinityBranch

theorem SpaceInfinityBranch.ext {x y : SpaceInfinityBranch}
    (hφ₂ : x.φ₂ = y.φ₂) (hφ₃ : x.φ₃ = y.φ₃) : x = y :=
  AlgebraicGeometry.SpaceInfinityBranch.ext hφ₂ hφ₃

/-- Project a spatial infinity branch `(φ₂, φ₃)` to the `x₁x₂`-plane branch `φ₂`. -/
@[nolint defsWithUnderscore]
abbrev SpaceInfinityBranch.toPlane (B : SpaceInfinityBranch) : PlaneInfinityBranch :=
  AlgebraicGeometry.SpaceInfinityBranch.toPlane B

theorem SpaceInfinityBranch.toPlane_φ₂ (B : SpaceInfinityBranch) : B.toPlane.φ₂ = B.φ₂ :=
  AlgebraicGeometry.SpaceInfinityBranch.toPlane_φ₂ B

/-- Coordinate tuple `(z, r₂(z)) ∈ ℂ²` of a plane infinity branch at parameter `z`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev planeBranchCoords (Bp : PlaneInfinityBranch) (z : ℂ) : Fin 2 → ℂ :=
  AlgebraicGeometry.planeBranchCoords Bp z

theorem planeBranchCoords_def (Bp : PlaneInfinityBranch) (z : ℂ) :
    planeBranchCoords Bp z = ![z, branchEval Bp.φ₂ z] :=
  AlgebraicGeometry.planeBranchCoords_def Bp z

theorem planeBranchCoords_zero (Bp : PlaneInfinityBranch) (z : ℂ) :
    planeBranchCoords Bp z 0 = z :=
  AlgebraicGeometry.planeBranchCoords_zero Bp z

theorem planeBranchCoords_one (Bp : PlaneInfinityBranch) (z : ℂ) :
    planeBranchCoords Bp z 1 = branchEval Bp.φ₂ z :=
  AlgebraicGeometry.planeBranchCoords_one Bp z

/-- Coordinate tuple `(z, r₂(z), r₃(z)) ∈ ℂ³` of a space infinity branch at parameter `z`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev spaceBranchCoords (B : SpaceInfinityBranch) (z : ℂ) : Fin 3 → ℂ :=
  AlgebraicGeometry.spaceBranchCoords B z

theorem spaceBranchCoords_def (B : SpaceInfinityBranch) (z : ℂ) :
    spaceBranchCoords B z = ![z, branchEval B.φ₂ z, branchEval B.φ₃ z] :=
  AlgebraicGeometry.spaceBranchCoords_def B z

theorem spaceBranchCoords_zero (B : SpaceInfinityBranch) (z : ℂ) :
    spaceBranchCoords B z 0 = z :=
  AlgebraicGeometry.spaceBranchCoords_zero B z

theorem spaceBranchCoords_one (B : SpaceInfinityBranch) (z : ℂ) :
    spaceBranchCoords B z 1 = branchEval B.φ₂ z :=
  AlgebraicGeometry.spaceBranchCoords_one B z

theorem spaceBranchCoords_two (B : SpaceInfinityBranch) (z : ℂ) :
    spaceBranchCoords B z 2 = branchEval B.φ₃ z :=
  AlgebraicGeometry.spaceBranchCoords_two B z

/-- Point `(z, r₂(z), r₃(z))` in unitary `EuclideanSpace ℂ (Fin 3)` along `B`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev branchPoint (B : SpaceInfinityBranch) (z : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  AlgebraicGeometry.branchPoint B z

theorem branchPoint_def (B : SpaceInfinityBranch) (z : ℂ) :
    branchPoint B z = WithLp.toLp 2 (spaceBranchCoords B z) :=
  AlgebraicGeometry.branchPoint_def B z

theorem branchPoint_apply (B : SpaceInfinityBranch) (z : ℂ) (i : Fin 3) :
    branchPoint B z i = spaceBranchCoords B z i :=
  AlgebraicGeometry.branchPoint_apply B z i

/-- Tail point `(r₂(z), r₃(z))` in unitary `EuclideanSpace ℂ (Fin 2)` along `B`
(used in Definition 2). -/
@[nolint defsWithUnderscore]
noncomputable abbrev branchTail (B : SpaceInfinityBranch) (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  AlgebraicGeometry.branchTail B z

theorem branchTail_def (B : SpaceInfinityBranch) (z : ℂ) :
    branchTail B z = WithLp.toLp 2 ![branchEval B.φ₂ z, branchEval B.φ₃ z] :=
  AlgebraicGeometry.branchTail_def B z

theorem branchTail_zero (B : SpaceInfinityBranch) (z : ℂ) :
    branchTail B z 0 = branchEval B.φ₂ z :=
  AlgebraicGeometry.branchTail_zero B z

theorem branchTail_one (B : SpaceInfinityBranch) (z : ℂ) :
    branchTail B z 1 = branchEval B.φ₃ z :=
  AlgebraicGeometry.branchTail_one B z

/-- The point at infinity `P = (1 : m₂ : m₃ : 0) ∈ ℙ³(ℂ)` associated with a space infinity branch,
where `m_k = φ_k(0)`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev spaceInfinityPoint (B : SpaceInfinityBranch) : ℙ ℂ (Fin 4 → ℂ) :=
  AlgebraicGeometry.spaceInfinityPoint B

theorem spaceInfinityPoint_def (B : SpaceInfinityBranch) :
    spaceInfinityPoint B =
      Projectivization.mk ℂ ![1, puiseuxCoeff B.φ₂ 0, puiseuxCoeff B.φ₃ 0, 0]
        (by intro h; have := congrFun h 0; simp at this) :=
  AlgebraicGeometry.spaceInfinityPoint_def B

/-- The point at infinity `P = (1 : m₂ : 0) ∈ ℙ²(ℂ)` associated with a plane infinity branch. -/
@[nolint defsWithUnderscore]
noncomputable abbrev planeInfinityPoint (Bp : PlaneInfinityBranch) : ℙ ℂ (Fin 3 → ℂ) :=
  AlgebraicGeometry.planeInfinityPoint Bp

theorem planeInfinityPoint_def (Bp : PlaneInfinityBranch) :
    planeInfinityPoint Bp =
      Projectivization.mk ℂ ![1, puiseuxCoeff Bp.φ₂ 0, 0]
        (by intro h; have := congrFun h 0; simp at this) :=
  AlgebraicGeometry.planeInfinityPoint_def Bp

/-- Minimal common ramification index `ν(B) = lcm(N₂, N₃)` of a space infinity branch `B`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev branchRamificationIndex (B : SpaceInfinityBranch) : ℕ+ :=
  AlgebraicGeometry.branchRamificationIndex B

theorem branchRamificationIndex_def (B : SpaceInfinityBranch) :
    (branchRamificationIndex B : ℕ) =
      Nat.lcm (ramificationIndex B.φ₂) (ramificationIndex B.φ₃) :=
  AlgebraicGeometry.branchRamificationIndex_def B

/-- Degree of a space infinity branch `deg(B) = lcm(n₂, n₃)` where `n_k` is the minimal common
denominator of the non-negative-exponent terms of `r_k(z)` (Definition 6). -/
@[nolint defsWithUnderscore]
noncomputable abbrev branchDegree (B : SpaceInfinityBranch) : ℕ+ :=
  AlgebraicGeometry.branchDegree B

theorem branchDegree_def (B : SpaceInfinityBranch) :
    (branchDegree B : ℕ) =
      Nat.lcm (ramificationIndex (truncNonneg B.φ₂))
        (ramificationIndex (truncNonneg B.φ₃)) :=
  AlgebraicGeometry.branchDegree_def B

/-- Degree of a plane infinity branch `deg(B_p) = n₂`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev planeBranchDegree (Bp : PlaneInfinityBranch) : ℕ+ :=
  AlgebraicGeometry.planeBranchDegree Bp

theorem planeBranchDegree_def (Bp : PlaneInfinityBranch) :
    planeBranchDegree Bp = ramificationIndex (truncNonneg Bp.φ₂) :=
  AlgebraicGeometry.planeBranchDegree_def Bp

/-- `deg(B) ∣ ν(B)`. -/
theorem branchDegree_dvd_ramificationIndex (B : SpaceInfinityBranch) :
    branchDegree B ∣ branchRamificationIndex B :=
  AlgebraicGeometry.branchDegree_dvd_ramificationIndex B

/-- `deg(B) ≤ ν(B)`. -/
theorem branchDegree_le_ramificationIndex (B : SpaceInfinityBranch) :
    (branchDegree B : ℕ) ≤ (branchRamificationIndex B : ℕ) :=
  AlgebraicGeometry.branchDegree_le_ramificationIndex B

/-! ### Algebraic Space Curves, Plane Curves, Projective Closure, and Projections -/

/-- Affine zero locus in `ℂ³` of an ideal `I ⊆ ℂ[x₁, x₂, x₃]`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev spaceCurveLocus (I : Ideal (MvPolynomial (Fin 3) ℂ)) : Set (Fin 3 → ℂ) :=
  AlgebraicGeometry.spaceCurveLocus I

theorem mem_spaceCurveLocus {I : Ideal (MvPolynomial (Fin 3) ℂ)} {x : Fin 3 → ℂ} :
    x ∈ spaceCurveLocus I ↔ ∀ p ∈ I, MvPolynomial.eval x p = 0 :=
  AlgebraicGeometry.mem_spaceCurveLocus

/-- Affine zero locus in unitary `EuclideanSpace ℂ (Fin 3)`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev spaceCurveEuclidean (I : Ideal (MvPolynomial (Fin 3) ℂ)) :
    Set (EuclideanSpace ℂ (Fin 3)) :=
  AlgebraicGeometry.spaceCurveEuclidean I

theorem mem_spaceCurveEuclidean {I : Ideal (MvPolynomial (Fin 3) ℂ)}
    {x : EuclideanSpace ℂ (Fin 3)} :
    x ∈ spaceCurveEuclidean I ↔ (fun i ↦ x i) ∈ spaceCurveLocus I :=
  AlgebraicGeometry.mem_spaceCurveEuclidean

/-- Affine zero locus in `ℂ²` of a bivariate polynomial `f ∈ ℂ[x₁, x₂]`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev planeCurveLocus (f : MvPolynomial (Fin 2) ℂ) : Set (Fin 2 → ℂ) :=
  AlgebraicGeometry.planeCurveLocus f

theorem mem_planeCurveLocus {f : MvPolynomial (Fin 2) ℂ} {x : Fin 2 → ℂ} :
    x ∈ planeCurveLocus f ↔ MvPolynomial.eval x f = 0 :=
  AlgebraicGeometry.mem_planeCurveLocus

/-- Projective closure `C* ⊆ ℙ³(ℂ)` of `V(I)` via homogenization in the fourth coordinate `x₄`
(index `3 : Fin 4`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev projectiveClosure (I : Ideal (MvPolynomial (Fin 3) ℂ)) :
    Set (ℙ ℂ (Fin 4 → ℂ)) :=
  AlgebraicGeometry.projectiveClosure I

theorem mem_projectiveClosure_iff {I : Ideal (MvPolynomial (Fin 3) ℂ)}
    {L : ℙ ℂ (Fin 4 → ℂ)} :
    L ∈ projectiveClosure I ↔
      ∀ (d : ℕ) (p : MvPolynomial (Fin 4) ℂ),
        p.IsHomogeneous d → TauCeti.dehomogenize 3 p ∈ I →
          ∀ v ∈ L.submodule, MvPolynomial.eval v p = 0 :=
  AlgebraicGeometry.mem_projectiveClosure_iff

/-- Standing assumption (L279, L653, L783): every point at infinity (`x₄ = 0`) of the projective
closure `C*` has the form `(1 : m₂ : m₃ : 0)`, i.e., `x₁ ≠ 0`. -/
@[nolint defsWithUnderscore]
def HasAllInfinityPointsStandard (I : Ideal (MvPolynomial (Fin 3) ℂ)) : Prop :=
  ∀ L ∈ projectiveClosure I, ∀ v ∈ L.submodule, v ≠ 0 → v 3 = 0 → v 0 ≠ 0

theorem hasAllInfinityPointsStandard_iff (I : Ideal (MvPolynomial (Fin 3) ℂ)) :
    HasAllInfinityPointsStandard I ↔
      ∀ L ∈ projectiveClosure I, ∀ v ∈ L.submodule, v ≠ 0 → v 3 = 0 → v 0 ≠ 0 := by
  rw [HasAllInfinityPointsStandard]

/-- An ideal `I ⊆ ℂ[x₁, x₂, x₃]` defines an **algebraic space curve** over `ℂ` (with non-vertical
1-dimensional locus) when its affine zero locus is infinite, contains no vertical hyperplane
`x₁ = c`, and `I` contains nonzero elimination polynomials in `(x₁, x₂)` (of positive degree in
`x₂`) and in `(x₁, x₃)` (of positive degree in `x₃`). -/
@[nolint defsWithUnderscore]
def IsAlgebraicSpaceCurve (I : Ideal (MvPolynomial (Fin 3) ℂ)) : Prop :=
  (spaceCurveLocus I).Infinite ∧
    (∀ c : ℂ, ¬ ({x : Fin 3 → ℂ | x 0 = c} ⊆ spaceCurveLocus I)) ∧
    (∃ p₁ : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.rename ![0, 1] p₁ ∈ I ∧ 0 < MvPolynomial.degreeOf 1 p₁) ∧
    (∃ p₂ : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.rename ![0, 2] p₂ ∈ I ∧ 0 < MvPolynomial.degreeOf 1 p₂)

theorem isAlgebraicSpaceCurve_iff (I : Ideal (MvPolynomial (Fin 3) ℂ)) :
    IsAlgebraicSpaceCurve I ↔
      (spaceCurveLocus I).Infinite ∧
        (∀ c : ℂ, ¬ ({x : Fin 3 → ℂ | x 0 = c} ⊆ spaceCurveLocus I)) ∧
        (∃ p₁ : MvPolynomial (Fin 2) ℂ,
          MvPolynomial.rename ![0, 1] p₁ ∈ I ∧ 0 < MvPolynomial.degreeOf 1 p₁) ∧
        (∃ p₂ : MvPolynomial (Fin 2) ℂ,
          MvPolynomial.rename ![0, 2] p₂ ∈ I ∧ 0 < MvPolynomial.degreeOf 1 p₂) := by
  rw [IsAlgebraicSpaceCurve]

/-- Valid `x₃`-axis projection of a space curve `V(I)` onto the plane curve `V(f^p)` with
birational lift `h(x₁, x₂) = h₁(x₁, x₂) / h₂(x₁, x₂)` (Subsection 2.1):
1. Every point `(x₁, x₂, x₃) ∈ V(I)` projects to `(x₁, x₂) ∈ V(f^p)` and satisfies
   `h₂(x₁, x₂) * x₃ - h₁(x₁, x₂) = 0`.
2. Conversely, wherever `h₂(x₁, x₂) ≠ 0`, every point with `(x₁, x₂) ∈ V(f^p)` and
   `h₂(x₁, x₂) * x₃ - h₁(x₁, x₂) = 0` belongs to `V(I)`. -/
@[nolint defsWithUnderscore]
def IsValidX3Projection (I : Ideal (MvPolynomial (Fin 3) ℂ))
    (fp h₁ h₂ : MvPolynomial (Fin 2) ℂ) : Prop :=
  (∀ x ∈ spaceCurveLocus I,
      ![x 0, x 1] ∈ planeCurveLocus fp ∧
        MvPolynomial.eval ![x 0, x 1] h₂ * x 2 - MvPolynomial.eval ![x 0, x 1] h₁ = 0) ∧
    (∀ x : Fin 3 → ℂ,
      ![x 0, x 1] ∈ planeCurveLocus fp →
      MvPolynomial.eval ![x 0, x 1] h₂ ≠ 0 →
      MvPolynomial.eval ![x 0, x 1] h₂ * x 2 - MvPolynomial.eval ![x 0, x 1] h₁ = 0 →
      x ∈ spaceCurveLocus I)

theorem isValidX3Projection_iff (I : Ideal (MvPolynomial (Fin 3) ℂ))
    (fp h₁ h₂ : MvPolynomial (Fin 2) ℂ) :
    IsValidX3Projection I fp h₁ h₂ ↔
      (∀ x ∈ spaceCurveLocus I,
          ![x 0, x 1] ∈ planeCurveLocus fp ∧
            MvPolynomial.eval ![x 0, x 1] h₂ * x 2 - MvPolynomial.eval ![x 0, x 1] h₁ = 0) ∧
        (∀ x : Fin 3 → ℂ,
          ![x 0, x 1] ∈ planeCurveLocus fp →
          MvPolynomial.eval ![x 0, x 1] h₂ ≠ 0 →
          MvPolynomial.eval ![x 0, x 1] h₂ * x 2 - MvPolynomial.eval ![x 0, x 1] h₁ = 0 →
          x ∈ spaceCurveLocus I) := by
  rw [IsValidX3Projection]

/-! ### Branch Membership, Convergence, Approaching Curves, Degree, and g-Asymptotes -/

/-- `B` is an infinity branch of the space curve `V(I)` if there exists `M > 0` such that
`(z, r₂(z), r₃(z)) ∈ V(I)` for all `z ∈ ℂ` with `‖z‖ > M` (Definition 1). -/
@[nolint defsWithUnderscore]
abbrev IsSpaceInfinityBranchOf (I : Ideal (MvPolynomial (Fin 3) ℂ))
    (B : SpaceInfinityBranch) : Prop :=
  AlgebraicGeometry.IsSpaceInfinityBranchOf I B

theorem isSpaceInfinityBranchOf_iff (I : Ideal (MvPolynomial (Fin 3) ℂ))
    (B : SpaceInfinityBranch) :
    IsSpaceInfinityBranchOf I B ↔
      ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → spaceBranchCoords B z ∈ spaceCurveLocus I :=
  AlgebraicGeometry.isSpaceInfinityBranchOf_iff I B

/-- `Bp` is an infinity branch of the plane curve `V(f)` if there exists `M > 0` such that
`(z, r₂(z)) ∈ V(f)` for all `z ∈ ℂ` with `‖z‖ > M`. -/
@[nolint defsWithUnderscore]
abbrev IsPlaneInfinityBranchOf (f : MvPolynomial (Fin 2) ℂ) (Bp : PlaneInfinityBranch) : Prop :=
  AlgebraicGeometry.IsPlaneInfinityBranchOf f Bp

theorem isPlaneInfinityBranchOf_iff (f : MvPolynomial (Fin 2) ℂ) (Bp : PlaneInfinityBranch) :
    IsPlaneInfinityBranchOf f Bp ↔
      ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → planeBranchCoords Bp z ∈ planeCurveLocus f :=
  AlgebraicGeometry.isPlaneInfinityBranchOf_iff f Bp

/-- Two space infinity branches `B₁` and `B₂` **converge** if the unitary distance between
`(r₂(z), r₃(z))` and `(r̄₂(z), r̄₃(z))` tends to `0` as `‖z‖ → ∞`
(Definition 2). -/
@[nolint defsWithUnderscore]
abbrev BranchesConverge (B₁ B₂ : SpaceInfinityBranch) : Prop :=
  AlgebraicGeometry.BranchesConverge B₁ B₂

theorem branchesConverge_iff (B₁ B₂ : SpaceInfinityBranch) :
    BranchesConverge B₁ B₂ ↔
      Tendsto (fun z : ℂ ↦ dist (branchTail B₁ z) (branchTail B₂ z)) (cobounded ℂ) (𝓝 0) :=
  AlgebraicGeometry.branchesConverge_iff B₁ B₂

/-- The curve `V(J)` **approaches** the branch `B` if `V(J)` is nonempty and
`Metric.infDist (z, r₂(z), r₃(z)) V(J) → 0` as `‖z‖ → ∞` (Definition 3).
Nonemptiness guards against the totalized default `Metric.infDist x ∅ = 0`. -/
@[nolint defsWithUnderscore]
abbrev ApproachesAt (J : Ideal (MvPolynomial (Fin 3) ℂ)) (B : SpaceInfinityBranch) : Prop :=
  AlgebraicGeometry.ApproachesAt J B

theorem approachesAt_iff (J : Ideal (MvPolynomial (Fin 3) ℂ)) (B : SpaceInfinityBranch) :
    ApproachesAt J B ↔
      (spaceCurveLocus J).Nonempty ∧
        Tendsto (fun z : ℂ ↦ Metric.infDist (branchPoint B z) (spaceCurveEuclidean J))
          (cobounded ℂ) (𝓝 0) :=
  AlgebraicGeometry.approachesAt_iff J B

/-- Two space curves `V(I)` and `V(J)` **approach each other** if `V(J)` approaches `V(I)` at
some infinity branch `B` of `V(I)`. -/
@[nolint defsWithUnderscore]
abbrev CurvesApproach (I J : Ideal (MvPolynomial (Fin 3) ℂ)) : Prop :=
  AlgebraicGeometry.CurvesApproach I J

theorem curvesApproach_iff (I J : Ideal (MvPolynomial (Fin 3) ℂ)) :
    CurvesApproach I J ↔
      ∃ B : SpaceInfinityBranch, IsSpaceInfinityBranchOf I B ∧ ApproachesAt J B :=
  AlgebraicGeometry.curvesApproach_iff I J

/-- An affine hyperplane `{x ∈ ℂ³ | ∑ aᵢ xᵢ = b}` with `a ≠ 0`. -/
@[nolint defsWithUnderscore]
abbrev IsAffineHyperplane (H : Set (Fin 3 → ℂ)) : Prop :=
  AlgebraicGeometry.IsAffineHyperplane H

theorem isAffineHyperplane_iff (H : Set (Fin 3 → ℂ)) :
    IsAffineHyperplane H ↔
      ∃ (a : Fin 3 → ℂ) (b : ℂ), a ≠ 0 ∧
        H = {x : Fin 3 → ℂ | ∑ i : Fin 3, a i * x i = b} :=
  AlgebraicGeometry.isAffineHyperplane_iff H

/-- The coordinate hyperplane `{x ∈ ℂ³ | x₀ = z}` is an affine hyperplane. -/
theorem isAffineHyperplane_coordZero (z : ℂ) :
    IsAffineHyperplane {x : Fin 3 → ℂ | x 0 = z} :=
  AlgebraicGeometry.isAffineHyperplane_coordZero z

/-- Geometric hyperplane degree of a subset `S ⊆ ℂ³` in `ℕ∞`: the supremum of `(S ∩ H).encard`
over all affine hyperplanes `H ⊆ ℂ³` meeting `S` in finitely many points. -/
@[nolint defsWithUnderscore]
noncomputable abbrev curveDegree (S : Set (Fin 3 → ℂ)) : ℕ∞ :=
  AlgebraicGeometry.curveDegree S

theorem curveDegree_def (S : Set (Fin 3 → ℂ)) :
    curveDegree S =
      ⨆ (H : Set (Fin 3 → ℂ)) (_ : IsAffineHyperplane H) (_ : (S ∩ H).Finite),
        (S ∩ H).encard :=
  AlgebraicGeometry.curveDegree_def S

theorem le_curveDegree_of_inter_finite {S H : Set (Fin 3 → ℂ)}
    (hH : IsAffineHyperplane H) (hfin : (S ∩ H).Finite) :
    (S ∩ H).encard ≤ curveDegree S :=
  AlgebraicGeometry.le_curveDegree_of_inter_finite hH hfin

theorem curveDegree_le_of_forall {S : Set (Fin 3 → ℂ)} {d : ℕ∞}
    (h : ∀ H, IsAffineHyperplane H → (S ∩ H).Finite → (S ∩ H).encard ≤ d) :
    curveDegree S ≤ d :=
  AlgebraicGeometry.curveDegree_le_of_forall h

/-- A space curve `V(I)` is a **perfect curve** if it cannot be approached by any algebraic space
curve of strictly smaller degree (Definition 4). -/
@[nolint defsWithUnderscore]
def IsPerfectCurve (I : Ideal (MvPolynomial (Fin 3) ℂ)) : Prop :=
  IsAlgebraicSpaceCurve I ∧
    ∀ J : Ideal (MvPolynomial (Fin 3) ℂ),
      IsAlgebraicSpaceCurve J → CurvesApproach I J →
        curveDegree (spaceCurveLocus I) ≤ curveDegree (spaceCurveLocus J)

theorem isPerfectCurve_iff (I : Ideal (MvPolynomial (Fin 3) ℂ)) :
    IsPerfectCurve I ↔
      IsAlgebraicSpaceCurve I ∧
        ∀ J : Ideal (MvPolynomial (Fin 3) ℂ),
          IsAlgebraicSpaceCurve J → CurvesApproach I J →
            curveDegree (spaceCurveLocus I) ≤ curveDegree (spaceCurveLocus J) := by
  rw [IsPerfectCurve]

/-- A **g-asymptote** (generalized asymptote) of a curve `V(I)` at an infinity branch `B` is a
perfect curve `V(J)` that approaches `V(I)` at `B` (Definition 5). -/
@[nolint defsWithUnderscore]
def IsGAsymptote (I J : Ideal (MvPolynomial (Fin 3) ℂ)) (B : SpaceInfinityBranch) : Prop :=
  IsSpaceInfinityBranchOf I B ∧ IsPerfectCurve J ∧ ApproachesAt J B

theorem isGAsymptote_iff (I J : Ideal (MvPolynomial (Fin 3) ℂ)) (B : SpaceInfinityBranch) :
    IsGAsymptote I J B ↔
      IsSpaceInfinityBranchOf I B ∧ IsPerfectCurve J ∧ ApproachesAt J B := by
  rw [IsGAsymptote]

end Papers.arxiv_2503_03390
