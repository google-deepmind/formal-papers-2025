module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12631.GeodesicExp
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Finance.SimpleStrategy.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Manifold SDE, Continuity of `geoExp`, and Exponential Euler--Maruyama Scheme

This module formalizes the Stratonovich-to-Itô SDE on `zeroLocus h`, the standing Lipschitz,
boundedness, and tangency assumptions, continuity and Borel measurability of `geoExp`,
`normalProj`, and `tangentProj`, the Exponential Euler--Maruyama (`Exp-EM`) scheme
`expEMIterate` / `expEMPath`, and the continuous auxiliary interpolation `auxProcess` with its
stepwise pathwise decomposition under standard Lean axioms.

## Main declarations

* `stratToItoDrift`, `stratToItoTanDrift`, `stratToItoNormDrift`,
  `stratToItoNormDrift_eq_half_sum_secondFundamentalForm`: Stratonovich-to-Itô drift splitting and
  curvature identity.
* `HasCoeffLipschitz`, `HasCoeffBound`, `IsTangentCoeff`, `IsManifoldSDESolution`: standing
  assumptions and ambient Itô SDE solution predicate.
* `geoExpDomain`, `IsRegularZeroLocus.continuousOn_geoExp`, `IsRegularZeroLocus.measurable_geoExp`,
  `IsRegularZeroLocus.measurable_normalProj`, `IsRegularZeroLocus.measurable_tangentProj`:
  continuity and Borel measurability of the exponential map and orthogonal projections.
* `gridStep`, `gridPt`, `gridIndex`, `gridRightIndex`, `expEMEulerVec`, `expEMTanVec`, `expEMStep`,
  `expEMIterate`, `expEMPath`, `expEMPathAlg1`, `auxProcess`: time-grid Exponential
  Euler--Maruyama scheme and continuous-time interpolations.

## Source correspondence

* Sections 3.1 (`eq:manifold_sde`), 4 (`asm:start`, `eq:def_wm`, `alg:exp-eu`), and 5 (`x_δ`) of
  Wang and Solo (arXiv:2504.12631v1).

## Formalization Notes

* Assumption 2 (`main.tex:220`) writes `‖α_s(x)‖` in the displayed formula while the prose and
  proofs assume boundedness of `α_s`, `α_d`, and `α_j`, captured in `HasCoeffBound`.
* `alg:exp-eu` (`main.tex:253`) outputs the right-endpoint trajectory `x̂(t) = x̂_m` on
  `((m - 1) δ, m δ]` (`expEMPathAlg1`), whereas Appendix C (`main.tex:573-577`) evaluates the
  piecewise-constant path at left endpoints on `[m δ, (m + 1) δ)` (`expEMPath`). Both
  interpolations are formalized and proved to achieve strong convergence order `(1 - ε) / 2` in
  `Convergence.lean`.
-/

public section
noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2504_12631

/-! ### 1. Stratonovich-to-Itô drift and standing assumptions -/
section DriftAndAssumptions
variable {n m d : ℕ} {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
  {αs αd : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))} {L C : ℝ}

/-- Stratonovich-to-Itô correction drift `α_d(x) = (1/2) ∑_j Dα_j(x)(α_j(x))`. -/
def stratToItoDrift (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (x : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin (n + m)) :=
  (1 / 2 : ℝ) • ∑ j : Fin d, fderiv ℝ (α j) x (α j x)

theorem stratToItoDrift_def
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) :
    stratToItoDrift α = fun x ↦ (1 / 2 : ℝ) • ∑ j : Fin d, fderiv ℝ (α j) x (α j x) := by rfl

@[simp, grind =] theorem stratToItoDrift_apply
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    stratToItoDrift α x = (1 / 2 : ℝ) • ∑ j : Fin d, fderiv ℝ (α j) x (α j x) := by rfl

/-- Tangential projection of the Stratonovich-to-Itô correction drift. -/
def stratToItoTanDrift (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
      (x : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin (n + m)) :=
  tangentProj h x (stratToItoDrift α x)

theorem stratToItoTanDrift_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) :
    stratToItoTanDrift h α = fun x ↦ tangentProj h x (stratToItoDrift α x) := by rfl

/-- Normal projection of the Stratonovich-to-Itô correction drift. -/
def stratToItoNormDrift (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
      (x : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin (n + m)) :=
  normalProj h x (stratToItoDrift α x)

theorem stratToItoNormDrift_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) :
    stratToItoNormDrift h α = fun x ↦ normalProj h x (stratToItoDrift α x) := by rfl

/-- Orthogonal splitting `α_d(x) = α_d(x)^⊤ + α_d(x)^⊥`. -/
theorem stratToItoDrift_eq_tan_add_norm (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
      (x : EuclideanSpace ℝ (Fin (n + m))) :
    stratToItoDrift α x = stratToItoTanDrift h α x + stratToItoNormDrift h α x :=
  (tangentProj_add_normalProj h x (stratToItoDrift α x)).symm

theorem stratToItoTanDrift_mem_tangentSpace (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
      (x : EuclideanSpace ℝ (Fin (n + m))) :
    stratToItoTanDrift h α x ∈ tangentSpace h x := tangentProj_mem h x (stratToItoDrift α x)

theorem stratToItoNormDrift_mem_normalSpace (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
      (x : EuclideanSpace ℝ (Fin (n + m))) :
    stratToItoNormDrift h α x ∈ normalSpace h x := normalProj_mem h x (stratToItoDrift α x)

/-- Curvature formula `α_d(x)^⊥ = (1/2) ∑_j Π_x(α_j(x), α_j(x))`. -/
theorem stratToItoNormDrift_eq_half_sum_secondFundamentalForm (hr : IsRegularZeroLocus h)
    {x : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ zeroLocus h)
      (hα_diff : ∀ j, DifferentiableAt ℝ (α j) x)
    (hα_tan : ∀ y ∈ zeroLocus h, ∀ j, α j y ∈ tangentSpace h y) :
    stratToItoNormDrift h α x =
      (1 / 2 : ℝ) • ∑ j : Fin d, secondFundamentalForm h x (α j x) (α j x) := by
  simp only [stratToItoNormDrift_def, stratToItoDrift_apply, map_smul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgeo : HasDerivAt (geoCurve h x (α j x)) (α j x) 0 := by
    have h1 := hasDerivAt_geoCurve h x (α j x) 0
    rwa [deriv_geoCurve_zero hr hx (hα_tan x hx j)] at h1
  exact secondFundamentalForm_eq_normalProj_fderiv_alongCurve
    (hr.contDiff.contDiffAt.of_le (by norm_num)) (hr.zeroLocus_subset_fullRankLocus hx)
    (hα_diff j) (fun y hy ↦ hα_tan y hy j) (geoCurve_zero h x (α j x)) hgeo
    (Filter.Eventually.of_forall fun t ↦ geoCurve_mem_zeroLocus hx (α j x) t)

/-- Uniform Lipschitz condition for `αs`, `αd`, and `α j` on `zeroLocus h`. -/
def HasCoeffLipschitz (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (αs αd : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) (L : ℝ) : Prop :=
  0 < L ∧ ∀ x ∈ zeroLocus h, ∀ x' ∈ zeroLocus h, ‖αs x - αs x'‖ ≤ L * ‖x - x'‖ ∧
    ‖αd x - αd x'‖ ≤ L * ‖x - x'‖ ∧ ∀ j : Fin d, ‖α j x - α j x'‖ ≤ L * ‖x - x'‖

theorem hasCoeffLipschitz_iff : HasCoeffLipschitz h αs αd α L ↔ 0 < L ∧ ∀ x ∈ zeroLocus h,
    ∀ x' ∈ zeroLocus h, ‖αs x - αs x'‖ ≤ L * ‖x - x'‖ ∧ ‖αd x - αd x'‖ ≤ L * ‖x - x'‖ ∧
      ∀ j : Fin d, ‖α j x - α j x'‖ ≤ L * ‖x - x'‖ := by rfl

theorem HasCoeffLipschitz.pos (hL : HasCoeffLipschitz h αs αd α L) : 0 < L := hL.1
theorem HasCoeffLipschitz.sub_le_αs (hL : HasCoeffLipschitz h αs αd α L)
    {x x' : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) (hx' : x' ∈ zeroLocus h) : ‖αs x - αs x'‖ ≤ L * ‖x - x'‖ :=
  (hL.2 x hx x' hx').1
theorem HasCoeffLipschitz.sub_le_αd (hL : HasCoeffLipschitz h αs αd α L)
    {x x' : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) (hx' : x' ∈ zeroLocus h) : ‖αd x - αd x'‖ ≤ L * ‖x - x'‖ :=
  (hL.2 x hx x' hx').2.1
theorem HasCoeffLipschitz.sub_le_α (hL : HasCoeffLipschitz h αs αd α L)
    {x x' : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) (hx' : x' ∈ zeroLocus h) (j : Fin d) :
    ‖α j x - α j x'‖ ≤ L * ‖x - x'‖ := (hL.2 x hx x' hx').2.2 j

private lemma lipschitz_continuousOn
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))} (hL : 0 < L)
    (hf : ∀ x ∈ zeroLocus h, ∀ x' ∈ zeroLocus h, ‖f x - f x'‖ ≤ L * ‖x - x'‖) :
    ContinuousOn f (zeroLocus h) :=
  (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun x hx x' hx' ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le]; exact hf x hx x' hx').continuousOn

theorem HasCoeffLipschitz.continuousOn_αs (hL : HasCoeffLipschitz h αs αd α L) :
    ContinuousOn αs (zeroLocus h) :=
  lipschitz_continuousOn hL.pos fun _ hx _ hx' ↦ hL.sub_le_αs hx hx'
theorem HasCoeffLipschitz.continuousOn_αd (hL : HasCoeffLipschitz h αs αd α L) :
    ContinuousOn αd (zeroLocus h) :=
  lipschitz_continuousOn hL.pos fun _ hx _ hx' ↦ hL.sub_le_αd hx hx'
theorem HasCoeffLipschitz.continuousOn_α (hL : HasCoeffLipschitz h αs αd α L) (j : Fin d) :
    ContinuousOn (α j) (zeroLocus h) :=
  lipschitz_continuousOn hL.pos fun _ hx _ hx' ↦ hL.sub_le_α hx hx' j

/-- Uniform bound on `αs`, `αd`, and `α j` on `zeroLocus h`. -/
def HasCoeffBound (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (αs αd : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) (C : ℝ) : Prop :=
  0 < C ∧ ∀ x ∈ zeroLocus h, ‖αs x‖ ≤ C ∧ ‖αd x‖ ≤ C ∧ ∀ j : Fin d, ‖α j x‖ ≤ C

theorem hasCoeffBound_iff : HasCoeffBound h αs αd α C ↔
    0 < C ∧ ∀ x ∈ zeroLocus h, ‖αs x‖ ≤ C ∧ ‖αd x‖ ≤ C ∧ ∀ j : Fin d, ‖α j x‖ ≤ C := by rfl

theorem HasCoeffBound.pos (hC : HasCoeffBound h αs αd α C) : 0 < C := hC.1
theorem HasCoeffBound.norm_αs_le (hC : HasCoeffBound h αs αd α C)
    {x : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) : ‖αs x‖ ≤ C := (hC.2 x hx).1
theorem HasCoeffBound.norm_αd_le (hC : HasCoeffBound h αs αd α C)
    {x : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) : ‖αd x‖ ≤ C := (hC.2 x hx).2.1
theorem HasCoeffBound.norm_α_le (hC : HasCoeffBound h αs αd α C)
    {x : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) (j : Fin d) : ‖α j x‖ ≤ C := (hC.2 x hx).2.2 j

/-- Tangency of Stratonovich coefficients `αs` and `α j` along `zeroLocus h`. -/
def IsTangentCoeff (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) : Prop :=
  ∀ x ∈ zeroLocus h, αs x ∈ tangentSpace h x ∧ ∀ j : Fin d, α j x ∈ tangentSpace h x

theorem isTangentCoeff_iff : IsTangentCoeff h αs α ↔
    ∀ x ∈ zeroLocus h, αs x ∈ tangentSpace h x ∧ ∀ j : Fin d, α j x ∈ tangentSpace h x := by rfl

theorem IsTangentCoeff.αs_mem_tangentSpace (ht : IsTangentCoeff h αs α)
    {x : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) : αs x ∈ tangentSpace h x := (ht x hx).1
theorem IsTangentCoeff.α_mem_tangentSpace (ht : IsTangentCoeff h αs α)
    {x : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) (j : Fin d) : α j x ∈ tangentSpace h x := (ht x hx).2 j
end DriftAndAssumptions

/-! ### 2. Ambient Itô SDE solution on `zeroLocus h` -/
section ManifoldSDE
variable {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
  {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
  {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + m))} {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}

/-- Ambient `L²` multi-Brownian Itô SDE solution evolving on `zeroLocus h`. -/
def IsManifoldSDESolution (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P)
    (αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
      (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + m))) (x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))) :
      Prop :=
  (∀ᵐ ω ∂P, x₀ ω ∈ zeroLocus h) ∧ (∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ zeroLocus h) ∧
    ∀ i : Fin (n + m), IsMultiItoProcess ℱ W P hW (fun t ω ↦ x t ω i) (fun ω ↦ x₀ ω i)
      (fun t ω ↦ (αs (x t ω) + stratToItoDrift α (x t ω)) i) (fun j t ω ↦ α j (x t ω) i)

theorem isManifoldSDESolution_iff : IsManifoldSDESolution h ℱ W P hW αs α x x₀ ↔
    (∀ᵐ ω ∂P, x₀ ω ∈ zeroLocus h) ∧ (∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ zeroLocus h) ∧
      ∀ i : Fin (n + m), IsMultiItoProcess ℱ W P hW (fun t ω ↦ x t ω i) (fun ω ↦ x₀ ω i)
        (fun t ω ↦ (αs (x t ω) + stratToItoDrift α (x t ω)) i)
        (fun j t ω ↦ α j (x t ω) i) := by rfl

theorem IsManifoldSDESolution.ae_mem_zeroLocus_init
    (hsol : IsManifoldSDESolution h ℱ W P hW αs α x x₀) : ∀ᵐ ω ∂P, x₀ ω ∈ zeroLocus h := hsol.1
theorem IsManifoldSDESolution.mem_zeroLocus (hsol : IsManifoldSDESolution h ℱ W P hW αs α x x₀) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ zeroLocus h := hsol.2.1
theorem IsManifoldSDESolution.coord_isMultiItoProcess
    (hsol : IsManifoldSDESolution h ℱ W P hW αs α x x₀) (i : Fin (n + m)) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ x t ω i) (fun ω ↦ x₀ ω i)
      (fun t ω ↦ (αs (x t ω) + stratToItoDrift α (x t ω)) i) (fun j t ω ↦ α j (x t ω) i) :=
  hsol.2.2 i

theorem IsManifoldSDESolution.ae_continuous (hsol : IsManifoldSDESolution h ℱ W P hW αs α x x₀) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ x t ω) := by
  filter_upwards [ae_all_iff.mpr fun i ↦ (hsol.coord_isMultiItoProcess i).ae_continuous_X] with ω hω
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (n + m) ↦ ℝ)).comp (continuous_pi hω)
end ManifoldSDE

/-! ### 3. Continuity and Borel measurability of `geoExp` and projections -/
section GeoExpMeasurable
variable {n m : ℕ} {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}

/-- Domain of tangency `(x, v)` on which `geoExp h x v` follows a genuine geodesic. -/
def geoExpDomain (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ) : Set
    (EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))) :=
  {p | p.1 ∈ zeroLocus h ∧ p.2 ∈ tangentSpace h p.1}

theorem geoExpDomain_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ) :
    geoExpDomain h = {p | p.1 ∈ zeroLocus h ∧ p.2 ∈ tangentSpace h p.1} := by rfl

@[simp, grind =] theorem mem_geoExpDomain_iff
    {p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))} :
    p ∈ geoExpDomain h ↔ p.1 ∈ zeroLocus h ∧ p.2 ∈ tangentSpace h p.1 := by rfl

/-- Under `IsRegularZeroLocus h`, `geoExpDomain h` is closed in `E × E`. -/
theorem IsRegularZeroLocus.isClosed_geoExpDomain (hr : IsRegularZeroLocus h) :
    IsClosed (geoExpDomain h) := by
  have heq : geoExpDomain h = (Prod.fst ⁻¹' zeroLocus h) ∩ ⋂ l : Fin m,
      (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦ inner ℝ
        (gradient (fun y ↦ h y l) p.1) p.2) ⁻¹' {0} := by
    ext p
    simp only [mem_geoExpDomain_iff, mem_tangentSpace_iff, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter, Set.mem_singleton_iff]
  rw [heq]; refine (hr.isClosed_zeroLocus.preimage continuous_fst).inter
    (isClosed_iInter fun l ↦ isClosed_singleton.preimage ?_)
  exact (((contDiff_component hr.contDiff l).continuous_gradient
    (by norm_num)).comp continuous_fst).inner continuous_snd

/-- Continuity of `geoExp h` on `geoExpDomain h` via ODE Grönwall stability on compact sets. -/
theorem IsRegularZeroLocus.continuousOn_geoExp (hr : IsRegularZeroLocus h) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦ geoExp h
      p.1 p.2) (geoExpDomain h) := by
  intro p₀ hp₀
  let K : Set (EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))) :=
    (zeroLocus h ∩ closedBall p₀.1 (‖p₀.2‖ + 2)) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin (n + m)))
      (‖p₀.2‖ + 1)
  have hK : IsCompact K :=
    ((isCompact_closedBall p₀.1 (‖p₀.2‖ + 2)).inter_left hr.isClosed_zeroLocus).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + m))) (‖p₀.2‖ + 1))
  have hrhs : (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦
      (p.2, secondFundamentalForm h p.1 p.2 p.2)) = geodesicRHS h :=
    funext fun p ↦ (geodesicRHS_apply h p).symm
  have hloc : LocallyLipschitzOn K (geodesicRHS h) := fun q hq ↦ by
    have hcd := hr.contDiffAt_geodesicRHS (v := q.2) (hr.zeroLocus_subset_fullRankLocus hq.1.1)
    rw [hrhs] at hcd; obtain ⟨L, U, hU, hLip⟩ := hcd.exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hLip⟩
  obtain ⟨L, hLip⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  have hcurve_K : ∀ p ∈ geoExpDomain h ∩ closedBall p₀ 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (geoCurve h p.1 p.2 t, deriv (geoCurve h p.1 p.2) t) ∈ K := by
    rintro ⟨x, v⟩ ⟨⟨hx, hv⟩, hp_ball⟩ t ⟨ht0, ht1⟩
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hp_ball
    have hv_norm : ‖v‖ ≤ ‖p₀.2‖ + 1 := by
      have h1 : ‖v - p₀.2‖ ≤ 1 := by simpa only [dist_eq_norm] using hp_ball.2
      linarith [norm_le_norm_sub_add v p₀.2]
    refine ⟨⟨geoCurve_mem_zeroLocus hx v t, ?_⟩, ?_⟩
    · rw [mem_closedBall]; have hd := dist_geoCurve_le h x v t; rw [abs_of_nonneg ht0] at hd
      have hdx : dist (geoCurve h x v t) x ≤ ‖p₀.2‖ + 1 :=
        hd.trans (by simpa using mul_le_mul ht1 hv_norm (norm_nonneg _) zero_le_one)
      linarith [dist_triangle (geoCurve h x v t) x p₀.1, hp_ball.1]
    · rw [mem_closedBall, dist_zero_right, norm_deriv_geoCurve hr hx hv t]; exact hv_norm
  have hbound : ∀ p ∈ geoExpDomain h ∩ closedBall p₀ 1,
      dist (geoExp h p.1 p.2) (geoExp h p₀.1 p₀.2) ≤ Real.exp (L : ℝ) * dist p p₀ := by
    intro p hp
    let f : ℝ → EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) :=
      fun t ↦ (geoCurve h p.1 p.2 t, deriv (geoCurve h p.1 p.2) t)
    let g : ℝ → EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) :=
      fun t ↦ (geoCurve h p₀.1 p₀.2 t, deriv (geoCurve h p₀.1 p₀.2) t)
    have hgp₀ : p₀ ∈ geoExpDomain h ∩ closedBall p₀ 1 := ⟨hp₀, mem_closedBall_self zero_le_one⟩
    have hf_c : ContinuousOn f (Icc 0 1) :=
      ((hr.isGeodesicCurve_geoCurve hp.1.1 hp.1.2).continuous.prodMk
        (hr.isGeodesicCurve_geoCurve hp.1.1 hp.1.2).continuous_deriv).continuousOn
    have hg_c : ContinuousOn g (Icc 0 1) :=
      ((hr.isGeodesicCurve_geoCurve hp₀.1 hp₀.2).continuous.prodMk
        (hr.isGeodesicCurve_geoCurve hp₀.1 hp₀.2).continuous_deriv).continuousOn
    have hf' : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (geodesicRHS h (f t)) (Ici t) t :=
      fun t _ ↦ geodesicRHS_apply h _ ▸ ((hasDerivAt_geoCurve h p.1 p.2 t).prodMk
        (hasDerivAt_deriv_geoCurve h p.1 p.2 t)).hasDerivWithinAt
    have hg' : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt g (geodesicRHS h (g t)) (Ici t) t :=
      fun t _ ↦ geodesicRHS_apply h _ ▸ ((hasDerivAt_geoCurve h p₀.1 p₀.2 t).prodMk
        (hasDerivAt_deriv_geoCurve h p₀.1 p₀.2 t)).hasDerivWithinAt
    have ha : dist (f 0) (g 0) ≤ dist p p₀ := by
      simp [f, g, geoCurve_zero, deriv_geoCurve_zero hr hp.1.1 hp.1.2,
        deriv_geoCurve_zero hr hp₀.1 hp₀.2]
    have hgr := dist_le_of_trajectories_ODE_of_mem (fun _ _ ↦ hLip) hf_c hf'
      (fun t ht ↦ hcurve_K p hp t (Ico_subset_Icc_self ht)) hg_c hg'
      (fun t ht ↦ hcurve_K p₀ hgp₀ t (Ico_subset_Icc_self ht)) ha 1 ⟨zero_le_one, le_rfl⟩
    rw [sub_zero, mul_one, mul_comm (dist p p₀)] at hgr
    calc dist (geoExp h p.1 p.2) (geoExp h p₀.1 p₀.2)
        = dist (f 1).1 (g 1).1 := by simp [f, g, geoExp_def]
      _ ≤ dist (f 1) (g 1) := by rw [Prod.dist_eq]; exact le_max_left _ _
      _ ≤ Real.exp (L : ℝ) * dist p p₀ := hgr
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun q ↦ Real.exp (L : ℝ) * dist q p₀)
    (.of_forall fun _ ↦ dist_nonneg) ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds p₀ zero_lt_one)] with q hq1 hq2
    exact hbound q ⟨hq1, hq2⟩
  · have hc : Continuous
        (fun q : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦
          Real.exp (L : ℝ) * dist q p₀) :=
      continuous_const.mul (continuous_id.dist continuous_const)
    simpa only [dist_self, mul_zero] using
      (hc.continuousWithinAt (s := geoExpDomain h) (x := p₀)).tendsto

/-- Borel measurability of `geoExp` on `E × E` under `IsRegularZeroLocus h`. -/
theorem IsRegularZeroLocus.measurable_geoExp (hr : IsRegularZeroLocus h) :
    Measurable (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦ geoExp h
      p.1 p.2) := by
  classical
  have heq :
    (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦ geoExp h p.1 p.2) =
      (geoExpDomain h).piecewise (fun p ↦ geoExp h p.1 p.2) Prod.fst := funext fun p ↦ by
    by_cases hp : p ∈ geoExpDomain h
    · rw [Set.piecewise_eq_of_mem _ _ _ hp]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hp]
      exact geoExp_eq_self_of_notMem fun H ↦ hp ⟨H.2.1, H.2.2⟩
  rw [heq]; exact ContinuousOn.measurable_piecewise hr.continuousOn_geoExp
    continuous_fst.continuousOn hr.isClosed_geoExpDomain.measurableSet

private lemma spanStarProjection_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (v : Fin (k + 1) → E) (w : E) :
    let K₀ := Submodule.span ℝ (Set.range fun j : Fin k ↦ v j.castSucc)
    let u := v (Fin.last k) - K₀.starProjection (v (Fin.last k))
    (Submodule.span ℝ (Set.range v)).starProjection w =
      K₀.starProjection w + (inner ℝ u w / ‖u‖ ^ 2) • u := by
  intro K₀ u; let K := Submodule.span ℝ (Set.range v)
  have hK₀ : K₀ ≤ K := Submodule.span_le.2
    (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j.castSucc, rfl⟩)
  have hu_orth : u ∈ K₀ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have huK : u ∈ K := K.sub_mem (Submodule.subset_span ⟨Fin.last k, rfl⟩)
    (hK₀ (Submodule.starProjection_apply_mem _ _))
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K.add_mem (hK₀ (Submodule.starProjection_apply_mem _ _)) (K.smul_mem _ huK)) fun y hy ↦ ?_
  induction hy using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨i, rfl⟩ := hz
    have hdiff : ∀ z ∈ K₀,
        inner ℝ (w - (K₀.starProjection w + (inner ℝ u w / ‖u‖ ^ 2) • u)) z = 0 := by
      rw [← Submodule.mem_orthogonal', sub_add_eq_sub_sub]
      exact K₀ᗮ.sub_mem (Submodule.sub_starProjection_mem_orthogonal w) (K₀ᗮ.smul_mem _ hu_orth)
    refine Fin.lastCases ?_ (fun j ↦ hdiff _ (Submodule.subset_span ⟨j, rfl⟩)) i
    have hv_eq : v (Fin.last k) = K₀.starProjection (v (Fin.last k)) + u := by dsimp [u]; abel
    rw [hv_eq, inner_add_right, hdiff _ (Submodule.starProjection_apply_mem _ _), zero_add]
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hnorm2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu0)
      have hu_proj : inner ℝ (K₀.starProjection w) u = 0 :=
        (Submodule.mem_orthogonal _ _).1 hu_orth _ (Submodule.starProjection_apply_mem _ _)
      rw [sub_add_eq_sub_sub, inner_sub_left, inner_sub_left, hu_proj, sub_zero,
        real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm2,
        real_inner_comm w, sub_self]
  | zero => exact inner_zero_right _
  | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul _ _ _ ha => rw [inner_smul_right, ha, mul_zero]

private def projNextStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P₀ : E × E → E) (vLast : E → E) (p : E × E) : E :=
  let u := vLast p.1 - P₀ (p.1, vLast p.1); P₀ p + (inner ℝ u p.2 / ‖u‖ ^ 2) • u

private lemma measurable_projNextStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P₀ : E × E → E} {vLast : E → E} (hP₀ : Measurable P₀) (hv : Measurable vLast) :
    Measurable (projNextStep P₀ vLast) := by
  let u : E → E := fun x ↦ vLast x - P₀ (x, vLast x)
  have hu : Measurable u := hv.sub (hP₀.comp (measurable_id.prodMk hv))
  have h1 : Measurable (fun p : E × E ↦ inner ℝ (u p.1) p.2) :=
    (continuous_inner (E := E) (𝕜 := ℝ)).measurable.comp ((hu.comp measurable_fst).prodMk
      measurable_snd)
  have h2 : Measurable (fun p : E × E ↦ ‖u p.1‖ ^ 2) :=
    ((continuous_norm.measurable.comp hu).comp (measurable_fst (β := E))).pow_const 2
  exact hP₀.add ((h1.div h2).smul (hu.comp measurable_fst))

private lemma measurable_spanStarProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    ∀ (k : ℕ) (v : Fin k → E → E), (∀ l, Measurable (v l)) →
      Measurable (fun p : E × E ↦
        (Submodule.span ℝ (Set.range fun l ↦ v l p.1)).starProjection p.2) := by
  intro k; induction k with
  | zero =>
    intro v _
    have heq : (fun p : E × E ↦
        (Submodule.span ℝ (Set.range fun l ↦ v l p.1)).starProjection p.2) = fun _ ↦ 0 := by
      funext p; rw [Set.range_eq_empty, Submodule.span_empty]; simp
    rw [heq]; exact measurable_const
  | succ k ih =>
    intro v hv
    have heq : (fun p : E × E ↦
        (Submodule.span ℝ (Set.range fun l ↦ v l p.1)).starProjection p.2) =
        projNextStep (fun p : E × E ↦
          (Submodule.span ℝ (Set.range fun j : Fin k ↦ v j.castSucc p.1)).starProjection p.2)
          (v (Fin.last k)) := funext fun ⟨x, w⟩ ↦ spanStarProjection_succ (fun l ↦ v l x) w
    rw [heq]; exact measurable_projNextStep (ih (fun j ↦ v j.castSucc) (fun _ ↦ hv _)) (hv _)

/-- Borel measurability of `(x, w) ↦ normalProj h x w` under `IsRegularZeroLocus h`. -/
theorem IsRegularZeroLocus.measurable_normalProj (hr : IsRegularZeroLocus h) :
    Measurable (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦ normalProj
      h p.1 p.2) := by
  simp_rw [normalProj_def, normalSpace_def]
  exact measurable_spanStarProjection m (fun l x ↦ gradient (fun y ↦ h y l) x) fun l ↦
    ((contDiff_component hr.contDiff l).continuous_gradient (by norm_num)).measurable

/-- Borel measurability of `(x, w) ↦ tangentProj h x w` under `IsRegularZeroLocus h`. -/
theorem IsRegularZeroLocus.measurable_tangentProj (hr : IsRegularZeroLocus h) :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦ tangentProj h p.1
      p.2) := by
  have heq :
    (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦ tangentProj h p.1
    p.2) =
      fun p ↦ p.2 - normalProj h p.1 p.2 := funext fun p ↦ tangentProj_eq_sub_normalProj h p.1 p.2
  rw [heq]; exact measurable_snd.sub hr.measurable_normalProj
end GeoExpMeasurable

/-! ### 4. Time grid and Exponential Euler--Maruyama scheme -/
section TimeGridAndExpEM
variable {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {αs αd : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
  {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}

/-- Uniform time step `δ = T / M`. -/
def gridStep (T : ℝ≥0) (M : ℕ) : ℝ≥0 := T / M
theorem gridStep_def (T : ℝ≥0) (M : ℕ) : gridStep T M = T / M := by rfl
@[simp] theorem gridStep_zero (T : ℝ≥0) : gridStep T 0 = 0 := by simp [gridStep_def]
theorem gridStep_pos {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M) : 0 < gridStep T M :=
  div_pos hT (Nat.cast_pos.2 hM)

/-- Uniform grid point `t_k = k * (T / M)`. -/
def gridPt (T : ℝ≥0) (M k : ℕ) : ℝ≥0 := (k : ℝ≥0) * gridStep T M
theorem gridPt_def (T : ℝ≥0) (M k : ℕ) : gridPt T M k = (k : ℝ≥0) * gridStep T M := by rfl
@[simp] theorem gridPt_zero (T : ℝ≥0) (M : ℕ) : gridPt T M 0 = 0 := by simp [gridPt_def]
theorem gridPt_add_one (T : ℝ≥0) (M k : ℕ) : gridPt T M (k + 1) = gridPt T M k + gridStep T M := by
  simp only [gridPt_def, Nat.cast_add, Nat.cast_one]; ring
theorem gridPt_monotone (T : ℝ≥0) (M : ℕ) : Monotone (gridPt T M) := fun _ _ h ↦
  mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) zero_le
theorem gridPt_self {T : ℝ≥0} {M : ℕ} (hM : M ≠ 0) : gridPt T M M = T := by
  rw [gridPt_def, gridStep_def, mul_div_cancel₀ T (Nat.cast_ne_zero.2 hM)]
theorem gridPt_le_of_le {T : ℝ≥0} {M k : ℕ} (hM : M ≠ 0) (hk : k ≤ M) : gridPt T M k ≤ T :=
  (gridPt_monotone T M hk).trans_eq (gridPt_self hM)

/-- Grid index `k` such that `t ∈ [k δ, (k + 1) δ)` (clamped at `M`), or `0` if `T = 0 ∨ M = 0`. -/
def gridIndex (T : ℝ≥0) (M : ℕ) (t : ℝ≥0) : ℕ :=
  if _ : T = 0 ∨ M = 0 then 0 else min (Nat.floor ((t : ℝ) / ((gridStep T M : ℝ≥0) : ℝ))) M

theorem gridIndex_def (T : ℝ≥0) (M : ℕ) (t : ℝ≥0) : gridIndex T M t =
    if _ : T = 0 ∨ M = 0 then 0
    else min (Nat.floor ((t : ℝ) / ((gridStep T M : ℝ≥0) : ℝ))) M := by rfl
@[simp] theorem gridIndex_zero (T : ℝ≥0) (M : ℕ) : gridIndex T M 0 = 0 := by
  rw [gridIndex_def]; split_ifs <;> simp
theorem gridIndex_le (T : ℝ≥0) (M : ℕ) (t : ℝ≥0) : gridIndex T M t ≤ M := by
  rw [gridIndex_def]; split_ifs; exacts [Nat.zero_le _, min_le_right _ _]

theorem gridIndex_eq_of_mem_Ico {T : ℝ≥0} {M k : ℕ} (hT : 0 < T) (hM : 0 < M) (hk : k < M)
    {t : ℝ≥0} (ht : t ∈ Set.Ico (gridPt T M k) (gridPt T M (k + 1))) : gridIndex T M t = k := by
  have hne : ¬ (T = 0 ∨ M = 0) := by rintro (rfl | rfl) <;> simp_all
  have hδ : (0 : ℝ) < (gridStep T M : ℝ) := NNReal.coe_pos.2 (gridStep_pos hT hM)
  have hlo := (le_div_iff₀ hδ).2 (by simpa [gridPt_def] using NNReal.coe_le_coe.2 ht.1)
  have hhi : (t : ℝ) / (gridStep T M : ℝ) < (k : ℝ) + 1 := (div_lt_iff₀ hδ).2 (by
    simpa [gridPt_def, Nat.cast_add, Nat.cast_one] using NNReal.coe_lt_coe.2 ht.2)
  simp [gridIndex_def, hne, (Nat.floor_eq_iff (by positivity)).2 ⟨hlo, hhi⟩, hk.le]

theorem gridIndex_of_ge {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M) {t : ℝ≥0} (ht : T ≤ t) :
    gridIndex T M t = M := by
  have hne : ¬ (T = 0 ∨ M = 0) := by rintro (rfl | rfl) <;> simp_all
  have hδ : (0 : ℝ) < (gridStep T M : ℝ) := NNReal.coe_pos.2 (gridStep_pos hT hM)
  have hle : (M : ℝ) ≤ (t : ℝ) / (gridStep T M : ℝ) := (le_div_iff₀ hδ).2 (by
    have hM_eq : (M : ℝ) * (gridStep T M : ℝ) = (T : ℝ) := by exact_mod_cast gridPt_self hM.ne'
    rw [hM_eq]; exact NNReal.coe_le_coe.2 ht)
  simp [gridIndex_def, hne, min_eq_right (Nat.le_floor hle)]

theorem gridIndex_self {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M) : gridIndex T M T = M :=
  gridIndex_of_ge hT hM le_rfl

/-- Right-endpoint grid index `m` such that `t ∈ ((m - 1) δ, m δ]` (with `0` at `t = 0` and
clamped at `M`), or `0` if `T = 0 ∨ M = 0`. -/
def gridRightIndex (T : ℝ≥0) (M : ℕ) (t : ℝ≥0) : ℕ :=
  if _ : T = 0 ∨ M = 0 ∨ t = 0 then 0
  else min (Nat.ceil ((t : ℝ) / ((gridStep T M : ℝ≥0) : ℝ))) M

theorem gridRightIndex_def (T : ℝ≥0) (M : ℕ) (t : ℝ≥0) : gridRightIndex T M t =
    if _ : T = 0 ∨ M = 0 ∨ t = 0 then 0
    else min (Nat.ceil ((t : ℝ) / ((gridStep T M : ℝ≥0) : ℝ))) M := by rfl

@[simp] theorem gridRightIndex_zero (T : ℝ≥0) (M : ℕ) : gridRightIndex T M 0 = 0 := by
  rw [gridRightIndex_def]; split_ifs <;> simp

theorem gridRightIndex_le (T : ℝ≥0) (M : ℕ) (t : ℝ≥0) : gridRightIndex T M t ≤ M := by
  rw [gridRightIndex_def]; split_ifs; exacts [Nat.zero_le _, min_le_right _ _]

theorem gridRightIndex_eq_of_mem_Ioc {T : ℝ≥0} {M k : ℕ} (hT : 0 < T) (hM : 0 < M) (hk : k < M)
    {t : ℝ≥0} (ht : t ∈ Set.Ioc (gridPt T M k) (gridPt T M (k + 1))) :
    gridRightIndex T M t = k + 1 := by
  have ht_pos : 0 < t := lt_of_le_of_lt zero_le ht.1
  have hne : ¬ (T = 0 ∨ M = 0 ∨ t = 0) := by
    rintro (rfl | rfl | rfl) <;> simp_all
  have hδ : (0 : ℝ) < (gridStep T M : ℝ) := NNReal.coe_pos.2 (gridStep_pos hT hM)
  have hlo : ↑(k.succ - 1) < (t : ℝ) / (gridStep T M : ℝ) := by
    have hlt := (lt_div_iff₀ hδ).2 (by simpa [gridPt_def] using NNReal.coe_lt_coe.2 ht.1)
    simpa using hlt
  have hhi : (t : ℝ) / (gridStep T M : ℝ) ≤ (k.succ : ℝ) := by
    have hle := (div_le_iff₀ hδ).2 (by simpa [gridPt_def] using NNReal.coe_le_coe.2 ht.2)
    simpa [Nat.cast_add, Nat.cast_one] using hle
  have hceil : Nat.ceil ((t : ℝ) / (gridStep T M : ℝ)) = k + 1 :=
    (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).2 ⟨hlo, hhi⟩
  simp [gridRightIndex_def, hne, hceil, hk]

theorem gridRightIndex_of_ge {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M) {t : ℝ≥0}
    (ht : T ≤ t) : gridRightIndex T M t = M := by
  have ht_pos : 0 < t := lt_of_lt_of_le hT ht
  have hne : ¬ (T = 0 ∨ M = 0 ∨ t = 0) := by
    rintro (rfl | rfl | rfl) <;> simp_all
  have hδ : (0 : ℝ) < (gridStep T M : ℝ) := NNReal.coe_pos.2 (gridStep_pos hT hM)
  have hle : (M : ℝ) ≤ (t : ℝ) / (gridStep T M : ℝ) := (le_div_iff₀ hδ).2 (by
    have hM_eq : (M : ℝ) * (gridStep T M : ℝ) = (T : ℝ) := by exact_mod_cast gridPt_self hM.ne'
    rw [hM_eq]; exact NNReal.coe_le_coe.2 ht)
  have hceil : M ≤ Nat.ceil ((t : ℝ) / (gridStep T M : ℝ)) :=
    (Nat.cast_le (α := ℝ)).1 (hle.trans (Nat.le_ceil _))
  simp [gridRightIndex_def, hne, min_eq_right hceil]

theorem gridRightIndex_self {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M) :
    gridRightIndex T M T = M :=
  gridRightIndex_of_ge hT hM le_rfl

theorem gridRightIndex_pos_of_pos_of_le {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M) {t : ℝ≥0}
    (ht : 0 < t) : 0 < gridRightIndex T M t := by
  have hne : ¬ (T = 0 ∨ M = 0 ∨ t = 0) := by
    rintro (rfl | rfl | rfl) <;> simp_all
  have hδ : (0 : ℝ) < (gridStep T M : ℝ) := NNReal.coe_pos.2 (gridStep_pos hT hM)
  have hpos : 0 < Nat.ceil ((t : ℝ) / (gridStep T M : ℝ)) :=
    Nat.ceil_pos.2 (div_pos (NNReal.coe_pos.2 ht) hδ)
  simp [gridRightIndex_def, hne, lt_min hpos hM]

theorem gridRightIndex_mem_Ioc_of_pos_of_le {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    {t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T) :
    gridRightIndex T M t - 1 < M ∧
      t ∈ Set.Ioc (gridPt T M (gridRightIndex T M t - 1))
        (gridPt T M (gridRightIndex T M t)) := by
  have hpos := gridRightIndex_pos_of_pos_of_le hT hM ht0
  have hle := gridRightIndex_le T M t
  have hlt : gridRightIndex T M t - 1 < M := (Nat.sub_lt hpos zero_lt_one).trans_le hle
  refine ⟨hlt, ?_⟩
  have hne : ¬ (T = 0 ∨ M = 0 ∨ t = 0) := by
    rintro (rfl | rfl | rfl) <;> simp_all
  have hδ : (0 : ℝ) < (gridStep T M : ℝ) := NNReal.coe_pos.2 (gridStep_pos hT hM)
  have hceil_le : Nat.ceil ((t : ℝ) / (gridStep T M : ℝ)) ≤ M := by
    refine Nat.ceil_le.2 ((div_le_iff₀ hδ).2 ?_)
    have hM_eq : (M : ℝ) * (gridStep T M : ℝ) = (T : ℝ) := by exact_mod_cast gridPt_self hM.ne'
    rw [hM_eq]; exact NNReal.coe_le_coe.2 htT
  have hceil_eq : gridRightIndex T M t = Nat.ceil ((t : ℝ) / (gridStep T M : ℝ)) := by
    simp [gridRightIndex_def, hne, min_eq_left hceil_le]
  have hceil_ne : Nat.ceil ((t : ℝ) / (gridStep T M : ℝ)) ≠ 0 := by
    rw [← hceil_eq]; exact hpos.ne'
  obtain ⟨hlo, hhi⟩ := (Nat.ceil_eq_iff hceil_ne).1 rfl
  rw [hceil_eq]
  constructor
  · rw [← NNReal.coe_lt_coe, gridPt_def, NNReal.coe_mul, NNReal.coe_natCast]
    exact (lt_div_iff₀ hδ).1 hlo
  · rw [← NNReal.coe_le_coe, gridPt_def, NNReal.coe_mul, NNReal.coe_natCast]
    exact (div_le_iff₀ hδ).1 hhi

theorem gridRightIndex_eq_gridIndex_or_succ {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) :
    gridRightIndex T M t = gridIndex T M t ∨
      (gridIndex T M t < M ∧ gridRightIndex T M t = gridIndex T M t + 1) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact Or.inl (by simp)
  · rcases eq_or_lt_of_le ht.2 with rfl | htT
    · exact Or.inl (by rw [gridRightIndex_self hT hM, gridIndex_self hT hM])
    · have hne : ¬ (T = 0 ∨ M = 0) := by rintro (rfl | rfl) <;> simp_all
      have hδ : (0 : ℝ) < (gridStep T M : ℝ) := NNReal.coe_pos.2 (gridStep_pos hT hM)
      have hlt_M : (t : ℝ) / (gridStep T M : ℝ) < M := by
        refine (div_lt_iff₀ hδ).2 ?_
        have hM_eq : (M : ℝ) * (gridStep T M : ℝ) = (T : ℝ) := by
          exact_mod_cast gridPt_self hM.ne'
        rw [hM_eq]; exact NNReal.coe_lt_coe.2 htT
      have hfl_lt : Nat.floor ((t : ℝ) / (gridStep T M : ℝ)) < M :=
        Nat.floor_lt (div_nonneg (NNReal.coe_nonneg _) hδ.le) |>.2 hlt_M
      have hk_eq : gridIndex T M t = Nat.floor ((t : ℝ) / (gridStep T M : ℝ)) := by
        simp [gridIndex_def, hne, min_eq_left hfl_lt.le]
      set k := gridIndex T M t
      have hIco : gridPt T M k ≤ t ∧ t < gridPt T M (k + 1) := by
        have h1 : (k : ℝ) ≤ (t : ℝ) / (gridStep T M : ℝ) := by
          rw [hk_eq]; exact Nat.floor_le (div_nonneg (NNReal.coe_nonneg _) hδ.le)
        have h2 : (t : ℝ) / (gridStep T M : ℝ) < (k : ℝ) + 1 := by
          rw [hk_eq]; exact Nat.lt_floor_add_one _
        exact ⟨NNReal.coe_le_coe.1 (by simpa [gridPt_def] using (le_div_iff₀ hδ).1 h1),
          NNReal.coe_lt_coe.1 (by
            simpa [gridPt_def, Nat.cast_add, Nat.cast_one] using (div_lt_iff₀ hδ).1 h2)⟩
      rcases eq_or_lt_of_le hIco.1 with hpt | hgt
      · have hk_pos : 0 < k := by
          by_contra hk0
          have h0 : k = 0 := Nat.eq_zero_of_not_pos hk0
          rw [h0, gridPt_zero] at hpt
          exact ht0.ne' hpt.symm
        have hIoc : t ∈ Set.Ioc (gridPt T M (k - 1)) (gridPt T M (k - 1 + 1)) := by
          rw [Nat.sub_add_cancel hk_pos]
          refine ⟨?_, hpt.ge⟩
          rw [← hpt, ← NNReal.coe_lt_coe, gridPt_def, gridPt_def, NNReal.coe_mul, NNReal.coe_mul,
            NNReal.coe_natCast, NNReal.coe_natCast]
          refine mul_lt_mul_of_pos_right ?_ hδ
          exact_mod_cast Nat.sub_lt hk_pos zero_lt_one
        have hk1_lt : k - 1 < M := lt_of_le_of_lt (Nat.sub_le _ _) (hk_eq ▸ hfl_lt)
        have hri := gridRightIndex_eq_of_mem_Ioc hT hM hk1_lt hIoc
        rw [Nat.sub_add_cancel hk_pos] at hri
        exact Or.inl hri
      · have hIoc : t ∈ Set.Ioc (gridPt T M k) (gridPt T M (k + 1)) := ⟨hgt, hIco.2.le⟩
        exact Or.inr ⟨hk_eq ▸ hfl_lt,
          gridRightIndex_eq_of_mem_Ioc hT hM (hk_eq ▸ hfl_lt) hIoc⟩

/-- Ambient one-step Euler--Maruyama increment `w_k = δ (α_s(x) + α_d(x)) + ∑_j ΔW_j α_j(x)`. -/
def expEMEulerVec (αs αd : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) (δ : ℝ)
      (ΔW : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin (n + m))) :
    EuclideanSpace ℝ (Fin (n + m)) := δ • (αs x + αd x) + ∑ j : Fin d, ΔW j • α j x

theorem expEMEulerVec_def (αs αd : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) (δ : ℝ)
      (ΔW : Fin d → ℝ) :
    expEMEulerVec αs αd α δ ΔW = fun x ↦ δ • (αs x + αd x) + ∑ j : Fin d, ΔW j • α j x := by rfl

@[simp, grind =] theorem expEMEulerVec_apply
    (αs αd : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) (δ : ℝ)
      (ΔW : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin (n + m))) :
    expEMEulerVec αs αd α δ ΔW x = δ • (αs x + αd x) + ∑ j : Fin d, ΔW j • α j x := by rfl

/-- Tangential projection `v_k = w_k^⊤` fed into the exponential map in the Exp-EM scheme. -/
def expEMTanVec (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (αs αd : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) (δ : ℝ)
      (ΔW : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin (n + m))) :
    EuclideanSpace ℝ (Fin (n + m)) := tangentProj h x (expEMEulerVec αs αd α δ ΔW x)

theorem expEMTanVec_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (αs αd : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) (δ : ℝ)
      (ΔW : Fin d → ℝ) :
    expEMTanVec h αs αd α δ ΔW = fun x ↦ tangentProj h x (expEMEulerVec αs αd α δ ΔW x) := by rfl

theorem expEMTanVec_mem_tangentSpace (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (αs αd : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
      (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (δ : ℝ) (ΔW : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin (n + m))) :
    expEMTanVec h αs αd α δ ΔW x ∈ tangentSpace h x := tangentProj_mem h x _

theorem expEMTanVec_eq_of_mem_tangentSpace (δ : ℝ) (ΔW : Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + m))}
    (hαs : αs x ∈ tangentSpace h x) (hα : ∀ j, α j x ∈ tangentSpace h x) :
    expEMTanVec h αs αd α δ ΔW x =
      δ • (αs x + tangentProj h x (αd x)) + ∑ j : Fin d, ΔW j • α j x := by
  simp only [expEMTanVec_def, expEMEulerVec_apply, map_add, map_smul, map_sum,
    tangentProj_of_mem hαs, fun j ↦ tangentProj_of_mem (hα j)]

/-- One-step Exponential Euler--Maruyama update `exp_x(v_k)`. -/
def expEMStep (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (αs αd : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) (δ : ℝ)
      (ΔW : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin (n + m))) :
    EuclideanSpace ℝ (Fin (n + m)) := geoExp h x (expEMTanVec h αs αd α δ ΔW x)

theorem expEMStep_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (αs αd : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) (δ : ℝ)
      (ΔW : Fin d → ℝ) :
    expEMStep h αs αd α δ ΔW = fun x ↦ geoExp h x (expEMTanVec h αs αd α δ ΔW x) := by rfl

theorem expEMStep_mem_zeroLocus (δ : ℝ) (ΔW : Fin d → ℝ) {x : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) : expEMStep h αs αd α δ ΔW x ∈ zeroLocus h := geoExp_mem_zeroLocus hx _

/-- Discrete-time Exponential Euler--Maruyama iterates `x̂_k` on `[0, T]` with `M` steps. -/
def expEMIterate {Ω : Type*} (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
      (W : Fin d → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (M : ℕ)
    (x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))) : ℕ → Ω → EuclideanSpace ℝ (Fin (n + m))
  | 0, ω => x₀ ω
  | k + 1, ω => expEMStep h αs (stratToItoDrift α) α (gridStep T M : ℝ)
      (fun j ↦ W j (gridPt T M (k + 1)) ω - W j (gridPt T M k) ω)
      (expEMIterate h αs α W T M x₀ k ω)

@[simp] theorem expEMIterate_zero (T : ℝ≥0) (M : ℕ) (ω : Ω) :
    expEMIterate h αs α W T M x₀ 0 ω = x₀ ω := by rfl
theorem expEMIterate_succ (T : ℝ≥0) (M k : ℕ) (ω : Ω) :
    expEMIterate h αs α W T M x₀ (k + 1) ω = expEMStep h αs (stratToItoDrift α) α (gridStep T M : ℝ)
      (fun j ↦ W j (gridPt T M (k + 1)) ω - W j (gridPt T M k) ω)
      (expEMIterate h αs α W T M x₀ k ω) := by rfl

theorem expEMIterate_mem_zeroLocus (T : ℝ≥0) (M : ℕ) {ω : Ω} (hx₀ : x₀ ω ∈ zeroLocus h) :
    ∀ k : ℕ, expEMIterate h αs α W T M x₀ k ω ∈ zeroLocus h
  | 0 => hx₀
  | k + 1 => expEMStep_mem_zeroLocus _ _ (expEMIterate_mem_zeroLocus T M hx₀ k)

private lemma measurable_expEMStep (hr : IsRegularZeroLocus h) (hαs : Measurable αs)
    (hαd : Measurable αd) (hα : ∀ j, Measurable (α j)) (δ : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin (n + m)) × (Fin d → ℝ) ↦ expEMStep h αs αd α δ q.2
      q.1) := by
  have heul : Measurable
      (fun q : EuclideanSpace ℝ (Fin (n + m)) × (Fin d → ℝ) ↦ expEMEulerVec αs αd α δ q.2 q.1) := by
    simp only [expEMEulerVec_apply]
    refine (((hαs.comp measurable_fst).add (hαd.comp measurable_fst)).const_smul δ).add
      (Finset.measurable_sum _ fun j _ ↦ ?_)
    exact ((measurable_pi_apply j).comp measurable_snd).smul ((hα j).comp measurable_fst)
  exact hr.measurable_geoExp.comp
    (measurable_fst.prodMk (hr.measurable_tangentProj.comp (measurable_fst.prodMk heul)))

/-- Filtration adaptedness of `expEMIterate` when the coefficients are Borel measurable. -/
theorem expEMIterate_stronglyMeasurable (hr : IsRegularZeroLocus h)
    (hαs : Measurable αs) (hα : ∀ j, Measurable (α j)) (hαd : Measurable (stratToItoDrift α))
    (T : ℝ≥0) (M : ℕ) (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hW : ∀ j, Adapted ℱ (W j)) :
    ∀ k : ℕ, StronglyMeasurable[ℱ (gridPt T M k)] (expEMIterate h αs α W T M x₀ k)
  | 0 => by rw [gridPt_zero]; rwa [show expEMIterate h αs α W T M x₀ 0 = x₀ from rfl]
  | k + 1 => by
    have ih := expEMIterate_stronglyMeasurable hr hαs hα hαd T M hx₀ hW k
    let _ : MeasurableSpace Ω := ℱ (gridPt T M (k + 1))
    have hle := ℱ.mono (gridPt_monotone T M (Nat.le_succ k))
    have hdw : Measurable (fun ω j ↦ W j (gridPt T M (k + 1)) ω - W j (gridPt T M k) ω) :=
      Measurable.of_eval fun j ↦
        (hW j (gridPt T M (k + 1))).sub ((hW j (gridPt T M k)).mono hle le_rfl)
    exact ((measurable_expEMStep hr hαs hαd hα (gridStep T M : ℝ)).comp
      ((ih.mono hle).measurable.prodMk hdw)).stronglyMeasurable

private lemma measurable_indicator_of_continuousOn (hr : IsRegularZeroLocus h)
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
      (hf : ContinuousOn f (zeroLocus h)) :
    Measurable ((zeroLocus h).indicator f) := by
  classical
  rw [show (zeroLocus h).indicator f = (zeroLocus h).piecewise f 0 by
    funext x; by_cases hx : x ∈ zeroLocus h <;> simp [Set.piecewise, hx]]
  exact ContinuousOn.measurable_piecewise hf continuous_zero.continuousOn
    hr.isClosed_zeroLocus.measurableSet

/-- Filtration adaptedness of `expEMIterate` under `HasCoeffLipschitz` and
`∀ ω, x₀ ω ∈ zeroLocus h` (requiring no global measurability outside `zeroLocus h`). -/
theorem expEMIterate_stronglyMeasurable_of_lipschitz (hr : IsRegularZeroLocus h)
    {L : ℝ} (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L) (T : ℝ≥0) (M : ℕ)
    (hx₀_mem : ∀ ω, x₀ ω ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hW : ∀ j, Adapted ℱ (W j)) :
    ∀ k : ℕ, StronglyMeasurable[ℱ (gridPt T M k)] (expEMIterate h αs α W T M x₀ k) := by
  let αs' := (zeroLocus h).indicator αs; let αd' := (zeroLocus h).indicator (stratToItoDrift α)
  let α' := fun j ↦ (zeroLocus h).indicator (α j)
  have hαs' := measurable_indicator_of_continuousOn hr hL.continuousOn_αs
  have hαd' := measurable_indicator_of_continuousOn hr hL.continuousOn_αd
  have hα' : ∀ j, Measurable (α' j) := fun j ↦
    measurable_indicator_of_continuousOn hr (hL.continuousOn_α j)
  intro k; induction k with
  | zero => rw [gridPt_zero]; rwa [show expEMIterate h αs α W T M x₀ 0 = x₀ from rfl]
  | succ k ih =>
    let _ : MeasurableSpace Ω := ℱ (gridPt T M (k + 1))
    have hle := ℱ.mono (gridPt_monotone T M (Nat.le_succ k))
    have hdw : Measurable (fun ω j ↦ W j (gridPt T M (k + 1)) ω - W j (gridPt T M k) ω) :=
      Measurable.of_eval fun j ↦
        (hW j (gridPt T M (k + 1))).sub ((hW j (gridPt T M k)).mono hle le_rfl)
    have heq : expEMIterate h αs α W T M x₀ (k + 1) =
        fun ω ↦ expEMStep h αs' αd' α' (gridStep T M : ℝ)
          (fun j ↦ W j (gridPt T M (k + 1)) ω - W j (gridPt T M k) ω)
          (expEMIterate h αs α W T M x₀ k ω) := funext fun ω ↦ by
      have hx_mem := expEMIterate_mem_zeroLocus (αs := αs) (α := α) (W := W) T M (hx₀_mem ω) k
      simp only [expEMIterate_succ, expEMStep_def, expEMTanVec_def, expEMEulerVec_apply,
        αs', αd', α', Set.indicator_of_mem hx_mem]
    rw [heq]; exact ((measurable_expEMStep hr hαs' hαd' hα' (gridStep T M : ℝ)).comp
      ((ih.mono hle).measurable.prodMk hdw)).stronglyMeasurable

/-- Piecewise-constant continuous-time Exp-EM trajectory `x̂(t)`. -/
def expEMPath {Ω : Type*} (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
      (W : Fin d → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (M : ℕ)
    (x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin (n + m)) :=
  expEMIterate h αs α W T M x₀ (gridIndex T M t) ω

theorem expEMPath_def (T : ℝ≥0) (M : ℕ) (t : ℝ≥0) (ω : Ω) :
    expEMPath h αs α W T M x₀ t ω = expEMIterate h αs α W T M x₀ (gridIndex T M t) ω := by rfl
theorem expEMPath_mem_zeroLocus (T : ℝ≥0) (M : ℕ) {ω : Ω} (hx₀ : x₀ ω ∈ zeroLocus h) (t : ℝ≥0) :
    expEMPath h αs α W T M x₀ t ω ∈ zeroLocus h :=
  expEMIterate_mem_zeroLocus T M hx₀ (gridIndex T M t)
theorem expEMPath_eq_iterate_of_mem_Ico {T : ℝ≥0} {M k : ℕ} (hT : 0 < T) (hM : 0 < M) (hk : k < M)
    {t : ℝ≥0} (ht : t ∈ Set.Ico (gridPt T M k) (gridPt T M (k + 1))) (ω : Ω) :
    expEMPath h αs α W T M x₀ t ω = expEMIterate h αs α W T M x₀ k ω := by
  rw [expEMPath_def, gridIndex_eq_of_mem_Ico hT hM hk ht]
@[simp] theorem expEMPath_zero_eq (T : ℝ≥0) (M : ℕ) (ω : Ω) :
    expEMPath h αs α W T M x₀ 0 ω = x₀ ω := by simp [expEMPath_def]
theorem expEMPath_self_eq {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M) (ω : Ω) :
    expEMPath h αs α W T M x₀ T ω = expEMIterate h αs α W T M x₀ M ω := by
  rw [expEMPath_def, gridIndex_self hT hM]

/-- Algorithm 1 (`alg:exp-eu`, `main.tex:253`) right-endpoint piecewise-constant Exp-EM
trajectory: `x₀` at `t = 0` and `x̂_m` on `((m - 1) δ, m δ]` for `1 ≤ m ≤ M`. -/
def expEMPathAlg1 {Ω : Type*} (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (W : Fin d → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (M : ℕ)
    (x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin (n + m)) :=
  expEMIterate h αs α W T M x₀ (gridRightIndex T M t) ω

theorem expEMPathAlg1_def (T : ℝ≥0) (M : ℕ) (t : ℝ≥0) (ω : Ω) :
    expEMPathAlg1 h αs α W T M x₀ t ω =
      expEMIterate h αs α W T M x₀ (gridRightIndex T M t) ω := by rfl

theorem expEMPathAlg1_mem_zeroLocus (T : ℝ≥0) (M : ℕ) {ω : Ω} (hx₀ : x₀ ω ∈ zeroLocus h)
    (t : ℝ≥0) :
    expEMPathAlg1 h αs α W T M x₀ t ω ∈ zeroLocus h :=
  expEMIterate_mem_zeroLocus T M hx₀ (gridRightIndex T M t)

theorem expEMPathAlg1_eq_iterate_of_mem_Ioc {T : ℝ≥0} {M k : ℕ} (hT : 0 < T) (hM : 0 < M)
    (hk : k < M) {t : ℝ≥0} (ht : t ∈ Set.Ioc (gridPt T M k) (gridPt T M (k + 1))) (ω : Ω) :
    expEMPathAlg1 h αs α W T M x₀ t ω = expEMIterate h αs α W T M x₀ (k + 1) ω := by
  rw [expEMPathAlg1_def, gridRightIndex_eq_of_mem_Ioc hT hM hk ht]

@[simp] theorem expEMPathAlg1_zero_eq (T : ℝ≥0) (M : ℕ) (ω : Ω) :
    expEMPathAlg1 h αs α W T M x₀ 0 ω = x₀ ω := by simp [expEMPathAlg1_def]

theorem expEMPathAlg1_self_eq {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M) (ω : Ω) :
    expEMPathAlg1 h αs α W T M x₀ T ω = expEMIterate h αs α W T M x₀ M ω := by
  rw [expEMPathAlg1_def, gridRightIndex_self hT hM]

/-- One-step geodesic distance bound `‖x̂_{k+1} - x̂_k‖ ≤ 2 C δ + C ∑_j |ΔW_j|` under
`HasCoeffBound`. -/
theorem norm_expEMIterate_succ_sub_le {C : ℝ}
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (T : ℝ≥0) (M : ℕ)
    {ω : Ω} (hx₀ : x₀ ω ∈ zeroLocus h) (k : ℕ) :
    ‖expEMIterate h αs α W T M x₀ (k + 1) ω - expEMIterate h αs α W T M x₀ k ω‖ ≤
      2 * C * (gridStep T M : ℝ) +
        C * ∑ j : Fin d, |W j (gridPt T M (k + 1)) ω - W j (gridPt T M k) ω| := by
  set xk := expEMIterate h αs α W T M x₀ k ω
  set ΔW : Fin d → ℝ := fun j ↦ W j (gridPt T M (k + 1)) ω - W j (gridPt T M k) ω
  have hxk : xk ∈ zeroLocus h := expEMIterate_mem_zeroLocus T M hx₀ k
  have hstep : ‖expEMIterate h αs α W T M x₀ (k + 1) ω - xk‖ ≤
      ‖expEMTanVec h αs (stratToItoDrift α) α (gridStep T M : ℝ) ΔW xk‖ := by
    rw [expEMIterate_succ, expEMStep_def, ← dist_eq_norm]
    exact dist_geoExp_le h xk _
  have htan : ‖expEMTanVec h αs (stratToItoDrift α) α (gridStep T M : ℝ) ΔW xk‖ ≤
      ‖expEMEulerVec αs (stratToItoDrift α) α (gridStep T M : ℝ) ΔW xk‖ :=
    norm_tangentProj_le h xk _
  have hδ : (0 : ℝ) ≤ (gridStep T M : ℝ) := NNReal.coe_nonneg _
  have heul : ‖expEMEulerVec αs (stratToItoDrift α) α (gridStep T M : ℝ) ΔW xk‖ ≤
      2 * C * (gridStep T M : ℝ) + C * ∑ j : Fin d, |ΔW j| := by
    rw [expEMEulerVec_apply]
    have h1 : ‖(gridStep T M : ℝ) • (αs xk + stratToItoDrift α xk)‖ ≤
        2 * C * (gridStep T M : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg hδ]
      have hsum : ‖αs xk + stratToItoDrift α xk‖ ≤ 2 * C :=
        (norm_add_le _ _).trans (by linarith [hC.norm_αs_le hxk, hC.norm_αd_le hxk])
      nlinarith
    have h2 : ‖∑ j : Fin d, ΔW j • α j xk‖ ≤ C * ∑ j : Fin d, |ΔW j| := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC.norm_α_le hxk j) (abs_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  exact hstep.trans (htan.trans heul)

/-- Pointwise comparison between Algorithm 1 (`expEMPathAlg1`) and Appendix C (`expEMPath`): on
`[0, T]`, either they coincide or `expEMPathAlg1` is one step ahead `x̂_{k+1} - x̂_k`. -/
theorem expEMPathAlg1_sub_expEMPath_eq_zero_or_succ {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) (ω : Ω) :
    expEMPathAlg1 h αs α W T M x₀ t ω = expEMPath h αs α W T M x₀ t ω ∨
      ∃ k < M, expEMPathAlg1 h αs α W T M x₀ t ω = expEMIterate h αs α W T M x₀ (k + 1) ω ∧
        expEMPath h αs α W T M x₀ t ω = expEMIterate h αs α W T M x₀ k ω := by
  rcases gridRightIndex_eq_gridIndex_or_succ hT hM ht with heq | ⟨hk, hsucc⟩
  · exact Or.inl (by simp only [expEMPathAlg1_def, expEMPath_def, heq])
  · exact Or.inr ⟨gridIndex T M t, hk,
      by simp only [expEMPathAlg1_def, hsucc], by simp only [expEMPath_def]⟩
end TimeGridAndExpEM

/-! ### 5. Auxiliary continuous interpolation `auxProcess` (`x_δ`) -/
section AuxiliaryProcess
variable {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
  {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
  {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}

/-- Continuous-time auxiliary process
`x_δ(t) = x₀ + ∫₀ᵗ (α_s + α_d)(x̂_s) ds + ∑_j ∫₀ᵗ α_j(x̂_s) dW_j`. -/
def auxProcess (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
      (ℱ : Filtration ℝ≥0 mΩ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P)
    (T : ℝ≥0) (M : ℕ) (x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ
      (Fin (n + m)) :=
  let xHat := expEMIterate h αs α W T M x₀
  WithLp.toLp 2 fun i ↦ x₀ ω i +
    (∫ s in Set.Ioc 0 t, simpleHolding (gridPt T M) M
      (fun k ω' ↦ (αs (xHat k ω') + stratToItoDrift α (xHat k ω')) i) s ω ∂nnvolume) +
    ∑ j : Fin d, (hW j).itoIntegral
      (simpleHolding (gridPt T M) M (fun k ω' ↦ α j (xHat k ω') i)) t ω

theorem auxProcess_def (T : ℝ≥0) (M : ℕ) :
    auxProcess h αs α ℱ W P hW T M x₀ = fun t ω ↦
      let xHat := expEMIterate h αs α W T M x₀
      WithLp.toLp 2 fun i ↦ x₀ ω i +
        (∫ s in Set.Ioc 0 t, simpleHolding (gridPt T M) M
          (fun k ω' ↦ (αs (xHat k ω') + stratToItoDrift α (xHat k ω')) i) s ω ∂nnvolume) +
        ∑ j : Fin d, (hW j).itoIntegral
          (simpleHolding (gridPt T M) M (fun k ω' ↦ α j (xHat k ω') i)) t ω := by rfl

@[simp, grind =] theorem auxProcess_apply (T : ℝ≥0) (M : ℕ) (t : ℝ≥0) (ω : Ω) (i : Fin (n + m)) :
    auxProcess h αs α ℱ W P hW T M x₀ t ω i = x₀ ω i +
      (∫ s in Set.Ioc 0 t, simpleHolding (gridPt T M) M
        (fun k ω' ↦ (αs (expEMIterate h αs α W T M x₀ k ω') +
          stratToItoDrift α (expEMIterate h αs α W T M x₀ k ω')) i) s ω ∂nnvolume) +
      ∑ j : Fin d, (hW j).itoIntegral
        (simpleHolding (gridPt T M) M
          (fun k ω' ↦ α j (expEMIterate h αs α W T M x₀ k ω') i)) t ω := by rfl

private lemma isMultiItoProcess_auxProcess_core [IsProbabilityMeasure P] {C : ℝ}
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (T : ℝ≥0) (M : ℕ)
    (hx₀_mem : ∀ ω, x₀ ω ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hsm_drift : ∀ i k, StronglyMeasurable[ℱ (gridPt T M k)]
      (fun ω ↦ (αs (expEMIterate h αs α W T M x₀ k ω) +
        stratToItoDrift α (expEMIterate h αs α W T M x₀ k ω)) i))
    (hsm_diff : ∀ i j k, StronglyMeasurable[ℱ (gridPt T M k)]
      (fun ω ↦ α j (expEMIterate h αs α W T M x₀ k ω) i)) :
    ∀ i : Fin (n + m), IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ auxProcess h αs α ℱ W P hW T M x₀ t ω i) (fun ω ↦ x₀ ω i)
      (simpleHolding (gridPt T M) M (fun k ω' ↦
        (αs (expEMIterate h αs α W T M x₀ k ω') +
          stratToItoDrift α (expEMIterate h αs α W T M x₀ k ω')) i))
      (fun j ↦ simpleHolding (gridPt T M) M (fun k ω' ↦
        α j (expEMIterate h αs α W T M x₀ k ω') i)) := by
  intro i; let xHat := expEMIterate h αs α W T M x₀
  let cd : ℕ → Ω → ℝ := fun k ω ↦ (αs (xHat k ω) + stratToItoDrift α (xHat k ω)) i
  let cb : Fin d → ℕ → Ω → ℝ := fun j k ω ↦ α j (xHat k ω) i
  let a := simpleHolding (gridPt T M) M cd
  let b : Fin d → ℝ≥0 → Ω → ℝ := fun j ↦ simpleHolding (gridPt T M) M (cb j)
  have hmem : ∀ k ω, xHat k ω ∈ zeroLocus h :=
    fun k ω ↦ expEMIterate_mem_zeroLocus T M (hx₀_mem ω) k
  have hcd_bd : ∀ k ω, |cd k ω| ≤ 2 * C := fun k ω ↦ by
    have hc := PiLp.norm_apply_le (αs (xHat k ω) + stratToItoDrift α (xHat k ω)) i
    have hn : ‖αs (xHat k ω) + stratToItoDrift α (xHat k ω)‖ ≤ 2 * C :=
      (norm_add_le _ _).trans (by linarith [hC.norm_αs_le (hmem k ω), hC.norm_αd_le (hmem k ω)])
    simpa only [cd, Real.norm_eq_abs] using hc.trans hn
  have hcb_bd : ∀ j k ω, |cb j k ω| ≤ C := fun j k ω ↦
    (PiLp.norm_apply_le (α j (xHat k ω)) i).trans (hC.norm_α_le (hmem k ω) j)
  have hx₀i_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ x₀ ω i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (n + m) ↦ ℝ) i).comp_stronglyMeasurable hx₀
  have hcd_lp : ∀ k, MemLp (cd k) 2 P := fun k ↦
    MemLp.of_bound ((hsm_drift i k).mono (ℱ.le _)).aestronglyMeasurable (2 * C)
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hcd_bd k ω)
  have hcb_lp : ∀ j k, MemLp (cb j k) 2 P := fun j k ↦
    MemLp.of_bound ((hsm_diff i j k).mono (ℱ.le _)).aestronglyMeasurable C
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hcb_bd j k ω)
  have ha_bi : BrownianIntegrable ℱ P a :=
    brownianIntegrable_simpleHolding (fun k _ ↦ hsm_drift i k) (fun k _ ↦ hcd_lp k)
  have hb_bi : ∀ j, BrownianIntegrable ℱ P (b j) := fun j ↦
    brownianIntegrable_simpleHolding (fun k _ ↦ hsm_diff i j k) (fun k _ ↦ hcb_lp j k)
  have hA_pred := isStronglyPredictable_integral_Ioc ha_bi.isStronglyPredictable
  have hx₀_sa : StronglyAdapted ℱ (fun _ ω ↦ x₀ ω i) := fun _ ↦ hx₀i_sm.mono (ℱ.mono bot_le)
  have hx₀_pred := hx₀_sa.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
  have hI_pred : IsStronglyPredictable ℱ (fun t ω ↦ ∑ j : Fin d, (hW j).itoIntegral (b j) t ω) := by
    have hrew : Function.uncurry (fun t ω ↦ ∑ j : Fin d, (hW j).itoIntegral (b j) t ω) =
        ∑ j : Fin d, Function.uncurry ((hW j).itoIntegral (b j)) := by funext ⟨t, ω⟩; simp
    change StronglyMeasurable[ℱ.predictable] _; rw [hrew]
    exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
      (hW j).isStronglyPredictable_itoIntegral (hW_cont j) (hb_bi j)
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ auxProcess h αs α ℱ W P hW T M x₀ t ω i) := by
    filter_upwards [ha_bi.locallyBrownianIntegrable.ae_integrableOn, ae_all_iff.mpr fun j ↦
      (hW j).ae_continuous_itoIntegral (hW_cont j) (hb_bi j)] with ω hωa hωb
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hωa)).add
      (continuous_finsetSum _ fun j _ ↦ hωb j)
  have hX_lp : ∀ t : ℝ≥0, MemLp (fun ω ↦ auxProcess h αs α ℱ W P hW T M x₀ t ω i) 2 P := fun t ↦ by
    have ha_bd : ∀ s ω, ‖a s ω‖ ≤ 2 * C := fun s ω ↦ by
      dsimp only [a]
      by_cases hs : s ∈ Set.Ioc (gridPt T M 0) (gridPt T M M)
      · obtain ⟨k, hk, hsk⟩ := exists_lt_mem_Ioc_of_mem_Ioc hs
        rw [simpleHolding_of_mem_Ioc ((gridPt_monotone T M).monotoneOn _) hk hsk]
        simpa only [Real.norm_eq_abs] using hcd_bd k ω
      · rw [simpleHolding_of_notMem_Ioc ((gridPt_monotone T M).monotoneOn _) hs, norm_zero]
        linarith [hC.pos]
    have hA_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) 2 P :=
      MemLp.of_bound ((hA_pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
        ((2 * C) * (t : ℝ)) (.of_forall fun ω ↦ by
          have hb := norm_setIntegral_le_of_norm_le_const (s := Set.Ioc 0 t) (μ := nnvolume)
            (C := 2 * C) (by rw [nnvolume_Ioc 0 t]; exact ENNReal.coe_lt_top) fun s _ ↦ ha_bd s ω
          rwa [Measure.real, nnvolume_Ioc 0 t, tsub_zero, ENNReal.coe_toReal] at hb)
    exact ((hx₀_lp i).add hA_lp).add
      (memLp_finsetSum Finset.univ fun j _ ↦ (hW j).memLp_itoIntegral (hW_cont j) (hb_bi j) t)
  rw [isMultiItoProcess_iff]
  exact ⟨hx₀i_sm, hx₀_lp i, (hx₀_pred.add hA_pred).add hI_pred, hX_cont, hX_lp,
    ha_bi, hb_bi, fun _ ↦ EventuallyEq.rfl⟩

/-- `auxProcess` coordinates are `IsMultiItoProcess` under Borel measurable bounded coefficients. -/
theorem isMultiItoProcess_auxProcess [IsProbabilityMeasure P] (hr : IsRegularZeroLocus h)
    (hαs : Measurable αs) (hα : ∀ j, Measurable (α j)) (hαd : Measurable (stratToItoDrift α))
    {C : ℝ} (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (T : ℝ≥0) (M : ℕ)
    (hx₀_mem : ∀ ω, x₀ ω ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    ∀ i : Fin (n + m), IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ auxProcess h αs α ℱ W P hW T M x₀ t ω i) (fun ω ↦ x₀ ω i)
      (simpleHolding (gridPt T M) M (fun k ω' ↦
        (αs (expEMIterate h αs α W T M x₀ k ω') +
          stratToItoDrift α (expEMIterate h αs α W T M x₀ k ω')) i))
      (fun j ↦ simpleHolding (gridPt T M) M (fun k ω' ↦
        α j (expEMIterate h αs α W T M x₀ k ω') i)) := by
  have hsm := expEMIterate_stronglyMeasurable hr hαs hα hαd T M hx₀ (fun j ↦ (hW j).adapted)
  exact isMultiItoProcess_auxProcess_core hC T M hx₀_mem hx₀ hx₀_lp hW_cont
    (fun i k ↦ ((PiLp.continuous_apply 2 (fun _ : Fin (n + m) ↦ ℝ) i).measurable.comp
      ((hαs.add hαd).comp (hsm k).measurable)).stronglyMeasurable)
    (fun i j k ↦ ((PiLp.continuous_apply 2 (fun _ : Fin (n + m) ↦ ℝ) i).measurable.comp
      ((hα j).comp (hsm k).measurable)).stronglyMeasurable)

private lemma stronglyMeasurable_comp_expEMIterate (hr : IsRegularZeroLocus h)
    {L : ℝ} (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L) (T : ℝ≥0) (M : ℕ)
    (hx₀_mem : ∀ ω, x₀ ω ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hW_ad : ∀ j, Adapted ℱ (W j))
      {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    (hf : ContinuousOn f (zeroLocus h)) (i : Fin (n + m)) (k : ℕ) :
    StronglyMeasurable[ℱ (gridPt T M k)] (fun ω ↦ f (expEMIterate h αs α W T M x₀ k ω) i) := by
  have hsm := expEMIterate_stronglyMeasurable_of_lipschitz hr hL T M hx₀_mem hx₀ hW_ad k
  have heq : (fun ω ↦ f (expEMIterate h αs α W T M x₀ k ω) i) =
      fun ω ↦ ((zeroLocus h).indicator f (expEMIterate h αs α W T M x₀ k ω)) i :=
    funext fun ω ↦ by rw [Set.indicator_of_mem (expEMIterate_mem_zeroLocus T M (hx₀_mem ω) k)]
  rw [heq]; exact ((PiLp.continuous_apply 2 (fun _ : Fin (n + m) ↦ ℝ) i).measurable.comp
    ((measurable_indicator_of_continuousOn hr hf).comp hsm.measurable)).stronglyMeasurable

/-- `auxProcess` coordinates are `IsMultiItoProcess` under `HasCoeffLipschitz` and `HasCoeffBound`.
-/
theorem isMultiItoProcess_auxProcess_of_lipschitz [IsProbabilityMeasure P]
    (hr : IsRegularZeroLocus h) {L C : ℝ} (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (T : ℝ≥0) (M : ℕ)
    (hx₀_mem : ∀ ω, x₀ ω ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    ∀ i : Fin (n + m), IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ auxProcess h αs α ℱ W P hW T M x₀ t ω i) (fun ω ↦ x₀ ω i)
      (simpleHolding (gridPt T M) M (fun k ω' ↦
        (αs (expEMIterate h αs α W T M x₀ k ω') +
          stratToItoDrift α (expEMIterate h αs α W T M x₀ k ω')) i))
      (fun j ↦ simpleHolding (gridPt T M) M (fun k ω' ↦
        α j (expEMIterate h αs α W T M x₀ k ω') i)) :=
  isMultiItoProcess_auxProcess_core hC T M hx₀_mem hx₀ hx₀_lp hW_cont
    (fun i k ↦ stronglyMeasurable_comp_expEMIterate hr hL T M hx₀_mem hx₀
      (fun j ↦ (hW j).adapted) (hL.continuousOn_αs.add hL.continuousOn_αd) i k)
    (fun i j k ↦ stronglyMeasurable_comp_expEMIterate hr hL T M hx₀_mem hx₀
      (fun j' ↦ (hW j').adapted) (hL.continuousOn_α j) i k)

/-- At time `0`, `auxProcess` agrees `P`-almost everywhere with `x₀`. -/
theorem auxProcess_zero_ae_eq [IsProbabilityMeasure P] (hr : IsRegularZeroLocus h) {L C : ℝ}
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (T : ℝ≥0) (M : ℕ)
    (hx₀_mem : ∀ ω, x₀ ω ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    auxProcess h αs α ℱ W P hW T M x₀ 0 =ᵐ[P] x₀ := by
  have hproc := isMultiItoProcess_auxProcess_of_lipschitz (hW := hW) hr hL hC T M hx₀_mem hx₀
    hx₀_lp hW_cont
  filter_upwards [ae_all_iff.mpr fun i ↦ (hproc i).zero_ae_eq hW_cont] with ω hω
  ext i; exact hω i

/-- Sample-path continuity of `auxProcess` (`P`-almost surely). -/
theorem auxProcess_ae_continuous [IsProbabilityMeasure P] (hr : IsRegularZeroLocus h) {L C : ℝ}
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (T : ℝ≥0) (M : ℕ)
    (hx₀_mem : ∀ ω, x₀ ω ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ auxProcess h αs α ℱ W P hW T M x₀ t ω) := by
  have hproc := isMultiItoProcess_auxProcess_of_lipschitz (hW := hW) hr hL hC T M hx₀_mem hx₀
    hx₀_lp hW_cont
  filter_upwards [ae_all_iff.mpr fun i ↦ (hproc i).ae_continuous_X] with ω hω
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (n + m) ↦ ℝ)).comp (continuous_pi hω)

private lemma setIntegral_simpleHolding_Ioc_sub {T : ℝ≥0} {M k : ℕ} (hk : k < M)
    (c : ℕ → Ω → ℝ) (ω : Ω) {t : ℝ≥0} (ht : t ∈ Set.Icc (gridPt T M k) (gridPt T M (k + 1))) :
    (∫ s in Set.Ioc 0 t, simpleHolding (gridPt T M) M c s ω ∂nnvolume) =
      (∫ s in Set.Ioc 0 (gridPt T M k), simpleHolding (gridPt T M) M c s ω ∂nnvolume) +
        ((t : ℝ) - (gridPt T M k : ℝ)) * c k ω := by
  let f : ℝ≥0 → ℝ := fun s ↦ simpleHolding (gridPt T M) M c s ω
  have hf_int : IntegrableOn f (Set.Ioc 0 t) nnvolume := by
    have heq : f = fun s ↦ ∑ j ∈ Finset.range M,
        (Set.Ioc (gridPt T M j) (gridPt T M (j + 1))).indicator (fun _ ↦ c j ω) s := by
      funext s; simp [f, simpleHolding_def]
    rw [heq]; refine integrable_finsetSum _ fun j _ ↦ ?_
    exact (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).indicator
      measurableSet_Ioc
  have hdisj : Disjoint (Set.Ioc 0 (gridPt T M k)) (Set.Ioc (gridPt T M k) t) :=
    Set.disjoint_left.2 fun _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ h1.not_gt h2
  have hsplit := setIntegral_union hdisj measurableSet_Ioc
    (hf_int.mono_set (Set.Ioc_subset_Ioc_right ht.1))
    (hf_int.mono_set (Set.Ioc_subset_Ioc_left zero_le))
  rw [Set.Ioc_union_Ioc_eq_Ioc zero_le ht.1] at hsplit
  have hcongr : ∫ s in Set.Ioc (gridPt T M k) t, f s ∂nnvolume =
      ∫ _ in Set.Ioc (gridPt T M k) t, c k ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      simpleHolding_of_mem_Ioc ((gridPt_monotone T M).monotoneOn _) hk ⟨hs.1, hs.2.trans ht.2⟩ ω
  rw [hsplit, hcongr, setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc,
    ENNReal.coe_toReal, NNReal.coe_sub ht.1]

private lemma auxProcess_step_formula_core [IsProbabilityMeasure P] {C : ℝ}
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (T : ℝ≥0) {M k : ℕ} (hk : k < M)
    (hx₀_mem : ∀ ω, x₀ ω ∈ zeroLocus h) (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hsm_diff : ∀ i j k', k' < M → StronglyMeasurable[ℱ (gridPt T M k')]
      (fun ω ↦ α j (expEMIterate h αs α W T M x₀ k' ω) i)) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (gridPt T M k) (gridPt T M (k + 1)),
      auxProcess h αs α ℱ W P hW T M x₀ t ω =
        auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M k) ω +
          ((t : ℝ) - (gridPt T M k : ℝ)) •
            (αs (expEMIterate h αs α W T M x₀ k ω) +
              stratToItoDrift α (expEMIterate h αs α W T M x₀ k ω)) +
          ∑ j : Fin d,
            (W j t ω - W j (gridPt T M k) ω) • α j (expEMIterate h αs α W T M x₀ k ω) := by
  let xHat := expEMIterate h αs α W T M x₀
  let cb : Fin (n + m) → Fin d → ℕ → Ω → ℝ := fun i j k' ω ↦ α j (xHat k' ω) i
  have hmem : ∀ k' ω, xHat k' ω ∈ zeroLocus h :=
    fun k' ω ↦ expEMIterate_mem_zeroLocus T M (hx₀_mem ω) k'
  have hcb_lp : ∀ i j k', k' < M → MemLp (cb i j k') 2 P := fun i j k' hk' ↦
    MemLp.of_bound ((hsm_diff i j k' hk').mono (ℱ.le _)).aestronglyMeasurable C
      (.of_forall fun ω ↦ by
        simpa only [cb, Real.norm_eq_abs] using
          (PiLp.norm_apply_le (α j (xHat k' ω)) i).trans (hC.norm_α_le (hmem k' ω) j))
  have hindist : ∀ i j, (hW j).itoIntegral (simpleHolding (gridPt T M) M (cb i j)) ≡ᵐ[P]
      simpleGains (gridPt T M) M (cb i j) (W j) := fun i j ↦
    (hW j).itoIntegral_simpleHolding_indist (hW_cont j) ((gridPt_monotone T M).monotoneOn _)
      (fun k' hk' ↦ hsm_diff i j k' hk') (fun k' hk' ↦ hcb_lp i j k' hk')
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hindist i j] with ω hω t ht
  ext i
  rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, auxProcess_apply,
    auxProcess_apply]
  have hdrift := setIntegral_simpleHolding_Ioc_sub hk
    (fun k' ω' ↦ (αs (xHat k' ω') + stratToItoDrift α (xHat k' ω')) i) ω ht
  have hstoch : ∑ j : Fin d, (hW j).itoIntegral (simpleHolding (gridPt T M) M (cb i j)) t ω =
      (∑ j : Fin d, (hW j).itoIntegral (simpleHolding (gridPt T M) M (cb i j)) (gridPt T M k) ω) +
      ∑ j : Fin d, (W j t ω - W j (gridPt T M k) ω) * α j (xHat k ω) i := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hω i j t, hω i j (gridPt T M k),
      simpleGains_of_mem_Icc ((gridPt_monotone T M).monotoneOn _) hk ht (W j) ω]
    dsimp [cb]; ring
  have hsum_i : (∑ j : Fin d, (W j t ω - W j (gridPt T M k) ω) • α j (xHat k ω)) i =
      ∑ j : Fin d, (W j t ω - W j (gridPt T M k) ω) * α j (xHat k ω) i := by
    change (EuclideanSpace.proj i)
      (∑ j : Fin d, (W j t ω - W j (gridPt T M k) ω) • α j (xHat k ω)) = _
    simp [map_sum, map_smul, smul_eq_mul]
  dsimp only [xHat, cb] at hdrift hstoch hsum_i
  rw [hsum_i, hdrift, hstoch]; ring

/-- Stepwise pathwise formula for `auxProcess` on `[t_k, t_{k+1}]` under measurable bounded
coefficients. -/
theorem auxProcess_step_formula [IsProbabilityMeasure P] (hr : IsRegularZeroLocus h)
    (hαs : Measurable αs) (hα : ∀ j, Measurable (α j)) (hαd : Measurable (stratToItoDrift α))
    {C : ℝ} (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (T : ℝ≥0) {M k : ℕ} (hk : k < M)
    (hx₀_mem : ∀ ω, x₀ ω ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (gridPt T M k) (gridPt T M (k + 1)),
      auxProcess h αs α ℱ W P hW T M x₀ t ω =
        auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M k) ω +
          ((t : ℝ) - (gridPt T M k : ℝ)) •
            (αs (expEMIterate h αs α W T M x₀ k ω) +
              stratToItoDrift α (expEMIterate h αs α W T M x₀ k ω)) +
          ∑ j : Fin d,
            (W j t ω - W j (gridPt T M k) ω) • α j (expEMIterate h αs α W T M x₀ k ω) := by
  have hsm := expEMIterate_stronglyMeasurable hr hαs hα hαd T M hx₀ (fun j ↦ (hW j).adapted)
  refine auxProcess_step_formula_core hC T hk hx₀_mem hW_cont fun i j k' _ ↦ ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin (n + m) ↦ ℝ) i).measurable.comp
    ((hα j).comp (hsm k').measurable)).stronglyMeasurable

/-- Stepwise pathwise formula for `auxProcess` on `[t_k, t_{k+1}]` under `HasCoeffLipschitz` and
`HasCoeffBound`. -/
theorem auxProcess_step_formula_of_lipschitz [IsProbabilityMeasure P] (hr : IsRegularZeroLocus h)
    {L C : ℝ} (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (T : ℝ≥0) {M k : ℕ} (hk : k < M)
    (hx₀_mem : ∀ ω, x₀ ω ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (gridPt T M k) (gridPt T M (k + 1)),
      auxProcess h αs α ℱ W P hW T M x₀ t ω =
        auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M k) ω +
          ((t : ℝ) - (gridPt T M k : ℝ)) •
            (αs (expEMIterate h αs α W T M x₀ k ω) +
              stratToItoDrift α (expEMIterate h αs α W T M x₀ k ω)) +
          ∑ j : Fin d,
            (W j t ω - W j (gridPt T M k) ω) • α j (expEMIterate h αs α W T M x₀ k ω) :=
  auxProcess_step_formula_core hC T hk hx₀_mem hW_cont fun i j k' _ ↦
    stronglyMeasurable_comp_expEMIterate hr hL T M hx₀_mem hx₀ (fun j' ↦ (hW j').adapted)
      (hL.continuousOn_α j) i k'

/-- One-step increment of `auxProcess` across `[t_k, t_{k+1}]` equals `expEMEulerVec` (`P`-a.s.
simultaneously for all `k < M`). -/
theorem auxProcess_gridPt_step [IsProbabilityMeasure P] (hr : IsRegularZeroLocus h) {L C : ℝ}
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (T : ℝ≥0) (M : ℕ)
    (hx₀_mem : ∀ ω, x₀ ω ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    ∀ᵐ ω ∂P, ∀ k < M,
      auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M (k + 1)) ω -
        auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M k) ω =
      expEMEulerVec αs (stratToItoDrift α) α (gridStep T M : ℝ)
        (fun j ↦ W j (gridPt T M (k + 1)) ω - W j (gridPt T M k) ω)
        (expEMIterate h αs α W T M x₀ k ω) := by
  have hstep : ∀ k : Fin M, ∀ᵐ ω ∂P,
      auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M (k.1 + 1)) ω -
        auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M k.1) ω =
      expEMEulerVec αs (stratToItoDrift α) α (gridStep T M : ℝ)
        (fun j ↦ W j (gridPt T M (k.1 + 1)) ω - W j (gridPt T M k.1) ω)
        (expEMIterate h αs α W T M x₀ k.1 ω) := fun k ↦ by
    filter_upwards [auxProcess_step_formula_of_lipschitz (hW := hW) hr hL hC T k.2 hx₀_mem hx₀
      hW_cont] with ω hω
    have hpt := hω (gridPt T M (k.1 + 1)) ⟨gridPt_monotone T M (Nat.le_succ _), le_rfl⟩
    rw [sub_eq_iff_eq_add', hpt, gridPt_add_one]
    simp only [NNReal.coe_add, add_sub_cancel_left, expEMEulerVec_apply]; abel
  filter_upwards [ae_all_iff.mpr hstep] with ω hω k hk
  exact hω ⟨k, hk⟩

end AuxiliaryProcess

end Papers.arxiv_2504_12631
