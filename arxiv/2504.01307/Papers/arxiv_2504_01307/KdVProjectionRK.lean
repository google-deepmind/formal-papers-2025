module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Shi, Bin Wang, Kai Liu, "A novel
   semi-analytical multiple invariants-preserving integrator for conservative PDEs",
   arXiv:2504.01307, https://arxiv.org/abs/2504.01307. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01307.KdVSemiAnalytical
public import Papers.arxiv_2504_01307.ProjectionIntegrator

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concrete KdV Multi-Invariant Projection Runge–Kutta Integrator

This module formalizes the concrete multi-invariant projection Runge–Kutta integrator for the
periodic Korteweg–de Vries (KdV) equation `u_t = α u u_x + ν u_{xxx}` on `SmoothPeriodic l`
(Section 4.1, lines 488–502, eq. (26) `\label{projmethod1}`) under standard Lean axioms,
together with a complete mathematical analysis of the consistency erratum in the printed form of
eq. (26).

## Main declarations

* `kdvDiscreteGradientSpan`, `kdvDiscreteGradientSpan_eq_discreteGradientSpan`,
  `kdvDiscreteGradientSpan_orthogonal_eq`: the concrete 3-generator discrete gradient span
  `Y(u^{k+1}, u^k) = span {1, (u^{k+1} + u^k)/2, (α/6)((u^{k+1})^2 + u^{k+1} u^k + (u^k)^2) +
  (ν/2)(u^{k+1}_{xx} + u^k_{xx})}` for the KdV mass, momentum, and energy invariants, proved
  equal to `discreteGradientSpan (kdvInvariantAVFDVDs α ν) uNext uCurr` with orthogonal complement
  `discreteTangentSpace (kdvInvariantAVFDVDs α ν) uNext uCurr`.
* `kdvDiscreteTangentProj`, `id_sub_kdvDiscreteTangentProj_eq_starProjection`: continuous
  orthogonal projection `𝓟(u^{k+1}, u^k) : SmoothPeriodic l →L[ℝ] SmoothPeriodic l` onto the KdV
  discrete tangent space, with `I - 𝓟(u^{k+1}, u^k)` equal to the orthogonal projection onto
  `kdvDiscreteGradientSpan α ν uNext uCurr`.
* `IsKdVProjectionStep`, `IsKdVProjectionRKStep`, `IsKdVProjectionRK4Step`: concrete KdV
  multi-invariant projection integrator, `s`-stage projection Runge–Kutta integrator, and
  classical 4th-order projection RK4 integrator, with exact single-step and multi-step simultaneous
  conservation of `kdvMass l`, `kdvMomentum l`, and `kdvEnergy l α ν`.
* `kdvProjectionLocalDefect`, `norm_kdvProjectionLocalDefect_le_along_classicalKdV`,
  `kdvProjectionLocalDefect_isBigO_pow_along_classicalKdV`: quantitative and asymptotic `=O[𝓝 0]`
  order-`p` local accuracy preservation along any smooth `2l`-periodic classical KdV solution.
* `IsPrintedKdVProjectionStep`, `printedKdVProjectionDefect`, `cosKdVWave`,
  `not_printedKdVProjectionDefect_cosKdVWave_isBigO_sq`: formalization of the literal printed
  eq. (26) update containing an extraneous factor `h`, proving that it still preserves mass,
  momentum, and energy while failing first-order consistency (`O(h^2)`) on `SmoothPeriodic Real.pi`
  for `α = 0`, `ν = -1`, `u(t, x) = cos(x + t)`, and the exact flow `transportShift`.

## Source correspondence

* Section 4.1 (`\label{sec:KdV}`, lines 488–502): `kdvDiscreteGradientSpan`,
  `kdvDiscreteTangentProj`, `IsKdVProjectionStep`, `IsKdVProjectionRKStep`,
  `IsKdVProjectionRK4Step`, simultaneous mass/momentum/energy conservation, and order-`p` local
  accuracy preservation.
* Section 4.1, eq. (26) (`\label{projmethod1}`, lines 491–493): `IsPrintedKdVProjectionStep`,
  `printedKdVProjectionDefect`, and the `SmoothPeriodic Real.pi` consistency counterexample.

## Formalization Notes

* Section 4.1, eq. (26) (`\label{projmethod1}`, lines 491–493 of `arXiv:2504.01307v2`) prints
  `u^{k+1}(x) = u^k(x) + h 𝓟(u^{k+1}(x), u^k(x))(ψ_h(u^k(x)) - u^k(x))` with an extraneous step-size
  factor `h` in front of `𝓟(u^{k+1}, u^k)(ψ_h(u^k) - u^k)` (cf. eq. (13) `\label{projmethod2}`,
  where `𝓟` already acts on the full step increment `ψ_h(u^k) - u^k = O(h)`). Because
  `u^{k+1} - u^k = h • 𝓟(u^{k+1}, u^k)(ψ_h(u^k) - u^k)` still lies in the discrete tangent space
  `T_{(u^{k+1}, u^k)} M`, the printed formula still conserves `kdvMass`, `kdvMomentum`, and
  `kdvEnergy` (`IsPrintedKdVProjectionStep.invariants_eq`), but multiplying an `O(h)` increment by
  `h` introduces an `O(h)` local defect `(1 - h) • (u(t + h) - u(t))` even when `ψ_h` is the
  exact flow. On `SmoothPeriodic Real.pi` with `α = 0`, `ν = -1`, the exact periodic KdV wave
  `u(t, x) = cos(x + t)`, and the exact one-step flow `transportShift`, the local truncation defect
  of the printed formula fails to be `O(h^2)` as `h → 0`
  (`not_printedKdVProjectionDefect_cosKdVWave_isBigO_sq`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace Interval

namespace Papers.arxiv_2504_01307

/-! ### Concrete 3-generator discrete gradient span and tangent projection for KdV -/

section KdVDiscreteProjection

variable {l : ℝ}

/-- Concrete 3-generator discrete gradient subspace
`Y(uNext, uCurr) = span {1, (uNext + uCurr) / 2, (α / 6)(uNext² + uNext uCurr + uCurr²) +
(ν / 2)(uNext_{xx} + uCurr_{xx})}` spanned by the AVF discrete variational derivatives of the KdV
mass, momentum, and energy functionals (Section 4.1, lines 497–500). -/
@[expose] noncomputable def kdvDiscreteGradientSpan (α ν : ℝ) (uNext uCurr : SmoothPeriodic l) :
    Submodule ℝ (SmoothPeriodic l) :=
  Submodule.span ℝ
    ({1, (1 / 2 : ℝ) • (uNext + uCurr),
      (α / 6) • (uNext ^ 2 + uNext * uCurr + uCurr ^ 2) +
        (ν / 2) •
          (SmoothPeriodic.iteratedSpatialDeriv 2 uNext +
            SmoothPeriodic.iteratedSpatialDeriv 2 uCurr)} : Set (SmoothPeriodic l))

/-- Unfolding identity for `kdvDiscreteGradientSpan`. -/
theorem kdvDiscreteGradientSpan_def (α ν : ℝ) (uNext uCurr : SmoothPeriodic l) :
    kdvDiscreteGradientSpan α ν uNext uCurr =
      Submodule.span ℝ
        ({1, (1 / 2 : ℝ) • (uNext + uCurr),
          (α / 6) • (uNext ^ 2 + uNext * uCurr + uCurr ^ 2) +
            (ν / 2) •
              (SmoothPeriodic.iteratedSpatialDeriv 2 uNext +
                SmoothPeriodic.iteratedSpatialDeriv 2 uCurr)} : Set (SmoothPeriodic l)) := rfl

/-- Identification of the explicit 3-generator subspace `kdvDiscreteGradientSpan α ν uNext uCurr`
with `discreteGradientSpan (kdvInvariantAVFDVDs α ν) uNext uCurr`. -/
theorem kdvDiscreteGradientSpan_eq_discreteGradientSpan [Fact (0 < l)] (α ν : ℝ)
    (uNext uCurr : SmoothPeriodic l) :
    kdvDiscreteGradientSpan α ν uNext uCurr =
      discreteGradientSpan (kdvInvariantAVFDVDs α ν) uNext uCurr := by
  rw [kdvDiscreteGradientSpan_def, discreteGradientSpan_def]
  congr 1; ext w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- Membership characterization for `kdvDiscreteGradientSpan`. -/
@[simp, grind =]
theorem mem_kdvDiscreteGradientSpan_iff [Fact (0 < l)] {α ν : ℝ}
    {uNext uCurr w : SmoothPeriodic l} :
    w ∈ kdvDiscreteGradientSpan α ν uNext uCurr ↔
      w ∈ discreteGradientSpan (kdvInvariantAVFDVDs α ν) uNext uCurr := by
  rw [kdvDiscreteGradientSpan_eq_discreteGradientSpan]

/-- Symmetry `Y(uNext, uCurr) = Y(uCurr, uNext)` of the concrete KdV discrete gradient span. -/
theorem kdvDiscreteGradientSpan_symm [Fact (0 < l)] (α ν : ℝ) (uNext uCurr : SmoothPeriodic l) :
    kdvDiscreteGradientSpan α ν uNext uCurr = kdvDiscreteGradientSpan α ν uCurr uNext := by
  simp only [kdvDiscreteGradientSpan_eq_discreteGradientSpan]
  exact discreteGradientSpan_symm (isSymmetricDVD_kdvInvariantAVFDVDs α ν) uNext uCurr

/-- The orthogonal complement of `kdvDiscreteGradientSpan α ν uNext uCurr` in `SmoothPeriodic l`
coincides with `discreteTangentSpace (kdvInvariantAVFDVDs α ν) uNext uCurr`. -/
theorem kdvDiscreteGradientSpan_orthogonal_eq [Fact (0 < l)] (α ν : ℝ)
    (uNext uCurr : SmoothPeriodic l) :
    (kdvDiscreteGradientSpan α ν uNext uCurr)ᗮ =
      discreteTangentSpace (kdvInvariantAVFDVDs α ν) uNext uCurr := by
  rw [kdvDiscreteGradientSpan_eq_discreteGradientSpan, discreteTangentSpace_eq_orthogonal]

/-- Finite-dimensionality of `kdvDiscreteGradientSpan α ν uNext uCurr` over `ℝ`. -/
instance instFiniteDimensionalKdVDiscreteGradientSpan [Fact (0 < l)] (α ν : ℝ)
    (uNext uCurr : SmoothPeriodic l) :
    FiniteDimensional ℝ (kdvDiscreteGradientSpan α ν uNext uCurr) := by
  rw [kdvDiscreteGradientSpan_eq_discreteGradientSpan]; infer_instance

/-- Completeness of `kdvDiscreteGradientSpan α ν uNext uCurr`. -/
instance instCompleteSpaceKdVDiscreteGradientSpan [Fact (0 < l)] (α ν : ℝ)
    (uNext uCurr : SmoothPeriodic l) :
    CompleteSpace (kdvDiscreteGradientSpan α ν uNext uCurr) :=
  FiniteDimensional.completeSpace ℝ _

/-- Existence of orthogonal projection onto `kdvDiscreteGradientSpan α ν uNext uCurr`. -/
instance instHasOrthogonalProjectionKdVDiscreteGradientSpan [Fact (0 < l)] (α ν : ℝ)
    (uNext uCurr : SmoothPeriodic l) :
    (kdvDiscreteGradientSpan α ν uNext uCurr).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

private theorem submodule_starProjection_congr {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {U V : Submodule ℝ F}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h; rfl

/-- Concrete continuous orthogonal projection `𝓟(uNext, uCurr) : SmoothPeriodic l →L[ℝ]
SmoothPeriodic l` onto the discrete tangent space of the three KdV invariants (Section 4.1,
lines 494–496). -/
@[expose] noncomputable def kdvDiscreteTangentProj [Fact (0 < l)] (α ν : ℝ)
    (uNext uCurr : SmoothPeriodic l) : SmoothPeriodic l →L[ℝ] SmoothPeriodic l :=
  discreteTangentProj (kdvInvariantAVFDVDs α ν) uNext uCurr

/-- Unfolding identity for `kdvDiscreteTangentProj`. -/
theorem kdvDiscreteTangentProj_def [Fact (0 < l)] (α ν : ℝ)
    (uNext uCurr : SmoothPeriodic l) :
    kdvDiscreteTangentProj α ν uNext uCurr =
      discreteTangentProj (kdvInvariantAVFDVDs α ν) uNext uCurr := rfl

/-- Application identity for `kdvDiscreteTangentProj`. -/
@[simp, grind =]
theorem kdvDiscreteTangentProj_apply [Fact (0 < l)] (α ν : ℝ)
    (uNext uCurr z : SmoothPeriodic l) :
    kdvDiscreteTangentProj α ν uNext uCurr z =
      discreteTangentProj (kdvInvariantAVFDVDs α ν) uNext uCurr z := rfl

/-- Complementary projection identity `I - 𝓟(uNext, uCurr) = 𝓟_Y` onto
`kdvDiscreteGradientSpan α ν uNext uCurr` (Section 4.1, lines 495–496). -/
theorem id_sub_kdvDiscreteTangentProj_eq_starProjection [Fact (0 < l)] (α ν : ℝ)
    (uNext uCurr : SmoothPeriodic l) :
    ContinuousLinearMap.id ℝ (SmoothPeriodic l) - kdvDiscreteTangentProj α ν uNext uCurr =
      (kdvDiscreteGradientSpan α ν uNext uCurr).starProjection := by
  rw [kdvDiscreteTangentProj_def, id_sub_discreteTangentProj_eq_starProjection]
  exact submodule_starProjection_congr
    (kdvDiscreteGradientSpan_eq_discreteGradientSpan α ν uNext uCurr).symm

/-- Symmetry `𝓟(uNext, uCurr) = 𝓟(uCurr, uNext)` of the concrete KdV discrete tangent projection.
-/
theorem kdvDiscreteTangentProj_symm [Fact (0 < l)] (α ν : ℝ)
    (uNext uCurr : SmoothPeriodic l) :
    kdvDiscreteTangentProj α ν uNext uCurr = kdvDiscreteTangentProj α ν uCurr uNext :=
  discreteTangentProj_symm (isSymmetricDVD_kdvInvariantAVFDVDs α ν) uNext uCurr

end KdVDiscreteProjection

/-! ### Concrete KdV multi-invariant projection integrators and conservation laws -/

section KdVProjectionIntegrators

variable {l : ℝ}

/-- Single step of the concrete KdV multi-invariant projection integrator driven by an underlying
one-step map `ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l`:
`u^{k+1} = u^k + 𝓟(u^{k+1}, u^k)(ψ_h(u^k) - u^k)`. -/
@[expose] def IsKdVProjectionStep [Fact (0 < l)] (α ν : ℝ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (h : ℝ)
    (uCurr uNext : SmoothPeriodic l) : Prop :=
  IsProjectionStep (kdvInvariantAVFDVDs α ν) ψ h uCurr uNext

/-- Unfolding identity for `IsKdVProjectionStep`. -/
theorem isKdVProjectionStep_def [Fact (0 < l)] (α ν : ℝ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (h : ℝ)
    (uCurr uNext : SmoothPeriodic l) :
    IsKdVProjectionStep α ν ψ h uCurr uNext =
      IsProjectionStep (kdvInvariantAVFDVDs α ν) ψ h uCurr uNext := rfl

/-- Characterization of `IsKdVProjectionStep`. -/
@[simp, grind =]
theorem isKdVProjectionStep_iff [Fact (0 < l)] {α ν : ℝ}
    {ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l} {h : ℝ}
    {uCurr uNext : SmoothPeriodic l} :
    IsKdVProjectionStep α ν ψ h uCurr uNext ↔
      uNext = uCurr + kdvDiscreteTangentProj α ν uNext uCurr (ψ h uCurr - uCurr) :=
  isProjectionStep_iff

/-- Exact single-step simultaneous conservation of mass, momentum, and energy by
`IsKdVProjectionStep`. -/
theorem IsKdVProjectionStep.invariants_eq [Fact (0 < l)] {α ν : ℝ}
    {ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l} {h : ℝ}
    {uCurr uNext : SmoothPeriodic l} (hstep : IsKdVProjectionStep α ν ψ h uCurr uNext) :
    kdvMass l uNext = kdvMass l uCurr ∧
      kdvMomentum l uNext = kdvMomentum l uCurr ∧
      kdvEnergy l α ν uNext = kdvEnergy l α ν uCurr := by
  have hcons := IsProjectionStep.invariants_eq
    (isDiscreteVariationalDeriv_kdvInvariantAVFDVDs α ν) hstep
  exact ⟨hcons 0, hcons 1, hcons 2⟩

/-- Exact multi-step simultaneous conservation of mass, momentum, and energy along any trajectory
of `IsKdVProjectionStep`. -/
theorem isKdVProjectionStep_invariants_eq_initial [Fact (0 < l)] {α ν : ℝ}
    {ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l} {hs : ℕ → ℝ}
    {u : ℕ → SmoothPeriodic l}
    (hsteps : ∀ k : ℕ, IsKdVProjectionStep α ν ψ (hs k) (u k) (u (k + 1))) (k : ℕ) :
    kdvMass l (u k) = kdvMass l (u 0) ∧
      kdvMomentum l (u k) = kdvMomentum l (u 0) ∧
      kdvEnergy l α ν (u k) = kdvEnergy l α ν (u 0) := by
  have hcons := isProjectionStep_invariants_eq_initial
    (isDiscreteVariationalDeriv_kdvInvariantAVFDVDs α ν) hsteps k
  exact ⟨hcons 0, hcons 1, hcons 2⟩

/-- Single step of the concrete `s`-stage KdV multi-invariant projection Runge–Kutta integrator
with Butcher tableau `T` (Section 4.1, lines 490–501). -/
@[expose] def IsKdVProjectionRKStep [Fact (0 < l)] {s : ℕ} (α ν : ℝ) (T : ButcherTableau s)
    (h : ℝ) (uCurr uNext : SmoothPeriodic l) : Prop :=
  IsProjectionRKStep (kdvInvariantAVFDVDs α ν) T (kdvVectorField α ν) h uCurr uNext

/-- Unfolding identity for `IsKdVProjectionRKStep`. -/
theorem isKdVProjectionRKStep_def [Fact (0 < l)] {s : ℕ} (α ν : ℝ) (T : ButcherTableau s)
    (h : ℝ) (uCurr uNext : SmoothPeriodic l) :
    IsKdVProjectionRKStep α ν T h uCurr uNext =
      IsProjectionRKStep (kdvInvariantAVFDVDs α ν) T (kdvVectorField α ν) h uCurr uNext := rfl

/-- Characterization of `IsKdVProjectionRKStep`. -/
@[simp, grind =]
theorem isKdVProjectionRKStep_iff [Fact (0 < l)] {s : ℕ} {α ν : ℝ}
    {T : ButcherTableau s} {h : ℝ} {uCurr uNext : SmoothPeriodic l} :
    IsKdVProjectionRKStep α ν T h uCurr uNext ↔
      ∃ U : Fin s → SmoothPeriodic l,
        T.IsStageSolution (kdvVectorField α ν) h uCurr U ∧
          uNext = uCurr + h • kdvDiscreteTangentProj α ν uNext uCurr
            (∑ i : Fin s, T.weights i • kdvVectorField α ν (U i)) :=
  isProjectionRKStep_iff

/-- Equivalence of `IsKdVProjectionRKStep` with `IsKdVProjectionStep` driven by
`T.explicitStep (kdvVectorField α ν)` whenever `T` is explicit. -/
theorem isKdVProjectionRKStep_iff_isKdVProjectionStep_explicitStep [Fact (0 < l)]
    {s : ℕ} {α ν : ℝ} {T : ButcherTableau s} (hT : T.IsExplicit) (h : ℝ)
    (uCurr uNext : SmoothPeriodic l) :
    IsKdVProjectionRKStep α ν T h uCurr uNext ↔
      IsKdVProjectionStep α ν (T.explicitStep (kdvVectorField α ν)) h uCurr uNext :=
  isProjectionRKStep_iff_isProjectionStep_explicitStep hT (kdvVectorField α ν) h uCurr uNext

/-- Exact single-step simultaneous conservation of mass, momentum, and energy by
`IsKdVProjectionRKStep`. -/
theorem IsKdVProjectionRKStep.invariants_eq [Fact (0 < l)] {s : ℕ} {α ν : ℝ}
    {T : ButcherTableau s} {h : ℝ} {uCurr uNext : SmoothPeriodic l}
    (hstep : IsKdVProjectionRKStep α ν T h uCurr uNext) :
    kdvMass l uNext = kdvMass l uCurr ∧
      kdvMomentum l uNext = kdvMomentum l uCurr ∧
      kdvEnergy l α ν uNext = kdvEnergy l α ν uCurr := by
  have hcons := IsProjectionRKStep.invariants_eq
    (isDiscreteVariationalDeriv_kdvInvariantAVFDVDs α ν) hstep
  exact ⟨hcons 0, hcons 1, hcons 2⟩

/-- Exact multi-step simultaneous conservation of mass, momentum, and energy along any trajectory
of `IsKdVProjectionRKStep`. -/
theorem isKdVProjectionRKStep_invariants_eq_initial [Fact (0 < l)] {s : ℕ} {α ν : ℝ}
    {T : ButcherTableau s} {hs : ℕ → ℝ} {u : ℕ → SmoothPeriodic l}
    (hsteps : ∀ k : ℕ, IsKdVProjectionRKStep α ν T (hs k) (u k) (u (k + 1))) (k : ℕ) :
    kdvMass l (u k) = kdvMass l (u 0) ∧
      kdvMomentum l (u k) = kdvMomentum l (u 0) ∧
      kdvEnergy l α ν (u k) = kdvEnergy l α ν (u 0) := by
  have hcons := isProjectionRKStep_invariants_eq_initial
    (isDiscreteVariationalDeriv_kdvInvariantAVFDVDs α ν) hsteps k
  exact ⟨hcons 0, hcons 1, hcons 2⟩

/-- Single step of the classical 4-stage 4th-order KdV multi-invariant projection Runge–Kutta
integrator (`classicalRK4Tableau`). -/
@[expose] def IsKdVProjectionRK4Step [Fact (0 < l)] (α ν h : ℝ)
    (uCurr uNext : SmoothPeriodic l) : Prop :=
  IsKdVProjectionRKStep α ν classicalRK4Tableau h uCurr uNext

/-- Unfolding identity for `IsKdVProjectionRK4Step`. -/
theorem isKdVProjectionRK4Step_def [Fact (0 < l)] (α ν h : ℝ)
    (uCurr uNext : SmoothPeriodic l) :
    IsKdVProjectionRK4Step α ν h uCurr uNext =
      IsKdVProjectionRKStep α ν classicalRK4Tableau h uCurr uNext := rfl

/-- Characterization of `IsKdVProjectionRK4Step` as `IsKdVProjectionStep` driven by
`classicalRK4Tableau.explicitStep (kdvVectorField α ν)`. -/
@[simp, grind =]
theorem isKdVProjectionRK4Step_iff [Fact (0 < l)] {α ν h : ℝ}
    {uCurr uNext : SmoothPeriodic l} :
    IsKdVProjectionRK4Step α ν h uCurr uNext ↔
      IsKdVProjectionStep α ν
        (classicalRK4Tableau.explicitStep (kdvVectorField α ν)) h uCurr uNext :=
  isKdVProjectionRKStep_iff_isKdVProjectionStep_explicitStep classicalRK4Tableau_isExplicit h
    uCurr uNext

/-- Exact single-step simultaneous conservation of mass, momentum, and energy by
`IsKdVProjectionRK4Step`. -/
theorem IsKdVProjectionRK4Step.invariants_eq [Fact (0 < l)] {α ν h : ℝ}
    {uCurr uNext : SmoothPeriodic l} (hstep : IsKdVProjectionRK4Step α ν h uCurr uNext) :
    kdvMass l uNext = kdvMass l uCurr ∧
      kdvMomentum l uNext = kdvMomentum l uCurr ∧
      kdvEnergy l α ν uNext = kdvEnergy l α ν uCurr :=
  IsKdVProjectionRKStep.invariants_eq hstep

/-- Exact multi-step simultaneous conservation of mass, momentum, and energy along any trajectory
of `IsKdVProjectionRK4Step`. -/
theorem isKdVProjectionRK4Step_invariants_eq_initial [Fact (0 < l)] {α ν : ℝ}
    {hs : ℕ → ℝ} {u : ℕ → SmoothPeriodic l}
    (hsteps : ∀ k : ℕ, IsKdVProjectionRK4Step α ν (hs k) (u k) (u (k + 1))) (k : ℕ) :
    kdvMass l (u k) = kdvMass l (u 0) ∧
      kdvMomentum l (u k) = kdvMomentum l (u 0) ∧
      kdvEnergy l α ν (u k) = kdvEnergy l α ν (u 0) :=
  isKdVProjectionRKStep_invariants_eq_initial hsteps k

end KdVProjectionIntegrators

/-! ### Order-`p` local accuracy preservation along classical periodic KdV solutions -/

section KdVOrderAccuracy

variable {l : ℝ}

/-- Local truncation defect
`u(t + h) - u(t) - 𝓟(u(t + h), u(t))(ψ_h(u(t)) - u(t))` of the KdV multi-invariant projection
integrator along a trajectory `u : ℝ → SmoothPeriodic l`. -/
@[expose] noncomputable def kdvProjectionLocalDefect [Fact (0 < l)] (α ν : ℝ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (u : ℝ → SmoothPeriodic l)
    (t h : ℝ) : SmoothPeriodic l :=
  projectionLocalDefect (kdvInvariantAVFDVDs α ν) ψ u t h

/-- Unfolding identity for `kdvProjectionLocalDefect`. -/
theorem kdvProjectionLocalDefect_def [Fact (0 < l)] (α ν : ℝ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (u : ℝ → SmoothPeriodic l)
    (t h : ℝ) :
    kdvProjectionLocalDefect α ν ψ u t h =
      projectionLocalDefect (kdvInvariantAVFDVDs α ν) ψ u t h := rfl

/-- Evaluation identity for `kdvProjectionLocalDefect`. -/
@[simp, grind =]
theorem kdvProjectionLocalDefect_apply [Fact (0 < l)] (α ν : ℝ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (u : ℝ → SmoothPeriodic l)
    (t h : ℝ) :
    kdvProjectionLocalDefect α ν ψ u t h =
      u (t + h) - u t - kdvDiscreteTangentProj α ν (u (t + h)) (u t) (ψ h (u t) - u t) :=
  projectionLocalDefect_apply (kdvInvariantAVFDVDs α ν) ψ u t h

private theorem kdvInvariants_eq_along_classicalKdV {l α ν : ℝ} {U : ℝ × ℝ → ℝ}
    (hU_smooth : ContDiff ℝ ∞ U) (hU_per : ∀ t : ℝ, Function.Periodic (fun x ↦ U (t, x)) (2 * l))
    (hU_sol : PaperLib.PDE.IsKdVSolution (-ν) (-α) (fun t x ↦ U (t, x))) (t₁ t₂ : ℝ) (i : Fin 3) :
    let u : ℝ → SmoothPeriodic l := fun t ↦
      ⟨fun x ↦ U (t, x), hU_smooth.comp (contDiff_const.prodMk contDiff_id), hU_per t⟩
    kdvInvariants l α ν i (u t₁) = kdvInvariants l α ν i (u t₂) := by
  intro u
  have hcons := kdv_invariants_eq_along_classicalKdV (l := l) (α := α) (ν := ν)
    hU_smooth hU_per hU_sol t₁ t₂
  fin_cases i
  · exact hcons.1
  · exact hcons.2.1
  · exact hcons.2.2

/-- Quantitative `1`-contraction bound on the KdV projection local truncation defect along any
smooth `2l`-periodic classical KdV solution `U : ℝ × ℝ → ℝ`. -/
theorem norm_kdvProjectionLocalDefect_le_along_classicalKdV [Fact (0 < l)] {α ν : ℝ}
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) {U : ℝ × ℝ → ℝ}
    (hU_smooth : ContDiff ℝ ∞ U) (hU_per : ∀ t : ℝ, Function.Periodic (fun x ↦ U (t, x)) (2 * l))
    (hU_sol : PaperLib.PDE.IsKdVSolution (-ν) (-α) (fun t x ↦ U (t, x))) (t h : ℝ) :
    let u : ℝ → SmoothPeriodic l := fun τ ↦
      ⟨fun x ↦ U (τ, x), hU_smooth.comp (contDiff_const.prodMk contDiff_id), hU_per τ⟩
    ‖kdvProjectionLocalDefect α ν ψ u t h‖ ≤ ‖u (t + h) - ψ h (u t)‖ := by
  intro u
  exact norm_projectionLocalDefect_le ψ (isDiscreteVariationalDeriv_kdvInvariantAVFDVDs α ν)
    (kdvInvariants_eq_along_classicalKdV hU_smooth hU_per hU_sol (t + h) t)

/-- Order-`p` local accuracy preservation (`=O[𝓝 0] (fun h ↦ h ^ (p + 1))`) of the KdV
multi-invariant projection integrator along any smooth `2l`-periodic classical KdV solution
`U : ℝ × ℝ → ℝ`. -/
theorem kdvProjectionLocalDefect_isBigO_pow_along_classicalKdV [Fact (0 < l)] {α ν : ℝ}
    {ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l} {U : ℝ × ℝ → ℝ}
    (hU_smooth : ContDiff ℝ ∞ U) (hU_per : ∀ t : ℝ, Function.Periodic (fun x ↦ U (t, x)) (2 * l))
    (hU_sol : PaperLib.PDE.IsKdVSolution (-ν) (-α) (fun t x ↦ U (t, x))) {t : ℝ} {p : ℕ}
    (hord :
      let u : ℝ → SmoothPeriodic l := fun τ ↦
        ⟨fun x ↦ U (τ, x), hU_smooth.comp (contDiff_const.prodMk contDiff_id), hU_per τ⟩
      (fun h : ℝ ↦ u (t + h) - ψ h (u t)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1))) :
    let u : ℝ → SmoothPeriodic l := fun τ ↦
      ⟨fun x ↦ U (τ, x), hU_smooth.comp (contDiff_const.prodMk contDiff_id), hU_per τ⟩
    (fun h : ℝ ↦ kdvProjectionLocalDefect α ν ψ u t h) =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1)) := by
  intro u
  exact projectionLocalDefect_isBigO_pow (isDiscreteVariationalDeriv_kdvInvariantAVFDVDs α ν)
    (Eventually.of_forall fun h ↦
      kdvInvariants_eq_along_classicalKdV hU_smooth hU_per hU_sol (t + h) t)
    hord

end KdVOrderAccuracy

/-! ### Errata 2A: Eq. (26) (`\label{projmethod1}`, line 492) consistency analysis -/

section PrintedEq26Erratum

variable {l : ℝ}

/-- Literal printed update in eq. (26) (`\label{projmethod1}`, Section 4.1, line 492 of
`arXiv:2504.01307v2`), which contains an extraneous factor `h` multiplying
`𝓟(u^{k+1}, u^k)(ψ_h(u^k) - u^k)`:
`u^{k+1} = u^k + h • 𝓟(u^{k+1}, u^k)(ψ_h(u^k) - u^k)`. -/
@[expose] def IsPrintedKdVProjectionStep [Fact (0 < l)] (α ν : ℝ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (h : ℝ)
    (uCurr uNext : SmoothPeriodic l) : Prop :=
  uNext = uCurr + h • kdvDiscreteTangentProj α ν uNext uCurr (ψ h uCurr - uCurr)

/-- Unfolding identity for `IsPrintedKdVProjectionStep`. -/
theorem isPrintedKdVProjectionStep_def [Fact (0 < l)] (α ν : ℝ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (h : ℝ)
    (uCurr uNext : SmoothPeriodic l) :
    IsPrintedKdVProjectionStep α ν ψ h uCurr uNext =
      (uNext = uCurr + h • kdvDiscreteTangentProj α ν uNext uCurr (ψ h uCurr - uCurr)) := rfl

/-- Characterization of `IsPrintedKdVProjectionStep`. -/
@[simp, grind =]
theorem isPrintedKdVProjectionStep_iff [Fact (0 < l)] {α ν : ℝ}
    {ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l} {h : ℝ}
    {uCurr uNext : SmoothPeriodic l} :
    IsPrintedKdVProjectionStep α ν ψ h uCurr uNext ↔
      uNext = uCurr + h • kdvDiscreteTangentProj α ν uNext uCurr (ψ h uCurr - uCurr) := Iff.rfl

/-- Even with the extraneous factor `h` in eq. (26), `IsPrintedKdVProjectionStep` still places
`uNext - uCurr` in `discreteTangentSpace (kdvInvariantAVFDVDs α ν) uNext uCurr` and therefore
still preserves mass, momentum, and energy in a single step. -/
theorem IsPrintedKdVProjectionStep.invariants_eq [Fact (0 < l)] {α ν : ℝ}
    {ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l} {h : ℝ}
    {uCurr uNext : SmoothPeriodic l} (hstep : IsPrintedKdVProjectionStep α ν ψ h uCurr uNext) :
    kdvMass l uNext = kdvMass l uCurr ∧
      kdvMomentum l uNext = kdvMomentum l uCurr ∧
      kdvEnergy l α ν uNext = kdvEnergy l α ν uCurr := by
  have hmem : uNext - uCurr ∈ discreteTangentSpace (kdvInvariantAVFDVDs α ν) uNext uCurr := by
    rw [sub_eq_iff_eq_add'.mpr (isPrintedKdVProjectionStep_iff.mp hstep)]
    exact (discreteTangentSpace (kdvInvariantAVFDVDs α ν) uNext uCurr).smul_mem h
      (discreteTangentProj_mem (kdvInvariantAVFDVDs α ν) uNext uCurr (ψ h uCurr - uCurr))
  have hcons := invariants_eq_of_sub_mem_discreteTangentSpace
    (isDiscreteVariationalDeriv_kdvInvariantAVFDVDs α ν) hmem
  exact ⟨hcons 0, hcons 1, hcons 2⟩

/-- Multi-step simultaneous conservation of mass, momentum, and energy along any rollout of
`IsPrintedKdVProjectionStep`. -/
theorem isPrintedKdVProjectionStep_invariants_eq_initial [Fact (0 < l)] {α ν : ℝ}
    {ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l} {hs : ℕ → ℝ}
    {u : ℕ → SmoothPeriodic l}
    (hsteps : ∀ k : ℕ, IsPrintedKdVProjectionStep α ν ψ (hs k) (u k) (u (k + 1))) (k : ℕ) :
    kdvMass l (u k) = kdvMass l (u 0) ∧
      kdvMomentum l (u k) = kdvMomentum l (u 0) ∧
      kdvEnergy l α ν (u k) = kdvEnergy l α ν (u 0) := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    have hk := (hsteps k).invariants_eq
    exact ⟨hk.1.trans ih.1, hk.2.1.trans ih.2.1, hk.2.2.trans ih.2.2⟩

/-- Local truncation defect
`u(t + h) - u(t) - h • 𝓟(u(t + h), u(t))(ψ_h(u(t)) - u(t))` of the literal printed eq. (26)
formula along a trajectory `u : ℝ → SmoothPeriodic l`. -/
@[expose] noncomputable def printedKdVProjectionDefect [Fact (0 < l)] (α ν : ℝ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (u : ℝ → SmoothPeriodic l)
    (t h : ℝ) : SmoothPeriodic l :=
  u (t + h) - u t - h • kdvDiscreteTangentProj α ν (u (t + h)) (u t) (ψ h (u t) - u t)

/-- Unfolding identity for `printedKdVProjectionDefect`. -/
theorem printedKdVProjectionDefect_def [Fact (0 < l)] (α ν : ℝ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (u : ℝ → SmoothPeriodic l)
    (t h : ℝ) :
    printedKdVProjectionDefect α ν ψ u t h =
      u (t + h) - u t - h • kdvDiscreteTangentProj α ν (u (t + h)) (u t) (ψ h (u t) - u t) := rfl

/-- Evaluation identity for `printedKdVProjectionDefect`. -/
@[simp, grind =]
theorem printedKdVProjectionDefect_apply [Fact (0 < l)] (α ν : ℝ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (u : ℝ → SmoothPeriodic l)
    (t h : ℝ) :
    printedKdVProjectionDefect α ν ψ u t h =
      u (t + h) - u t - h • kdvDiscreteTangentProj α ν (u (t + h)) (u t) (ψ h (u t) - u t) := rfl

section Counterexample

/-- Exact `2π`-periodic cosine wave `u(t, x) = cos(x + t)` on `SmoothPeriodic Real.pi`, solving
the periodic KdV equation `u_t = α u u_x + ν u_{xxx}` for `α = 0`, `ν = -1` (`u_t = -u_{xxx}`).
-/
@[expose] noncomputable def cosKdVWave (t : ℝ) : SmoothPeriodic Real.pi :=
  transportShift t cosPeriodic

/-- Unfolding identity for `cosKdVWave`. -/
theorem cosKdVWave_def (t : ℝ) : cosKdVWave t = transportShift t cosPeriodic := rfl

/-- Pointwise evaluation `cosKdVWave t x = Real.cos (x + t)`. -/
@[simp, grind =]
theorem cosKdVWave_apply (t x : ℝ) : cosKdVWave t x = Real.cos (x + t) := by
  rw [cosKdVWave_def, transportShift_apply, cosPeriodic_apply]

private theorem cosKdVWave_eq_linComb (t : ℝ) :
    cosKdVWave t = Real.cos t • cosPeriodic + (-Real.sin t) • sinPeriodic := by
  ext x
  simp only [cosKdVWave_apply, SmoothPeriodic.add_apply, SmoothPeriodic.smul_apply,
    cosPeriodic_apply, sinPeriodic_apply, Real.cos_add]
  ring

private theorem inner_cosPeriodic_sinPeriodic_pi : ⟪cosPeriodic, sinPeriodic⟫_ℝ = 0 := by
  rw [SmoothPeriodic.inner_apply]
  have hderiv : ∀ x ∈ [[(-Real.pi : ℝ), Real.pi]],
      HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.sin y ^ 2) (Real.cos x * Real.sin x) x :=
    fun x _ ↦ by convert ((Real.hasDerivAt_sin x).pow 2).const_mul (1 / 2 : ℝ) using 1; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos x * Real.sin x) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable (-Real.pi) Real.pi
  simp only [cosPeriodic_apply, sinPeriodic_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp [Real.sin_pi]

private theorem inner_cosPeriodic_self_pi : ⟪cosPeriodic, cosPeriodic⟫_ℝ = Real.pi := by
  rw [SmoothPeriodic.inner_apply]
  have hderiv : ∀ x ∈ [[(-Real.pi : ℝ), Real.pi]],
      HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y + Real.sin y * Real.cos y))
        (Real.cos x * Real.cos x) x := fun x _ ↦ by
    convert (((hasDerivAt_id x).add
      ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x))).const_mul (1 / 2 : ℝ)) using 1
    · ext y; rfl
    · calc
        Real.cos x * Real.cos x = (1 / 2 : ℝ) * ((Real.cos x ^ 2 + Real.sin x ^ 2) +
            (Real.cos x * Real.cos x + Real.sin x * -Real.sin x)) := by ring
        _ = (1 / 2 : ℝ) * (1 + (Real.cos x * Real.cos x + Real.sin x * -Real.sin x)) := by
            rw [Real.cos_sq_add_sin_sq]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos x * Real.cos x) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.mul Real.continuous_cos).intervalIntegrable (-Real.pi) Real.pi
  simp only [cosPeriodic_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.sin_pi, Real.sin_neg, neg_zero, zero_mul, add_zero]; ring

private theorem inner_sinPeriodic_self_pi : ⟪sinPeriodic, sinPeriodic⟫_ℝ = Real.pi := by
  rw [SmoothPeriodic.inner_apply]
  have hderiv : ∀ x ∈ [[(-Real.pi : ℝ), Real.pi]],
      HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - Real.sin y * Real.cos y))
        (Real.sin x * Real.sin x) x := fun x _ ↦ by
    convert (((hasDerivAt_id x).sub
      ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x))).const_mul (1 / 2 : ℝ)) using 1
    · ext y; rfl
    · calc
        Real.sin x * Real.sin x = (1 / 2 : ℝ) * ((Real.cos x ^ 2 + Real.sin x ^ 2) -
            (Real.cos x * Real.cos x + Real.sin x * -Real.sin x)) := by ring
        _ = (1 / 2 : ℝ) * (1 - (Real.cos x * Real.cos x + Real.sin x * -Real.sin x)) := by
            rw [Real.cos_sq_add_sin_sq]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sin x * Real.sin x) volume (-Real.pi) Real.pi :=
    (Real.continuous_sin.mul Real.continuous_sin).intervalIntegrable (-Real.pi) Real.pi
  simp only [sinPeriodic_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.sin_pi, Real.sin_neg, neg_zero, zero_mul, sub_zero]; ring

private theorem norm_sq_linComb_cos_sin_pi (a b : ℝ) :
    ‖a • cosPeriodic + b • sinPeriodic‖ ^ 2 = (a ^ 2 + b ^ 2) * Real.pi := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_cosPeriodic_self_pi,
    inner_sinPeriodic_self_pi, real_inner_comm cosPeriodic sinPeriodic,
    inner_cosPeriodic_sinPeriodic_pi]
  ring

private lemma hasDerivAt_cos_add_right (a x : ℝ) :
    HasDerivAt (fun y ↦ Real.cos (y + a)) (-Real.sin (x + a)) x := by
  have hlin : HasDerivAt (fun y ↦ y + a) 1 x := by
    convert (hasDerivAt_id x).add (hasDerivAt_const x a) using 1
    · ext y; rfl
    · ring
  convert (Real.hasDerivAt_cos (x + a)).comp x hlin using 1
  · ext y; rfl
  · ring

private lemma hasDerivAt_neg_sin_add_right (a x : ℝ) :
    HasDerivAt (fun y ↦ -Real.sin (y + a)) (-Real.cos (x + a)) x := by
  have hlin : HasDerivAt (fun y ↦ y + a) 1 x := by
    convert (hasDerivAt_id x).add (hasDerivAt_const x a) using 1
    · ext y; rfl
    · ring
  convert ((Real.hasDerivAt_sin (x + a)).comp x hlin).neg using 1
  · ext y; rfl
  · ring

private lemma hasDerivAt_neg_cos_add_right (a x : ℝ) :
    HasDerivAt (fun y ↦ -Real.cos (y + a)) (Real.sin (x + a)) x := by
  have hlin : HasDerivAt (fun y ↦ y + a) 1 x := by
    convert (hasDerivAt_id x).add (hasDerivAt_const x a) using 1
    · ext y; rfl
    · ring
  convert ((Real.hasDerivAt_cos (x + a)).comp x hlin).neg using 1
  · ext y; rfl
  · ring

/-- `cosKdVWave` solves `TauCeti.IsKdVSolution (-(-1)) (-0)` (i.e., `u_t = -u_{xxx}` with `α = 0`,
`ν = -1`). -/
theorem isKdVSolution_cosKdVWave :
    PaperLib.PDE.IsKdVSolution (-(-1 : ℝ)) (-(0 : ℝ)) (fun t x ↦ cosKdVWave t x) := by
  rw [PaperLib.PDE.isKdVSolution_def, PaperLib.PDE.isKdVSolutionOn_def]
  have hsmooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ cosKdVWave p.1 p.2) := by
    simp only [cosKdVWave_apply]; fun_prop
  have hdt : ∀ t x : ℝ, HasDerivAt (fun τ ↦ cosKdVWave τ x) (-Real.sin (x + t)) t := by
    intro t x
    simp only [cosKdVWave_apply]
    have hlin : HasDerivAt (fun τ ↦ x + τ) 1 t := by
      convert (hasDerivAt_const t x).add (hasDerivAt_id t) using 1
      · ext τ; rfl
      · ring
    convert (Real.hasDerivAt_cos (x + t)).comp t hlin using 1
    · ext τ; rfl
    · ring
  refine ⟨fun t _ x ↦ (hdt t x).differentiableAt, fun t _ ↦ (hsmooth.of_le (by simp)).comp
    (contDiff_const.prodMk contDiff_id), fun t _ x ↦ ?_⟩
  have hfn0 : (fun y ↦ cosKdVWave t y) = fun y ↦ Real.cos (y + t) :=
    funext (cosKdVWave_apply t)
  have hd1 : deriv (fun y ↦ cosKdVWave t y) x = -Real.sin (x + t) := by
    rw [hfn0]; exact (hasDerivAt_cos_add_right t x).deriv
  have hfn1 : deriv (fun y ↦ cosKdVWave t y) = fun y ↦ -Real.sin (y + t) := by
    ext y; rw [hfn0]; exact (hasDerivAt_cos_add_right t y).deriv
  have hd2_fn : iteratedDeriv 2 (fun y ↦ cosKdVWave t y) = fun y ↦ -Real.cos (y + t) := by
    ext y
    rw [congr_fun (iteratedDeriv_succ (n := 1)) y, iteratedDeriv_one, hfn1]
    exact (hasDerivAt_neg_sin_add_right t y).deriv
  have hd3 : iteratedDeriv 3 (fun y ↦ cosKdVWave t y) x = Real.sin (x + t) := by
    rw [congr_fun (iteratedDeriv_succ (n := 2)) x, hd2_fn]
    exact (hasDerivAt_neg_cos_add_right t x).deriv
  rw [(hdt t x).deriv, hd1, hd3]; ring

/-- Along `cosKdVWave`, the exact shift flow `transportShift` has identically zero local truncation
error `u(t + h) - transportShift h (u(t)) = 0` for all `t, h : ℝ`. -/
theorem transportShift_local_error_cosKdVWave_eq_zero (t h : ℝ) :
    cosKdVWave (t + h) - transportShift h (cosKdVWave t) = 0 := by
  rw [cosKdVWave_def, cosKdVWave_def, transportShift_transportShift, sub_self]

/-- Consequently, `transportShift` achieves local accuracy order `p` (`=O[𝓝 0] (fun h ↦ h ^ (p +
1))`) along `cosKdVWave` for every `p : ℕ`. -/
theorem transportShift_local_error_cosKdVWave_isBigO_pow (t : ℝ) (p : ℕ) :
    (fun h : ℝ ↦ cosKdVWave (t + h) - transportShift h (cosKdVWave t))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1)) := by
  simp_rw [transportShift_local_error_cosKdVWave_eq_zero]
  exact Asymptotics.isBigO_zero _ _

/-- Exact formula `printedKdVProjectionDefect 0 (-1) transportShift cosKdVWave 0 h =
(1 - h) • (cosKdVWave h - cosKdVWave 0)` for the literal printed eq. (26) defect along
`cosKdVWave`. -/
theorem printedKdVProjectionDefect_cosKdVWave_zero (h : ℝ) :
    printedKdVProjectionDefect 0 (-1) transportShift cosKdVWave 0 h =
      (1 - h) • (cosKdVWave h - cosKdVWave 0) := by
  have hsmooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ cosKdVWave p.1 p.2) := by
    simp only [cosKdVWave_apply]; fun_prop
  have hper : ∀ τ : ℝ, Function.Periodic (fun x ↦ cosKdVWave τ x) (2 * Real.pi) :=
    fun τ ↦ (cosKdVWave τ).periodic
  have hcons : ∀ i : Fin 3,
      kdvInvariants Real.pi 0 (-1) i (cosKdVWave (0 + h)) =
        kdvInvariants Real.pi 0 (-1) i (cosKdVWave 0) := fun i ↦
    kdvInvariants_eq_along_classicalKdV (l := Real.pi) (α := 0) (ν := -1)
      hsmooth hper isKdVSolution_cosKdVWave (0 + h) 0 i
  have htan : cosKdVWave (0 + h) - cosKdVWave 0 ∈
      discreteTangentSpace (kdvInvariantAVFDVDs 0 (-1)) (cosKdVWave (0 + h)) (cosKdVWave 0) :=
    exact_sub_mem_discreteTangentSpace (isDiscreteVariationalDeriv_kdvInvariantAVFDVDs 0 (-1)) hcons
  have hflow : transportShift h (cosKdVWave 0) = cosKdVWave (0 + h) := by
    rw [cosKdVWave_def, cosKdVWave_def, transportShift_transportShift]
  rw [printedKdVProjectionDefect_apply, kdvDiscreteTangentProj_apply, hflow,
    discreteTangentProj_eq_self_of_mem htan, zero_add]
  module

private lemma half_le_sin_of_nonneg_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 / 2 : ℝ) * x ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · have hcube : x ^ 3 / 6 ≤ (1 / 2 : ℝ) * x := by nlinarith [sq_nonneg x]
    linarith [Real.sin_gt_sub_cube hpos]

private lemma half_abs_le_abs_sin {h : ℝ} (hh : |h| ≤ 1 / 2) :
    (1 / 2 : ℝ) * |h| ≤ |Real.sin h| := by
  rcases le_total 0 h with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg] at hh ⊢
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnonneg (by linarith [Real.two_le_pi]))]
    exact half_le_sin_of_nonneg_of_le_half hnonneg hh
  · have hneg : 0 ≤ -h := neg_nonneg.mpr hnonpos
    rw [abs_of_nonpos hnonpos] at hh ⊢
    rw [← abs_neg (Real.sin h), ← Real.sin_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hneg (by linarith [Real.two_le_pi]))]
    exact half_le_sin_of_nonneg_of_le_half hneg hh

private lemma lower_bound_norm_printedKdVProjectionDefect {h : ℝ} (hh : |h| ≤ 1 / 2) :
    (Real.sqrt Real.pi / 4) * |h| ≤
      ‖printedKdVProjectionDefect 0 (-1) transportShift cosKdVWave 0 h‖ := by
  rw [printedKdVProjectionDefect_cosKdVWave_zero, norm_smul, Real.norm_eq_abs]
  have hdiff : cosKdVWave h - cosKdVWave 0 =
      (Real.cos h - 1) • cosPeriodic + (-Real.sin h) • sinPeriodic := by
    rw [cosKdVWave_eq_linComb h, cosKdVWave_eq_linComb 0, Real.cos_zero, Real.sin_zero, neg_zero]
    module
  have hnorm_sq : (|Real.sin h| * Real.sqrt Real.pi) ^ 2 ≤ ‖cosKdVWave h - cosKdVWave 0‖ ^ 2 := by
    rw [hdiff, norm_sq_linComb_cos_sin_pi, mul_pow, sq_abs, Real.sq_sqrt Real.pi_pos.le]
    nlinarith [sq_nonneg (Real.cos h - 1), Real.pi_pos]
  have hnorm : |Real.sin h| * Real.sqrt Real.pi ≤ ‖cosKdVWave h - cosKdVWave 0‖ :=
    (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _)).2
  have h1mh : (1 / 2 : ℝ) ≤ |1 - h| := by
    rw [abs_le] at hh
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hsin := half_abs_le_abs_sin hh
  calc
    (Real.sqrt Real.pi / 4) * |h| = (1 / 2 : ℝ) * (((1 / 2 : ℝ) * |h|) * Real.sqrt Real.pi) := by
      ring
    _ ≤ |1 - h| * (|Real.sin h| * Real.sqrt Real.pi) :=
      mul_le_mul h1mh (mul_le_mul_of_nonneg_right hsin (Real.sqrt_nonneg _)) (by positivity)
        (abs_nonneg _)
    _ ≤ |1 - h| * ‖cosKdVWave h - cosKdVWave 0‖ :=
      mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)

/-- Standing-assumption consistency counterexample for eq. (26) (`\label{projmethod1}`, line 492):
on `SmoothPeriodic Real.pi` with `α = 0`, `ν = -1`, the exact periodic KdV wave
`cosKdVWave t x = cos(x + t)`, and the exact one-step flow `transportShift` (which has zero local
truncation error and hence order `p` for every `p : ℕ`), the literal printed eq. (26) defect fails
even first-order consistency (`O(h^2)`) as `h → 0`. -/
theorem not_printedKdVProjectionDefect_cosKdVWave_isBigO_sq :
    ¬ ((fun h : ℝ ↦ printedKdVProjectionDefect 0 (-1) transportShift cosKdVWave 0 h)
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) := by
  intro hbig
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ_pos, hδ⟩ := hC
  let B : ℝ := max C 0 + 1
  have hB_pos : 0 < B := by positivity
  let c : ℝ := Real.sqrt Real.pi / 4
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr Real.pi_pos) (by norm_num)
  let h : ℝ := min (δ / 2) (min (1 / 2) (c / (2 * B)))
  have hh_pos : 0 < h := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hh_dist : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hh_half : |h| ≤ 1 / 2 := by
    rw [abs_of_pos hh_pos]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hh_small : h ≤ c / (2 * B) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h1 := lower_bound_norm_printedKdVProjectionDefect hh_half
  have h2 := hδ hh_dist
  rw [abs_of_pos hh_pos] at h1
  rw [Real.norm_eq_abs, abs_pow, abs_of_pos hh_pos] at h2
  have hCB : C * h ^ 2 ≤ B * h ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (by linarith)) (sq_nonneg h)
  have hBh : B * h ≤ c / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hh_small hB_pos.le
    calc
      B * h ≤ B * (c / (2 * B)) := hmul
      _ = c / 2 := by field_simp
  have hcontra : c * h ≤ (c / 2) * h := by
    calc
      c * h ≤ ‖printedKdVProjectionDefect 0 (-1) transportShift cosKdVWave 0 h‖ := h1
      _ ≤ C * h ^ 2 := h2
      _ ≤ B * h ^ 2 := hCB
      _ = (B * h) * h := by ring
      _ ≤ (c / 2) * h := mul_le_mul_of_nonneg_right hBh hh_pos.le
  linarith [mul_pos hc_pos hh_pos]

end Counterexample

end PrintedEq26Erratum

end Papers.arxiv_2504_01307
