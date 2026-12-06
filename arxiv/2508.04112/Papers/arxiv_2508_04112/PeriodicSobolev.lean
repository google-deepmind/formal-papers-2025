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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Analysis.Calculus.PeriodicDeriv
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Periodic Sobolev Spaces and Flux Calculus

This file develops the periodic Sobolev space infrastructure on `AddCircle L` and on the spacetime
cylinder `(0, T) × AddCircle L` for the relative-energy convergence analysis of hyperbolic
approximations to higher-order PDEs in Giesselmann and Ranocha (2025).

Periodic functions on `AddCircle L` and `(0, T) × AddCircle L` are modeled through their lifts
`spaceCover` and `spacetimeCover` to the overlapping open intervals `periodicInterval L = (-L, 2L)`
and `periodicSlab L T = (0, T) × (-L, 2L)` inside `TauCeti.Wkp`. Because `(-L, 2L)` contains two
overlapping shifts `(-L, L)` and `(0, 2L)` of length `2L`, weak derivatives on `periodicInterval L`
and `periodicSlab L T` are automatically almost everywhere `L`-periodic in space and descend back
to `AddCircle L`.

## Main declarations

* `Papers.«arxiv-2508.04112».periodicInterval`, `Papers.«arxiv-2508.04112».periodicSlab`:
  the canonical overlapping spatial interval `(-L, 2L)` and spacetime slab `(0, T) × (-L, 2L)`.
* `Papers.«arxiv-2508.04112».spacetimeCover`, `Papers.«arxiv-2508.04112».spaceCover`:
  lifts from `ℝ → AddCircle L → ℝ` and `AddCircle L → ℝ` to Euclidean coordinates.
* `Papers.«arxiv-2508.04112».MemPeriodicWkp`,
  `Papers.«arxiv-2508.04112».MemPeriodicSpaceWkp`: periodic Sobolev membership `W^{m,p}` on
  `(0, T) × AddCircle L` and on `AddCircle L`.
* `Papers.«arxiv-2508.04112».MemW2InftyLoc`,
  `Papers.«arxiv-2508.04112».HasBoundedSecondWeakDeriv`: local `W^{2,∞}_{\mathrm{loc}}(ℝ)` and
  global `f'' ∈ L^∞(ℝ)` flux regularity predicates, with `C^1` regularity, Lipschitz derivative,
  and sharp quadratic Taylor remainder bounds.
* `Papers.«arxiv-2508.04112».HasPeriodicSpaceWeakDeriv`,
  `Papers.«arxiv-2508.04112».spaceWeakDeriv`: weak spatial derivatives on `AddCircle L`,
  periodic integration by parts, periodic chain rule, and relative flux identities.
* `Papers.«arxiv-2508.04112».HasPeriodicWeakTimeDeriv`,
  `Papers.«arxiv-2508.04112».HasPeriodicWeakSpaceDeriv`,
  `Papers.«arxiv-2508.04112».HasInitialL2Trace`: first-order weak time and space partial
  derivatives on `(0, T) × AddCircle L`, mixed-partial symmetry, `L^2(AddCircle L)` initial trace
  predicate at `t = 0`, and one-step Sobolev derivative extraction on `periodicSlab L T`.

## Source correspondence

* Section 2, Theorem 2.1, Remark 2.2:
  `H^4((0, T) × Ω)` and `H^4(Ω)` Sobolev regularity, flux `W^{2,∞}_{\mathrm{loc}}(ℝ)` with
  `f'' ∈ L^∞(ℝ)`, compact-range `C^2` flux Taylor bound, and relative flux integration by parts.
* Section 3: `W^{m,∞}((0, T) × Ω)` and `W^{m,∞}(Ω)` Sobolev regularity and periodic
  spatial integration by parts.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_04112

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

/-! ### Section 1: Canonical periodic domains, covers, and Sobolev predicates -/

/-- The overlapping open spatial interval `(-L, 2L)` used to detect `L`-periodic weak derivatives
across both `0` and `L`. -/
def periodicInterval (L : ℝ) : Opens ℝ := ⟨Ioo (-L) (2 * L), isOpen_Ioo⟩

theorem periodicInterval_def (L : ℝ) : periodicInterval L = ⟨Ioo (-L) (2 * L), isOpen_Ioo⟩ := by rfl
@[simp] theorem coe_periodicInterval (L : ℝ) : (periodicInterval L : Set ℝ) = Ioo (-L) (2 * L) := by
  rfl
@[simp] theorem mem_periodicInterval {L x : ℝ} : x ∈ periodicInterval L ↔ x ∈ Ioo (-L) (2 * L) := by
  rfl

/-- The open spacetime slab `(0, T) × (-L, 2L)` in Euclidean `ℝ²` (`WithLp 2 (ℝ × ℝ)`). -/
def periodicSlab (L T : ℝ) : Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨{z | (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioo (-L) (2 * L)},
    (isOpen_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst).inter
      (isOpen_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd)⟩

theorem periodicSlab_def (L T : ℝ) :
    periodicSlab L T =
      ⟨{z | (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioo (-L) (2 * L)},
        (isOpen_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst).inter
          (isOpen_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd)⟩ := by rfl

@[simp] theorem coe_periodicSlab (L T : ℝ) :
    (periodicSlab L T : Set (WithLp 2 (ℝ × ℝ))) =
      {z | (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioo (-L) (2 * L)} := by rfl

@[simp] theorem mem_periodicSlab {L T : ℝ} {z : WithLp 2 (ℝ × ℝ)} :
    z ∈ periodicSlab L T ↔
      (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioo (-L) (2 * L) := by rfl

/-- Unit vector `(1, 0)` along the time coordinate in `WithLp 2 (ℝ × ℝ)`. -/
def timeDir : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
theorem timeDir_def : timeDir = WithLp.toLp 2 (1, 0) := by rfl
@[simp] theorem ofLp_timeDir : WithLp.ofLp timeDir = ((1 : ℝ), (0 : ℝ)) := by rfl

/-- Unit vector `(0, 1)` along the spatial coordinate in `WithLp 2 (ℝ × ℝ)`. -/
def spaceDir : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 1)
theorem spaceDir_def : spaceDir = WithLp.toLp 2 (0, 1) := by rfl
@[simp] theorem ofLp_spaceDir : WithLp.ofLp spaceDir = ((0 : ℝ), (1 : ℝ)) := by rfl

/-- Lift a spacetime periodic function `u : ℝ → AddCircle L → ℝ` to `WithLp 2 (ℝ × ℝ) → ℝ`. -/
def spacetimeCover {L : ℝ} (u : ℝ → AddCircle L → ℝ) : WithLp 2 (ℝ × ℝ) → ℝ :=
  fun z ↦ u (WithLp.ofLp z).1 (WithLp.ofLp z).2

theorem spacetimeCover_def {L : ℝ} (u : ℝ → AddCircle L → ℝ) :
    spacetimeCover u = fun z ↦ u (WithLp.ofLp z).1 (WithLp.ofLp z).2 := by rfl

@[simp] theorem spacetimeCover_apply {L : ℝ} (u : ℝ → AddCircle L → ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    spacetimeCover u z = u (WithLp.ofLp z).1 (WithLp.ofLp z).2 := by rfl
@[simp] theorem spacetimeCover_zero {L : ℝ} : spacetimeCover (0 : ℝ → AddCircle L → ℝ) = 0 := by rfl
@[simp] theorem spacetimeCover_add {L : ℝ} (u v : ℝ → AddCircle L → ℝ) :
    spacetimeCover (u + v) = spacetimeCover u + spacetimeCover v := by rfl
@[simp] theorem spacetimeCover_sub {L : ℝ} (u v : ℝ → AddCircle L → ℝ) :
    spacetimeCover (u - v) = spacetimeCover u - spacetimeCover v := by rfl
@[simp] theorem spacetimeCover_neg {L : ℝ} (u : ℝ → AddCircle L → ℝ) :
    spacetimeCover (-u) = -spacetimeCover u := by rfl
@[simp] theorem spacetimeCover_smul {L : ℝ} (c : ℝ) (u : ℝ → AddCircle L → ℝ) :
    spacetimeCover (c • u) = c • spacetimeCover u := by rfl
@[simp] theorem spacetimeCover_mul {L : ℝ} (u v : ℝ → AddCircle L → ℝ) :
    spacetimeCover (fun t x ↦ u t x * v t x) = spacetimeCover u * spacetimeCover v := by rfl
theorem spacetimeCover_add_space_period {L : ℝ} (u : ℝ → AddCircle L → ℝ)
    (z : WithLp 2 (ℝ × ℝ)) :
    spacetimeCover u (z + L • spaceDir) = spacetimeCover u z := by simp [spaceDir_def]

/-- Lift a spatial periodic function `u₀ : AddCircle L → ℝ` to `ℝ → ℝ`. -/
def spaceCover {L : ℝ} (u₀ : AddCircle L → ℝ) : ℝ → ℝ := fun x : ℝ ↦ u₀ x

theorem spaceCover_def {L : ℝ} (u₀ : AddCircle L → ℝ) : spaceCover u₀ = fun x : ℝ ↦ u₀ x := by rfl
@[simp] theorem spaceCover_apply {L : ℝ} (u₀ : AddCircle L → ℝ) (x : ℝ) :
    spaceCover u₀ x = u₀ x := by rfl
@[simp] theorem spaceCover_zero {L : ℝ} : spaceCover (0 : AddCircle L → ℝ) = 0 := by rfl
@[simp] theorem spaceCover_add {L : ℝ} (u₀ v₀ : AddCircle L → ℝ) :
    spaceCover (u₀ + v₀) = spaceCover u₀ + spaceCover v₀ := by rfl
@[simp] theorem spaceCover_sub {L : ℝ} (u₀ v₀ : AddCircle L → ℝ) :
    spaceCover (u₀ - v₀) = spaceCover u₀ - spaceCover v₀ := by rfl
@[simp] theorem spaceCover_neg {L : ℝ} (u₀ : AddCircle L → ℝ) :
    spaceCover (-u₀) = -spaceCover u₀ := by rfl
@[simp] theorem spaceCover_smul {L : ℝ} (c : ℝ) (u₀ : AddCircle L → ℝ) :
    spaceCover (c • u₀) = c • spaceCover u₀ := by rfl
@[simp] theorem spaceCover_mul {L : ℝ} (u₀ v₀ : AddCircle L → ℝ) :
    spaceCover (u₀ * v₀) = spaceCover u₀ * spaceCover v₀ := by rfl

theorem periodic_spaceCover {L : ℝ} (u₀ : AddCircle L → ℝ) :
    Function.Periodic (spaceCover u₀) L := fun x ↦ by simp

/-- Classical spatial derivative on `AddCircle L`, descending `deriv (spaceCover w)` via
`Function.Periodic.deriv`. -/
def periodicSpaceDeriv {L : ℝ} (w : AddCircle L → ℝ) : AddCircle L → ℝ :=
  (Function.Periodic.deriv (periodic_spaceCover w)).lift

theorem periodicSpaceDeriv_def {L : ℝ} (w : AddCircle L → ℝ) :
    periodicSpaceDeriv w = (Function.Periodic.deriv (periodic_spaceCover w)).lift := by rfl

@[simp] theorem periodicSpaceDeriv_coe {L : ℝ} (w : AddCircle L → ℝ) (x : ℝ) :
    periodicSpaceDeriv w (x : AddCircle L) = deriv (spaceCover w) x :=
  Function.Periodic.lift_coe _ x

/-- Classical time derivative of a periodic spacetime function `φ : ℝ → AddCircle L → ℝ`. -/
def periodicTimeDeriv {L : ℝ} (φ : ℝ → AddCircle L → ℝ) (t : ℝ) (x : AddCircle L) : ℝ :=
  deriv (fun s ↦ φ s x) t

theorem periodicTimeDeriv_def {L : ℝ} (φ : ℝ → AddCircle L → ℝ) :
    periodicTimeDeriv φ = fun t x ↦ deriv (fun s ↦ φ s x) t := by rfl

@[simp] theorem periodicTimeDeriv_apply {L : ℝ} (φ : ℝ → AddCircle L → ℝ)
    (t : ℝ) (x : AddCircle L) : periodicTimeDeriv φ t x = deriv (fun s ↦ φ s x) t := by rfl

/-- Periodic spacetime Sobolev regularity `u ∈ W^{m,p}((0, T) × AddCircle L)`, modeled via
`TauCeti.Wkp` on the overlapping slab `periodicSlab L T = (0, T) × (-L, 2L)`. -/
def MemPeriodicWkp (L T : ℝ) (p : ENNReal) [Fact (1 ≤ p)] (m : ℕ)
    (u : ℝ → AddCircle L → ℝ) : Prop :=
  ∃ w : TauCeti.Wkp volume (periodicSlab L T) p m,
    (TauCeti.Wkp.value m w : WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[volume.restrict (periodicSlab L T)]
      spacetimeCover u
theorem memPeriodicWkp_def (L T : ℝ) (p : ENNReal) [Fact (1 ≤ p)] (m : ℕ)
    (u : ℝ → AddCircle L → ℝ) :
    MemPeriodicWkp L T p m u = ∃ w : TauCeti.Wkp volume (periodicSlab L T) p m,
      (TauCeti.Wkp.value m w : WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[volume.restrict (periodicSlab L T)]
        spacetimeCover u := by rfl
@[simp] theorem memPeriodicWkp_iff {L T : ℝ} {p : ENNReal} [Fact (1 ≤ p)] {m : ℕ}
    {u : ℝ → AddCircle L → ℝ} :
    MemPeriodicWkp L T p m u ↔ ∃ w : TauCeti.Wkp volume (periodicSlab L T) p m,
      (TauCeti.Wkp.value m w : WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[volume.restrict (periodicSlab L T)]
        spacetimeCover u := by rfl

/-- Periodic spatial Sobolev regularity `u₀ ∈ W^{m,p}(AddCircle L)`, modeled via `TauCeti.Wkp` on
the overlapping interval `periodicInterval L = (-L, 2L)`. -/
def MemPeriodicSpaceWkp (L : ℝ) (p : ENNReal) [Fact (1 ≤ p)] (m : ℕ)
    (u₀ : AddCircle L → ℝ) : Prop :=
  ∃ w₀ : TauCeti.Wkp volume (periodicInterval L) p m,
    (TauCeti.Wkp.value m w₀ : ℝ → ℝ) =ᵐ[volume.restrict (periodicInterval L)] spaceCover u₀
theorem memPeriodicSpaceWkp_def (L : ℝ) (p : ENNReal) [Fact (1 ≤ p)] (m : ℕ)
    (u₀ : AddCircle L → ℝ) :
    MemPeriodicSpaceWkp L p m u₀ = ∃ w₀ : TauCeti.Wkp volume (periodicInterval L) p m,
      (TauCeti.Wkp.value m w₀ : ℝ → ℝ) =ᵐ[volume.restrict (periodicInterval L)]
        spaceCover u₀ := by rfl
@[simp] theorem memPeriodicSpaceWkp_iff {L : ℝ} {p : ENNReal} [Fact (1 ≤ p)] {m : ℕ}
    {u₀ : AddCircle L → ℝ} :
    MemPeriodicSpaceWkp L p m u₀ ↔ ∃ w₀ : TauCeti.Wkp volume (periodicInterval L) p m,
      (TauCeti.Wkp.value m w₀ : ℝ → ℝ) =ᵐ[volume.restrict (periodicInterval L)]
        spaceCover u₀ := by rfl

/-- Local `W^{2,∞}_{\mathrm{loc}}(ℝ)` regularity of a scalar flux `f : ℝ → ℝ`. -/
def MemW2InftyLoc (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ R : ℝ, 0 < R → ∃ w : TauCeti.Wkp volume ⟨Ioo (-R) R, isOpen_Ioo⟩ ⊤ 2,
    (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-R) R)] f
theorem memW2InftyLoc_def (f : ℝ → ℝ) :
    MemW2InftyLoc f = (Continuous f ∧ ∀ R : ℝ, 0 < R →
      ∃ w : TauCeti.Wkp volume ⟨Ioo (-R) R, isOpen_Ioo⟩ ⊤ 2,
        (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-R) R)] f) := by rfl
@[simp] theorem memW2InftyLoc_iff {f : ℝ → ℝ} :
    MemW2InftyLoc f ↔ Continuous f ∧ ∀ R : ℝ, 0 < R →
      ∃ w : TauCeti.Wkp volume ⟨Ioo (-R) R, isOpen_Ioo⟩ ⊤ 2,
        (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-R) R)] f := by rfl

/-- Global `f'' ∈ L^∞(ℝ)` hypothesis: `deriv f` admits a bounded weak derivative on `ℝ`. -/
def HasBoundedSecondWeakDeriv (f : ℝ → ℝ) : Prop :=
  ∃ f₂ : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ (deriv f) f₂ 1 ∧ MemLp f₂ ⊤ volume
theorem hasBoundedSecondWeakDeriv_def (f : ℝ → ℝ) :
    HasBoundedSecondWeakDeriv f =
      ∃ f₂ : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ (deriv f) f₂ 1 ∧ MemLp f₂ ⊤ volume := by rfl
@[simp] theorem hasBoundedSecondWeakDeriv_iff {f : ℝ → ℝ} :
    HasBoundedSecondWeakDeriv f ↔
      ∃ f₂ : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ (deriv f) f₂ 1 ∧ MemLp f₂ ⊤ volume := by rfl

/-! ### Measure-preserving bridges between `AddCircle L` and `(-L, 2L)` -/

private theorem continuous_periodic_lift {L : ℝ} {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hf : Continuous f) : Continuous hper.lift := by
  rw [(QuotientAddGroup.isOpenQuotientMap_mk
    (N := AddSubgroup.zmultiples L)).isQuotientMap.continuous_iff]
  exact hf

private theorem continuous_of_contDiff_spaceCover {L : ℝ} {v : AddCircle L → ℝ}
    (hv : ContDiff ℝ 1 (spaceCover v)) : Continuous v := by
  have hper := periodic_spaceCover v
  have hl : v = hper.lift := by ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x; rfl
  exact hl ▸ continuous_periodic_lift hper hv.continuous

private theorem memLp_of_continuous_addCircle {L : ℝ} [Fact (0 < L)] {p : ℝ≥0∞}
    {v : AddCircle L → ℝ} (hv : Continuous v) : MemLp v p volume := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  exact (memLp_top_of_bound hv.aestronglyMeasurable C
    (.of_forall fun x ↦ hC x (mem_univ x))).mono_exponent le_top

private theorem memLp_restrict_union_disjoint {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} {s t : Set α} {f : α → E}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t)
    (hfs : MemLp f p (μ.restrict s)) (hft : MemLp f p (μ.restrict t)) :
    MemLp f p (μ.restrict (s ∪ t)) := by
  rw [← memLp_indicator_iff_restrict (hs.union ht).nullMeasurableSet,
    indicator_union_of_disjoint hd f]
  exact ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 hfs).add
    ((memLp_indicator_iff_restrict ht.nullMeasurableSet).2 hft)

private theorem ae_eq_restrict_union {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} {f g : α → β} (hs : f =ᵐ[μ.restrict s] g) (ht : f =ᵐ[μ.restrict t] g) :
    f =ᵐ[μ.restrict (s ∪ t)] g := by
  change ∀ᵐ x ∂μ.restrict (s ∪ t), f x = g x
  exact (ae_restrict_union_iff _ _ _).2 ⟨hs, ht⟩

private theorem measurePreserving_shift_Ioo (c a b : ℝ) :
    MeasurePreserving (· + c) (volume.restrict (Ioo (a - c) (b - c)))
      (volume.restrict (Ioo a b)) := by
  have hpre : (· + c) ⁻¹' Ioo a b = Ioo (a - c) (b - c) := by
    ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro hx <;> constructor <;>
      linarith [hx.1, hx.2]
  simpa only [hpre] using
    (measurePreserving_add_right volume c).restrict_preimage_emb
      (MeasurableEquiv.addRight c).measurableEmbedding (Ioo a b)

private theorem ioc_zero_subset_periodicInterval {L : ℝ} (hL : 0 < L) :
    Ioc 0 L ⊆ periodicInterval L := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem periodicInterval_subset_three_periods (L : ℝ) :
    (periodicInterval L : Set ℝ) ⊆
      Ioc (-L) (-L + L) ∪ Ioc 0 (0 + L) ∪ Ioc L (L + L) := by
  intro x hx
  rcases le_or_gt x 0 with hx0 | hx0
  · exact Or.inl (Or.inl ⟨hx.1, by linarith⟩)
  · rcases le_or_gt x L with hxL | hxL
    · exact Or.inl (Or.inr ⟨hx0, by linarith⟩)
    · exact Or.inr ⟨hxL, by linarith [hx.2]⟩

private theorem spaceCover_comp_equivIoc {L : ℝ} [Fact (0 < L)] (g : AddCircle L → ℝ) :
    (fun y : AddCircle L ↦ spaceCover g (AddCircle.equivIoc L 0 y : ℝ)) = g := by
  ext y; exact congrArg g ((AddCircle.measurableEquivIoc L 0).symm_apply_apply y)

private theorem measurePreserving_val_equivIoc (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (fun y : AddCircle L ↦ (AddCircle.equivIoc L 0 y : ℝ))
      volume (volume.restrict (Ioc 0 (0 + L))) := by
  simpa only [Function.comp_def] using
    (measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc L (a := 0))

theorem memLp_spaceCover_iff {L : ℝ} [hL : Fact (0 < L)] {p : ℝ≥0∞} {g : AddCircle L → ℝ} :
    MemLp (spaceCover g) p (volume.restrict (periodicInterval L)) ↔ MemLp g p volume := by
  constructor
  · intro hg
    have hsub : Ioc 0 (0 + L) ⊆ periodicInterval L := by
      simpa only [zero_add] using ioc_zero_subset_periodicInterval hL.out
    simpa only [Function.comp_def, spaceCover_comp_equivIoc] using
      (hg.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving
        (measurePreserving_val_equivIoc L)
  · intro hg
    have hp1 := hg.comp_measurePreserving (AddCircle.measurePreserving_mk L (-L))
    have hp2 := hg.comp_measurePreserving (AddCircle.measurePreserving_mk L 0)
    have hp3 := hg.comp_measurePreserving (AddCircle.measurePreserving_mk L L)
    have hd12 : Disjoint (Ioc (-L) (-L + L)) (Ioc 0 (0 + L)) :=
      Set.disjoint_left.2 fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    have hd123 : Disjoint (Ioc (-L) (-L + L) ∪ Ioc 0 (0 + L)) (Ioc L (L + L)) :=
      Set.disjoint_left.2 fun _ hx1 hx2 ↦ by
        rcases hx1 with hx1 | hx1 <;> linarith [hx1.2, hx2.1, hL.out]
    have hp12 := memLp_restrict_union_disjoint measurableSet_Ioc measurableSet_Ioc hd12 hp1 hp2
    have hp123 := memLp_restrict_union_disjoint
      (measurableSet_Ioc.union measurableSet_Ioc) measurableSet_Ioc hd123 hp12 hp3
    exact hp123.mono_measure
      (Measure.restrict_mono (periodicInterval_subset_three_periods L) le_rfl)

theorem ae_eq_spaceCover_iff {L : ℝ} [hL : Fact (0 < L)] {g₁ g₂ : AddCircle L → ℝ} :
    spaceCover g₁ =ᵐ[volume.restrict (periodicInterval L)] spaceCover g₂ ↔ g₁ =ᵐ[volume] g₂ := by
  constructor
  · intro h
    have hsub : Ioc 0 (0 + L) ⊆ periodicInterval L := by
      simpa only [zero_add] using ioc_zero_subset_periodicInterval hL.out
    have hioc : spaceCover g₁ =ᵐ[volume.restrict (Ioc 0 (0 + L))] spaceCover g₂ :=
      ae_restrict_of_ae_restrict_of_subset hsub h
    simpa only [Function.comp_def, spaceCover_comp_equivIoc] using
      (measurePreserving_val_equivIoc L).quasiMeasurePreserving.ae_eq_comp hioc
  · intro h
    have hp1 := (AddCircle.measurePreserving_mk L (-L)).quasiMeasurePreserving.ae_eq_comp h
    have hp2 := (AddCircle.measurePreserving_mk L 0).quasiMeasurePreserving.ae_eq_comp h
    have hp3 := (AddCircle.measurePreserving_mk L L).quasiMeasurePreserving.ae_eq_comp h
    exact ae_restrict_of_ae_restrict_of_subset (periodicInterval_subset_three_periods L)
      (ae_eq_restrict_union (ae_eq_restrict_union hp1 hp2) hp3)

private theorem liftIoc_spaceCover_ae_eq {L : ℝ} [hL : Fact (0 < L)] {f : ℝ → ℝ}
    (hshift : (fun x ↦ f (x + L)) =ᵐ[volume.restrict (Ioo (-L) L)] f) :
    spaceCover (AddCircle.liftIoc L 0 f) =ᵐ[volume.restrict (periodicInterval L)] f := by
  have hmid : spaceCover (AddCircle.liftIoc L 0 f) =ᵐ[volume.restrict (Ioc 0 L)] f := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun x hx ↦ AddCircle.liftIoc_coe_apply (by simpa using hx)
  have hleft : spaceCover (AddCircle.liftIoc L 0 f) =ᵐ[volume.restrict (Ioo (-L) 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hL.out.le) hshift] with x hx hfx
    have hxL : x + L ∈ Ioc 0 (0 + L) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (congrArg (AddCircle.liftIoc L 0 f) (AddCircle.coe_add_period L x).symm).trans
      ((AddCircle.liftIoc_coe_apply hxL).trans hfx)
  have hright : spaceCover (AddCircle.liftIoc L 0 f) =ᵐ[volume.restrict (Ioo L (2 * L))] f := by
    have hmp : MeasurePreserving (· + (-L)) (volume.restrict (Ioo L (2 * L)))
        (volume.restrict (Ioo 0 L)) := by
      convert measurePreserving_shift_Ioo (-L) 0 L using 3 <;> ring
    have hshift0 : (fun y ↦ f (y + L)) =ᵐ[volume.restrict (Ioo 0 L)] f :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by linarith [hL.out])) hshift
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      hmp.quasiMeasurePreserving.ae_eq_comp hshift0] with x hx hfx
    have hxL : x - L ∈ Ioc 0 (0 + L) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcoe : ((x : ℝ) : AddCircle L) = ((x - L : ℝ) : AddCircle L) := by
      have h1 := AddCircle.coe_add_period L (x - L); rwa [sub_add_cancel] at h1
    have hfx_eq : f x = f (x - L) := by
      have hfx1 : f ((x + -L) + L) = f (x + -L) := hfx
      rwa [show (x + -L) + L = x by ring, show x + -L = x - L by ring] at hfx1
    exact (congrArg (AddCircle.liftIoc L 0 f) hcoe).trans
      ((AddCircle.liftIoc_coe_apply hxL).trans hfx_eq.symm)
  have hsingle0 : spaceCover (AddCircle.liftIoc L 0 f) =ᵐ[volume.restrict ({0} : Set ℝ)] f := by
    simp [EventuallyEq]
  have hunion := ae_eq_restrict_union
    (ae_eq_restrict_union (ae_eq_restrict_union hleft hsingle0) hmid) hright
  refine ae_restrict_of_ae_restrict_of_subset (fun x hx ↦ ?_) hunion
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · exact Or.inl (Or.inl (Or.inl ⟨hx.1, hx0⟩))
  · exact Or.inl (Or.inl (Or.inr rfl))
  · rcases le_or_gt x L with hxL | hxL
    · exact Or.inl (Or.inr ⟨hx0, hxL⟩)
    · exact Or.inr ⟨hxL, hx.2⟩

/-! ### Section 2: Spatial weak derivatives and periodic spatial integration by parts -/

/-- Weak spatial derivative on `AddCircle L`, tested on the overlapping interval `(-L, 2L)`. -/
def HasPeriodicSpaceWeakDeriv (L : ℝ) (u₀ ux₀ : AddCircle L → ℝ) : Prop :=
  TauCeti.HasWeakLineDerivOn volume (periodicInterval L) (spaceCover u₀) (spaceCover ux₀) 1

theorem hasPeriodicSpaceWeakDeriv_def (L : ℝ) (u₀ ux₀ : AddCircle L → ℝ) :
    HasPeriodicSpaceWeakDeriv L u₀ ux₀ =
      TauCeti.HasWeakLineDerivOn volume (periodicInterval L)
        (spaceCover u₀) (spaceCover ux₀) 1 := by rfl

@[simp] theorem hasPeriodicSpaceWeakDeriv_iff {L : ℝ} {u₀ ux₀ : AddCircle L → ℝ} :
    HasPeriodicSpaceWeakDeriv L u₀ ux₀ ↔
      TauCeti.HasWeakLineDerivOn volume (periodicInterval L)
        (spaceCover u₀) (spaceCover ux₀) 1 := by rfl

theorem HasPeriodicSpaceWeakDeriv.add {L : ℝ} {u₀ ux₀ v₀ vx₀ : AddCircle L → ℝ}
    (hu : HasPeriodicSpaceWeakDeriv L u₀ ux₀) (hv : HasPeriodicSpaceWeakDeriv L v₀ vx₀) :
    HasPeriodicSpaceWeakDeriv L (u₀ + v₀) (ux₀ + vx₀) := TauCeti.HasWeakLineDerivOn.add hu hv

theorem HasPeriodicSpaceWeakDeriv.sub {L : ℝ} {u₀ ux₀ v₀ vx₀ : AddCircle L → ℝ}
    (hu : HasPeriodicSpaceWeakDeriv L u₀ ux₀) (hv : HasPeriodicSpaceWeakDeriv L v₀ vx₀) :
    HasPeriodicSpaceWeakDeriv L (u₀ - v₀) (ux₀ - vx₀) := TauCeti.HasWeakLineDerivOn.sub hu hv

theorem HasPeriodicSpaceWeakDeriv.neg {L : ℝ} {u₀ ux₀ : AddCircle L → ℝ}
    (hu : HasPeriodicSpaceWeakDeriv L u₀ ux₀) :
    HasPeriodicSpaceWeakDeriv L (-u₀) (-ux₀) := TauCeti.HasWeakLineDerivOn.neg hu

theorem HasPeriodicSpaceWeakDeriv.const_smul {L : ℝ} (c : ℝ) {u₀ ux₀ : AddCircle L → ℝ}
    (hu : HasPeriodicSpaceWeakDeriv L u₀ ux₀) :
    HasPeriodicSpaceWeakDeriv L (c • u₀) (c • ux₀) := TauCeti.HasWeakLineDerivOn.const_smul hu c

theorem HasPeriodicSpaceWeakDeriv.congr_ae {L : ℝ} [Fact (0 < L)]
    {u₀ u₀' ux₀ ux₀' : AddCircle L → ℝ} (hu : HasPeriodicSpaceWeakDeriv L u₀ ux₀)
    (h₀ : u₀ =ᵐ[volume] u₀') (h₁ : ux₀ =ᵐ[volume] ux₀') :
    HasPeriodicSpaceWeakDeriv L u₀' ux₀' :=
  (TauCeti.HasWeakLineDerivOn.congr_ae hu (ae_eq_spaceCover_iff.2 h₀)).congr_ae_deriv
    (ae_eq_spaceCover_iff.2 h₁)

theorem HasPeriodicSpaceWeakDeriv.ae_eq {L : ℝ} [Fact (0 < L)]
    {u₀ ux₁ ux₂ : AddCircle L → ℝ}
    (h₁ : HasPeriodicSpaceWeakDeriv L u₀ ux₁) (h₂ : HasPeriodicSpaceWeakDeriv L u₀ ux₂) :
    ux₁ =ᵐ[volume] ux₂ := ae_eq_spaceCover_iff.1 (TauCeti.HasWeakLineDerivOn.ae_eq h₁ h₂)

/-- Weak product rule for periodic `H^1` functions on `AddCircle L`. -/
theorem HasPeriodicSpaceWeakDeriv.mul {L : ℝ} [Fact (0 < L)] {v vx w wx : AddCircle L → ℝ}
    (hv : MemLp v 2 volume) (hvx : MemLp vx 2 volume)
    (hw : MemLp w 2 volume) (hwx : MemLp wx 2 volume)
    (hdv : HasPeriodicSpaceWeakDeriv L v vx) (hdw : HasPeriodicSpaceWeakDeriv L w wx) :
    HasPeriodicSpaceWeakDeriv L (v * w) (vx * w + v * wx) := by
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hB : B.flip = B := by ext; simp [B]
  have hprod := TauCeti.HasWeakLineDerivOn.bilin hB (hdv.clm_comp B) (hdw.clm_comp B)
    (memLp_spaceCover_iff.2 hv) (B.comp_memLp' (memLp_spaceCover_iff.2 hvx))
    (memLp_spaceCover_iff.2 hw) (B.comp_memLp' (memLp_spaceCover_iff.2 hwx))
  refine (hprod.congr_ae (.of_forall fun x ↦ by simp [B])).congr_ae_deriv (.of_forall fun x ↦ ?_)
  simp only [B, ContinuousLinearMap.mul_apply', spaceCover_add, spaceCover_mul,
    Pi.add_apply, Pi.mul_apply]
  ring

private def spaceWeakDerivStep {L : ℝ} (v : AddCircle L → ℝ) : AddCircle L → ℝ := by
  classical
  exact
    if ContDiff ℝ 1 (spaceCover v) then periodicSpaceDeriv v
    else if h : ∃ vx : AddCircle L → ℝ, HasPeriodicSpaceWeakDeriv L v vx then Classical.choose h
    else 0

/-- Iterated canonical weak spatial derivative `∂_x^β u₀` on `AddCircle L`. -/
def spaceWeakDeriv {L : ℝ} [Fact (0 < L)] : ℕ → (AddCircle L → ℝ) → AddCircle L → ℝ
  | 0, u₀ => u₀
  | β + 1, u₀ => spaceWeakDerivStep (spaceWeakDeriv β u₀)

@[simp] theorem spaceWeakDeriv_zero {L : ℝ} [Fact (0 < L)] (u₀ : AddCircle L → ℝ) :
    spaceWeakDeriv 0 u₀ = u₀ := by rfl

theorem spaceWeakDeriv_succ {L : ℝ} [Fact (0 < L)] (β : ℕ) (u₀ : AddCircle L → ℝ) :
    spaceWeakDeriv (β + 1) u₀ = spaceWeakDeriv 1 (spaceWeakDeriv β u₀) := by rfl

/-- Classical `C^1` periodic functions have `periodicSpaceDeriv` as their weak spatial
derivative. -/
theorem hasPeriodicSpaceWeakDeriv_of_contDiff {L : ℝ} (v : AddCircle L → ℝ)
    (hv : ContDiff ℝ 1 (spaceCover v)) :
    HasPeriodicSpaceWeakDeriv L v (periodicSpaceDeriv v) := by
  have hloc : LocallyIntegrableOn (spaceCover v) (periodicInterval L) volume :=
    hv.continuous.locallyIntegrable.locallyIntegrableOn _
  have hloc' : LocallyIntegrableOn (spaceCover (periodicSpaceDeriv v))
      (periodicInterval L) volume := by
    have heq : spaceCover (periodicSpaceDeriv v) = deriv (spaceCover v) := by ext x; simp
    exact heq ▸ (hv.continuous_deriv le_rfl).locallyIntegrable.locallyIntegrableOn _
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hloc hloc' fun x _ ↦ ?_
  simpa using (((hv.differentiable one_ne_zero x).hasDerivAt).hasFDerivAt).hasLineDerivAt 1

private theorem exists_periodic_space_step {L : ℝ} [hL : Fact (0 < L)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {v : AddCircle L → ℝ}
    (hv : MemPeriodicSpaceWkp L p (k + 1) v) :
    ∃ vx : AddCircle L → ℝ,
      HasPeriodicSpaceWeakDeriv L v vx ∧ MemPeriodicSpaceWkp L p k vx := by
  obtain ⟨w, hw⟩ := hv
  obtain ⟨d, hd⟩ := TauCeti.Wkp.exists_hasWeakLineDerivOn_value k w (1 : ℝ)
  have hd_v := hd.congr_ae hw
  let V : Opens ℝ := ⟨Ioo (-L) L, isOpen_Ioo⟩
  have hsub1 : V ≤ periodicInterval L := Ioo_subset_Ioo_right (by linarith [hL.out])
  have hmaps : MapsTo (· + L) V (periodicInterval L) := fun _ hx ↦
    ⟨by linarith [hx.1, hL.out], by linarith [hx.2]⟩
  have hd_shift := (hd_v.comp_add_right hmaps).congr_ae (.of_forall (periodic_spaceCover v))
  have hvx_ae := liftIoc_spaceCover_ae_eq (hd_shift.ae_eq (hd_v.mono hsub1))
  exact ⟨AddCircle.liftIoc L 0 (TauCeti.Wkp.value k d),
    hd_v.congr_ae_deriv hvx_ae.symm, ⟨d, hvx_ae.symm⟩⟩

/-- Whenever `v` admits a weak spatial derivative on `AddCircle L`, `spaceWeakDeriv 1 v` is a
canonical representative of that weak derivative. -/
theorem hasPeriodicSpaceWeakDeriv_spaceWeakDeriv_one {L : ℝ} [Fact (0 < L)]
    {v vx : AddCircle L → ℝ} (h : HasPeriodicSpaceWeakDeriv L v vx) :
    HasPeriodicSpaceWeakDeriv L v (spaceWeakDeriv 1 v) := by
  classical
  change HasPeriodicSpaceWeakDeriv L v (spaceWeakDerivStep v)
  dsimp only [spaceWeakDerivStep]
  split_ifs with hc hex
  · exact hasPeriodicSpaceWeakDeriv_of_contDiff v hc
  · exact Classical.choose_spec hex
  · exact absurd ⟨vx, h⟩ hex

/-- For `C^1` periodic functions, `spaceWeakDeriv 1 v` coincides pointwise with
`periodicSpaceDeriv v`. -/
theorem spaceWeakDeriv_eq_periodicSpaceDeriv_of_contDiff {L : ℝ} [Fact (0 < L)]
    (v : AddCircle L → ℝ) (hv : ContDiff ℝ 1 (spaceCover v)) :
    spaceWeakDeriv 1 v = periodicSpaceDeriv v := by
  classical
  change spaceWeakDerivStep v = periodicSpaceDeriv v
  simp [spaceWeakDerivStep, hv]

/-- Iterated spatial Sobolev membership, `L^p` bounds, and step-by-step weak derivatives for
`spaceWeakDeriv β u₀` when `u₀ ∈ W^{m,p}(AddCircle L)`. -/
theorem memPeriodicSpaceWkp_and_weakDeriv_spaceWeakDeriv {L : ℝ} [Fact (0 < L)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ} {u₀ : AddCircle L → ℝ}
    (hu₀ : MemPeriodicSpaceWkp L p m u₀) :
    (∀ β ≤ m, MemPeriodicSpaceWkp L p (m - β) (spaceWeakDeriv β u₀) ∧
      MemLp (spaceWeakDeriv β u₀) p volume) ∧
    (∀ β, β + 1 ≤ m →
      HasPeriodicSpaceWeakDeriv L (spaceWeakDeriv β u₀) (spaceWeakDeriv (β + 1) u₀)) := by
  have hchain : ∀ β ≤ m, MemPeriodicSpaceWkp L p (m - β) (spaceWeakDeriv β u₀) := by
    intro β hβ
    induction β with
    | zero => simpa using hu₀
    | succ β ih =>
      have hprev : MemPeriodicSpaceWkp L p ((m - (β + 1)) + 1) (spaceWeakDeriv β u₀) := by
        simpa [show m - β = (m - (β + 1)) + 1 by omega] using ih (by omega)
      obtain ⟨vx, hvx, ⟨d, hd⟩⟩ := exists_periodic_space_step hprev
      exact ⟨d, hd.trans (ae_eq_spaceCover_iff.2
        (hvx.ae_eq (hasPeriodicSpaceWeakDeriv_spaceWeakDeriv_one hvx)))⟩
  refine ⟨fun β hβ ↦ ⟨hchain β hβ, ?_⟩, fun β hβ ↦ ?_⟩
  · obtain ⟨d, hd⟩ := hchain β hβ
    exact memLp_spaceCover_iff.1 ((Lp.memLp (TauCeti.Wkp.value (m - β) d)).ae_eq hd)
  · have hprev : MemPeriodicSpaceWkp L p ((m - (β + 1)) + 1) (spaceWeakDeriv β u₀) := by
      simpa [show m - β = (m - (β + 1)) + 1 by omega] using hchain β (by omega)
    obtain ⟨vx, hvx, -⟩ := exists_periodic_space_step hprev
    exact hasPeriodicSpaceWeakDeriv_spaceWeakDeriv_one hvx

/-- The integral over `AddCircle L` of an integrable weak spatial derivative vanishes. -/
theorem HasPeriodicSpaceWeakDeriv.integral_eq_zero {L : ℝ} [hL : Fact (0 < L)]
    {v vx : AddCircle L → ℝ} (hd : HasPeriodicSpaceWeakDeriv L v vx)
    (hvx : Integrable vx volume) :
    ∫ x : AddCircle L, vx x = 0 := by
  have hvx_int : IntegrableOn (spaceCover vx) (Ioo (-L) (2 * L)) volume :=
    memLp_one_iff_integrable.1 (memLp_spaceCover_iff.2 (memLp_one_iff_integrable.2 hvx))
  obtain ⟨g, hgc, hgae⟩ := hd.exists_continuousOn_ae_eq hvx_int
  have hsub : Ioo (-L) L ⊆ Ioo (-L) (2 * L) := Ioo_subset_Ioo_right (by linarith [hL.out])
  have hmp : MeasurePreserving (· + L) (volume.restrict (Ioo (-L) L))
      (volume.restrict (Ioo 0 (2 * L))) := by
    convert measurePreserving_shift_Ioo L 0 (2 * L) using 3 <;> ring
  have hgae_right : spaceCover v =ᵐ[volume.restrict (Ioo 0 (2 * L))] g :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by linarith [hL.out])) hgae
  have hshift_ae : (fun x ↦ g (x + L)) =ᵐ[volume.restrict (Ioo (-L) L)] g := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hgae_right,
      ae_restrict_of_ae_restrict_of_subset hsub hgae] with x hx1 hx2
    have hx1' : spaceCover v (x + L) = g (x + L) := hx1
    exact hx1'.symm.trans ((periodic_spaceCover v x).trans hx2)
  have hg_shift_cont : ContinuousOn (fun x ↦ g (x + L)) (Ioo (-L) L) :=
    hgc.comp (continuous_id.add continuous_const).continuousOn fun _ hx ↦
      ⟨by linarith [hx.1, hL.out], by linarith [hx.2]⟩
  have hg_eq := Measure.eqOn_open_of_ae_eq hshift_ae isOpen_Ioo hg_shift_cont
    (hgc.mono (hsub.trans Ioo_subset_Icc_self))
  have hg0L : g L = g 0 := by simpa using hg_eq ⟨by linarith [hL.out], hL.out⟩
  have hftc := hd.integral_eq_sub hvx_int hgc hgae
    (show (0 : ℝ) ∈ Icc (-L) (2 * L) from ⟨by linarith [hL.out], by linarith [hL.out]⟩)
    (show L ∈ Icc (-L) (2 * L) from ⟨by linarith [hL.out], by linarith [hL.out]⟩)
  rw [← AddCircle.intervalIntegral_preimage L 0 vx, zero_add]
  exact hftc.trans (sub_eq_zero.2 hg0L)

/-- Periodic spatial integration by parts for `H^1(AddCircle L)` functions:
`∫_Ω v ∂_x w = - ∫_Ω (∂_x v) w`. -/
theorem HasPeriodicSpaceWeakDeriv.integral_mul_eq_neg {L : ℝ} [Fact (0 < L)]
    {v vx w wx : AddCircle L → ℝ}
    (hv : MemLp v 2 volume) (hvx : MemLp vx 2 volume)
    (hw : MemLp w 2 volume) (hwx : MemLp wx 2 volume)
    (hdv : HasPeriodicSpaceWeakDeriv L v vx) (hdw : HasPeriodicSpaceWeakDeriv L w wx) :
    (∫ x : AddCircle L, v x * wx x) = -∫ x : AddCircle L, vx x * w x := by
  have hint1 : Integrable (fun x ↦ vx x * w x) volume := hvx.integrable_mul hw
  have hint2 : Integrable (fun x ↦ v x * wx x) volume := hv.integrable_mul hwx
  have hzero : ∫ x : AddCircle L, (vx x * w x + v x * wx x) = 0 :=
    (hdv.mul hv hvx hw hwx hdw).integral_eq_zero (hint1.add hint2)
  linarith [hzero, integral_add hint1 hint2]

/-- Classical periodic spatial derivative has zero integral over `AddCircle L`. -/
theorem integral_periodicSpaceDeriv_eq_zero {L : ℝ} [Fact (0 < L)]
    {v : AddCircle L → ℝ} (hv : ContDiff ℝ 1 (spaceCover v)) :
    ∫ x : AddCircle L, periodicSpaceDeriv v x = 0 :=
  (hasPeriodicSpaceWeakDeriv_of_contDiff v hv).integral_eq_zero
    (memLp_one_iff_integrable.1 (memLp_of_continuous_addCircle
      (continuous_periodic_lift _ (hv.continuous_deriv le_rfl))))

/-- Classical periodic integration by parts on `AddCircle L`. -/
theorem integral_mul_periodicSpaceDeriv_eq_neg {L : ℝ} [Fact (0 < L)]
    {v w : AddCircle L → ℝ} (hv : ContDiff ℝ 1 (spaceCover v))
    (hw : ContDiff ℝ 1 (spaceCover w)) :
    (∫ x : AddCircle L, v x * periodicSpaceDeriv w x) =
      -∫ x : AddCircle L, periodicSpaceDeriv v x * w x :=
  (hasPeriodicSpaceWeakDeriv_of_contDiff v hv).integral_mul_eq_neg
    (memLp_of_continuous_addCircle (continuous_of_contDiff_spaceCover hv))
    (memLp_of_continuous_addCircle (continuous_periodic_lift _ (hv.continuous_deriv le_rfl)))
    (memLp_of_continuous_addCircle (continuous_of_contDiff_spaceCover hw))
    (memLp_of_continuous_addCircle (continuous_periodic_lift _ (hw.continuous_deriv le_rfl)))
    (hasPeriodicSpaceWeakDeriv_of_contDiff w hw)

/-! ### Section 3: Nonlinear flux regularity (`f`), periodic chain rule, and relative flux -/

/-- Every `f ∈ W^{2,∞}_{\mathrm{loc}}(ℝ)` is globally `C^1`. -/
theorem MemW2InftyLoc.contDiff_one {f : ℝ → ℝ} (hf : MemW2InftyLoc f) :
    ContDiff ℝ 1 f := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  set R : ℝ := |x₀| + 2
  have hR : 0 < R := by positivity
  have hx₀ : x₀ ∈ Ioo (-R) R := ⟨by linarith [neg_abs_le x₀], by linarith [le_abs_self x₀]⟩
  obtain ⟨w, hw⟩ := hf.2 R hR
  obtain ⟨w₁, hdw₁⟩ := TauCeti.Wkp.exists_hasWeakLineDerivOn_value 1 w (1 : ℝ)
  obtain ⟨w₂, hdw₂⟩ := TauCeti.Wkp.exists_hasWeakLineDerivOn_value 0 w₁ (1 : ℝ)
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (-R) R)) :=
    Real.isFiniteMeasure_restrict_Ioo (-R) R
  obtain ⟨g, hgc, hgae⟩ := hdw₂.exists_continuousOn_ae_eq
    ((Lp.memLp (TauCeti.Wkp.value 0 w₂)).integrable le_top)
  have hdf : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (-R) R, isOpen_Ioo⟩ f g 1 :=
    (hdw₁.congr_ae hw).congr_ae_deriv hgae
  let G : ℝ → ℝ →L[ℝ] ℝ :=
    fun x ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (g x)
  have hdf_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioo (-R) R, isOpen_Ioo⟩ f G := by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro c
    have hc := hdf.smul_direction c; rw [smul_eq_mul, mul_one] at hc
    exact hc.congr_ae_deriv (.of_forall fun x ↦ by simp [G])
  have hGc : ContDiffOn ℝ (0 : ℕ) G (Ioo (-R) R) := by
    rw [Nat.cast_zero, contDiffOn_zero]
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ
      (ContinuousLinearMap.id ℝ ℝ)).continuous).comp_continuousOn (hgc.mono Ioo_subset_Icc_self)
  have hc1_on : ContDiffOn ℝ 1 f (Ioo (-R) R) := by
    exact_mod_cast hdf_fderiv.contDiffOn_succ hf.1.continuousOn hGc
  exact hc1_on.contDiffAt (isOpen_Ioo.mem_nhds hx₀)

/-- Every globally `C^2` function belongs to `W^{2,∞}_{\mathrm{loc}}(ℝ)`. -/
theorem memW2InftyLoc_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    MemW2InftyLoc f := by
  refine ⟨hf.continuous, fun R _ ↦ ?_⟩
  refine TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn 2 hf.contDiffOn fun i hi ↦ ?_
  have hci : Continuous (iteratedFDeriv ℝ i f) :=
    hf.continuous_iteratedFDeriv (by exact_mod_cast hi)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hci.continuousOn : ContinuousOn (iteratedFDeriv ℝ i f) (Icc (-R) R))
  refine memLp_top_of_bound (hci.continuousOn.aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hC x (Ioo_subset_Icc_self hx)

private theorem abs_taylor_rem_le_of_lipschitz_deriv {f : ℝ → ℝ} {M a b : ℝ} (hf : ContDiff ℝ 1 f)
    (hlip : ∀ t ∈ uIcc a b, |deriv f t - deriv f a| ≤ 2 * M * |t - a|) :
    |f b - f a - deriv f a * (b - a)| ≤ M * (b - a) ^ 2 := by
  have hdfc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hftc : ∫ t in a..b, deriv f t = f b - f a :=
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ hf.differentiable one_ne_zero x) (hdfc.intervalIntegrable a b)
  have hconst : ∫ t in a..b, deriv f a = deriv f a * (b - a) := by simp [mul_comm]
  have hrem : f b - f a - deriv f a * (b - a) = ∫ t in a..b, (deriv f t - deriv f a) := by
    rw [← hftc, ← hconst,
      ← intervalIntegral.integral_sub (hdfc.intervalIntegrable a b) intervalIntegrable_const]
  rw [hrem]
  rcases le_total a b with hab | hba
  · have hprim : ∀ t, HasDerivAt (fun s ↦ M * (s - a) ^ 2) (2 * M * (t - a)) t := fun t ↦ by
      refine ((((hasDerivAt_id t).sub_const a).pow 2).const_mul M).congr_deriv ?_
      simp only [id_eq]; ring
    have hint_rhs : ∫ t in a..b, 2 * M * (t - a) = M * (b - a) ^ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hprim x)
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b)]
      ring
    calc |∫ t in a..b, (deriv f t - deriv f a)|
        ≤ ∫ t in a..b, |deriv f t - deriv f a| := by
          simpa only [Real.norm_eq_abs] using
            (intervalIntegral.norm_integral_le_integral_norm
              (f := fun t ↦ deriv f t - deriv f a) (μ := volume) hab)
      _ ≤ ∫ t in a..b, 2 * M * (t - a) :=
          intervalIntegral.integral_mono_on hab
            ((hdfc.sub continuous_const).norm.intervalIntegrable a b)
            ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b)
            fun t ht ↦ by
              simpa only [abs_of_nonneg (sub_nonneg.2 ht.1)] using hlip t (uIcc_of_le hab ▸ ht)
      _ = M * (b - a) ^ 2 := hint_rhs
  · rw [intervalIntegral.integral_symm b a, abs_neg]
    have hprim : ∀ t, HasDerivAt (fun s ↦ -M * (a - s) ^ 2) (2 * M * (a - t)) t := fun t ↦ by
      refine ((((hasDerivAt_const t a).sub (hasDerivAt_id t)).pow 2).const_mul (-M)).congr_deriv
        ?_
      simp only [Pi.sub_apply, id_eq]; ring
    have hint_rhs : ∫ t in b..a, 2 * M * (a - t) = M * (b - a) ^ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hprim x)
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable b a)]
      ring
    calc |∫ t in b..a, (deriv f t - deriv f a)|
        ≤ ∫ t in b..a, |deriv f t - deriv f a| := by
          simpa only [Real.norm_eq_abs] using
            (intervalIntegral.norm_integral_le_integral_norm
              (f := fun t ↦ deriv f t - deriv f a) (μ := volume) hba)
      _ ≤ ∫ t in b..a, 2 * M * (a - t) :=
          intervalIntegral.integral_mono_on hba
            ((hdfc.sub continuous_const).norm.intervalIntegrable b a)
            ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable b a)
            fun t ht ↦ by
              have hta : |t - a| = a - t := by
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
              simpa only [hta] using hlip t (uIcc_of_ge hba ▸ ht)
      _ = M * (b - a) ^ 2 := hint_rhs

/-- Global Lipschitz `deriv f` and quadratic Taylor remainder bound for
`f ∈ W^{2,∞}_{\mathrm{loc}}(ℝ)` with `f'' ∈ L^∞(ℝ)`. -/
theorem MemW2InftyLoc.exists_taylor_sq_and_lipschitz_deriv {f : ℝ → ℝ}
    (hf : MemW2InftyLoc f) (hf₂ : HasBoundedSecondWeakDeriv f) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ a b : ℝ, |f b - f a - deriv f a * (b - a)| ≤ M * (b - a) ^ 2) ∧
      (∀ a b : ℝ, |deriv f b - deriv f a| ≤ 2 * M * |b - a|) := by
  have hfc1 : ContDiff ℝ 1 f := hf.contDiff_one
  have hdfc : Continuous (deriv f) := hfc1.continuous_deriv le_rfl
  obtain ⟨f₂, hdf₂, hmem⟩ := hf₂
  set K : ℝ := (eLpNorm f₂ ⊤ volume).toReal
  have hae_bound : ∀ᵐ x : ℝ ∂volume, ‖f₂ x‖ ≤ K := by
    filter_upwards [ae_le_eLpNormEssSup (f := f₂) (μ := volume)] with x hx
    rwa [← ENNReal.ofReal_le_iff_le_toReal hmem.eLpNorm_lt_top.ne, ofReal_norm,
      eLpNorm_exponent_top hmem.aestronglyMeasurable]
  obtain ⟨c, hc⟩ := hdf₂.exists_ae_eq_add_intervalIntegral_top 0
  have hint_f₂ : ∀ a b : ℝ, IntervalIntegrable f₂ volume a b := fun a b ↦
    ⟨(hmem.restrict (Ioc a b)).integrable le_top, (hmem.restrict (Ioc b a)).integrable le_top⟩
  have hprim_cont : Continuous (fun t ↦ c + ∫ s in (0 : ℝ)..t, f₂ s) :=
    continuous_const.add (intervalIntegral.continuous_primitive hint_f₂ 0)
  have hderiv_eq : ∀ t : ℝ, deriv f t = c + ∫ s in (0 : ℝ)..t, f₂ s := fun t ↦
    Measure.eqOn_open_of_ae_eq (by simpa only [Measure.restrict_univ] using hc) isOpen_univ
      hdfc.continuousOn hprim_cont.continuousOn (mem_univ t)
  have hlip : ∀ a b : ℝ, |deriv f b - deriv f a| ≤ K * |b - a| := fun a b ↦ by
    have hdiff : deriv f b - deriv f a = ∫ s in a..b, f₂ s := by
      rw [hderiv_eq b, hderiv_eq a, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hint_f₂ 0 b) (hint_f₂ 0 a)]
    rw [hdiff, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const_ae (hae_bound.mono fun _ hx _ ↦ hx)
  refine ⟨K / 2, by positivity, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · refine abs_taylor_rem_le_of_lipschitz_deriv hfc1 fun t _ ↦ ?_
    simpa only [mul_div_cancel₀ K two_ne_zero] using hlip a t
  · simpa only [mul_div_cancel₀ K two_ne_zero] using hlip a b

/-- Compact-interval quadratic Taylor remainder bound for `f ∈ C^2(ℝ)`. -/
theorem exists_taylor_sq_on_Icc_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ a ∈ Icc (-R) R, ∀ b ∈ Icc (-R) R,
        |f b - f a - deriv f a * (b - a)| ≤ M * (b - a) ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hdf1 : ContDiff ℝ 1 (deriv f) := by
    simpa only [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] using
      (contDiff_succ_iff_deriv.1 hf).2.2
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hdf1.continuous_deriv le_rfl).continuousOn : ContinuousOn (deriv (deriv f)) (Icc (-R) R))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨by linarith, by linarith⟩)
  have hlip_Icc : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
      |deriv f y - deriv f x| ≤ K * |y - x| := fun x hx y hy ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ hdf1.differentiable one_ne_zero z) (fun z hz ↦ hK z hz) hx hy
  refine ⟨K / 2, by positivity, fun a ha b hb ↦ ?_⟩
  refine abs_taylor_rem_le_of_lipschitz_deriv hf1 fun t ht ↦ ?_
  simpa only [mul_div_cancel₀ K two_ne_zero] using hlip_Icc a ha t (uIcc_subset_Icc ha hb ht)

/-- Periodic spatial chain rule on `AddCircle L`: for `f ∈ C^1(ℝ)` and `u` with weak spatial
derivative `ux ∈ L^2(AddCircle L)`, `f ∘ u ∈ L^∞(AddCircle L)` has weak spatial derivative
`(f' ∘ u) ∂_x u ∈ L^2(AddCircle L)`. -/
theorem HasPeriodicSpaceWeakDeriv.comp_contDiff_one {L : ℝ} [Fact (0 < L)]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u ux : AddCircle L → ℝ} (hux : MemLp ux 2 volume)
    (hdu : HasPeriodicSpaceWeakDeriv L u ux) :
    MemLp (fun x ↦ f (u x)) ⊤ volume ∧
      MemLp (fun x ↦ deriv f (u x) * ux x) 2 volume ∧
      HasPeriodicSpaceWeakDeriv L (fun x ↦ f (u x)) (fun x ↦ deriv f (u x) * ux x) := by
  have hux_int : IntegrableOn (spaceCover ux) (Ioo (-L) (2 * L)) volume :=
    memLp_one_iff_integrable.1 (memLp_spaceCover_iff.2 (hux.mono_exponent one_le_two))
  obtain ⟨g, hgc, hgae⟩ := hdu.exists_continuousOn_ae_eq hux_int
  have hdf_g : TauCeti.HasWeakFDerivOn volume (periodicInterval L) g
      (fun x ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (spaceCover ux x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro c
    have hc := (TauCeti.HasWeakLineDerivOn.congr_ae hdu hgae).smul_direction c
    rw [smul_eq_mul, mul_one] at hc
    exact hc.congr_ae_deriv (.of_forall fun _ ↦ by simp)
  have hchain_f := hdf_g.contDiff_comp (hgc.mono Ioo_subset_Icc_self) hf
  have hchain : TauCeti.HasWeakLineDerivOn volume (periodicInterval L)
      (fun x ↦ f (g x)) (fun x ↦ deriv f (g x) * spaceCover ux x) 1 :=
    (hchain_f.hasWeakLineDerivOn 1).congr_ae_deriv (.of_forall fun _ ↦ by
      simp [fderiv_eq_smul_deriv, mul_comm])
  have hfg_ae : (fun x ↦ f (g x)) =ᵐ[volume.restrict (periodicInterval L)]
      spaceCover (fun x ↦ f (u x)) := hgae.symm.fun_comp f
  have hdfg_ae :
      (fun x ↦ deriv f (g x) * spaceCover ux x) =ᵐ[volume.restrict (periodicInterval L)]
        spaceCover (fun x ↦ deriv f (u x) * ux x) := by
    filter_upwards [hgae] with x hx
    change deriv f (g x) * spaceCover ux x = deriv f (spaceCover u x) * spaceCover ux x; rw [hx]
  have hdfg_comm_ae :
      (spaceCover ux * fun x ↦ deriv f (g x)) =ᵐ[volume.restrict (periodicInterval L)]
        spaceCover (fun x ↦ deriv f (u x) * ux x) := by
    filter_upwards [hgae] with x hx
    change spaceCover ux x * deriv f (g x) = deriv f (spaceCover u x) * spaceCover ux x
    rw [hx, mul_comm]
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.comp_continuousOn hgc)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuous_deriv le_rfl).comp_continuousOn hgc)
  have hfu_top : MemLp (spaceCover (fun x ↦ f (u x))) ⊤
      (volume.restrict (periodicInterval L)) := by
    refine (memLp_top_of_bound
      ((hf.continuous.comp_continuousOn (hgc.mono Ioo_subset_Icc_self)).aestronglyMeasurable
        measurableSet_Ioo) M₁ ?_).ae_eq hfg_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      using hM₁ x (Ioo_subset_Icc_self hx)
  have hdfu_top : MemLp (fun x ↦ deriv f (g x)) ⊤ (volume.restrict (periodicInterval L)) := by
    refine memLp_top_of_bound
      (((hf.continuous_deriv le_rfl).comp_continuousOn
        (hgc.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo) M₂ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      using hM₂ x (Ioo_subset_Icc_self hx)
  exact ⟨memLp_spaceCover_iff.1 hfu_top,
    memLp_spaceCover_iff.1 (((memLp_spaceCover_iff.2 hux).mul hdfu_top).ae_eq hdfg_comm_ae),
    (hchain.congr_ae hfg_ae).congr_ae_deriv hdfg_ae⟩

/-- For continuous `g : ℝ → ℝ` and `u` with weak spatial derivative `ux ∈ L^2(AddCircle L)`,
`∫_Ω g(u) ∂_x u = 0`. -/
theorem HasPeriodicSpaceWeakDeriv.integral_comp_mul_eq_zero {L : ℝ} [Fact (0 < L)]
    {g : ℝ → ℝ} (hg : Continuous g)
    {u ux : AddCircle L → ℝ} (hux : MemLp ux 2 volume)
    (hdu : HasPeriodicSpaceWeakDeriv L u ux) :
    ∫ x : AddCircle L, g (u x) * ux x = 0 := by
  let G : ℝ → ℝ := fun a ↦ ∫ s in (0 : ℝ)..a, g s
  have hGd : ∀ a, HasDerivAt G (g a) a := fun a ↦ (hg.integral_hasStrictDerivAt 0 a).hasDerivAt
  have hGc1 : ContDiff ℝ 1 G :=
    contDiff_one_iff_deriv.2 ⟨fun a ↦ (hGd a).differentiableAt,
      (funext fun a ↦ (hGd a).deriv) ▸ hg⟩
  obtain ⟨-, hG'2, hdG⟩ := hdu.comp_contDiff_one hGc1 hux
  simpa only [fun x ↦ (hGd (u x)).deriv] using hdG.integral_eq_zero (hG'2.integrable one_le_two)

/-- Entropy-flux cancellation `∫_Ω u f'(u) ∂_x u = 0` for `f ∈ C^1(ℝ)` and `u` with weak spatial
derivative `ux ∈ L^2(AddCircle L)`. -/
theorem HasPeriodicSpaceWeakDeriv.integral_mul_deriv_comp_mul_eq_zero {L : ℝ} [Fact (0 < L)]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u ux : AddCircle L → ℝ} (hux : MemLp ux 2 volume)
    (hdu : HasPeriodicSpaceWeakDeriv L u ux) :
    ∫ x : AddCircle L, u x * deriv f (u x) * ux x = 0 :=
  hdu.integral_comp_mul_eq_zero (g := fun a : ℝ ↦ a * deriv f a)
    (continuous_id.mul (hf.continuous_deriv le_rfl)) hux

/-- Relative flux integration-by-parts identity on `AddCircle L`:
`∫_Ω (-(q₀ - u) f'(u) ∂_x u - f(u) ∂_x (q₀ - u)) = 0` for `q₀, u ∈ H^1(AddCircle L)`. -/
theorem integral_relative_flux_ibp_eq_zero {L : ℝ} [Fact (0 < L)]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {q₀ q₀x u ux : AddCircle L → ℝ}
    (hq₀ : MemLp q₀ 2 volume) (hq₀x : MemLp q₀x 2 volume)
    (hu : MemLp u 2 volume) (hux : MemLp ux 2 volume)
    (hdq₀ : HasPeriodicSpaceWeakDeriv L q₀ q₀x) (hdu : HasPeriodicSpaceWeakDeriv L u ux) :
    ∫ x : AddCircle L,
      (-(q₀ x - u x) * deriv f (u x) * ux x - f (u x) * (q₀x x - ux x)) = 0 := by
  obtain ⟨hfu_top, hdfu_two, hdfu⟩ := hdu.comp_contDiff_one hf hux
  have hfu_two : MemLp (fun x ↦ f (u x)) 2 volume := hfu_top.mono_exponent le_top
  have hibp := hdfu.integral_mul_eq_neg hfu_two hdfu_two (hq₀.sub hu) (hq₀x.sub hux) (hdq₀.sub hdu)
  have hint1 : Integrable (fun x ↦ -(q₀ x - u x) * deriv f (u x) * ux x) volume :=
    ((hq₀.sub hu).integrable_mul hdfu_two).neg.congr (.of_forall fun x ↦ by
      simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply]; ring)
  have hint2 : Integrable (fun x ↦ f (u x) * (q₀x x - ux x)) volume :=
    hfu_two.integrable_mul (hq₀x.sub hux)
  have h1_eq : (∫ x : AddCircle L, -(q₀ x - u x) * deriv f (u x) * ux x) =
      -∫ x : AddCircle L, (deriv f (u x) * ux x) * (q₀ x - u x) := by
    rw [← integral_neg]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  have hibp' : (∫ x : AddCircle L, f (u x) * (q₀x x - ux x)) =
      -∫ x : AddCircle L, (deriv f (u x) * ux x) * (q₀ x - u x) := by
    simpa only [Pi.sub_apply] using hibp
  linarith [integral_sub hint1 hint2, h1_eq, hibp']

/-- Weak-form relative flux identity requiring **no** spatial derivative on `q₀`: for any
`q₀ ∈ L^2(AddCircle L)` with `f ∘ q₀ ∈ L^2(AddCircle L)` and `u ∈ H^1(AddCircle L)`,
`∫_Ω (f(q₀) ∂_x u - q₀ f'(u) ∂_x u) = ∫_Ω (f(q₀) - f(u) - f'(u)(q₀ - u)) ∂_x u`. -/
theorem integral_relative_flux_weak_eq {L : ℝ} [Fact (0 < L)]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {q₀ u ux : AddCircle L → ℝ}
    (hq₀ : MemLp q₀ 2 volume) (hfq₀ : MemLp (fun x ↦ f (q₀ x)) 2 volume)
    (hu : MemLp u 2 volume) (hux : MemLp ux 2 volume)
    (hdu : HasPeriodicSpaceWeakDeriv L u ux) :
    (∫ x : AddCircle L, (f (q₀ x) * ux x - q₀ x * deriv f (u x) * ux x)) =
      ∫ x : AddCircle L, (f (q₀ x) - f (u x) - deriv f (u x) * (q₀ x - u x)) * ux x := by
  obtain ⟨hfu_top, hdfu_two, -⟩ := hdu.comp_contDiff_one hf hux
  have hfu_two : MemLp (fun x ↦ f (u x)) 2 volume := hfu_top.mono_exponent le_top
  have hi12 : Integrable (fun x ↦ f (q₀ x) * ux x - q₀ x * deriv f (u x) * ux x) volume :=
    (hfq₀.integrable_mul hux).sub ((hq₀.integrable_mul hdfu_two).congr (.of_forall fun _ ↦ by
      simp only [Pi.mul_apply]; ring))
  have hi3 : Integrable (fun x ↦ f (u x) * ux x) volume := hfu_two.integrable_mul hux
  have hi4 : Integrable (fun x ↦ u x * deriv f (u x) * ux x) volume :=
    (hu.integrable_mul hdfu_two).congr (.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hz1 := hdu.integral_comp_mul_eq_zero hf.continuous hux
  have hz2 := hdu.integral_mul_deriv_comp_mul_eq_zero hf hux
  have hcongr :
      (∫ x : AddCircle L, (f (q₀ x) - f (u x) - deriv f (u x) * (q₀ x - u x)) * ux x) =
        ∫ x : AddCircle L,
          (((f (q₀ x) * ux x - q₀ x * deriv f (u x) * ux x) - f (u x) * ux x) +
            u x * deriv f (u x) * ux x) :=
    integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hcongr,
    integral_add (f := fun x ↦ (f (q₀ x) * ux x - q₀ x * deriv f (u x) * ux x) - f (u x) * ux x)
      (g := fun x ↦ u x * deriv f (u x) * ux x) (hi12.sub hi3) hi4,
    integral_sub (f := fun x ↦ f (q₀ x) * ux x - q₀ x * deriv f (u x) * ux x)
      (g := fun x ↦ f (u x) * ux x) hi12 hi3,
    hz1, hz2, sub_zero, add_zero]

/-! ### Section 4: Spacetime weak partial derivatives and initial `L^2` traces -/

private theorem preimage_toLp_periodicSlab (L T : ℝ) :
    WithLp.toLp 2 ⁻¹' (periodicSlab L T : Set (WithLp 2 (ℝ × ℝ))) =
      Ioo 0 T ×ˢ Ioo (-L) (2 * L) := by ext z; simp

/-- `WithLp.toLp 2` is measure-preserving from `(0, T) × (-L, 2L)` onto `periodicSlab L T`. -/
theorem measurePreserving_toLp_periodicSlab (L T : ℝ) :
    MeasurePreserving (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (periodicInterval L)))
      (volume.restrict (periodicSlab L T)) := by
  have hmp := (WithLp.volume_preserving_toLp ℝ ℝ).restrict_preimage_emb
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding (periodicSlab L T)
  rw [preimage_toLp_periodicSlab, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmp
  exact hmp

theorem memLp_spacetimeCover_iff {L T : ℝ} [hL : Fact (0 < L)] {p : ℝ≥0∞}
    {u : ℝ → AddCircle L → ℝ} :
    MemLp (spacetimeCover u) p (volume.restrict (periodicSlab L T)) ↔
      MemLp (Function.uncurry u) p ((volume.restrict (Ioo 0 T)).prod volume) := by
  have htoLp :
      MemLp (spacetimeCover u) p (volume.restrict (periodicSlab L T)) ↔
        MemLp (fun z : ℝ × ℝ ↦ u z.1 z.2) p
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict (periodicInterval L))) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa only [Function.comp_def, spacetimeCover_apply, WithLp.ofLp_toLp] using
        h.comp_measurePreserving (measurePreserving_toLp_periodicSlab L T)
    · have hsymm := (measurePreserving_toLp_periodicSlab L T).symm (MeasurableEquiv.toLp 2 (ℝ × ℝ))
      exact (h.comp_measurePreserving hsymm).ae_eq (.of_forall fun _ ↦ rfl)
  rw [htoLp]
  constructor
  · intro h
    have hsub : Ioo 0 T ×ˢ Ioc 0 (0 + L) ⊆ Ioo 0 T ×ˢ (periodicInterval L : Set ℝ) :=
      prod_mono subset_rfl (by simpa only [zero_add] using ioc_zero_subset_periodicInterval hL.out)
    have hioc : MemLp (fun z : ℝ × ℝ ↦ u z.1 z.2) p
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioc 0 (0 + L)))) := by
      rw [Measure.prod_restrict] at h ⊢
      exact h.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hpull := hioc.comp_measurePreserving
      ((MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod (measurePreserving_val_equivIoc L))
    refine hpull.ae_eq (.of_forall fun ⟨t, y⟩ ↦ ?_)
    exact congrArg (u t) ((AddCircle.measurableEquivIoc L 0).symm_apply_apply y)
  · intro h
    have hp1 := h.comp_measurePreserving ((MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
      (AddCircle.measurePreserving_mk L (-L)))
    have hp2 := h.comp_measurePreserving ((MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
      (AddCircle.measurePreserving_mk L 0))
    have hp3 := h.comp_measurePreserving ((MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
      (AddCircle.measurePreserving_mk L L))
    rw [Measure.prod_restrict] at hp1 hp2 hp3 ⊢
    have hd12 : Disjoint (Ioo 0 T ×ˢ Ioc (-L) (-L + L)) (Ioo 0 T ×ˢ Ioc (0 : ℝ) (0 + L)) :=
      Set.disjoint_left.2 fun _ hx1 hx2 ↦ by linarith [hx1.2.2, hx2.2.1]
    have hd123 : Disjoint ((Ioo 0 T ×ˢ Ioc (-L) (-L + L)) ∪ (Ioo 0 T ×ˢ Ioc (0 : ℝ) (0 + L)))
        (Ioo 0 T ×ˢ Ioc L (L + L)) :=
      Set.disjoint_left.2 fun _ hx1 hx2 ↦ by
        rcases hx1 with hx1 | hx1 <;> linarith [hx1.2.2, hx2.2.1, hL.out]
    have hmIoc (a b : ℝ) : MeasurableSet (Ioo 0 T ×ˢ Ioc a b) :=
      measurableSet_Ioo.prod measurableSet_Ioc
    have hp12 := memLp_restrict_union_disjoint (hmIoc _ _) (hmIoc _ _) hd12 hp1 hp2
    have hp123 := memLp_restrict_union_disjoint
      ((hmIoc _ _).union (hmIoc _ _)) (hmIoc _ _) hd123 hp12 hp3
    refine hp123.mono_measure (Measure.restrict_mono (fun z hz ↦ ?_) le_rfl)
    rcases periodicInterval_subset_three_periods L hz.2 with (h1 | h2) | h3
    · exact Or.inl (Or.inl ⟨hz.1, h1⟩)
    · exact Or.inl (Or.inr ⟨hz.1, h2⟩)
    · exact Or.inr ⟨hz.1, h3⟩

theorem ae_eq_spacetimeCover_iff {L T : ℝ} [hL : Fact (0 < L)]
    {u₁ u₂ : ℝ → AddCircle L → ℝ} :
    spacetimeCover u₁ =ᵐ[volume.restrict (periodicSlab L T)] spacetimeCover u₂ ↔
      Function.uncurry u₁ =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] Function.uncurry u₂ := by
  have htoLp :
      spacetimeCover u₁ =ᵐ[volume.restrict (periodicSlab L T)] spacetimeCover u₂ ↔
        (fun z : ℝ × ℝ ↦ u₁ z.1 z.2) =ᵐ[(volume.restrict (Ioo 0 T)).prod
          (volume.restrict (periodicInterval L))] (fun z : ℝ × ℝ ↦ u₂ z.1 z.2) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa only [Function.comp_def, spacetimeCover_apply, WithLp.ofLp_toLp] using
        (measurePreserving_toLp_periodicSlab L T).quasiMeasurePreserving.ae_eq_comp h
    · have hsymm := (measurePreserving_toLp_periodicSlab L T).symm (MeasurableEquiv.toLp 2 (ℝ × ℝ))
      exact hsymm.quasiMeasurePreserving.ae_eq_comp h
  rw [htoLp]
  constructor
  · intro h
    have hsub : Ioo 0 T ×ˢ Ioc 0 (0 + L) ⊆ Ioo 0 T ×ˢ (periodicInterval L : Set ℝ) :=
      prod_mono subset_rfl (by simpa only [zero_add] using ioc_zero_subset_periodicInterval hL.out)
    have hioc : (fun z : ℝ × ℝ ↦ u₁ z.1 z.2) =ᵐ[(volume.restrict (Ioo 0 T)).prod
        (volume.restrict (Ioc 0 (0 + L)))] (fun z : ℝ × ℝ ↦ u₂ z.1 z.2) := by
      rw [Measure.prod_restrict] at h ⊢
      exact ae_restrict_of_ae_restrict_of_subset hsub h
    have hpull := ((MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
      (measurePreserving_val_equivIoc L)).quasiMeasurePreserving.ae_eq_comp hioc
    filter_upwards [hpull] with ⟨t, y⟩ hty
    have hy : ((AddCircle.equivIoc L 0 y : ℝ) : AddCircle L) = y :=
      (AddCircle.measurableEquivIoc L 0).symm_apply_apply y
    change u₁ t y = u₂ t y
    simpa only [Prod.map, Function.comp_apply, id_eq, hy] using hty
  · intro h
    have hp1 := ((MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
      (AddCircle.measurePreserving_mk L (-L))).quasiMeasurePreserving.ae_eq_comp h
    have hp2 := ((MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
      (AddCircle.measurePreserving_mk L 0)).quasiMeasurePreserving.ae_eq_comp h
    have hp3 := ((MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
      (AddCircle.measurePreserving_mk L L)).quasiMeasurePreserving.ae_eq_comp h
    rw [Measure.prod_restrict] at hp1 hp2 hp3 ⊢
    refine ae_restrict_of_ae_restrict_of_subset (fun z hz ↦ ?_)
      (ae_eq_restrict_union (ae_eq_restrict_union hp1 hp2) hp3)
    rcases periodicInterval_subset_three_periods L hz.2 with (h1 | h2) | h3
    · exact Or.inl (Or.inl ⟨hz.1, h1⟩)
    · exact Or.inl (Or.inr ⟨hz.1, h2⟩)
    · exact Or.inr ⟨hz.1, h3⟩

private def shiftSlab (L T : ℝ) : Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨{z | (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioo (-L) L},
    (isOpen_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst).inter
      (isOpen_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd)⟩

private theorem liftIoc_spacetimeCover_ae_eq {L T : ℝ} [hL : Fact (0 < L)]
    {F : WithLp 2 (ℝ × ℝ) → ℝ}
    (hshift : (fun z ↦ F (z + L • spaceDir)) =ᵐ[volume.restrict (shiftSlab L T)] F) :
    spacetimeCover (fun t ↦ AddCircle.liftIoc L 0 (fun x ↦ F (WithLp.toLp 2 (t, x))))
      =ᵐ[volume.restrict (periodicSlab L T)] F := by
  have hpre_shift : WithLp.toLp 2 ⁻¹' (shiftSlab L T : Set (WithLp 2 (ℝ × ℝ))) =
      Ioo 0 T ×ˢ Ioo (-L) L := by ext z; simp [shiftSlab]
  have hmp_shift : MeasurePreserving (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo (-L) L)))
      (volume.restrict (shiftSlab L T)) := by
    have hmp := (WithLp.volume_preserving_toLp ℝ ℝ).restrict_preimage_emb
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding (shiftSlab L T)
    rwa [hpre_shift, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmp
  have hshift_prod : (fun z : ℝ × ℝ ↦ F (WithLp.toLp 2 (z.1, z.2 + L)))
      =ᵐ[(volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo (-L) L))]
        fun z : ℝ × ℝ ↦ F (WithLp.toLp 2 z) := by
    filter_upwards [hmp_shift.quasiMeasurePreserving.ae_eq_comp hshift] with ⟨t, x⟩ htx
    have hvec : WithLp.toLp 2 (t, x) + L • spaceDir = WithLp.toLp 2 (t, x + L) :=
      (WithLp.ofLp_injective 2) (by ext <;> simp [spaceDir_def])
    simpa only [Function.comp_apply, hvec] using htx
  have hprod_eq : (fun z : ℝ × ℝ ↦ AddCircle.liftIoc L 0 (fun y ↦ F (WithLp.toLp 2 (z.1, y))) z.2)
      =ᵐ[(volume.restrict (Ioo 0 T)).prod (volume.restrict (periodicInterval L))]
        fun z : ℝ × ℝ ↦ F (WithLp.toLp 2 z) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hshift_prod
    have hmid : (fun z : ℝ × ℝ ↦ AddCircle.liftIoc L 0 (fun y ↦ F (WithLp.toLp 2 (z.1, y))) z.2)
        =ᵐ[volume.restrict (Ioo 0 T ×ˢ Ioc 0 L)] fun z ↦ F (WithLp.toLp 2 z) :=
      (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioc)).2
        (.of_forall fun ⟨_, _⟩ ⟨_, hx⟩ ↦ AddCircle.liftIoc_coe_apply (by simpa using hx))
    have hleft : (fun z : ℝ × ℝ ↦ AddCircle.liftIoc L 0 (fun y ↦ F (WithLp.toLp 2 (z.1, y))) z.2)
        =ᵐ[volume.restrict (Ioo 0 T ×ˢ Ioo (-L) 0)] fun z ↦ F (WithLp.toLp 2 z) := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo),
        ae_restrict_of_ae_restrict_of_subset
          (prod_mono subset_rfl (Ioo_subset_Ioo_right hL.out.le)) hshift_prod]
        with ⟨t, x⟩ ⟨_, hx⟩ hfx
      have hxL : x + L ∈ Ioc 0 (0 + L) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (congrArg (AddCircle.liftIoc L 0 _) (AddCircle.coe_add_period L x).symm).trans
        ((AddCircle.liftIoc_coe_apply hxL).trans hfx)
    have hright : (fun z : ℝ × ℝ ↦ AddCircle.liftIoc L 0 (fun y ↦ F (WithLp.toLp 2 (z.1, y))) z.2)
        =ᵐ[volume.restrict (Ioo 0 T ×ˢ Ioo L (2 * L))] fun z ↦ F (WithLp.toLp 2 z) := by
      have hmp_x : MeasurePreserving (· + (-L)) (volume.restrict (Ioo L (2 * L)))
          (volume.restrict (Ioo 0 L)) := by
        convert measurePreserving_shift_Ioo (-L) 0 L using 3 <;> ring
      have hmp_tx := (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod hmp_x
      have hshift0 : (fun z : ℝ × ℝ ↦ F (WithLp.toLp 2 (z.1, z.2 + L)))
          =ᵐ[(volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 L))]
            fun z ↦ F (WithLp.toLp 2 z) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact ae_restrict_of_ae_restrict_of_subset
          (prod_mono subset_rfl (Ioo_subset_Ioo_left (by linarith [hL.out]))) hshift_prod
      have hpull := hmp_tx.quasiMeasurePreserving.ae_eq_comp hshift0
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hpull
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo), hpull]
        with ⟨t, x⟩ ⟨_, hx⟩ hfx
      have hxL : x - L ∈ Ioc 0 (0 + L) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hcoe : ((x : ℝ) : AddCircle L) = ((x - L : ℝ) : AddCircle L) := by
        have h1 := AddCircle.coe_add_period L (x - L); rwa [sub_add_cancel] at h1
      have hfx_eq : F (WithLp.toLp 2 (t, x)) = F (WithLp.toLp 2 (t, x - L)) := by
        have hfx1 : F (WithLp.toLp 2 (t, (x + -L) + L)) = F (WithLp.toLp 2 (t, x + -L)) := hfx
        rwa [show (x + -L) + L = x by ring, show x + -L = x - L by ring] at hfx1
      exact (congrArg (AddCircle.liftIoc L 0 _) hcoe).trans
        ((AddCircle.liftIoc_coe_apply hxL).trans hfx_eq.symm)
    have hzero_line :
        (fun z : ℝ × ℝ ↦ AddCircle.liftIoc L 0 (fun y ↦ F (WithLp.toLp 2 (z.1, y))) z.2)
          =ᵐ[volume.restrict (Ioo 0 T ×ˢ ({0} : Set ℝ))] fun z ↦ F (WithLp.toLp 2 z) := by
      have hvol0 : volume (Ioo 0 T ×ˢ ({0} : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      rw [Measure.restrict_eq_zero.2 hvol0]; simp [EventuallyEq]
    have hunion := ae_eq_restrict_union
      (ae_eq_restrict_union (ae_eq_restrict_union hleft hzero_line) hmid) hright
    refine ae_restrict_of_ae_restrict_of_subset (fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ?_) hunion
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · exact Or.inl (Or.inl (Or.inl ⟨ht, hx.1, hx0⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨ht, rfl⟩))
    · rcases le_or_gt x L with hxL | hxL
      · exact Or.inl (Or.inr ⟨ht, hx0, hxL⟩)
      · exact Or.inr ⟨ht, hxL, hx.2⟩
  have hsymm := (measurePreserving_toLp_periodicSlab L T).symm (MeasurableEquiv.toLp 2 (ℝ × ℝ))
  exact hsymm.quasiMeasurePreserving.ae_eq_comp hprod_eq

/-- Weak time partial derivative on `(0, T) × AddCircle L`. -/
def HasPeriodicWeakTimeDeriv (L T : ℝ) (u ut : ℝ → AddCircle L → ℝ) : Prop :=
  TauCeti.HasWeakLineDerivOn volume (periodicSlab L T) (spacetimeCover u) (spacetimeCover ut)
    timeDir
theorem hasPeriodicWeakTimeDeriv_def (L T : ℝ) (u ut : ℝ → AddCircle L → ℝ) :
    HasPeriodicWeakTimeDeriv L T u ut =
      TauCeti.HasWeakLineDerivOn volume (periodicSlab L T) (spacetimeCover u) (spacetimeCover ut)
        timeDir := by rfl
@[simp] theorem hasPeriodicWeakTimeDeriv_iff {L T : ℝ} {u ut : ℝ → AddCircle L → ℝ} :
    HasPeriodicWeakTimeDeriv L T u ut ↔
      TauCeti.HasWeakLineDerivOn volume (periodicSlab L T) (spacetimeCover u) (spacetimeCover ut)
        timeDir := by rfl

/-- Weak spatial partial derivative on `(0, T) × AddCircle L`. -/
def HasPeriodicWeakSpaceDeriv (L T : ℝ) (u ux : ℝ → AddCircle L → ℝ) : Prop :=
  TauCeti.HasWeakLineDerivOn volume (periodicSlab L T) (spacetimeCover u) (spacetimeCover ux)
    spaceDir
theorem hasPeriodicWeakSpaceDeriv_def (L T : ℝ) (u ux : ℝ → AddCircle L → ℝ) :
    HasPeriodicWeakSpaceDeriv L T u ux =
      TauCeti.HasWeakLineDerivOn volume (periodicSlab L T) (spacetimeCover u) (spacetimeCover ux)
        spaceDir := by rfl
@[simp] theorem hasPeriodicWeakSpaceDeriv_iff {L T : ℝ} {u ux : ℝ → AddCircle L → ℝ} :
    HasPeriodicWeakSpaceDeriv L T u ux ↔
      TauCeti.HasWeakLineDerivOn volume (periodicSlab L T) (spacetimeCover u) (spacetimeCover ux)
        spaceDir := by rfl

/-- Guarded initial `L^2(AddCircle L)` trace condition `v(t, ·) → v₀` as `t → 0⁺`. -/
def HasInitialL2Trace (L : ℝ) [Fact (0 < L)] (v : ℝ → AddCircle L → ℝ)
    (v₀ : AddCircle L → ℝ) : Prop :=
  MemLp v₀ 2 volume ∧ (∀ᶠ t in nhdsWithin 0 (Ioi 0), MemLp (v t) 2 volume) ∧
    Tendsto (fun t ↦ eLpNorm (v t - v₀) 2 volume) (nhdsWithin 0 (Ioi 0)) (nhds 0)
theorem hasInitialL2Trace_def (L : ℝ) [Fact (0 < L)] (v : ℝ → AddCircle L → ℝ)
    (v₀ : AddCircle L → ℝ) :
    HasInitialL2Trace L v v₀ =
      (MemLp v₀ 2 volume ∧ (∀ᶠ t in nhdsWithin 0 (Ioi 0), MemLp (v t) 2 volume) ∧
        Tendsto (fun t ↦ eLpNorm (v t - v₀) 2 volume) (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by rfl
@[simp] theorem hasInitialL2Trace_iff {L : ℝ} [Fact (0 < L)] {v : ℝ → AddCircle L → ℝ}
    {v₀ : AddCircle L → ℝ} :
    HasInitialL2Trace L v v₀ ↔
      MemLp v₀ 2 volume ∧ (∀ᶠ t in nhdsWithin 0 (Ioi 0), MemLp (v t) 2 volume) ∧
        Tendsto (fun t ↦ eLpNorm (v t - v₀) 2 volume) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by rfl

theorem HasPeriodicWeakTimeDeriv.add {L T : ℝ} {u ut v vt : ℝ → AddCircle L → ℝ}
    (hu : HasPeriodicWeakTimeDeriv L T u ut) (hv : HasPeriodicWeakTimeDeriv L T v vt) :
    HasPeriodicWeakTimeDeriv L T (u + v) (ut + vt) := TauCeti.HasWeakLineDerivOn.add hu hv
theorem HasPeriodicWeakTimeDeriv.sub {L T : ℝ} {u ut v vt : ℝ → AddCircle L → ℝ}
    (hu : HasPeriodicWeakTimeDeriv L T u ut) (hv : HasPeriodicWeakTimeDeriv L T v vt) :
    HasPeriodicWeakTimeDeriv L T (u - v) (ut - vt) := TauCeti.HasWeakLineDerivOn.sub hu hv
theorem HasPeriodicWeakTimeDeriv.neg {L T : ℝ} {u ut : ℝ → AddCircle L → ℝ}
    (hu : HasPeriodicWeakTimeDeriv L T u ut) :
    HasPeriodicWeakTimeDeriv L T (-u) (-ut) := TauCeti.HasWeakLineDerivOn.neg hu
theorem HasPeriodicWeakTimeDeriv.const_smul {L T : ℝ} (c : ℝ) {u ut : ℝ → AddCircle L → ℝ}
    (hu : HasPeriodicWeakTimeDeriv L T u ut) :
    HasPeriodicWeakTimeDeriv L T (c • u) (c • ut) := TauCeti.HasWeakLineDerivOn.const_smul hu c
theorem HasPeriodicWeakTimeDeriv.congr_ae {L T : ℝ} [Fact (0 < L)]
    {u u' ut ut' : ℝ → AddCircle L → ℝ} (hu : HasPeriodicWeakTimeDeriv L T u ut)
    (h₀ : Function.uncurry u =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] Function.uncurry u')
    (h₁ : Function.uncurry ut =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] Function.uncurry ut') :
    HasPeriodicWeakTimeDeriv L T u' ut' :=
  (TauCeti.HasWeakLineDerivOn.congr_ae hu (ae_eq_spacetimeCover_iff.2 h₀)).congr_ae_deriv
    (ae_eq_spacetimeCover_iff.2 h₁)
theorem HasPeriodicWeakTimeDeriv.ae_eq {L T : ℝ} [Fact (0 < L)]
    {u ut₁ ut₂ : ℝ → AddCircle L → ℝ}
    (h₁ : HasPeriodicWeakTimeDeriv L T u ut₁) (h₂ : HasPeriodicWeakTimeDeriv L T u ut₂) :
    Function.uncurry ut₁ =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] Function.uncurry ut₂ :=
  ae_eq_spacetimeCover_iff.1 (TauCeti.HasWeakLineDerivOn.ae_eq h₁ h₂)

theorem HasPeriodicWeakSpaceDeriv.add {L T : ℝ} {u ux v vx : ℝ → AddCircle L → ℝ}
    (hu : HasPeriodicWeakSpaceDeriv L T u ux) (hv : HasPeriodicWeakSpaceDeriv L T v vx) :
    HasPeriodicWeakSpaceDeriv L T (u + v) (ux + vx) := TauCeti.HasWeakLineDerivOn.add hu hv
theorem HasPeriodicWeakSpaceDeriv.sub {L T : ℝ} {u ux v vx : ℝ → AddCircle L → ℝ}
    (hu : HasPeriodicWeakSpaceDeriv L T u ux) (hv : HasPeriodicWeakSpaceDeriv L T v vx) :
    HasPeriodicWeakSpaceDeriv L T (u - v) (ux - vx) := TauCeti.HasWeakLineDerivOn.sub hu hv
theorem HasPeriodicWeakSpaceDeriv.neg {L T : ℝ} {u ux : ℝ → AddCircle L → ℝ}
    (hu : HasPeriodicWeakSpaceDeriv L T u ux) :
    HasPeriodicWeakSpaceDeriv L T (-u) (-ux) := TauCeti.HasWeakLineDerivOn.neg hu
theorem HasPeriodicWeakSpaceDeriv.const_smul {L T : ℝ} (c : ℝ) {u ux : ℝ → AddCircle L → ℝ}
    (hu : HasPeriodicWeakSpaceDeriv L T u ux) :
    HasPeriodicWeakSpaceDeriv L T (c • u) (c • ux) := TauCeti.HasWeakLineDerivOn.const_smul hu c
theorem HasPeriodicWeakSpaceDeriv.congr_ae {L T : ℝ} [Fact (0 < L)]
    {u u' ux ux' : ℝ → AddCircle L → ℝ} (hu : HasPeriodicWeakSpaceDeriv L T u ux)
    (h₀ : Function.uncurry u =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] Function.uncurry u')
    (h₁ : Function.uncurry ux =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] Function.uncurry ux') :
    HasPeriodicWeakSpaceDeriv L T u' ux' :=
  (TauCeti.HasWeakLineDerivOn.congr_ae hu (ae_eq_spacetimeCover_iff.2 h₀)).congr_ae_deriv
    (ae_eq_spacetimeCover_iff.2 h₁)
theorem HasPeriodicWeakSpaceDeriv.ae_eq {L T : ℝ} [Fact (0 < L)]
    {u ux₁ ux₂ : ℝ → AddCircle L → ℝ}
    (h₁ : HasPeriodicWeakSpaceDeriv L T u ux₁) (h₂ : HasPeriodicWeakSpaceDeriv L T u ux₂) :
    Function.uncurry ux₁ =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] Function.uncurry ux₂ :=
  ae_eq_spacetimeCover_iff.1 (TauCeti.HasWeakLineDerivOn.ae_eq h₁ h₂)

/-- Symmetry of mixed weak time and space partial derivatives on `(0, T) × AddCircle L`. -/
theorem HasPeriodicWeakTimeDeriv.comm_space {L T : ℝ}
    {u ut ux utx : ℝ → AddCircle L → ℝ}
    (ht : HasPeriodicWeakTimeDeriv L T u ut) (htx : HasPeriodicWeakSpaceDeriv L T ut utx)
    (hx : HasPeriodicWeakSpaceDeriv L T u ux) :
    HasPeriodicWeakTimeDeriv L T ux utx :=
  TauCeti.HasWeakLineDerivOn.comm ht htx hx

/-- Lebesgue measure restricted to `periodicSlab L T` is finite. -/
theorem isFiniteMeasure_periodicSlab (L T : ℝ) :
    IsFiniteMeasure (volume.restrict (periodicSlab L T : Set (WithLp 2 (ℝ × ℝ)))) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, ← (WithLp.volume_preserving_toLp ℝ ℝ).measure_preimage
    (periodicSlab L T).isOpen.measurableSet.nullMeasurableSet, preimage_toLp_periodicSlab,
    Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top

private theorem exists_periodic_slab_step {L T : ℝ} [hL : Fact (0 < L)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {v : ℝ → AddCircle L → ℝ}
    (hv : MemPeriodicWkp L T p (k + 1) v) (dir : WithLp 2 (ℝ × ℝ)) :
    ∃ vd : ℝ → AddCircle L → ℝ,
      TauCeti.HasWeakLineDerivOn volume (periodicSlab L T)
        (spacetimeCover v) (spacetimeCover vd) dir ∧
      MemPeriodicWkp L T p k vd := by
  obtain ⟨w, hw⟩ := hv
  obtain ⟨d, hd⟩ := TauCeti.Wkp.exists_hasWeakLineDerivOn_value k w dir
  have hd_v := hd.congr_ae hw
  have hsub : shiftSlab L T ≤ periodicSlab L T := fun _ hz ↦
    ⟨hz.1, hz.2.1, by linarith [hz.2.2, hL.out]⟩
  have hmaps : MapsTo (· + L • spaceDir) (shiftSlab L T) (periodicSlab L T) := fun z hz ↦ by
    refine ⟨by simpa [spaceDir_def] using hz.1, ?_⟩
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, ofLp_spaceDir, Prod.smul_mk, smul_eq_mul,
      mul_one, Prod.snd_add, mem_Ioo]
    exact ⟨by linarith [hz.2.1, hL.out], by linarith [hz.2.2]⟩
  have hd_shift := (hd_v.comp_add_right hmaps).congr_ae
    (.of_forall (spacetimeCover_add_space_period v))
  have hvd_ae := liftIoc_spacetimeCover_ae_eq (hd_shift.ae_eq (hd_v.mono hsub))
  exact ⟨fun t ↦ AddCircle.liftIoc L 0 (fun x ↦ TauCeti.Wkp.value k d (WithLp.toLp 2 (t, x))),
    hd_v.congr_ae_deriv hvd_ae.symm, ⟨d, hvd_ae.symm⟩⟩

/-- One-step periodic weak time derivative extraction from `MemPeriodicWkp L T p (k + 1) v`. -/
theorem MemPeriodicWkp.exists_hasPeriodicWeakTimeDeriv {L T : ℝ} [Fact (0 < L)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {v : ℝ → AddCircle L → ℝ}
    (hv : MemPeriodicWkp L T p (k + 1) v) :
    ∃ vt : ℝ → AddCircle L → ℝ,
      HasPeriodicWeakTimeDeriv L T v vt ∧ MemPeriodicWkp L T p k vt :=
  exists_periodic_slab_step hv timeDir

/-- One-step periodic weak space derivative extraction from `MemPeriodicWkp L T p (k + 1) v`. -/
theorem MemPeriodicWkp.exists_hasPeriodicWeakSpaceDeriv {L T : ℝ} [Fact (0 < L)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {v : ℝ → AddCircle L → ℝ}
    (hv : MemPeriodicWkp L T p (k + 1) v) :
    ∃ vx : ℝ → AddCircle L → ℝ,
      HasPeriodicWeakSpaceDeriv L T v vx ∧ MemPeriodicWkp L T p k vx :=
  exists_periodic_slab_step hv spaceDir

/-- Integration against a smooth compactly supported test function on `periodicInterval L` for
`HasPeriodicSpaceWeakDeriv`. -/
theorem HasPeriodicSpaceWeakDeriv.integral_lineDeriv_smul_eq_neg_integral_smul
    {L : ℝ} {u₀ ux₀ : AddCircle L → ℝ} (h : HasPeriodicSpaceWeakDeriv L u₀ ux₀)
    (φ : 𝓓(periodicInterval L, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • spaceCover u₀ x =
      -∫ x, (φ : ℝ → ℝ) x • spaceCover ux₀ x :=
  TauCeti.HasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul h φ

/-- Integration against a smooth compactly supported test function on `periodicSlab L T` for
`HasPeriodicWeakTimeDeriv`. -/
theorem HasPeriodicWeakTimeDeriv.integral_lineDeriv_smul_eq_neg_integral_smul
    {L T : ℝ} {u ut : ℝ → AddCircle L → ℝ} (h : HasPeriodicWeakTimeDeriv L T u ut)
    (φ : 𝓓(periodicSlab L T, ℝ)) :
    ∫ z, lineDeriv ℝ (φ : WithLp 2 (ℝ × ℝ) → ℝ) z timeDir • spacetimeCover u z =
      -∫ z, (φ : WithLp 2 (ℝ × ℝ) → ℝ) z • spacetimeCover ut z :=
  TauCeti.HasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul h φ

/-- Integration against a smooth compactly supported test function on `periodicSlab L T` for
`HasPeriodicWeakSpaceDeriv`. -/
theorem HasPeriodicWeakSpaceDeriv.integral_lineDeriv_smul_eq_neg_integral_smul
    {L T : ℝ} {u ux : ℝ → AddCircle L → ℝ} (h : HasPeriodicWeakSpaceDeriv L T u ux)
    (φ : 𝓓(periodicSlab L T, ℝ)) :
    ∫ z, lineDeriv ℝ (φ : WithLp 2 (ℝ × ℝ) → ℝ) z spaceDir • spacetimeCover u z =
      -∫ z, (φ : WithLp 2 (ℝ × ℝ) → ℝ) z • spacetimeCover ux z :=
  TauCeti.HasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul h φ

/-- Lebesgue measure restricted to `periodicInterval L` is finite. -/
theorem isFiniteMeasure_periodicInterval (L : ℝ) :
    IsFiniteMeasure (volume.restrict (periodicInterval L : Set ℝ)) :=
  isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne

theorem spacetimeCover_toLp {L : ℝ} (u : ℝ → AddCircle L → ℝ) (t x : ℝ) :
    spacetimeCover u (WithLp.toLp 2 (t, x)) = u t x := by simp

end Papers.arxiv_2508_04112

end
