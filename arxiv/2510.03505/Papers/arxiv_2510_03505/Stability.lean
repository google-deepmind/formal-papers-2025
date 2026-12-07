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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2510_03505.InverseModel
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Sobolev Inverse Model, Sensitivity Data, and Stability Constants

This module formalizes the single-instant Sobolev sensitivity setting of Section 3.2 of Lamsahel
Noureddine and Carole Rosier, *"A Direct Approach for Detection of Bottom Topography in Shallow
Water"*, `arXiv:2510.03505v1`, under standard Lean axioms.

Working on canonical interval Sobolev spaces `TauCeti.W1p volume (channelOpens a₁ a₂) p` over an
open channel segment `I = (a₁, a₂)` with `a₁ < a₂`, we establish:

1. Continuous representatives `channelRep`, upstream boundary traces `upstreamTrace` at `a₁`,
   `Lᵖ`-norm bridges between `TauCeti.W1p.value` and `channelRep`, and the Sobolev water-depth
   operator `sobolevDepth` for `ζ ∈ W^{1,∞}(I)` and `b ∈ W^{1,1}(I)`.
2. Single-instant sensitivity measurement tuples `stabilityMeasurement`, the weak Sobolev inverse
   momentum-flux ODE `IsSobolevInverseSolution`, and a classical-to-Sobolev bridge from smooth
   solutions of `IsInverseModelAt`.
3. Explicit stability constants `stabilityConstC1`–`stabilityConstC4`, the exponential
   amplification factor `stabilityAmplificationPaper` together with its continuous flat-surface
   extension `stabilityAmplification`, and the measurement perturbation functional
   `stabilityErrorTerm`.

## Main declarations

* `Papers.«arxiv-2510.03505».channelRep`, `Papers.«arxiv-2510.03505».upstreamTrace`,
  `Papers.«arxiv-2510.03505».lpNorm_value_eq_lpNorm_channelRep`,
  `Papers.«arxiv-2510.03505».lpNorm_value_sub_eq_lpNorm_channelRep_sub`,
  `Papers.«arxiv-2510.03505».norm_value_sub_eq_lpNorm_channelRep_sub`,
  `Papers.«arxiv-2510.03505».sobolevDepth`: continuous interval representative, upstream trace at
  `a₁`, canonical `Lᵖ`-norm bridges, and Sobolev water depth `h = ζ - b`.
* `Papers.«arxiv-2510.03505».stabilityMeasurement`,
  `Papers.«arxiv-2510.03505».IsSobolevInverseSolution`,
  `Papers.«arxiv-2510.03505».exists_w1p_isSobolevInverseSolution_of_contDiffOn`: sensitivity
  measurement data, Sobolev inverse system, and classical-to-Sobolev bridge.
* `Papers.«arxiv-2510.03505».stabilityConstC1`, `Papers.«arxiv-2510.03505».stabilityConstC2`,
  `Papers.«arxiv-2510.03505».stabilityConstC3`, `Papers.«arxiv-2510.03505».stabilityConstC4`,
  `Papers.«arxiv-2510.03505».stabilityAmplificationPaper`,
  `Papers.«arxiv-2510.03505».stabilityAmplification`,
  `Papers.«arxiv-2510.03505».stabilityErrorTerm`: explicit stability constants and error functional.

## Source correspondence

* `Inverse_p_SW.tex`, `arXiv:2510.03505v1`:
  - Equation (26) (L444–446), Equation (27) (L448–453), Equation (28) (L454–459):
    `stabilityMeasurement`, `IsSobolevInverseSolution`,
    `upstreamTrace_phi_of_isSobolevInverseSolution`,
    `exists_w1p_isSobolevInverseSolution_of_contDiffOn`.
  - Equation (30) (L473–475), Equation (31) (L477–482), Equation (32) (L484–491):
    `stabilityConstC1`, `stabilityConstC2`, `stabilityConstC3`, `stabilityConstC4`,
    `stabilityAmplificationPaper`, `stabilityAmplification`, `stabilityAmplification_eq_paper`,
    `stabilityErrorTerm`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03505

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

local instance instIsFiniteMeasureRestrictChannelOpens (a₁ a₂ : ℝ) :
    IsFiniteMeasure (volume.restrict ((channelOpens a₁ a₂ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

local instance instIsFiniteMeasureRestrictIooOpens (a₁ a₂ : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Set.Ioo a₁ a₂, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-! ### Continuous Sobolev representatives, upstream traces, and water depth -/

/-- Continuous representative on `ℝ` (extended constantly outside `[a₁, a₂]` via `Set.projIcc`) of
an interval Sobolev class `u ∈ W^{1,p}(a₁, a₂)` for `a₁ < a₂` and `1 ≤ p ≤ ∞`. -/
def channelRep {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (u : TauCeti.W1p volume (channelOpens a₁ a₂) p) (x : ℝ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL hab u (Set.projIcc a₁ a₂ hab.le x)

theorem channelRep_def {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (u : TauCeti.W1p volume (channelOpens a₁ a₂) p) :
    channelRep hab u =
      fun x ↦ TauCeti.W1p.intervalRepresentativeL hab u (Set.projIcc a₁ a₂ hab.le x) := by
  rfl

@[simp, grind =]
theorem channelRep_apply {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (u : TauCeti.W1p volume (channelOpens a₁ a₂) p) (x : ℝ) :
    channelRep hab u x =
      TauCeti.W1p.intervalRepresentativeL hab u (Set.projIcc a₁ a₂ hab.le x) := by
  rfl

/-- Upstream endpoint trace `u(a₁)` of an interval Sobolev class `u ∈ W^{1,p}(a₁, a₂)`. -/
def upstreamTrace {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (u : TauCeti.W1p volume (channelOpens a₁ a₂) p) : ℝ :=
  (TauCeti.W1p.intervalTraceL hab u).1

theorem upstreamTrace_def {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)] :
    upstreamTrace (p := p) hab = fun u ↦ (TauCeti.W1p.intervalTraceL hab u).1 := by
  rfl

@[simp, grind =]
theorem upstreamTrace_apply {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (u : TauCeti.W1p volume (channelOpens a₁ a₂) p) :
    upstreamTrace hab u = (TauCeti.W1p.intervalTraceL hab u).1 := by
  rfl

/-- Evaluating the continuous representative `channelRep hab u` at the inlet `a₁` recovers the
upstream trace `upstreamTrace hab u`. -/
theorem channelRep_upstream {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (u : TauCeti.W1p volume (channelOpens a₁ a₂) p) :
    channelRep hab u a₁ = upstreamTrace hab u := by
  let u' : TauCeti.W1p volume ⟨Set.Ioo a₁ a₂, isOpen_Ioo⟩ p := u
  change TauCeti.W1p.intervalRepresentativeL hab u' (Set.projIcc a₁ a₂ hab.le a₁) =
    (TauCeti.W1p.intervalTraceL hab u').1
  rw [TauCeti.W1p.intervalTraceL_apply, Set.projIcc_of_mem hab.le (Set.left_mem_Icc.mpr hab.le)]

/-- The extended interval representative `channelRep hab u` is continuous on all of `ℝ`. -/
theorem continuous_channelRep {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (u : TauCeti.W1p volume (channelOpens a₁ a₂) p) :
    Continuous (channelRep hab u) := by
  rw [channelRep_def]
  exact (TauCeti.W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc

/-- On the open channel `(a₁, a₂)`, the Sobolev `Lᵖ` value of `u` agrees almost everywhere with
`channelRep hab u`. -/
theorem value_ae_eq_channelRep {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (u : TauCeti.W1p volume (channelOpens a₁ a₂) p) :
    TauCeti.W1p.value u =ᵐ[volume.restrict (Set.Ioo a₁ a₂)] channelRep hab u :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u

/-- Fundamental theorem of calculus for `channelRep hab u`: for every `x ∈ [a₁, a₂]`,
`channelRep hab u x - upstreamTrace hab u = ∫ y in a₁..x, gradient u y`. -/
theorem channelRep_sub_upstreamTrace_eq_integral {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal}
    [Fact (1 ≤ p)] (u : TauCeti.W1p volume (channelOpens a₁ a₂) p)
    {x : ℝ} (hx : x ∈ Set.Icc a₁ a₂) :
    channelRep hab u x - upstreamTrace hab u = ∫ y in a₁..x, TauCeti.W1p.gradient u y := by
  rw [← channelRep_upstream]
  let u' : TauCeti.W1p volume ⟨Set.Ioo a₁ a₂, isOpen_Ioo⟩ p := u
  change TauCeti.W1p.intervalRepresentativeL hab u' (Set.projIcc a₁ a₂ hab.le x) -
    TauCeti.W1p.intervalRepresentativeL hab u' (Set.projIcc a₁ a₂ hab.le a₁) =
    ∫ y in a₁..x, TauCeti.W1p.gradient u' y
  rw [Set.projIcc_of_mem hab.le hx, Set.projIcc_of_mem hab.le (Set.left_mem_Icc.mpr hab.le)]
  exact (TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u'
    ⟨a₁, Set.left_mem_Icc.mpr hab.le⟩ ⟨x, hx⟩).symm

private lemma channelRep_sub {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (u v : TauCeti.W1p volume (channelOpens a₁ a₂) p) (x : ℝ) :
    channelRep hab (u - v) x = channelRep hab u x - channelRep hab v x := by
  let u' : TauCeti.W1p volume ⟨Set.Ioo a₁ a₂, isOpen_Ioo⟩ p := u
  let v' : TauCeti.W1p volume ⟨Set.Ioo a₁ a₂, isOpen_Ioo⟩ p := v
  change TauCeti.W1p.intervalRepresentativeL hab (u' - v') (Set.projIcc a₁ a₂ hab.le x) =
    TauCeti.W1p.intervalRepresentativeL hab u' (Set.projIcc a₁ a₂ hab.le x) -
      TauCeti.W1p.intervalRepresentativeL hab v' (Set.projIcc a₁ a₂ hab.le x)
  simp only [map_sub, ContinuousMap.sub_apply]

private lemma channelRep_const {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (c x : ℝ) :
    channelRep hab (TauCeti.W1p.const c : TauCeti.W1p volume (channelOpens a₁ a₂) p) x = c := by
  rw [channelRep_apply]
  change TauCeti.W1p.intervalRepresentativeL hab
    (TauCeti.W1p.const c : TauCeti.W1p volume ⟨Set.Ioo a₁ a₂, isOpen_Ioo⟩ p)
    (Set.projIcc a₁ a₂ hab.le x) = c
  rw [TauCeti.W1p.intervalRepresentativeL_const]
  rfl

private lemma upstreamTrace_const {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (c : ℝ) :
    upstreamTrace hab (TauCeti.W1p.const c : TauCeti.W1p volume (channelOpens a₁ a₂) p) = c := by
  rw [← channelRep_upstream, channelRep_const]

/-- Sobolev water depth `h = ζ - b ∈ W^{1,1}(a₁, a₂)` associated with free surface elevation
`ζ ∈ W^{1,∞}(a₁, a₂)` and bed elevation `b ∈ W^{1,1}(a₁, a₂)`. -/
def sobolevDepth (a₁ a₂ : ℝ) (ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤)
    (b : TauCeti.W1p volume (channelOpens a₁ a₂) 1) :
    TauCeti.W1p volume (channelOpens a₁ a₂) 1 :=
  TauCeti.W1p.ofExponentLE le_top ζ - b

theorem sobolevDepth_def (a₁ a₂ : ℝ) :
    sobolevDepth a₁ a₂ = fun ζ b ↦ TauCeti.W1p.ofExponentLE le_top ζ - b := by
  rfl

@[simp, grind =]
theorem sobolevDepth_apply (a₁ a₂ : ℝ) (ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤)
    (b : TauCeti.W1p volume (channelOpens a₁ a₂) 1) :
    sobolevDepth a₁ a₂ ζ b = TauCeti.W1p.ofExponentLE le_top ζ - b := by
  rfl

private lemma channelRep_ofExponentLE {a₁ a₂ : ℝ} (hab : a₁ < a₂)
    (ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) (x : ℝ) :
    channelRep hab (TauCeti.W1p.ofExponentLE (p := 1) le_top ζ) x = channelRep hab ζ x := by
  let ζ' : TauCeti.W1p volume ⟨Set.Ioo a₁ a₂, isOpen_Ioo⟩ ⊤ := ζ
  have heq : TauCeti.W1p.intervalRepresentativeL hab
      (TauCeti.W1p.ofExponentLE (p := 1) le_top ζ') =
        TauCeti.W1p.intervalRepresentativeL hab ζ' := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    simpa only [Opens.coe_mk, TauCeti.W1p.coeFn_value_ofExponentLE] using
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab ζ'
  change TauCeti.W1p.intervalRepresentativeL hab
      (TauCeti.W1p.ofExponentLE (p := 1) le_top ζ') (Set.projIcc a₁ a₂ hab.le x) =
    TauCeti.W1p.intervalRepresentativeL hab ζ' (Set.projIcc a₁ a₂ hab.le x)
  rw [heq]

/-- Pointwise evaluation of the continuous representative of `sobolevDepth a₁ a₂ ζ b` as
`channelRep hab ζ x - channelRep hab b x`. -/
theorem channelRep_sobolevDepth {a₁ a₂ : ℝ} (hab : a₁ < a₂)
    (ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤)
    (b : TauCeti.W1p volume (channelOpens a₁ a₂) 1) (x : ℝ) :
    channelRep hab (sobolevDepth a₁ a₂ ζ b) x = channelRep hab ζ x - channelRep hab b x := by
  rw [sobolevDepth_apply, channelRep_sub, channelRep_ofExponentLE]

/-- Upstream trace identity `h(a₁) = ζ(a₁) - b(a₁)` for `sobolevDepth`. -/
theorem upstreamTrace_sobolevDepth {a₁ a₂ : ℝ} (hab : a₁ < a₂)
    (ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤)
    (b : TauCeti.W1p volume (channelOpens a₁ a₂) 1) :
    upstreamTrace hab (sobolevDepth a₁ a₂ ζ b) =
      upstreamTrace hab ζ - upstreamTrace hab b := by
  rw [← channelRep_upstream, channelRep_sobolevDepth, channelRep_upstream, channelRep_upstream]

/-! ### Measurement tuple, Sobolev inverse ODE, and classical-to-Sobolev bridge -/

/-- Single-instant sensitivity measurement tuple `M_s = (b(a₁), (ζ, q, ∂_t q)|_{{t★} × I})`
comprising the upstream bed elevation `b(a₁)` together with free surface elevation
`ζ ∈ W^{1,∞}(a₁, a₂)` and discharge fields `q, ∂_t q ∈ W^{1,1}(a₁, a₂)`. -/
def stabilityMeasurement {a₁ a₂ : ℝ} (hab : a₁ < a₂)
    (b q qt : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    ℝ × TauCeti.W1p volume (channelOpens a₁ a₂) ⊤ ×
      TauCeti.W1p volume (channelOpens a₁ a₂) 1 ×
      TauCeti.W1p volume (channelOpens a₁ a₂) 1 :=
  (upstreamTrace hab b, ζ, q, qt)

theorem stabilityMeasurement_def {a₁ a₂ : ℝ} (hab : a₁ < a₂) :
    stabilityMeasurement hab = fun b q qt ζ ↦ (upstreamTrace hab b, ζ, q, qt) := by
  rfl

@[simp, grind =]
theorem stabilityMeasurement_apply {a₁ a₂ : ℝ} (hab : a₁ < a₂)
    (b q qt : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    stabilityMeasurement hab b q qt ζ = (upstreamTrace hab b, ζ, q, qt) := by
  rfl

/-- Sobolev formulation of the single-instant direct inverse shallow-water ODE on `(a₁, a₂)`:
`h = ζ - b > 0` and `φ = q² / h > 0` on `[a₁, a₂]`, and the weak gradient of `φ` satisfies
`∂_x φ = -g (∂_x ζ · q² / φ) - ∂_t q` almost everywhere on `(a₁, a₂)`. -/
def IsSobolevInverseSolution {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g : ℝ)
    (b q qt φ : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) : Prop :=
  (∀ x ∈ Set.Icc a₁ a₂, 0 < channelRep hab (sobolevDepth a₁ a₂ ζ b) x) ∧
  (∀ x ∈ Set.Icc a₁ a₂,
    0 < channelRep hab φ x ∧
      channelRep hab φ x =
        (channelRep hab q x) ^ 2 / channelRep hab (sobolevDepth a₁ a₂ ζ b) x) ∧
  (∀ᵐ x ∂volume.restrict (Set.Ioo a₁ a₂),
    TauCeti.W1p.gradient φ x =
      -g * (TauCeti.W1p.gradient ζ x * (channelRep hab q x) ^ 2 / channelRep hab φ x) -
        channelRep hab qt x)

theorem isSobolevInverseSolution_def {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g : ℝ)
    (b q qt φ : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    IsSobolevInverseSolution hab g b q qt φ ζ =
      ((∀ x ∈ Set.Icc a₁ a₂, 0 < channelRep hab (sobolevDepth a₁ a₂ ζ b) x) ∧
      (∀ x ∈ Set.Icc a₁ a₂,
        0 < channelRep hab φ x ∧
          channelRep hab φ x =
            (channelRep hab q x) ^ 2 / channelRep hab (sobolevDepth a₁ a₂ ζ b) x) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo a₁ a₂),
        TauCeti.W1p.gradient φ x =
          -g * (TauCeti.W1p.gradient ζ x * (channelRep hab q x) ^ 2 / channelRep hab φ x) -
            channelRep hab qt x)) := by
  rfl

@[simp, grind =]
theorem isSobolevInverseSolution_iff {a₁ a₂ : ℝ} {hab : a₁ < a₂} {g : ℝ}
    {b q qt φ : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤} :
    IsSobolevInverseSolution hab g b q qt φ ζ ↔
      (∀ x ∈ Set.Icc a₁ a₂, 0 < channelRep hab (sobolevDepth a₁ a₂ ζ b) x) ∧
      (∀ x ∈ Set.Icc a₁ a₂,
        0 < channelRep hab φ x ∧
          channelRep hab φ x =
            (channelRep hab q x) ^ 2 / channelRep hab (sobolevDepth a₁ a₂ ζ b) x) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo a₁ a₂),
        TauCeti.W1p.gradient φ x =
          -g * (TauCeti.W1p.gradient ζ x * (channelRep hab q x) ^ 2 / channelRep hab φ x) -
            channelRep hab qt x) := by
  rfl

/-- Any solution of `IsSobolevInverseSolution` satisfies the upstream Cauchy condition
`φ(a₁) = q(a₁)² / h(a₁)` at the channel inlet `a₁`. -/
theorem upstreamTrace_phi_of_isSobolevInverseSolution {a₁ a₂ : ℝ} {hab : a₁ < a₂} {g : ℝ}
    {b q qt φ : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hsol : IsSobolevInverseSolution hab g b q qt φ ζ) :
    upstreamTrace hab φ =
      (upstreamTrace hab q) ^ 2 / upstreamTrace hab (sobolevDepth a₁ a₂ ζ b) := by
  rw [← channelRep_upstream, ← channelRep_upstream, ← channelRep_upstream]
  exact (hsol.2.1 a₁ (Set.left_mem_Icc.mpr hab.le)).2

private lemma exists_w1p_of_contDiffOn_Icc {a₁ a₂ : ℝ} (hab : a₁ < a₂)
    (p : ENNReal) [Fact (1 ≤ p)] {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc a₁ a₂)) :
    ∃ u : TauCeti.W1p volume (channelOpens a₁ a₂) p,
      (∀ x ∈ Set.Icc a₁ a₂, channelRep hab u x = f x) ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict (Set.Ioo a₁ a₂)] deriv f := by
  have hac : AbsolutelyContinuousOnInterval f a₁ a₂ := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    rwa [Set.uIcc_of_le hab.le]
  have hdw_cont : ContinuousOn (derivWithin f (Set.Icc a₁ a₂)) (Set.Icc a₁ a₂) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hdw_memLp : MemLp (derivWithin f (Set.Icc a₁ a₂)) p (volume.restrict (Set.Ioo a₁ a₂)) :=
    hdw_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self p
  have hdf_memLp : MemLp (deriv f) p (volume.restrict (Set.Ioo a₁ a₂)) := by
    refine hdw_memLp.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  obtain ⟨u₀, hu_val, hu_grad⟩ := hac.exists_w1p_value_gradient_ae_eq hdf_memLp
  let w : C(Set.Icc a₁ a₂, ℝ) := ⟨fun t ↦ f t, hf.continuousOn.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL hab u₀ = w := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hmem)]
    exact hx
  let u : TauCeti.W1p volume (channelOpens a₁ a₂) p := u₀
  refine ⟨u, fun x hx ↦ ?_, hu_grad⟩
  rw [channelRep_apply]
  change TauCeti.W1p.intervalRepresentativeL hab u₀ (Set.projIcc a₁ a₂ hab.le x) = f x
  rw [hrep, Set.projIcc_of_mem hab.le hx]
  rfl

/-- Classical-to-Sobolev bridge: any classical inverse-model solution `(ζ, q, φ)` at `t★` whose
spatial profiles `b`, `ζ(t★, ·)`, `q(t★, ·)`, `∂_t q(t★, ·)`, and `φ(t★, ·)` are `C¹` on `[a₁, a₂]`
with positive depth `h = ζ(t★, ·) - b > 0` and `φ(t★, ·) = q(t★, ·)² / h > 0` lifts canonically to
Sobolev profiles `(bW, qW, qtW, φW) ∈ W^{1,1}(a₁, a₂)` and `ζW ∈ W^{1,∞}(a₁, a₂)` satisfying
`IsSobolevInverseSolution`. -/
theorem exists_w1p_isSobolevInverseSolution_of_contDiffOn
    {g a₁ a₂ tStar : ℝ} {b : ℝ → ℝ} {ζ q φ : ℝ → ℝ → ℝ} (hab : a₁ < a₂)
    (hb : ContDiffOn ℝ 1 b (Set.Icc a₁ a₂))
    (hζ : ContDiffOn ℝ 1 (ζ tStar) (Set.Icc a₁ a₂))
    (hq : ContDiffOn ℝ 1 (q tStar) (Set.Icc a₁ a₂))
    (hqt : ContDiffOn ℝ 1 (partialT q tStar) (Set.Icc a₁ a₂))
    (hφ : ContDiffOn ℝ 1 (φ tStar) (Set.Icc a₁ a₂))
    (hh_pos : ∀ x ∈ Set.Icc a₁ a₂, 0 < ζ tStar x - b x)
    (hφ_pos : ∀ x ∈ Set.Icc a₁ a₂, 0 < φ tStar x)
    (hφ_eq : ∀ x ∈ Set.Icc a₁ a₂, φ tStar x = (q tStar x) ^ 2 / (ζ tStar x - b x))
    (hinv : IsInverseModelAt g a₁ a₂ tStar ζ q φ) :
    ∃ (bW qW qtW φW : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
      (ζW : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤),
      (∀ x ∈ Set.Icc a₁ a₂,
        channelRep hab bW x = b x ∧
        channelRep hab ζW x = ζ tStar x ∧
        channelRep hab qW x = q tStar x ∧
        channelRep hab qtW x = partialT q tStar x ∧
        channelRep hab φW x = φ tStar x) ∧
      TauCeti.W1p.gradient ζW =ᵐ[volume.restrict (Set.Ioo a₁ a₂)] partialX ζ tStar ∧
      IsSobolevInverseSolution hab g bW qW qtW φW ζW := by
  obtain ⟨bW, hb_rep, _⟩ := exists_w1p_of_contDiffOn_Icc hab 1 hb
  obtain ⟨ζW, hζ_rep, hζ_grad⟩ := exists_w1p_of_contDiffOn_Icc hab ⊤ hζ
  obtain ⟨qW, hq_rep, _⟩ := exists_w1p_of_contDiffOn_Icc hab 1 hq
  obtain ⟨qtW, hqt_rep, _⟩ := exists_w1p_of_contDiffOn_Icc hab 1 hqt
  obtain ⟨φW, hφ_rep, hφ_grad⟩ := exists_w1p_of_contDiffOn_Icc hab 1 hφ
  have hζ_grad' : TauCeti.W1p.gradient ζW =ᵐ[volume.restrict (Set.Ioo a₁ a₂)] partialX ζ tStar :=
    hζ_grad.trans (Eventually.of_forall fun _ ↦ (partialX_apply _ _ _).symm)
  refine ⟨bW, qW, qtW, φW, ζW, fun x hx ↦
    ⟨hb_rep x hx, hζ_rep x hx, hq_rep x hx, hqt_rep x hx, hφ_rep x hx⟩, hζ_grad', ?_, ?_, ?_⟩
  · intro x hx
    rw [channelRep_sobolevDepth, hζ_rep x hx, hb_rep x hx]
    exact hh_pos x hx
  · intro x hx
    rw [channelRep_sobolevDepth, hφ_rep x hx, hq_rep x hx, hζ_rep x hx, hb_rep x hx]
    exact ⟨hφ_pos x hx, hφ_eq x hx⟩
  · have hode := (isInverseModelAt_iff.mp hinv).2.2.2.2.2.2.2
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hφ_grad, hζ_grad'] with x hx hφx hζx
    have hxIcc : x ∈ Set.Icc a₁ a₂ := Set.Ioo_subset_Icc_self hx
    rw [hφx, hζx, hq_rep x hxIcc, hφ_rep x hxIcc, hqt_rep x hxIcc, ← partialX_apply, hode x hx]
    ring

/-! ### Stability constants, amplification factor, and measurement error functional -/

/-- Free-surface slope stability constant `C₁ = g ‖∂_x ζ‖_{L^∞(a₁, a₂)}`. -/
def stabilityConstC1 (a₁ a₂ g : ℝ) (ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) : ℝ :=
  g * lpNorm (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo a₁ a₂))

theorem stabilityConstC1_def (a₁ a₂ g : ℝ) (ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    stabilityConstC1 a₁ a₂ g ζ =
      g * lpNorm (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) := by rfl

/-- Exponential Grönwall rate `C₂ = (g / β²) ‖∂_x ζ‖_{L^∞(I)} ‖h h̃‖_{L^∞(I)}`. -/
def stabilityConstC2 {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    (b bTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) : ℝ :=
  (g / β ^ 2) * lpNorm (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
    lpNorm (fun x ↦ channelRep hab (sobolevDepth a₁ a₂ ζ b) x *
      channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x) ⊤ (volume.restrict (Set.Ioo a₁ a₂))

theorem stabilityConstC2_def {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    (b bTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    stabilityConstC2 hab g β b bTilde ζ ζTilde =
      (g / β ^ 2) * lpNorm (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
        lpNorm (fun x ↦ channelRep hab (sobolevDepth a₁ a₂ ζ b) x *
          channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x) ⊤
          (volume.restrict (Set.Ioo a₁ a₂)) := by rfl

/-- Discharge perturbation weight `C₃ = (g / β²) ‖h̃‖_{L^∞(I)} ‖(∂_x ζ̃)(q + q̃)‖_{L^∞(I)}`. -/
def stabilityConstC3 {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    (bTilde q qTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) : ℝ :=
  (g / β ^ 2) * lpNorm (channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde)) ⊤
      (volume.restrict (Set.Ioo a₁ a₂)) *
    lpNorm (fun x ↦ TauCeti.W1p.gradient ζTilde x * (channelRep hab q x + channelRep hab qTilde x))
      ⊤ (volume.restrict (Set.Ioo a₁ a₂))

theorem stabilityConstC3_def {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    (bTilde q qTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    stabilityConstC3 hab g β bTilde q qTilde ζTilde =
      (g / β ^ 2) * lpNorm (channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde)) ⊤
          (volume.restrict (Set.Ioo a₁ a₂)) *
        lpNorm (fun x ↦ TauCeti.W1p.gradient ζTilde x *
          (channelRep hab q x + channelRep hab qTilde x)) ⊤
          (volume.restrict (Set.Ioo a₁ a₂)) := by rfl

/-- Surface-slope perturbation weight `C₄ = (g / β²) ‖h̃‖_{L^∞(I)} ‖q²‖_{L^∞(I)}`. -/
def stabilityConstC4 {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    (bTilde q : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) : ℝ :=
  (g / β ^ 2) * lpNorm (channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde)) ⊤
      (volume.restrict (Set.Ioo a₁ a₂)) *
    lpNorm (fun x ↦ (channelRep hab q x) ^ 2) ⊤ (volume.restrict (Set.Ioo a₁ a₂))

theorem stabilityConstC4_def {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    (bTilde q : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    stabilityConstC4 hab g β bTilde q ζTilde =
      (g / β ^ 2) * lpNorm (channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde)) ⊤
          (volume.restrict (Set.Ioo a₁ a₂)) *
        lpNorm (fun x ↦ (channelRep hab q x) ^ 2) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) := by rfl

/-- Algebraic exponential amplification quotient `C_{1,2} = (1 / C₁) (exp (C₂ (a₂ - a₁)) - 1)`. -/
def stabilityAmplificationPaper {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    (b bTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) : ℝ :=
  (1 / stabilityConstC1 a₁ a₂ g ζ) *
    (Real.exp (stabilityConstC2 hab g β b bTilde ζ ζTilde * (a₂ - a₁)) - 1)

theorem stabilityAmplificationPaper_def {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    (b bTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    stabilityAmplificationPaper hab g β b bTilde ζ ζTilde =
      (1 / stabilityConstC1 a₁ a₂ g ζ) *
        (Real.exp (stabilityConstC2 hab g β b bTilde ζ ζTilde * (a₂ - a₁)) - 1) := by rfl

/-- Continuous extension of `stabilityAmplificationPaper` across the flat-surface locus `C₁ = 0`,
evaluating to `(‖h h̃‖_{L^∞(I)} / β²) (a₂ - a₁)` when `C₁ = 0`. -/
def stabilityAmplification {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    (b bTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) : ℝ :=
  if stabilityConstC1 a₁ a₂ g ζ = 0 then
    (lpNorm (fun x ↦ channelRep hab (sobolevDepth a₁ a₂ ζ b) x *
        channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x) ⊤
      (volume.restrict (Set.Ioo a₁ a₂)) / β ^ 2) * (a₂ - a₁)
  else
    stabilityAmplificationPaper hab g β b bTilde ζ ζTilde

theorem stabilityAmplification_def {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    (b bTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    stabilityAmplification hab g β b bTilde ζ ζTilde =
      if stabilityConstC1 a₁ a₂ g ζ = 0 then
        (lpNorm (fun x ↦ channelRep hab (sobolevDepth a₁ a₂ ζ b) x *
            channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x) ⊤
          (volume.restrict (Set.Ioo a₁ a₂)) / β ^ 2) * (a₂ - a₁)
      else
        stabilityAmplificationPaper hab g β b bTilde ζ ζTilde := by rfl

/-- Whenever `g > 0` and the free surface `ζ` has strictly positive essential supremum slope
`0 < ‖∂_x ζ‖_{L^∞(I)}`, `stabilityAmplification` coincides with `stabilityAmplificationPaper`. -/
theorem stabilityAmplification_eq_paper {a₁ a₂ : ℝ} (hab : a₁ < a₂) {g β : ℝ}
    (b bTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) (hg : 0 < g)
    (hζ : 0 < lpNorm (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo a₁ a₂))) :
    stabilityAmplification hab g β b bTilde ζ ζTilde =
      stabilityAmplificationPaper hab g β b bTilde ζ ζTilde := by
  rw [stabilityAmplification_def]
  exact ite_eq_right_iff.mpr fun h0 ↦
    False.elim ((mul_pos hg hζ).ne' (stabilityConstC1_def a₁ a₂ g ζ ▸ h0))

/-- Combined upstream and interior measurement perturbation functional `E` governing the `L¹`
deviation between `φ` and `φ̃`. -/
def stabilityErrorTerm {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    (b bTilde q qTilde qt qtTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) : ℝ :=
  let h := sobolevDepth a₁ a₂ ζ b
  let hTilde := sobolevDepth a₁ a₂ ζTilde bTilde
  ((upstreamTrace hab q) ^ 2 / (upstreamTrace hab h * upstreamTrace hab hTilde)) *
      (|upstreamTrace hab b - upstreamTrace hab bTilde| +
        |upstreamTrace hab ζ - upstreamTrace hab ζTilde|) +
    ((upstreamTrace hab q + upstreamTrace hab qTilde) / upstreamTrace hab hTilde) *
      |upstreamTrace hab q - upstreamTrace hab qTilde| +
    stabilityConstC3 hab g β bTilde q qTilde ζTilde *
      lpNorm (channelRep hab q - channelRep hab qTilde) 1 (volume.restrict (Set.Ioo a₁ a₂)) +
    stabilityConstC4 hab g β bTilde q ζTilde *
      lpNorm (TauCeti.W1p.gradient (ζ - ζTilde)) 1 (volume.restrict (Set.Ioo a₁ a₂)) +
    lpNorm (channelRep hab qt - channelRep hab qtTilde) 1 (volume.restrict (Set.Ioo a₁ a₂))

theorem stabilityErrorTerm_def {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    (b bTilde q qTilde qt qtTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde =
      let h := sobolevDepth a₁ a₂ ζ b
      let hTilde := sobolevDepth a₁ a₂ ζTilde bTilde
      ((upstreamTrace hab q) ^ 2 / (upstreamTrace hab h * upstreamTrace hab hTilde)) *
          (|upstreamTrace hab b - upstreamTrace hab bTilde| +
            |upstreamTrace hab ζ - upstreamTrace hab ζTilde|) +
        ((upstreamTrace hab q + upstreamTrace hab qTilde) / upstreamTrace hab hTilde) *
          |upstreamTrace hab q - upstreamTrace hab qTilde| +
        stabilityConstC3 hab g β bTilde q qTilde ζTilde *
          lpNorm (channelRep hab q - channelRep hab qTilde) 1 (volume.restrict (Set.Ioo a₁ a₂)) +
        stabilityConstC4 hab g β bTilde q ζTilde *
          lpNorm (TauCeti.W1p.gradient (ζ - ζTilde)) 1 (volume.restrict (Set.Ioo a₁ a₂)) +
        lpNorm (channelRep hab qt - channelRep hab qtTilde) 1
          (volume.restrict (Set.Ioo a₁ a₂)) := by rfl

/-- When the exact and perturbed single-instant sensitivity measurements coincide,
`stabilityErrorTerm` vanishes identically. -/
theorem stabilityErrorTerm_eq_zero_of_stabilityMeasurement_eq {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    {b bTilde q qTilde qt qtTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hm : stabilityMeasurement hab b q qt ζ =
      stabilityMeasurement hab bTilde qTilde qtTilde ζTilde) :
    stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde = 0 := by
  simp only [stabilityMeasurement_apply, Prod.mk.injEq] at hm
  obtain ⟨hb, hζ, hq, hqt⟩ := hm
  have hgrad0 : (TauCeti.W1p.gradient (ζTilde - ζTilde) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo a₁ a₂)] 0 := by
    rw [TauCeti.W1p.gradient_sub, sub_self]
    simpa only [coe_channelOpens] using
      Lp.coeFn_zero ℝ ⊤ (volume.restrict ((channelOpens a₁ a₂ : Opens ℝ) : Set ℝ))
  rw [stabilityErrorTerm_def, hb, hζ, hq, hqt, lpNorm_congr_ae hgrad0, lpNorm_zero]
  simp only [sub_self, abs_zero, add_zero, mul_zero, lpNorm_zero]

/-! ### Canonical `Lᵖ` norm bridges between `TauCeti.W1p.value` and `channelRep` -/

/-- Subtraction of continuous representatives
`channelRep hab (u - v) = channelRep hab u - channelRep hab v`. -/
theorem channelRep_sub_eq {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (u v : TauCeti.W1p volume (channelOpens a₁ a₂) p) :
    channelRep hab (u - v) = channelRep hab u - channelRep hab v :=
  funext (channelRep_sub hab u v)

/-- Constant Sobolev class evaluation `channelRep hab (W1p.const c) x = c`. -/
theorem channelRep_const_apply {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (c x : ℝ) :
    channelRep hab (TauCeti.W1p.const c : TauCeti.W1p volume (channelOpens a₁ a₂) p) x = c :=
  channelRep_const hab c x

/-- Upstream trace of a constant Sobolev class `upstreamTrace hab (W1p.const c) = c`. -/
theorem upstreamTrace_const_eq {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    (c : ℝ) :
    upstreamTrace hab (TauCeti.W1p.const c : TauCeti.W1p volume (channelOpens a₁ a₂) p) = c :=
  upstreamTrace_const hab c

/-- On `(a₁, a₂)`, the `Lʳ` norm of `TauCeti.W1p.value u` coincides with that of
`channelRep hab u`. -/
theorem lpNorm_value_eq_lpNorm_channelRep {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal}
    [Fact (1 ≤ p)] (u : TauCeti.W1p volume (channelOpens a₁ a₂) p) (r : ENNReal) :
    lpNorm (TauCeti.W1p.value u) r (volume.restrict (Set.Ioo a₁ a₂)) =
      lpNorm (channelRep hab u) r (volume.restrict (Set.Ioo a₁ a₂)) :=
  lpNorm_congr_ae (value_ae_eq_channelRep hab u)

/-- On `(a₁, a₂)`, the `Lʳ` norm of `TauCeti.W1p.value u - TauCeti.W1p.value v` coincides with that
of `channelRep hab u - channelRep hab v`. -/
theorem lpNorm_value_sub_eq_lpNorm_channelRep_sub {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal}
    [Fact (1 ≤ p)] (u v : TauCeti.W1p volume (channelOpens a₁ a₂) p) (r : ENNReal) :
    lpNorm (TauCeti.W1p.value u - TauCeti.W1p.value v) r (volume.restrict (Set.Ioo a₁ a₂)) =
      lpNorm (channelRep hab u - channelRep hab v) r (volume.restrict (Set.Ioo a₁ a₂)) := by
  have hsub :
      ((TauCeti.W1p.value u - TauCeti.W1p.value v : Lp ℝ p _) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo a₁ a₂)]
      TauCeti.W1p.value u - TauCeti.W1p.value v := by
    simpa only [coe_channelOpens] using Lp.coeFn_sub (TauCeti.W1p.value u) (TauCeti.W1p.value v)
  exact lpNorm_congr_ae
    (hsub.trans ((value_ae_eq_channelRep hab u).sub (value_ae_eq_channelRep hab v)))

/-- The canonical `Lp` norm `‖TauCeti.W1p.value (u - v)‖` equals
`lpNorm (channelRep hab u - channelRep hab v) p (volume.restrict (Set.Ioo a₁ a₂))`. -/
theorem norm_value_sub_eq_lpNorm_channelRep_sub {a₁ a₂ : ℝ} (hab : a₁ < a₂) {p : ENNReal}
    [Fact (1 ≤ p)] (u v : TauCeti.W1p volume (channelOpens a₁ a₂) p) :
    ‖TauCeti.W1p.value (u - v)‖ =
      lpNorm (channelRep hab u - channelRep hab v) p (volume.restrict (Set.Ioo a₁ a₂)) := by
  rw [Lp.norm_def]
  have hae : (TauCeti.W1p.value (u - v) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a₁ a₂)]
      channelRep hab u - channelRep hab v := by
    have hsub : (TauCeti.W1p.value (u - v) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a₁ a₂)]
        TauCeti.W1p.value u - TauCeti.W1p.value v := by
      simpa only [coe_channelOpens] using TauCeti.W1p.value_sub_ae u v
    exact hsub.trans ((value_ae_eq_channelRep hab u).sub (value_ae_eq_channelRep hab v))
  simpa only [coe_channelOpens, lpNorm] using congrArg ENNReal.toReal (eLpNorm_congr_ae hae)

end Papers.arxiv_2510_03505
