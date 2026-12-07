module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, Le Xuan Dong, Vu Trong
   Luong, Nguyen Duong Toan, "Traveling waves in nonclassical diffusion equations",
   arXiv:2510.22349, https://arxiv.org/abs/2510.22349. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2510_22349.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Section 3 (Part I): Traveling-Wave Operator, Characteristic Roots, and Green's Function

This module formalizes the first part of Section 3 (*Main Results*) of Barker, Dong, Luong, and
Toan, "Traveling waves in nonclassical diffusion equations" (`arXiv:2510.22349`):

1. **Wave equation, history space, and profile operator**: the delay history space `HistorySpace`,
   time-shift segment `historySegment`, wave-speed scaled reaction `scaledReaction`, third-order
   differential operators `diffOpAlpha` and `diffOp`, traveling-wave equations
   `nonclassicalWavePDE`, `profileODEAlpha`, `profileODE`, monotone wave profile class `Gamma`,
   and shifted reaction operator `H_op`.
2. **Structural hypotheses `(C1)`–`(C3)` and Lemma 3.1**: `CondC1`, `CondC2`, `CondC3`, the
   implication `condC3_of_condC1_condC2`, and `lemma_3_1_bounds`, `lemma_3_1_monotone`,
   `lemma_3_1_order_preserving`.
3. **Characteristic polynomial and spectral gap**: `charPoly`, `charPolyReal`, hyperbolicity on
   the imaginary axis (`charPoly_imag_ne_zero`), and root counting / spectral gap
   (`charPoly_rootCount`).
4. **Green's function and properties `(M1)`–`(M3)`**: the residue coefficients `greenCoeff₁`
   (`greenCoeff₁_def`), `greenCoeff₂` (`greenCoeff₂_def`), and `greenCoeff₃` (`greenCoeff₃_def`),
   the Green kernel `greenKernel`, matching conditions (`greenKernel_continuous`,
   `greenKernel_differentiable`, `greenKernel_deriv_continuous`, `greenKernel_secondDeriv_jump`),
   strict negativity (`greenKernel_neg`), exponential decay (`greenKernel_exp_decay`), and total
   integral (`integral_greenKernel`).

## Main declarations

* `Papers.arxiv_2510_22349.HistorySpace`, `Papers.arxiv_2510_22349.historySegment`,
  `Papers.arxiv_2510_22349.scaledReaction`, `Papers.arxiv_2510_22349.diffOpAlpha`,
  `Papers.arxiv_2510_22349.diffOp`, `Papers.arxiv_2510_22349.nonclassicalWavePDE`,
  `Papers.arxiv_2510_22349.profileODEAlpha`, `Papers.arxiv_2510_22349.profileODE`,
  `Papers.arxiv_2510_22349.Gamma`, `Papers.arxiv_2510_22349.H_op`.
* `Papers.arxiv_2510_22349.CondC1`, `Papers.arxiv_2510_22349.CondC2`,
  `Papers.arxiv_2510_22349.CondC3`, `Papers.arxiv_2510_22349.condC3_of_condC1_condC2`,
  `Papers.arxiv_2510_22349.lemma_3_1_bounds`,
  `Papers.arxiv_2510_22349.lemma_3_1_monotone`,
  `Papers.arxiv_2510_22349.lemma_3_1_order_preserving`.
* `Papers.arxiv_2510_22349.charPoly`, `Papers.arxiv_2510_22349.charPolyReal`,
  `Papers.arxiv_2510_22349.charPoly_imag_ne_zero`,
  `Papers.arxiv_2510_22349.charPoly_rootCount`.
* `Papers.arxiv_2510_22349.greenCoeff₁`, `Papers.arxiv_2510_22349.greenCoeff₂`,
  `Papers.arxiv_2510_22349.greenCoeff₃`, `Papers.arxiv_2510_22349.greenKernel`,
  `Papers.arxiv_2510_22349.greenKernel_continuous`,
  `Papers.arxiv_2510_22349.greenKernel_differentiable`,
  `Papers.arxiv_2510_22349.greenKernel_deriv_continuous`,
  `Papers.arxiv_2510_22349.greenKernel_secondDeriv_jump`,
  `Papers.arxiv_2510_22349.greenKernel_neg`, `Papers.arxiv_2510_22349.greenKernel_exp_decay`,
  `Papers.arxiv_2510_22349.integral_greenKernel`.

## Source correspondence

* Section 3 (*Main Results*, lines 529–710 and lines 775–896),
  `Traveling_waves_in_nonclassical_diffusion_equations.tex`:
  * Wave equation, profile ODE, `Gamma`, and `H` (lines 532–591): `HistorySpace`,
    `historySegment`, `scaledReaction`, `diffOpAlpha`, `diffOp`, `nonclassicalWavePDE`,
    `profileODEAlpha`, `profileODE`, `Gamma`, `H_op`.
  * Lemma 3.1 and conditions `(C1)`–`(C3)` (lines 593–632): `CondC1`, `CondC2`, `CondC3`,
    `condC3_of_condC1_condC2`, `lemma_3_1_bounds`, `lemma_3_1_monotone`,
    `lemma_3_1_order_preserving`.
  * Characteristic polynomial, Proposition 3.2, and Proposition 3.3 (lines 642–700):
    `charPoly`, `charPolyReal`, `charPoly_imag_ne_zero`, `charPoly_rootCount`.
  * Green's conditions `(M1)`–`(M3)` and Lemma 3.6 (lines 775–896): `greenCoeff₁`
    (`greenCoeff₁_def`), `greenCoeff₂` (`greenCoeff₂_def`), `greenCoeff₃` (`greenCoeff₃_def`),
    `greenKernel`, `greenKernel_continuous`, `greenKernel_differentiable`,
    `greenKernel_deriv_continuous`, `greenKernel_secondDeriv_jump`, `greenKernel_neg`,
    `greenKernel_exp_decay`, `integral_greenKernel`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_22349

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Interval Topology

/-! ### 1. Wave equation, history space, and profile operator -/

section WaveAndProfile

/-- The delay history Banach space `C([-r, 0], ℝ)`. -/
abbrev HistorySpace (r : ℝ) : Type :=
  C(Set.Icc (-r) 0, ℝ)

/-- The history segment `ϕ_ξ ∈ C([-r, 0], ℝ)` defined by `ϕ_ξ(θ) = ϕ(ξ + θ)`. -/
@[expose] def historySegment (r : ℝ) (_hr : 0 ≤ r) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ)
    (ξ : ℝ) : HistorySpace r where
  toFun θ := ϕ (ξ + θ.1)
  continuous_toFun := hϕ.comp (continuous_const.add continuous_subtype_val)

/-- Definitional expansion of `historySegment`. -/
theorem historySegment_def (r : ℝ) (hr : 0 ≤ r) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) (ξ : ℝ) :
    historySegment r hr ϕ hϕ ξ =
      ⟨fun θ : Set.Icc (-r) 0 ↦ ϕ (ξ + θ.1),
        hϕ.comp (continuous_const.add continuous_subtype_val)⟩ :=
  rfl

/-- Pointwise evaluation of `historySegment`. -/
@[simp, grind =]
theorem historySegment_apply (r : ℝ) (hr : 0 ≤ r) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) (ξ : ℝ)
    (θ : Set.Icc (-r) 0) :
    historySegment r hr ϕ hϕ ξ θ = ϕ (ξ + θ.1) :=
  rfl

/-- History segment of a constant function is the constant map. -/
@[simp]
theorem historySegment_const (r : ℝ) (hr : 0 ≤ r) (u ξ : ℝ) :
    historySegment r hr (fun _ ↦ u) continuous_const ξ = ContinuousMap.const _ u := by
  ext; rfl

/-- Time-rescaling map `θ ↦ c * θ` from `[-τ, 0]` into `[-cτ, 0]`. -/
@[expose] def scaleTimeMap (c : ℝ) (hc : 0 < c) (τ : ℝ) :
    C(Set.Icc (-τ) 0, Set.Icc (-(c * τ)) 0) where
  toFun θ := ⟨c * θ.1, ⟨by nlinarith [θ.2.1, hc], by nlinarith [θ.2.2, hc]⟩⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _

/-- Rescaled history `ψ^c ∈ C([-τ, 0], ℝ)` given by `ψ^c(θ) = ψ(c * θ)`. -/
@[expose] def scaledHistory (c : ℝ) (hc : 0 < c) {τ : ℝ} (ψ : HistorySpace (c * τ)) :
    HistorySpace τ :=
  ψ.comp (scaleTimeMap c hc τ)

/-- Pointwise evaluation of `scaledHistory`. -/
@[simp, grind =]
theorem scaledHistory_apply (c : ℝ) (hc : 0 < c) {τ : ℝ} (ψ : HistorySpace (c * τ))
    (θ : Set.Icc (-τ) 0) :
    scaledHistory c hc ψ θ =
      ψ ⟨c * θ.1, ⟨by nlinarith [θ.2.1, hc], by nlinarith [θ.2.2, hc]⟩⟩ :=
  rfl

/-- Rescaling a constant history yields the corresponding constant history. -/
@[simp]
theorem scaledHistory_const (c : ℝ) (hc : 0 < c) {τ : ℝ} (u : ℝ) :
    scaledHistory c hc (ContinuousMap.const _ u : HistorySpace (c * τ)) =
      ContinuousMap.const _ u := by
  ext; rfl

/-- Wave-speed rescaled reaction functional `f_c(ψ) = f(ψ^c)` on `C([-cτ, 0], ℝ)`. -/
@[expose] def scaledReaction (c : ℝ) (hc : 0 < c) {τ : ℝ} (_hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ψ : HistorySpace (c * τ)) : ℝ :=
  f (scaledHistory c hc ψ)

/-- Definitional expansion of `scaledReaction`. -/
theorem scaledReaction_def (c : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ψ : HistorySpace (c * τ)) :
    scaledReaction c hc hτ f ψ = f (scaledHistory c hc ψ) :=
  rfl

/-- Evaluation of `scaledReaction`. -/
@[simp, grind =]
theorem scaledReaction_apply (c : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ψ : HistorySpace (c * τ)) :
    scaledReaction c hc hτ f ψ = f (scaledHistory c hc ψ) :=
  rfl

/-- Evaluation of `scaledReaction` on a constant history. -/
@[grind =]
theorem scaledReaction_const (c : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (u : ℝ) :
    scaledReaction c hc hτ f (ContinuousMap.const _ u) = f (ContinuousMap.const _ u) := by
  simp

/-- Third-order linearized profile operator with parameter `α`:
`L_α(ϕ)(ξ) = α c ϕ'''(ξ) + D ϕ''(ξ) - c ϕ'(ξ) - β ϕ(ξ)`. -/
@[expose] def diffOpAlpha (α c D β : ℝ) (ϕ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  α * c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ - β * ϕ ξ

/-- Definitional expansion of `diffOpAlpha`. -/
theorem diffOpAlpha_def (α c D β : ℝ) (ϕ : ℝ → ℝ) :
    diffOpAlpha α c D β ϕ = fun ξ ↦
      α * c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ - β * ϕ ξ :=
  rfl

/-- Pointwise evaluation of `diffOpAlpha`. -/
@[simp, grind =]
theorem diffOpAlpha_apply (α c D β : ℝ) (ϕ : ℝ → ℝ) (ξ : ℝ) :
    diffOpAlpha α c D β ϕ ξ =
      α * c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ - β * ϕ ξ :=
  rfl

/-- Third-order linearized profile operator `L(ϕ)(ξ) = c ϕ'''(ξ) + D ϕ''(ξ) - c ϕ'(ξ) - β ϕ(ξ)`. -/
@[expose] def diffOp (c D β : ℝ) (ϕ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  diffOpAlpha 1 c D β ϕ ξ

/-- Definitional expansion of `diffOp`. -/
theorem diffOp_def (c D β : ℝ) (ϕ : ℝ → ℝ) :
    diffOp c D β ϕ = diffOpAlpha 1 c D β ϕ :=
  rfl

/-- Pointwise evaluation of `diffOp`. -/
@[simp, grind =]
theorem diffOp_apply (c D β : ℝ) (ϕ : ℝ → ℝ) (ξ : ℝ) :
    diffOp c D β ϕ ξ =
      c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ - β * ϕ ξ := by
  simp [diffOp]

/-- Nonclassical delayed reaction-diffusion PDE (Eq. (3.1)):
`∂_t u(x,t) = D ∂_x^2 u(x,t) + α ∂_x^2 ∂_t u(x,t) + f(u_t(x))`. -/
@[expose] def nonclassicalWavePDE (α D : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ hu : ∀ x : ℝ, Differentiable ℝ (u x),
    (∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ u y t)) ∧
    (∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ deriv (u y) t)) ∧
    ∀ x t : ℝ,
      deriv (u x) t = D * iteratedDeriv 2 (fun y ↦ u y t) x +
        α * iteratedDeriv 2 (fun y ↦ deriv (u y) t) x +
        f (historySegment τ hτ (u x) (hu x).continuous t)

/-- Traveling-wave profile ODE (Eq. (3.2)) with parameter `α`:
`α c ϕ'''(ξ) + D ϕ''(ξ) - c ϕ'(ξ) + f_c(ϕ_ξ) = 0`. -/
@[expose] def profileODEAlpha (α c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) : Prop :=
  ∀ ξ : ℝ, α * c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
    scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ ξ) = 0

/-- Normalized traveling-wave profile ODE (Eq. (3.3), `α = 1`):
`c ϕ'''(ξ) + D ϕ''(ξ) - c ϕ'(ξ) + f_c(ϕ_ξ) = 0`. -/
@[expose] def profileODE (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) : Prop :=
  profileODEAlpha 1 c D hc hτ f ϕ hϕ

/-- Definitional expansion of `profileODEAlpha`. -/
theorem profileODEAlpha_def (α c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) :
    profileODEAlpha α c D hc hτ f ϕ hϕ =
      (∀ ξ : ℝ, α * c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
        scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ ξ) = 0) :=
  rfl

/-- Pointwise characterization of `profileODEAlpha`. -/
theorem profileODEAlpha_iff (α c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) :
    profileODEAlpha α c D hc hτ f ϕ hϕ ↔
      ∀ ξ : ℝ, α * c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
        scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ ξ) = 0 :=
  Iff.rfl

/-- Definitional expansion of `profileODE`. -/
theorem profileODE_def (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) :
    profileODE c D hc hτ f ϕ hϕ =
      (∀ ξ : ℝ, 1 * c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
        scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ ξ) = 0) :=
  rfl

/-- Pointwise characterization of `profileODE`. -/
theorem profileODE_iff (c D : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) :
    profileODE c D hc hτ f ϕ hϕ ↔
      ∀ ξ : ℝ, c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
        scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ ξ) = 0 := by
  simp only [profileODE, profileODEAlpha, one_mul]

/-- The set `Γ` of continuous nondecreasing wave profiles connecting `0` at `-∞` to `K` at `+∞`. -/
@[expose] def Gamma (K : ℝ) : Set (ℝ → ℝ) :=
  {ϕ | Continuous ϕ ∧ Monotone ϕ ∧
    Filter.Tendsto ϕ Filter.atBot (nhds 0) ∧ Filter.Tendsto ϕ Filter.atTop (nhds K)}

/-- Definitional expansion of `Gamma`. -/
theorem gamma_def (K : ℝ) :
    Gamma K = {ϕ | Continuous ϕ ∧ Monotone ϕ ∧
      Filter.Tendsto ϕ Filter.atBot (nhds 0) ∧ Filter.Tendsto ϕ Filter.atTop (nhds K)} :=
  rfl

/-- Membership characterization for `Gamma K`. -/
theorem mem_gamma_iff {K : ℝ} {ϕ : ℝ → ℝ} :
    ϕ ∈ Gamma K ↔ Continuous ϕ ∧ Monotone ϕ ∧
      Filter.Tendsto ϕ Filter.atBot (nhds 0) ∧ Filter.Tendsto ϕ Filter.atTop (nhds K) :=
  Iff.rfl

/-- Any profile `ϕ ∈ Gamma K` satisfies `0 ≤ ϕ ξ ≤ K` for all `ξ ∈ ℝ`. -/
theorem mem_gamma_bounds {K : ℝ} {ϕ : ℝ → ℝ} (hϕ : ϕ ∈ Gamma K) :
    ∀ ξ : ℝ, 0 ≤ ϕ ξ ∧ ϕ ξ ≤ K := by
  intro ξ
  refine ⟨?_, ?_⟩
  · exact le_of_tendsto hϕ.2.2.1 ((eventually_le_atBot ξ).mono fun y hy ↦ hϕ.2.1 hy)
  · exact ge_of_tendsto hϕ.2.2.2 ((eventually_ge_atTop ξ).mono fun y hy ↦ hϕ.2.1 hy)

/-- Shifted nonlinear reaction operator `H(ϕ)(ξ) = β ϕ(ξ) + f_c(ϕ_ξ)`. -/
@[expose] def H_op (c β : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) (ξ : ℝ) : ℝ :=
  β * ϕ ξ + scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ ξ)

/-- Definitional expansion of `H_op`. -/
theorem H_op_def (c β : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) :
    H_op c β hc hτ f ϕ hϕ = fun ξ ↦
      β * ϕ ξ + scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ ξ) :=
  rfl

/-- Pointwise evaluation of `H_op`. -/
@[simp, grind =]
theorem H_op_apply (c β : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : HistorySpace τ → ℝ) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) (ξ : ℝ) :
    H_op c β hc hτ f ϕ hϕ ξ =
      β * ϕ ξ + scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ ξ) :=
  rfl

end WaveAndProfile

/-! ### 2. Conditions `(C1)`–`(C3)` and Lemma 3.1 -/

section ConditionsAndLemma31

/-- Hypothesis `(C1)`: `K > 0`, `f(0̂) = f(K̂) = 0`, and `f(û) > 0` for `0 < u < K`. -/
@[expose] def CondC1 {τ : ℝ} (_hτ : 0 ≤ τ) (K : ℝ) (f : HistorySpace τ → ℝ) : Prop :=
  0 < K ∧ f (ContinuousMap.const _ 0) = 0 ∧ f (ContinuousMap.const _ K) = 0 ∧
    ∀ u : ℝ, 0 < u → u < K → 0 < f (ContinuousMap.const _ u)

/-- Hypothesis `(C2)`: `f` is globally Lipschitz and quasi-monotone with rate `β > 0`. -/
@[expose] def CondC2 (c : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (K β : ℝ) (f : HistorySpace τ → ℝ) : Prop :=
  (∃ L : NNReal, 0 < L ∧ LipschitzWith L f) ∧ 0 < β ∧
    ∀ φ ψ : HistorySpace (c * τ), (∀ s, 0 ≤ ψ s ∧ ψ s ≤ φ s ∧ φ s ≤ K) →
      0 ≤ scaledReaction c hc hτ f φ - scaledReaction c hc hτ f ψ +
        β * (φ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩ -
          ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩)

/-- Hypothesis `(C3)`: `H` induces a continuous map on `BC(ℝ, [0, K])` bounded on `Γ`. -/
@[expose] def CondC3 (c : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (K β : ℝ) (f : HistorySpace τ → ℝ) : Prop :=
  (∃ H_bc : {ϕ : ℝ →ᵇ ℝ | ∀ ξ, 0 ≤ ϕ ξ ∧ ϕ ξ ≤ K} → (ℝ →ᵇ ℝ),
    (∀ ϕ ξ, H_bc ϕ ξ = H_op c β hc hτ f ϕ.1 ϕ.1.continuous ξ) ∧ Continuous H_bc) ∧
    BddAbove (Set.range fun ϕ : Gamma K ↦
      sSup (Set.range fun ξ : ℝ ↦ |H_op c β hc hτ f ϕ.1 ϕ.2.1 ξ|))

/-- Lemma 3.1(iii): under `(C2)`, `H` preserves pointwise order on `[0, K]`. -/
theorem lemma_3_1_order_preserving {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    {K β : ℝ} {f : HistorySpace τ → ℝ} (hC2 : CondC2 c hc hτ K β f) :
    ∀ ψ φ : ℝ → ℝ, ∀ (hψ : Continuous ψ) (hφ : Continuous φ),
      (∀ ξ, 0 ≤ ψ ξ ∧ ψ ξ ≤ φ ξ ∧ φ ξ ≤ K) →
      ∀ ξ, H_op c β hc hτ f ψ hψ ξ ≤ H_op c β hc hτ f φ hφ ξ := by
  intro ψ φ hψ hφ hord ξ
  have hseg : ∀ s : Set.Icc (-(c * τ)) 0,
      0 ≤ historySegment (c * τ) (mul_nonneg hc.le hτ) ψ hψ ξ s ∧
      historySegment (c * τ) (mul_nonneg hc.le hτ) ψ hψ ξ s ≤
        historySegment (c * τ) (mul_nonneg hc.le hτ) φ hφ ξ s ∧
      historySegment (c * τ) (mul_nonneg hc.le hτ) φ hφ ξ s ≤ K :=
    fun s ↦ hord (ξ + s.1)
  have hmono := hC2.2.2 _ _ hseg
  simp only [historySegment_apply, add_zero] at hmono
  simp only [H_op_apply]
  linarith

/-- Lemma 3.1(i): under `(C1)` and `(C2)`, `0 ≤ H(ϕ)(ξ) ≤ β K` for all `ϕ ∈ Γ` and `ξ ∈ ℝ`. -/
theorem lemma_3_1_bounds {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    {K β : ℝ} {f : HistorySpace τ → ℝ}
    (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f) :
    ∀ ϕ : ℝ → ℝ, ∀ (hϕ : ϕ ∈ Gamma K) (ξ : ℝ),
      0 ≤ H_op c β hc hτ f ϕ hϕ.1 ξ ∧ H_op c β hc hτ f ϕ hϕ.1 ξ ≤ β * K := by
  intro ϕ hϕ ξ
  have hb := mem_gamma_bounds hϕ
  have hord := lemma_3_1_order_preserving hc hτ hC2
  have hlow := hord (fun _ ↦ 0) ϕ continuous_const hϕ.1
    (fun x ↦ ⟨le_rfl, (hb x).1, (hb x).2⟩) ξ
  have hhigh := hord ϕ (fun _ ↦ K) hϕ.1 continuous_const
    (fun x ↦ ⟨(hb x).1, (hb x).2, le_rfl⟩) ξ
  simp only [H_op_apply, historySegment_const, scaledReaction_const, mul_zero,
    hC1.2.1, hC1.2.2.1, add_zero] at hlow hhigh
  exact ⟨hlow, hhigh⟩

/-- Lemma 3.1(ii): under `(C2)`, `H(ϕ)` is monotone for every `ϕ ∈ Γ`. -/
theorem lemma_3_1_monotone {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    {K β : ℝ} {f : HistorySpace τ → ℝ} (hC2 : CondC2 c hc hτ K β f) :
    ∀ ϕ : ℝ → ℝ, ∀ (hϕ : ϕ ∈ Gamma K), Monotone (H_op c β hc hτ f ϕ hϕ.1) := by
  intro ϕ hϕ x y hxy
  have hb := mem_gamma_bounds hϕ
  have hshift : Continuous (fun t ↦ ϕ (t + (y - x))) :=
    hϕ.1.comp (continuous_id.add continuous_const)
  have hord := lemma_3_1_order_preserving hc hτ hC2 ϕ (fun t ↦ ϕ (t + (y - x)))
    hϕ.1 hshift (fun t ↦ ⟨(hb t).1, hϕ.2.1 (by linarith), (hb _).2⟩) x
  have hseg_eq : historySegment (c * τ) (mul_nonneg hc.le hτ)
      (fun t ↦ ϕ (t + (y - x))) hshift x =
      historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ.1 y := by
    ext θ
    simp only [historySegment_apply]
    ring_nf
  rw [H_op_apply, H_op_apply, show x + (y - x) = y by ring, hseg_eq] at hord
  exact hord

private lemma continuous_historySegment_comp {r : ℝ} (hr : 0 ≤ r) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) :
    Continuous (historySegment r hr ϕ hϕ) := by
  rw [Metric.continuous_iff]
  intro ξ₀ ε hε
  let Kset : Set ℝ := Set.Icc (ξ₀ - r - 1) (ξ₀ + 1)
  have huc : UniformContinuousOn ϕ Kset :=
    isCompact_Icc.uniformContinuousOn_of_continuous hϕ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, huc⟩ := huc ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun ξ hξ ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro θ
  have hξ1 : |ξ - ξ₀| < 1 := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hξ (min_le_right _ _)
  rw [abs_lt] at hξ1
  have hmem1 : ξ + θ.1 ∈ Kset := ⟨by linarith [θ.2.1, hξ1.1], by linarith [θ.2.2, hξ1.2]⟩
  have hmem2 : ξ₀ + θ.1 ∈ Kset := ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩
  apply huc (ξ + θ.1) hmem1 (ξ₀ + θ.1) hmem2
  simpa [Real.dist_eq] using lt_of_lt_of_le hξ (min_le_left _ _)

private lemma dist_scaledHistory_le {c : ℝ} (hc : 0 < c) {τ : ℝ}
    (ψ₁ ψ₂ : HistorySpace (c * τ)) :
    dist (scaledHistory c hc ψ₁) (scaledHistory c hc ψ₂) ≤ dist ψ₁ ψ₂ := by
  rw [ContinuousMap.dist_le dist_nonneg]
  intro θ
  exact (ContinuousMap.dist_le (f := ψ₁) (g := ψ₂) dist_nonneg).1 le_rfl _

/-- Conditions `(C1)` and `(C2)` automatically imply `(C3)`. -/
theorem condC3_of_condC1_condC2 {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    {K β : ℝ} {f : HistorySpace τ → ℝ}
    (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f) :
    CondC3 c hc hτ K β f := by
  have hC2' := hC2
  obtain ⟨⟨L, _, hLip⟩, hβ, _⟩ := hC2
  let M : ℝ := β * K + (L : ℝ) * K + |f (ContinuousMap.const _ 0)|
  have hM_nonneg : 0 ≤ M := by positivity [hC1.1]
  let H_bc : {ϕ : ℝ →ᵇ ℝ | ∀ ξ, 0 ≤ ϕ ξ ∧ ϕ ξ ≤ K} → (ℝ →ᵇ ℝ) := fun ϕ ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (H_op c β hc hτ f ϕ.1 ϕ.1.continuous)
      ((continuous_const.mul ϕ.1.continuous).add
        (hLip.continuous.comp ((ContinuousMap.continuous_precomp (scaleTimeMap c hc τ)).comp
          (continuous_historySegment_comp (mul_nonneg hc.le hτ) ϕ.1 ϕ.1.continuous))))
      M fun ξ ↦ by
        rw [Real.norm_eq_abs, H_op_apply]
        set seg := scaledHistory c hc
          (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ.1 ϕ.1.continuous ξ)
        have h1 : |β * ϕ.1 ξ| ≤ β * K := by
          rw [abs_mul, abs_of_pos hβ, abs_of_nonneg (ϕ.2 ξ).1]
          exact mul_le_mul_of_nonneg_left (ϕ.2 ξ).2 hβ.le
        have hseg : dist seg (ContinuousMap.const _ 0) ≤ K := by
          rw [ContinuousMap.dist_le hC1.1.le]
          intro θ
          simp only [seg, scaledHistory_apply, historySegment_apply, ContinuousMap.coe_const,
            Function.const_apply, Real.dist_eq, sub_zero]
          rw [abs_of_nonneg (ϕ.2 _).1]
          exact (ϕ.2 _).2
        have h3 : |f seg - f (ContinuousMap.const _ 0)| ≤ (L : ℝ) * K := by
          rw [← Real.dist_eq]
          exact (hLip.dist_le_mul seg _).trans (mul_le_mul_of_nonneg_left hseg L.coe_nonneg)
        have h2 : |f seg| ≤ (L : ℝ) * K + |f (ContinuousMap.const _ 0)| := by
          have htri : |f seg| ≤
              |f seg - f (ContinuousMap.const _ 0)| + |f (ContinuousMap.const _ 0)| := by
            simpa using abs_sub_le (f seg) (f (ContinuousMap.const _ 0)) (0 : ℝ)
          linarith
        calc |β * ϕ.1 ξ + f seg|
            ≤ |β * ϕ.1 ξ| + |f seg| := abs_add_le _ _
          _ ≤ β * K + ((L : ℝ) * K + |f (ContinuousMap.const _ 0)|) := add_le_add h1 h2
          _ = M := by ring
  refine ⟨⟨H_bc, fun ϕ ξ ↦ rfl, ?_⟩, ?_⟩
  · refine LipschitzWith.continuous
      ((lipschitzWith_iff_dist_le_mul
        (K := ⟨β + L, add_nonneg hβ.le L.coe_nonneg⟩)).2 fun ϕ ψ ↦ ?_)
    change dist (H_bc ϕ) (H_bc ψ) ≤ (β + L) * dist ϕ ψ
    rw [BoundedContinuousFunction.dist_le
      (mul_nonneg (add_nonneg hβ.le L.coe_nonneg) dist_nonneg)]
    intro ξ
    rw [Real.dist_eq]
    change |H_op c β hc hτ f ϕ.1 ϕ.1.continuous ξ -
      H_op c β hc hτ f ψ.1 ψ.1.continuous ξ| ≤ (β + L) * dist ϕ ψ
    simp only [H_op_apply, scaledReaction_apply]
    set seg₁ := scaledHistory c hc
      (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ.1 ϕ.1.continuous ξ)
    set seg₂ := scaledHistory c hc
      (historySegment (c * τ) (mul_nonneg hc.le hτ) ψ.1 ψ.1.continuous ξ)
    have h1 : |β * ϕ.1 ξ - β * ψ.1 ξ| ≤ β * dist ϕ ψ := by
      rw [← mul_sub, abs_mul, abs_of_pos hβ, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist ξ) hβ.le
    have h2 : |f seg₁ - f seg₂| ≤ (L : ℝ) * dist ϕ ψ := by
      rw [← Real.dist_eq]
      refine (hLip.dist_le_mul seg₁ seg₂).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
      refine (dist_scaledHistory_le hc _ _).trans ?_
      rw [ContinuousMap.dist_le dist_nonneg]
      intro θ
      exact BoundedContinuousFunction.dist_coe_le_dist _
    calc |β * ϕ.1 ξ + f seg₁ - (β * ψ.1 ξ + f seg₂)|
        = |(β * ϕ.1 ξ - β * ψ.1 ξ) + (f seg₁ - f seg₂)| := by ring_nf
      _ ≤ |β * ϕ.1 ξ - β * ψ.1 ξ| + |f seg₁ - f seg₂| := abs_add_le _ _
      _ ≤ β * dist ϕ ψ + (L : ℝ) * dist ϕ ψ := add_le_add h1 h2
      _ = (β + L) * dist ϕ ψ := by ring
  · refine ⟨β * K, ?_⟩
    rintro _ ⟨ϕ, rfl⟩
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ξ, rfl⟩
    dsimp only
    have hb := lemma_3_1_bounds hc hτ hC1 hC2' ϕ.1 ϕ.2 ξ
    rw [abs_of_nonneg hb.1]
    exact hb.2

end ConditionsAndLemma31

/-! ### 3. Characteristic polynomial and spectral gap -/

section CharacteristicPolynomial

/-- Complex characteristic polynomial `Δ(λ) = c λ³ + D λ² - c λ - β`. -/
@[expose] def charPoly (c D β : ℝ) (lam : ℂ) : ℂ :=
  (c : ℂ) * lam ^ 3 + (D : ℂ) * lam ^ 2 - (c : ℂ) * lam - (β : ℂ)

/-- Definitional expansion of `charPoly`. -/
theorem charPoly_def (c D β : ℝ) (lam : ℂ) :
    charPoly c D β lam = (c : ℂ) * lam ^ 3 + (D : ℂ) * lam ^ 2 - (c : ℂ) * lam - (β : ℂ) :=
  rfl

/-- Evaluation of `charPoly`. -/
@[simp, grind =]
theorem charPoly_apply (c D β : ℝ) (lam : ℂ) :
    charPoly c D β lam = (c : ℂ) * lam ^ 3 + (D : ℂ) * lam ^ 2 - (c : ℂ) * lam - (β : ℂ) :=
  rfl

/-- Real characteristic polynomial `Δ(λ) = c λ³ + D λ² - c λ - β` for `λ ∈ ℝ`. -/
@[expose] def charPolyReal (c D β lam : ℝ) : ℝ :=
  c * lam ^ 3 + D * lam ^ 2 - c * lam - β

/-- Definitional expansion of `charPolyReal`. -/
theorem charPolyReal_def (c D β lam : ℝ) :
    charPolyReal c D β lam = c * lam ^ 3 + D * lam ^ 2 - c * lam - β :=
  rfl

/-- Evaluation of `charPolyReal`. -/
@[simp, grind =]
theorem charPolyReal_apply (c D β lam : ℝ) :
    charPolyReal c D β lam = c * lam ^ 3 + D * lam ^ 2 - c * lam - β :=
  rfl

/-- Compatibility between `charPoly` and `charPolyReal` on real arguments. -/
@[simp]
theorem charPoly_ofReal (c D β lam : ℝ) :
    charPoly c D β (lam : ℂ) = (charPolyReal c D β lam : ℂ) := by
  simp [charPoly, charPolyReal]

/-- Proposition 3.2: for `c > 0`, `D > 0`, and `β > 0`, `Δ(iw) ≠ 0` for all `w ∈ ℝ`. -/
theorem charPoly_imag_ne_zero {c D β : ℝ} (_hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) (w : ℝ) :
    charPoly c D β ((w : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have hre : (charPoly c D β ((w : ℂ) * Complex.I)).re = -D * w ^ 2 - β := by
    have hval : charPoly c D β ((w : ℂ) * Complex.I) =
        ⟨-D * w ^ 2 - β, -c * w ^ 3 - c * w⟩ := by
      apply Complex.ext
      · simp [charPoly_apply, pow_succ]
      · simp [charPoly_apply, pow_succ]
    rw [hval]
  have hneg : -D * w ^ 2 - β < 0 := by nlinarith [sq_nonneg w]
  rw [hzero, Complex.zero_re] at hre
  linarith

private lemma exists_pos_root_charPolyReal {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) :
    ∃ lam_pos : ℝ, 0 < lam_pos ∧ charPolyReal c D β lam_pos = 0 := by
  let R : ℝ := max 2 ((D + c + β) / c)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_nonneg : 0 ≤ R := by linarith
  have hRc : D + c + β ≤ c * R := (div_le_iff₀' hc).1 (le_max_right _ _)
  have h0 : charPolyReal c D β 0 ≤ 0 := by
    simp only [charPolyReal_apply]
    linarith
  have hR_val : 0 ≤ charPolyReal c D β R := by
    simp only [charPolyReal_apply]
    have hRsq : 3 ≤ R ^ 2 - 1 := by nlinarith
    have hprod : 3 * (D + c + β) ≤ c * R * (R ^ 2 - 1) := by nlinarith
    have hDsq : 0 ≤ D * R ^ 2 := by positivity
    nlinarith
  have hcont : Continuous (charPolyReal c D β) := by
    unfold charPolyReal
    fun_prop
  obtain ⟨lam_pos, hmem, hroot⟩ := intermediate_value_Icc hR_nonneg hcont.continuousOn ⟨h0, hR_val⟩
  refine ⟨lam_pos, ?_, hroot⟩
  rcases hmem.1.eq_or_lt with rfl | hpos
  · simp only [charPolyReal_apply] at hroot
    linarith
  · exact hpos

private lemma exists_roots_factor_charPoly {c D β lam_pos : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) (hpos : 0 < lam_pos)
    (hroot : charPolyReal c D β lam_pos = 0) :
    ∃ ρ₂ ρ₃ : ℂ, ρ₂.re < 0 ∧ ρ₃.re < 0 ∧
      (∀ lam : ℂ, charPoly c D β lam = (c : ℂ) * (lam - lam_pos) * (lam - ρ₂) * (lam - ρ₃)) ∧
      ((∃ r₂ r₃ : ℝ, r₂ < 0 ∧ r₃ < 0 ∧ ρ₂ = r₂ ∧ ρ₃ = r₃) ∨ ρ₃ = starRingEnd ℂ ρ₂) := by
  let p : ℝ := D / c + lam_pos
  let q : ℝ := β / (c * lam_pos)
  have hp : 0 < p := add_pos (div_pos hD hc) hpos
  have hq : 0 < q := div_pos hβ (mul_pos hc hpos)
  have hβ_eq : β = c * lam_pos ^ 3 + D * lam_pos ^ 2 - c * lam_pos := by
    simp only [charPolyReal_apply] at hroot
    linarith
  have hq_eq : q = lam_pos ^ 2 + (D / c) * lam_pos - 1 := by
    dsimp only [q]
    rw [hβ_eq]
    field_simp
  have hfac_quad : ∀ lam : ℂ,
      charPoly c D β lam = (c : ℂ) * (lam - lam_pos) * (lam ^ 2 + (p : ℂ) * lam + (q : ℂ)) := by
    intro lam
    have hqC : (q : ℂ) = (lam_pos : ℂ) ^ 2 + ((D : ℂ) / (c : ℂ)) * (lam_pos : ℂ) - 1 := by
      exact_mod_cast hq_eq
    have hpC : (p : ℂ) = (D : ℂ) / (c : ℂ) + (lam_pos : ℂ) := by
      exact_mod_cast (rfl : p = D / c + lam_pos)
    have hβC : (β : ℂ) =
        (c : ℂ) * (lam_pos : ℂ) ^ 3 + (D : ℂ) * (lam_pos : ℂ) ^ 2 - (c : ℂ) * (lam_pos : ℂ) := by
      exact_mod_cast hβ_eq
    simp only [charPoly_apply, hpC, hqC, hβC]
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    field_simp
    ring
  rcases le_or_gt 0 (p ^ 2 - 4 * q) with hdisc | hdisc
  · let s : ℝ := Real.sqrt (p ^ 2 - 4 * q)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hdisc
    have hsp : s < p := by nlinarith
    let r₂ : ℝ := (-p - s) / 2
    let r₃ : ℝ := (-p + s) / 2
    have hr₂ : r₂ < 0 := by dsimp [r₂]; linarith
    have hr₃ : r₃ < 0 := by dsimp [r₃]; linarith
    refine ⟨(r₂ : ℂ), (r₃ : ℂ), by simpa using hr₂, by simpa using hr₃, fun lam ↦ ?_,
      Or.inl ⟨r₂, r₃, hr₂, hr₃, rfl, rfl⟩⟩
    rw [hfac_quad lam]
    have hquad : (lam - (r₂ : ℂ)) * (lam - (r₃ : ℂ)) = lam ^ 2 + (p : ℂ) * lam + (q : ℂ) := by
      have hsum : r₂ + r₃ = -p := by dsimp [r₂, r₃]; ring
      have hprod : r₂ * r₃ = q := by
        dsimp [r₂, r₃]
        nlinarith [hs_sq]
      have hsumC : (r₂ : ℂ) + (r₃ : ℂ) = -(p : ℂ) := by exact_mod_cast hsum
      have hprodC : (r₂ : ℂ) * (r₃ : ℂ) = (q : ℂ) := by exact_mod_cast hprod
      calc (lam - (r₂ : ℂ)) * (lam - (r₃ : ℂ))
          = lam ^ 2 - ((r₂ : ℂ) + (r₃ : ℂ)) * lam + (r₂ : ℂ) * (r₃ : ℂ) := by ring
        _ = lam ^ 2 + (p : ℂ) * lam + (q : ℂ) := by rw [hsumC, hprodC]; ring
    rw [← hquad]
    ring
  · let s : ℝ := Real.sqrt (4 * q - p ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = 4 * q - p ^ 2 := Real.sq_sqrt (by linarith)
    let ρ₂ : ℂ := ⟨-p / 2, s / 2⟩
    let ρ₃ : ℂ := starRingEnd ℂ ρ₂
    have hρ₂_re : ρ₂.re < 0 := by simp [ρ₂]; linarith
    have hρ₃_re : ρ₃.re < 0 := by simp [ρ₃, ρ₂]; linarith
    refine ⟨ρ₂, ρ₃, hρ₂_re, hρ₃_re, fun lam ↦ ?_, Or.inr rfl⟩
    rw [hfac_quad lam]
    have hquad : (lam - ρ₂) * (lam - ρ₃) = lam ^ 2 + (p : ℂ) * lam + (q : ℂ) := by
      have hsumC : ρ₂ + ρ₃ = -(p : ℂ) := by
        apply Complex.ext
        · simp [ρ₂, ρ₃]
        · simp [ρ₂, ρ₃]
      have hprodC : ρ₂ * ρ₃ = (q : ℂ) := by
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, ρ₂, ρ₃]
          nlinarith [hs_sq]
        · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im, ρ₂, ρ₃]
          ring
      calc (lam - ρ₂) * (lam - ρ₃)
          = lam ^ 2 - (ρ₂ + ρ₃) * lam + ρ₂ * ρ₃ := by ring
        _ = lam ^ 2 + (p : ℂ) * lam + (q : ℂ) := by rw [hsumC, hprodC]; ring
    rw [← hquad]
    ring

/-- Proposition 3.3: root count, left half-plane location, and spectral gap
for `Δ(λ) = c λ³ + D λ² - c λ - β` when `c > 0`, `D > 0`, and `β > 0`. -/
theorem charPoly_rootCount {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) :
    (∃! lam_pos : ℝ, 0 < lam_pos ∧ charPoly c D β (lam_pos : ℂ) = 0) ∧
    (∃ (lam_pos : ℝ) (ρ₂ ρ₃ : ℂ), 0 < lam_pos ∧ ρ₂.re < 0 ∧ ρ₃.re < 0 ∧
      (∀ lam : ℂ, charPoly c D β lam = (c : ℂ) * (lam - lam_pos) * (lam - ρ₂) * (lam - ρ₃)) ∧
      ((∃ r₂ r₃ : ℝ, r₂ < 0 ∧ r₃ < 0 ∧ ρ₂ = r₂ ∧ ρ₃ = r₃) ∨ (ρ₃ = starRingEnd ℂ ρ₂))) ∧
    (∃ μ₀ > 0, ∀ lam : ℂ, charPoly c D β lam = 0 → μ₀ ≤ |lam.re|) := by
  obtain ⟨lam_pos, hpos, hroot⟩ := exists_pos_root_charPolyReal hc hD hβ
  obtain ⟨ρ₂, ρ₃, hρ₂, hρ₃, hfac, hcases⟩ :=
    exists_roots_factor_charPoly hc hD hβ hpos hroot
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  refine ⟨⟨lam_pos, ⟨hpos, by rw [charPoly_ofReal, hroot, Complex.ofReal_zero]⟩, ?_⟩,
    ⟨lam_pos, ρ₂, ρ₃, hpos, hρ₂, hρ₃, hfac, hcases⟩, ?_⟩
  · rintro x ⟨hx_pos, hx_root⟩
    rw [hfac (x : ℂ)] at hx_root
    simp only [mul_eq_zero, hcC, false_or, sub_eq_zero] at hx_root
    rcases hx_root with (hx | hx) | hx
    · exact Complex.ofReal_injective hx
    · have hre : ((x : ℂ)).re = ρ₂.re := congrArg Complex.re hx
      simp only [Complex.ofReal_re] at hre
      linarith
    · have hre : ((x : ℂ)).re = ρ₃.re := congrArg Complex.re hx
      simp only [Complex.ofReal_re] at hre
      linarith
  · refine ⟨min lam_pos (min (-ρ₂.re) (-ρ₃.re)), lt_min hpos (lt_min (neg_pos.mpr hρ₂)
      (neg_pos.mpr hρ₃)), fun lam hlam ↦ ?_⟩
    rw [hfac lam] at hlam
    simp only [mul_eq_zero, hcC, false_or, sub_eq_zero] at hlam
    rcases hlam with (rfl | rfl) | rfl
    · simp only [Complex.ofReal_re, abs_of_pos hpos]
      exact min_le_left _ _
    · rw [abs_of_neg hρ₂]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [abs_of_neg hρ₃]
      exact (min_le_right _ _).trans (min_le_right _ _)

end CharacteristicPolynomial

/-! ### 4. Green's function `(M1)`–`(M3)` and Lemma 3.6 -/

section GreensFunction

/-- First Green's function coefficient `A₁ = -1 / (c (λ₁ - λ₂) (λ₁ - λ₃))`. -/
@[expose] def greenCoeff₁ (c lam₁ lam₂ lam₃ : ℝ) : ℝ :=
  -1 / (c * (lam₁ - lam₂) * (lam₁ - lam₃))

/-- Definitional expansion of `greenCoeff₁`. -/
theorem greenCoeff₁_def (c lam₁ lam₂ lam₃ : ℝ) :
    greenCoeff₁ c lam₁ lam₂ lam₃ = -1 / (c * (lam₁ - lam₂) * (lam₁ - lam₃)) :=
  rfl

/-- Evaluation of `greenCoeff₁`. -/
@[simp, grind =]
theorem greenCoeff₁_apply (c lam₁ lam₂ lam₃ : ℝ) :
    greenCoeff₁ c lam₁ lam₂ lam₃ = -1 / (c * (lam₁ - lam₂) * (lam₁ - lam₃)) :=
  rfl

/-- Second Green's function coefficient `A₂ = -1 / (c (λ₂ - λ₁) (λ₂ - λ₃))`. -/
@[expose] def greenCoeff₂ (c lam₁ lam₂ lam₃ : ℝ) : ℝ :=
  -1 / (c * (lam₂ - lam₁) * (lam₂ - lam₃))

/-- Definitional expansion of `greenCoeff₂`. -/
theorem greenCoeff₂_def (c lam₁ lam₂ lam₃ : ℝ) :
    greenCoeff₂ c lam₁ lam₂ lam₃ = -1 / (c * (lam₂ - lam₁) * (lam₂ - lam₃)) :=
  rfl

/-- Evaluation of `greenCoeff₂`. -/
@[simp, grind =]
theorem greenCoeff₂_apply (c lam₁ lam₂ lam₃ : ℝ) :
    greenCoeff₂ c lam₁ lam₂ lam₃ = -1 / (c * (lam₂ - lam₁) * (lam₂ - lam₃)) :=
  rfl

/-- Third Green's function coefficient `A₃ = -1 / (c (λ₃ - λ₁) (λ₃ - λ₂))`. -/
@[expose] def greenCoeff₃ (c lam₁ lam₂ lam₃ : ℝ) : ℝ :=
  -1 / (c * (lam₃ - lam₁) * (lam₃ - lam₂))

/-- Definitional expansion of `greenCoeff₃`. -/
theorem greenCoeff₃_def (c lam₁ lam₂ lam₃ : ℝ) :
    greenCoeff₃ c lam₁ lam₂ lam₃ = -1 / (c * (lam₃ - lam₁) * (lam₃ - lam₂)) :=
  rfl

/-- Evaluation of `greenCoeff₃`. -/
@[simp, grind =]
theorem greenCoeff₃_apply (c lam₁ lam₂ lam₃ : ℝ) :
    greenCoeff₃ c lam₁ lam₂ lam₃ = -1 / (c * (lam₃ - lam₁) * (lam₃ - lam₂)) :=
  rfl

/-- Green's kernel `G(ξ)` of the linearized operator `L` for real roots `λ₁, λ₂, λ₃`:
`G(ξ) = A₃ e^{λ₃ ξ}` for `ξ < 0`, and `G(ξ) = -(A₁ e^{λ₁ ξ} + A₂ e^{λ₂ ξ})` for `ξ ≥ 0`. -/
@[expose] def greenKernel (c lam₁ lam₂ lam₃ ξ : ℝ) : ℝ :=
  if ξ < 0 then greenCoeff₃ c lam₁ lam₂ lam₃ * Real.exp (lam₃ * ξ)
  else -(greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * ξ) +
    greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * ξ))

/-- Definitional expansion of `greenKernel`. -/
theorem greenKernel_def (c lam₁ lam₂ lam₃ : ℝ) :
    greenKernel c lam₁ lam₂ lam₃ = fun ξ ↦
      if ξ < 0 then greenCoeff₃ c lam₁ lam₂ lam₃ * Real.exp (lam₃ * ξ)
      else -(greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * ξ) +
        greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * ξ)) :=
  rfl

/-- Pointwise evaluation of `greenKernel`. -/
@[simp, grind =]
theorem greenKernel_apply (c lam₁ lam₂ lam₃ ξ : ℝ) :
    greenKernel c lam₁ lam₂ lam₃ ξ =
      if ξ < 0 then greenCoeff₃ c lam₁ lam₂ lam₃ * Real.exp (lam₃ * ξ)
      else -(greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * ξ) +
        greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * ξ)) :=
  rfl

/-- Sum of the three Green residue coefficients vanishes: `A₁ + A₂ + A₃ = 0`. -/
lemma greenCoeff_sum_zero {c lam₁ lam₂ lam₃ : ℝ}
    (hc : c ≠ 0) (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) :
    greenCoeff₁ c lam₁ lam₂ lam₃ + greenCoeff₂ c lam₁ lam₂ lam₃ +
      greenCoeff₃ c lam₁ lam₂ lam₃ = 0 := by
  simp only [greenCoeff₁_apply, greenCoeff₂_apply, greenCoeff₃_apply]
  field_simp [sub_ne_zero.mpr h₁₂, sub_ne_zero.mpr h₁₃, sub_ne_zero.mpr h₂₃,
    sub_ne_zero.mpr h₁₂.symm, sub_ne_zero.mpr h₁₃.symm, sub_ne_zero.mpr h₂₃.symm]
  ring

/-- Weighted sum of the three Green residue coefficients vanishes: `λ₁ A₁ + λ₂ A₂ + λ₃ A₃ = 0`. -/
lemma greenCoeff_mul_sum_zero {c lam₁ lam₂ lam₃ : ℝ}
    (hc : c ≠ 0) (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) :
    lam₁ * greenCoeff₁ c lam₁ lam₂ lam₃ + lam₂ * greenCoeff₂ c lam₁ lam₂ lam₃ +
      lam₃ * greenCoeff₃ c lam₁ lam₂ lam₃ = 0 := by
  simp only [greenCoeff₁_apply, greenCoeff₂_apply, greenCoeff₃_apply]
  field_simp [sub_ne_zero.mpr h₁₂, sub_ne_zero.mpr h₁₃, sub_ne_zero.mpr h₂₃,
    sub_ne_zero.mpr h₁₂.symm, sub_ne_zero.mpr h₁₃.symm, sub_ne_zero.mpr h₂₃.symm]
  ring

/-- Second-moment identity for the Green residue coefficients: `c(λ₁² A₁ + λ₂² A₂ + λ₃² A₃) = 1`. -/
lemma greenCoeff_sq_sum {c lam₁ lam₂ lam₃ : ℝ}
    (hc : c ≠ 0) (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) :
    -(lam₁ ^ 2 * greenCoeff₁ c lam₁ lam₂ lam₃ + lam₂ ^ 2 * greenCoeff₂ c lam₁ lam₂ lam₃ +
      lam₃ ^ 2 * greenCoeff₃ c lam₁ lam₂ lam₃) = 1 / c := by
  simp only [greenCoeff₁_apply, greenCoeff₂_apply, greenCoeff₃_apply]
  field_simp [sub_ne_zero.mpr h₁₂, sub_ne_zero.mpr h₁₃, sub_ne_zero.mpr h₂₃,
    sub_ne_zero.mpr h₁₂.symm, sub_ne_zero.mpr h₁₃.symm, sub_ne_zero.mpr h₂₃.symm]
  ring

private lemma greenCoeff_div_sum {c lam₁ lam₂ lam₃ : ℝ}
    (hc : c ≠ 0) (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0) (h₃ : lam₃ ≠ 0)
    (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) :
    greenCoeff₁ c lam₁ lam₂ lam₃ / lam₁ + greenCoeff₂ c lam₁ lam₂ lam₃ / lam₂ +
      greenCoeff₃ c lam₁ lam₂ lam₃ / lam₃ = -1 / (c * lam₁ * lam₂ * lam₃) := by
  simp only [greenCoeff₁_apply, greenCoeff₂_apply, greenCoeff₃_apply]
  field_simp [sub_ne_zero.mpr h₁₂, sub_ne_zero.mpr h₁₃, sub_ne_zero.mpr h₂₃,
    sub_ne_zero.mpr h₁₂.symm, sub_ne_zero.mpr h₁₃.symm, sub_ne_zero.mpr h₂₃.symm]
  ring

private def greenLeft (c lam₁ lam₂ lam₃ ξ : ℝ) : ℝ :=
  greenCoeff₃ c lam₁ lam₂ lam₃ * Real.exp (lam₃ * ξ)

private def greenRight (c lam₁ lam₂ lam₃ ξ : ℝ) : ℝ :=
  -(greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * ξ) +
    greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * ξ))

private lemma greenKernel_eqOn_Iic (c lam₁ lam₂ lam₃ : ℝ)
    (hc : c ≠ 0) (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) :
    Set.EqOn (greenKernel c lam₁ lam₂ lam₃) (greenLeft c lam₁ lam₂ lam₃) (Set.Iic 0) := by
  intro ξ hξ
  rcases hξ.eq_or_lt with rfl | hlt
  · simp only [greenKernel_apply, lt_irrefl, ↓reduceIte, mul_zero, Real.exp_zero, mul_one,
      greenLeft]
    linarith [greenCoeff_sum_zero hc h₁₂ h₁₃ h₂₃]
  · simp [greenKernel_apply, hlt, greenLeft]

private lemma greenKernel_eqOn_Iio (c lam₁ lam₂ lam₃ : ℝ) :
    Set.EqOn (greenKernel c lam₁ lam₂ lam₃) (greenLeft c lam₁ lam₂ lam₃) (Set.Iio 0) :=
  fun ξ hξ ↦ by simp [greenKernel_apply, Set.mem_Iio.mp hξ, greenLeft]

private lemma greenKernel_eqOn_Ici (c lam₁ lam₂ lam₃ : ℝ) :
    Set.EqOn (greenKernel c lam₁ lam₂ lam₃) (greenRight c lam₁ lam₂ lam₃) (Set.Ici 0) :=
  fun ξ hξ ↦ by simp [greenKernel_apply, not_lt.mpr hξ, greenRight]

private lemma greenKernel_eqOn_Ioi (c lam₁ lam₂ lam₃ : ℝ) :
    Set.EqOn (greenKernel c lam₁ lam₂ lam₃) (greenRight c lam₁ lam₂ lam₃) (Set.Ioi 0) :=
  fun _ hξ ↦ greenKernel_eqOn_Ici c lam₁ lam₂ lam₃ hξ.le

private lemma continuous_piecewise_zero {fL fR : ℝ → ℝ}
    (hfL : Continuous fL) (hfR : Continuous fR) (h0 : fL 0 = fR 0) :
    Continuous (fun ξ : ℝ ↦ if ξ < 0 then fL ξ else fR ξ) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · exact hfL.continuousAt.congr
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦ by simp [Set.mem_Iio.mp hx])
  · refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
    · refine hfL.continuousWithinAt.congr_of_eventuallyEq
        (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_) (by simp [h0])
      rcases (Set.mem_Iic.mp hx).eq_or_lt with rfl | hxlt
      · rw [h0]; simp
      · simp [hxlt]
    · exact hfR.continuousWithinAt.congr_of_eventuallyEq
        (eventually_mem_nhdsWithin.mono fun x hx ↦ by simp [not_lt.mpr (Set.mem_Ici.mp hx)])
        (by simp)
  · exact hfR.continuousAt.congr (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt)
      fun x hx ↦ by simp [not_lt.mpr (Set.mem_Ioi.mp hx).le])

/-- Matching condition `(M1)`: `greenKernel` is continuous on `ℝ` (including at `ξ = 0`). -/
theorem greenKernel_continuous {c lam₁ lam₂ lam₃ : ℝ}
    (hc : c ≠ 0) (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) :
    Continuous (greenKernel c lam₁ lam₂ lam₃) := by
  have hcontL : Continuous (greenLeft c lam₁ lam₂ lam₃) := by unfold greenLeft; fun_prop
  have hcontR : Continuous (greenRight c lam₁ lam₂ lam₃) := by unfold greenRight; fun_prop
  refine continuous_piecewise_zero hcontL hcontR ?_
  have hsum : greenCoeff₃ c lam₁ lam₂ lam₃ =
      -(greenCoeff₁ c lam₁ lam₂ lam₃ + greenCoeff₂ c lam₁ lam₂ lam₃) :=
    eq_neg_of_add_eq_zero_right (by linear_combination greenCoeff_sum_zero hc h₁₂ h₁₃ h₂₃)
  simp only [mul_zero, Real.exp_zero, mul_one, hsum]

private lemma hasDerivAt_const_mul_exp (a r ξ : ℝ) :
    HasDerivAt (fun x ↦ a * Real.exp (r * x)) (r * a * Real.exp (r * ξ)) ξ := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    ((hasDerivAt_id ξ).const_mul r).exp.const_mul a

private lemma hasDerivAt_greenLeft (c lam₁ lam₂ lam₃ ξ : ℝ) :
    HasDerivAt (greenLeft c lam₁ lam₂ lam₃)
      (lam₃ * greenCoeff₃ c lam₁ lam₂ lam₃ * Real.exp (lam₃ * ξ)) ξ :=
  hasDerivAt_const_mul_exp _ lam₃ ξ

private lemma hasDerivAt_greenRight (c lam₁ lam₂ lam₃ ξ : ℝ) :
    HasDerivAt (greenRight c lam₁ lam₂ lam₃)
      (-(lam₁ * greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * ξ) +
        lam₂ * greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * ξ))) ξ :=
  ((hasDerivAt_const_mul_exp _ lam₁ ξ).add (hasDerivAt_const_mul_exp _ lam₂ ξ)).neg

/-- Matching condition `(M2)`: `greenKernel` is everywhere differentiable on `ℝ`. -/
theorem greenKernel_differentiable {c lam₁ lam₂ lam₃ : ℝ}
    (hc : c ≠ 0) (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) :
    Differentiable ℝ (greenKernel c lam₁ lam₂ lam₃) := by
  intro ξ
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · exact ((hasDerivAt_greenLeft c lam₁ lam₂ lam₃ ξ).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt)
        (fun _ hx ↦ greenKernel_eqOn_Iio c lam₁ lam₂ lam₃ hx))).differentiableAt
  · have hL : HasDerivWithinAt (greenKernel c lam₁ lam₂ lam₃)
        (lam₃ * greenCoeff₃ c lam₁ lam₂ lam₃) (Set.Iic 0) 0 := by
      have h0 : HasDerivWithinAt (greenLeft c lam₁ lam₂ lam₃)
          (lam₃ * greenCoeff₃ c lam₁ lam₂ lam₃) (Set.Iic 0) 0 := by
        simpa using (hasDerivAt_greenLeft c lam₁ lam₂ lam₃ 0).hasDerivWithinAt
      exact h0.congr (greenKernel_eqOn_Iic c lam₁ lam₂ lam₃ hc h₁₂ h₁₃ h₂₃)
        (greenKernel_eqOn_Iic c lam₁ lam₂ lam₃ hc h₁₂ h₁₃ h₂₃ le_rfl)
    have hR : HasDerivWithinAt (greenKernel c lam₁ lam₂ lam₃)
        (lam₃ * greenCoeff₃ c lam₁ lam₂ lam₃) (Set.Ici 0) 0 := by
      have hval : -(lam₁ * greenCoeff₁ c lam₁ lam₂ lam₃ + lam₂ * greenCoeff₂ c lam₁ lam₂ lam₃) =
          lam₃ * greenCoeff₃ c lam₁ lam₂ lam₃ := by
        linarith [greenCoeff_mul_sum_zero hc h₁₂ h₁₃ h₂₃]
      have h0 : HasDerivWithinAt (greenRight c lam₁ lam₂ lam₃)
          (-(lam₁ * greenCoeff₁ c lam₁ lam₂ lam₃ + lam₂ * greenCoeff₂ c lam₁ lam₂ lam₃))
          (Set.Ici 0) 0 := by
        simpa using (hasDerivAt_greenRight c lam₁ lam₂ lam₃ 0).hasDerivWithinAt
      rw [hval] at h0
      exact h0.congr (greenKernel_eqOn_Ici c lam₁ lam₂ lam₃)
        (greenKernel_eqOn_Ici c lam₁ lam₂ lam₃ le_rfl)
    have hunion := hL.union hR
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion.differentiableAt
  · exact ((hasDerivAt_greenRight c lam₁ lam₂ lam₃ ξ).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt)
        (fun _ hx ↦ greenKernel_eqOn_Ioi c lam₁ lam₂ lam₃ hx))).differentiableAt

private lemma deriv_greenKernel_eq {c lam₁ lam₂ lam₃ : ℝ}
    (hc : c ≠ 0) (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) (ξ : ℝ) :
    deriv (greenKernel c lam₁ lam₂ lam₃) ξ =
      if ξ < 0 then lam₃ * greenCoeff₃ c lam₁ lam₂ lam₃ * Real.exp (lam₃ * ξ)
      else -(lam₁ * greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * ξ) +
        lam₂ * greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * ξ)) := by
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    exact ((hasDerivAt_greenLeft c lam₁ lam₂ lam₃ ξ).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt)
        (fun _ hx ↦ greenKernel_eqOn_Iio c lam₁ lam₂ lam₃ hx))).deriv
  · simp only [lt_irrefl, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
    have h0 : HasDerivWithinAt (greenRight c lam₁ lam₂ lam₃)
        (-(lam₁ * greenCoeff₁ c lam₁ lam₂ lam₃ + lam₂ * greenCoeff₂ c lam₁ lam₂ lam₃))
        (Set.Ici 0) 0 := by
      simpa using (hasDerivAt_greenRight c lam₁ lam₂ lam₃ 0).hasDerivWithinAt
    have hR := h0.congr (greenKernel_eqOn_Ici c lam₁ lam₂ lam₃)
      (greenKernel_eqOn_Ici c lam₁ lam₂ lam₃ le_rfl)
    exact hR.derivWithin (uniqueDiffWithinAt_Ici 0) ▸
      ((greenKernel_differentiable hc h₁₂ h₁₃ h₂₃ 0).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ici 0)).symm
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    exact ((hasDerivAt_greenRight c lam₁ lam₂ lam₃ ξ).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt)
        (fun _ hx ↦ greenKernel_eqOn_Ioi c lam₁ lam₂ lam₃ hx))).deriv

/-- Matching condition `(M2)`: the first derivative `deriv (greenKernel c lam₁ lam₂ lam₃)` is
continuous on `ℝ`. -/
theorem greenKernel_deriv_continuous {c lam₁ lam₂ lam₃ : ℝ}
    (hc : c ≠ 0) (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) :
    Continuous (deriv (greenKernel c lam₁ lam₂ lam₃)) := by
  rw [funext (deriv_greenKernel_eq hc h₁₂ h₁₃ h₂₃)]
  refine continuous_piecewise_zero (by fun_prop) (by fun_prop) ?_
  simp only [mul_zero, Real.exp_zero, mul_one]
  linarith [greenCoeff_mul_sum_zero hc h₁₂ h₁₃ h₂₃]

private lemma iteratedDeriv_const_mul_exp (a r : ℝ) (k : ℕ) (ξ : ℝ) :
    iteratedDeriv k (fun x ↦ a * Real.exp (r * x)) ξ = r ^ k * a * Real.exp (r * ξ) := by
  induction k generalizing ξ with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using
      (hasDerivAt_const_mul_exp (r ^ k * a) r ξ).deriv

private lemma iteratedDeriv_greenKernel_of_neg {c lam₁ lam₂ lam₃ : ℝ} (k : ℕ) {ξ : ℝ}
    (hξ : ξ < 0) :
    iteratedDeriv k (greenKernel c lam₁ lam₂ lam₃) ξ =
      lam₃ ^ k * greenCoeff₃ c lam₁ lam₂ lam₃ * Real.exp (lam₃ * ξ) := by
  rw [← iteratedDeriv_const_mul_exp (greenCoeff₃ c lam₁ lam₂ lam₃) lam₃ k ξ]
  exact Filter.EventuallyEq.iteratedDeriv_eq k
    (Filter.eventuallyEq_of_mem (Iio_mem_nhds hξ)
      (fun _ hx ↦ greenKernel_eqOn_Iio c lam₁ lam₂ lam₃ hx))

private lemma iteratedDeriv_greenKernel_of_pos {c lam₁ lam₂ lam₃ : ℝ} (k : ℕ) {ξ : ℝ}
    (hξ : 0 < ξ) :
    iteratedDeriv k (greenKernel c lam₁ lam₂ lam₃) ξ =
      -(lam₁ ^ k * greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * ξ) +
        lam₂ ^ k * greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * ξ)) := by
  have heq : Filter.EventuallyEq (nhds ξ) (greenKernel c lam₁ lam₂ lam₃)
      (greenRight c lam₁ lam₂ lam₃) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hξ)
      (fun _ hx ↦ greenKernel_eqOn_Ioi c lam₁ lam₂ lam₃ hx)
  rw [heq.iteratedDeriv_eq k]
  have h1 : ContDiff ℝ k (fun x ↦ greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * x)) := by
    fun_prop
  have h2 : ContDiff ℝ k (fun x ↦ greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * x)) := by
    fun_prop
  rw [show greenRight c lam₁ lam₂ lam₃ =
      -((fun x ↦ greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * x)) +
        (fun x ↦ greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * x))) from rfl,
    iteratedDeriv_neg, iteratedDeriv_add h1.contDiffAt h2.contDiffAt,
    iteratedDeriv_const_mul_exp, iteratedDeriv_const_mul_exp]

/-- Matching condition `(M3)`: the second derivative of `greenKernel` has jump `1 / c` at `0`:
`lim_{ξ → 0⁺} G''(ξ) - lim_{ξ → 0⁻} G''(ξ) = 1 / c`. -/
theorem greenKernel_secondDeriv_jump {c lam₁ lam₂ lam₃ : ℝ}
    (hc : c ≠ 0) (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) :
    ∃ lPlus lMinus : ℝ,
      Filter.Tendsto (iteratedDeriv 2 (greenKernel c lam₁ lam₂ lam₃))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds lPlus) ∧
      Filter.Tendsto (iteratedDeriv 2 (greenKernel c lam₁ lam₂ lam₃))
        (nhdsWithin 0 (Set.Iio 0)) (nhds lMinus) ∧
      lPlus - lMinus = 1 / c := by
  refine ⟨-(lam₁ ^ 2 * greenCoeff₁ c lam₁ lam₂ lam₃ + lam₂ ^ 2 * greenCoeff₂ c lam₁ lam₂ lam₃),
    lam₃ ^ 2 * greenCoeff₃ c lam₁ lam₂ lam₃, ?_, ?_, ?_⟩
  · have htend := (by fun_prop : Continuous fun ξ : ℝ ↦
        -(lam₁ ^ 2 * greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * ξ) +
          lam₂ ^ 2 * greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * ξ))).continuousWithinAt
      (s := Set.Ioi 0) (x := 0)
    simp only [ContinuousWithinAt, mul_zero, Real.exp_zero, mul_one] at htend
    exact Filter.Tendsto.congr' (eventually_mem_nhdsWithin.mono fun ξ hξ ↦
      (iteratedDeriv_greenKernel_of_pos 2 hξ).symm) htend
  · have htend := (by fun_prop : Continuous fun ξ : ℝ ↦
        lam₃ ^ 2 * greenCoeff₃ c lam₁ lam₂ lam₃ * Real.exp (lam₃ * ξ)).continuousWithinAt
      (s := Set.Iio 0) (x := 0)
    simp only [ContinuousWithinAt, mul_zero, Real.exp_zero, mul_one] at htend
    exact Filter.Tendsto.congr' (eventually_mem_nhdsWithin.mono fun ξ hξ ↦
      (iteratedDeriv_greenKernel_of_neg 2 hξ).symm) htend
  · linarith [greenCoeff_sq_sum hc h₁₂ h₁₃ h₂₃]

private lemma greenCoeff_signs {c lam₁ lam₂ lam₃ : ℝ}
    (hc : 0 < c) (h₁₂ : lam₁ < lam₂) (h₂₃ : lam₂ < lam₃) :
    greenCoeff₁ c lam₁ lam₂ lam₃ < 0 ∧
    0 < greenCoeff₂ c lam₁ lam₂ lam₃ ∧
    greenCoeff₃ c lam₁ lam₂ lam₃ < 0 := by
  have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  simp only [greenCoeff₁_apply, greenCoeff₂_apply, greenCoeff₃_apply]
  refine ⟨div_neg_of_neg_of_pos (by norm_num)
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hc (sub_neg.mpr h₁₂)) (sub_neg.mpr h₁₃)),
    div_pos_of_neg_of_neg (by norm_num)
      (mul_neg_of_pos_of_neg (mul_pos hc (sub_pos.mpr h₁₂)) (sub_neg.mpr h₂₃)),
    div_neg_of_neg_of_pos (by norm_num)
      (mul_pos (mul_pos hc (sub_pos.mpr h₁₃)) (sub_pos.mpr h₂₃))⟩

/-- Lemma 3.6 (strict negativity): when `c > 0` and `λ₁ < λ₂ < 0 < λ₃`,
`greenKernel c lam₁ lam₂ lam₃ ξ < 0` for all `ξ ∈ ℝ`. -/
theorem greenKernel_neg {c lam₁ lam₂ lam₃ : ℝ}
    (hc : 0 < c) (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) :
    ∀ ξ : ℝ, greenKernel c lam₁ lam₂ lam₃ ξ < 0 := by
  have h₂₃ : lam₂ < lam₃ := h₂₀.trans h₀₃
  have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  obtain ⟨hA₁, _, hA₃⟩ := greenCoeff_signs hc h₁₂ h₂₃
  have hsum : greenCoeff₁ c lam₁ lam₂ lam₃ + greenCoeff₂ c lam₁ lam₂ lam₃ =
      -greenCoeff₃ c lam₁ lam₂ lam₃ := by
    linarith [greenCoeff_sum_zero hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne]
  intro ξ
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · simp only [greenKernel_apply, hlt, ↓reduceIte]
    exact mul_neg_of_neg_of_pos hA₃ (Real.exp_pos _)
  · simp only [greenKernel_apply, lt_irrefl, ↓reduceIte, mul_zero, Real.exp_zero, mul_one,
      hsum, neg_neg]
    exact hA₃
  · simp only [greenKernel_apply, not_lt.mpr hgt.le, ↓reduceIte]
    have hT : 0 < greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp ((lam₁ - lam₂) * ξ) +
        greenCoeff₂ c lam₁ lam₂ lam₃ := by
      have h1 := lt_mul_of_lt_one_right hA₁
        (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr h₁₂) hgt))
      linarith
    have hid : greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * ξ) +
        greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * ξ) =
        Real.exp (lam₂ * ξ) *
          (greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp ((lam₁ - lam₂) * ξ) +
            greenCoeff₂ c lam₁ lam₂ lam₃) := by
      rw [mul_add, ← mul_assoc, mul_comm (Real.exp (lam₂ * ξ)) (greenCoeff₁ c lam₁ lam₂ lam₃),
        mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hid]
    exact neg_neg_of_pos (mul_pos (Real.exp_pos _) hT)

/-- Lemma 3.6 (exponential decay of `G` and its derivatives up to order `2`):
there exists `γ > 0` such that for `k ≤ 2`, `|G^(k)(ξ)| ≤ C_k e^{-γ |ξ|}` for all `ξ ≠ 0`. -/
theorem greenKernel_exp_decay {c lam₁ lam₂ lam₃ : ℝ}
    (_hc : 0 < c) (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) :
    ∃ γ > 0, ∀ k ≤ 2, ∃ Ck > 0, ∀ ξ ≠ 0,
      |iteratedDeriv k (greenKernel c lam₁ lam₂ lam₃) ξ| ≤ Ck * Real.exp (-γ * |ξ|) := by
  let γ : ℝ := min (-lam₂) lam₃
  have hγ : 0 < γ := lt_min (neg_pos.mpr h₂₀) h₀₃
  refine ⟨γ, hγ, fun k _ ↦ ?_⟩
  let A₁ := greenCoeff₁ c lam₁ lam₂ lam₃
  let A₂ := greenCoeff₂ c lam₁ lam₂ lam₃
  let A₃ := greenCoeff₃ c lam₁ lam₂ lam₃
  let Ck : ℝ := |A₁| * |lam₁| ^ k + |A₂| * |lam₂| ^ k + |A₃| * |lam₃| ^ k + 1
  have hCk : 0 < Ck := by positivity
  refine ⟨Ck, hCk, fun ξ hξ ↦ ?_⟩
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · rw [iteratedDeriv_greenKernel_of_neg k hneg, abs_mul, abs_mul, abs_pow,
      Real.abs_exp, abs_of_neg hneg]
    have hexp : Real.exp (lam₃ * ξ) ≤ Real.exp (-γ * -ξ) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right (-lam₂) lam₃])
    have hcoeff : |lam₃| ^ k * |A₃| ≤ Ck := by
      dsimp [Ck]
      nlinarith [mul_nonneg (abs_nonneg A₁) (pow_nonneg (abs_nonneg lam₁) k),
        mul_nonneg (abs_nonneg A₂) (pow_nonneg (abs_nonneg lam₂) k)]
    exact (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hexp hCk.le)
  · rw [iteratedDeriv_greenKernel_of_pos k hpos, abs_neg, abs_of_pos hpos]
    have hexp1 : Real.exp (lam₁ * ξ) ≤ Real.exp (-γ * ξ) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left (-lam₂) lam₃])
    have hexp2 : Real.exp (lam₂ * ξ) ≤ Real.exp (-γ * ξ) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left (-lam₂) lam₃])
    have htri : |lam₁ ^ k * A₁ * Real.exp (lam₁ * ξ) + lam₂ ^ k * A₂ * Real.exp (lam₂ * ξ)| ≤
        (|A₁| * |lam₁| ^ k + |A₂| * |lam₂| ^ k) * Real.exp (-γ * ξ) := by
      calc |lam₁ ^ k * A₁ * Real.exp (lam₁ * ξ) + lam₂ ^ k * A₂ * Real.exp (lam₂ * ξ)|
          ≤ |lam₁ ^ k * A₁ * Real.exp (lam₁ * ξ)| + |lam₂ ^ k * A₂ * Real.exp (lam₂ * ξ)| :=
            abs_add_le _ _
        _ = |A₁| * |lam₁| ^ k * Real.exp (lam₁ * ξ) + |A₂| * |lam₂| ^ k * Real.exp (lam₂ * ξ) := by
            simp only [abs_mul, abs_pow, Real.abs_exp]; ring
        _ ≤ |A₁| * |lam₁| ^ k * Real.exp (-γ * ξ) + |A₂| * |lam₂| ^ k * Real.exp (-γ * ξ) :=
            add_le_add (mul_le_mul_of_nonneg_left hexp1 (by positivity))
              (mul_le_mul_of_nonneg_left hexp2 (by positivity))
        _ = (|A₁| * |lam₁| ^ k + |A₂| * |lam₂| ^ k) * Real.exp (-γ * ξ) := by ring
    have hcoeff : |A₁| * |lam₁| ^ k + |A₂| * |lam₂| ^ k ≤ Ck := by
      dsimp [Ck]; linarith [mul_nonneg (abs_nonneg A₃) (pow_nonneg (abs_nonneg lam₃) k)]
    exact htri.trans (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)

/-- Factorization of `charPoly c D β` over three distinct real roots. -/
lemma charPoly_eq_of_three_roots {c D β lam₁ lam₂ lam₃ : ℝ}
    (h₁₂ : lam₁ < lam₂) (h₂₃ : lam₂ < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) :
    (∀ lam : ℂ, charPoly c D β lam = (c : ℂ) * (lam - lam₁) * (lam - lam₂) * (lam - lam₃)) ∧
    β = c * lam₁ * lam₂ * lam₃ := by
  have hR₁ : charPolyReal c D β lam₁ = 0 :=
    Complex.ofReal_injective (by rw [← charPoly_ofReal, hr₁, Complex.ofReal_zero])
  have hR₂ : charPolyReal c D β lam₂ = 0 :=
    Complex.ofReal_injective (by rw [← charPoly_ofReal, hr₂, Complex.ofReal_zero])
  have hR₃ : charPolyReal c D β lam₃ = 0 :=
    Complex.ofReal_injective (by rw [← charPoly_ofReal, hr₃, Complex.ofReal_zero])
  simp only [charPolyReal_apply] at hR₁ hR₂ hR₃
  let a₂ : ℝ := D + c * (lam₁ + lam₂ + lam₃)
  let a₁ : ℝ := -c - c * (lam₁ * lam₂ + lam₁ * lam₃ + lam₂ * lam₃)
  let a₀ : ℝ := -β + c * lam₁ * lam₂ * lam₃
  have hQ₁ : a₂ * lam₁ ^ 2 + a₁ * lam₁ + a₀ = 0 := by dsimp [a₂, a₁, a₀]; linear_combination hR₁
  have hQ₂ : a₂ * lam₂ ^ 2 + a₁ * lam₂ + a₀ = 0 := by dsimp [a₂, a₁, a₀]; linear_combination hR₂
  have hQ₃ : a₂ * lam₃ ^ 2 + a₁ * lam₃ + a₀ = 0 := by dsimp [a₂, a₁, a₀]; linear_combination hR₃
  have hlin₁₂ : a₂ * (lam₁ + lam₂) + a₁ = 0 :=
    (mul_eq_zero.mp (by linear_combination hQ₁ - hQ₂ :
      (lam₁ - lam₂) * (a₂ * (lam₁ + lam₂) + a₁) = 0)).resolve_left (sub_ne_zero.mpr h₁₂.ne)
  have hlin₁₃ : a₂ * (lam₁ + lam₃) + a₁ = 0 :=
    (mul_eq_zero.mp (by linear_combination hQ₁ - hQ₃ :
      (lam₁ - lam₃) * (a₂ * (lam₁ + lam₃) + a₁) = 0)).resolve_left
      (sub_ne_zero.mpr (h₁₂.trans h₂₃).ne)
  have ha₂ : a₂ = 0 :=
    (mul_eq_zero.mp (by linear_combination hlin₁₂ - hlin₁₃ :
      a₂ * (lam₂ - lam₃) = 0)).resolve_right (sub_ne_zero.mpr h₂₃.ne)
  have ha₁ : a₁ = 0 := by linear_combination hlin₁₂ - (lam₁ + lam₂) * ha₂
  have ha₀ : a₀ = 0 := by linear_combination hQ₁ - lam₁ ^ 2 * ha₂ - lam₁ * ha₁
  refine ⟨fun lam ↦ ?_, by dsimp [a₀] at ha₀; linarith⟩
  have hD' : (D : ℂ) = -(c : ℂ) * ((lam₁ : ℂ) + (lam₂ : ℂ) + (lam₃ : ℂ)) := by
    exact_mod_cast (by dsimp [a₂] at ha₂; linarith : D = -c * (lam₁ + lam₂ + lam₃))
  have hc' : (c : ℂ) = -(c : ℂ) * ((lam₁ : ℂ) * (lam₂ : ℂ) +
      (lam₁ : ℂ) * (lam₃ : ℂ) + (lam₂ : ℂ) * (lam₃ : ℂ)) := by
    exact_mod_cast (by dsimp [a₁] at ha₁; linarith :
      c = -c * (lam₁ * lam₂ + lam₁ * lam₃ + lam₂ * lam₃))
  have hβ' : (β : ℂ) = (c : ℂ) * (lam₁ : ℂ) * (lam₂ : ℂ) * (lam₃ : ℂ) := by
    exact_mod_cast (by dsimp [a₀] at ha₀; linarith : β = c * lam₁ * lam₂ * lam₃)
  simp only [charPoly_apply]
  rw [hD', hβ']
  nth_rw 3 [hc']
  ring

private lemma integral_exp_mul_Iic {a : ℝ} (ha : 0 < a) :
    ∫ ξ : ℝ in Set.Iic 0, Real.exp (a * ξ) = 1 / a := by
  have hmeas := Measure.measurePreserving_neg (volume : Measure ℝ)
  have heq : ∫ ξ : ℝ in Set.Iic 0, Real.exp (a * ξ) =
      ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) := by
    rw [integral_Iic_eq_integral_Iio,
      ← hmeas.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
        (fun ξ ↦ Real.exp (a * ξ)) (Set.Iio 0),
      show (fun x : ℝ ↦ -x) ⁻¹' Set.Iio 0 = Set.Ioi 0 by ext x; simp]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring_nf
  rw [heq, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- Total integral of the Green kernel: `∫_{-∞}^∞ G(ξ) dξ = -1 / β` when `λ₁ < λ₂ < 0 < λ₃`
are roots of `Δ(λ)`. -/
theorem integral_greenKernel {c D β lam₁ lam₂ lam₃ : ℝ}
    (hc : 0 < c) (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) :
    ∫ ξ : ℝ, greenKernel c lam₁ lam₂ lam₃ ξ = -1 / β := by
  have h₂₃ : lam₂ < lam₃ := h₂₀.trans h₀₃
  have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  have hβ_eq : β = c * lam₁ * lam₂ * lam₃ :=
    (charPoly_eq_of_three_roots h₁₂ h₂₃ hr₁ hr₂ hr₃).2
  let A₁ := greenCoeff₁ c lam₁ lam₂ lam₃
  let A₂ := greenCoeff₂ c lam₁ lam₂ lam₃
  let A₃ := greenCoeff₃ c lam₁ lam₂ lam₃
  have hint_left : IntegrableOn (greenKernel c lam₁ lam₂ lam₃) (Set.Iic 0) := by
    refine IntegrableOn.congr_fun ?_
      (fun ξ hξ ↦ (greenKernel_eqOn_Iic c lam₁ lam₂ lam₃ hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne hξ).symm)
      measurableSet_Iic
    have hmeas := Measure.measurePreserving_neg (volume : Measure ℝ)
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    refine (hmeas.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (s := Set.Iio 0) (f := fun ξ ↦ A₃ * Real.exp (lam₃ * ξ))).1 ?_
    rw [show (fun x : ℝ ↦ -x) ⁻¹' Set.Iio 0 = Set.Ioi 0 by ext x; simp]
    have himp : IntegrableOn (fun x : ℝ ↦ A₃ * Real.exp (-lam₃ * x)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos h₀₃) 0).const_mul A₃
    exact himp.congr_fun (fun x _ ↦ by dsimp [Function.comp_def]; ring_nf) measurableSet_Ioi
  have hint_right : IntegrableOn (greenKernel c lam₁ lam₂ lam₃) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      (((integrableOn_exp_mul_Ioi (h₁₂.trans h₂₀) 0).const_mul A₁).add
        ((integrableOn_exp_mul_Ioi h₂₀ 0).const_mul A₂)).neg
      (fun ξ hξ ↦ (greenKernel_eqOn_Ioi c lam₁ lam₂ lam₃ hξ).symm) measurableSet_Ioi
  have hsplit : ∫ ξ : ℝ, greenKernel c lam₁ lam₂ lam₃ ξ =
      (∫ ξ : ℝ in Set.Iic 0, greenKernel c lam₁ lam₂ lam₃ ξ) +
      ∫ ξ : ℝ in Set.Ioi 0, greenKernel c lam₁ lam₂ lam₃ ξ := by
    rw [← setIntegral_union (@Iic_disjoint_Ioi ℝ _ 0 0 le_rfl) measurableSet_Ioi
      hint_left hint_right, Set.Iic_union_Ioi, setIntegral_univ]
  have hIic : ∫ ξ : ℝ in Set.Iic 0, greenKernel c lam₁ lam₂ lam₃ ξ = A₃ / lam₃ := by
    rw [setIntegral_congr_fun measurableSet_Iic
      (fun ξ hξ ↦ greenKernel_eqOn_Iic c lam₁ lam₂ lam₃ hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne hξ)]
    simp only [greenLeft, integral_const_mul, integral_exp_mul_Iic h₀₃]
    ring
  have hIoi : ∫ ξ : ℝ in Set.Ioi 0, greenKernel c lam₁ lam₂ lam₃ ξ = A₁ / lam₁ + A₂ / lam₂ := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (fun ξ hξ ↦ greenKernel_eqOn_Ioi c lam₁ lam₂ lam₃ hξ)]
    simp only [greenRight]
    rw [integral_neg, integral_add ((integrableOn_exp_mul_Ioi (h₁₂.trans h₂₀) 0).const_mul A₁)
      ((integrableOn_exp_mul_Ioi h₂₀ 0).const_mul A₂), integral_const_mul, integral_const_mul,
      integral_exp_mul_Ioi (h₁₂.trans h₂₀) 0, integral_exp_mul_Ioi h₂₀ 0]
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [hsplit, hIic, hIoi, hβ_eq]
  linarith [greenCoeff_div_sum hc.ne' (h₁₂.trans h₂₀).ne h₂₀.ne h₀₃.ne' h₁₂.ne h₁₃.ne h₂₃.ne]

end GreensFunction

end Papers.arxiv_2510_22349

end
