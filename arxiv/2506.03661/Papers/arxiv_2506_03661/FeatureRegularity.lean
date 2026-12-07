module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloi Tanguy, "Explicit Universal and
   Approximate-Universal Kernels on Compact Metric Spaces", arXiv:2506.03661,
   https://arxiv.org/abs/2506.03661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03661.KernelFoundations

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Approximate Universal Kernels, Shared-Feature Pullbacks, and Feature Regularity

This module formalizes approximate universal continuous kernels on compact metric spaces, the
shared-feature pullback diagram for composed kernels, and the Hölder and Lipschitz regularity
bounds for the canonical feature maps of Taylor and radial kernels under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_03661.IsApproxUniversalContinuousKernel`,
  `Papers.arxiv_2506_03661.IsTolApproxUniversalContinuousKernel`,
  `Papers.arxiv_2506_03661.IsTolApproxUniversalContinuousKernel.toApproxUniversal`:
  approximate universal continuous kernels with fixed and tolerance-dependent error functions.
* `Papers.arxiv_2506_03661.pullbackFeatureMap`,
  `Papers.arxiv_2506_03661.pullbackFeatureToMap`,
  `Papers.arxiv_2506_03661.pullbackFeatureToMap_surjective`,
  `Papers.arxiv_2506_03661.norm_eq_sInf_pullbackFeatureToMap`,
  `Papers.arxiv_2506_03661.rkhsToContinuousMap_pullbackFeatureToMap_apply`,
  `Papers.arxiv_2506_03661.norm_rkhsToContinuousMap_pullbackFeatureToMap_sub_le_of_forall`,
  `Papers.arxiv_2506_03661.norm_rkhsToContinuousMap_pullbackFeatureToMap_sub_le`:
  shared-feature pullback maps and perturbation bounds in `C(X, ℝ)`.
* `Papers.arxiv_2506_03661.taylorDerivBound`,
  `Papers.arxiv_2506_03661.taylorDerivBound_nonneg`,
  `Papers.arxiv_2506_03661.norm_kolmogorovFeature_taylorKernel_sub_le`,
  `Papers.arxiv_2506_03661.not_taylorDerivBound_bddAbove_of_summable_only`:
  `1/2`-Hölder continuity of the canonical feature map for Taylor kernels under the sharp
  `C¹` boundary derivative summability condition, plus a counterexample showing that convergence
  of `∑' n, a n * (4 * D²) ^ n` alone does not make `|K'|` bounded on `(-4 * D², 4 * D²)` or
  `[-4 * D², 4 * D²]`.
* `Papers.arxiv_2506_03661.radialDerivBound`,
  `Papers.arxiv_2506_03661.radialDerivBound_nonneg`,
  `Papers.arxiv_2506_03661.radialDerivBound_eq_integral`,
  `Papers.arxiv_2506_03661.norm_kolmogorovFeature_radialKernel_sub_le`,
  `Papers.arxiv_2506_03661.not_lipschitz_radialKernel_of_infinite_firstMoment`:
  Lipschitz continuity of the canonical feature map for radial kernels under finite first moment,
  plus a counterexample showing that finite first moment is necessary.

## Source correspondence

* `sections/approx_univ_kernels.tex` (`def:approximate_universal_kernel`, lines 18–24):
  `IsApproxUniversalContinuousKernel`, `IsTolApproxUniversalContinuousKernel`,
  `IsTolApproxUniversalContinuousKernel.toApproxUniversal`.
* `sections/approx_univ_kernels.tex` (`eqn:def_k_W`, `eqn:def_hat_k`, `eqn:k_k_hat_features`,
  `eqn:H_W_H`, `eqn:H_W_H_hat`, `eqn:feature_to_map`, lines 218–272):
  `pullbackFeatureMap`, `inner_pullbackFeatureMap_eq`, `pullbackFeatureToMap`,
  `pullbackFeatureToMap_surjective`, `norm_pullbackFeatureToMap_le`,
  `norm_eq_sInf_pullbackFeatureToMap`, `rkhsToContinuousMap_pullbackFeatureToMap_apply`,
  `norm_rkhsToContinuousMap_pullbackFeatureToMap_sub_le`.
* `sections/approx_univ_kernels.tex` (`lemma:Phi_W_Holder`, lines 356–411):
  `taylorDerivBound`, `norm_kolmogorovFeature_taylorKernel_sub_le`,
  `radialDerivBound`, `norm_kolmogorovFeature_radialKernel_sub_le`.

## Formalization Notes

* In Lemma 13 (`lemma:Phi_W_Holder`, `sections/approx_univ_kernels.tex`, lines 364–379),
  `C_{K'} = max_{t ∈ [-4 D_X², 4 D_X²]} |K'(t)|` is assumed finite for Taylor kernels, which
  requires `∑' n, n * a n * (4 * D_X²) ^ (n - 1)` to converge (`summable` of the boundary
  derivative series); convergence of `∑' n, a n * (4 * D_X²) ^ n` alone can fail to make `K'`
  bounded on `(-4 D_X², 4 D_X²)` and `[-4 D_X², 4 D_X²]`
  (`not_taylorDerivBound_bddAbove_of_summable_only`).
* Likewise, for radial kernels in Lemma 13, `C_{K'} = max_{t ∈ [0, 4 D_X²]} |K'(t)| = ∫ s dμ(s)`
  is finite if and only if `μ` has finite first moment `Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ`
  (`not_lipschitz_radialKernel_of_infinite_firstMoment`).
-/

public section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped InnerProductSpace Topology NNReal ENNReal

namespace Papers.arxiv_2506_03661

/-! ### 1. Approximate universal continuous kernels -/

/-- A kernel `k : X → X → ℝ` on a compact metric space `X` is an *approximate universal
continuous kernel* with error function `ρ : C(X, ℝ) → ℝ` if it is positive semidefinite, jointly
continuous, and for every `ε > 0` and `f ∈ C(X, ℝ)` there exists `h` in its canonical RKHS
satisfying `‖f - rkhsToContinuousMap hk hkc h‖ ≤ ε + ρ f`. -/
def IsApproxUniversalContinuousKernel {X : Type*} [MetricSpace X] [CompactSpace X]
    (k : X → X → ℝ) (ρ : C(X, ℝ) → ℝ) : Prop :=
  ∃ (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)),
    ∀ ε : ℝ, 0 < ε → ∀ f : C(X, ℝ),
      ∃ h : hk.KolmogorovSpace, ‖f - rkhsToContinuousMap hk hkc h‖ ≤ ε + ρ f

/-- Unfolding characterization of `IsApproxUniversalContinuousKernel`. -/
theorem isApproxUniversalContinuousKernel_def {X : Type*} [MetricSpace X] [CompactSpace X]
    (k : X → X → ℝ) (ρ : C(X, ℝ) → ℝ) :
    IsApproxUniversalContinuousKernel k ρ ↔
      ∃ (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)),
        ∀ ε : ℝ, 0 < ε → ∀ f : C(X, ℝ),
          ∃ h : hk.KolmogorovSpace, ‖f - rkhsToContinuousMap hk hkc h‖ ≤ ε + ρ f := by
  rw [IsApproxUniversalContinuousKernel]

/-- Positive semidefiniteness projection of `IsApproxUniversalContinuousKernel`. -/
theorem IsApproxUniversalContinuousKernel.posSemidef {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} {ρ : C(X, ℝ) → ℝ} (hk : IsApproxUniversalContinuousKernel k ρ) :
    Matrix.PosSemidef k :=
  hk.1

/-- Joint continuity projection of `IsApproxUniversalContinuousKernel`. -/
theorem IsApproxUniversalContinuousKernel.continuous {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} {ρ : C(X, ℝ) → ℝ} (hk : IsApproxUniversalContinuousKernel k ρ) :
    Continuous (uncurry k) :=
  hk.2.1

/-- Monotonicity of `IsApproxUniversalContinuousKernel` with respect to the error bound `ρ`. -/
theorem IsApproxUniversalContinuousKernel.mono {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} {ρ₁ ρ₂ : C(X, ℝ) → ℝ}
    (hk : IsApproxUniversalContinuousKernel k ρ₁) (hρ : ∀ f : C(X, ℝ), ρ₁ f ≤ ρ₂ f) :
    IsApproxUniversalContinuousKernel k ρ₂ := by
  obtain ⟨hk_psd, hkc, happrox⟩ := hk
  refine ⟨hk_psd, hkc, fun ε hε f ↦ ?_⟩
  obtain ⟨h, hh⟩ := happrox ε hε f
  exact ⟨h, hh.trans (add_le_add_right (hρ f) ε)⟩

/-- A continuous kernel on a compact metric space is `0`-approximately universal if and only if
it is a universal continuous kernel. -/
theorem isApproxUniversalContinuousKernel_zero_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    (k : X → X → ℝ) :
    IsApproxUniversalContinuousKernel k (fun _ ↦ 0) ↔ IsUniversalContinuousKernel k := by
  constructor
  · rintro ⟨hk, hkc, happrox⟩
    rw [isUniversalContinuousKernel_iff_forall_approx hk hkc]
    intro ε hε f
    simpa only [add_zero] using happrox ε hε f
  · intro hk
    refine ⟨hk.posSemidef, hk.continuous, fun ε hε f ↦ ?_⟩
    simpa only [add_zero] using
      (isUniversalContinuousKernel_iff_forall_approx hk.posSemidef hk.continuous).mp hk ε hε f

/-- Tolerance-indexed variant of approximate universal continuous kernels, where the error term
`ρ ε f` is allowed to depend on the approximation tolerance `ε > 0`. -/
def IsTolApproxUniversalContinuousKernel {X : Type*} [MetricSpace X] [CompactSpace X]
    (k : X → X → ℝ) (ρ : ℝ → C(X, ℝ) → ℝ) : Prop :=
  ∃ (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)),
    ∀ ε : ℝ, 0 < ε → ∀ f : C(X, ℝ),
      ∃ h : hk.KolmogorovSpace, ‖f - rkhsToContinuousMap hk hkc h‖ ≤ ε + ρ ε f

/-- Unfolding characterization of `IsTolApproxUniversalContinuousKernel`. -/
theorem isTolApproxUniversalContinuousKernel_def {X : Type*} [MetricSpace X] [CompactSpace X]
    (k : X → X → ℝ) (ρ : ℝ → C(X, ℝ) → ℝ) :
    IsTolApproxUniversalContinuousKernel k ρ ↔
      ∃ (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)),
        ∀ ε : ℝ, 0 < ε → ∀ f : C(X, ℝ),
          ∃ h : hk.KolmogorovSpace, ‖f - rkhsToContinuousMap hk hkc h‖ ≤ ε + ρ ε f := by
  rw [IsTolApproxUniversalContinuousKernel]

/-- Positive semidefiniteness projection of `IsTolApproxUniversalContinuousKernel`. -/
theorem IsTolApproxUniversalContinuousKernel.posSemidef
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} {ρ : ℝ → C(X, ℝ) → ℝ} (hk : IsTolApproxUniversalContinuousKernel k ρ) :
    Matrix.PosSemidef k :=
  hk.1

/-- Joint continuity projection of `IsTolApproxUniversalContinuousKernel`. -/
theorem IsTolApproxUniversalContinuousKernel.continuous
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} {ρ : ℝ → C(X, ℝ) → ℝ} (hk : IsTolApproxUniversalContinuousKernel k ρ) :
    Continuous (uncurry k) :=
  hk.2.1

/-- If `k` is tolerance-indexed approximately universal with error `ρ ε f ≤ ρ₀ f` for every
`ε > 0`, then `k` is approximately universal with `ε`-independent error bound `ρ₀`. -/
theorem IsTolApproxUniversalContinuousKernel.toApproxUniversal
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} {ρ : ℝ → C(X, ℝ) → ℝ} {ρ₀ : C(X, ℝ) → ℝ}
    (hk : IsTolApproxUniversalContinuousKernel k ρ)
    (hρ : ∀ ε : ℝ, 0 < ε → ∀ f : C(X, ℝ), ρ ε f ≤ ρ₀ f) :
    IsApproxUniversalContinuousKernel k ρ₀ := by
  obtain ⟨hk_psd, hkc, happrox⟩ := hk
  refine ⟨hk_psd, hkc, fun ε hε f ↦ ?_⟩
  obtain ⟨h, hh⟩ := happrox ε hε f
  exact ⟨h, hh.trans (add_le_add_right (hρ ε hε f) ε)⟩

/-- Any approximate universal continuous kernel with error `ρ₀` is tolerance-indexed
approximately universal with constant-in-`ε` error `(ε, f) ↦ ρ₀ f`. -/
theorem IsApproxUniversalContinuousKernel.toTolApproxUniversal
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} {ρ₀ : C(X, ℝ) → ℝ}
    (hk : IsApproxUniversalContinuousKernel k ρ₀) :
    IsTolApproxUniversalContinuousKernel k (fun _ f ↦ ρ₀ f) :=
  hk

/-! ### 2. Shared-feature pullback diagram and feature-to-function operators -/

/-- Pullback feature map `Φ_W ∘ g : X → hkW.KolmogorovSpace` associated to a positive-semidefinite
kernel `kW` on `W` and a map `g : X → W`. -/
noncomputable def pullbackFeatureMap {X W : Type*} {kW : W → W → ℝ}
    (hkW : Matrix.PosSemidef kW) (g : X → W) (x : X) : hkW.KolmogorovSpace :=
  hkW.kolmogorovFeature (g x)

/-- Unfolding formula for `pullbackFeatureMap`. -/
theorem pullbackFeatureMap_def {X W : Type*} {kW : W → W → ℝ}
    (hkW : Matrix.PosSemidef kW) (g : X → W) :
    pullbackFeatureMap hkW g = fun x ↦ hkW.kolmogorovFeature (g x) := by
  ext x; rw [pullbackFeatureMap]

/-- Simp evaluation formula for `pullbackFeatureMap`. -/
@[simp, grind =]
theorem pullbackFeatureMap_apply {X W : Type*} {kW : W → W → ℝ}
    (hkW : Matrix.PosSemidef kW) (g : X → W) (x : X) :
    pullbackFeatureMap hkW g x = hkW.kolmogorovFeature (g x) := by
  rw [pullbackFeatureMap]

/-- Inner-product identity showing that `(pullbackFeatureMap hkW g, hkW.KolmogorovSpace)` is a
Hilbert-space feature pair for the pullback kernel `(x, y) ↦ kW (g x) (g y)`. -/
theorem inner_pullbackFeatureMap_eq {X W : Type*} {kW : W → W → ℝ}
    (hkW : Matrix.PosSemidef kW) (g : X → W) (x y : X) :
    ⟪pullbackFeatureMap hkW g x, pullbackFeatureMap hkW g y⟫_ℝ = kW (g x) (g y) := by
  rw [pullbackFeatureMap_apply, pullbackFeatureMap_apply, hkW.inner_kolmogorovFeature]

/-- The feature-to-function operator `Ψ_g : hkW.KolmogorovSpace →L[ℝ] (posSemidef_comp_kernel
hkW g).KolmogorovSpace` sending `hW` to `x ↦ ⟪hW, Φ_W (g x)⟫_ℝ`. -/
noncomputable def pullbackFeatureToMap {X W : Type*} {kW : W → W → ℝ}
    (hkW : Matrix.PosSemidef kW) (g : X → W) :
    hkW.KolmogorovSpace →L[ℝ] (posSemidef_comp_kernel hkW g).KolmogorovSpace :=
  featureToMap (posSemidef_comp_kernel hkW g) (pullbackFeatureMap hkW g)
    (inner_pullbackFeatureMap_eq hkW g)

/-- Unfolding formula for `pullbackFeatureToMap`. -/
theorem pullbackFeatureToMap_def {X W : Type*} {kW : W → W → ℝ}
    (hkW : Matrix.PosSemidef kW) (g : X → W) :
    pullbackFeatureToMap hkW g =
      featureToMap (posSemidef_comp_kernel hkW g) (pullbackFeatureMap hkW g)
        (inner_pullbackFeatureMap_eq hkW g) := by
  rw [pullbackFeatureToMap]

/-- Pointwise evaluation of `pullbackFeatureToMap hkW g hW` at `x`. -/
theorem pullbackFeatureToMap_apply {X W : Type*} {kW : W → W → ℝ}
    (hkW : Matrix.PosSemidef kW) (g : X → W) (hW : hkW.KolmogorovSpace) (x : X) :
    pullbackFeatureToMap hkW g hW x = ⟪hW, pullbackFeatureMap hkW g x⟫_ℝ := by
  rw [pullbackFeatureToMap_def, featureToMap_apply]

/-- `pullbackFeatureToMap hkW g` is surjective onto the canonical RKHS of the pullback kernel. -/
theorem pullbackFeatureToMap_surjective {X W : Type*} {kW : W → W → ℝ}
    (hkW : Matrix.PosSemidef kW) (g : X → W) :
    Function.Surjective (pullbackFeatureToMap hkW g) :=
  featureToMap_surjective (posSemidef_comp_kernel hkW g) (pullbackFeatureMap hkW g)
    (inner_pullbackFeatureMap_eq hkW g)

/-- `pullbackFeatureToMap hkW g` is a contraction: `‖pullbackFeatureToMap hkW g hW‖ ≤ ‖hW‖`. -/
theorem norm_pullbackFeatureToMap_le {X W : Type*} {kW : W → W → ℝ}
    (hkW : Matrix.PosSemidef kW) (g : X → W) (hW : hkW.KolmogorovSpace) :
    ‖pullbackFeatureToMap hkW g hW‖ ≤ ‖hW‖ :=
  norm_featureToMap_le (posSemidef_comp_kernel hkW g) (pullbackFeatureMap hkW g)
    (inner_pullbackFeatureMap_eq hkW g) hW

/-- Minimum-norm fiber representation for the canonical RKHS of the pullback kernel. -/
theorem norm_eq_sInf_pullbackFeatureToMap {X W : Type*} {kW : W → W → ℝ}
    (hkW : Matrix.PosSemidef kW) (g : X → W)
    (h : (posSemidef_comp_kernel hkW g).KolmogorovSpace) :
    ‖h‖ = sInf ((fun hW : hkW.KolmogorovSpace ↦ ‖hW‖) ''
      {hW : hkW.KolmogorovSpace | pullbackFeatureToMap hkW g hW = h}) :=
  norm_eq_sInf_featureToMap (posSemidef_comp_kernel hkW g) (pullbackFeatureMap hkW g)
    (inner_pullbackFeatureMap_eq hkW g) h

/-- Pulling back a jointly continuous kernel `kW` along a continuous map `g` yields a jointly
continuous kernel. -/
theorem continuous_comp_kernel {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    {kW : W → W → ℝ} (hkWc : Continuous (uncurry kW)) {g : X → W} (hg : Continuous g) :
    Continuous (uncurry fun x y ↦ kW (g x) (g y)) :=
  hkWc.comp (hg.prodMap hg)

/-- Evaluating the continuous function `rkhsToContinuousMap _ hkc (pullbackFeatureToMap hkW g hW)`
at `x` yields `⟪hW, pullbackFeatureMap hkW g x⟫_ℝ`. -/
theorem rkhsToContinuousMap_pullbackFeatureToMap_apply
    {X W : Type*} [TopologicalSpace X] [CompactSpace X]
    {kW : W → W → ℝ} (hkW : Matrix.PosSemidef kW) (g : X → W)
    (hkc : Continuous (uncurry fun x y ↦ kW (g x) (g y)))
    (hW : hkW.KolmogorovSpace) (x : X) :
    rkhsToContinuousMap (posSemidef_comp_kernel hkW g) hkc
      (pullbackFeatureToMap hkW g hW) x = ⟪hW, pullbackFeatureMap hkW g x⟫_ℝ := by
  rw [rkhsToContinuousMap_apply, pullbackFeatureToMap_apply]

/-- Pointwise comparison bound between two pullbacks of the same shared element `hW` along
maps `g₁, g₂ : X → W`. -/
theorem abs_rkhsToContinuousMap_pullbackFeatureToMap_sub_le
    {X W : Type*} [TopologicalSpace X] [CompactSpace X]
    {kW : W → W → ℝ} (hkW : Matrix.PosSemidef kW) (g₁ g₂ : X → W)
    (hkc₁ : Continuous (uncurry fun x y ↦ kW (g₁ x) (g₁ y)))
    (hkc₂ : Continuous (uncurry fun x y ↦ kW (g₂ x) (g₂ y)))
    (hW : hkW.KolmogorovSpace) (x : X) :
    |rkhsToContinuousMap (posSemidef_comp_kernel hkW g₁) hkc₁
        (pullbackFeatureToMap hkW g₁ hW) x -
      rkhsToContinuousMap (posSemidef_comp_kernel hkW g₂) hkc₂
        (pullbackFeatureToMap hkW g₂ hW) x| ≤
      ‖hW‖ * ‖hkW.kolmogorovFeature (g₁ x) - hkW.kolmogorovFeature (g₂ x)‖ := by
  rw [rkhsToContinuousMap_pullbackFeatureToMap_apply,
    rkhsToContinuousMap_pullbackFeatureToMap_apply,
    pullbackFeatureMap_apply, pullbackFeatureMap_apply, ← inner_sub_right]
  exact abs_real_inner_le_norm hW (hkW.kolmogorovFeature (g₁ x) - hkW.kolmogorovFeature (g₂ x))

/-- Uniform `C(X, ℝ)` norm bound between two pullbacks of `hW` along `g₁, g₂ : X → W` given a
uniform feature-space distance bound `δ ≥ 0`. -/
theorem norm_rkhsToContinuousMap_pullbackFeatureToMap_sub_le_of_forall
    {X W : Type*} [TopologicalSpace X] [CompactSpace X]
    {kW : W → W → ℝ} (hkW : Matrix.PosSemidef kW) (g₁ g₂ : X → W)
    (hkc₁ : Continuous (uncurry fun x y ↦ kW (g₁ x) (g₁ y)))
    (hkc₂ : Continuous (uncurry fun x y ↦ kW (g₂ x) (g₂ y)))
    (hW : hkW.KolmogorovSpace) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ x : X, ‖hkW.kolmogorovFeature (g₁ x) - hkW.kolmogorovFeature (g₂ x)‖ ≤ δ) :
    ‖rkhsToContinuousMap (posSemidef_comp_kernel hkW g₁) hkc₁
        (pullbackFeatureToMap hkW g₁ hW) -
      rkhsToContinuousMap (posSemidef_comp_kernel hkW g₂) hkc₂
        (pullbackFeatureToMap hkW g₂ hW)‖ ≤
      ‖hW‖ * δ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg hW) hδ0)).mpr fun x ↦ ?_
  change |rkhsToContinuousMap (posSemidef_comp_kernel hkW g₁) hkc₁
      (pullbackFeatureToMap hkW g₁ hW) x -
    rkhsToContinuousMap (posSemidef_comp_kernel hkW g₂) hkc₂
      (pullbackFeatureToMap hkW g₂ hW) x| ≤ ‖hW‖ * δ
  exact (abs_rkhsToContinuousMap_pullbackFeatureToMap_sub_le hkW g₁ g₂ hkc₁ hkc₂ hW x).trans
    (mul_le_mul_of_nonneg_left (hδ x) (norm_nonneg hW))

/-- Supremum-norm comparison bound between two pullbacks of `hW` along continuous maps
`g₁, g₂ : X → W` on a compact space `X`. -/
theorem norm_rkhsToContinuousMap_pullbackFeatureToMap_sub_le
    {X W : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace W]
    {kW : W → W → ℝ} (hkW : Matrix.PosSemidef kW) (hkWc : Continuous (uncurry kW))
    {g₁ g₂ : X → W} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hkc₁ : Continuous (uncurry fun x y ↦ kW (g₁ x) (g₁ y)))
    (hkc₂ : Continuous (uncurry fun x y ↦ kW (g₂ x) (g₂ y)))
    (hW : hkW.KolmogorovSpace) :
    ‖rkhsToContinuousMap (posSemidef_comp_kernel hkW g₁) hkc₁
        (pullbackFeatureToMap hkW g₁ hW) -
      rkhsToContinuousMap (posSemidef_comp_kernel hkW g₂) hkc₂
        (pullbackFeatureToMap hkW g₂ hW)‖ ≤
      ‖hW‖ * sSup ((fun x : X ↦
        ‖hkW.kolmogorovFeature (g₁ x) - hkW.kolmogorovFeature (g₂ x)‖) '' Set.univ) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have hcont_dist :
        Continuous fun x : X ↦
          ‖hkW.kolmogorovFeature (g₁ x) - hkW.kolmogorovFeature (g₂ x)‖ :=
      (((hkW.continuous_kolmogorovFeature hkWc).comp hg₁).sub
        ((hkW.continuous_kolmogorovFeature hkWc).comp hg₂)).norm
    have hbdd :
        BddAbove ((fun x : X ↦
          ‖hkW.kolmogorovFeature (g₁ x) - hkW.kolmogorovFeature (g₂ x)‖) '' Set.univ) :=
      (isCompact_univ.image hcont_dist).bddAbove
    have hle (x : X) :
        ‖hkW.kolmogorovFeature (g₁ x) - hkW.kolmogorovFeature (g₂ x)‖ ≤
          sSup ((fun y : X ↦
            ‖hkW.kolmogorovFeature (g₁ y) - hkW.kolmogorovFeature (g₂ y)‖) '' Set.univ) :=
      le_csSup hbdd ⟨x, Set.mem_univ x, rfl⟩
    exact norm_rkhsToContinuousMap_pullbackFeatureToMap_sub_le_of_forall
      hkW g₁ g₂ hkc₁ hkc₂ hW ((norm_nonneg _).trans (hle x₀)) hle
  · have : IsEmpty X := not_nonempty_iff.mp hX
    refine (ContinuousMap.norm_le _ ?_).mpr fun x ↦ IsEmpty.elim this x
    have hemp : ((fun x : X ↦
        ‖hkW.kolmogorovFeature (g₁ x) - hkW.kolmogorovFeature (g₂ x)‖) '' Set.univ) = ∅ := by
      ext y; simp
    rw [hemp, Real.sSup_empty, mul_zero]

/-! ### 3. Regularity of canonical feature maps for Taylor and radial kernels -/

/-- Derivative supremum `sup_{t ∈ [-4 D², 4 D²]} |deriv (taylorProfile a) t|` of a Taylor profile
on `[-4 D², 4 D²]`. -/
noncomputable def taylorDerivBound (a : ℕ → ℝ) (D : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ |deriv (taylorProfile a) t|) '' Set.Icc (-(4 * D ^ 2)) (4 * D ^ 2))

/-- Unfolding formula for `taylorDerivBound`. -/
theorem taylorDerivBound_def (a : ℕ → ℝ) (D : ℝ) :
    taylorDerivBound a D =
      sSup ((fun t : ℝ ↦ |deriv (taylorProfile a) t|) '' Set.Icc (-(4 * D ^ 2)) (4 * D ^ 2)) := by
  rw [taylorDerivBound]

/-- Nonnegativity of `setRadius W` for any compact set `W`. -/
private theorem setRadius_nonneg_of_isCompact {E : Type*} [SeminormedAddCommGroup E]
    {W : Set E} (hW : IsCompact W) : 0 ≤ setRadius W := by
  by_cases hne : W.Nonempty
  · obtain ⟨w, hw⟩ := hne
    exact (norm_nonneg w).trans (norm_le_setRadius hW hw)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [setRadius_def, hne, Set.image_empty, Real.sSup_empty]

/-- If `W` is compact with `setRadius W ≤ D` (`0 ≤ D`) and `∑' n, a n * (D ^ 2) ^ n` converges
(`0 ≤ a n`), then `∑' n, a n * (setRadius W ^ 2) ^ n` converges. -/
theorem summable_setRadius_sq_of_summable_of_le
    {E : Type*} [SeminormedAddCommGroup E] {W : Set E} (hW : IsCompact W)
    {D : ℝ} (_hD : 0 ≤ D) (hR : setRadius W ≤ D)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : Summable fun n : ℕ ↦ a n * (D ^ 2) ^ n) :
    Summable fun n : ℕ ↦ a n * (setRadius W ^ 2) ^ n := by
  have hR0 : 0 ≤ setRadius W := setRadius_nonneg_of_isCompact hW
  have hR_sq_le : setRadius W ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hR0 hR 2
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (ha n) (pow_nonneg (sq_nonneg _) n))
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hR_sq_le n) (ha n)) hsum

/-- If `W` is compact with `setRadius W ≤ D` and `∑' n, a n * r ^ n` converges for some
`r > 4 * D ^ 2` (`0 ≤ a n`), then `∑' n, a n * (setRadius W ^ 2) ^ n` converges. -/
theorem summable_setRadius_sq_of_summable_of_four_mul_sq_lt
    {E : Type*} [SeminormedAddCommGroup E] {W : Set E} (hW : IsCompact W)
    {D : ℝ} (hR : setRadius W ≤ D)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {r : ℝ} (hr : 4 * D ^ 2 < r)
    (hsum : Summable fun n : ℕ ↦ a n * r ^ n) :
    Summable fun n : ℕ ↦ a n * (setRadius W ^ 2) ^ n := by
  have h1 : setRadius W ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (setRadius_nonneg_of_isCompact hW) hR 2
  have hR_sq_le : setRadius W ^ 2 ≤ r := by nlinarith [sq_nonneg D]
  exact Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (ha n) (pow_nonneg (sq_nonneg _) n))
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hR_sq_le n) (ha n)) hsum

/-- Convergence of `∑' n, n * a n * R ^ (n - 1)` (`R ≥ 0`, `a n ≥ 0`) implies convergence of
`∑' n, a n * R ^ n`. -/
private theorem summable_of_summable_mul_nat_deriv
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {R : ℝ} (hR0 : 0 ≤ R)
    (hsum' : Summable fun n : ℕ ↦ (n : ℝ) * a n * R ^ (n - 1)) :
    Summable fun n : ℕ ↦ a n * R ^ n := by
  rcases eq_or_lt_of_le hR0 with rfl | hR_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn; simp [zero_pow hn]
  · refine (summable_nat_add_iff 1).mp ?_
    have hshift : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * a (n + 1) * R ^ (n + 1 - 1) :=
      (summable_nat_add_iff 1).mpr hsum'
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (ha (n + 1)) (pow_nonneg hR_pos.le (n + 1)))
      (fun n ↦ ?_) (hshift.mul_left R)
    have hpow : R ^ (n + 1) = R * R ^ (n + 1 - 1) := by rw [Nat.add_sub_cancel, pow_succ']
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    calc a (n + 1) * R ^ (n + 1)
        = R * (1 * a (n + 1) * R ^ (n + 1 - 1)) := by rw [hpow]; ring
      _ ≤ R * (((n + 1 : ℕ) : ℝ) * a (n + 1) * R ^ (n + 1 - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hn1 (ha (n + 1))) (pow_nonneg hR_pos.le _)) hR_pos.le

/-- If `W` is compact with `setRadius W ≤ D` (`0 ≤ D`) and the boundary derivative series
`∑' n, n * a n * (4 * D ^ 2) ^ (n - 1)` converges (`0 ≤ a n`), then
`∑' n, a n * (setRadius W ^ 2) ^ n` converges. -/
theorem summable_setRadius_sq_of_summable_deriv
    {E : Type*} [SeminormedAddCommGroup E] {W : Set E} (hW : IsCompact W)
    {D : ℝ} (_hD : 0 ≤ D) (hR : setRadius W ≤ D)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum' : Summable fun n : ℕ ↦ (n : ℝ) * a n * (4 * D ^ 2) ^ (n - 1)) :
    Summable fun n : ℕ ↦ a n * (setRadius W ^ 2) ^ n := by
  have hsum4 := summable_of_summable_mul_nat_deriv ha (by positivity) hsum'
  have h1 : setRadius W ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (setRadius_nonneg_of_isCompact hW) hR 2
  have hR_sq_le : setRadius W ^ 2 ≤ 4 * D ^ 2 := by nlinarith [sq_nonneg D]
  exact Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (ha n) (pow_nonneg (sq_nonneg _) n))
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hR_sq_le n) (ha n)) hsum4

/-- Majorant summability for term-by-term differentiation of a nonnegative power series
`∑' n, a n * r ^ n` on `[-R, R]` whenever `0 < R < r`. -/
private theorem summable_taylor_deriv_majorant
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {R r : ℝ} (hR0 : 0 < R) (hRr : R < r)
    (hsum : Summable fun n : ℕ ↦ a n * r ^ n) :
    Summable fun n : ℕ ↦ a n * ((n : ℝ) * R ^ (n - 1)) := by
  have hr0 : 0 < r := hR0.trans hRr
  let q : ℝ := R / r
  have hq0 : 0 ≤ q := div_nonneg hR0.le hr0.le
  have hq1 : q < 1 := (div_lt_one hr0).mpr hRr
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (tendsto_self_mul_const_pow_of_lt_one hq0 hq1) 1 zero_lt_one
  let C : ℝ := max 1 (Finset.sup' (Finset.range (N + 1))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun n ↦ (n : ℝ) * q ^ n)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_bound (n : ℕ) : (n : ℝ) * q ^ n ≤ C := by
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' (fun m : ℕ ↦ (m : ℝ) * q ^ m)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · push Not at hn
      have hlt := hN n hn.le
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hq0 n))] at hlt
      exact hlt.le.trans (le_max_left _ _)
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (ha n) (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hR0.le (n - 1))))
    (fun n ↦ ?_) (hsum.mul_left (C / R))
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_mul, mul_zero, pow_zero, mul_one]
    exact mul_nonneg (div_nonneg hC_pos.le hR0.le) (ha 0)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hR0]
    have hpow_R : R ^ (m + 1 - 1) * R = R ^ (m + 1) := by
      rw [Nat.add_sub_cancel, ← pow_succ]
    have hq_pow : (R / r) ^ (m + 1) * r ^ (m + 1) = R ^ (m + 1) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero (m + 1) (ne_of_gt hr0))]
    calc a (m + 1) * (((m + 1 : ℕ) : ℝ) * R ^ (m + 1 - 1)) * R
        = (a (m + 1) * r ^ (m + 1)) * (((m + 1 : ℕ) : ℝ) * q ^ (m + 1)) := by
          dsimp [q]
          calc a (m + 1) * (((m + 1 : ℕ) : ℝ) * R ^ (m + 1 - 1)) * R
              = a (m + 1) * (((m + 1 : ℕ) : ℝ) * (R ^ (m + 1 - 1) * R)) := by ring
            _ = a (m + 1) * (((m + 1 : ℕ) : ℝ) * ((R / r) ^ (m + 1) * r ^ (m + 1))) := by
                rw [hpow_R, hq_pow]
            _ = (a (m + 1) * r ^ (m + 1)) * (((m + 1 : ℕ) : ℝ) * (R / r) ^ (m + 1)) := by ring
      _ ≤ (a (m + 1) * r ^ (m + 1)) * C :=
          mul_le_mul_of_nonneg_left (hC_bound (m + 1))
            (mul_nonneg (ha (m + 1)) (pow_nonneg hr0.le (m + 1)))
      _ = C * (a (m + 1) * r ^ (m + 1)) := mul_comm _ _

/-- Term-by-term differentiability of `taylorProfile a` on `(-r, r)` when `∑' n, a n * r ^ n`
converges and `a n ≥ 0`. -/
theorem hasDerivAt_taylorProfile
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {r : ℝ} (hr : 0 < r)
    (hsum : Summable fun n : ℕ ↦ a n * r ^ n) {t : ℝ} (ht : |t| < r) :
    HasDerivAt (taylorProfile a) (∑' n : ℕ, a n * ((n : ℝ) * t ^ (n - 1))) t := by
  let R : ℝ := (|t| + r) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith [abs_nonneg t]
  have htR : |t| < R := by dsimp [R]; linarith
  have hRr : R < r := by dsimp [R]; linarith
  have hu : Summable fun n : ℕ ↦ a n * ((n : ℝ) * R ^ (n - 1)) :=
    summable_taylor_deriv_majorant ha hR0 hRr hsum
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨neg_lt_zero.mpr hR0, hR0⟩
  have ht_mem : t ∈ Set.Ioo (-R) R := abs_lt.mp htR
  have hsum0 : Summable fun n : ℕ ↦ a n * (0 : ℝ) ^ n := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [zero_pow hn]
  have hderiv :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    (fun n y _ ↦ (hasDerivAt_pow n y).const_mul (a n))
    (fun n y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha n), abs_mul,
        abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le (n - 1)) (Nat.cast_nonneg n))
        (ha n))
    h0_mem hsum0 ht_mem
  have hfun : (fun z : ℝ ↦ ∑' n : ℕ, a n * z ^ n) = taylorProfile a :=
    funext fun z ↦ (taylorProfile_def a z).symm
  rwa [hfun] at hderiv

/-- Pointwise derivative bound `|deriv (taylorProfile a) t| ≤ ∑' n, n * a n * (4 * D²) ^ (n - 1)`
on `[-4 D², 4 D²]` when `D ≠ 0` and the boundary derivative series converges. -/
private theorem abs_deriv_taylorProfile_le_tsum_deriv
    {D : ℝ} (hD : D ≠ 0) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum' : Summable fun n : ℕ ↦ (n : ℝ) * a n * (4 * D ^ 2) ^ (n - 1))
    {t : ℝ} (ht : t ∈ Set.Icc (-(4 * D ^ 2)) (4 * D ^ 2)) :
    |deriv (taylorProfile a) t| ≤ ∑' n : ℕ, (n : ℝ) * a n * (4 * D ^ 2) ^ (n - 1) := by
  let R₀ : ℝ := 4 * D ^ 2
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hsum_R₀ : Summable fun n : ℕ ↦ a n * R₀ ^ n :=
    summable_of_summable_mul_nat_deriv ha hR₀_pos.le hsum'
  let M : ℝ := ∑' n : ℕ, (n : ℝ) * a n * R₀ ^ (n - 1)
  have hM_nonneg : 0 ≤ M :=
    tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (ha n))
      (pow_nonneg hR₀_pos.le (n - 1))
  have hinterior : ∀ s : ℝ, |s| < R₀ → |deriv (taylorProfile a) s| ≤ M := by
    intro s hs
    have hd := hasDerivAt_taylorProfile ha hR₀_pos hsum_R₀ hs
    rw [hd.deriv]
    have hnorm_sum : Summable fun n : ℕ ↦ ‖a n * ((n : ℝ) * s ^ (n - 1))‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum'
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha n), abs_mul,
        abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
      have hpow : |s| ^ (n - 1) ≤ R₀ ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg s) hs.le _
      calc a n * ((n : ℝ) * |s| ^ (n - 1))
          = (n : ℝ) * a n * |s| ^ (n - 1) := by ring
        _ ≤ (n : ℝ) * a n * R₀ ^ (n - 1) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg n) (ha n))
    calc |∑' n : ℕ, a n * ((n : ℝ) * s ^ (n - 1))|
        = ‖∑' n : ℕ, a n * ((n : ℝ) * s ^ (n - 1))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖a n * ((n : ℝ) * s ^ (n - 1))‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, (n : ℝ) * a n * R₀ ^ (n - 1) := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) hnorm_sum hsum'
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha n), abs_mul,
            abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
          have hpow : |s| ^ (n - 1) ≤ R₀ ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg s) hs.le _
          calc a n * ((n : ℝ) * |s| ^ (n - 1))
              = (n : ℝ) * a n * |s| ^ (n - 1) := by ring
            _ ≤ (n : ℝ) * a n * R₀ ^ (n - 1) :=
                mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg n) (ha n))
  rcases eq_or_lt_of_le (abs_le.mpr ht) with h_eq | h_lt
  · by_cases hdiff : DifferentiableAt ℝ (taylorProfile a) t
    · have hcont_Icc : ContinuousOn (taylorProfile a) (Set.Icc (-R₀) R₀) := by
        have htsum_cont : ContinuousOn (fun z : ℝ ↦ ∑' n : ℕ, a n * z ^ n) (Set.Icc (-R₀) R₀) := by
          refine continuousOn_tsum
            (fun n ↦ (continuous_const.mul (continuous_id.pow n)).continuousOn)
            hsum_R₀ fun n z hz ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha n), abs_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) n) (ha n)
        exact htsum_cont.congr fun z _ ↦ taylorProfile_def a z
      have hlip_Ioo : ∀ s₁ ∈ Set.Ioo (-R₀) R₀, ∀ s₂ ∈ Set.Ioo (-R₀) R₀,
          |taylorProfile a s₁ - taylorProfile a s₂| ≤ M * |s₁ - s₂| := by
        intro s₁ hs₁ s₂ hs₂
        have hbound :=
          (convex_Ioo (-R₀) R₀).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := taylorProfile a) (f' := deriv (taylorProfile a))
          (fun u hu ↦ by
            have hd := hasDerivAt_taylorProfile ha hR₀_pos hsum_R₀ (abs_lt.mpr hu)
            rw [hd.deriv]
            exact hd.hasDerivWithinAt)
          (fun u hu ↦ by
            rw [Real.norm_eq_abs]
            exact hinterior u (abs_lt.mpr hu))
          hs₂ hs₁
        simpa only [Real.norm_eq_abs] using hbound
      have ht_cl : t ∈ closure (Set.Ioo (-R₀) R₀) := by
        rw [closure_Ioo (by linarith : (-R₀ : ℝ) ≠ R₀)]
        exact ht
      have : (nhdsWithin t (Set.Ioo (-R₀) R₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht_cl
      have hlip_t : ∀ s ∈ Set.Ioo (-R₀) R₀,
          |taylorProfile a s - taylorProfile a t| ≤ M * |s - t| := by
        intro s hs
        have htend_lhs : Tendsto (fun u : ℝ ↦ |taylorProfile a s - taylorProfile a u|)
            (nhdsWithin t (Set.Ioo (-R₀) R₀))
            (𝓝 |taylorProfile a s - taylorProfile a t|) := by
          have hcont_t : ContinuousWithinAt (taylorProfile a) (Set.Ioo (-R₀) R₀) t :=
            (hcont_Icc t ht).mono Set.Ioo_subset_Icc_self
          exact (continuous_abs.continuousAt.comp_continuousWithinAt
            (continuousWithinAt_const.sub hcont_t)).tendsto
        have htend_rhs : Tendsto (fun u : ℝ ↦ M * |s - u|)
            (nhdsWithin t (Set.Ioo (-R₀) R₀)) (𝓝 (M * |s - t|)) :=
          ((continuous_const.mul (continuous_abs.comp (continuous_const.sub continuous_id))).tendsto
            t).mono_left nhdsWithin_le_nhds
        exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
          (eventually_nhdsWithin_of_forall fun u hu ↦ hlip_Ioo s hs u hu)
      have hslope_tend : Tendsto (fun s : ℝ ↦ ‖slope (taylorProfile a) t s‖)
          (nhdsWithin t (Set.Ioo (-R₀) R₀)) (𝓝 ‖deriv (taylorProfile a) t‖) := by
        have hslope_raw : Tendsto (slope (taylorProfile a) t) (nhdsWithin t {t}ᶜ)
            (𝓝 (deriv (taylorProfile a) t)) :=
          hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
        have hsub : Set.Ioo (-R₀) R₀ ⊆ ({t}ᶜ : Set ℝ) := by
          intro s hs hst
          rw [Set.mem_singleton_iff.mp hst] at hs
          linarith [abs_lt.mpr hs]
        exact (hslope_raw.mono_left (nhdsWithin_mono t hsub)).norm
      have hle : ‖deriv (taylorProfile a) t‖ ≤ M := by
        refine le_of_tendsto hslope_tend (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
        have hne : s - t ≠ 0 := sub_ne_zero.mpr (by
          intro hst
          rw [hst] at hs
          linarith [abs_lt.mpr hs])
        rw [slope_def_field, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr hne)]
        simpa only [mul_comm M |s - t|] using hlip_t s hs
      simpa only [Real.norm_eq_abs] using hle
    · rw [deriv_zero_of_not_differentiableAt hdiff, abs_zero]
      exact hM_nonneg
  · exact hinterior t h_lt

/-- Upper-boundedness of `|deriv (taylorProfile a)|` on `[-4 D², 4 D²]` when the boundary
derivative series converges. -/
private theorem bddAbove_abs_deriv_taylorProfile
    {D : ℝ} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum' : Summable fun n : ℕ ↦ (n : ℝ) * a n * (4 * D ^ 2) ^ (n - 1)) :
    BddAbove
      ((fun t : ℝ ↦ |deriv (taylorProfile a) t|) '' Set.Icc (-(4 * D ^ 2)) (4 * D ^ 2)) := by
  by_cases hD0 : D = 0
  · subst hD0
    refine ⟨|deriv (taylorProfile a) 0|, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : t = 0 := by
      have h1 : (-(4 * (0 : ℝ) ^ 2) : ℝ) = 0 := by norm_num
      have h2 : (4 * (0 : ℝ) ^ 2 : ℝ) = 0 := by norm_num
      rw [h1, h2, Set.Icc_self, Set.mem_singleton_iff] at ht
      exact ht
    rw [ht0]
  · refine ⟨∑' n : ℕ, (n : ℝ) * a n * (4 * D ^ 2) ^ (n - 1), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact abs_deriv_taylorProfile_le_tsum_deriv hD0 ha hsum' ht

/-- Nonnegativity of `taylorDerivBound a D` when `∑' n, n * a n * (4 * D²) ^ (n - 1)` converges. -/
theorem taylorDerivBound_nonneg
    {D : ℝ} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum' : Summable fun n : ℕ ↦ (n : ℝ) * a n * (4 * D ^ 2) ^ (n - 1)) :
    0 ≤ taylorDerivBound a D := by
  have hbdd := bddAbove_abs_deriv_taylorProfile ha hsum'
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(4 * D ^ 2)) (4 * D ^ 2) :=
    ⟨by nlinarith [sq_nonneg D], by positivity⟩
  rw [taylorDerivBound_def]
  exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, h0_mem, rfl⟩)

/-- Pointwise derivative bound `|deriv (taylorProfile a) t| ≤ taylorDerivBound a D` on
`[-4 D², 4 D²]` when `∑' n, n * a n * (4 * D²) ^ (n - 1)` converges. -/
theorem abs_deriv_taylorProfile_le_taylorDerivBound
    {D : ℝ} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum' : Summable fun n : ℕ ↦ (n : ℝ) * a n * (4 * D ^ 2) ^ (n - 1))
    {t : ℝ} (ht : t ∈ Set.Icc (-(4 * D ^ 2)) (4 * D ^ 2)) :
    |deriv (taylorProfile a) t| ≤ taylorDerivBound a D := by
  have hbdd := bddAbove_abs_deriv_taylorProfile ha hsum'
  rw [taylorDerivBound_def]
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- **`1/2`-Hölder regularity of the canonical feature map for Taylor kernels**: on any compact
subset `W` of a real inner-product space `E` with `setRadius W ≤ D` (`0 ≤ D`), if `a : ℕ → ℝ`
satisfies `0 < a n` and the boundary derivative series `∑' n, n * a n * (4 * D²) ^ (n - 1)`
converges, then `‖Φ_W u - Φ_W v‖ ≤ √(2 * D * taylorDerivBound a D) * ‖u - v‖ ^ (1 / 2)` for
all `u, v ∈ W`. -/
theorem norm_kolmogorovFeature_taylorKernel_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} (hW : IsCompact W) {D : ℝ} (hD : 0 ≤ D) (hR : setRadius W ≤ D)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hsum' : Summable fun n : ℕ ↦ (n : ℝ) * a n * (4 * D ^ 2) ^ (n - 1))
    (hkW : Matrix.PosSemidef (taylorKernel W a)) (u v : W) :
    ‖hkW.kolmogorovFeature u - hkW.kolmogorovFeature v‖ ≤
      Real.sqrt (2 * D * taylorDerivBound a D) * ‖(u : E) - (v : E)‖ ^ ((1 : ℝ) / 2) := by
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ (ha n).le
  have hC_nn : 0 ≤ taylorDerivBound a D := taylorDerivBound_nonneg ha_nn hsum'
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · have hR0 : 0 ≤ setRadius W := setRadius_nonneg_of_isCompact hW
    have hR_eq0 : setRadius W = 0 := le_antisymm hR hR0
    have hu0 : (u : E) = 0 := norm_eq_zero.mp (le_antisymm
      ((norm_le_setRadius hW u.2).trans hR_eq0.le) (norm_nonneg _))
    have hv0 : (v : E) = 0 := norm_eq_zero.mp (le_antisymm
      ((norm_le_setRadius hW v.2).trans hR_eq0.le) (norm_nonneg _))
    have huv : u = v := Subtype.ext (hu0.trans hv0.symm)
    subst huv
    simp
  · have h4D_pos : 0 < 4 * D ^ 2 := by positivity
    have hsum4 : Summable fun n : ℕ ↦ a n * (4 * D ^ 2) ^ n :=
      summable_of_summable_mul_nat_deriv ha_nn h4D_pos.le hsum'
    have hlip :
        ∀ t₁ ∈ Set.Icc (-(D ^ 2)) (D ^ 2),
          ∀ t₂ ∈ Set.Icc (-(D ^ 2)) (D ^ 2),
            |taylorProfile a t₁ - taylorProfile a t₂| ≤ taylorDerivBound a D * |t₁ - t₂| := by
      intro t₁ ht₁ t₂ ht₂
      have hbound :=
        (convex_Icc (-(D ^ 2)) (D ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := taylorProfile a) (f' := deriv (taylorProfile a))
        (fun t ht ↦ by
          have ht_lt : |t| < 4 * D ^ 2 := by
            have hle : |t| ≤ D ^ 2 := abs_le.mpr ht
            nlinarith [sq_pos_of_pos hD_pos]
          have hd := hasDerivAt_taylorProfile ha_nn h4D_pos hsum4 ht_lt
          rw [hd.deriv]
          exact hd.hasDerivWithinAt)
        (fun t ht ↦ by
          rw [Real.norm_eq_abs]
          have ht4 : t ∈ Set.Icc (-(4 * D ^ 2)) (4 * D ^ 2) :=
            ⟨by linarith [ht.1, sq_nonneg D], by linarith [ht.2, sq_nonneg D]⟩
          exact abs_deriv_taylorProfile_le_taylorDerivBound ha_nn hsum' ht4)
        ht₂ ht₁
      simpa only [Real.norm_eq_abs] using hbound
    have hinner_mem (x y : W) : ⟪(x : E), (y : E)⟫_ℝ ∈ Set.Icc (-(D ^ 2)) (D ^ 2) := by
      have h1 : |⟪(x : E), (y : E)⟫_ℝ| ≤ setRadius W ^ 2 := abs_inner_le_setRadius_sq hW x.2 y.2
      have hR0 : 0 ≤ setRadius W := (norm_nonneg (x : E)).trans (norm_le_setRadius hW x.2)
      have h2 : setRadius W ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hR0 hR 2
      exact abs_le.mp (h1.trans h2)
    have hdiff_uu_uv :
        |taylorProfile a ⟪(u : E), (u : E)⟫_ℝ - taylorProfile a ⟪(u : E), (v : E)⟫_ℝ| ≤
          taylorDerivBound a D * (D * ‖(u : E) - (v : E)‖) := by
      refine (hlip _ (hinner_mem u u) _ (hinner_mem u v)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC_nn
      rw [← inner_sub_right]
      calc |⟪(u : E), (u : E) - (v : E)⟫_ℝ|
          ≤ ‖(u : E)‖ * ‖(u : E) - (v : E)‖ := abs_real_inner_le_norm _ _
        _ ≤ D * ‖(u : E) - (v : E)‖ :=
            mul_le_mul_of_nonneg_right ((norm_le_setRadius hW u.2).trans hR) (norm_nonneg _)
    have hdiff_vv_uv :
        |taylorProfile a ⟪(v : E), (v : E)⟫_ℝ - taylorProfile a ⟪(u : E), (v : E)⟫_ℝ| ≤
          taylorDerivBound a D * (D * ‖(u : E) - (v : E)‖) := by
      rw [real_inner_comm (v : E) (u : E)]
      refine (hlip _ (hinner_mem v v) _ (hinner_mem v u)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC_nn
      rw [← inner_sub_right]
      calc |⟪(v : E), (v : E) - (u : E)⟫_ℝ|
          ≤ ‖(v : E)‖ * ‖(v : E) - (u : E)‖ := abs_real_inner_le_norm _ _
        _ = ‖(v : E)‖ * ‖(u : E) - (v : E)‖ := by rw [norm_sub_rev]
        _ ≤ D * ‖(u : E) - (v : E)‖ :=
            mul_le_mul_of_nonneg_right ((norm_le_setRadius hW v.2).trans hR) (norm_nonneg _)
    have hnorm_sq :
        ‖hkW.kolmogorovFeature u - hkW.kolmogorovFeature v‖ ^ 2 ≤
          (2 * D * taylorDerivBound a D) * ‖(u : E) - (v : E)‖ := by
      rw [norm_sub_sq_real, hkW.norm_kolmogorovFeature_sq u, hkW.norm_kolmogorovFeature_sq v,
        hkW.inner_kolmogorovFeature u v, RCLike.re_to_real, RCLike.re_to_real]
      have hsplit :
          taylorKernel W a u u - 2 * taylorKernel W a u v + taylorKernel W a v v ≤
            |taylorProfile a ⟪(u : E), (u : E)⟫_ℝ - taylorProfile a ⟪(u : E), (v : E)⟫_ℝ| +
              |taylorProfile a ⟪(v : E), (v : E)⟫_ℝ - taylorProfile a ⟪(u : E), (v : E)⟫_ℝ| := by
        simp only [taylorKernel_def]
        linarith [le_abs_self
            (taylorProfile a ⟪(u : E), (u : E)⟫_ℝ - taylorProfile a ⟪(u : E), (v : E)⟫_ℝ),
          le_abs_self
            (taylorProfile a ⟪(v : E), (v : E)⟫_ℝ - taylorProfile a ⟪(u : E), (v : E)⟫_ℝ)]
      linarith
    calc ‖hkW.kolmogorovFeature u - hkW.kolmogorovFeature v‖
        = Real.sqrt (‖hkW.kolmogorovFeature u - hkW.kolmogorovFeature v‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((2 * D * taylorDerivBound a D) * ‖(u : E) - (v : E)‖) :=
          Real.sqrt_le_sqrt hnorm_sq
      _ = Real.sqrt (2 * D * taylorDerivBound a D) * Real.sqrt ‖(u : E) - (v : E)‖ :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (2 * D * taylorDerivBound a D) * ‖(u : E) - (v : E)‖ ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow ‖(u : E) - (v : E)‖]

/-- Counterexample Taylor coefficient sequence `a n = (n + 1)⁻²` for boundary differentiability at
`4 * D² = 1`. -/
noncomputable def taylorBoundaryCounterexampleCoeff (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) ^ 2)⁻¹

/-- **Boundary `C¹` counterexample for Taylor kernels**: with `a n = (n + 1)⁻² > 0` and
`D = 1 / 2` (`4 * D² = 1`), `∑' n, a n * (4 * D²) ^ n` converges absolutely on `[-4 D², 4 D²]`,
yet `|deriv (taylorProfile a)|` is unbounded on `(-4 D², 4 D²)` (and hence on `[-4 D², 4 D²]`),
so `C_{K'} = max_{t ∈ [-4 D², 4 D²]} |K'(t)|` fails to exist. -/
theorem not_taylorDerivBound_bddAbove_of_summable_only :
    let a := taylorBoundaryCounterexampleCoeff
    let D : ℝ := 1 / 2
    (∀ n, 0 < a n) ∧
      (Summable fun n : ℕ ↦ a n * (4 * D ^ 2) ^ n) ∧
      ¬ BddAbove ((fun t : ℝ ↦ |deriv (taylorProfile a) t|) ''
        Set.Ioo (-(4 * D ^ 2)) (4 * D ^ 2)) ∧
      ¬ BddAbove ((fun t : ℝ ↦ |deriv (taylorProfile a) t|) ''
        Set.Icc (-(4 * D ^ 2)) (4 * D ^ 2)) := by
  dsimp only
  have ha_pos : ∀ n : ℕ, 0 < taylorBoundaryCounterexampleCoeff n := fun n ↦ by
    dsimp [taylorBoundaryCounterexampleCoeff]; positivity
  have hsum1 :
      Summable fun n : ℕ ↦ taylorBoundaryCounterexampleCoeff n * (4 * (1 / 2 : ℝ) ^ 2) ^ n := by
    have hbase : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
    refine hbase.congr fun n ↦ ?_
    dsimp [taylorBoundaryCounterexampleCoeff]
    rw [show (4 * (1 / 2 : ℝ) ^ 2 : ℝ) = 1 by norm_num, one_pow, mul_one, Nat.cast_add,
      Nat.cast_one]
  have hnot_bdd_Ioo :
      ¬ BddAbove ((fun t : ℝ ↦ |deriv (taylorProfile taylorBoundaryCounterexampleCoeff) t|) ''
        Set.Ioo (-(4 * (1 / 2 : ℝ) ^ 2)) (4 * (1 / 2 : ℝ) ^ 2)) := by
    rintro ⟨B, hB⟩
    have hdiv : Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹ : ℝ)) atTop atTop := by
      simpa only [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hdiv (8 * (max B 0 + 1))
    have hN_gt : 8 * (max B 0 + 1) ≤ ∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹ : ℝ) := hN N le_rfl
    have hN_pos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · simp at hN_gt; linarith [le_max_right B 0]
      · exact hpos
    let t : ℝ := max (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ (1 / (N : ℝ)))
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht_lt1 : t < 1 := by
      refine max_lt (by norm_num) ?_
      exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
    have ht_mem : t ∈ Set.Ioo (-(4 * (1 / 2 : ℝ) ^ 2)) (4 * (1 / 2 : ℝ) ^ 2) := by
      have h4 : (4 * (1 / 2 : ℝ) ^ 2 : ℝ) = 1 := by norm_num
      rw [h4]
      exact ⟨by linarith, ht_lt1⟩
    have hsum1' : Summable fun n : ℕ ↦ taylorBoundaryCounterexampleCoeff n * (1 : ℝ) ^ n := by
      convert hsum1 using 2
      norm_num
    have hd := hasDerivAt_taylorProfile (fun n ↦ (ha_pos n).le) one_pos hsum1'
      (by rw [abs_of_pos ht0]; exact ht_lt1)
    have h_le_B : |deriv (taylorProfile taylorBoundaryCounterexampleCoeff) t| ≤ B :=
      hB ⟨t, ht_mem, rfl⟩
    have hpow_ge : (1 / 2 : ℝ) ≤ t ^ N := by
      have hbase : (1 / 2 : ℝ) ^ (1 / (N : ℝ)) ≤ t := le_max_right _ _
      calc (1 / 2 : ℝ)
          = ((1 / 2 : ℝ) ^ (1 / (N : ℝ))) ^ (N : ℝ) := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity), Real.rpow_one]
        _ = ((1 / 2 : ℝ) ^ (1 / (N : ℝ))) ^ N := Real.rpow_natCast _ N
        _ ≤ t ^ N := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hbase N
    have hderiv_sum :
        Summable fun n : ℕ ↦ taylorBoundaryCounterexampleCoeff n * ((n : ℝ) * t ^ (n - 1)) := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (ha_pos n).le
          (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg ht0.le (n - 1))))
        (fun n ↦ ?_)
        (summable_taylor_deriv_majorant (fun n ↦ (ha_pos n).le) ht0 ht_lt1
          (by simpa [one_pow, mul_one] using hsum1'))
      exact le_rfl
    have hsum_ge :
        ∑ n ∈ Finset.range N,
            taylorBoundaryCounterexampleCoeff (n + 1) * ((n + 1 : ℕ) : ℝ) * t ^ n ≤
          deriv (taylorProfile taylorBoundaryCounterexampleCoeff) t := by
      rw [hd.deriv]
      have hshift_sum :
          Summable fun n : ℕ ↦
            taylorBoundaryCounterexampleCoeff (n + 1) * ((n + 1 : ℕ) : ℝ) * t ^ n := by
        simpa [mul_assoc] using (summable_nat_add_iff 1).mpr hderiv_sum
      calc ∑ n ∈ Finset.range N,
            taylorBoundaryCounterexampleCoeff (n + 1) * ((n + 1 : ℕ) : ℝ) * t ^ n
          ≤ ∑' n : ℕ,
              taylorBoundaryCounterexampleCoeff (n + 1) * ((n + 1 : ℕ) : ℝ) * t ^ n :=
            hshift_sum.sum_le_tsum (Finset.range N) fun n _ ↦
              mul_nonneg (mul_nonneg (ha_pos (n + 1)).le (Nat.cast_nonneg _)) (pow_nonneg ht0.le n)
        _ ≤ ∑' n : ℕ, taylorBoundaryCounterexampleCoeff n * ((n : ℝ) * t ^ (n - 1)) := by
            rw [hderiv_sum.tsum_eq_zero_add]
            simp [mul_assoc]
    have hterm_ge : ∀ n ∈ Finset.range N,
        (1 / 8 : ℝ) * (n + 1 : ℝ)⁻¹ ≤
          taylorBoundaryCounterexampleCoeff (n + 1) * ((n + 1 : ℕ) : ℝ) * t ^ n := by
      intro n hn
      have hn_lt : n < N := Finset.mem_range.mp hn
      have ht_pow : (1 / 2 : ℝ) ≤ t ^ n :=
        hpow_ge.trans (pow_le_pow_of_le_one ht0.le ht_lt1.le hn_lt.le)
      have hcoeff : (1 / 4 : ℝ) * (n + 1 : ℝ)⁻¹ ≤
          taylorBoundaryCounterexampleCoeff (n + 1) * ((n + 1 : ℕ) : ℝ) := by
        dsimp [taylorBoundaryCounterexampleCoeff]
        have hn1 : (0 : ℝ) < n + 1 := by positivity
        have hn2 : (n + 1 + 1 : ℝ) ≤ 2 * (n + 1 : ℝ) := by linarith
        calc (1 / 4 : ℝ) * (n + 1 : ℝ)⁻¹
            = (n + 1 : ℝ) / (4 * (n + 1 : ℝ) ^ 2) := by field_simp
          _ ≤ (n + 1 : ℝ) / (n + 1 + 1 : ℝ) ^ 2 := by
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              nlinarith
          _ = ((((n + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ * ((n + 1 : ℕ) : ℝ) := by
              push_cast; ring
      calc (1 / 8 : ℝ) * (n + 1 : ℝ)⁻¹
          = ((1 / 4 : ℝ) * (n + 1 : ℝ)⁻¹) * (1 / 2 : ℝ) := by ring
        _ ≤ (taylorBoundaryCounterexampleCoeff (n + 1) * ((n + 1 : ℕ) : ℝ)) * t ^ n :=
            mul_le_mul hcoeff ht_pow (by positivity)
              (mul_nonneg (ha_pos (n + 1)).le (Nat.cast_nonneg _))
    have hlower :
        (1 / 8 : ℝ) * (8 * (max B 0 + 1)) ≤
          ∑ n ∈ Finset.range N,
            taylorBoundaryCounterexampleCoeff (n + 1) * ((n + 1 : ℕ) : ℝ) * t ^ n := by
      calc (1 / 8 : ℝ) * (8 * (max B 0 + 1))
          ≤ (1 / 8 : ℝ) * ∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹ : ℝ) :=
            mul_le_mul_of_nonneg_left hN_gt (by positivity)
        _ = ∑ n ∈ Finset.range N, (1 / 8 : ℝ) * (n + 1 : ℝ)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ ∑ n ∈ Finset.range N,
              taylorBoundaryCounterexampleCoeff (n + 1) * ((n + 1 : ℕ) : ℝ) * t ^ n :=
            Finset.sum_le_sum hterm_ge
    have hderiv_nonneg : 0 ≤ deriv (taylorProfile taylorBoundaryCounterexampleCoeff) t := by
      linarith [le_max_right B 0]
    rw [abs_of_nonneg hderiv_nonneg] at h_le_B
    linarith [le_max_left B 0]
  have hnot_bdd_Icc :
      ¬ BddAbove ((fun t : ℝ ↦ |deriv (taylorProfile taylorBoundaryCounterexampleCoeff) t|) ''
        Set.Icc (-(4 * (1 / 2 : ℝ) ^ 2)) (4 * (1 / 2 : ℝ) ^ 2)) :=
    fun h ↦ hnot_bdd_Ioo (h.mono (Set.image_mono Set.Ioo_subset_Icc_self))
  exact ⟨ha_pos, hsum1, hnot_bdd_Ioo, hnot_bdd_Icc⟩

/-- Derivative supremum `sup_{t ∈ [0, 4 D²]} |deriv (radialProfile μ) t|` of a radial Laplace
profile on `[0, 4 D²]`. -/
noncomputable def radialDerivBound (μ : Measure ℝ≥0) (D : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ |deriv (radialProfile μ) t|) '' Set.Icc 0 (4 * D ^ 2))

/-- Unfolding formula for `radialDerivBound`. -/
theorem radialDerivBound_def (μ : Measure ℝ≥0) (D : ℝ) :
    radialDerivBound μ D =
      sSup ((fun t : ℝ ↦ |deriv (radialProfile μ) t|) '' Set.Icc 0 (4 * D ^ 2)) := by
  rw [radialDerivBound]

/-- Differentiability of `radialProfile μ` at every `t > 0` when `μ` is finite and
`s ↦ (s : ℝ)` is `μ`-integrable. -/
theorem hasDerivAt_radialProfile
    {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialProfile μ) (∫ s : ℝ≥0, -(s : ℝ) * Real.exp (-(s : ℝ) * t) ∂μ) t := by
  have hbound_s (x : ℝ) (hx : 0 < x) (s : ℝ≥0) :
      ‖-(s : ℝ) * Real.exp (-(s : ℝ) * x)‖ ≤ (s : ℝ) := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg s.coe_nonneg,
      abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-(s : ℝ) * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg])
    nlinarith [s.coe_nonneg]
  have hF_meas (x : ℝ) :
      AEStronglyMeasurable (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ) * x)) μ :=
    (Real.continuous_exp.comp
      (continuous_subtype_val.neg.mul continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ) * t)) μ :=
    Integrable.of_bound (hF_meas t) 1 (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [s.coe_nonneg])
  have hF'_meas :
      AEStronglyMeasurable (fun s : ℝ≥0 ↦ -(s : ℝ) * Real.exp (-(s : ℝ) * t)) μ :=
    ((continuous_subtype_val.neg).mul
      (Real.continuous_exp.comp
        (continuous_subtype_val.neg.mul continuous_const))).aestronglyMeasurable
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (t / 2) (t + 1))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall hF_meas)
    hF_int
    hF'_meas
    (ae_of_all _ fun s x hx ↦ hbound_s x (by linarith [hx.1]) s)
    hμ_int
    (ae_of_all _ fun s x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(s : ℝ) * y))
          (Real.exp (-(s : ℝ) * x) * (-(s : ℝ) * 1)) x :=
        (Real.hasDerivAt_exp _).comp x ((hasDerivAt_id x).const_mul (-(s : ℝ)))
      convert h1 using 1
      ring)).2
  have hfun : (fun x : ℝ ↦ ∫ s : ℝ≥0, Real.exp (-(s : ℝ) * x) ∂μ) = radialProfile μ :=
    funext fun x ↦ (radialProfile_def μ x).symm
  rwa [hfun] at hderiv

/-- For `t ≥ 0` and any finite measure `μ` on `ℝ≥0`, `s ↦ Real.exp (-s * t)` is `μ`-integrable. -/
private theorem integrable_exp_neg_mul {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ) * t)) μ :=
  Integrable.of_bound
    (Real.continuous_exp.comp
      (continuous_subtype_val.neg.mul continuous_const)).aestronglyMeasurable
    1 (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [s.coe_nonneg])

/-- Endpoint bound `|deriv (radialProfile μ) 0| ≤ ∫ s : ℝ≥0, (s : ℝ) ∂μ` via right-hand
slope limits on `Ioi 0`. -/
private theorem abs_deriv_radialProfile_zero_le_integral
    {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ) :
    |deriv (radialProfile μ) 0| ≤ ∫ s : ℝ≥0, (s : ℝ) ∂μ := by
  by_cases hdiff : DifferentiableAt ℝ (radialProfile μ) 0
  · have hslope_raw :=
      hasDerivWithinAt_iff_tendsto_slope.mp (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 0))
    rw [Set.sdiff_singleton_eq_self (lt_irrefl (0 : ℝ))] at hslope_raw
    have hslope :
        Tendsto (fun x : ℝ ↦ x⁻¹ • (radialProfile μ x - radialProfile μ 0))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (deriv (radialProfile μ) 0)) := by
      refine hslope_raw.congr fun x ↦ ?_
      rw [slope_def_field, sub_zero, smul_eq_mul, inv_mul_eq_div]
    have hle0 : deriv (radialProfile μ) 0 ≤ 0 := by
      refine le_of_tendsto hslope (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
      rw [Set.mem_Ioi] at hx
      rw [smul_eq_mul, radialProfile_def, radialProfile_def]
      have hint_x : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ) * x)) μ :=
        integrable_exp_neg_mul hx.le
      have hmono : ∫ s : ℝ≥0, Real.exp (-(s : ℝ) * x) ∂μ ≤
          ∫ s : ℝ≥0, Real.exp (-(s : ℝ) * 0) ∂μ :=
        integral_mono hint_x (by simp) fun s ↦
          Real.exp_le_exp.mpr (by nlinarith [s.coe_nonneg])
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hx.le) (sub_nonpos.mpr hmono)
    have hge_neg : -(∫ s : ℝ≥0, (s : ℝ) ∂μ) ≤ deriv (radialProfile μ) 0 := by
      refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
      rw [Set.mem_Ioi] at hx
      rw [smul_eq_mul, radialProfile_def, radialProfile_def]
      have hint_x : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ) * x)) μ :=
        integrable_exp_neg_mul hx.le
      have hint_1 : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) μ := integrable_const 1
      have hsub :
          (∫ s : ℝ≥0, Real.exp (-(s : ℝ) * x) ∂μ) - (∫ s : ℝ≥0, Real.exp (-(s : ℝ) * 0) ∂μ) =
            ∫ s : ℝ≥0, (Real.exp (-(s : ℝ) * x) - 1) ∂μ := by
        have h0 : (∫ s : ℝ≥0, Real.exp (-(s : ℝ) * 0) ∂μ) = ∫ _ : ℝ≥0, (1 : ℝ) ∂μ := by simp
        rw [h0, ← integral_sub hint_x hint_1]
      rw [hsub, ← integral_const_mul, ← integral_neg]
      refine integral_mono hμ_int.neg ((hint_x.sub hint_1).const_mul x⁻¹) fun s ↦ ?_
      have hexp_ge : -(s : ℝ) * x + 1 ≤ Real.exp (-(s : ℝ) * x) :=
        Real.add_one_le_exp (-(s : ℝ) * x)
      have hmul : x⁻¹ * (-(s : ℝ) * x) ≤ x⁻¹ * (Real.exp (-(s : ℝ) * x) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hx.le)
      have hcancel : x⁻¹ * (-(s : ℝ) * x) = -(s : ℝ) := by
        field_simp [ne_of_gt hx]
      linarith
    rw [abs_of_nonpos hle0]
    linarith
  · rw [deriv_zero_of_not_differentiableAt hdiff, abs_zero]
    exact integral_nonneg fun s ↦ s.coe_nonneg

/-- For every `t ≥ 0`, `|deriv (radialProfile μ) t| ≤ ∫ s : ℝ≥0, (s : ℝ) ∂μ`. -/
theorem abs_deriv_radialProfile_le_integral
    {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ) {t : ℝ} (ht : 0 ≤ t) :
    |deriv (radialProfile μ) t| ≤ ∫ s : ℝ≥0, (s : ℝ) ∂μ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact abs_deriv_radialProfile_zero_le_integral hμ_int
  · rw [(hasDerivAt_radialProfile hμ_int ht_pos).deriv]
    have hint_neg : Integrable (fun s : ℝ≥0 ↦ -(s : ℝ) * Real.exp (-(s : ℝ) * t)) μ :=
      Integrable.mono' hμ_int
        ((continuous_subtype_val.neg).mul
          (Real.continuous_exp.comp
            (continuous_subtype_val.neg.mul continuous_const))).aestronglyMeasurable
        (ae_of_all _ fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg s.coe_nonneg,
            abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-(s : ℝ) * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg])
          nlinarith [s.coe_nonneg])
    calc |∫ s : ℝ≥0, -(s : ℝ) * Real.exp (-(s : ℝ) * t) ∂μ|
        = ‖∫ s : ℝ≥0, -(s : ℝ) * Real.exp (-(s : ℝ) * t) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s : ℝ≥0, ‖-(s : ℝ) * Real.exp (-(s : ℝ) * t)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ≥0, (s : ℝ) ∂μ :=
          integral_mono hint_neg.norm hμ_int fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg s.coe_nonneg,
              abs_of_pos (Real.exp_pos _)]
            have hexp1 : Real.exp (-(s : ℝ) * t) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg])
            nlinarith [s.coe_nonneg]

/-- Nonnegativity of `radialDerivBound μ D`. -/
theorem radialDerivBound_nonneg
    {D : ℝ} {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ) :
    0 ≤ radialDerivBound μ D := by
  have hbdd :
      BddAbove ((fun t : ℝ ↦ |deriv (radialProfile μ) t|) '' Set.Icc 0 (4 * D ^ 2)) := by
    refine ⟨∫ s : ℝ≥0, (s : ℝ) ∂μ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact abs_deriv_radialProfile_le_integral hμ_int ht.1
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (4 * D ^ 2) := ⟨le_rfl, by positivity⟩
  rw [radialDerivBound_def]
  exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, h0_mem, rfl⟩)

/-- For `0 < D`, `radialDerivBound μ D` equals the first moment `∫ s : ℝ≥0, (s : ℝ) ∂μ`. -/
theorem radialDerivBound_eq_integral
    {D : ℝ} (hD : 0 < D) {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ) :
    radialDerivBound μ D = ∫ s : ℝ≥0, (s : ℝ) ∂μ := by
  have hbdd :
      BddAbove ((fun t : ℝ ↦ |deriv (radialProfile μ) t|) '' Set.Icc 0 (4 * D ^ 2)) := by
    refine ⟨∫ s : ℝ≥0, (s : ℝ) ∂μ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact abs_deriv_radialProfile_le_integral hμ_int ht.1
  have hne : ((fun t : ℝ ↦ |deriv (radialProfile μ) t|) '' Set.Icc 0 (4 * D ^ 2)).Nonempty :=
    ⟨|deriv (radialProfile μ) 0|, 0, ⟨le_rfl, by positivity⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [radialDerivBound_def]
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    exact abs_deriv_radialProfile_le_integral hμ_int ht.1
  · have htend :
        Tendsto (fun t : ℝ ↦ ∫ s : ℝ≥0, (s : ℝ) * Real.exp (-(s : ℝ) * t) ∂μ)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ s : ℝ≥0, (s : ℝ) ∂μ)) := by
      have h0_eq :
          (∫ s : ℝ≥0, (s : ℝ) ∂μ) = ∫ s : ℝ≥0, (s : ℝ) * Real.exp (-(s : ℝ) * 0) ∂μ := by
        simp
      rw [h0_eq]
      refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ≥0 ↦ (s : ℝ))
        (eventually_nhdsWithin_of_forall fun t _ ↦
          (continuous_subtype_val.mul
            (Real.continuous_exp.comp
              (continuous_subtype_val.neg.mul continuous_const))).aestronglyMeasurable)
        (eventually_nhdsWithin_of_forall fun t ht ↦ ae_of_all _ fun s ↦ ?_)
        hμ_int
        (ae_of_all _ fun s ↦ ?_)
      · rw [Set.mem_Ioi] at ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg s.coe_nonneg, abs_of_pos (Real.exp_pos _)]
        have hexp1 : Real.exp (-(s : ℝ) * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg])
        nlinarith [s.coe_nonneg]
      · exact ((continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).tendsto 0).mono_left
          nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    have hIoo : Set.Ioo 0 (4 * D ^ 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hIoo] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_mem : t ∈ Set.Icc 0 (4 * D ^ 2) := ⟨ht.1.le, ht.2.le⟩
    have heq_abs :
        ∫ s : ℝ≥0, (s : ℝ) * Real.exp (-(s : ℝ) * t) ∂μ = |deriv (radialProfile μ) t| := by
      rw [(hasDerivAt_radialProfile hμ_int ht_pos).deriv, ← abs_neg, ← integral_neg]
      have hneg :
          (fun s : ℝ≥0 ↦ -(-(s : ℝ) * Real.exp (-(s : ℝ) * t))) =
            fun s : ℝ≥0 ↦ (s : ℝ) * Real.exp (-(s : ℝ) * t) := by
        ext s; ring
      rw [hneg, abs_of_nonneg (integral_nonneg fun s ↦
        mul_nonneg s.coe_nonneg (Real.exp_pos _).le)]
    rw [heq_abs, radialDerivBound_def]
    exact le_csSup hbdd ⟨t, ht_mem, rfl⟩

/-- **Lipschitz regularity of the canonical feature map for radial kernels**: on any compact
subset `W` of a normed space `E` with `Metric.diam W ≤ 2 * D` (`0 ≤ D`), if `μ` is a radial
measure (`IsRadialMeasure μ`) with `s ↦ (s : ℝ)` integrable, then
`‖Φ_W u - Φ_W v‖ ≤ √(2 * radialDerivBound μ D) * ‖u - v‖` for all `u, v ∈ W`. -/
theorem norm_kolmogorovFeature_radialKernel_sub_le
    {E : Type*} [NormedAddCommGroup E]
    {W : Set E} (hW : IsCompact W) {D : ℝ} (hD0 : 0 ≤ D) (hD : Metric.diam W ≤ 2 * D)
    {μ : Measure ℝ≥0} (hμ : IsRadialMeasure μ)
    (hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ)
    (hkW : Matrix.PosSemidef (radialKernel W μ)) (u v : W) :
    ‖hkW.kolmogorovFeature u - hkW.kolmogorovFeature v‖ ≤
      Real.sqrt (2 * radialDerivBound μ D) * ‖(u : E) - (v : E)‖ := by
  have : IsFiniteMeasure μ := ((isRadialMeasure_def μ).mp hμ).1
  have hC_nn : 0 ≤ radialDerivBound μ D := radialDerivBound_nonneg hμ_int
  rcases eq_or_lt_of_le hD0 with rfl | hD_pos
  · have hdist0 : dist (u : E) (v : E) ≤ 0 :=
      (Metric.dist_le_diam_of_mem hW.isBounded u.2 v.2).trans (by linarith)
    have huv0 : ‖(u : E) - (v : E)‖ = 0 :=
      le_antisymm (by rwa [← dist_eq_norm]) (norm_nonneg _)
    have huv_eq : u = v := Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp huv0))
    subst huv_eq
    simp
  · have hC_eq : radialDerivBound μ D = ∫ s : ℝ≥0, (s : ℝ) ∂μ :=
      radialDerivBound_eq_integral hD_pos hμ_int
    let t : ℝ := ‖(u : E) - (v : E)‖ ^ 2
    have ht0 : 0 ≤ t := sq_nonneg _
    have hint_t : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ) * t)) μ :=
      integrable_exp_neg_mul ht0
    have hint_1 : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) μ := integrable_const 1
    have hprof_diff :
        radialProfile μ 0 - radialProfile μ t ≤ (∫ s : ℝ≥0, (s : ℝ) ∂μ) * t := by
      rw [radialProfile_def, radialProfile_def]
      have h0 : (∫ s : ℝ≥0, Real.exp (-(s : ℝ) * 0) ∂μ) = ∫ _ : ℝ≥0, (1 : ℝ) ∂μ := by simp
      rw [h0, ← integral_sub hint_1 hint_t, ← integral_mul_const]
      refine integral_mono (hint_1.sub hint_t) (hμ_int.mul_const t) fun s ↦ ?_
      have hexp_ge : -(s : ℝ) * t + 1 ≤ Real.exp (-(s : ℝ) * t) :=
        Real.add_one_le_exp (-(s : ℝ) * t)
      linarith
    have hnorm_sq :
        ‖hkW.kolmogorovFeature u - hkW.kolmogorovFeature v‖ ^ 2 ≤
          (Real.sqrt (2 * radialDerivBound μ D) * ‖(u : E) - (v : E)‖) ^ 2 := by
      rw [norm_sub_sq_real, hkW.norm_kolmogorovFeature_sq u, hkW.norm_kolmogorovFeature_sq v,
        hkW.inner_kolmogorovFeature u v, RCLike.re_to_real, RCLike.re_to_real,
        radialKernel_def, radialKernel_def, radialKernel_def, sub_self, sub_self, norm_zero,
        sq (0 : ℝ), zero_mul]
      rw [mul_pow, Real.sq_sqrt (by positivity), hC_eq]
      change radialProfile μ 0 - 2 * radialProfile μ t + radialProfile μ 0 ≤
        2 * (∫ s : ℝ≥0, (s : ℝ) ∂μ) * t
      linarith
    calc ‖hkW.kolmogorovFeature u - hkW.kolmogorovFeature v‖
        = Real.sqrt (‖hkW.kolmogorovFeature u - hkW.kolmogorovFeature v‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Real.sqrt (2 * radialDerivBound μ D) * ‖(u : E) - (v : E)‖) ^ 2) :=
          Real.sqrt_le_sqrt hnorm_sq
      _ = Real.sqrt (2 * radialDerivBound μ D) * ‖(u : E) - (v : E)‖ :=
          Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Discrete radial measure `∑' n, (n + 1)⁻² δ_{n + 1}` on `ℝ≥0` having finite total mass
(`π² / 6`) but infinite first moment. -/
noncomputable def radialInfiniteMomentMeasure : Measure ℝ≥0 :=
  Measure.sum fun n : ℕ ↦
    ENNReal.ofReal ((n + 1 : ℝ)⁻¹ ^ 2) • Measure.dirac ((n + 1 : ℝ≥0))

private instance isFiniteMeasure_radialInfiniteMomentMeasure :
    IsFiniteMeasure radialInfiniteMomentMeasure := by
  refine ⟨?_⟩
  rw [radialInfiniteMomentMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hsum_real : Summable fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ ^ 2 := by
    have hbase : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
    refine hbase.congr fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, inv_pow]
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨(n + 1 : ℝ)⁻¹ ^ 2, by positivity⟩
  have hc : Summable c := NNReal.summable_coe.mp hsum_real
  have hle :
      (∑' n : ℕ, (ENNReal.ofReal ((n + 1 : ℝ)⁻¹ ^ 2) •
          Measure.dirac ((n + 1 : ℝ≥0))) Set.univ) ≤
        ((∑' n : ℕ, c n : ℝ≥0) : ℝ≥0∞) := by
    have hterm :
        (fun n : ℕ ↦ (ENNReal.ofReal ((n + 1 : ℝ)⁻¹ ^ 2) •
            Measure.dirac ((n + 1 : ℝ≥0))) Set.univ) =
          fun n : ℕ ↦ (c n : ℝ≥0∞) := by
      ext n
      rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      change ENNReal.ofReal (c n : ℝ) = (c n : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    rw [hterm, tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hsum_cast : (∑ n ∈ s, (c n : ℝ≥0∞)) = ((∑ n ∈ s, c n : ℝ≥0) : ℝ≥0∞) := by
      push_cast; rfl
    rw [hsum_cast]
    exact ENNReal.coe_le_coe.mpr (hc.sum_le_tsum s fun _ _ ↦ zero_le)
  exact lt_of_le_of_lt hle ENNReal.coe_lt_top

/-- Lower bound on the integral of a nonnegative function against `radialInfiniteMomentMeasure` by
its discrete partial sum over `{1, ..., N}`. -/
private theorem sum_range_le_integral_radialInfiniteMomentMeasure
    {f : ℝ≥0 → ℝ} (hf_nn : ∀ s : ℝ≥0, 0 ≤ f s)
    (hf_int : Integrable f radialInfiniteMomentMeasure) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n + 1 : ℝ)⁻¹ ^ 2 * f (n + 1 : ℝ≥0) ≤
      ∫ s : ℝ≥0, f s ∂radialInfiniteMomentMeasure := by
  let μ := radialInfiniteMomentMeasure
  let A : ℕ → Set ℝ≥0 := fun n ↦ {(n + 1 : ℝ≥0)}
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_singleton]
    intro heq
    apply hij
    have heq_real : (i : ℝ) + 1 = (j : ℝ) + 1 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) heq
    have hij_real : (i : ℝ) = (j : ℝ) := by linarith
    exact Nat.cast_injective hij_real
  have hmeas : ∀ n ∈ Finset.range N, MeasurableSet (A n) := fun n _ ↦ measurableSet_singleton _
  have hint_on : ∀ n ∈ Finset.range N, IntegrableOn f (A n) μ := fun _ _ ↦ hf_int.integrableOn
  have hbiUnion := integral_biUnion_finset (Finset.range N) hmeas hdisj hint_on
  have hle_full : ∫ s in ⋃ n ∈ Finset.range N, A n, f s ∂μ ≤ ∫ s : ℝ≥0, f s ∂μ :=
    setIntegral_le_integral hf_int (ae_of_all _ hf_nn)
  have hterm : ∀ n ∈ Finset.range N,
      (n + 1 : ℝ)⁻¹ ^ 2 * f (n + 1 : ℝ≥0) ≤ ∫ s in A n, f s ∂μ := by
    intro n _
    change (n + 1 : ℝ)⁻¹ ^ 2 * f (n + 1 : ℝ≥0) ≤ ∫ s in {(n + 1 : ℝ≥0)}, f s ∂μ
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul]
    have hle_meas : ENNReal.ofReal ((n + 1 : ℝ)⁻¹ ^ 2) ≤ μ {(n + 1 : ℝ≥0)} := by
      have h1 := Measure.le_sum (fun k : ℕ ↦
        ENNReal.ofReal ((k + 1 : ℝ)⁻¹ ^ 2) • Measure.dirac ((k + 1 : ℝ≥0))) n {(n + 1 : ℝ≥0)}
      simpa [μ, radialInfiniteMomentMeasure] using h1
    have hle_toReal :
        (n + 1 : ℝ)⁻¹ ^ 2 ≤ (μ {(n + 1 : ℝ≥0)}).toReal := by
      have hto := ENNReal.toReal_mono (measure_ne_top μ _) hle_meas
      rwa [ENNReal.toReal_ofReal (by positivity)] at hto
    exact mul_le_mul_of_nonneg_right hle_toReal (hf_nn _)
  calc ∑ n ∈ Finset.range N, (n + 1 : ℝ)⁻¹ ^ 2 * f (n + 1 : ℝ≥0)
      ≤ ∑ n ∈ Finset.range N, ∫ s in A n, f s ∂μ := Finset.sum_le_sum hterm
    _ = ∫ s in ⋃ n ∈ Finset.range N, A n, f s ∂μ := hbiUnion.symm
    _ ≤ ∫ s : ℝ≥0, f s ∂μ := hle_full

/-- **Finite first moment counterexample for radial kernels**: `radialInfiniteMomentMeasure` is a
valid radial measure (`IsRadialMeasure`) on `ℝ≥0` whose first moment `s ↦ (s : ℝ)` is not
integrable; consequently the canonical feature map `Φ_W` of `radialKernel W μ` on `W = [0, 1] ⊂ ℝ`
fails to be Lipschitz for every constant `C`. -/
theorem not_lipschitz_radialKernel_of_infinite_firstMoment :
    let μ := radialInfiniteMomentMeasure
    let W : Set ℝ := Set.Icc 0 1
    IsRadialMeasure μ ∧
      ¬ Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ ∧
      ∃ hkW : Matrix.PosSemidef (radialKernel W μ),
        ∀ C : ℝ, ∃ u v : W,
          C * ‖(u : ℝ) - (v : ℝ)‖ < ‖hkW.kolmogorovFeature u - hkW.kolmogorovFeature v‖ := by
  dsimp only
  let μ := radialInfiniteMomentMeasure
  let W : Set ℝ := Set.Icc (0 : ℝ) 1
  have hμ_rad : IsRadialMeasure μ := by
    rw [isRadialMeasure_iff_measure_Ioi_ne_zero]
    intro hzero
    have h1 := Measure.le_sum (fun k : ℕ ↦
      ENNReal.ofReal ((k + 1 : ℝ)⁻¹ ^ 2) • Measure.dirac ((k + 1 : ℝ≥0))) 0 (Set.Ioi 0)
    change _ ≤ μ (Set.Ioi 0) at h1
    rw [hzero, nonpos_iff_eq_zero] at h1
    simp at h1
  have hnot_int : ¬ Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ := by
    intro hint
    have hdiv : Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹ : ℝ)) atTop atTop := by
      simpa only [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
    obtain ⟨N, hN⟩ :=
      Filter.tendsto_atTop_atTop.mp hdiv ((∫ s : ℝ≥0, (s : ℝ) ∂μ) + 1)
    have hN_gt : (∫ s : ℝ≥0, (s : ℝ) ∂μ) + 1 ≤ ∑ n ∈ Finset.range N, (n + 1 : ℝ)⁻¹ := hN N le_rfl
    have hsum_le := sum_range_le_integral_radialInfiniteMomentMeasure
      (fun s ↦ s.coe_nonneg) hint N
    have heq_sum :
        ∑ n ∈ Finset.range N, (n + 1 : ℝ)⁻¹ ^ 2 * ((n + 1 : ℝ≥0) : ℝ) =
          ∑ n ∈ Finset.range N, (n + 1 : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    linarith
  have hW_comp : IsCompact W := isCompact_Icc
  have hkW : Matrix.PosSemidef (radialKernel W μ) :=
    (isUniversalContinuousKernel_radialKernel hW_comp hμ_rad).posSemidef
  refine ⟨hμ_rad, hnot_int, hkW, fun C ↦ ?_⟩
  have hdiv : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹ : ℝ)) atTop atTop := by
    simpa only [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hdiv (C ^ 2 + 1)
  have hN_gt : C ^ 2 + 1 ≤ ∑ n ∈ Finset.range N, (n + 1 : ℝ)⁻¹ := hN N le_rfl
  let v_val : ℝ := 1 / Real.sqrt ((N : ℝ) + 1)
  have hv_pos : 0 < v_val := by dsimp [v_val]; positivity
  have hv_le1 : v_val ≤ 1 := by
    dsimp [v_val]
    rw [div_le_one (by positivity)]
    exact Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
  let u : W := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let v : W := ⟨v_val, ⟨hv_pos.le, hv_le1⟩⟩
  refine ⟨u, v, ?_⟩
  let t : ℝ := v_val ^ 2
  have ht_eq : t = 1 / ((N : ℝ) + 1) := by
    dsimp [t, v_val]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have huv_norm : ‖(u : ℝ) - (v : ℝ)‖ = v_val := by
    change |(0 : ℝ) - v_val| = v_val
    rw [zero_sub, abs_neg, abs_of_pos hv_pos]
  have hint_t : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ) * t)) μ :=
    integrable_exp_neg_mul (sq_nonneg v_val)
  have hint_1 : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) μ := integrable_const 1
  have hf_int : Integrable (fun s : ℝ≥0 ↦ 1 - Real.exp (-(s : ℝ) * t)) μ :=
    hint_1.sub hint_t
  have hf_nn : ∀ s : ℝ≥0, 0 ≤ 1 - Real.exp (-(s : ℝ) * t) := fun s ↦ by
    have h1 : Real.exp (-(s : ℝ) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg, sq_nonneg v_val])
    linarith
  have hsum_le := sum_range_le_integral_radialInfiniteMomentMeasure hf_nn hf_int N
  have hterm_ge : ∀ n ∈ Finset.range N,
      (1 / 2 : ℝ) * t * (n + 1 : ℝ)⁻¹ ≤
        (n + 1 : ℝ)⁻¹ ^ 2 * (1 - Real.exp (-((n + 1 : ℝ≥0) : ℝ) * t)) := by
    intro n hn
    have hn_lt : n < N := Finset.mem_range.mp hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let x : ℝ := ((n : ℝ) + 1) * t
    have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
    have hx_le1 : x ≤ 1 := by
      dsimp [x]
      rw [ht_eq, mul_one_div, div_le_one (by positivity)]
      have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn_lt.le
      linarith
    have hexp_ge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hexp_neg_le : Real.exp (-x) ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg, inv_eq_one_div, one_div]
      exact inv_anti₀ (by positivity) hexp_ge
    have hdiff_ge : x / 2 ≤ 1 - Real.exp (-x) := by
      have h1 : x / (1 + x) ≤ 1 - (1 + x)⁻¹ := by
        have hpos : (0 : ℝ) < 1 + x := by positivity
        field_simp
        linarith
      have h2 : x / 2 ≤ x / (1 + x) :=
        div_le_div_of_nonneg_left hx_nonneg (by positivity) (by linarith)
      linarith
    have hx_eq : -((n + 1 : ℝ≥0) : ℝ) * t = -x := by
      dsimp [x]
      push_cast
      ring
    rw [hx_eq]
    calc (1 / 2 : ℝ) * t * (n + 1 : ℝ)⁻¹
        = (n + 1 : ℝ)⁻¹ ^ 2 * (x / 2) := by dsimp [x]; field_simp
      _ ≤ (n + 1 : ℝ)⁻¹ ^ 2 * (1 - Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
  have hint_diff :
      (1 / 2 : ℝ) * t * ∑ n ∈ Finset.range N, (n + 1 : ℝ)⁻¹ ≤
        ∫ s : ℝ≥0, (1 - Real.exp (-(s : ℝ) * t)) ∂μ := by
    calc (1 / 2 : ℝ) * t * ∑ n ∈ Finset.range N, (n + 1 : ℝ)⁻¹
        = ∑ n ∈ Finset.range N, (1 / 2 : ℝ) * t * (n + 1 : ℝ)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ ∑ n ∈ Finset.range N,
            (n + 1 : ℝ)⁻¹ ^ 2 * (1 - Real.exp (-((n + 1 : ℝ≥0) : ℝ) * t)) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∫ s : ℝ≥0, (1 - Real.exp (-(s : ℝ) * t)) ∂μ := hsum_le
  have hnorm_sq :
      ‖hkW.kolmogorovFeature u - hkW.kolmogorovFeature v‖ ^ 2 =
        2 * ∫ s : ℝ≥0, (1 - Real.exp (-(s : ℝ) * t)) ∂μ := by
    have huu : radialKernel W μ u u = ∫ _ : ℝ≥0, (1 : ℝ) ∂μ := by
      simp [radialKernel_apply]
    have hvv : radialKernel W μ v v = ∫ _ : ℝ≥0, (1 : ℝ) ∂μ := by
      simp [radialKernel_apply]
    have huv_ker : radialKernel W μ u v = ∫ s : ℝ≥0, Real.exp (-(s : ℝ) * t) ∂μ := by
      rw [radialKernel_apply]
      have huv_sq : ‖(u : ℝ) - (v : ℝ)‖ ^ 2 = t := by rw [huv_norm]
      rw [huv_sq]
    rw [norm_sub_sq_real, hkW.norm_kolmogorovFeature_sq u, hkW.norm_kolmogorovFeature_sq v,
      hkW.inner_kolmogorovFeature u v, RCLike.re_to_real, RCLike.re_to_real,
      huu, hvv, huv_ker, integral_sub hint_1 hint_t]
    ring
  have hsq_strict :
      (C * ‖(u : ℝ) - (v : ℝ)‖) ^ 2 < ‖hkW.kolmogorovFeature u - hkW.kolmogorovFeature v‖ ^ 2 := by
    rw [hnorm_sq, mul_pow, huv_norm]
    change C ^ 2 * t < 2 * ∫ s : ℝ≥0, (1 - Real.exp (-(s : ℝ) * t)) ∂μ
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have hstrict : t * C ^ 2 < t * ∑ n ∈ Finset.range N, (n + 1 : ℝ)⁻¹ := by
      have : C ^ 2 < ∑ n ∈ Finset.range N, (n + 1 : ℝ)⁻¹ := by linarith
      exact mul_lt_mul_of_pos_left this ht_pos
    linarith
  exact (abs_lt_of_sq_lt_sq' hsq_strict (norm_nonneg _)).2

end Papers.arxiv_2506_03661

end
