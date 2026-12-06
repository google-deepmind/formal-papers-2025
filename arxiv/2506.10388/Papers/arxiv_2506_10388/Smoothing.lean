module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radoslaw Czaja, Stefanie Sonner, "A
   panoramic view of exponential attractors", arXiv:2506.10388,
   https://arxiv.org/abs/2506.10388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10388.QuasiStability

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Generalized Smoothing and Smoothing Properties for Exponential Attractors

This module formalizes Section 4 (`\label{sec:CE}`, lines 777–839) and Section 5 (`\label{sec:SP}`,
lines 840–934) of R. Czaja and S. Sonner, *A panoramic view of exponential attractors*
(arXiv:2506.10388), uniformly over general time types `𝒯` and scalar fields `{𝕜 : Type*} [RCLike 𝕜]`
(`ℝ` or `ℂ`):
1. Compact linear embeddings (`Papers.arxiv_2506_10388.IsCompactLinearEmbedding`),
   finite-dimensional identity and submodule inclusions
   (`Papers.arxiv_2506_10388.isCompactLinearEmbedding_id`,
   `Papers.arxiv_2506_10388.isCompactLinearEmbedding_subtypeL`), and pullback norm seminorms
   (`Papers.arxiv_2506_10388.pullbackNormSeminorm`).
2. The generalized smoothing property (`Papers.arxiv_2506_10388.HasGeneralizedSmoothingWith`,
   `HasGeneralizedSmoothingOn`), reduction to quasi-stability, and $T$-discrete exponential
   attractors.
3. Type I and Type II smoothing properties (`\label{defn:smooth}`:
   `Papers.arxiv_2506_10388.HasSmoothingTypeIWith`,
   `Papers.arxiv_2506_10388.HasSmoothingTypeIOn`,
   `Papers.arxiv_2506_10388.HasSmoothingTypeIIWith`,
   `Papers.arxiv_2506_10388.HasSmoothingTypeIIOn`), reduction to generalized smoothing,
   quasi-stability, and iterated ball covers, and $T$-discrete
   exponential attractors.
4. Kolmogorov–Tikhomirov $\varepsilon$-capacity (`Papers.arxiv_2506_10388.embeddingCapacity`) and
   $\varepsilon$-entropy (`Papers.arxiv_2506_10388.embeddingEntropy`), change-of-base identity,
   mutual bounds $\mathcal{H}_\varepsilon \le \mathcal{C}_\varepsilon \le
   \mathcal{H}_{\varepsilon / 2}$, and `[Nontrivial]` positive and infinite-dimensional
   `ℓ^∞(ℕ, ℝ)` negative witnesses.

## Main declarations

* `Papers.arxiv_2506_10388.IsCompactLinearEmbedding`,
  `Papers.arxiv_2506_10388.isCompactLinearEmbedding_id`,
  `Papers.arxiv_2506_10388.isCompactLinearEmbedding_subtypeL`,
  `Papers.arxiv_2506_10388.pullbackNormSeminorm`.
* `Papers.arxiv_2506_10388.HasGeneralizedSmoothingWith`,
  `Papers.arxiv_2506_10388.HasGeneralizedSmoothingOn`,
  `Papers.arxiv_2506_10388.HasGeneralizedSmoothingWith.isQuasiStableWith`,
  `Papers.arxiv_2506_10388.HasGeneralizedSmoothingOn.isQuasiStableOn`,
  `Papers.arxiv_2506_10388.hasGeneralizedSmoothingWith_of_norm_sub_le`,
  `Papers.arxiv_2506_10388.isQuasiStableWith_of_norm_sub_le`,
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_hasGeneralizedSmoothingOn`,
  `exists_isDiscreteExponentialAttractor_of_compactEmbedding_norm_le`.
* `Papers.arxiv_2506_10388.HasSmoothingTypeIWith`,
  `Papers.arxiv_2506_10388.HasSmoothingTypeIOn`,
  `Papers.arxiv_2506_10388.HasSmoothingTypeIIWith`,
  `Papers.arxiv_2506_10388.HasSmoothingTypeIIOn`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_of_hasSmoothingTypeIOn`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_of_hasSmoothingTypeIIOn`,
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_hasSmoothingTypeIOn`,
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_hasSmoothingTypeIIOn`.
* `Papers.arxiv_2506_10388.embeddingCapacity`, `Papers.arxiv_2506_10388.embeddingEntropy`,
  `Papers.arxiv_2506_10388.logb_seminormUnitBallCapacity_eq_embeddingCapacity_div`,
  `Papers.arxiv_2506_10388.embeddingEntropy_le_embeddingCapacity`,
  `Papers.arxiv_2506_10388.embeddingCapacity_le_embeddingEntropy_half`.

## Source correspondence

* `Czaja-Sonner.tex`:
  * Section 4, Proposition 4.1 (`\label{prop:czaja}`,
    lines 785–805): `Papers.arxiv_2506_10388.HasGeneralizedSmoothingWith`,
    `Papers.arxiv_2506_10388.HasGeneralizedSmoothingOn`,
    `Papers.arxiv_2506_10388.isQuasiStableWith_of_isCompactOperator`,
    `Papers.arxiv_2506_10388.HasGeneralizedSmoothingWith.isQuasiStableWith`,
    `Papers.arxiv_2506_10388.HasGeneralizedSmoothingOn.isQuasiStableOn`,
    `Papers.arxiv_2506_10388.hasIteratedBallCover_of_hasGeneralizedSmoothingOn`.
  * Section 4, Proposition 4.2 (`\label{prop:czaja_mod}`, lines 809–818) & Theorem 4.3
    (`\label{thm:expattr_CE}`, lines 823–835):
    `Papers.arxiv_2506_10388.hasGeneralizedSmoothingWith_of_norm_sub_le`,
    `Papers.arxiv_2506_10388.hasGeneralizedSmoothingOn_of_norm_sub_le`,
    `Papers.arxiv_2506_10388.isQuasiStableWith_of_norm_sub_le`,
    `Papers.arxiv_2506_10388.isQuasiStableOn_of_norm_sub_le`,
    `exists_isDiscreteExponentialAttractor_of_hasGeneralizedSmoothingOn`,
    `exists_isDiscreteExponentialAttractor_of_compactEmbedding_norm_le`.
  * Section 5, Definition 5.1 (`\label{defn:smooth}`, lines 846–866), Proposition 5.2
    (`\label{prop:smoothqs}`, lines 868–905), & Theorem 5.3 (`\label{thm:expattr_smooth}`,
    lines 909–921): `Papers.arxiv_2506_10388.HasSmoothingTypeIWith`,
    `Papers.arxiv_2506_10388.HasSmoothingTypeIOn`,
    `Papers.arxiv_2506_10388.HasSmoothingTypeIIWith`,
    `Papers.arxiv_2506_10388.HasSmoothingTypeIIOn`,
    `Papers.arxiv_2506_10388.HasSmoothingTypeIWith.hasGeneralizedSmoothingWith`,
    `Papers.arxiv_2506_10388.HasSmoothingTypeIOn.hasGeneralizedSmoothingOn`,
    `Papers.arxiv_2506_10388.HasSmoothingTypeIWith.isQuasiStableWith`,
    `Papers.arxiv_2506_10388.HasSmoothingTypeIOn.isQuasiStableOn`,
    `Papers.arxiv_2506_10388.hasIteratedBallCover_of_hasSmoothingTypeIOn`,
    `Papers.arxiv_2506_10388.HasSmoothingTypeIIWith.hasGeneralizedSmoothingWith`,
    `Papers.arxiv_2506_10388.HasSmoothingTypeIIOn.hasGeneralizedSmoothingOn`,
    `Papers.arxiv_2506_10388.HasSmoothingTypeIIWith.isQuasiStableWith`,
    `Papers.arxiv_2506_10388.HasSmoothingTypeIIOn.isQuasiStableOn`,
    `Papers.arxiv_2506_10388.hasIteratedBallCover_of_hasSmoothingTypeIIOn`,
    `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_hasSmoothingTypeIOn`,
    `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_hasSmoothingTypeIIOn`.
  * Section 5, Remark 5.4 (lines 923–933): `Papers.arxiv_2506_10388.embeddingCapacity`,
    `Papers.arxiv_2506_10388.embeddingEntropy`,
    `Papers.arxiv_2506_10388.logb_seminormUnitBallCapacity_eq_embeddingCapacity_div`,
    `Papers.arxiv_2506_10388.logb_one_div_add_seminormUnitBallCapacity_eq_embeddingCapacity_div`,
    `internalOpenCoveringNumber_image_closedBall_le_seminormUnitBallCapacity`,
    `Papers.arxiv_2506_10388.embeddingEntropy_le_embeddingCapacity`,
    `seminormUnitBallCapacity_le_internalOpenCoveringNumber_image_closedBall_half`,
    `Papers.arxiv_2506_10388.embeddingCapacity_le_embeddingEntropy_half`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology Bornology
open scoped NNReal ENNReal

namespace Papers.arxiv_2506_10388

open Metric Dynamics.Semigroup

/-! ### Compact linear embeddings and pullback norm seminorms -/

section CompactLinearEmbedding

section NontriviallyNormed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {Z Y : Type*}
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A continuous linear map `ι : Z →L[𝕜] Y` between seminormed `𝕜`-spaces is a **compact linear
embedding** if `ι` is injective and a compact operator (`IsCompactOperator (ι : Z → Y)`). -/
def IsCompactLinearEmbedding (ι : Z →L[𝕜] Y) : Prop :=
  Function.Injective ι ∧ IsCompactOperator (ι : Z → Y)
lemma isCompactLinearEmbedding_def :
    IsCompactLinearEmbedding (𝕜 := 𝕜) (Z := Z) (Y := Y) =
      fun (ι : Z →L[𝕜] Y) ↦ Function.Injective ι ∧ IsCompactOperator (ι : Z → Y) := rfl
@[simp, grind =]
lemma isCompactLinearEmbedding_iff {ι : Z →L[𝕜] Y} :
    IsCompactLinearEmbedding ι ↔ Function.Injective ι ∧ IsCompactOperator (ι : Z → Y) := Iff.rfl
lemma IsCompactLinearEmbedding.injective {ι : Z →L[𝕜] Y} (hι : IsCompactLinearEmbedding ι) :
    Function.Injective ι := hι.1
lemma IsCompactLinearEmbedding.isCompactOperator {ι : Z →L[𝕜] Y}
    (hι : IsCompactLinearEmbedding ι) : IsCompactOperator (ι : Z → Y) := hι.2

/-- Pulling back `normSeminorm 𝕜 Y` along a compact linear embedding gives a compact seminorm. -/
theorem IsCompactLinearEmbedding.isCompactSeminorm_comp {ι : Z →L[𝕜] Y}
    (hι : IsCompactLinearEmbedding ι) : IsCompactSeminorm ((normSeminorm 𝕜 Y).comp ι.toLinearMap) :=
  isCompactSeminorm_comp_clm_of_isCompactOperator hι.isCompactOperator

/-- Left-composing a compact linear embedding with an injective CLM preserves compactness. -/
theorem IsCompactLinearEmbedding.comp_of_injective {W : Type*} [SeminormedAddCommGroup W]
    [NormedSpace 𝕜 W] {ι₁ : Z →L[𝕜] Y} (h₁ : IsCompactLinearEmbedding ι₁) {ι₂ : Y →L[𝕜] W}
    (h₂ : Function.Injective ι₂) : IsCompactLinearEmbedding (ι₂.comp ι₁) :=
  ⟨h₂.comp h₁.injective, h₁.isCompactOperator.clm_comp ι₂⟩

/-- Composition of two compact linear embeddings is a compact linear embedding. -/
theorem IsCompactLinearEmbedding.comp {W : Type*} [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
    {ι₁ : Z →L[𝕜] Y} {ι₂ : Y →L[𝕜] W} (h₂ : IsCompactLinearEmbedding ι₂)
    (h₁ : IsCompactLinearEmbedding ι₁) : IsCompactLinearEmbedding (ι₂.comp ι₁) :=
  h₁.comp_of_injective h₂.injective

end NontriviallyNormed

section FiniteDimensional

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Any injective CLM out of a finite-dimensional normed `𝕜`-space is a compact linear embedding. -/
theorem isCompactLinearEmbedding_of_injective {Z Y : Type*} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] [FiniteDimensional 𝕜 Z] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {ι : Z →L[𝕜] Y} (hι : Function.Injective ι) : IsCompactLinearEmbedding ι := by
  have : ProperSpace Z := FiniteDimensional.proper_rclike 𝕜 Z
  exact ⟨hι, (isCompactOperator_iff_image_closedBall_subset_compact ι.toLinearMap zero_lt_one).mpr
    ⟨ι '' Metric.closedBall 0 1, (isCompact_closedBall (0 : Z) 1).image ι.continuous, Subset.rfl⟩⟩

variable (𝕜) in
/-- On a finite-dimensional normed `𝕜`-space `Z`, `ContinuousLinearMap.id 𝕜 Z` is a compact
embedding. -/
theorem isCompactLinearEmbedding_id (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [FiniteDimensional 𝕜 Z] : IsCompactLinearEmbedding (ContinuousLinearMap.id 𝕜 Z) :=
  isCompactLinearEmbedding_of_injective Function.injective_id

/-- For any finite-dimensional submodule `F` of a normed `𝕜`-space `X`, `F.subtypeL : F →L[𝕜] X` is
a compact linear embedding (without requiring completeness of `X`). -/
theorem isCompactLinearEmbedding_subtypeL {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (F : Submodule 𝕜 X) [FiniteDimensional 𝕜 F] : IsCompactLinearEmbedding F.subtypeL :=
  isCompactLinearEmbedding_of_injective Subtype.val_injective

end FiniteDimensional

section PullbackNormSeminorm

variable {𝕜 : Type*} [NormedField 𝕜] {Z Y : Type*}
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The seminorm `z ↦ ‖ι z‖` on `Z` pulling back `normSeminorm 𝕜 Y` along `ι : Z →L[𝕜] Y`. -/
def pullbackNormSeminorm (ι : Z →L[𝕜] Y) : Seminorm 𝕜 Z := (normSeminorm 𝕜 Y).comp ι.toLinearMap
lemma pullbackNormSeminorm_def :
    pullbackNormSeminorm (𝕜 := 𝕜) (Z := Z) (Y := Y) =
      fun ι ↦ (normSeminorm 𝕜 Y).comp ι.toLinearMap := rfl
@[simp, grind =]
lemma pullbackNormSeminorm_apply (ι : Z →L[𝕜] Y) (z : Z) : pullbackNormSeminorm ι z = ‖ι z‖ := rfl

end PullbackNormSeminorm

/-- If `ι : Z →L[𝕜] Y` is a compact operator, `pullbackNormSeminorm ι` is a compact seminorm. -/
theorem isCompactSeminorm_pullbackNormSeminorm_of_isCompactOperator {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {Z Y : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {ι : Z →L[𝕜] Y}
    (hι : IsCompactOperator (ι : Z → Y)) : IsCompactSeminorm (pullbackNormSeminorm ι) :=
  isCompactSeminorm_comp_clm_of_isCompactOperator hι

/-- For every compact linear embedding `ι : Z →L[𝕜] Y`, `pullbackNormSeminorm ι` is compact. -/
theorem IsCompactLinearEmbedding.isCompactSeminorm_pullbackNormSeminorm {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {Z Y : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {ι : Z →L[𝕜] Y}
    (hι : IsCompactLinearEmbedding ι) : IsCompactSeminorm (pullbackNormSeminorm ι) :=
  isCompactSeminorm_pullbackNormSeminorm_of_isCompactOperator hι.isCompactOperator

end CompactLinearEmbedding

/-! ### Generalized smoothing property and compact-embedding quasi-stability -/

section GeneralizedSmoothing

section MetricPhaseSpace

variable {𝒯 V : Type*} [PseudoMetricSpace V] {𝕜 : Type*} [RCLike 𝕜]
  {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- General compact-operator reduction to quasi-stability: if `ι : Z →L[𝕜] Y` is a compact operator,
`M : V → Z` is `κ`-Lipschitz on `B`, and `dist (S T x) (S T y) ≤ η * dist x y + μ * ‖ι(Mx) - ι(My)‖`
on `B` (`η ∈ [0, 1)`, `μ > 0`, `κ > 0`), then `IsQuasiStableWith` holds with compact seminorm
`pullbackNormSeminorm ι`, map `fun x ↦ (μ : 𝕜) • M x`, and parameters `(η, κ * μ)`. -/
theorem isQuasiStableWith_of_isCompactOperator [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} {ι : Z →L[𝕜] Y} {M : V → Z} {η μ κ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hμ : 0 < μ) (hκ : 0 < κ) (hι : IsCompactOperator (ι : Z → Y))
    (hM : ∀ x ∈ B, ∀ y ∈ B, ‖M x - M y‖ ≤ κ * dist x y)
    (hdist : ∀ x ∈ B, ∀ y ∈ B, dist (S T x) (S T y) ≤ η * dist x y + μ * ‖ι (M x) - ι (M y)‖) :
    IsQuasiStableWith S B T (pullbackNormSeminorm ι) (fun x ↦ (μ : 𝕜) • M x) η (κ * μ) := by
  refine isQuasiStableWith_iff.mpr ⟨hη₀, hη₁, mul_pos hκ hμ,
    isCompactSeminorm_pullbackNormSeminorm_of_isCompactOperator hι, fun x hx y hy ↦ ?_,
    fun x hx y hy ↦ ?_⟩
  · rw [← smul_sub, norm_smul, RCLike.norm_ofReal, abs_of_pos hμ]
    exact (mul_le_mul_of_nonneg_left (hM x hx y hy) hμ.le).trans_eq (by ring)
  · refine (hdist x hx y hy).trans_eq ?_
    rw [pullbackNormSeminorm_apply, ← smul_sub, map_smul, map_sub, norm_smul, RCLike.norm_ofReal,
      abs_of_pos hμ]

variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Explicit witness predicate for the **generalized smoothing property** of `S : 𝒯 → V → V` on
`B ⊆ V` at time `T : 𝒯` with compact linear embedding `ι : Z →L[𝕜] Y`, map `M : V → Z`, and
parameters `(η, μ, κ)` (`η ∈ [0, 1)`, `μ > 0`, `κ > 0`). -/
def HasGeneralizedSmoothingWith (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (ι : Z →L[𝕜] Y)
    (M : V → Z) (η μ κ : ℝ) : Prop :=
  0 ≤ η ∧ η < 1 ∧ 0 < μ ∧ 0 < κ ∧ IsCompactLinearEmbedding ι ∧
    (∀ x ∈ B, ∀ y ∈ B, ‖M x - M y‖ ≤ κ * dist x y) ∧
    ∀ x ∈ B, ∀ y ∈ B, dist (S T x) (S T y) ≤ η * dist x y + μ * ‖ι (M x) - ι (M y)‖
lemma hasGeneralizedSmoothingWith_def :
    HasGeneralizedSmoothingWith (𝒯 := 𝒯) (V := V) (𝕜 := 𝕜) (Z := Z) (Y := Y) = fun S B T ι M η μ κ ↦
      0 ≤ η ∧ η < 1 ∧ 0 < μ ∧ 0 < κ ∧ IsCompactLinearEmbedding ι ∧
        (∀ x ∈ B, ∀ y ∈ B, ‖M x - M y‖ ≤ κ * dist x y) ∧
        ∀ x ∈ B, ∀ y ∈ B, dist (S T x) (S T y) ≤ η * dist x y + μ * ‖ι (M x) - ι (M y)‖ := rfl
@[simp, grind =]
lemma hasGeneralizedSmoothingWith_iff {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} {ι : Z →L[𝕜] Y}
    {M : V → Z} {η μ κ : ℝ} :
    HasGeneralizedSmoothingWith S B T ι M η μ κ ↔
      0 ≤ η ∧ η < 1 ∧ 0 < μ ∧ 0 < κ ∧ IsCompactLinearEmbedding ι ∧
        (∀ x ∈ B, ∀ y ∈ B, ‖M x - M y‖ ≤ κ * dist x y) ∧
        ∀ x ∈ B, ∀ y ∈ B, dist (S T x) (S T y) ≤ η * dist x y + μ * ‖ι (M x) - ι (M y)‖ := Iff.rfl

/-- The **generalized smoothing property** of `S : 𝒯 → V → V` on `B ⊆ V` at time `T : 𝒯` with
compact linear embedding `ι : Z →L[𝕜] Y` and parameters `(η, μ, κ)`. -/
def HasGeneralizedSmoothingOn (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (ι : Z →L[𝕜] Y)
    (η μ κ : ℝ) : Prop := ∃ M : V → Z, HasGeneralizedSmoothingWith S B T ι M η μ κ
lemma hasGeneralizedSmoothingOn_def :
    HasGeneralizedSmoothingOn (𝒯 := 𝒯) (V := V) (𝕜 := 𝕜) (Z := Z) (Y := Y) =
      fun S B T ι η μ κ ↦ ∃ M : V → Z, HasGeneralizedSmoothingWith S B T ι M η μ κ := rfl
@[simp, grind =]
lemma hasGeneralizedSmoothingOn_iff {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} {ι : Z →L[𝕜] Y}
    {η μ κ : ℝ} : HasGeneralizedSmoothingOn S B T ι η μ κ ↔
      ∃ M : V → Z, HasGeneralizedSmoothingWith S B T ι M η μ κ := Iff.rfl

section Projections

variable {S : 𝒯 → V → V} {B B₁ B₂ : Set V} {T : 𝒯} {ι : Z →L[𝕜] Y} {M : V → Z} {η μ κ : ℝ}

lemma HasGeneralizedSmoothingWith.eta_nonneg
    (h : HasGeneralizedSmoothingWith S B T ι M η μ κ) : 0 ≤ η := h.1
lemma HasGeneralizedSmoothingWith.eta_lt_one
    (h : HasGeneralizedSmoothingWith S B T ι M η μ κ) : η < 1 := h.2.1
lemma HasGeneralizedSmoothingWith.mu_pos
    (h : HasGeneralizedSmoothingWith S B T ι M η μ κ) : 0 < μ := h.2.2.1
lemma HasGeneralizedSmoothingWith.kappa_pos
    (h : HasGeneralizedSmoothingWith S B T ι M η μ κ) : 0 < κ := h.2.2.2.1
lemma HasGeneralizedSmoothingWith.isCompactLinearEmbedding
    (h : HasGeneralizedSmoothingWith S B T ι M η μ κ) : IsCompactLinearEmbedding ι := h.2.2.2.2.1
lemma HasGeneralizedSmoothingWith.norm_sub_le (h : HasGeneralizedSmoothingWith S B T ι M η μ κ)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) : ‖M x - M y‖ ≤ κ * dist x y := h.2.2.2.2.2.1 x hx y hy
lemma HasGeneralizedSmoothingWith.dist_le (h : HasGeneralizedSmoothingWith S B T ι M η μ κ)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    dist (S T x) (S T y) ≤ η * dist x y + μ * ‖ι (M x) - ι (M y)‖ := h.2.2.2.2.2.2 x hx y hy
lemma HasGeneralizedSmoothingWith.hasGeneralizedSmoothingOn
    (h : HasGeneralizedSmoothingWith S B T ι M η μ κ) : HasGeneralizedSmoothingOn S B T ι η μ κ :=
  ⟨M, h⟩
lemma HasGeneralizedSmoothingWith.mono (h : HasGeneralizedSmoothingWith S B₂ T ι M η μ κ)
    (hsub : B₁ ⊆ B₂) : HasGeneralizedSmoothingWith S B₁ T ι M η μ κ :=
  ⟨h.eta_nonneg, h.eta_lt_one, h.mu_pos, h.kappa_pos, h.isCompactLinearEmbedding,
    fun _ hx _ hy ↦ h.norm_sub_le (hsub hx) (hsub hy),
    fun _ hx _ hy ↦ h.dist_le (hsub hx) (hsub hy)⟩

lemma HasGeneralizedSmoothingOn.eta_nonneg (h : HasGeneralizedSmoothingOn S B T ι η μ κ) : 0 ≤ η :=
  let ⟨_, hm⟩ := h; hm.eta_nonneg
lemma HasGeneralizedSmoothingOn.eta_lt_one (h : HasGeneralizedSmoothingOn S B T ι η μ κ) : η < 1 :=
  let ⟨_, hm⟩ := h; hm.eta_lt_one
lemma HasGeneralizedSmoothingOn.mu_pos (h : HasGeneralizedSmoothingOn S B T ι η μ κ) : 0 < μ :=
  let ⟨_, hm⟩ := h; hm.mu_pos
lemma HasGeneralizedSmoothingOn.kappa_pos (h : HasGeneralizedSmoothingOn S B T ι η μ κ) : 0 < κ :=
  let ⟨_, hm⟩ := h; hm.kappa_pos
lemma HasGeneralizedSmoothingOn.isCompactLinearEmbedding
    (h : HasGeneralizedSmoothingOn S B T ι η μ κ) : IsCompactLinearEmbedding ι :=
  let ⟨_, hm⟩ := h; hm.isCompactLinearEmbedding
lemma HasGeneralizedSmoothingOn.mono (h : HasGeneralizedSmoothingOn S B₂ T ι η μ κ)
    (hsub : B₁ ⊆ B₂) : HasGeneralizedSmoothingOn S B₁ T ι η μ κ :=
  let ⟨M, hm⟩ := h; ⟨M, hm.mono hsub⟩

/-- **Generalized smoothing implies quasi-stability (explicit witness)** with compact seminorm
`pullbackNormSeminorm ι`, map `fun x ↦ (μ : 𝕜) • M x`, and parameters `(η, κ * μ)`. -/
theorem HasGeneralizedSmoothingWith.isQuasiStableWith
    (h : HasGeneralizedSmoothingWith S B T ι M η μ κ) :
    IsQuasiStableWith S B T (pullbackNormSeminorm ι) (fun x ↦ (μ : 𝕜) • M x) η (κ * μ) :=
  isQuasiStableWith_of_isCompactOperator h.eta_nonneg h.eta_lt_one h.mu_pos h.kappa_pos
    h.isCompactLinearEmbedding.isCompactOperator (fun _ hx _ hy ↦ h.norm_sub_le hx hy)
    (fun _ hx _ hy ↦ h.dist_le hx hy)

/-- **Generalized smoothing implies quasi-stability** with parameters `(η, κ * μ)`. -/
theorem HasGeneralizedSmoothingOn.isQuasiStableOn (h : HasGeneralizedSmoothingOn S B T ι η μ κ) :
    IsQuasiStableOn S B T (pullbackNormSeminorm ι) η (κ * μ) :=
  let ⟨_, hm⟩ := h; hm.isQuasiStableWith.isQuasiStableOn

end Projections

/-- Iterated open-ball covering bound under `HasGeneralizedSmoothingOn` on any bounded
`S(T)`-positively invariant subset `B` (including `B = ∅`). -/
theorem hasIteratedBallCover_of_hasGeneralizedSmoothingOn [AddMonoid 𝒯] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) {B : Set V} (hB_bdd : IsBounded B)
    {T : 𝒯} (hB_inv : S T '' B ⊆ B) {ι : Z →L[𝕜] Y} {η μ κ : ℝ}
    (hgs : HasGeneralizedSmoothingOn S B T ι η μ κ) {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1 (η + σ)
      (seminormUnitBallCapacity (pullbackNormSeminorm ι) (σ / (2 * μ * κ))) := by
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · have hq : η + σ ∈ Set.Ioo 0 1 :=
      ⟨by linarith [hgs.eta_nonneg, hσ.1], by linarith [hgs.eta_lt_one, hσ.2]⟩
    have hh : 1 ≤ (seminormUnitBallCapacity (pullbackNormSeminorm ι) (σ / (2 * μ * κ)) : ℝ) := by
      exact_mod_cast one_le_seminormUnitBallCapacity
        hgs.isCompactLinearEmbedding.isCompactSeminorm_pullbackNormSeminorm
        (div_pos hσ.1 (mul_pos (mul_pos two_pos hgs.mu_pos) hgs.kappa_pos))
    have hmax_pos : 0 < max (Metric.diam (∅ : Set V)) 1 := zero_lt_one.trans_le (le_max_right _ _)
    exact hasIteratedBallCover_iff.mpr ⟨by positivity, zero_lt_one, hq, hh, fun k _ ↦ by simp⟩
  · have hcov :=
      hasIteratedBallCover_of_isQuasiStableOn hS hB_ne hB_bdd hB_inv hgs.isQuasiStableOn hσ
    rwa [show 2 * (κ * μ) = 2 * μ * κ by ring] at hcov

end MetricPhaseSpace

section NormedSubset

variable {𝒯 : Type*} {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {V : Set X} {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} {ι : X →L[𝕜] Y} {η κ : ℝ}

/-- **Compact-embedding difference estimate implies generalized smoothing** (`Z = X`, `μ = 1`). -/
theorem hasGeneralizedSmoothingWith_of_norm_sub_le (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hκ : 0 < κ)
    (hι : IsCompactLinearEmbedding ι) (hS_le : ∀ x ∈ B, ∀ y ∈ B,
      ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖ + κ * ‖ι (x : X) - ι (y : X)‖) :
    HasGeneralizedSmoothingWith S B T ι (fun v : V ↦ (κ : 𝕜) • (v : X)) η 1 κ := by
  refine ⟨hη₀, hη₁, zero_lt_one, hκ, hι, fun x _ y _ ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [← smul_sub, norm_smul, RCLike.norm_ofReal, abs_of_pos hκ, Subtype.dist_eq, dist_eq_norm]
  · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, one_mul, map_smul, map_smul,
      ← smul_sub, norm_smul, RCLike.norm_ofReal, abs_of_pos hκ]
    exact hS_le x hx y hy

/-- Existential counterpart of `hasGeneralizedSmoothingWith_of_norm_sub_le`. -/
theorem hasGeneralizedSmoothingOn_of_norm_sub_le (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hκ : 0 < κ)
    (hι : IsCompactLinearEmbedding ι) (hS_le : ∀ x ∈ B, ∀ y ∈ B,
      ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖ + κ * ‖ι (x : X) - ι (y : X)‖) :
    HasGeneralizedSmoothingOn S B T ι η 1 κ :=
  (hasGeneralizedSmoothingWith_of_norm_sub_le hη₀ hη₁ hκ hι hS_le).hasGeneralizedSmoothingOn

/-- **Compact-embedding difference estimate implies quasi-stability (explicit witness)**. -/
theorem isQuasiStableWith_of_norm_sub_le (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hκ : 0 < κ)
    (hι : IsCompactLinearEmbedding ι) (hS_le : ∀ x ∈ B, ∀ y ∈ B,
      ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖ + κ * ‖ι (x : X) - ι (y : X)‖) :
    IsQuasiStableWith S B T (pullbackNormSeminorm ι) (fun v : V ↦ (κ : 𝕜) • (v : X)) η κ := by
  simpa using (hasGeneralizedSmoothingWith_of_norm_sub_le hη₀ hη₁ hκ hι hS_le).isQuasiStableWith

/-- Existential quasi-stability counterpart of `isQuasiStableWith_of_norm_sub_le`. -/
theorem isQuasiStableOn_of_norm_sub_le (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hκ : 0 < κ)
    (hι : IsCompactLinearEmbedding ι) (hS_le : ∀ x ∈ B, ∀ y ∈ B,
      ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖ + κ * ‖ι (x : X) - ι (y : X)‖) :
    IsQuasiStableOn S B T (pullbackNormSeminorm ι) η κ :=
  (isQuasiStableWith_of_norm_sub_le hη₀ hη₁ hκ hι hS_le).isQuasiStableOn

end NormedSubset

section DiscreteExponentialAttractor

variable {𝒯 : Type*} [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯]
  [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ]
  [SMulPosMono 𝒯 ℝ] [SMulPosStrictMono 𝒯 ℝ] {𝕜 : Type*} [RCLike 𝕜]

/-- **$T$-discrete exponential attractor existence under the generalized smoothing property** on a
nonempty closed subset `V` of a Banach space `X` (`T > 0`, `σ ∈ (0, 1 - η)`). -/
theorem exists_isDiscreteExponentialAttractor_of_hasGeneralizedSmoothingOn {X Z Y : Type*}
    [NormedAddCommGroup X] [CompleteSpace X] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {V : Set X} (hV_ne : V.Nonempty) (hV_cl : IsClosed V)
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T) {B₀ : Set V}
    (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    (hcl_or : IsAsymptoticallyClosed S ∨ IsClosed B₀) {ι : Z →L[𝕜] Y} {η μ κ : ℝ}
    (hgs : HasGeneralizedSmoothingOn S B₀ T ι η μ κ) {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ M₀ : Set V, IsDiscreteExponentialAttractor S T M₀ ∧ M₀ ⊆ B₀ ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / (η + σ))
        (seminormUnitBallCapacity (pullbackNormSeminorm ι) (σ / (2 * μ * κ))) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T • (1 : ℝ)) → ExponentiallyAttractsAt S ξ M₀) ∧
      (IsAsymptoticallyClosed S → ∃ A : Set V, IsGlobalAttractorSemigroup S A ∧ A ⊆ M₀ ∧
        Metric.realUpperBoxDim A ≤ Real.logb (1 / (η + σ))
          (seminormUnitBallCapacity (pullbackNormSeminorm ι) (σ / (2 * μ * κ)))) := by
  have : Nonempty V := hV_ne.to_subtype
  have : CompleteSpace V := hV_cl.isComplete.completeSpace_coe
  have hex := exists_isDiscreteExponentialAttractor_of_isQuasiStableOn_or_isClosed
    hS hT hB₀_bdd hB₀_abs hcl_or hgs.isQuasiStableOn hσ
  rwa [show 2 * (κ * μ) = 2 * μ * κ by ring] at hex

/-- **$T$-discrete exponential attractor existence under a compact-embedding difference estimate**
on a nonempty closed subset `V` of a Banach space `X` (`T > 0`, `σ ∈ (0, 1 - η)`). -/
theorem exists_isDiscreteExponentialAttractor_of_compactEmbedding_norm_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {V : Set X} (hV_ne : V.Nonempty) (hV_cl : IsClosed V) {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T) {B₀ : Set V} (hB₀_bdd : IsBounded B₀)
    (hB₀_abs : IsAbsorbingSemigroup S B₀) (hcl_or : IsAsymptoticallyClosed S ∨ IsClosed B₀)
    {ι : X →L[𝕜] Y} (hι : IsCompactLinearEmbedding ι) {η κ : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hκ : 0 < κ) (hS_le : ∀ x ∈ B₀, ∀ y ∈ B₀,
      ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖ + κ * ‖ι (x : X) - ι (y : X)‖)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ M₀ : Set V, IsDiscreteExponentialAttractor S T M₀ ∧ M₀ ⊆ B₀ ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / (η + σ))
        (seminormUnitBallCapacity (pullbackNormSeminorm ι) (σ / (2 * κ))) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T • (1 : ℝ)) → ExponentiallyAttractsAt S ξ M₀) ∧
      (IsAsymptoticallyClosed S → ∃ A : Set V, IsGlobalAttractorSemigroup S A ∧ A ⊆ M₀ ∧
        Metric.realUpperBoxDim A ≤ Real.logb (1 / (η + σ))
          (seminormUnitBallCapacity (pullbackNormSeminorm ι) (σ / (2 * κ)))) := by
  have : Nonempty V := hV_ne.to_subtype
  have : CompleteSpace V := hV_cl.isComplete.completeSpace_coe
  exact exists_isDiscreteExponentialAttractor_of_isQuasiStableOn_or_isClosed
    hS hT hB₀_bdd hB₀_abs hcl_or (isQuasiStableOn_of_norm_sub_le hη₀ hη₁ hκ hι hS_le) hσ

end DiscreteExponentialAttractor

end GeneralizedSmoothing

/-! ### Smoothing properties (Type I and Type II) and exponential attractors -/

section SmoothingProperty

section TypeI

variable {𝒯 : Type*} {𝕜 : Type*} [RCLike 𝕜] {X Z : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {V : Set X}

/-- Explicit witness predicate for the **Type I smoothing property** of `S : 𝒯 → V → V` on `B ⊆ V`
at time `T : 𝒯`: `S T x = C x + ι (M x)` on `B`, where `ι : Z →L[𝕜] X` is a compact linear embedding
into `X`, `C : V → X` is an `η`-contraction (`η ∈ [0, 1)`), and `M : V → Z` is `κ`-Lipschitz
(`κ > 0`) on `B`. -/
def HasSmoothingTypeIWith (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (ι : Z →L[𝕜] X)
    (C : V → X) (M : V → Z) (η κ : ℝ) : Prop :=
  0 ≤ η ∧ η < 1 ∧ 0 < κ ∧ IsCompactLinearEmbedding ι ∧
    (∀ x ∈ B, (S T x : X) = C x + ι (M x)) ∧
    (∀ x ∈ B, ∀ y ∈ B, ‖C x - C y‖ ≤ η * ‖(x : X) - (y : X)‖) ∧
    ∀ x ∈ B, ∀ y ∈ B, ‖M x - M y‖ ≤ κ * ‖(x : X) - (y : X)‖
lemma hasSmoothingTypeIWith_def :
    HasSmoothingTypeIWith (𝒯 := 𝒯) (𝕜 := 𝕜) (X := X) (Z := Z) (V := V) =
      fun (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (ι : Z →L[𝕜] X) (C : V → X) (M : V → Z) η κ ↦
        0 ≤ η ∧ η < 1 ∧ 0 < κ ∧ IsCompactLinearEmbedding ι ∧
          (∀ x ∈ B, (S T x : X) = C x + ι (M x)) ∧
          (∀ x ∈ B, ∀ y ∈ B, ‖C x - C y‖ ≤ η * ‖(x : X) - (y : X)‖) ∧
          ∀ x ∈ B, ∀ y ∈ B, ‖M x - M y‖ ≤ κ * ‖(x : X) - (y : X)‖ := rfl
@[simp, grind =]
lemma hasSmoothingTypeIWith_iff {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} {ι : Z →L[𝕜] X}
    {C : V → X} {M : V → Z} {η κ : ℝ} :
    HasSmoothingTypeIWith S B T ι C M η κ ↔
      0 ≤ η ∧ η < 1 ∧ 0 < κ ∧ IsCompactLinearEmbedding ι ∧
        (∀ x ∈ B, (S T x : X) = C x + ι (M x)) ∧
        (∀ x ∈ B, ∀ y ∈ B, ‖C x - C y‖ ≤ η * ‖(x : X) - (y : X)‖) ∧
        ∀ x ∈ B, ∀ y ∈ B, ‖M x - M y‖ ≤ κ * ‖(x : X) - (y : X)‖ := Iff.rfl

/-- The **Type I smoothing property** of `S : 𝒯 → V → V` on `B ⊆ V` at time `T : 𝒯` with compact
linear embedding `ι : Z →L[𝕜] X` and parameters `(η, κ)`. -/
def HasSmoothingTypeIOn (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (ι : Z →L[𝕜] X) (η κ : ℝ) : Prop :=
  ∃ (C : V → X) (M : V → Z), HasSmoothingTypeIWith S B T ι C M η κ
lemma hasSmoothingTypeIOn_def :
    HasSmoothingTypeIOn (𝒯 := 𝒯) (𝕜 := 𝕜) (X := X) (Z := Z) (V := V) =
      fun S B T ι η κ ↦ ∃ (C : V → X) (M : V → Z), HasSmoothingTypeIWith S B T ι C M η κ := rfl
@[simp, grind =]
lemma hasSmoothingTypeIOn_iff {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} {ι : Z →L[𝕜] X} {η κ : ℝ} :
    HasSmoothingTypeIOn S B T ι η κ ↔
      ∃ (C : V → X) (M : V → Z), HasSmoothingTypeIWith S B T ι C M η κ := Iff.rfl

section Projections

variable {S : 𝒯 → V → V} {B B₁ B₂ : Set V} {T : 𝒯} {ι : Z →L[𝕜] X} {C : V → X} {M : V → Z}
  {η κ : ℝ}

lemma HasSmoothingTypeIWith.eta_nonneg (h : HasSmoothingTypeIWith S B T ι C M η κ) : 0 ≤ η := h.1
lemma HasSmoothingTypeIWith.eta_lt_one (h : HasSmoothingTypeIWith S B T ι C M η κ) : η < 1 := h.2.1
lemma HasSmoothingTypeIWith.kappa_pos (h : HasSmoothingTypeIWith S B T ι C M η κ) : 0 < κ := h.2.2.1
lemma HasSmoothingTypeIWith.isCompactLinearEmbedding
    (h : HasSmoothingTypeIWith S B T ι C M η κ) : IsCompactLinearEmbedding ι := h.2.2.2.1
lemma HasSmoothingTypeIWith.decomp (h : HasSmoothingTypeIWith S B T ι C M η κ)
    {x : V} (hx : x ∈ B) : (S T x : X) = C x + ι (M x) := h.2.2.2.2.1 x hx
lemma HasSmoothingTypeIWith.norm_contraction_sub_le
    (h : HasSmoothingTypeIWith S B T ι C M η κ) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖C x - C y‖ ≤ η * ‖(x : X) - (y : X)‖ := h.2.2.2.2.2.1 x hx y hy
lemma HasSmoothingTypeIWith.norm_smooth_sub_le
    (h : HasSmoothingTypeIWith S B T ι C M η κ) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖M x - M y‖ ≤ κ * ‖(x : X) - (y : X)‖ := h.2.2.2.2.2.2 x hx y hy
lemma HasSmoothingTypeIWith.hasSmoothingTypeIOn
    (h : HasSmoothingTypeIWith S B T ι C M η κ) : HasSmoothingTypeIOn S B T ι η κ := ⟨C, M, h⟩
lemma HasSmoothingTypeIWith.mono (h : HasSmoothingTypeIWith S B₂ T ι C M η κ) (hsub : B₁ ⊆ B₂) :
    HasSmoothingTypeIWith S B₁ T ι C M η κ :=
  ⟨h.eta_nonneg, h.eta_lt_one, h.kappa_pos, h.isCompactLinearEmbedding,
    fun _ hx ↦ h.decomp (hsub hx),
    fun _ hx _ hy ↦ h.norm_contraction_sub_le (hsub hx) (hsub hy),
    fun _ hx _ hy ↦ h.norm_smooth_sub_le (hsub hx) (hsub hy)⟩
lemma HasSmoothingTypeIOn.eta_nonneg (h : HasSmoothingTypeIOn S B T ι η κ) : 0 ≤ η :=
  let ⟨_, _, hm⟩ := h; hm.eta_nonneg
lemma HasSmoothingTypeIOn.eta_lt_one (h : HasSmoothingTypeIOn S B T ι η κ) : η < 1 :=
  let ⟨_, _, hm⟩ := h; hm.eta_lt_one
lemma HasSmoothingTypeIOn.kappa_pos (h : HasSmoothingTypeIOn S B T ι η κ) : 0 < κ :=
  let ⟨_, _, hm⟩ := h; hm.kappa_pos
lemma HasSmoothingTypeIOn.isCompactLinearEmbedding (h : HasSmoothingTypeIOn S B T ι η κ) :
    IsCompactLinearEmbedding ι := let ⟨_, _, hm⟩ := h; hm.isCompactLinearEmbedding
lemma HasSmoothingTypeIOn.mono (h : HasSmoothingTypeIOn S B₂ T ι η κ) (hsub : B₁ ⊆ B₂) :
    HasSmoothingTypeIOn S B₁ T ι η κ := let ⟨C, M, hm⟩ := h; ⟨C, M, hm.mono hsub⟩

/-- **Type I smoothing implies generalized smoothing (explicit witness)** (`μ = 1`). -/
theorem HasSmoothingTypeIWith.hasGeneralizedSmoothingWith
    (h : HasSmoothingTypeIWith S B T ι C M η κ) : HasGeneralizedSmoothingWith S B T ι M η 1 κ := by
  refine ⟨h.eta_nonneg, h.eta_lt_one, zero_lt_one, h.kappa_pos, h.isCompactLinearEmbedding,
    fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [Subtype.dist_eq, dist_eq_norm]; exact h.norm_smooth_sub_le hx hy
  · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, h.decomp hx, h.decomp hy,
      add_sub_add_comm, one_mul]
    exact (norm_add_le _ _).trans (add_le_add_left (h.norm_contraction_sub_le hx hy) _)

/-- **Type I smoothing implies generalized smoothing** (`HasGeneralizedSmoothingOn S B T ι η 1 κ`).
-/
theorem HasSmoothingTypeIOn.hasGeneralizedSmoothingOn (h : HasSmoothingTypeIOn S B T ι η κ) :
    HasGeneralizedSmoothingOn S B T ι η 1 κ :=
  let ⟨_, _, hm⟩ := h; hm.hasGeneralizedSmoothingWith.hasGeneralizedSmoothingOn

/-- **Type I smoothing implies quasi-stability (explicit witness)** with `(η, κ)`. -/
theorem HasSmoothingTypeIWith.isQuasiStableWith (h : HasSmoothingTypeIWith S B T ι C M η κ) :
    IsQuasiStableWith S B T (pullbackNormSeminorm ι) M η κ := by
  simpa using h.hasGeneralizedSmoothingWith.isQuasiStableWith

/-- **Type I smoothing implies quasi-stability** with parameters `(η, κ)`. -/
theorem HasSmoothingTypeIOn.isQuasiStableOn (h : HasSmoothingTypeIOn S B T ι η κ) :
    IsQuasiStableOn S B T (pullbackNormSeminorm ι) η κ :=
  let ⟨_, _, hm⟩ := h; hm.isQuasiStableWith.isQuasiStableOn

end Projections

/-- **Iterated open-ball covering theorem under Type I smoothing** on a bounded
`S(T)`-positively invariant subset `B` (including `B = ∅`). -/
theorem hasIteratedBallCover_of_hasSmoothingTypeIOn [AddMonoid 𝒯] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) {B : Set V} (hB_bdd : IsBounded B)
    {T : 𝒯} (hB_inv : S T '' B ⊆ B) {ι : Z →L[𝕜] X} {η κ : ℝ}
    (hsm : HasSmoothingTypeIOn S B T ι η κ) {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1 (η + σ)
      (seminormUnitBallCapacity (pullbackNormSeminorm ι) (σ / (2 * κ))) := by
  simpa only [mul_one] using
    hasIteratedBallCover_of_hasGeneralizedSmoothingOn hS hB_bdd hB_inv hsm.hasGeneralizedSmoothingOn
      hσ

end TypeI

section TypeII

variable {𝒯 : Type*} {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {V : Set X}

/-- Explicit witness predicate for the **Type II smoothing property** of `S : 𝒯 → V → V` on `B ⊆ V`
at time `T : 𝒯`: `S T x = C x + M x` on `B`, where `ι : X →L[𝕜] Y` is a compact linear embedding,
`C : V → X` is an `η`-contraction (`η ∈ [0, 1)`), and `‖M x - M y‖ ≤ κ * ‖ι x - ι y‖` (`κ > 0`). -/
def HasSmoothingTypeIIWith (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (ι : X →L[𝕜] Y)
    (C M : V → X) (η κ : ℝ) : Prop :=
  0 ≤ η ∧ η < 1 ∧ 0 < κ ∧ IsCompactLinearEmbedding ι ∧
    (∀ x ∈ B, (S T x : X) = C x + M x) ∧
    (∀ x ∈ B, ∀ y ∈ B, ‖C x - C y‖ ≤ η * ‖(x : X) - (y : X)‖) ∧
    ∀ x ∈ B, ∀ y ∈ B, ‖M x - M y‖ ≤ κ * ‖ι (x : X) - ι (y : X)‖
lemma hasSmoothingTypeIIWith_def :
    HasSmoothingTypeIIWith (𝒯 := 𝒯) (𝕜 := 𝕜) (X := X) (Y := Y) (V := V) =
      fun (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (ι : X →L[𝕜] Y) (C M : V → X) η κ ↦
        0 ≤ η ∧ η < 1 ∧ 0 < κ ∧ IsCompactLinearEmbedding ι ∧
          (∀ x ∈ B, (S T x : X) = C x + M x) ∧
          (∀ x ∈ B, ∀ y ∈ B, ‖C x - C y‖ ≤ η * ‖(x : X) - (y : X)‖) ∧
          ∀ x ∈ B, ∀ y ∈ B, ‖M x - M y‖ ≤ κ * ‖ι (x : X) - ι (y : X)‖ := rfl
@[simp, grind =]
lemma hasSmoothingTypeIIWith_iff {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} {ι : X →L[𝕜] Y}
    {C M : V → X} {η κ : ℝ} :
    HasSmoothingTypeIIWith S B T ι C M η κ ↔
      0 ≤ η ∧ η < 1 ∧ 0 < κ ∧ IsCompactLinearEmbedding ι ∧
        (∀ x ∈ B, (S T x : X) = C x + M x) ∧
        (∀ x ∈ B, ∀ y ∈ B, ‖C x - C y‖ ≤ η * ‖(x : X) - (y : X)‖) ∧
        ∀ x ∈ B, ∀ y ∈ B, ‖M x - M y‖ ≤ κ * ‖ι (x : X) - ι (y : X)‖ := Iff.rfl

/-- The **Type II smoothing property** of `S : 𝒯 → V → V` on `B ⊆ V` at time `T : 𝒯` with compact
linear embedding `ι : X →L[𝕜] Y` and parameters `(η, κ)`. -/
def HasSmoothingTypeIIOn (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (ι : X →L[𝕜] Y) (η κ : ℝ) : Prop :=
  ∃ C M : V → X, HasSmoothingTypeIIWith S B T ι C M η κ
lemma hasSmoothingTypeIIOn_def :
    HasSmoothingTypeIIOn (𝒯 := 𝒯) (𝕜 := 𝕜) (X := X) (Y := Y) (V := V) =
      fun S B T ι η κ ↦ ∃ C M : V → X, HasSmoothingTypeIIWith S B T ι C M η κ := rfl
@[simp, grind =]
lemma hasSmoothingTypeIIOn_iff {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} {ι : X →L[𝕜] Y} {η κ : ℝ} :
    HasSmoothingTypeIIOn S B T ι η κ ↔ ∃ C M : V → X, HasSmoothingTypeIIWith S B T ι C M η κ :=
  Iff.rfl

section Projections

variable {S : 𝒯 → V → V} {B B₁ B₂ : Set V} {T : 𝒯} {ι : X →L[𝕜] Y} {C M : V → X} {η κ : ℝ}

lemma HasSmoothingTypeIIWith.eta_nonneg (h : HasSmoothingTypeIIWith S B T ι C M η κ) : 0 ≤ η := h.1
lemma HasSmoothingTypeIIWith.eta_lt_one (h : HasSmoothingTypeIIWith S B T ι C M η κ) : η < 1 :=
  h.2.1
lemma HasSmoothingTypeIIWith.kappa_pos (h : HasSmoothingTypeIIWith S B T ι C M η κ) : 0 < κ :=
  h.2.2.1
lemma HasSmoothingTypeIIWith.isCompactLinearEmbedding
    (h : HasSmoothingTypeIIWith S B T ι C M η κ) : IsCompactLinearEmbedding ι := h.2.2.2.1
lemma HasSmoothingTypeIIWith.decomp (h : HasSmoothingTypeIIWith S B T ι C M η κ)
    {x : V} (hx : x ∈ B) : (S T x : X) = C x + M x := h.2.2.2.2.1 x hx
lemma HasSmoothingTypeIIWith.norm_contraction_sub_le
    (h : HasSmoothingTypeIIWith S B T ι C M η κ) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖C x - C y‖ ≤ η * ‖(x : X) - (y : X)‖ := h.2.2.2.2.2.1 x hx y hy
lemma HasSmoothingTypeIIWith.norm_smooth_sub_le
    (h : HasSmoothingTypeIIWith S B T ι C M η κ) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖M x - M y‖ ≤ κ * ‖ι (x : X) - ι (y : X)‖ := h.2.2.2.2.2.2 x hx y hy
lemma HasSmoothingTypeIIWith.hasSmoothingTypeIIOn
    (h : HasSmoothingTypeIIWith S B T ι C M η κ) : HasSmoothingTypeIIOn S B T ι η κ := ⟨C, M, h⟩
lemma HasSmoothingTypeIIWith.mono (h : HasSmoothingTypeIIWith S B₂ T ι C M η κ) (hsub : B₁ ⊆ B₂) :
    HasSmoothingTypeIIWith S B₁ T ι C M η κ :=
  ⟨h.eta_nonneg, h.eta_lt_one, h.kappa_pos, h.isCompactLinearEmbedding,
    fun _ hx ↦ h.decomp (hsub hx),
    fun _ hx _ hy ↦ h.norm_contraction_sub_le (hsub hx) (hsub hy),
    fun _ hx _ hy ↦ h.norm_smooth_sub_le (hsub hx) (hsub hy)⟩
lemma HasSmoothingTypeIIOn.eta_nonneg (h : HasSmoothingTypeIIOn S B T ι η κ) : 0 ≤ η :=
  let ⟨_, _, hm⟩ := h; hm.eta_nonneg
lemma HasSmoothingTypeIIOn.eta_lt_one (h : HasSmoothingTypeIIOn S B T ι η κ) : η < 1 :=
  let ⟨_, _, hm⟩ := h; hm.eta_lt_one
lemma HasSmoothingTypeIIOn.kappa_pos (h : HasSmoothingTypeIIOn S B T ι η κ) : 0 < κ :=
  let ⟨_, _, hm⟩ := h; hm.kappa_pos
lemma HasSmoothingTypeIIOn.isCompactLinearEmbedding (h : HasSmoothingTypeIIOn S B T ι η κ) :
    IsCompactLinearEmbedding ι := let ⟨_, _, hm⟩ := h; hm.isCompactLinearEmbedding
lemma HasSmoothingTypeIIOn.mono (h : HasSmoothingTypeIIOn S B₂ T ι η κ) (hsub : B₁ ⊆ B₂) :
    HasSmoothingTypeIIOn S B₁ T ι η κ := let ⟨C, M, hm⟩ := h; ⟨C, M, hm.mono hsub⟩

/-- **Type II smoothing implies generalized smoothing (explicit witness)** (`μ = 1`). -/
theorem HasSmoothingTypeIIWith.hasGeneralizedSmoothingWith
    (h : HasSmoothingTypeIIWith S B T ι C M η κ) :
    HasGeneralizedSmoothingWith S B T ι (fun v : V ↦ (κ : 𝕜) • (v : X)) η 1 κ :=
  hasGeneralizedSmoothingWith_of_norm_sub_le h.eta_nonneg h.eta_lt_one h.kappa_pos
    h.isCompactLinearEmbedding fun x hx y hy ↦ by
      rw [h.decomp hx, h.decomp hy, add_sub_add_comm]
      exact (norm_add_le _ _).trans
        (add_le_add (h.norm_contraction_sub_le hx hy) (h.norm_smooth_sub_le hx hy))

/-- **Type II smoothing implies generalized smoothing** (`HasGeneralizedSmoothingOn S B T ι η 1 κ`).
-/
theorem HasSmoothingTypeIIOn.hasGeneralizedSmoothingOn (h : HasSmoothingTypeIIOn S B T ι η κ) :
    HasGeneralizedSmoothingOn S B T ι η 1 κ :=
  let ⟨_, _, hm⟩ := h; hm.hasGeneralizedSmoothingWith.hasGeneralizedSmoothingOn

/-- **Type II smoothing implies quasi-stability (explicit witness)** with `(η, κ)`. -/
theorem HasSmoothingTypeIIWith.isQuasiStableWith (h : HasSmoothingTypeIIWith S B T ι C M η κ) :
    IsQuasiStableWith S B T (pullbackNormSeminorm ι) (fun v : V ↦ (κ : 𝕜) • (v : X)) η κ := by
  simpa using h.hasGeneralizedSmoothingWith.isQuasiStableWith

/-- **Type II smoothing implies quasi-stability** with parameters `(η, κ)`. -/
theorem HasSmoothingTypeIIOn.isQuasiStableOn (h : HasSmoothingTypeIIOn S B T ι η κ) :
    IsQuasiStableOn S B T (pullbackNormSeminorm ι) η κ :=
  let ⟨_, _, hm⟩ := h; hm.isQuasiStableWith.isQuasiStableOn

end Projections

/-- **Iterated open-ball covering theorem under Type II smoothing** on a bounded
`S(T)`-positively invariant subset `B` (including `B = ∅`). -/
theorem hasIteratedBallCover_of_hasSmoothingTypeIIOn [AddMonoid 𝒯] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) {B : Set V} (hB_bdd : IsBounded B)
    {T : 𝒯} (hB_inv : S T '' B ⊆ B) {ι : X →L[𝕜] Y} {η κ : ℝ}
    (hsm : HasSmoothingTypeIIOn S B T ι η κ) {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1 (η + σ)
      (seminormUnitBallCapacity (pullbackNormSeminorm ι) (σ / (2 * κ))) := by
  simpa only [mul_one] using
    hasIteratedBallCover_of_hasGeneralizedSmoothingOn hS hB_bdd hB_inv hsm.hasGeneralizedSmoothingOn
      hσ

end TypeII

section DiscreteExponentialAttractor

variable {𝒯 : Type*} [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯]
  [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ]
  [SMulPosMono 𝒯 ℝ] [SMulPosStrictMono 𝒯 ℝ] {𝕜 : Type*} [RCLike 𝕜]

/-- **$T$-discrete exponential attractor existence under the Type I smoothing property** on a
nonempty closed subset `V` of a Banach space `X` (`T > 0`, `σ ∈ (0, 1 - η)`). -/
theorem exists_isDiscreteExponentialAttractor_of_hasSmoothingTypeIOn {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] {V : Set X} (hV_ne : V.Nonempty) (hV_cl : IsClosed V) {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T) {B₀ : Set V} (hB₀_bdd : IsBounded B₀)
    (hB₀_abs : IsAbsorbingSemigroup S B₀) (hcl_or : IsAsymptoticallyClosed S ∨ IsClosed B₀)
    {ι : Z →L[𝕜] X} {η κ : ℝ} (hsm : HasSmoothingTypeIOn S B₀ T ι η κ) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ M₀ : Set V, IsDiscreteExponentialAttractor S T M₀ ∧ M₀ ⊆ B₀ ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / (η + σ))
        (seminormUnitBallCapacity (pullbackNormSeminorm ι) (σ / (2 * κ))) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T • (1 : ℝ)) → ExponentiallyAttractsAt S ξ M₀) ∧
      (IsAsymptoticallyClosed S → ∃ A : Set V, IsGlobalAttractorSemigroup S A ∧ A ⊆ M₀ ∧
        Metric.realUpperBoxDim A ≤ Real.logb (1 / (η + σ))
          (seminormUnitBallCapacity (pullbackNormSeminorm ι) (σ / (2 * κ)))) := by
  have : Nonempty V := hV_ne.to_subtype
  have : CompleteSpace V := hV_cl.isComplete.completeSpace_coe
  exact exists_isDiscreteExponentialAttractor_of_isQuasiStableOn_or_isClosed
    hS hT hB₀_bdd hB₀_abs hcl_or hsm.isQuasiStableOn hσ

/-- **$T$-discrete exponential attractor existence under the Type II smoothing property** on a
nonempty closed subset `V` of a Banach space `X` (`T > 0`, `σ ∈ (0, 1 - η)`). -/
theorem exists_isDiscreteExponentialAttractor_of_hasSmoothingTypeIIOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {V : Set X} (hV_ne : V.Nonempty) (hV_cl : IsClosed V) {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T) {B₀ : Set V} (hB₀_bdd : IsBounded B₀)
    (hB₀_abs : IsAbsorbingSemigroup S B₀) (hcl_or : IsAsymptoticallyClosed S ∨ IsClosed B₀)
    {ι : X →L[𝕜] Y} {η κ : ℝ} (hsm : HasSmoothingTypeIIOn S B₀ T ι η κ) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ M₀ : Set V, IsDiscreteExponentialAttractor S T M₀ ∧ M₀ ⊆ B₀ ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / (η + σ))
        (seminormUnitBallCapacity (pullbackNormSeminorm ι) (σ / (2 * κ))) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T • (1 : ℝ)) → ExponentiallyAttractsAt S ξ M₀) ∧
      (IsAsymptoticallyClosed S → ∃ A : Set V, IsGlobalAttractorSemigroup S A ∧ A ⊆ M₀ ∧
        Metric.realUpperBoxDim A ≤ Real.logb (1 / (η + σ))
          (seminormUnitBallCapacity (pullbackNormSeminorm ι) (σ / (2 * κ)))) := by
  have : Nonempty V := hV_ne.to_subtype
  have : CompleteSpace V := hV_cl.isComplete.completeSpace_coe
  exact exists_isDiscreteExponentialAttractor_of_isQuasiStableOn_or_isClosed
    hS hT hB₀_bdd hB₀_abs hcl_or hsm.isQuasiStableOn hσ

end DiscreteExponentialAttractor

end SmoothingProperty

/-! ### Kolmogorov–Tikhomirov $\varepsilon$-capacity and $\varepsilon$-entropy of embeddings -/

section CapacityAndEntropy

section DefsAndChangeOfBase

variable {𝕜 : Type*} [NormedField 𝕜] {X Y : Type*}
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The Kolmogorov–Tikhomirov **$\varepsilon$-capacity**
$\mathcal{C}_\varepsilon(X, Y) = \log_2 m_{\|\cdot\|_Y}(\overline{B}^X(0, 1), \varepsilon)$ of
`ι : X →L[𝕜] Y` at scale `ε`. -/
noncomputable def embeddingCapacity (ι : X →L[𝕜] Y) (ε : ℝ) : ℝ :=
  Real.logb 2 (seminormUnitBallCapacity (pullbackNormSeminorm ι) ε)
lemma embeddingCapacity_def :
    embeddingCapacity (𝕜 := 𝕜) (X := X) (Y := Y) =
      fun ι ε ↦ Real.logb 2 (seminormUnitBallCapacity (pullbackNormSeminorm ι) ε) := rfl
@[grind =]
lemma embeddingCapacity_apply (ι : X →L[𝕜] Y) (ε : ℝ) :
    embeddingCapacity ι ε = Real.logb 2 (seminormUnitBallCapacity (pullbackNormSeminorm ι) ε) := rfl

/-- The Kolmogorov–Tikhomirov **$\varepsilon$-entropy**
$\mathcal{H}_\varepsilon(X, Y) = \log_2 N^Y(\iota(\overline{B}^X(0, 1)), \varepsilon)$ of
`ι : X →L[𝕜] Y` at scale `ε`. -/
noncomputable def embeddingEntropy (ι : X →L[𝕜] Y) (ε : ℝ) : ℝ :=
  Real.logb 2
    ((Metric.internalOpenCoveringNumber (ι '' Metric.closedBall (0 : X) 1) ε).toNat : ℝ)
lemma embeddingEntropy_def :
    embeddingEntropy (𝕜 := 𝕜) (X := X) (Y := Y) = fun (ι : X →L[𝕜] Y) ε ↦ Real.logb 2
      ((Metric.internalOpenCoveringNumber (ι '' Metric.closedBall (0 : X) 1) ε).toNat : ℝ) := rfl
@[grind =]
lemma embeddingEntropy_apply (ι : X →L[𝕜] Y) (ε : ℝ) :
    embeddingEntropy ι ε = Real.logb 2
      ((Metric.internalOpenCoveringNumber (ι '' Metric.closedBall (0 : X) 1) ε).toNat : ℝ) := rfl

/-- Change-of-base identity expressing
`Real.logb b (seminormUnitBallCapacity (pullbackNormSeminorm ι) ε)` via `embeddingCapacity ι ε`. -/
theorem logb_seminormUnitBallCapacity_eq_embeddingCapacity_div (ι : X →L[𝕜] Y) (b ε : ℝ) :
    Real.logb b (seminormUnitBallCapacity (pullbackNormSeminorm ι) ε) =
      embeddingCapacity ι ε / Real.logb 2 b := by
  rw [embeddingCapacity_apply, ← Real.log_div_log, ← Real.log_div_log, ← Real.log_div_log]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  by_cases hlogb : Real.log b = 0 <;> [simp [hlogb]; field_simp [hlog2, hlogb]]

/-- Specialization of `logb_seminormUnitBallCapacity_eq_embeddingCapacity_div` to base
`1 / (η + σ)` and scale `σ / (2 * κ)`. -/
theorem logb_one_div_add_seminormUnitBallCapacity_eq_embeddingCapacity_div
    (ι : X →L[𝕜] Y) (η σ κ : ℝ) :
    Real.logb (1 / (η + σ)) (seminormUnitBallCapacity (pullbackNormSeminorm ι) (σ / (2 * κ))) =
      embeddingCapacity ι (σ / (2 * κ)) / Real.logb 2 (1 / (η + σ)) :=
  logb_seminormUnitBallCapacity_eq_embeddingCapacity_div ι (1 / (η + σ)) (σ / (2 * κ))

end DefsAndChangeOfBase

section Comparison

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X Y : Type*}
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- For any compact operator `ι : X →L[𝕜] Y` and `ε > 0`, the internal open-`ε`-ball covering number
of `ι '' closedBall 0 1` in `ℕ∞` is at most `seminormUnitBallCapacity (pullbackNormSeminorm ι) ε`.
-/
theorem internalOpenCoveringNumber_image_closedBall_le_seminormUnitBallCapacity
    {ι : X →L[𝕜] Y} (hι : IsCompactOperator (ι : X → Y)) {ε : ℝ} (hε : 0 < ε) :
    Metric.internalOpenCoveringNumber (ι '' Metric.closedBall (0 : X) 1) ε ≤
      (seminormUnitBallCapacity (pullbackNormSeminorm ι) ε : ℕ∞) := by
  classical
  have hprec := (isCompactSeminorm_pullbackNormSeminorm_of_isCompactOperator
    hι).isPrecompactPseudometricOn_sub (Metric.isBounded_closedBall (x := (0 : X)) (r := 1))
  obtain ⟨U, hUB, _, hUcard, hUcov⟩ :=
    exists_finset_card_eq_distinguishableCard hprec Subset.rfl hε
  let W : Finset Y := U.image ι
  have hW_sub : (W : Set Y) ⊆ ι '' Metric.closedBall (0 : X) 1 := fun w hw ↦
    let ⟨x, hxU, hxw⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw); ⟨x, hUB hxU, hxw⟩
  have hW_cov : ι '' Metric.closedBall (0 : X) 1 ⊆ ⋃ w ∈ W, Metric.ball w ε := by
    rintro _ ⟨z, hzB, rfl⟩; rcases mem_iUnion₂.mp (hUcov hzB) with ⟨x, hxU, _, hlt⟩
    refine mem_iUnion₂.mpr ⟨ι x, Finset.mem_image_of_mem ι hxU, ?_⟩
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm, ← map_sub]
  calc Metric.internalOpenCoveringNumber (ι '' Metric.closedBall (0 : X) 1) ε
    _ ≤ (W.card : ℕ∞) := Metric.internalOpenCoveringNumber_le_card_of_cover hW_sub hW_cov
    _ ≤ (U.card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
    _ = (seminormUnitBallCapacity (pullbackNormSeminorm ι) ε : ℕ∞) := by
        rw [hUcard, seminormUnitBallCapacity_apply]

/-- **Kolmogorov–Tikhomirov lower bound ($\mathcal{H}_\varepsilon \le \mathcal{C}_\varepsilon$)**:
for any compact linear embedding `ι : X →L[𝕜] Y` and `ε > 0`,
`embeddingEntropy ι ε ≤ embeddingCapacity ι ε`. -/
theorem embeddingEntropy_le_embeddingCapacity {ι : X →L[𝕜] Y} (hι : IsCompactLinearEmbedding ι)
    {ε : ℝ} (hε : 0 < ε) :
    embeddingEntropy ι ε ≤ embeddingCapacity ι ε := by
  have hcov_le :=
    internalOpenCoveringNumber_image_closedBall_le_seminormUnitBallCapacity hι.isCompactOperator hε
  have hfin : Metric.internalOpenCoveringNumber (ι '' Metric.closedBall (0 : X) 1) ε ≠ ⊤ :=
    (hcov_le.trans_lt (ENat.natCast_lt_top _)).ne
  have hone_le_enat :
      1 ≤ Metric.internalOpenCoveringNumber (ι '' Metric.closedBall (0 : X) 1) ε :=
    Order.one_le_iff_pos.mpr <|
      Metric.internalOpenCoveringNumber_pos_iff.mpr
        ⟨ι 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hone_le :
      1 ≤ (Metric.internalOpenCoveringNumber (ι '' Metric.closedBall (0 : X) 1) ε).toNat := by
    simpa using ENat.toNat_le_toNat hone_le_enat hfin
  have hnat_le :
      (Metric.internalOpenCoveringNumber (ι '' Metric.closedBall (0 : X) 1) ε).toNat ≤
        seminormUnitBallCapacity (pullbackNormSeminorm ι) ε :=
    (ENat.toNat_le_toNat hcov_le (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  rw [embeddingEntropy_apply, embeddingCapacity_apply]
  exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hone_le) (Nat.cast_le.mpr hnat_le)

/-- For any continuous linear map `ι : X →L[𝕜] Y` and scale `ε : ℝ`,
`(seminormUnitBallCapacity (pullbackNormSeminorm ι) ε : ℕ∞)` is bounded above by the internal
open-`(ε / 2)`-ball covering number of `ι '' closedBall 0 1` in `ℕ∞`. -/
theorem seminormUnitBallCapacity_le_internalOpenCoveringNumber_image_closedBall_half
    (ι : X →L[𝕜] Y) (ε : ℝ) :
    (seminormUnitBallCapacity (pullbackNormSeminorm ι) ε : ℕ∞) ≤
      Metric.internalOpenCoveringNumber (ι '' Metric.closedBall (0 : X) 1) (ε / 2) := by
  by_cases htop :
      Metric.internalOpenCoveringNumber (ι '' Metric.closedBall (0 : X) 1) (ε / 2) = ⊤
  · simp [htop]
  · obtain ⟨W, _, hW_card, hW_cov⟩ :=
      Metric.exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_lt_top
        (lt_top_iff_ne_top.mpr htop)
    rw [← hW_card, seminormUnitBallCapacity_apply, Nat.cast_le]
    refine distinguishableCard_le_of_forall_finset fun U hUB hsep ↦ ?_
    classical
    choose f hf using fun u : U ↦ show ∃ w : W, ι u.1 ∈ Metric.ball w.1 (ε / 2) from
      let ⟨w, hwW, hmem⟩ := mem_iUnion₂.mp (hW_cov ⟨u.1, hUB u.2, rfl⟩); ⟨⟨w, hwW⟩, hmem⟩
    have hinj : Function.Injective f := fun u₁ u₂ heq ↦ by
      by_contra hne
      have hge : ε ≤ ‖ι u₁.1 - ι u₂.1‖ := by
        simpa [map_sub] using hsep u₁.2 u₂.2 fun h ↦ hne (Subtype.ext h)
      have h1 : ‖ι u₁.1 - (f u₁).1‖ < ε / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hf u₁
      have h2 : ‖(f u₁).1 - ι u₂.1‖ < ε / 2 := by
        rw [heq, norm_sub_rev]; simpa [Metric.mem_ball, dist_eq_norm] using hf u₂
      have htri : ‖ι u₁.1 - ι u₂.1‖ ≤ ‖ι u₁.1 - (f u₁).1‖ + ‖(f u₁).1 - ι u₂.1‖ :=
        (by abel_nf : ‖ι u₁.1 - ι u₂.1‖ = ‖(ι u₁.1 - (f u₁).1) + ((f u₁).1 - ι u₂.1)‖).trans_le
          (norm_add_le _ _)
      linarith
    simpa using Fintype.card_le_of_injective f hinj

/-- **Kolmogorov–Tikhomirov upper bound**
($\mathcal{C}_\varepsilon \le \mathcal{H}_{\varepsilon / 2}$): for any compact linear embedding
`ι : X →L[𝕜] Y` and `ε > 0`, `embeddingCapacity ι ε ≤ embeddingEntropy ι (ε / 2)`. -/
theorem embeddingCapacity_le_embeddingEntropy_half {ι : X →L[𝕜] Y}
    (hι : IsCompactLinearEmbedding ι) {ε : ℝ} (hε : 0 < ε) :
    embeddingCapacity ι ε ≤ embeddingEntropy ι (ε / 2) := by
  have hone_le := one_le_seminormUnitBallCapacity hι.isCompactSeminorm_pullbackNormSeminorm hε
  have hfin : Metric.internalOpenCoveringNumber (ι '' Metric.closedBall (0 : X) 1) (ε / 2) ≠ ⊤ :=
    ((internalOpenCoveringNumber_image_closedBall_le_seminormUnitBallCapacity hι.isCompactOperator
      (half_pos hε)).trans_lt (ENat.natCast_lt_top _)).ne
  have hle : seminormUnitBallCapacity (pullbackNormSeminorm ι) ε ≤
      (Metric.internalOpenCoveringNumber (ι '' Metric.closedBall (0 : X) 1) (ε / 2)).toNat := by
    simpa using ENat.toNat_le_toNat
      (seminormUnitBallCapacity_le_internalOpenCoveringNumber_image_closedBall_half ι ε) hfin
  rw [embeddingCapacity_apply, embeddingEntropy_apply]
  exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hone_le) (Nat.cast_le.mpr hle)

end Comparison

end CapacityAndEntropy

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `HasSmoothingTypeIOn` and `HasGeneralizedSmoothingOn` on any
nontrivial real normed space `X` via a nontrivial `1`-dimensional submodule `F : Submodule ℝ X`. -/
theorem exists_hasSmoothingTypeIOn_expContractionFlow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] :
    ∃ (F : Submodule ℝ X), Nontrivial F ∧ IsCompactLinearEmbedding F.subtypeL ∧
      ∃ x ∈ Metric.closedBall (⟨0, trivial⟩ : (Set.univ : Set X)) 1,
        expContractionFlow 1 (1 : ℝ) (x : X) ≠ (x : X) ∧
        HasSmoothingTypeIOn
          (fun (t : ℝ≥0) (u : (Set.univ : Set X)) ↦ ⟨expContractionFlow 1 t (u : X), trivial⟩)
          (Metric.closedBall ⟨0, trivial⟩ 1) (1 : ℝ≥0) F.subtypeL (Real.exp (-1)) 1 ∧
        HasGeneralizedSmoothingOn
          (fun (t : ℝ≥0) (u : (Set.univ : Set X)) ↦ ⟨expContractionFlow 1 t (u : X), trivial⟩)
          (Metric.closedBall ⟨0, trivial⟩ 1) (1 : ℝ≥0) F.subtypeL (Real.exp (-1)) 1 1 := by
  rcases exists_ne (0 : X) with ⟨v, hv⟩
  let F : Submodule ℝ X := ℝ ∙ v
  have : FiniteDimensional ℝ F := FiniteDimensional.span_singleton ℝ v
  have hF_nontriv : Nontrivial F := ⟨⟨0, F.zero_mem⟩, ⟨v, Submodule.mem_span_singleton_self v⟩,
    fun heq ↦ hv (congrArg Subtype.val heq).symm⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x₀ : X := ‖v‖⁻¹ • v
  let x : (Set.univ : Set X) := ⟨x₀, trivial⟩
  have hx_val : (x : X) = x₀ := rfl
  have hx_ball : x ∈ Metric.closedBall (⟨0, trivial⟩ : (Set.univ : Set X)) 1 := by
    rw [Metric.mem_closedBall, Subtype.dist_eq, hx_val, dist_zero_right]; dsimp [x₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hmove : expContractionFlow 1 (1 : ℝ) (x : X) ≠ (x : X) := fun heq ↦ by
    rw [hx_val, expContractionFlow_apply, mul_one] at heq
    have hsub : (Real.exp (-1) - 1) • x₀ = 0 := by rw [sub_smul, one_smul, heq, sub_self]
    exact smul_ne_zero (inv_ne_zero hv_pos.ne') hv ((smul_eq_zero.mp hsub).resolve_left
      (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by norm_num)).ne))
  have hsm_with : HasSmoothingTypeIWith
      (fun (t : ℝ≥0) (u : (Set.univ : Set X)) ↦ ⟨expContractionFlow 1 t (u : X), trivial⟩)
      (Metric.closedBall ⟨0, trivial⟩ 1) (1 : ℝ≥0) F.subtypeL
      (fun u ↦ expContractionFlow 1 (1 : ℝ) (u : X)) (fun _ ↦ 0) (Real.exp (-1)) 1 := by
    refine ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by norm_num), zero_lt_one,
      isCompactLinearEmbedding_subtypeL F, fun _ _ ↦ by simp, fun a _ b _ ↦ ?_,
      fun _ _ _ _ ↦ by simp⟩
    simp only [expContractionFlow_apply, mul_one, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, le_rfl]
  exact ⟨F, hF_nontriv, isCompactLinearEmbedding_subtypeL F, x, hx_ball, hmove,
    hsm_with.hasSmoothingTypeIOn, hsm_with.hasSmoothingTypeIOn.hasGeneralizedSmoothingOn⟩

/-- Positive `[Nontrivial]` witness for `HasSmoothingTypeIIOn` on any nontrivial finite-dimensional
real normed space `X`. -/
theorem exists_hasSmoothingTypeIIOn_expContractionFlow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X] :
    ∃ x ∈ Metric.closedBall (⟨0, trivial⟩ : (Set.univ : Set X)) 1,
      expContractionFlow 1 (1 : ℝ) (x : X) ≠ (x : X) ∧
      HasSmoothingTypeIIOn
        (fun (t : ℝ≥0) (u : (Set.univ : Set X)) ↦ ⟨expContractionFlow 1 t (u : X), trivial⟩)
        (Metric.closedBall ⟨0, trivial⟩ 1) (1 : ℝ≥0) (ContinuousLinearMap.id ℝ X)
        (Real.exp (-1)) 1 := by
  obtain ⟨_, _, _, x, hx_ball, hmove, _, _⟩ :=
    exists_hasSmoothingTypeIOn_expContractionFlow (X := X)
  refine ⟨x, hx_ball, hmove, ⟨fun u ↦ expContractionFlow 1 (1 : ℝ) (u : X), fun _ ↦ 0,
    (Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by norm_num), zero_lt_one,
    isCompactLinearEmbedding_id ℝ X, fun _ _ ↦ by simp, fun a _ b _ ↦ ?_, fun _ _ _ _ ↦ by simp⟩⟩
  simp only [expContractionFlow_apply, mul_one, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, le_rfl]

/-- Infinite-dimensional negative witness for `IsCompactLinearEmbedding` on `ℓ^∞(ℕ, ℝ)`. -/
theorem not_isCompactLinearEmbedding_id_lp_top :
    ¬ IsCompactLinearEmbedding (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
  intro hι; have hp := isCompactSeminorm_comp_of_isCompactOperator hι.isCompactOperator
  have heq : (normSeminorm ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤)).comp
      (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤)).toLinearMap =
      normSeminorm ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) := by ext z; rfl
  rw [heq] at hp; exact not_isCompactSeminorm_normSeminorm_lp_top hp

/-- Infinite-dimensional negative witness for `HasGeneralizedSmoothingOn` on `ℓ^∞(ℕ, ℝ)`. -/
theorem not_hasGeneralizedSmoothingOn_id_lp_top {𝕜 : Type*} [RCLike 𝕜] {Z Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (ι : Z →L[𝕜] Y) (η μ κ : ℝ) :
    ¬ HasGeneralizedSmoothingOn (fun (_ : ℝ≥0) (x : (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) ⊤))) ↦ x)
      (Metric.closedBall ⟨0, trivial⟩ 1) 1 ι η μ κ := by
  intro hgs; rcases isQuasiStableOn_iff.mp hgs.isQuasiStableOn with ⟨K, hK⟩
  rcases isQuasiStableWith_iff.mp hK with ⟨hη₀, hη₁, hκμ, hp, hlip, hdist⟩
  have hmem : ∀ a : lp (fun _ : ℕ ↦ ℝ) ⊤, a ∈ Metric.closedBall 0 1 →
      (⟨a, trivial⟩ : (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) ⊤))) ∈
        Metric.closedBall ⟨0, trivial⟩ 1 := fun a ha ↦ by
    rwa [Metric.mem_closedBall, Subtype.dist_eq, ← Metric.mem_closedBall]
  exact not_isQuasiStableOn_id_closedBall_lp_top (pullbackNormSeminorm ι) η (κ * μ)
    (isQuasiStableOn_iff.mpr ⟨fun w ↦ K ⟨w, trivial⟩, isQuasiStableWith_iff.mpr
      ⟨hη₀, hη₁, hκμ, hp, fun a ha b hb ↦ hlip _ (hmem a ha) _ (hmem b hb),
        fun a ha b hb ↦ hdist _ (hmem a ha) _ (hmem b hb)⟩⟩)

/-- Infinite-dimensional negative witness for `HasSmoothingTypeIOn` on `ℓ^∞(ℕ, ℝ)`. -/
theorem not_hasSmoothingTypeIOn_id_lp_top {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ι : Z →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤) (η κ : ℝ) :
    ¬ HasSmoothingTypeIOn (fun (_ : ℝ≥0) (x : (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) ⊤))) ↦ x)
      (Metric.closedBall ⟨0, trivial⟩ 1) 1 ι η κ :=
  fun hsm ↦ not_hasGeneralizedSmoothingOn_id_lp_top ι η 1 κ hsm.hasGeneralizedSmoothingOn

/-- Infinite-dimensional negative witness for `HasSmoothingTypeIIOn` on `ℓ^∞(ℕ, ℝ)`. -/
theorem not_hasSmoothingTypeIIOn_id_lp_top {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ι : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] Y) (η κ : ℝ) :
    ¬ HasSmoothingTypeIIOn (fun (_ : ℝ≥0) (x : (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) ⊤))) ↦ x)
      (Metric.closedBall ⟨0, trivial⟩ 1) 1 ι η κ :=
  fun hsm ↦ not_hasGeneralizedSmoothingOn_id_lp_top ι η 1 κ hsm.hasGeneralizedSmoothingOn

end Witnesses

end Papers.arxiv_2506_10388
