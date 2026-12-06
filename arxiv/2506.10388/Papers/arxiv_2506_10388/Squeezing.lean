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

public import Papers.arxiv_2506_10388.BanachMazurCovering
public import Papers.arxiv_2506_10388.QuasiStability

/-!
# Squeezing and Generalized Squeezing Semigroups in Banach and Hilbert Spaces

This module formalizes Section 6 (`\label{sec:SQ}`, lines 935–1132) of R. Czaja and S. Sonner,
*A panoramic view of exponential attractors* (arXiv:2506.10388), uniformly over general time types
`𝒯`, scalar fields `{𝕜 : Type*} [RCLike 𝕜]` (`ℝ` or `ℂ`), and dimensions `n : ℕ` (including `0`):
1. Banach squeezing (`IsSqueezingWith`, `IsSqueezingOn`) and generalized squeezing
   (`HasGeneralizedSqueezingWith`, `HasGeneralizedSqueezingOn`) with respect to a possibly
   nonlinear map `P : V → X_n`, disjunctive squeezing characterization, and squeezing $\implies$
   generalized squeezing.
2. Quasi-stability with `(η, κ * μ)` and `normSeminorm 𝕜 X_n`, closed-unit-ball Banach–Mazur
   capacity bound, and iterated ball covering with growth base
   `(1 + 4 * κ * μ * d_BM(X_n, ℓ_2^n) / σ) ^ 𝐧`.
3. Reusable Bieberbach–Urysohn isodiametric conditional-capacity bound
   (`diamRestrictedDistinguishableSup_le_of_lipschitz_finrank`) and improved iterated ball
   covering with growth base `(1 + 2 * κ * μ * d_BM(X_n, ℓ_2^n) / σ) ^ 𝐧`.
4. Existence and upper box-counting dimension bounds of $T$-discrete exponential attractors (and
   global attractors when asymptotically closed) in Banach and Hilbert spaces, plus contraction
   collapse for `μ < 1` and `μ = √(1 + α²)` orthogonal-projection cone equivalences.
5. `[Nontrivial]` positive witnesses (including a non-contractive squeezing semigroup on
   `EuclideanSpace ℝ (Fin 2)`) and infinite-dimensional `ℓ^∞(ℕ, ℝ)` negative witnesses.

## Main declarations

* `Papers.arxiv_2506_10388.IsSqueezingWith`, `Papers.arxiv_2506_10388.IsSqueezingOn`,
  `Papers.arxiv_2506_10388.HasGeneralizedSqueezingWith`,
  `Papers.arxiv_2506_10388.HasGeneralizedSqueezingOn`,
  `Papers.arxiv_2506_10388.isSqueezingWith_iff_or`,
  `Papers.arxiv_2506_10388.IsSqueezingWith.hasGeneralizedSqueezingWith`,
  `Papers.arxiv_2506_10388.IsSqueezingOn.hasGeneralizedSqueezingOn`.
* `Papers.arxiv_2506_10388.HasGeneralizedSqueezingWith.isQuasiStableWith`,
  `Papers.arxiv_2506_10388.HasGeneralizedSqueezingOn.isQuasiStableOn`,
  `Papers.arxiv_2506_10388.seminormUnitBallCapacity_normSeminorm_le_banachMazur`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_four_mul_of_hasGeneralizedSqueezingOn`.
* `Papers.arxiv_2506_10388.isPrecompactPseudometricOn_mul_norm_sub_of_lipschitz`,
  `Papers.arxiv_2506_10388.diamRestrictedDistinguishableSup_le_of_lipschitz_finrank`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_of_hasGeneralizedSqueezingOn`.
* `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_hasGeneralizedSqueezingOn`,
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_isSqueezingOn`,
  `exists_isDiscreteExponentialAttractor_of_hasGeneralizedSqueezingOn_submodule`,
  `exists_isDiscreteExponentialAttractor_of_isSqueezingWith_orthogonalProjection`
  (discrete exponential attractor existence in Banach and Hilbert spaces).
* `Papers.arxiv_2506_10388.IsSqueezingWith.norm_sub_le_of_mu_lt_one`,
  `Papers.arxiv_2506_10388.isSqueezingWith_orthogonalProjectionOnto_sqrt_iff`,
  `Papers.arxiv_2506_10388.isSqueezingWith_orthogonalProjectionOnto_sqrt_iff_or`,
  `Papers.arxiv_2506_10388.exists_isSqueezingOn_expContractionFlow`,
  `Papers.arxiv_2506_10388.exists_isSqueezingWith_not_contraction_euclideanSpace`,
  `Papers.arxiv_2506_10388.not_hasGeneralizedSqueezingOn_id_closedBall_lp_top`,
  `Papers.arxiv_2506_10388.not_isSqueezingOn_id_closedBall_lp_top`.

## Source correspondence

Corresponds to `Czaja-Sonner.tex`, Section 6:
* Definition 6.1 (`\label{defn:BANACHSQU}`, lines 943–961):
  `Papers.arxiv_2506_10388.IsSqueezingWith`, `Papers.arxiv_2506_10388.IsSqueezingOn`,
  `Papers.arxiv_2506_10388.HasGeneralizedSqueezingWith`,
  `Papers.arxiv_2506_10388.HasGeneralizedSqueezingOn`.
* Remark 6.2 (lines 963–972) and squeezing $\implies$ generalized squeezing (line 984):
  `Papers.arxiv_2506_10388.IsSqueezingWith.norm_sub_le_or`,
  `Papers.arxiv_2506_10388.isSqueezingWith_iff_or`,
  `Papers.arxiv_2506_10388.IsSqueezingWith.hasGeneralizedSqueezingWith`,
  `Papers.arxiv_2506_10388.IsSqueezingOn.hasGeneralizedSqueezingOn`.
* Proposition 6.3 (`\label{prop:SQ2QUASIBANACH}`, lines 986–1028):
  `Papers.arxiv_2506_10388.HasGeneralizedSqueezingWith.isQuasiStableWith`,
  `Papers.arxiv_2506_10388.HasGeneralizedSqueezingOn.isQuasiStableOn`,
  `Papers.arxiv_2506_10388.seminormUnitBallCapacity_normSeminorm_le_banachMazur`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_four_mul_of_hasGeneralizedSqueezingOn`.
* Proposition 6.4 (`\label{prop:QUASISQIMPROVEMENT}`, lines 1032–1081):
  `Papers.arxiv_2506_10388.isPrecompactPseudometricOn_mul_norm_sub_of_lipschitz`,
  `Papers.arxiv_2506_10388.diamRestrictedDistinguishableSup_le_of_lipschitz_finrank`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_of_hasGeneralizedSqueezingOn`.
* Theorem 6.5 (`\label{thm:SQEXPIMPROVED}`, lines 1085–1094):
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_hasGeneralizedSqueezingOn`,
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_isSqueezingOn`.
* Corollary 6.6 (`\label{cor:6.6}`, lines 1100–1106):
  `Papers.arxiv_2506_10388.hasIteratedBallCover_of_hasGeneralizedSqueezingOn_submodule`,
  `exists_isDiscreteExponentialAttractor_of_hasGeneralizedSqueezingOn_submodule`,
  `exists_isDiscreteExponentialAttractor_of_isSqueezingWith_orthogonalProjection`
  (orthogonal-projection Hilbert specialization).
* Remark 6.7 (lines 1108–1131):
  `Papers.arxiv_2506_10388.norm_sub_le_of_mu_lt_one_starProjection`,
  `Papers.arxiv_2506_10388.IsSqueezingWith.norm_sub_le_of_mu_lt_one`,
  `Papers.arxiv_2506_10388.sqrt_one_add_sq_mul_norm_starProjection_lt_iff`,
  `Papers.arxiv_2506_10388.norm_le_sqrt_one_add_sq_mul_norm_starProjection_iff`,
  `Papers.arxiv_2506_10388.isSqueezingWith_orthogonalProjectionOnto_sqrt_iff`,
  `Papers.arxiv_2506_10388.isSqueezingWith_orthogonalProjectionOnto_sqrt_iff_or`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology Bornology
open scoped NNReal ENNReal

namespace Papers.arxiv_2506_10388

open Metric Dynamics.Semigroup

/-! ### Banach squeezing and generalized squeezing predicates -/

section SqueezingDefs

/-- Explicit witness predicate for the **Banach squeezing property** of `S : 𝒯 → V → V` on
`B ⊆ V` (`V : Set X`) at time `T : 𝒯` with parameters `(n, η, μ, κ)` and map `P : V → X_n` into an
`n`-dimensional normed space `X_n` over `𝕜`. -/
def IsSqueezingWith (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    {V : Set X} (S : 𝒯 → V → V) (B : Set V) (T : 𝒯)
    {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]
    (P : V → X_n) (n : ℕ) (η μ κ : ℝ) : Prop :=
  FiniteDimensional 𝕜 X_n ∧ Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < μ ∧ 0 < κ ∧
    (∀ x ∈ B, ∀ y ∈ B, μ * ‖P (S T x) - P (S T y)‖ < ‖(S T x : X) - (S T y : X)‖ →
      ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖) ∧
    ∀ x ∈ B, ∀ y ∈ B, ‖P (S T x) - P (S T y)‖ ≤ κ * ‖(x : X) - (y : X)‖

lemma isSqueezingWith_def (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    {V : Set X} {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n] :
    IsSqueezingWith (𝒯 := 𝒯) (X := X) (V := V) (X_n := X_n) 𝕜 =
      fun (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (P : V → X_n) n η μ κ ↦
        FiniteDimensional 𝕜 X_n ∧ Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < μ ∧ 0 < κ ∧
          (∀ x ∈ B, ∀ y ∈ B, μ * ‖P (S T x) - P (S T y)‖ < ‖(S T x : X) - (S T y : X)‖ →
            ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖) ∧
          ∀ x ∈ B, ∀ y ∈ B, ‖P (S T x) - P (S T y)‖ ≤ κ * ‖(x : X) - (y : X)‖ := rfl

@[simp, grind =]
lemma isSqueezingWith_iff {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    {V : Set X} {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]
    {P : V → X_n} {n : ℕ} {η μ κ : ℝ} :
    IsSqueezingWith 𝕜 S B T P n η μ κ ↔
      FiniteDimensional 𝕜 X_n ∧ Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < μ ∧ 0 < κ ∧
        (∀ x ∈ B, ∀ y ∈ B, μ * ‖P (S T x) - P (S T y)‖ < ‖(S T x : X) - (S T y : X)‖ →
          ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖) ∧
        ∀ x ∈ B, ∀ y ∈ B, ‖P (S T x) - P (S T y)‖ ≤ κ * ‖(x : X) - (y : X)‖ := Iff.rfl

/-- **Banach squeezing property** of `S : 𝒯 → V → V` on `B ⊆ V` at time `T` with respect to an
`n`-dimensional normed space `X_n` over `𝕜` and parameters `(n, η, μ, κ)`. -/
def IsSqueezingOn (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    {V : Set X} (S : 𝒯 → V → V) (B : Set V) (T : 𝒯)
    (X_n : Type*) [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]
    (n : ℕ) (η μ κ : ℝ) : Prop :=
  ∃ P : V → X_n, IsSqueezingWith 𝕜 S B T P n η μ κ

lemma isSqueezingOn_def (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    {V : Set X} :
    IsSqueezingOn (𝒯 := 𝒯) (X := X) (V := V) 𝕜 =
      fun (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (X_n : Type _)
        [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n] n η μ κ ↦
        ∃ P : V → X_n, IsSqueezingWith 𝕜 S B T P n η μ κ := rfl

@[simp, grind =]
lemma isSqueezingOn_iff {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    {V : Set X} {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]
    {n : ℕ} {η μ κ : ℝ} :
    IsSqueezingOn 𝕜 S B T X_n n η μ κ ↔
      ∃ P : V → X_n, IsSqueezingWith 𝕜 S B T P n η μ κ := Iff.rfl

/-- Explicit witness predicate for the **generalized squeezing property** of `S : 𝒯 → V → V` on
`B ⊆ V` (`V : Set X`) at time `T : 𝒯` with parameters `(n, η, μ, κ)` and map `P : V → X_n`. -/
def HasGeneralizedSqueezingWith (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    {V : Set X} (S : 𝒯 → V → V) (B : Set V) (T : 𝒯)
    {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]
    (P : V → X_n) (n : ℕ) (η μ κ : ℝ) : Prop :=
  FiniteDimensional 𝕜 X_n ∧ Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < μ ∧ 0 < κ ∧
    (∀ x ∈ B, ∀ y ∈ B, ‖(S T x : X) - (S T y : X)‖ ≤
      η * ‖(x : X) - (y : X)‖ + μ * ‖P (S T x) - P (S T y)‖) ∧
    ∀ x ∈ B, ∀ y ∈ B, ‖P (S T x) - P (S T y)‖ ≤ κ * ‖(x : X) - (y : X)‖

lemma hasGeneralizedSqueezingWith_def (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    {V : Set X} {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n] :
    HasGeneralizedSqueezingWith (𝒯 := 𝒯) (X := X) (V := V) (X_n := X_n) 𝕜 =
      fun (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (P : V → X_n) n η μ κ ↦
        FiniteDimensional 𝕜 X_n ∧ Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < μ ∧ 0 < κ ∧
          (∀ x ∈ B, ∀ y ∈ B, ‖(S T x : X) - (S T y : X)‖ ≤
            η * ‖(x : X) - (y : X)‖ + μ * ‖P (S T x) - P (S T y)‖) ∧
          ∀ x ∈ B, ∀ y ∈ B, ‖P (S T x) - P (S T y)‖ ≤ κ * ‖(x : X) - (y : X)‖ := rfl

@[simp, grind =]
lemma hasGeneralizedSqueezingWith_iff {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    {V : Set X} {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]
    {P : V → X_n} {n : ℕ} {η μ κ : ℝ} :
    HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ ↔
      FiniteDimensional 𝕜 X_n ∧ Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < μ ∧ 0 < κ ∧
        (∀ x ∈ B, ∀ y ∈ B, ‖(S T x : X) - (S T y : X)‖ ≤
          η * ‖(x : X) - (y : X)‖ + μ * ‖P (S T x) - P (S T y)‖) ∧
        ∀ x ∈ B, ∀ y ∈ B, ‖P (S T x) - P (S T y)‖ ≤ κ * ‖(x : X) - (y : X)‖ := Iff.rfl

/-- **Generalized squeezing property** of `S : 𝒯 → V → V` on `B ⊆ V` at time `T` with respect to an
`n`-dimensional normed space `X_n` over `𝕜` and parameters `(n, η, μ, κ)`. -/
def HasGeneralizedSqueezingOn (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    {V : Set X} (S : 𝒯 → V → V) (B : Set V) (T : 𝒯)
    (X_n : Type*) [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]
    (n : ℕ) (η μ κ : ℝ) : Prop :=
  ∃ P : V → X_n, HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ

lemma hasGeneralizedSqueezingOn_def (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    {V : Set X} :
    HasGeneralizedSqueezingOn (𝒯 := 𝒯) (X := X) (V := V) 𝕜 =
      fun (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (X_n : Type _)
        [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n] n η μ κ ↦
        ∃ P : V → X_n, HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ := rfl

@[simp, grind =]
lemma hasGeneralizedSqueezingOn_iff {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    {V : Set X} {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]
    {n : ℕ} {η μ κ : ℝ} :
    HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ ↔
      ∃ P : V → X_n, HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ := Iff.rfl

section WithProjections

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
  {V : Set X} {S : 𝒯 → V → V} {B B₁ B₂ : Set V} {T : 𝒯}
  {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]
  {P : V → X_n} {n : ℕ} {η μ κ : ℝ}

lemma IsSqueezingWith.finiteDimensional (h : IsSqueezingWith 𝕜 S B T P n η μ κ) :
    FiniteDimensional 𝕜 X_n := h.1
lemma IsSqueezingWith.finrank_eq (h : IsSqueezingWith 𝕜 S B T P n η μ κ) :
    Module.finrank 𝕜 X_n = n := h.2.1
lemma IsSqueezingWith.eta_nonneg (h : IsSqueezingWith 𝕜 S B T P n η μ κ) : 0 ≤ η := h.2.2.1
lemma IsSqueezingWith.eta_lt_one (h : IsSqueezingWith 𝕜 S B T P n η μ κ) : η < 1 := h.2.2.2.1
lemma IsSqueezingWith.mu_pos (h : IsSqueezingWith 𝕜 S B T P n η μ κ) : 0 < μ := h.2.2.2.2.1
lemma IsSqueezingWith.kappa_pos (h : IsSqueezingWith 𝕜 S B T P n η μ κ) : 0 < κ := h.2.2.2.2.2.1
lemma IsSqueezingWith.norm_sub_le_of_lt (h : IsSqueezingWith 𝕜 S B T P n η μ κ)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B)
    (hlt : μ * ‖P (S T x) - P (S T y)‖ < ‖(S T x : X) - (S T y : X)‖) :
    ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖ := h.2.2.2.2.2.2.1 x hx y hy hlt
lemma IsSqueezingWith.norm_proj_sub_le (h : IsSqueezingWith 𝕜 S B T P n η μ κ)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖P (S T x) - P (S T y)‖ ≤ κ * ‖(x : X) - (y : X)‖ := h.2.2.2.2.2.2.2 x hx y hy

lemma IsSqueezingWith.mono (h : IsSqueezingWith 𝕜 S B₂ T P n η μ κ) (hsub : B₁ ⊆ B₂) :
    IsSqueezingWith 𝕜 S B₁ T P n η μ κ :=
  ⟨h.finiteDimensional, h.finrank_eq, h.eta_nonneg, h.eta_lt_one, h.mu_pos, h.kappa_pos,
    fun _ hx _ hy ↦ h.norm_sub_le_of_lt (hsub hx) (hsub hy),
    fun _ hx _ hy ↦ h.norm_proj_sub_le (hsub hx) (hsub hy)⟩

lemma HasGeneralizedSqueezingWith.finiteDimensional
    (h : HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ) : FiniteDimensional 𝕜 X_n := h.1
lemma HasGeneralizedSqueezingWith.finrank_eq
    (h : HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ) : Module.finrank 𝕜 X_n = n := h.2.1
lemma HasGeneralizedSqueezingWith.eta_nonneg
    (h : HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ) : 0 ≤ η := h.2.2.1
lemma HasGeneralizedSqueezingWith.eta_lt_one
    (h : HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ) : η < 1 := h.2.2.2.1
lemma HasGeneralizedSqueezingWith.mu_pos
    (h : HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ) : 0 < μ := h.2.2.2.2.1
lemma HasGeneralizedSqueezingWith.kappa_pos
    (h : HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ) : 0 < κ := h.2.2.2.2.2.1
lemma HasGeneralizedSqueezingWith.norm_sub_le (h : HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖ + μ * ‖P (S T x) - P (S T y)‖ :=
  h.2.2.2.2.2.2.1 x hx y hy
lemma HasGeneralizedSqueezingWith.norm_proj_sub_le
    (h : HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖P (S T x) - P (S T y)‖ ≤ κ * ‖(x : X) - (y : X)‖ := h.2.2.2.2.2.2.2 x hx y hy

lemma HasGeneralizedSqueezingWith.mono (h : HasGeneralizedSqueezingWith 𝕜 S B₂ T P n η μ κ)
    (hsub : B₁ ⊆ B₂) : HasGeneralizedSqueezingWith 𝕜 S B₁ T P n η μ κ :=
  ⟨h.finiteDimensional, h.finrank_eq, h.eta_nonneg, h.eta_lt_one, h.mu_pos, h.kappa_pos,
    fun _ hx _ hy ↦ h.norm_sub_le (hsub hx) (hsub hy),
    fun _ hx _ hy ↦ h.norm_proj_sub_le (hsub hx) (hsub hy)⟩

/-- Under `IsSqueezingWith 𝕜 S B T P n η μ κ`, for any `x, y ∈ B`, either
`‖S T x - S T y‖ ≤ μ * ‖P (S T x) - P (S T y)‖` or `‖S T x - S T y‖ ≤ η * ‖x - y‖`. -/
theorem IsSqueezingWith.norm_sub_le_or (h : IsSqueezingWith 𝕜 S B T P n η μ κ)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖(S T x : X) - (S T y : X)‖ ≤ μ * ‖P (S T x) - P (S T y)‖ ∨
      ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖ :=
  (le_or_gt ‖(S T x : X) - (S T y : X)‖ (μ * ‖P (S T x) - P (S T y)‖)).imp_right
    (h.norm_sub_le_of_lt hx hy)

/-- Disjunctive characterization of `IsSqueezingWith`: the implication in the squeezing condition
is equivalent to `‖S T x - S T y‖ ≤ μ * ‖P (S T x) - P (S T y)‖ ∨ ‖S T x - S T y‖ ≤ η * ‖x - y‖`. -/
theorem isSqueezingWith_iff_or :
    IsSqueezingWith 𝕜 S B T P n η μ κ ↔
      FiniteDimensional 𝕜 X_n ∧ Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < μ ∧ 0 < κ ∧
        (∀ x ∈ B, ∀ y ∈ B,
          ‖(S T x : X) - (S T y : X)‖ ≤ μ * ‖P (S T x) - P (S T y)‖ ∨
            ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖) ∧
        ∀ x ∈ B, ∀ y ∈ B, ‖P (S T x) - P (S T y)‖ ≤ κ * ‖(x : X) - (y : X)‖ := by
  rw [isSqueezingWith_iff]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (and_congr_right' (and_congr_right' (and_congr_left' ?_))))))
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [imp_iff_not_or, not_lt]

/-- Every map `P : V → X_n` witnessing the Banach squeezing property on `B` also witnesses the
generalized squeezing property on `B` with identical parameters `(n, η, μ, κ)`. -/
theorem IsSqueezingWith.hasGeneralizedSqueezingWith (h : IsSqueezingWith 𝕜 S B T P n η μ κ) :
    HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ := by
  refine ⟨h.finiteDimensional, h.finrank_eq, h.eta_nonneg, h.eta_lt_one, h.mu_pos, h.kappa_pos,
    fun x hx y hy ↦ ?_, fun x hx y hy ↦ h.norm_proj_sub_le hx hy⟩
  rcases h.norm_sub_le_or hx hy with hproj | hcontr
  · linarith [mul_nonneg h.eta_nonneg (norm_nonneg ((x : X) - (y : X)))]
  · linarith [mul_nonneg h.mu_pos.le (norm_nonneg (P (S T x) - P (S T y)))]

end WithProjections

section OnProjections

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
  {V : Set X} {S : 𝒯 → V → V} {B B₁ B₂ : Set V} {T : 𝒯}
  {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]
  {P : V → X_n} {n : ℕ} {η μ κ : ℝ}

lemma IsSqueezingWith.isSqueezingOn
    (h : IsSqueezingWith 𝕜 S B T P n η μ κ) :
    IsSqueezingOn 𝕜 S B T X_n n η μ κ := ⟨P, h⟩

lemma IsSqueezingOn.finiteDimensional
    (h : IsSqueezingOn 𝕜 S B T X_n n η μ κ) :
    FiniteDimensional 𝕜 X_n := h.choose_spec.finiteDimensional
lemma IsSqueezingOn.finrank_eq
    (h : IsSqueezingOn 𝕜 S B T X_n n η μ κ) :
    Module.finrank 𝕜 X_n = n := h.choose_spec.finrank_eq
lemma IsSqueezingOn.eta_nonneg
    (h : IsSqueezingOn 𝕜 S B T X_n n η μ κ) : 0 ≤ η :=
  h.choose_spec.eta_nonneg
lemma IsSqueezingOn.eta_lt_one
    (h : IsSqueezingOn 𝕜 S B T X_n n η μ κ) : η < 1 :=
  h.choose_spec.eta_lt_one
lemma IsSqueezingOn.mu_pos
    (h : IsSqueezingOn 𝕜 S B T X_n n η μ κ) : 0 < μ := h.choose_spec.mu_pos
lemma IsSqueezingOn.kappa_pos
    (h : IsSqueezingOn 𝕜 S B T X_n n η μ κ) : 0 < κ :=
  h.choose_spec.kappa_pos
lemma IsSqueezingOn.mono
    (h : IsSqueezingOn 𝕜 S B₂ T X_n n η μ κ) (hsub : B₁ ⊆ B₂) :
    IsSqueezingOn 𝕜 S B₁ T X_n n η μ κ := let ⟨P, hp⟩ := h; ⟨P, hp.mono hsub⟩

lemma HasGeneralizedSqueezingWith.hasGeneralizedSqueezingOn
    (h : HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ) :
    HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ := ⟨P, h⟩

lemma HasGeneralizedSqueezingOn.finiteDimensional
    (h : HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ) :
    FiniteDimensional 𝕜 X_n := let ⟨_, hp⟩ := h; hp.finiteDimensional
lemma HasGeneralizedSqueezingOn.finrank_eq
    (h : HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ) :
    Module.finrank 𝕜 X_n = n := let ⟨_, hp⟩ := h; hp.finrank_eq
lemma HasGeneralizedSqueezingOn.eta_nonneg
    (h : HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ) :
    0 ≤ η := let ⟨_, hp⟩ := h; hp.eta_nonneg
lemma HasGeneralizedSqueezingOn.eta_lt_one
    (h : HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ) :
    η < 1 := let ⟨_, hp⟩ := h; hp.eta_lt_one
lemma HasGeneralizedSqueezingOn.mu_pos
    (h : HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ) :
    0 < μ := let ⟨_, hp⟩ := h; hp.mu_pos
lemma HasGeneralizedSqueezingOn.kappa_pos
    (h : HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ) :
    0 < κ := let ⟨_, hp⟩ := h; hp.kappa_pos
lemma HasGeneralizedSqueezingOn.mono
    (h : HasGeneralizedSqueezingOn 𝕜 S B₂ T X_n n η μ κ)
    (hsub : B₁ ⊆ B₂) : HasGeneralizedSqueezingOn 𝕜 S B₁ T X_n n η μ κ :=
  let ⟨P, hp⟩ := h; ⟨P, hp.mono hsub⟩

/-- The Banach squeezing property implies the generalized squeezing property with identical
parameters `(n, η, μ, κ)`. -/
theorem IsSqueezingOn.hasGeneralizedSqueezingOn
    (h : IsSqueezingOn 𝕜 S B T X_n n η μ κ) :
    HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ :=
  let ⟨P, hp⟩ := h; ⟨P, hp.hasGeneralizedSqueezingWith⟩

end OnProjections

end SqueezingDefs

/-! ### Quasi-stability and closed-ball Banach–Mazur covering bound -/

section QuasiStabilityAndFirstCover

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
  {V : Set X} {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]

/-- Generalized squeezing on `B` at time `T` with map `P : V → X_n` and parameters `(n, η, μ, κ)`
implies quasi-stability with map `v ↦ (μ : 𝕜) • P (S T v)`, compact seminorm `normSeminorm 𝕜 X_n`,
contraction factor `η`, and Lipschitz constant `κ * μ`. -/
theorem HasGeneralizedSqueezingWith.isQuasiStableWith {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {P : V → X_n} {n : ℕ} {η μ κ : ℝ} (h : HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ) :
    IsQuasiStableWith S B T (normSeminorm 𝕜 X_n) (fun v : V ↦ (μ : 𝕜) • P (S T v)) η (κ * μ) := by
  have := h.finiteDimensional
  refine isQuasiStableWith_iff.mpr ⟨h.eta_nonneg, h.eta_lt_one, mul_pos h.kappa_pos h.mu_pos,
    isCompactSeminorm_normSeminorm 𝕜 X_n, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [← smul_sub, norm_smul, RCLike.norm_ofReal, abs_of_pos h.mu_pos, Subtype.dist_eq,
      dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (h.norm_proj_sub_le hx hy) h.mu_pos.le).trans_eq (by ring)
  · rw [← smul_sub, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos h.mu_pos,
      coe_normSeminorm, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact h.norm_sub_le hx hy

/-- Generalized squeezing on `B` at time `T` implies
`IsQuasiStableOn S B T (normSeminorm 𝕜 X_n) η (κ * μ)`. -/
theorem HasGeneralizedSqueezingOn.isQuasiStableOn {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {n : ℕ} {η μ κ : ℝ} (h : HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ) :
    IsQuasiStableOn S B T (normSeminorm 𝕜 X_n) η (κ * μ) :=
  let ⟨_, hp⟩ := h; hp.isQuasiStableWith.isQuasiStableOn

/-- Squeezing on `B` at time `T` with map `P : V → X_n` implies quasi-stability with `(η, κ * μ)`.
-/
theorem IsSqueezingWith.isQuasiStableWith {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} {P : V → X_n}
    {n : ℕ} {η μ κ : ℝ} (h : IsSqueezingWith 𝕜 S B T P n η μ κ) :
    IsQuasiStableWith S B T (normSeminorm 𝕜 X_n) (fun v : V ↦ (μ : 𝕜) • P (S T v)) η (κ * μ) :=
  h.hasGeneralizedSqueezingWith.isQuasiStableWith

/-- Squeezing on `B` at time `T` implies `IsQuasiStableOn S B T (normSeminorm 𝕜 X_n) η (κ * μ)`. -/
theorem IsSqueezingOn.isQuasiStableOn {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} {n : ℕ} {η μ κ : ℝ}
    (h : IsSqueezingOn 𝕜 S B T X_n n η μ κ) :
    IsQuasiStableOn S B T (normSeminorm 𝕜 X_n) η (κ * μ) :=
  h.hasGeneralizedSqueezingOn.isQuasiStableOn

/-- Every map `S T` satisfying `HasGeneralizedSqueezingOn` on `B` is continuous on `B`. -/
theorem HasGeneralizedSqueezingOn.continuousOn {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {n : ℕ} {η μ κ : ℝ} (h : HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ) :
    ContinuousOn (S T) B := h.isQuasiStableOn.continuousOn

/-- Closed-unit-ball `δ`-capacity bound in an `n`-dimensional normed space `X_n` over `𝕜`. -/
theorem seminormUnitBallCapacity_normSeminorm_le_banachMazur [FiniteDimensional 𝕜 X_n] {n : ℕ}
    (hn : Module.finrank 𝕜 X_n = n) {δ : ℝ} (hδ : 0 < δ) :
    (seminormUnitBallCapacity (normSeminorm 𝕜 X_n) δ : ℝ) ≤
      (1 + 2 * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / δ) ^
        rclikeRealDim 𝕜 n := by
  have hbm_nn : 0 ≤ TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) :=
    TauCeti.banachMazurDist_nonneg
  rw [seminormUnitBallCapacity_apply]
  refine distinguishableCard_real_le_of_forall_finset (by positivity) fun U hU_ball hU_sep ↦ ?_
  simpa only [mul_one] using card_le_of_closedBall_pairwise_separated_banachMazur hn
    zero_le_one hδ (fun x hx ↦ mem_closedBall_zero_iff.mp (hU_ball hx))
    (fun x hx y hy hne ↦ by simpa using hU_sep hx hy hne)

private lemma HasIteratedBallCover.mono_h {W : Type*} [SMul ℕ 𝒯] [PseudoMetricSpace W]
    {S : 𝒯 → W → W} {T : 𝒯} {B : Set W} {k₀ : ℕ} {a b q h₁ h₂ : ℝ}
    (hc : HasIteratedBallCover S T B k₀ a b q h₁) (hle : h₁ ≤ h₂) :
    HasIteratedBallCover S T B k₀ a b q h₂ := by
  refine hasIteratedBallCover_iff.mpr
    ⟨hc.pos_a, hc.pos_b, hc.q_mem_Ioo, hc.one_le_h.trans hle, fun k hk ↦ (hc.bound hk).trans ?_⟩
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hc.one_le_h) hle k)
      hc.pos_b.le)

/-- **Closed-ball Banach–Mazur iterated covering bound for generalized squeezing semigroups** with
contraction factor `q = η + σ` and growth base
`(1 + 4 * κ * μ * d_BM(X_n, EuclideanSpace 𝕜 (Fin n)) / σ) ^ rclikeRealDim 𝕜 n`. -/
theorem hasIteratedBallCover_four_mul_of_hasGeneralizedSqueezingOn [AddMonoid 𝒯]
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} {B : Set V}
    (hB_ne : B.Nonempty) (hB_bdd : IsBounded B) (hB_inv : S T '' B ⊆ B)
    {n : ℕ} {η μ κ : ℝ} (hgs : HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1 (η + σ)
      ((1 + 4 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) ^
        rclikeRealDim 𝕜 n) := by
  have := hgs.finiteDimensional
  have hcov := hasIteratedBallCover_of_isQuasiStableOn hS hB_ne hB_bdd hB_inv
    hgs.isQuasiStableOn hσ
  have hδ : 0 < σ / (2 * (κ * μ)) :=
    div_pos hσ.1 (mul_pos two_pos (mul_pos hgs.kappa_pos hgs.mu_pos))
  refine hcov.mono_h ((seminormUnitBallCapacity_normSeminorm_le_banachMazur
    hgs.finrank_eq hδ).trans_eq ?_)
  congr 2
  have := hgs.kappa_pos.ne'; have := hgs.mu_pos.ne'; have := hσ.1.ne'
  field_simp; ring

end QuasiStabilityAndFirstCover

/-! ### Bieberbach–Urysohn isodiametric conditional-capacity bound and improved covering -/

section IsodiametricImprovement

/-- If `B ⊆ W` is bounded in a pseudometric space `W` and `Q_map : W → X_n` into a
finite-dimensional normed space `X_n` over `𝕜` is `κ`-Lipschitz on `B` (`0 ≤ κ`, `0 ≤ μ`), then
`(x, y) ↦ μ * ‖Q_map x - Q_map y‖` is a sequentially precompact pseudometric on `B`. -/
theorem isPrecompactPseudometricOn_mul_norm_sub_of_lipschitz
    (𝕜 : Type*) [RCLike 𝕜] {W : Type*} [PseudoMetricSpace W]
    {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n] [FiniteDimensional 𝕜 X_n]
    {B : Set W} (hB_bdd : IsBounded B) {Q_map : W → X_n} {κ μ : ℝ} (hκ : 0 ≤ κ) (hμ : 0 ≤ μ)
    (hlip : ∀ x ∈ B, ∀ y ∈ B, ‖Q_map x - Q_map y‖ ≤ κ * dist x y) :
    IsPrecompactPseudometricOn (fun x y ↦ μ * ‖Q_map x - Q_map y‖) B := by
  let K : W → X_n := fun v ↦ (μ : 𝕜) • Q_map v
  rcases Metric.isBounded_iff.mp hB_bdd with ⟨D, hD⟩
  have hKB_bdd : IsBounded (K '' B) := Metric.isBounded_iff.mpr ⟨μ * (κ * max D 0), by
    rintro _ ⟨x, hxB, rfl⟩ _ ⟨y, hyB, rfl⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_left ((hlip x hxB y hyB).trans
      (mul_le_mul_of_nonneg_left ((hD hxB hyB).trans (le_max_left D 0)) hκ)) hμ⟩
  have hprec := ((isCompactSeminorm_normSeminorm 𝕜 X_n).isPrecompactPseudometricOn_sub
    hKB_bdd).comp_mapsTo (mapsTo_image K B)
  have heq : (fun x y : W ↦ (normSeminorm 𝕜 X_n) (K x - K y)) =
      fun x y ↦ μ * ‖Q_map x - Q_map y‖ := by
    ext x y; rw [coe_normSeminorm, ← smul_sub, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hμ]
  rwa [heq] at hprec

/-- **Bieberbach–Urysohn isodiametric conditional-capacity bound**: for any pseudometric space `V`,
subset `B : Set V`, and map `Q_map : V → X_n` (`Module.finrank 𝕜 X_n = n`) satisfying
`‖Q_map x - Q_map y‖ ≤ κ * dist x y` on `B` (`0 ≤ κ`), if `0 < μ`, `A ⊆ B`, `0 < ε`, and `0 < σ`,
then `(diamRestrictedDistinguishableSup (fun x y ↦ μ * ‖Q_map x - Q_map y‖) A ε (σ * ε) : ℝ)` is at
most `(1 + 2 * κ * μ * d_BM(X_n, EuclideanSpace 𝕜 (Fin n)) / σ) ^ rclikeRealDim 𝕜 n`. -/
theorem diamRestrictedDistinguishableSup_le_of_lipschitz_finrank
    {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [PseudoMetricSpace V]
    {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n] [FiniteDimensional 𝕜 X_n]
    {B A : Set V} {Q_map : V → X_n} {n : ℕ} (hn : Module.finrank 𝕜 X_n = n)
    {κ μ ε σ : ℝ} (hκ : 0 ≤ κ) (hμ : 0 < μ)
    (hlip : ∀ x ∈ B, ∀ y ∈ B, ‖Q_map x - Q_map y‖ ≤ κ * dist x y)
    (hAB : A ⊆ B) (hε : 0 < ε) (hσ : 0 < σ) :
    (diamRestrictedDistinguishableSup (fun x y ↦ μ * ‖Q_map x - Q_map y‖) A ε (σ * ε) : ℝ) ≤
      (1 + 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) ^
        rclikeRealDim 𝕜 n := by
  have hbm_nn : 0 ≤ TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) :=
    TauCeti.banachMazurDist_nonneg
  set R : ℝ := (1 + 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) ^
    rclikeRealDim 𝕜 n
  have hR_nn : 0 ≤ R := by positivity
  refine diamRestrictedDistinguishableSup_real_le hR_nn fun F _ hFA hF_bdd hF_diam ↦ ?_
  have hFB : F ⊆ B := hFA.trans hAB
  have hdist_Q : ∀ a ∈ Q_map '' F, ∀ b ∈ Q_map '' F, dist a b ≤ 2 * ε * κ := by
    rintro _ ⟨x, hxF, rfl⟩ _ ⟨y, hyF, rfl⟩
    rw [dist_eq_norm]
    exact (hlip x (hFB hxF) y (hFB hyF)).trans
      ((mul_le_mul_of_nonneg_left ((Metric.dist_le_diam_of_mem hF_bdd hxF hyF).trans hF_diam)
        hκ).trans_eq (by ring))
  have hQ_bdd : IsBounded (Q_map '' F) := Metric.isBounded_iff.mpr ⟨2 * ε * κ, hdist_Q⟩
  have hQ_diam : Metric.diam (Q_map '' F) ≤ 2 * ε * κ :=
    Metric.diam_le_of_forall_dist_le (by positivity) hdist_Q
  refine distinguishableCard_real_le_of_forall_finset hR_nn fun U hUF hU_sep ↦ ?_
  classical
  have hinj : Set.InjOn Q_map U := fun x hx y hy heq ↦ by
    by_contra hne
    have hge : σ * ε ≤ μ * ‖Q_map x - Q_map y‖ := hU_sep hx hy hne
    rw [heq, sub_self, norm_zero, mul_zero] at hge
    linarith [mul_pos hσ hε]
  let W : Finset X_n := U.image Q_map
  have hWQ : (W : Set X_n) ⊆ Q_map '' F := by rw [Finset.coe_image]; exact image_mono hUF
  have hW_sep : (W : Set X_n).Pairwise fun u v ↦ σ * ε / μ ≤ ‖u - v‖ := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, hxU, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hyU, rfl⟩
    exact (div_le_iff₀' hμ).mpr (hU_sep hxU hyU fun h ↦ huv (congrArg Q_map h))
  rw [← Finset.card_image_of_injOn hinj]
  exact card_le_of_diam_pairwise_separated_banachMazur hn hε hσ hμ hκ hQ_bdd hQ_diam hWQ
    hW_sep

section SemigroupCover

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [AddMonoid 𝒯] [NormedAddCommGroup X]
  {V : Set X} {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]

/-- **Improved Bieberbach–Urysohn iterated ball-covering theorem for generalized squeezing
semigroups** at contraction factor `q = η + σ` with growth factor
`(1 + 2 * κ * μ * d_BM(X_n, EuclideanSpace 𝕜 (Fin n)) / σ) ^ rclikeRealDim 𝕜 n`. -/
theorem hasIteratedBallCover_of_hasGeneralizedSqueezingOn
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} {B : Set V}
    (hB_ne : B.Nonempty) (hB_bdd : IsBounded B) (hB_inv : S T '' B ⊆ B)
    {n : ℕ} {η μ κ : ℝ} (hgs : HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1 (η + σ)
      ((1 + 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) ^
        rclikeRealDim 𝕜 n) := by
  rcases hgs with ⟨P, h⟩
  have := h.finiteDimensional
  have hbm_nn : 0 ≤ TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) :=
    TauCeti.banachMazurDist_nonneg
  set H : ℝ := (1 + 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) ^
    rclikeRealDim 𝕜 n
  have hq : η + σ ∈ Set.Ioo 0 1 := ⟨by linarith [h.eta_nonneg, hσ.1], by linarith [hσ.2]⟩
  have hdiv_nn : 0 ≤ 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h.kappa_pos.le) h.mu_pos.le)
      hbm_nn) hσ.1.le
  have hH : 1 ≤ H := one_le_pow₀ (by linarith)
  have hlip : ∀ x ∈ B, ∀ y ∈ B, ‖P (S T x) - P (S T y)‖ ≤ κ * dist x y := fun x hx y hy ↦ by
    simpa only [Subtype.dist_eq, dist_eq_norm] using h.norm_proj_sub_le hx hy
  have hρ := isPrecompactPseudometricOn_mul_norm_sub_of_lipschitz 𝕜 hB_bdd h.kappa_pos.le
    h.mu_pos.le hlip
  refine hasIteratedBallCover_of_step_diamCoveringNumber hS hB_ne hB_bdd hB_inv hq hH
    fun A hAB _ ε hε hfin ↦ ?_
  obtain ⟨hcov_ex, hdiam_le⟩ :=
    diamCoveringNumber_image_le_mul_diamRestrictedDistinguishableSup (f := S T) (hρ.mono hAB)
      h.eta_nonneg
      (fun x hx y hy ↦ by
        simpa only [Subtype.dist_eq, dist_eq_norm] using h.norm_sub_le (hAB hx) (hAB hy))
      hε hσ.1 hfin
  refine ⟨Metric.diamCoveringNumber (2 * ((η + σ) * ε)) (S T '' A),
    Nat.sInf_mem (s := {m : ℕ | Metric.HasDiamCover (2 * ((η + σ) * ε)) (S T '' A) m}) hcov_ex, ?_⟩
  exact (show (Metric.diamCoveringNumber (2 * ((η + σ) * ε)) (S T '' A) : ℝ) ≤
      (Metric.diamCoveringNumber (2 * ε) A : ℝ) *
        (diamRestrictedDistinguishableSup (fun x y ↦ μ * ‖P (S T x) - P (S T y)‖) A ε (σ * ε) : ℝ)
    by exact_mod_cast hdiam_le).trans (mul_le_mul_of_nonneg_left
      (diamRestrictedDistinguishableSup_le_of_lipschitz_finrank h.finrank_eq h.kappa_pos.le
        h.mu_pos hlip hAB hε hσ.1) (Nat.cast_nonneg _))

/-- Existential form of `hasIteratedBallCover_of_hasGeneralizedSqueezingOn`. -/
theorem exists_hasIteratedBallCover_of_hasGeneralizedSqueezingOn
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} {B : Set V}
    (hB_ne : B.Nonempty) (hB_bdd : IsBounded B) (hB_inv : S T '' B ⊆ B)
    {n : ℕ} {η μ κ : ℝ} (hgs : HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ (k₀ : ℕ) (a b : ℝ), HasIteratedBallCover S T B k₀ a b (η + σ)
      ((1 + 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) ^
        rclikeRealDim 𝕜 n) :=
  ⟨0, (3 / 2) * max (Metric.diam B) 1, 1,
    hasIteratedBallCover_of_hasGeneralizedSqueezingOn hS hB_ne hB_bdd hB_inv hgs hσ⟩

/-- Improved iterated ball-covering bound for Banach squeezing semigroups (`IsSqueezingOn`). -/
theorem hasIteratedBallCover_of_isSqueezingOn
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} {B : Set V}
    (hB_ne : B.Nonempty) (hB_bdd : IsBounded B) (hB_inv : S T '' B ⊆ B)
    {n : ℕ} {η μ κ : ℝ} (hsq : IsSqueezingOn 𝕜 S B T X_n n η μ κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1 (η + σ)
      ((1 + 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) ^
        rclikeRealDim 𝕜 n) :=
  hasIteratedBallCover_of_hasGeneralizedSqueezingOn hS hB_ne hB_bdd hB_inv
    hsq.hasGeneralizedSqueezingOn hσ

end SemigroupCover

end IsodiametricImprovement

/-! ### Existence of $T$-discrete exponential attractors in Banach spaces -/

section DiscreteExponentialAttractor

variable {𝒯 : Type*} [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯]
  [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ]
  [SMulPosMono 𝒯 ℝ] [SMulPosStrictMono 𝒯 ℝ]
  {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]

/-- **Existence of $T$-discrete exponential attractors for Banach generalized squeezing
semigroups** on a nonempty closed subset `V` of a Banach space `X` over `𝕜` when either `S` is
asymptotically closed or the bounded absorbing set `B₀` is closed. -/
theorem exists_isDiscreteExponentialAttractor_of_hasGeneralizedSqueezingOn
    {V : Set X} (hV_ne : V.Nonempty) (hV_closed : IsClosed V)
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T)
    {B₀ : Set V} (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    (hcl_or : IsAsymptoticallyClosed S ∨ IsClosed B₀)
    {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]
    {n : ℕ} {η μ κ : ℝ} (hgs : HasGeneralizedSqueezingOn 𝕜 S B₀ T X_n n η μ κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ M₀ : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧ M₀ ⊆ B₀ ∧
      Metric.realUpperBoxDim M₀ ≤ (rclikeRealDim 𝕜 n : ℝ) * Real.logb (1 / (η + σ))
        (1 + 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀) ∧
      (IsAsymptoticallyClosed S → ∃ A : Set V, IsGlobalAttractorSemigroup S A ∧ A ⊆ M₀ ∧
        Metric.realUpperBoxDim A ≤ (rclikeRealDim 𝕜 n : ℝ) * Real.logb (1 / (η + σ))
          (1 + 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ)) := by
  have : Nonempty V := hV_ne.to_subtype
  have : CompleteSpace V := hV_closed.completeSpace_coe
  obtain ⟨M₀, hM₀, hM₀_sub, hM₀_dim, hM₀_attr, hA_ex⟩ :=
    exists_isDiscreteExponentialAttractor_of_asymptoticallyClosed_or_isClosed hS hT hB₀_bdd hB₀_abs
      (hcl_or.imp_right fun hclB ↦ ⟨hclB, hgs.continuousOn⟩)
      fun B hB_sub hB_ne hB_bdd hB_inv ↦
        exists_hasIteratedBallCover_of_hasGeneralizedSqueezingOn hS hB_ne hB_bdd
          (isPositivelyInvariant_iff.mp hB_inv T) (hgs.mono hB_sub) hσ
  rw [Real.logb_pow] at hM₀_dim
  refine ⟨M₀, hM₀, hM₀_sub, hM₀_dim, hM₀_attr, fun hcl ↦ ?_⟩
  obtain ⟨A, hA, hA_sub, hA_dim⟩ := hA_ex hcl
  rw [Real.logb_pow] at hA_dim
  exact ⟨A, hA, hA_sub, hA_dim⟩

/-- **Existence of $T$-discrete exponential attractors for Banach squeezing semigroups**. -/
theorem exists_isDiscreteExponentialAttractor_of_isSqueezingOn
    {V : Set X} (hV_ne : V.Nonempty) (hV_closed : IsClosed V)
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T)
    {B₀ : Set V} (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    (hcl_or : IsAsymptoticallyClosed S ∨ IsClosed B₀)
    {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]
    {n : ℕ} {η μ κ : ℝ} (hsq : IsSqueezingOn 𝕜 S B₀ T X_n n η μ κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ M₀ : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧ M₀ ⊆ B₀ ∧
      Metric.realUpperBoxDim M₀ ≤ (rclikeRealDim 𝕜 n : ℝ) * Real.logb (1 / (η + σ))
        (1 + 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀) ∧
      (IsAsymptoticallyClosed S → ∃ A : Set V, IsGlobalAttractorSemigroup S A ∧ A ⊆ M₀ ∧
        Metric.realUpperBoxDim A ≤ (rclikeRealDim 𝕜 n : ℝ) * Real.logb (1 / (η + σ))
          (1 + 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ)) :=
  exists_isDiscreteExponentialAttractor_of_hasGeneralizedSqueezingOn hV_ne hV_closed hS hT hB₀_bdd
    hB₀_abs hcl_or hsq.hasGeneralizedSqueezingOn hσ

end DiscreteExponentialAttractor

/-! ### Hilbert-space specialization and orthogonal-projection cone characterizations -/

section HilbertSqueezing

section InnerProduct

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  {V : Set X}

private lemma norm_orthogonalProjectionOnto_sub (X_n : Submodule 𝕜 X) [FiniteDimensional 𝕜 X_n]
    (u w : X) :
    ‖X_n.orthogonalProjectionOnto u - X_n.orthogonalProjectionOnto w‖ =
      ‖X_n.starProjection (u - w)‖ := by
  rw [← map_sub, ← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]

/-- Characterization of `IsSqueezingWith` for `fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)`
directly in terms of `X_n.starProjection`. -/
theorem isSqueezingWith_orthogonalProjectionOnto_iff {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    (X_n : Submodule 𝕜 X) [FiniteDimensional 𝕜 X_n] {n : ℕ} {η μ κ : ℝ} :
    IsSqueezingWith 𝕜 S B T (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)) n η μ κ ↔
      Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < μ ∧ 0 < κ ∧
        (∀ x ∈ B, ∀ y ∈ B,
          μ * ‖X_n.starProjection ((S T x : X) - (S T y : X))‖ < ‖(S T x : X) - (S T y : X)‖ →
            ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖) ∧
        ∀ x ∈ B, ∀ y ∈ B,
          ‖X_n.starProjection ((S T x : X) - (S T y : X))‖ ≤ κ * ‖(x : X) - (y : X)‖ := by
  rw [isSqueezingWith_iff]
  simp only [‹FiniteDimensional 𝕜 X_n›, true_and, norm_orthogonalProjectionOnto_sub]

/-- Characterization of `HasGeneralizedSqueezingWith` for
`fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)` directly in terms of `X_n.starProjection`. -/
theorem hasGeneralizedSqueezingWith_orthogonalProjectionOnto_iff {S : 𝒯 → V → V} {B : Set V}
    {T : 𝒯} (X_n : Submodule 𝕜 X) [FiniteDimensional 𝕜 X_n] {n : ℕ} {η μ κ : ℝ} :
    HasGeneralizedSqueezingWith 𝕜 S B T (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X))
        n η μ κ ↔
      Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < μ ∧ 0 < κ ∧
        (∀ x ∈ B, ∀ y ∈ B, ‖(S T x : X) - (S T y : X)‖ ≤
          η * ‖(x : X) - (y : X)‖ + μ * ‖X_n.starProjection ((S T x : X) - (S T y : X))‖) ∧
        ∀ x ∈ B, ∀ y ∈ B,
          ‖X_n.starProjection ((S T x : X) - (S T y : X))‖ ≤ κ * ‖(x : X) - (y : X)‖ := by
  rw [hasGeneralizedSqueezingWith_iff]
  simp only [‹FiniteDimensional 𝕜 X_n›, true_and, norm_orthogonalProjectionOnto_sub]

/-- **Hilbert-subspace iterated ball-covering bound** with growth base
`(1 + 2 * κ * μ / σ) ^ rclikeRealDim 𝕜 n`. -/
theorem hasIteratedBallCover_of_hasGeneralizedSqueezingOn_submodule [AddMonoid 𝒯]
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} {B : Set V}
    (hB_ne : B.Nonempty) (hB_bdd : IsBounded B) (hB_inv : S T '' B ⊆ B)
    (X_n : Submodule 𝕜 X) {n : ℕ} {η μ κ : ℝ}
    (hgs : HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1 (η + σ)
      ((1 + 2 * κ * μ / σ) ^ rclikeRealDim 𝕜 n) := by
  have := hgs.finiteDimensional
  have hcov := hasIteratedBallCover_of_hasGeneralizedSqueezingOn hS hB_ne hB_bdd hB_inv hgs hσ
  have heq := one_add_mul_banachMazurDist_submodule_pow_rclikeRealDim X_n hgs.finrank_eq
    (2 * κ * μ / σ)
  rwa [show 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ =
    (2 * κ * μ / σ) * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) by ring, heq]
    at hcov

/-- **Contraction collapse of Hilbert squeezing for `μ < 1`**: with orthogonal projection
`X_n.starProjection`, if `0 ≤ η` and `μ < 1`, the squeezing implication forces `S T` to be
unconditionally `η`-Lipschitz on `B`. -/
theorem norm_sub_le_of_mu_lt_one_starProjection {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    (X_n : Submodule 𝕜 X) [FiniteDimensional 𝕜 X_n] {η μ : ℝ} (hη : 0 ≤ η) (hμ : μ < 1)
    (ha : ∀ x ∈ B, ∀ y ∈ B,
      μ * ‖X_n.starProjection ((S T x : X) - (S T y : X))‖ < ‖(S T x : X) - (S T y : X)‖ →
        ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖ := by
  set z : X := (S T x : X) - (S T y : X)
  rcases eq_or_ne z 0 with hz0 | hzne
  · rw [hz0, norm_zero]; exact mul_nonneg hη (norm_nonneg _)
  · refine ha x hx y hy ?_
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    have hp_le : ‖X_n.starProjection z‖ ≤ ‖z‖ := norm_starProjection_le_self X_n z
    rcases le_or_gt μ 0 with hμ0 | hμ_pos
    · exact (mul_nonpos_of_nonpos_of_nonneg hμ0 (norm_nonneg _)).trans_lt hz_pos
    · exact (mul_le_mul_of_nonneg_left hp_le hμ_pos.le).trans_lt
        ((mul_lt_mul_of_pos_right hμ hz_pos).trans_eq (one_mul _))

/-- Under `IsSqueezingWith` with `X_n.orthogonalProjectionOnto` and `μ < 1`, `S T` is an
`η`-contraction on `B`. -/
theorem IsSqueezingWith.norm_sub_le_of_mu_lt_one {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {X_n : Submodule 𝕜 X} [FiniteDimensional 𝕜 X_n] {n : ℕ} {η μ κ : ℝ}
    (hsq : IsSqueezingWith 𝕜 S B T (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)) n η μ κ)
    (hμ : μ < 1) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖ :=
  norm_sub_le_of_mu_lt_one_starProjection X_n hsq.eta_nonneg hμ
    ((isSqueezingWith_orthogonalProjectionOnto_iff X_n).mp hsq).2.2.2.2.2.1 hx hy

/-- **Pythagorean cone equivalence (`<` form)**: for `0 ≤ α` and `z : X`,
`√(1 + α²) * ‖X_n.starProjection z‖ < ‖z‖` holds iff
`α * ‖X_n.starProjection z‖ < ‖z - X_n.starProjection z‖`. -/
theorem sqrt_one_add_sq_mul_norm_starProjection_lt_iff (X_n : Submodule 𝕜 X)
    [FiniteDimensional 𝕜 X_n] {α : ℝ} (hα : 0 ≤ α) (z : X) :
    Real.sqrt (1 + α ^ 2) * ‖X_n.starProjection z‖ < ‖z‖ ↔
      α * ‖X_n.starProjection z‖ < ‖z - X_n.starProjection z‖ := by
  rw [← sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _),
    ← sq_lt_sq₀ (mul_nonneg hα (norm_nonneg _)) (norm_nonneg _),
    mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    norm_sq_eq_norm_sq_starProjection_add_sub X_n z]
  constructor <;> intro h <;> linarith

/-- **Pythagorean cone equivalence (`≤` form)**: for `0 ≤ α` and `z : X`,
`‖z‖ ≤ √(1 + α²) * ‖X_n.starProjection z‖` holds iff
`‖z - X_n.starProjection z‖ ≤ α * ‖X_n.starProjection z‖`. -/
theorem norm_le_sqrt_one_add_sq_mul_norm_starProjection_iff (X_n : Submodule 𝕜 X)
    [FiniteDimensional 𝕜 X_n] {α : ℝ} (hα : 0 ≤ α) (z : X) :
    ‖z‖ ≤ Real.sqrt (1 + α ^ 2) * ‖X_n.starProjection z‖ ↔
      ‖z - X_n.starProjection z‖ ≤ α * ‖X_n.starProjection z‖ := by
  rw [← not_lt, sqrt_one_add_sq_mul_norm_starProjection_lt_iff X_n hα z, not_lt]

/-- **Orthogonal-projection `μ = √(1 + α²)` squeezing characterization (implication form)** for
`0 ≤ α`. -/
theorem isSqueezingWith_orthogonalProjectionOnto_sqrt_iff {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    (X_n : Submodule 𝕜 X) [FiniteDimensional 𝕜 X_n] {n : ℕ} {η α κ : ℝ} (hα : 0 ≤ α) :
    IsSqueezingWith 𝕜 S B T (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X))
        n η (Real.sqrt (1 + α ^ 2)) κ ↔
      Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < κ ∧
        (∀ x ∈ B, ∀ y ∈ B,
          α * ‖X_n.starProjection ((S T x : X) - (S T y : X))‖ <
              ‖((S T x : X) - (S T y : X)) - X_n.starProjection ((S T x : X) - (S T y : X))‖ →
            ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖) ∧
        ∀ x ∈ B, ∀ y ∈ B,
          ‖X_n.starProjection ((S T x : X) - (S T y : X))‖ ≤ κ * ‖(x : X) - (y : X)‖ := by
  have hsqrt_pos : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos_of_pos (by positivity)
  rw [isSqueezingWith_orthogonalProjectionOnto_iff]
  simp only [hsqrt_pos, true_and, sqrt_one_add_sq_mul_norm_starProjection_lt_iff X_n hα]

/-- **Orthogonal-projection `μ = √(1 + α²)` squeezing characterization (disjunctive form)** for
`0 ≤ α`. -/
theorem isSqueezingWith_orthogonalProjectionOnto_sqrt_iff_or {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    (X_n : Submodule 𝕜 X) [FiniteDimensional 𝕜 X_n] {n : ℕ} {η α κ : ℝ} (hα : 0 ≤ α) :
    IsSqueezingWith 𝕜 S B T (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X))
        n η (Real.sqrt (1 + α ^ 2)) κ ↔
      Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < κ ∧
        (∀ x ∈ B, ∀ y ∈ B,
          ‖((S T x : X) - (S T y : X)) - X_n.starProjection ((S T x : X) - (S T y : X))‖ ≤
            α * ‖X_n.starProjection ((S T x : X) - (S T y : X))‖ ∨
            ‖(S T x : X) - (S T y : X)‖ ≤ η * ‖(x : X) - (y : X)‖) ∧
        ∀ x ∈ B, ∀ y ∈ B,
          ‖X_n.starProjection ((S T x : X) - (S T y : X))‖ ≤ κ * ‖(x : X) - (y : X)‖ := by
  rw [isSqueezingWith_orthogonalProjectionOnto_sqrt_iff X_n hα]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (and_congr_left' ?_))))
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [imp_iff_not_or, not_lt]

end InnerProduct

section HilbertDiscreteAttractor

variable {𝒯 : Type*} [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯]
  [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ]
  [SMulPosMono 𝒯 ℝ] [SMulPosStrictMono 𝒯 ℝ]
  {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [CompleteSpace X]

/-- **Hilbert-space $T$-discrete exponential attractor existence for generalized squeezing
semigroups** with respect to an `n`-dimensional subspace `X_n : Submodule 𝕜 X`. -/
theorem exists_isDiscreteExponentialAttractor_of_hasGeneralizedSqueezingOn_submodule
    {V : Set X} (hV_ne : V.Nonempty) (hV_closed : IsClosed V)
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T)
    {B₀ : Set V} (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    (hcl_or : IsAsymptoticallyClosed S ∨ IsClosed B₀)
    (X_n : Submodule 𝕜 X)
    {n : ℕ} {η μ κ : ℝ} (hgs : HasGeneralizedSqueezingOn 𝕜 S B₀ T X_n n η μ κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ M₀ : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧ M₀ ⊆ B₀ ∧
      Metric.realUpperBoxDim M₀ ≤
        (rclikeRealDim 𝕜 n : ℝ) * Real.logb (1 / (η + σ)) (1 + 2 * κ * μ / σ) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀) ∧
      (IsAsymptoticallyClosed S → ∃ A : Set V, IsGlobalAttractorSemigroup S A ∧ A ⊆ M₀ ∧
        Metric.realUpperBoxDim A ≤
          (rclikeRealDim 𝕜 n : ℝ) * Real.logb (1 / (η + σ)) (1 + 2 * κ * μ / σ)) := by
  have := hgs.finiteDimensional
  have hdim_eq : (rclikeRealDim 𝕜 n : ℝ) * Real.logb (1 / (η + σ))
        (1 + 2 * κ * μ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) =
      (rclikeRealDim 𝕜 n : ℝ) * Real.logb (1 / (η + σ)) (1 + 2 * κ * μ / σ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · rw [banachMazurDist_submodule_euclideanSpace_eq_one X_n hgs.finrank_eq hn_pos, mul_one]
  obtain ⟨M₀, hM₀, hM₀_sub, hM₀_dim, hM₀_attr, hA_ex⟩ :=
    exists_isDiscreteExponentialAttractor_of_hasGeneralizedSqueezingOn hV_ne hV_closed hS hT
      hB₀_bdd hB₀_abs hcl_or hgs hσ
  rw [hdim_eq] at hM₀_dim
  refine ⟨M₀, hM₀, hM₀_sub, hM₀_dim, hM₀_attr, fun hcl ↦ ?_⟩
  obtain ⟨A, hA, hA_sub, hA_dim⟩ := hA_ex hcl
  exact ⟨A, hA, hA_sub, hdim_eq ▸ hA_dim⟩

/-- **Hilbert-space $T$-discrete exponential attractor existence for orthogonal-projection
squeezing semigroups** (`IsSqueezingWith` with `X_n.orthogonalProjectionOnto`). -/
theorem exists_isDiscreteExponentialAttractor_of_isSqueezingWith_orthogonalProjection
    {V : Set X} (hV_ne : V.Nonempty) (hV_closed : IsClosed V)
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T)
    {B₀ : Set V} (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    (hcl_or : IsAsymptoticallyClosed S ∨ IsClosed B₀)
    (X_n : Submodule 𝕜 X) [FiniteDimensional 𝕜 X_n] {n : ℕ} {η μ κ : ℝ}
    (hsq : IsSqueezingWith 𝕜 S B₀ T (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)) n η μ κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ M₀ : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧ M₀ ⊆ B₀ ∧
      Metric.realUpperBoxDim M₀ ≤
        (rclikeRealDim 𝕜 n : ℝ) * Real.logb (1 / (η + σ)) (1 + 2 * κ * μ / σ) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀) ∧
      (IsAsymptoticallyClosed S → ∃ A : Set V, IsGlobalAttractorSemigroup S A ∧ A ⊆ M₀ ∧
        Metric.realUpperBoxDim A ≤
          (rclikeRealDim 𝕜 n : ℝ) * Real.logb (1 / (η + σ)) (1 + 2 * κ * μ / σ)) :=
  exists_isDiscreteExponentialAttractor_of_hasGeneralizedSqueezingOn_submodule hV_ne hV_closed hS
    hT hB₀_bdd hB₀_abs hcl_or X_n hsq.hasGeneralizedSqueezingWith.hasGeneralizedSqueezingOn hσ

end HilbertDiscreteAttractor

end HilbertSqueezing

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive witness for `IsSqueezingOn` on any nontrivial real normed space `X` via
`expContractionFlow 1`, moving a unit vector at `T = 1`. -/
theorem exists_isSqueezingOn_expContractionFlow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] :
    ∃ v ∈ ({u : ↥(Set.univ : Set X) | ‖(u : X)‖ ≤ 1} : Set ↥(Set.univ : Set X)),
      (⟨expContractionFlow 1 (1 : ℝ) (v : X), trivial⟩ : ↥(Set.univ : Set X)) ≠ v ∧
      IsSqueezingOn ℝ
        (fun (t : ℝ≥0) (u : ↥(Set.univ : Set X)) ↦ ⟨expContractionFlow 1 t u.1, trivial⟩)
        {u | ‖(u : X)‖ ≤ 1} (1 : ℝ≥0) ℝ 1 (Real.exp (-1)) 1 1 := by
  rcases exists_ne (0 : X) with ⟨w, hw⟩
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let x : X := ‖w‖⁻¹ • w
  let v : ↥(Set.univ : Set X) := ⟨x, trivial⟩
  have hx_norm : ‖x‖ = 1 := by
    dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']
  have hx_ne : x ≠ 0 := smul_ne_zero (inv_ne_zero hw_pos.ne') hw
  have hmove : (⟨expContractionFlow 1 (1 : ℝ) x, trivial⟩ : ↥(Set.univ : Set X)) ≠ v := fun heq ↦ by
    have hx_eq : expContractionFlow 1 (1 : ℝ) x = x := congrArg Subtype.val heq
    rw [expContractionFlow_apply, neg_mul, mul_one] at hx_eq
    have hsub : (Real.exp (-1) - 1) • x = 0 := by rw [sub_smul, one_smul, hx_eq, sub_self]
    exact hx_ne ((smul_eq_zero.mp hsub).resolve_left
      (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by norm_num)).ne))
  refine ⟨v, hx_norm.le, hmove, ⟨fun _ ↦ 0, inferInstance, Module.finrank_self ℝ,
    (Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by norm_num), zero_lt_one, zero_lt_one,
    fun a _ b _ _ ↦ ?_, fun _ _ _ _ ↦ by simp⟩⟩
  simp only [NNReal.coe_one, expContractionFlow_apply, neg_mul, one_mul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, le_rfl]

/-- **Non-contractive positive witness for `IsSqueezingWith` on `EuclideanSpace ℝ (Fin 2)`**: the
anisotropic semigroup `S t (x₀, x₁) = (x₀, e^{-t} x₁)` satisfies `IsSqueezingWith` on `univ` at
`T = 1` (`n = 1`, `η = √2 * e^{-1} < 1`, `μ = √2`, `κ = 1`), yet fixes `(1, 0)` and `(0, 0)`. -/
theorem exists_isSqueezingWith_not_contraction_euclideanSpace :
    ∃ S : ℝ≥0 → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) →
        ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ P : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) → ℝ,
      ∃ x y : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        IsTimeSemigroup S ∧
        IsSqueezingWith ℝ S Set.univ (1 : ℝ≥0) P 1 (Real.sqrt 2 * Real.exp (-1)) (Real.sqrt 2) 1 ∧
        x ≠ y ∧
        ‖(S 1 x : EuclideanSpace ℝ (Fin 2)) - (S 1 y : EuclideanSpace ℝ (Fin 2))‖ =
          ‖(x : EuclideanSpace ℝ (Fin 2)) - (y : EuclideanSpace ℝ (Fin 2))‖ := by
  let U := ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
  let S : ℝ≥0 → U → U := fun t u ↦ ⟨WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then u.1.ofLp 0 else Real.exp (-(t : ℝ)) * u.1.ofLp 1), trivial⟩
  let P : U → ℝ := fun u ↦ u.1.ofLp 0
  let x : U := ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0), trivial⟩
  let y : U := ⟨0, trivial⟩
  have hnorm_sq : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ^ 2 = (w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2 := by
    intro w; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hS_semi : IsTimeSemigroup S := isTimeSemigroup_iff.mpr
    ⟨fun u ↦ by ext i; fin_cases i <;> simp [S],
      fun s t u ↦ by
        ext i; fin_cases i
        · simp [S]
        · simp [S, NNReal.coe_add, Real.exp_add]; ring⟩
  have hη_lt : Real.sqrt 2 * Real.exp (-1) < 1 := by
    have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.sqrt 2 * Real.exp (-1) < 2 * Real.exp (-1) :=
          mul_lt_mul_of_pos_right hsqrt2 (Real.exp_pos _)
      _ ≤ Real.exp 1 * Real.exp (-1) := mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hsq : IsSqueezingWith ℝ S Set.univ (1 : ℝ≥0) P 1
      (Real.sqrt 2 * Real.exp (-1)) (Real.sqrt 2) 1 := by
    refine ⟨inferInstance, Module.finrank_self ℝ, by positivity, hη_lt,
      Real.sqrt_pos.mpr zero_lt_two, zero_lt_one, fun a _ b _ hlt ↦ ?_, fun a _ b _ ↦ ?_⟩
    · have hlt_sq := (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr hlt
      have hS_eq : ‖(S 1 a : EuclideanSpace ℝ (Fin 2)) - (S 1 b : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          (a.1.ofLp 0 - b.1.ofLp 0) ^ 2 + (Real.exp (-1) * (a.1.ofLp 1 - b.1.ofLp 1)) ^ 2 := by
        rw [hnorm_sq]; simp only [S, NNReal.coe_one, WithLp.ofLp_sub, Pi.sub_apply]; norm_num; ring
      rw [mul_pow, Real.sq_sqrt zero_le_two, show ‖P (S 1 a) - P (S 1 b)‖ ^ 2 =
        (a.1.ofLp 0 - b.1.ofLp 0) ^ 2 by simp [P, S, Real.norm_eq_abs, sq_abs], hS_eq] at hlt_sq
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hS_eq, mul_pow (Real.sqrt 2 * Real.exp (-1)), mul_pow (Real.sqrt 2),
        Real.sq_sqrt zero_le_two, hnorm_sq]
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
      nlinarith [sq_nonneg (a.1.ofLp 0 - b.1.ofLp 0),
        sq_nonneg (Real.exp (-1) * (a.1.ofLp 0 - b.1.ofLp 0))]
    · rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hnorm_sq]; simp only [P, S, Real.norm_eq_abs, sq_abs, ↓reduceIte, WithLp.ofLp_sub,
        Pi.sub_apply]
      nlinarith [sq_nonneg (a.1.ofLp 1 - b.1.ofLp 1)]
  have hxy_ne : x ≠ y := fun heq ↦ by
    have h0 : x.1.ofLp 0 = y.1.ofLp 0 := congrArg (fun u ↦ u.1.ofLp 0) heq; simp [x, y] at h0
  have hS1_eq : (S 1 x : EuclideanSpace ℝ (Fin 2)) - (S 1 y : EuclideanSpace ℝ (Fin 2)) =
      (x : EuclideanSpace ℝ (Fin 2)) - (y : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp [S, x, y]
  exact ⟨S, P, x, y, hS_semi, hsq, hxy_ne, congrArg norm hS1_eq⟩

/-- **Infinite-dimensional negative witness for `HasGeneralizedSqueezingOn` on `ℓ^∞(ℕ, ℝ)`**. -/
theorem not_hasGeneralizedSqueezingOn_id_closedBall_lp_top
    (X_n : Type*) [NormedAddCommGroup X_n] [NormedSpace ℝ X_n]
    (n : ℕ) (η μ κ : ℝ) :
    ¬ HasGeneralizedSqueezingOn ℝ
        (fun (_ : ℝ≥0) (v : ↥(Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) ⊤))) ↦ v)
        {v | ‖(v : lp (fun _ : ℕ ↦ ℝ) ⊤)‖ ≤ 1} (1 : ℝ≥0) X_n n η μ κ := by
  intro hgs
  rcases hgs.isQuasiStableOn with ⟨K, hK⟩
  rcases isQuasiStableWith_iff.mp hK with ⟨hη0, hη1, hκμ, hp, hlip, hdist⟩
  exact not_isQuasiStableOn_id_closedBall_lp_top (normSeminorm ℝ X_n) η (κ * μ)
    ⟨fun x ↦ K ⟨x, trivial⟩, isQuasiStableWith_iff.mpr ⟨hη0, hη1, hκμ, hp,
      fun x hx y hy ↦ hlip ⟨x, trivial⟩ (mem_closedBall_zero_iff.mp hx)
        ⟨y, trivial⟩ (mem_closedBall_zero_iff.mp hy),
      fun x hx y hy ↦ hdist ⟨x, trivial⟩ (mem_closedBall_zero_iff.mp hx)
        ⟨y, trivial⟩ (mem_closedBall_zero_iff.mp hy)⟩⟩

/-- **Infinite-dimensional negative witness for `IsSqueezingOn` on `ℓ^∞(ℕ, ℝ)`**. -/
theorem not_isSqueezingOn_id_closedBall_lp_top
    (X_n : Type*) [NormedAddCommGroup X_n] [NormedSpace ℝ X_n]
    (n : ℕ) (η μ κ : ℝ) :
    ¬ IsSqueezingOn ℝ
        (fun (_ : ℝ≥0) (v : ↥(Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) ⊤))) ↦ v)
        {v | ‖(v : lp (fun _ : ℕ ↦ ℝ) ⊤)‖ ≤ 1} (1 : ℝ≥0) X_n n η μ κ :=
  fun hsq ↦ not_hasGeneralizedSqueezingOn_id_closedBall_lp_top X_n n η μ κ
    hsq.hasGeneralizedSqueezingOn

end Witnesses

end Papers.arxiv_2506_10388
