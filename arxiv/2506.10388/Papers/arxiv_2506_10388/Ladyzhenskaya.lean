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

public import Papers.arxiv_2506_10388.Smoothing
public import Papers.arxiv_2506_10388.Squeezing

/-!
# Semigroups of Ladyzhenskaya Type and the Exponential Attractor Panorama Hierarchy

This module formalizes Section 7 (`\label{sec:Lad}`, lines 1133–1312) and completes the Figure 2
panorama hierarchy bridges (Section 1, lines 172 and 189–207, and Section 6, line 1002) of
R. Czaja and S. Sonner, *A panoramic view of exponential attractors* (arXiv:2506.10388), uniformly
over general time types `𝒯`, scalar fields `{𝕜 : Type*} [RCLike 𝕜]` (`ℝ` or `ℂ`), and dimensions
`n : ℕ` (including `0`):
1. Ladyzhenskaya-type semigroups (`IsLadyzhenskayaWith`, `IsLadyzhenskayaOn`) in normed spaces with
   respect to an `n`-dimensional subspace `X_n : Submodule 𝕜 X` and map `P : V → X_n`,
   submodule-norm and `starProjection` characterizations, Lipschitz continuity, and `ContinuousOn`.
2. Explicit Figure 2 hierarchy bridge from generalized squeezing (and squeezing) to generalized
   smoothing (`HasGeneralizedSqueezingWith.hasGeneralizedSmoothingWith`,
   `HasGeneralizedSqueezingOn.hasGeneralizedSmoothingOn`).
3. Comparison with Banach and Hilbert squeezing semigroups: Banach triangle-inequality reduction
   with `((1 + 1 / α) * η, 1 + α, κ)`, Hilbert Pythagorean reduction with
   `(√(1 + 1 / α²) * η, √(1 + α²), κ)`, and Hilbert orthogonal-projection `μ = 1` squeezing to
   Ladyzhenskaya.
4. Implications from Ladyzhenskaya-type semigroups to Type I smoothing (`C(T) = (I - P) S(T)`,
   `M(T) = P S(T)`, `ι = X_n.subtypeL`) and generalized squeezing (`μ = 1`), Banach iterated ball
   covering, and Banach $T$-discrete exponential attractors.
5. Reverse implication in inner product spaces from Type I smoothing to orthogonal-projection
   Ladyzhenskaya-type semigroups via compact-operator finite-dimensional approximation, and exact
   coincidence of the two classes in inner product spaces.
6. Sharpened Hilbert Pythagorean two-scale covering refinement (`q = √(σ² + η²)`,
   `h = (1 + 2 * κ / σ) ^ 𝐧` for `σ ∈ (0, √(1 - η²))`) and $T$-discrete exponential attractors.
7. `[Nontrivial]` positive witnesses (including an expanding non-contractive orthogonal-projection
   Ladyzhenskaya flow on `EuclideanSpace ℝ (Fin 2)`) and infinite-dimensional `ℓ^∞(ℕ, ℝ)` negative
   witnesses.

## Main declarations

* `Papers.arxiv_2506_10388.IsLadyzhenskayaWith`, `Papers.arxiv_2506_10388.IsLadyzhenskayaOn`,
  `Papers.arxiv_2506_10388.isLadyzhenskayaWith_iff_submodule_norm`,
  `Papers.arxiv_2506_10388.isLadyzhenskayaWith_orthogonalProjectionOnto_iff`.
* `Papers.arxiv_2506_10388.HasGeneralizedSqueezingWith.hasGeneralizedSmoothingWith`,
  `Papers.arxiv_2506_10388.HasGeneralizedSqueezingOn.hasGeneralizedSmoothingOn`,
  `Papers.arxiv_2506_10388.IsSqueezingWith.hasGeneralizedSmoothingWith`,
  `Papers.arxiv_2506_10388.IsSqueezingOn.hasGeneralizedSmoothingOn`.
* `Papers.arxiv_2506_10388.IsLadyzhenskayaWith.isSqueezingWith`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaOn.isSqueezingOn`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaOn.isQuasiStableOn_mul_add`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_mul_add_of_isLadyzhenskayaOn`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaWith.isSqueezingWith_orthogonalProjection`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_sqrt_of_isLadyzhenskayaWith_orthogonalProjection`,
  `Papers.arxiv_2506_10388.IsSqueezingWith.isLadyzhenskayaWith_orthogonalProjection`.
* `Papers.arxiv_2506_10388.IsLadyzhenskayaWith.hasSmoothingTypeIWith`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaOn.hasSmoothingTypeIOn`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaWith.hasGeneralizedSqueezingWith`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaOn.hasGeneralizedSqueezingOn`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_of_isLadyzhenskayaOn`,
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_isLadyzhenskayaOn`.
* `Papers.arxiv_2506_10388.exists_submodule_norm_sub_starProjection_le_of_isCompactOperator`,
  `Papers.arxiv_2506_10388.exists_isLadyzhenskayaWith_of_hasSmoothingTypeIOn`,
  `Papers.arxiv_2506_10388.exists_isLadyzhenskayaOn_of_hasSmoothingTypeIOn`,
  `exists_hasSmoothingTypeIOn_iff_exists_isLadyzhenskayaWith_orthogonalProjection`,
  `Papers.arxiv_2506_10388.exists_hasSmoothingTypeIOn_iff_exists_isLadyzhenskayaOn`.
* `Papers.arxiv_2506_10388.diamRestrictedDistinguishableSup_starProjection_le`,
  `diamCoveringNumber_image_sqrt_le_of_isLadyzhenskayaWith_orthogonalProjection`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_of_isLadyzhenskayaWith_orthogonalProjection`,
  `exists_isDiscreteExponentialAttractor_of_isLadyzhenskayaWith_orthogonalProjection`.
* `Papers.arxiv_2506_10388.exists_isLadyzhenskayaOn_expContractionFlow`,
  `Papers.arxiv_2506_10388.exists_isLadyzhenskayaWith_not_contraction_euclideanSpace`,
  `Papers.arxiv_2506_10388.not_isLadyzhenskayaOn_id_closedBall_lp_top`.

## Source correspondence

Corresponds to `Czaja-Sonner.tex`:
* Section 1, Figure 2 panorama diagram (lines 189–207) and Section 6 (line 1002), generalized
  squeezing $\implies$ generalized smoothing:
  `Papers.arxiv_2506_10388.HasGeneralizedSqueezingWith.hasGeneralizedSmoothingWith`,
  `Papers.arxiv_2506_10388.HasGeneralizedSqueezingOn.hasGeneralizedSmoothingOn`,
  `Papers.arxiv_2506_10388.IsSqueezingWith.hasGeneralizedSmoothingWith`,
  `Papers.arxiv_2506_10388.IsSqueezingOn.hasGeneralizedSmoothingOn`.
* Section 7, Definition 7.1 (`\label{defn:LADY}`, lines 1138–1152):
  `Papers.arxiv_2506_10388.IsLadyzhenskayaWith`, `Papers.arxiv_2506_10388.IsLadyzhenskayaOn`,
  `Papers.arxiv_2506_10388.isLadyzhenskayaWith_iff_submodule_norm`,
  `Papers.arxiv_2506_10388.isLadyzhenskayaWith_orthogonalProjectionOnto_iff`.
* Section 7, Remark 7.2 (`\label{e:INSTEADOFPYTHAGORAS}`, lines 1154–1190):
  `Papers.arxiv_2506_10388.IsLadyzhenskayaWith.isSqueezingWith`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaOn.isSqueezingOn`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaOn.isQuasiStableOn_mul_add`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_mul_add_of_isLadyzhenskayaOn`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaWith.isSqueezingWith_orthogonalProjection`,
  `hasIteratedBallCover_sqrt_of_isLadyzhenskayaWith_orthogonalProjection`,
  `Papers.arxiv_2506_10388.IsSqueezingWith.isLadyzhenskayaWith_orthogonalProjection`.
* Section 7, Proposition 7.3 (`\label{pro:LAD_SQ_SM}`, lines 1194–1226):
  `Papers.arxiv_2506_10388.IsLadyzhenskayaWith.hasSmoothingTypeIWith`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaOn.hasSmoothingTypeIOn`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaWith.hasGeneralizedSqueezingWith`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaOn.hasGeneralizedSqueezingOn`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaWith.isQuasiStableWith`,
  `Papers.arxiv_2506_10388.IsLadyzhenskayaOn.isQuasiStableOn`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_of_isLadyzhenskayaOn`,
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_isLadyzhenskayaOn`.
* Section 1 (line 172) and Section 7, Proposition 7.4 (`\label{e:SMALLIMINUSP}`, lines 1229–1263):
  `Papers.arxiv_2506_10388.exists_submodule_norm_sub_starProjection_le_of_isCompactOperator`,
  `Papers.arxiv_2506_10388.exists_isLadyzhenskayaWith_of_hasSmoothingTypeIOn`,
  `Papers.arxiv_2506_10388.exists_isLadyzhenskayaWith_max_of_hasSmoothingTypeIOn`,
  `Papers.arxiv_2506_10388.exists_isLadyzhenskayaWith_norm_of_hasSmoothingTypeIOn`,
  `Papers.arxiv_2506_10388.exists_isLadyzhenskayaOn_of_hasSmoothingTypeIOn`,
  `exists_hasSmoothingTypeIOn_iff_exists_isLadyzhenskayaWith_orthogonalProjection`,
  `Papers.arxiv_2506_10388.exists_hasSmoothingTypeIOn_iff_exists_isLadyzhenskayaOn`.
* Section 7, Proposition 7.5 (`\label{prop:LAD}`,
  lines 1267–1299) and Theorem 7.6 (lines 1303–1311):
  `Papers.arxiv_2506_10388.diamRestrictedDistinguishableSup_starProjection_le`,
  `diamCoveringNumber_image_sqrt_le_of_isLadyzhenskayaWith_orthogonalProjection`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_of_isLadyzhenskayaWith_orthogonalProjection`,
  `exists_isDiscreteExponentialAttractor_of_isLadyzhenskayaWith_orthogonalProjection`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology Bornology
open scoped NNReal ENNReal

namespace Papers.arxiv_2506_10388

open Metric Dynamics.Semigroup

/-! ### Ladyzhenskaya-type semigroup predicates and basic API -/

section LadyzhenskayaDefs

/-- Explicit witness predicate for a **Ladyzhenskaya-type semigroup** `S : 𝒯 → V → V` on `B ⊆ V`
(`V : Set X`) at time `T : 𝒯` with respect to an `n`-dimensional subspace `X_n : Submodule 𝕜 X`,
map `P : V → X_n`, contraction factor `η ∈ [0, 1)` on `(I - P) S(T)`, and Lipschitz constant
`κ > 0` on `P S(T)`. -/
def IsLadyzhenskayaWith (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {V : Set X} (S : 𝒯 → V → V) (B : Set V) (T : 𝒯)
    (X_n : Submodule 𝕜 X) (P : V → X_n) (n : ℕ) (η κ : ℝ) : Prop :=
  FiniteDimensional 𝕜 X_n ∧ Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < κ ∧
    (∀ x ∈ B, ∀ y ∈ B,
      ‖((S T x : X) - (P (S T x) : X)) - ((S T y : X) - (P (S T y) : X))‖ ≤
        η * ‖(x : X) - (y : X)‖) ∧
    ∀ x ∈ B, ∀ y ∈ B, ‖(P (S T x) : X) - (P (S T y) : X)‖ ≤ κ * ‖(x : X) - (y : X)‖

lemma isLadyzhenskayaWith_def (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {V : Set X} :
    IsLadyzhenskayaWith (𝒯 := 𝒯) (X := X) (V := V) 𝕜 =
      fun (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (X_n : Submodule 𝕜 X)
        (P : V → X_n) n η κ ↦
        FiniteDimensional 𝕜 X_n ∧ Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < κ ∧
          (∀ x ∈ B, ∀ y ∈ B,
            ‖((S T x : X) - (P (S T x) : X)) - ((S T y : X) - (P (S T y) : X))‖ ≤
              η * ‖(x : X) - (y : X)‖) ∧
          ∀ x ∈ B, ∀ y ∈ B, ‖(P (S T x) : X) - (P (S T y) : X)‖ ≤ κ * ‖(x : X) - (y : X)‖ := rfl

@[simp, grind =]
lemma isLadyzhenskayaWith_iff {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {V : Set X} {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {X_n : Submodule 𝕜 X} {P : V → X_n} {n : ℕ} {η κ : ℝ} :
    IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ ↔
      FiniteDimensional 𝕜 X_n ∧ Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < κ ∧
        (∀ x ∈ B, ∀ y ∈ B,
          ‖((S T x : X) - (P (S T x) : X)) - ((S T y : X) - (P (S T y) : X))‖ ≤
            η * ‖(x : X) - (y : X)‖) ∧
        ∀ x ∈ B, ∀ y ∈ B, ‖(P (S T x) : X) - (P (S T y) : X)‖ ≤ κ * ‖(x : X) - (y : X)‖ := Iff.rfl

/-- Characterization of `IsLadyzhenskayaWith` expressing the Lipschitz estimate for `P ∘ S T`
directly in the induced norm on `X_n`. -/
theorem isLadyzhenskayaWith_iff_submodule_norm {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {V : Set X} {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {X_n : Submodule 𝕜 X} {P : V → X_n} {n : ℕ} {η κ : ℝ} :
    IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ ↔
      FiniteDimensional 𝕜 X_n ∧ Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < κ ∧
        (∀ x ∈ B, ∀ y ∈ B,
          ‖((S T x : X) - (P (S T x) : X)) - ((S T y : X) - (P (S T y) : X))‖ ≤
            η * ‖(x : X) - (y : X)‖) ∧
        ∀ x ∈ B, ∀ y ∈ B, ‖P (S T x) - P (S T y)‖ ≤ κ * ‖(x : X) - (y : X)‖ := by
  rw [isLadyzhenskayaWith_iff]; simp only [← Submodule.coe_sub, Submodule.norm_coe]

/-- **Ladyzhenskaya-type property** of `S : 𝒯 → V → V` on `B ⊆ V` at time `T` with respect to an
`n`-dimensional subspace `X_n : Submodule 𝕜 X` and parameters `(n, η, κ)`. -/
def IsLadyzhenskayaOn (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {V : Set X} (S : 𝒯 → V → V) (B : Set V) (T : 𝒯)
    (X_n : Submodule 𝕜 X) (n : ℕ) (η κ : ℝ) : Prop :=
  ∃ P : V → X_n, IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ

lemma isLadyzhenskayaOn_def (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {V : Set X} :
    IsLadyzhenskayaOn (𝒯 := 𝒯) (X := X) (V := V) 𝕜 =
      fun (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (X_n : Submodule 𝕜 X)
        n η κ ↦ ∃ P : V → X_n, IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ := rfl

@[simp, grind =]
lemma isLadyzhenskayaOn_iff {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {V : Set X} {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {X_n : Submodule 𝕜 X} {n : ℕ} {η κ : ℝ} :
    IsLadyzhenskayaOn 𝕜 S B T X_n n η κ ↔
      ∃ P : V → X_n, IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ := Iff.rfl

section Projections

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {V : Set X} {S : 𝒯 → V → V} {B B₁ B₂ : Set V} {T : 𝒯}
  {X_n : Submodule 𝕜 X} {P : V → X_n} {n : ℕ} {η κ : ℝ}

lemma IsLadyzhenskayaWith.finiteDimensional (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ) :
    FiniteDimensional 𝕜 X_n := h.1
lemma IsLadyzhenskayaWith.finrank_eq (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ) :
    Module.finrank 𝕜 X_n = n := h.2.1
lemma IsLadyzhenskayaWith.eta_nonneg (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ) : 0 ≤ η :=
  h.2.2.1
lemma IsLadyzhenskayaWith.eta_lt_one (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ) : η < 1 :=
  h.2.2.2.1
lemma IsLadyzhenskayaWith.kappa_pos (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ) : 0 < κ :=
  h.2.2.2.2.1
lemma IsLadyzhenskayaWith.norm_compl_sub_le (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖((S T x : X) - (P (S T x) : X)) - ((S T y : X) - (P (S T y) : X))‖ ≤
      η * ‖(x : X) - (y : X)‖ := h.2.2.2.2.2.1 x hx y hy
lemma IsLadyzhenskayaWith.norm_coe_proj_sub_le (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖(P (S T x) : X) - (P (S T y) : X)‖ ≤ κ * ‖(x : X) - (y : X)‖ := h.2.2.2.2.2.2 x hx y hy
lemma IsLadyzhenskayaWith.norm_proj_sub_le (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖P (S T x) - P (S T y)‖ ≤ κ * ‖(x : X) - (y : X)‖ := by
  rw [← Submodule.norm_coe, Submodule.coe_sub]; exact h.norm_coe_proj_sub_le hx hy
lemma IsLadyzhenskayaWith.isLadyzhenskayaOn
    (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ) :
    IsLadyzhenskayaOn 𝕜 S B T X_n n η κ := ⟨P, h⟩
lemma IsLadyzhenskayaWith.mono (h : IsLadyzhenskayaWith 𝕜 S B₂ T X_n P n η κ) (hsub : B₁ ⊆ B₂) :
    IsLadyzhenskayaWith 𝕜 S B₁ T X_n P n η κ :=
  ⟨h.finiteDimensional, h.finrank_eq, h.eta_nonneg, h.eta_lt_one, h.kappa_pos,
    fun _ hx _ hy ↦ h.norm_compl_sub_le (hsub hx) (hsub hy),
    fun _ hx _ hy ↦ h.norm_coe_proj_sub_le (hsub hx) (hsub hy)⟩

/-- Under `IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ`, `S T` is `(η + κ)`-Lipschitz on `B`. -/
theorem IsLadyzhenskayaWith.norm_sub_le (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖(S T x : X) - (S T y : X)‖ ≤ (η + κ) * ‖(x : X) - (y : X)‖ := by
  have hsplit : (S T x : X) - (S T y : X) =
      (((S T x : X) - (P (S T x) : X)) - ((S T y : X) - (P (S T y) : X))) +
        ((P (S T x) : X) - (P (S T y) : X)) := by abel
  rw [hsplit, add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (h.norm_compl_sub_le hx hy) (h.norm_coe_proj_sub_le hx hy))

/-- Every map `S T` satisfying `IsLadyzhenskayaWith` on `B` is continuous on `B`. -/
theorem IsLadyzhenskayaWith.continuousOn (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ) :
    ContinuousOn (S T) B := by
  have hlip : ∀ x ∈ B, ∀ y ∈ B, dist (S T x) (S T y) ≤ (η + κ) * dist x y := fun x hx y hy ↦ by
    simpa only [Subtype.dist_eq, dist_eq_norm] using h.norm_sub_le hx hy
  exact (LipschitzOnWith.of_dist_le_mul (K := ⟨η + κ, add_nonneg h.eta_nonneg h.kappa_pos.le⟩)
    hlip).continuousOn

lemma IsLadyzhenskayaOn.finiteDimensional
    (h : IsLadyzhenskayaOn 𝕜 S B T X_n n η κ) :
    FiniteDimensional 𝕜 X_n := let ⟨_, hp⟩ := h; hp.finiteDimensional
lemma IsLadyzhenskayaOn.finrank_eq
    (h : IsLadyzhenskayaOn 𝕜 S B T X_n n η κ) :
    Module.finrank 𝕜 X_n = n := let ⟨_, hp⟩ := h; hp.finrank_eq
lemma IsLadyzhenskayaOn.eta_nonneg
    (h : IsLadyzhenskayaOn 𝕜 S B T X_n n η κ) : 0 ≤ η :=
  let ⟨_, hp⟩ := h; hp.eta_nonneg
lemma IsLadyzhenskayaOn.eta_lt_one
    (h : IsLadyzhenskayaOn 𝕜 S B T X_n n η κ) : η < 1 :=
  let ⟨_, hp⟩ := h; hp.eta_lt_one
lemma IsLadyzhenskayaOn.kappa_pos
    (h : IsLadyzhenskayaOn 𝕜 S B T X_n n η κ) : 0 < κ :=
  let ⟨_, hp⟩ := h; hp.kappa_pos
lemma IsLadyzhenskayaOn.mono
    (h : IsLadyzhenskayaOn 𝕜 S B₂ T X_n n η κ) (hsub : B₁ ⊆ B₂) :
    IsLadyzhenskayaOn 𝕜 S B₁ T X_n n η κ := let ⟨P, hp⟩ := h; ⟨P, hp.mono hsub⟩

/-- Every map `S T` satisfying `IsLadyzhenskayaOn` on `B` is continuous on `B`. -/
theorem IsLadyzhenskayaOn.continuousOn
    (h : IsLadyzhenskayaOn 𝕜 S B T X_n n η κ) :
    ContinuousOn (S T) B := let ⟨_, hp⟩ := h; hp.continuousOn

end Projections

section InnerProductCharacterization

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  {V : Set X}

/-- Characterization of `IsLadyzhenskayaWith` with `P = fun v : V ↦ X_n.orthogonalProjectionOnto v`
directly in terms of `X_n.starProjection`. -/
theorem isLadyzhenskayaWith_orthogonalProjectionOnto_iff {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    (X_n : Submodule 𝕜 X) [FiniteDimensional 𝕜 X_n] {n : ℕ} {η κ : ℝ} :
    IsLadyzhenskayaWith 𝕜 S B T X_n (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)) n η κ ↔
      Module.finrank 𝕜 X_n = n ∧ 0 ≤ η ∧ η < 1 ∧ 0 < κ ∧
        (∀ x ∈ B, ∀ y ∈ B,
          ‖((S T x : X) - (S T y : X)) - X_n.starProjection ((S T x : X) - (S T y : X))‖ ≤
            η * ‖(x : X) - (y : X)‖) ∧
        ∀ x ∈ B, ∀ y ∈ B,
          ‖X_n.starProjection ((S T x : X) - (S T y : X))‖ ≤ κ * ‖(x : X) - (y : X)‖ := by
  rw [isLadyzhenskayaWith_iff]
  have hcompl : ∀ u w : X,
      ((u - (X_n.orthogonalProjectionOnto u : X)) -
          (w - (X_n.orthogonalProjectionOnto w : X))) =
        (u - w) - X_n.starProjection (u - w) := fun u w ↦ by
    simp only [Submodule.coe_orthogonalProjectionOnto_apply, map_sub]; abel
  have hproj : ∀ u w : X,
      (X_n.orthogonalProjectionOnto u : X) - (X_n.orthogonalProjectionOnto w : X) =
        X_n.starProjection (u - w) := fun u w ↦ by
    simp only [Submodule.coe_orthogonalProjectionOnto_apply, map_sub]
  simp only [‹FiniteDimensional 𝕜 X_n›, true_and, hcompl, hproj]

end InnerProductCharacterization

end LadyzhenskayaDefs

/-! ### Generalized squeezing to generalized smoothing bridge -/

section GeneralizedSqueezingToSmoothing

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X]
  {V : Set X} {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
  {X_n : Type*} [NormedAddCommGroup X_n] [NormedSpace 𝕜 X_n]
  {P : V → X_n} {n : ℕ} {η μ κ : ℝ}

/-- **Generalized squeezing implies generalized smoothing (explicit witness)** via
`ContinuousLinearMap.id 𝕜 X_n` and `v ↦ P (S T v)`. -/
theorem HasGeneralizedSqueezingWith.hasGeneralizedSmoothingWith
    (h : HasGeneralizedSqueezingWith 𝕜 S B T P n η μ κ) :
    HasGeneralizedSmoothingWith S B T (ContinuousLinearMap.id 𝕜 X_n) (fun v ↦ P (S T v)) η μ κ := by
  have := h.finiteDimensional
  exact hasGeneralizedSmoothingWith_iff.mpr ⟨h.eta_nonneg, h.eta_lt_one, h.mu_pos, h.kappa_pos,
    isCompactLinearEmbedding_id 𝕜 X_n,
    fun _ hx _ hy ↦ by simpa only [Subtype.dist_eq, dist_eq_norm] using h.norm_proj_sub_le hx hy,
    fun _ hx _ hy ↦ by simpa only [Subtype.dist_eq, dist_eq_norm, ContinuousLinearMap.id_apply]
      using h.norm_sub_le hx hy⟩

/-- **Generalized squeezing implies generalized smoothing** via `ContinuousLinearMap.id 𝕜 X_n`. -/
theorem HasGeneralizedSqueezingOn.hasGeneralizedSmoothingOn
    (h : HasGeneralizedSqueezingOn 𝕜 S B T X_n n η μ κ) :
    HasGeneralizedSmoothingOn S B T (ContinuousLinearMap.id 𝕜 X_n) η μ κ :=
  let ⟨_, hp⟩ := h; hp.hasGeneralizedSmoothingWith.hasGeneralizedSmoothingOn

/-- **Banach squeezing implies generalized smoothing (explicit witness)**. -/
theorem IsSqueezingWith.hasGeneralizedSmoothingWith (h : IsSqueezingWith 𝕜 S B T P n η μ κ) :
    HasGeneralizedSmoothingWith S B T (ContinuousLinearMap.id 𝕜 X_n) (fun v ↦ P (S T v)) η μ κ :=
  h.hasGeneralizedSqueezingWith.hasGeneralizedSmoothingWith

/-- **Banach squeezing implies generalized smoothing** via `ContinuousLinearMap.id 𝕜 X_n`. -/
theorem IsSqueezingOn.hasGeneralizedSmoothingOn (h : IsSqueezingOn 𝕜 S B T X_n n η μ κ) :
    HasGeneralizedSmoothingOn S B T (ContinuousLinearMap.id 𝕜 X_n) η μ κ :=
  h.hasGeneralizedSqueezingOn.hasGeneralizedSmoothingOn

end GeneralizedSqueezingToSmoothing

/-! ### Comparison between Ladyzhenskaya-type and squeezing semigroups -/

section ComparisonWithSqueezing

section BanachComparison

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {V : Set X} {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
  {X_n : Submodule 𝕜 X} {P : V → X_n} {n : ℕ} {η κ α : ℝ}

/-- **Banach Ladyzhenskaya implies Banach squeezing (explicit witness)**: for any `α > 0` with
`(1 + 1 / α) * η < 1`, `IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ` implies `IsSqueezingWith` with
parameters `(n, (1 + 1 / α) * η, 1 + α, κ)`. -/
theorem IsLadyzhenskayaWith.isSqueezingWith (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ)
    (hα : 0 < α) (hηα : (1 + 1 / α) * η < 1) :
    IsSqueezingWith 𝕜 S B T P n ((1 + 1 / α) * η) (1 + α) κ := by
  have hη_nn := h.eta_nonneg
  refine isSqueezingWith_iff.mpr ⟨h.finiteDimensional, h.finrank_eq, by positivity, hηα,
    by linarith, h.kappa_pos, fun x hx y hy hlt ↦ ?_, fun x hx y hy ↦ h.norm_proj_sub_le hx hy⟩
  set u : X := (S T x : X) - (S T y : X)
  set p : X := (P (S T x) : X) - (P (S T y) : X)
  have hp_norm : ‖P (S T x) - P (S T y)‖ = ‖p‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_sub]
  rw [hp_norm] at hlt
  have htri : ‖u‖ ≤ ‖p‖ + η * ‖(x : X) - (y : X)‖ := by
    have hsplit : u = p + (((S T x : X) - (P (S T x) : X)) -
        ((S T y : X) - (P (S T y) : X))) := by dsimp [u, p]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add_right (h.norm_compl_sub_le hx hy) _)
  have hmul : α * ‖u‖ < (1 + α) * (η * ‖(x : X) - (y : X)‖) := by
    linarith [mul_le_mul_of_nonneg_left htri (by linarith : 0 ≤ 1 + α)]
  refine le_of_mul_le_mul_left (hmul.le.trans_eq ?_) hα
  have := hα.ne'; field_simp; ring

/-- **Banach Ladyzhenskaya implies Banach squeezing** with parameters
`(n, (1 + 1 / α) * η, 1 + α, κ)` whenever `0 < α` and `(1 + 1 / α) * η < 1`. -/
theorem IsLadyzhenskayaOn.isSqueezingOn
    (h : IsLadyzhenskayaOn 𝕜 S B T X_n n η κ)
    (hα : 0 < α) (hηα : (1 + 1 / α) * η < 1) :
    IsSqueezingOn 𝕜 S B T X_n n ((1 + 1 / α) * η) (1 + α) κ :=
  let ⟨P, hp⟩ := h; ⟨P, hp.isSqueezingWith hα hηα⟩

/-- **Squeezing-mediated quasi-stability of Banach Ladyzhenskaya semigroups** with parameters
`((1 + 1 / α) * η, κ * (1 + α))`. -/
theorem IsLadyzhenskayaOn.isQuasiStableOn_mul_add
    (h : IsLadyzhenskayaOn 𝕜 S B T X_n n η κ)
    (hα : 0 < α) (hηα : (1 + 1 / α) * η < 1) :
    IsQuasiStableOn S B T (normSeminorm 𝕜 X_n) ((1 + 1 / α) * η) (κ * (1 + α)) := by
  have := h.finiteDimensional
  exact (h.isSqueezingOn hα hηα).isQuasiStableOn

/-- **Squeezing-mediated iterated ball covering for Banach Ladyzhenskaya semigroups** at contraction
factor `q = (1 + 1 / α) * η + σ` and growth base
`(1 + 2 * κ * (1 + α) * d_BM(X_n, EuclideanSpace 𝕜 (Fin n)) / σ) ^ rclikeRealDim 𝕜 n`. -/
theorem hasIteratedBallCover_mul_add_of_isLadyzhenskayaOn [AddMonoid 𝒯]
    (hS : IsTimeSemigroup S) (hB_ne : B.Nonempty) (hB_bdd : IsBounded B) (hB_inv : S T '' B ⊆ B)
    (hlad : IsLadyzhenskayaOn 𝕜 S B T X_n n η κ) (hα : 0 < α) (hηα : (1 + 1 / α) * η < 1)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - (1 + 1 / α) * η)) :
    HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1 ((1 + 1 / α) * η + σ)
      ((1 + 2 * κ * (1 + α) * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) ^
        rclikeRealDim 𝕜 n) := by
  have := hlad.finiteDimensional
  exact hasIteratedBallCover_of_isSqueezingOn hS hB_ne hB_bdd hB_inv (hlad.isSqueezingOn hα hηα) hσ

end BanachComparison

section HilbertComparison

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  {V : Set X} {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
  {X_n : Submodule 𝕜 X} [FiniteDimensional 𝕜 X_n] {n : ℕ} {η κ α : ℝ}

/-- **Hilbert orthogonal-projection Ladyzhenskaya implies Hilbert squeezing**: for any `α > 0` with
`√(1 + 1 / α²) * η < 1`, orthogonal-projection `IsLadyzhenskayaWith` implies `IsSqueezingWith` with
parameters `(n, √(1 + 1 / α²) * η, √(1 + α²), κ)` via the Pythagorean identity. -/
theorem IsLadyzhenskayaWith.isSqueezingWith_orthogonalProjection
    (h : IsLadyzhenskayaWith 𝕜 S B T X_n (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)) n η κ)
    (hα : 0 < α) (hηα : Real.sqrt (1 + 1 / α ^ 2) * η < 1) :
    IsSqueezingWith 𝕜 S B T (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X))
      n (Real.sqrt (1 + 1 / α ^ 2) * η) (Real.sqrt (1 + α ^ 2)) κ := by
  rcases (isLadyzhenskayaWith_orthogonalProjectionOnto_iff X_n).mp h with
    ⟨hfin, hη_nn, _, hκ_pos, hcompl, hproj⟩
  refine (isSqueezingWith_orthogonalProjectionOnto_sqrt_iff X_n hα.le).mpr
    ⟨hfin, by positivity, hηα, hκ_pos, fun x hx y hy hlt ↦ ?_, hproj⟩
  set u : X := (S T x : X) - (S T y : X)
  have hlt_sq : α ^ 2 * ‖X_n.starProjection u‖ ^ 2 < ‖u - X_n.starProjection u‖ ^ 2 := by
    have hsq := (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr hlt
    rwa [mul_pow] at hsq
  have hp_le : ‖X_n.starProjection u‖ ^ 2 ≤ (1 / α ^ 2) * ‖u - X_n.starProjection u‖ ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀' (pow_pos hα 2)]; exact hlt_sq.le
  have hcompl_sq : ‖u - X_n.starProjection u‖ ^ 2 ≤ (η * ‖(x : X) - (y : X)‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hcompl x hx y hy)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc ‖u‖ ^ 2 = ‖X_n.starProjection u‖ ^ 2 + ‖u - X_n.starProjection u‖ ^ 2 :=
        norm_sq_eq_norm_sq_starProjection_add_sub X_n u
    _ ≤ (1 + 1 / α ^ 2) * ‖u - X_n.starProjection u‖ ^ 2 := by linarith
    _ ≤ (1 + 1 / α ^ 2) * (η * ‖(x : X) - (y : X)‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hcompl_sq (by positivity)
    _ = (Real.sqrt (1 + 1 / α ^ 2) * η * ‖(x : X) - (y : X)‖) ^ 2 := by
        rw [mul_assoc, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]

/-- **Pythagorean squeezing-mediated iterated ball covering for Hilbert Ladyzhenskaya semigroups**
with `q = √(1 + 1 / α²) * η + σ` and `h = (1 + 2 * κ * √(1 + α²) / σ) ^ rclikeRealDim 𝕜 n`. -/
theorem hasIteratedBallCover_sqrt_of_isLadyzhenskayaWith_orthogonalProjection [AddMonoid 𝒯]
    (hS : IsTimeSemigroup S) (hB_ne : B.Nonempty) (hB_bdd : IsBounded B) (hB_inv : S T '' B ⊆ B)
    (hlad : IsLadyzhenskayaWith 𝕜 S B T X_n
      (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)) n η κ)
    (hα : 0 < α) (hηα : Real.sqrt (1 + 1 / α ^ 2) * η < 1)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - Real.sqrt (1 + 1 / α ^ 2) * η)) :
    HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1
      (Real.sqrt (1 + 1 / α ^ 2) * η + σ)
      ((1 + 2 * κ * Real.sqrt (1 + α ^ 2) / σ) ^ rclikeRealDim 𝕜 n) :=
  hasIteratedBallCover_of_hasGeneralizedSqueezingOn_submodule hS hB_ne hB_bdd hB_inv X_n
    (hlad.isSqueezingWith_orthogonalProjection hα
      hηα).hasGeneralizedSqueezingWith.hasGeneralizedSqueezingOn hσ

/-- **Hilbert orthogonal-projection squeezing with `μ = 1` implies Ladyzhenskaya**: in an inner
product space, if `IsSqueezingWith` holds with `X_n.orthogonalProjectionOnto` and `μ = 1`, then
`IsLadyzhenskayaWith` holds with identical parameters `(n, η, κ)`. -/
theorem IsSqueezingWith.isLadyzhenskayaWith_orthogonalProjection
    (hsq : IsSqueezingWith 𝕜 S B T (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)) n η 1 κ) :
    IsLadyzhenskayaWith 𝕜 S B T X_n (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)) n η κ := by
  rcases (isSqueezingWith_orthogonalProjectionOnto_iff X_n).mp hsq with
    ⟨hfin, hη_nn, hη_lt, _, hκ_pos, _, hproj⟩
  refine (isLadyzhenskayaWith_orthogonalProjectionOnto_iff X_n).mpr
    ⟨hfin, hη_nn, hη_lt, hκ_pos, fun x hx y hy ↦ ?_, hproj⟩
  set u : X := (S T x : X) - (S T y : X)
  rcases hsq.norm_sub_le_or hx hy with hle_proj | hle_contr
  · rw [one_mul, ← map_sub, ← Submodule.norm_coe,
      Submodule.coe_orthogonalProjectionOnto_apply] at hle_proj
    have hsq_le : ‖u‖ ^ 2 ≤ ‖X_n.starProjection u‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle_proj
    have hpyth := norm_sq_eq_norm_sq_starProjection_add_sub X_n u
    have hzero : ‖u - X_n.starProjection u‖ = 0 := by
      nlinarith [sq_nonneg ‖u - X_n.starProjection u‖, norm_nonneg (u - X_n.starProjection u)]
    rw [hzero]; exact mul_nonneg hη_nn (norm_nonneg _)
  · exact ((norm_sub_starProjection_le X_n u X_n.zero_mem).trans_eq
      (congrArg norm (sub_zero u))).trans hle_contr

end HilbertComparison

end ComparisonWithSqueezing

/-! ### Ladyzhenskaya implies Type I smoothing, generalized squeezing, and Banach attractors -/

section SmoothingGeneralizedSqueezingAndBanachAttractor

section NormedImplications

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {V : Set X} {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
  {X_n : Submodule 𝕜 X} {P : V → X_n} {n : ℕ} {η κ : ℝ}

/-- **Ladyzhenskaya implies Type I smoothing (explicit witness)** with compact inclusion
`X_n.subtypeL`, contraction `v ↦ S T v - P (S T v)`, smooth map `v ↦ P (S T v)`, and parameters
`(η, κ)`. -/
theorem IsLadyzhenskayaWith.hasSmoothingTypeIWith
    (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ) :
    HasSmoothingTypeIWith S B T X_n.subtypeL
      (fun v : V ↦ (S T v : X) - (P (S T v) : X)) (fun v : V ↦ P (S T v)) η κ := by
  have := h.finiteDimensional
  exact hasSmoothingTypeIWith_iff.mpr ⟨h.eta_nonneg, h.eta_lt_one, h.kappa_pos,
    isCompactLinearEmbedding_subtypeL X_n,
    fun x _ ↦ (sub_add_cancel (S T x : X) (P (S T x) : X)).symm,
    fun _ hx _ hy ↦ h.norm_compl_sub_le hx hy,
    fun _ hx _ hy ↦ h.norm_proj_sub_le hx hy⟩

/-- **Ladyzhenskaya implies Type I smoothing** (`HasSmoothingTypeIOn S B T X_n.subtypeL η κ`). -/
theorem IsLadyzhenskayaOn.hasSmoothingTypeIOn
    (h : IsLadyzhenskayaOn 𝕜 S B T X_n n η κ) :
    HasSmoothingTypeIOn S B T X_n.subtypeL η κ := by
  have := h.finiteDimensional
  exact let ⟨_, hp⟩ := h; hp.hasSmoothingTypeIWith.hasSmoothingTypeIOn

/-- **Ladyzhenskaya implies generalized squeezing with `μ = 1` (explicit witness)**. -/
theorem IsLadyzhenskayaWith.hasGeneralizedSqueezingWith
    (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ) :
    HasGeneralizedSqueezingWith 𝕜 S B T P n η 1 κ := by
  refine hasGeneralizedSqueezingWith_iff.mpr ⟨h.finiteDimensional, h.finrank_eq, h.eta_nonneg,
    h.eta_lt_one, zero_lt_one, h.kappa_pos, fun x hx y hy ↦ ?_,
    fun x hx y hy ↦ h.norm_proj_sub_le hx hy⟩
  have hsplit : (S T x : X) - (S T y : X) =
      (((S T x : X) - (P (S T x) : X)) - ((S T y : X) - (P (S T y) : X))) +
        ((P (S T x) : X) - (P (S T y) : X)) := by abel
  rw [hsplit, one_mul, ← Submodule.norm_coe, Submodule.coe_sub]
  exact (norm_add_le _ _).trans (add_le_add_left (h.norm_compl_sub_le hx hy) _)

/-- **Ladyzhenskaya implies generalized squeezing with `μ = 1`**. -/
theorem IsLadyzhenskayaOn.hasGeneralizedSqueezingOn
    (h : IsLadyzhenskayaOn 𝕜 S B T X_n n η κ) :
    HasGeneralizedSqueezingOn 𝕜 S B T X_n n η 1 κ :=
  let ⟨P, hp⟩ := h; ⟨P, hp.hasGeneralizedSqueezingWith⟩

/-- **Ladyzhenskaya implies quasi-stability (explicit witness)** with `normSeminorm 𝕜 X_n`, map
`v ↦ P (S T v)`, and parameters `(η, κ)`. -/
theorem IsLadyzhenskayaWith.isQuasiStableWith
    (h : IsLadyzhenskayaWith 𝕜 S B T X_n P n η κ) :
    IsQuasiStableWith S B T (normSeminorm 𝕜 X_n) (fun v : V ↦ P (S T v)) η κ := by
  have := h.finiteDimensional
  simpa using h.hasGeneralizedSqueezingWith.isQuasiStableWith

/-- **Ladyzhenskaya implies quasi-stability** with `normSeminorm 𝕜 X_n` and parameters `(η, κ)`. -/
theorem IsLadyzhenskayaOn.isQuasiStableOn
    (h : IsLadyzhenskayaOn 𝕜 S B T X_n n η κ) :
    IsQuasiStableOn S B T (normSeminorm 𝕜 X_n) η κ := by
  have := h.finiteDimensional
  exact let ⟨_, hp⟩ := h; hp.isQuasiStableWith.isQuasiStableOn

/-- **Iterated ball-covering bound for Banach Ladyzhenskaya semigroups** at contraction factor
`q = η + σ` and growth base
`(1 + 2 * κ * d_BM(X_n, EuclideanSpace 𝕜 (Fin n)) / σ) ^ rclikeRealDim 𝕜 n`. -/
theorem hasIteratedBallCover_of_isLadyzhenskayaOn [AddMonoid 𝒯]
    (hS : IsTimeSemigroup S) (hB_ne : B.Nonempty) (hB_bdd : IsBounded B) (hB_inv : S T '' B ⊆ B)
    (hlad : IsLadyzhenskayaOn 𝕜 S B T X_n n η κ) {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1 (η + σ)
      ((1 + 2 * κ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) ^
        rclikeRealDim 𝕜 n) := by
  have := hlad.finiteDimensional
  simpa only [mul_one] using hasIteratedBallCover_of_hasGeneralizedSqueezingOn hS hB_ne hB_bdd
    hB_inv hlad.hasGeneralizedSqueezingOn hσ

end NormedImplications

section BanachDiscreteAttractor

variable {𝒯 : Type*} [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯]
  [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ]
  [SMulPosMono 𝒯 ℝ] [SMulPosStrictMono 𝒯 ℝ]
  {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- **Existence of $T$-discrete exponential attractors for Banach Ladyzhenskaya semigroups** on a
nonempty closed subset `V` of a Banach space `X` over `𝕜` when either `S` is asymptotically closed
or the bounded absorbing set `B₀` is closed. -/
theorem exists_isDiscreteExponentialAttractor_of_isLadyzhenskayaOn
    {V : Set X} (hV_ne : V.Nonempty) (hV_closed : IsClosed V)
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T)
    {B₀ : Set V} (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    (hcl_or : IsAsymptoticallyClosed S ∨ IsClosed B₀)
    {X_n : Submodule 𝕜 X}
    {n : ℕ} {η κ : ℝ} (hlad : IsLadyzhenskayaOn 𝕜 S B₀ T X_n n η κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ M₀ : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧ M₀ ⊆ B₀ ∧
      Metric.realUpperBoxDim M₀ ≤ (rclikeRealDim 𝕜 n : ℝ) * Real.logb (1 / (η + σ))
        (1 + 2 * κ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀) ∧
      (IsAsymptoticallyClosed S → ∃ A : Set V, IsGlobalAttractorSemigroup S A ∧ A ⊆ M₀ ∧
        Metric.realUpperBoxDim A ≤ (rclikeRealDim 𝕜 n : ℝ) * Real.logb (1 / (η + σ))
          (1 + 2 * κ * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ)) := by
  have := hlad.finiteDimensional
  simpa only [mul_one] using exists_isDiscreteExponentialAttractor_of_hasGeneralizedSqueezingOn
    hV_ne hV_closed hS hT hB₀_bdd hB₀_abs hcl_or hlad.hasGeneralizedSqueezingOn hσ

end BanachDiscreteAttractor

end SmoothingGeneralizedSqueezingAndBanachAttractor

/-! ### Inner-product Type I smoothing implies Ladyzhenskaya and class coincidence -/

section HilbertSmoothingEquivalence

universe u

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 : Type*} {X : Type u} [NormedAddCommGroup X]
  [InnerProductSpace 𝕜 X] {V : Set X}

/-- **Finite-dimensional orthogonal-projection approximation of a compact linear operator**: for
every compact operator `ι : Z →L[𝕜] X` into an inner product space `X` (not necessarily complete)
and every `ε > 0`, there exists a finite-dimensional subspace `X_n ≤ LinearMap.range ι.toLinearMap`
satisfying `‖ι z - X_n.starProjection (ι z)‖ ≤ ε * ‖z‖` for all `z : Z`. -/
theorem exists_submodule_norm_sub_starProjection_le_of_isCompactOperator
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {ι : Z →L[𝕜] X}
    (hι : IsCompactOperator (ι : Z → X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (X_n : Submodule 𝕜 X) (_ : FiniteDimensional 𝕜 X_n),
      X_n ≤ LinearMap.range ι.toLinearMap ∧
      ∀ z : Z, ‖ι z - X_n.starProjection (ι z)‖ ≤ ε * ‖z‖ := by
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    (hι : IsCompactOperator (ι : Z →ₗ[𝕜] X)).image_closedBall_subset_compact 1
  have htb : TotallyBounded (ι '' Metric.closedBall (0 : Z) 1) :=
    TotallyBounded.subset hK_sub hK_comp.totallyBounded
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded htb ε hε
  let X_n : Submodule 𝕜 X := Submodule.span 𝕜 t
  have hfd : FiniteDimensional 𝕜 X_n := FiniteDimensional.span_of_finite 𝕜 ht_fin
  have hrange : X_n ≤ LinearMap.range ι.toLinearMap :=
    Submodule.span_le.mpr (ht_sub.trans (image_subset_range ι _))
  have hunit : ∀ w : Z, ‖w‖ ≤ 1 → ‖ι w - X_n.starProjection (ι w)‖ ≤ ε := fun w hw ↦ by
    rcases mem_iUnion₂.mp (ht_cov ⟨w, mem_closedBall_zero_iff.mpr hw, rfl⟩) with ⟨y, hyt, hy_ball⟩
    exact (norm_sub_starProjection_le X_n (ι w) (Submodule.subset_span hyt)).trans
      (by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hy_ball).le)
  refine ⟨X_n, hfd, hrange, fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let w : Z := ((‖z‖⁻¹ : ℝ) : 𝕜) • z
    have hw_norm : ‖w‖ ≤ 1 := by
      dsimp [w]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hz_pos),
        inv_mul_cancel₀ hz_pos.ne']
    have hw_le : ‖z‖⁻¹ * ‖ι z - X_n.starProjection (ι z)‖ ≤ ε := by
      simpa only [w, map_smul, ← smul_sub, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hz_pos)] using hunit w hw_norm
    exact ((inv_mul_le_iff₀ hz_pos).mp hw_le).trans_eq (mul_comm _ _)

/-- **Type I smoothing in an inner product space implies orthogonal-projection Ladyzhenskaya**: if
`HasSmoothingTypeIOn S B T ι η κ` holds, `0 < ε`, `η + ε * κ < 1`, and `0 < c` with `‖ι‖ ≤ c`,
there exist `n : ℕ` and an `n`-dimensional subspace `X_n ≤ LinearMap.range ι.toLinearMap` such that
`‖ι z - X_n.starProjection (ι z)‖ ≤ ε * ‖z‖` on `Z` and `IsLadyzhenskayaWith` holds with
`X_n.orthogonalProjectionOnto` and parameters `(n, η + ε * κ, η + c * κ)`. -/
theorem exists_isLadyzhenskayaWith_of_hasSmoothingTypeIOn {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {ι : Z →L[𝕜] X} {η κ ε c : ℝ}
    (hsm : HasSmoothingTypeIOn S B T ι η κ) (hε : 0 < ε) (hηε : η + ε * κ < 1)
    (hc : 0 < c) (hι : ‖ι‖ ≤ c) :
    ∃ (n : ℕ) (X_n : Submodule 𝕜 X) (_ : FiniteDimensional 𝕜 X_n),
      X_n ≤ LinearMap.range ι.toLinearMap ∧
      (∀ z : Z, ‖ι z - X_n.starProjection (ι z)‖ ≤ ε * ‖z‖) ∧
      IsLadyzhenskayaWith 𝕜 S B T X_n (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X))
        n (η + ε * κ) (η + c * κ) := by
  rcases hasSmoothingTypeIOn_iff.mp hsm with ⟨C, M, hm⟩
  have hη_nn := hm.eta_nonneg; have hκ_pos := hm.kappa_pos
  obtain ⟨X_n, hfd, hrange, happrox⟩ :=
    exists_submodule_norm_sub_starProjection_le_of_isCompactOperator
      hm.isCompactLinearEmbedding.isCompactOperator hε
  refine ⟨Module.finrank 𝕜 X_n, X_n, hfd, hrange, happrox,
    (isLadyzhenskayaWith_orthogonalProjectionOnto_iff X_n).mpr
      ⟨rfl, by positivity, hηε, by positivity, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩⟩
  · have hdecomp : (S T x : X) - (S T y : X) = (C x - C y) + ι (M x - M y) := by
      rw [hm.decomp hx, hm.decomp hy, map_sub]; abel
    have hsplit : ((S T x : X) - (S T y : X)) - X_n.starProjection ((S T x : X) - (S T y : X)) =
        ((C x - C y) - X_n.starProjection (C x - C y)) +
          (ι (M x - M y) - X_n.starProjection (ι (M x - M y))) := by
      rw [hdecomp, map_add]; abel
    rw [hsplit, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((norm_sub_starProjection_le X_n (C x - C y) X_n.zero_mem).trans_eq
        (congrArg norm (sub_zero _))).trans (hm.norm_contraction_sub_le hx hy)
    · exact (happrox (M x - M y)).trans
        ((mul_le_mul_of_nonneg_left (hm.norm_smooth_sub_le hx hy) hε.le).trans_eq (by ring))
  · have hdecomp : (S T x : X) - (S T y : X) = (C x - C y) + ι (M x - M y) := by
      rw [hm.decomp hx, hm.decomp hy, map_sub]; abel
    calc ‖X_n.starProjection ((S T x : X) - (S T y : X))‖
      _ ≤ ‖(S T x : X) - (S T y : X)‖ := norm_starProjection_le_self X_n _
      _ ≤ ‖C x - C y‖ + ‖ι (M x - M y)‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ ≤ η * ‖(x : X) - (y : X)‖ + c * (κ * ‖(x : X) - (y : X)‖) := add_le_add
          (hm.norm_contraction_sub_le hx hy)
          ((ι.le_opNorm _).trans (mul_le_mul hι (hm.norm_smooth_sub_le hx hy)
            (norm_nonneg _) hc.le))
      _ = (η + c * κ) * ‖(x : X) - (y : X)‖ := by ring

/-- Specialization of `exists_isLadyzhenskayaWith_of_hasSmoothingTypeIOn` to `c = max ‖ι‖ 1`. -/
theorem exists_isLadyzhenskayaWith_max_of_hasSmoothingTypeIOn {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {ι : Z →L[𝕜] X} {η κ ε : ℝ}
    (hsm : HasSmoothingTypeIOn S B T ι η κ) (hε : 0 < ε) (hηε : η + ε * κ < 1) :
    ∃ (n : ℕ) (X_n : Submodule 𝕜 X) (_ : FiniteDimensional 𝕜 X_n),
      X_n ≤ LinearMap.range ι.toLinearMap ∧
      (∀ z : Z, ‖ι z - X_n.starProjection (ι z)‖ ≤ ε * ‖z‖) ∧
      IsLadyzhenskayaWith 𝕜 S B T X_n (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X))
        n (η + ε * κ) (η + max ‖ι‖ 1 * κ) :=
  exists_isLadyzhenskayaWith_of_hasSmoothingTypeIOn hsm hε hηε
    (zero_lt_one.trans_le (le_max_right _ _)) (le_max_left _ _)

/-- Specialization of `exists_isLadyzhenskayaWith_of_hasSmoothingTypeIOn` to `c = ‖ι‖` when
`0 < ‖ι‖`. -/
theorem exists_isLadyzhenskayaWith_norm_of_hasSmoothingTypeIOn {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {ι : Z →L[𝕜] X} {η κ ε : ℝ}
    (hsm : HasSmoothingTypeIOn S B T ι η κ) (hι : 0 < ‖ι‖) (hε : 0 < ε) (hηε : η + ε * κ < 1) :
    ∃ (n : ℕ) (X_n : Submodule 𝕜 X) (_ : FiniteDimensional 𝕜 X_n),
      X_n ≤ LinearMap.range ι.toLinearMap ∧
      (∀ z : Z, ‖ι z - X_n.starProjection (ι z)‖ ≤ ε * ‖z‖) ∧
      IsLadyzhenskayaWith 𝕜 S B T X_n (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X))
        n (η + ε * κ) (η + ‖ι‖ * κ) :=
  exists_isLadyzhenskayaWith_of_hasSmoothingTypeIOn hsm hε hηε hι le_rfl

/-- **Unparameterized Proposition 7.4**: every semigroup satisfying `HasSmoothingTypeIOn` in an
inner product space satisfies `IsLadyzhenskayaOn` with respect to some finite-dimensional subspace
`X_n : Submodule 𝕜 X`. -/
theorem exists_isLadyzhenskayaOn_of_hasSmoothingTypeIOn {S : 𝒯 → V → V} {B : Set V} {T : 𝒯}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {ι : Z →L[𝕜] X} {η κ : ℝ}
    (hsm : HasSmoothingTypeIOn S B T ι η κ) :
    ∃ (n : ℕ) (X_n : Submodule 𝕜 X) (η' κ' : ℝ),
      IsLadyzhenskayaOn 𝕜 S B T X_n n η' κ' := by
  have hε : 0 < (1 - η) / (2 * κ) :=
    div_pos (sub_pos.mpr hsm.eta_lt_one) (mul_pos two_pos hsm.kappa_pos)
  have hηε : η + ((1 - η) / (2 * κ)) * κ < 1 := by
    have hκ_ne : κ ≠ 0 := hsm.kappa_pos.ne'
    have hrew : η + ((1 - η) / (2 * κ)) * κ = (1 + η) / 2 := by field_simp; ring
    linarith [hsm.eta_lt_one]
  obtain ⟨n, X_n, _, _, _, hlad⟩ :=
    exists_isLadyzhenskayaWith_max_of_hasSmoothingTypeIOn hsm hε hηε
  exact ⟨n, X_n, _, _, hlad.isLadyzhenskayaOn⟩

/-- **Coincidence of Type I smoothing and orthogonal-projection Ladyzhenskaya classes in inner
product spaces**. -/
theorem exists_hasSmoothingTypeIOn_iff_exists_isLadyzhenskayaWith_orthogonalProjection
    {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} :
    (∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z)
      (ι : Z →L[𝕜] X) (η κ : ℝ), HasSmoothingTypeIOn S B T ι η κ) ↔
      ∃ (X_n : Submodule 𝕜 X) (_ : FiniteDimensional 𝕜 X_n) (n : ℕ) (η κ : ℝ),
        IsLadyzhenskayaWith 𝕜 S B T X_n
          (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)) n η κ := by
  constructor
  · rintro ⟨Z, hZ_grp, hZ_sp, ι, η, κ, hsm⟩
    let _ := hZ_grp; let _ := hZ_sp
    have hε : 0 < (1 - η) / (2 * κ) :=
      div_pos (sub_pos.mpr hsm.eta_lt_one) (mul_pos two_pos hsm.kappa_pos)
    have hηε : η + ((1 - η) / (2 * κ)) * κ < 1 := by
      have hκ_ne : κ ≠ 0 := hsm.kappa_pos.ne'
      have hrew : η + ((1 - η) / (2 * κ)) * κ = (1 + η) / 2 := by field_simp; ring
      linarith [hsm.eta_lt_one]
    obtain ⟨n, X_n, hfd, _, _, hlad⟩ :=
      exists_isLadyzhenskayaWith_max_of_hasSmoothingTypeIOn hsm hε hηε
    exact ⟨X_n, hfd, n, _, _, hlad⟩
  · rintro ⟨X_n, _, n, η, κ, hlad⟩
    exact ⟨X_n, inferInstance, inferInstance, X_n.subtypeL, η, κ,
      hlad.isLadyzhenskayaOn.hasSmoothingTypeIOn⟩

/-- **Coincidence of Type I smoothing and Ladyzhenskaya classes in inner product spaces**. -/
theorem exists_hasSmoothingTypeIOn_iff_exists_isLadyzhenskayaOn
    {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} :
    (∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z)
      (ι : Z →L[𝕜] X) (η κ : ℝ), HasSmoothingTypeIOn S B T ι η κ) ↔
      ∃ (X_n : Submodule 𝕜 X) (n : ℕ) (η κ : ℝ),
        IsLadyzhenskayaOn 𝕜 S B T X_n n η κ := by
  constructor
  · intro h
    obtain ⟨X_n, _, n, η, κ, hlad⟩ :=
      exists_hasSmoothingTypeIOn_iff_exists_isLadyzhenskayaWith_orthogonalProjection.mp h
    exact ⟨X_n, n, η, κ, hlad.isLadyzhenskayaOn⟩
  · rintro ⟨X_n, n, η, κ, hlad⟩
    have := hlad.finiteDimensional
    exact ⟨X_n, inferInstance, inferInstance, X_n.subtypeL, η, κ, hlad.hasSmoothingTypeIOn⟩

end HilbertSmoothingEquivalence

/-! ### Sharpened Hilbert Pythagorean covering and $T$-discrete exponential attractors -/

section SharpenedHilbertCoveringAndAttractor

section PythagoreanCovering

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  {V : Set X} {S : 𝒯 → V → V} {B A : Set V} {T : 𝒯}
  {X_n : Submodule 𝕜 X} [FiniteDimensional 𝕜 X_n] {n : ℕ} {η κ ε σ : ℝ}

variable (S T X_n) in
private lemma one_mul_norm_orthogonalProjectionOnto_sub :
    (fun x y : V ↦ 1 * ‖X_n.orthogonalProjectionOnto (S T x : X) -
        X_n.orthogonalProjectionOnto (S T y : X)‖) =
      fun x y : V ↦ ‖X_n.starProjection ((S T x : X) - (S T y : X))‖ := by
  ext x y
  rw [one_mul, ← Submodule.norm_coe, Submodule.coe_sub,
    Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    ← map_sub]

/-- **Conditional-capacity bound for `X_n.starProjection`** under orthogonal-projection
`IsLadyzhenskayaWith`. -/
theorem diamRestrictedDistinguishableSup_starProjection_le
    (hlad : IsLadyzhenskayaWith 𝕜 S B T X_n
      (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)) n η κ)
    (hAB : A ⊆ B) (hε : 0 < ε) (hσ : 0 < σ) :
    (diamRestrictedDistinguishableSup
      (fun x y : V ↦ ‖X_n.starProjection ((S T x : X) - (S T y : X))‖) A ε (σ * ε) : ℝ) ≤
      (1 + 2 * κ / σ) ^ rclikeRealDim 𝕜 n := by
  have hlip : ∀ x ∈ B, ∀ y ∈ B,
      ‖X_n.orthogonalProjectionOnto (S T x : X) - X_n.orthogonalProjectionOnto (S T y : X)‖ ≤
        κ * dist x y := fun x hx y hy ↦ by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hlad.norm_proj_sub_le hx hy
  have hle := diamRestrictedDistinguishableSup_le_of_lipschitz_finrank hlad.finrank_eq
    hlad.kappa_pos.le zero_lt_one hlip hAB hε hσ
  have hbm := one_add_mul_banachMazurDist_submodule_pow_rclikeRealDim X_n hlad.finrank_eq
    (2 * κ / σ)
  rw [one_mul_norm_orthogonalProjectionOnto_sub S T X_n] at hle
  exact hle.trans_eq (by
    rw [show 2 * κ * 1 * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) / σ =
      (2 * κ / σ) * TauCeti.banachMazurDist 𝕜 X_n (EuclideanSpace 𝕜 (Fin n)) by ring, hbm])

/-- **Pythagorean two-scale diameter-covering refinement for Hilbert Ladyzhenskaya semigroups**. -/
theorem diamCoveringNumber_image_sqrt_le_of_isLadyzhenskayaWith_orthogonalProjection
    (hlad : IsLadyzhenskayaWith 𝕜 S B T X_n
      (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)) n η κ)
    (hB_bdd : IsBounded B) (hAB : A ⊆ B) (hε : 0 < ε) (hσ : 0 < σ)
    (hfin : ∃ m, Metric.HasDiamCover (2 * ε) A m) :
    (∃ m, Metric.HasDiamCover (2 * (Real.sqrt (σ ^ 2 + η ^ 2) * ε)) (S T '' A) m) ∧
      Metric.diamCoveringNumber (2 * (Real.sqrt (σ ^ 2 + η ^ 2) * ε)) (S T '' A) ≤
        Metric.diamCoveringNumber (2 * ε) A *
          diamRestrictedDistinguishableSup
            (fun x y : V ↦ ‖X_n.starProjection ((S T x : X) - (S T y : X))‖) A ε (σ * ε) := by
  rcases (isLadyzhenskayaWith_orthogonalProjectionOnto_iff X_n).mp hlad with
    ⟨_, hη_nn, _, hκ_pos, hcompl, _⟩
  have hlip : ∀ x ∈ B, ∀ y ∈ B,
      ‖X_n.orthogonalProjectionOnto (S T x : X) - X_n.orthogonalProjectionOnto (S T y : X)‖ ≤
        κ * dist x y := fun x hx y hy ↦ by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hlad.norm_proj_sub_le hx hy
  have hρ_prec := isPrecompactPseudometricOn_mul_norm_sub_of_lipschitz 𝕜 hB_bdd hκ_pos.le
    zero_le_one hlip
  rw [one_mul_norm_orthogonalProjectionOnto_sub S T X_n] at hρ_prec
  refine diamCoveringNumber_image_le_of_diam_image_le (hρ_prec.mono hAB) hε (mul_pos hσ hε)
    (by positivity) hfin fun C hCA hC_bdd hC_diam hC_ρ ↦ ?_
  have hCB : C ⊆ B := hCA.trans hAB
  have hdist : ∀ a ∈ S T '' C, ∀ b ∈ S T '' C,
      dist a b ≤ 2 * (Real.sqrt (σ ^ 2 + η ^ 2) * ε) := by
    rintro _ ⟨x, hxC, rfl⟩ _ ⟨y, hyC, rfl⟩
    rw [Subtype.dist_eq, dist_eq_norm]
    set u : X := (S T x : X) - (S T y : X)
    have hxy_le : ‖(x : X) - (y : X)‖ ≤ 2 * ε := by
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        (Metric.dist_le_diam_of_mem hC_bdd hxC hyC).trans hC_diam
    have hp_le : ‖X_n.starProjection u‖ ≤ 2 * (σ * ε) := hC_ρ x hxC y hyC
    have hc_le : ‖u - X_n.starProjection u‖ ≤ 2 * (η * ε) :=
      ((hcompl x (hCB hxC) y (hCB hyC)).trans (mul_le_mul_of_nonneg_left hxy_le hη_nn)).trans_eq
        (by ring)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    calc ‖u‖ ^ 2 = ‖X_n.starProjection u‖ ^ 2 + ‖u - X_n.starProjection u‖ ^ 2 :=
          norm_sq_eq_norm_sq_starProjection_add_sub X_n u
      _ ≤ (2 * (σ * ε)) ^ 2 + (2 * (η * ε)) ^ 2 := add_le_add
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hp_le)
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hc_le)
      _ = (2 * (Real.sqrt (σ ^ 2 + η ^ 2) * ε)) ^ 2 := by
          rw [mul_pow 2 (Real.sqrt (σ ^ 2 + η ^ 2) * ε), mul_pow (Real.sqrt _),
            Real.sq_sqrt (by positivity)]; ring
  exact ⟨Metric.isBounded_iff.mpr ⟨2 * (Real.sqrt (σ ^ 2 + η ^ 2) * ε), hdist⟩,
    Metric.diam_le_of_forall_dist_le (by positivity) hdist⟩

/-- **Sharpened iterated ball-covering theorem for Hilbert Ladyzhenskaya semigroups**: on any
bounded `S(T)`-positively invariant subset `B ⊆ V` (including `B = ∅`), orthogonal-projection
`IsLadyzhenskayaWith` yields `HasIteratedBallCover` for every `σ ∈ (0, √(1 - η²))` with contraction
factor `q = √(σ² + η²)` and growth base `(1 + 2 * κ / σ) ^ rclikeRealDim 𝕜 n`. -/
theorem hasIteratedBallCover_of_isLadyzhenskayaWith_orthogonalProjection [AddMonoid 𝒯]
    (hS : IsTimeSemigroup S) (hB_bdd : IsBounded B) (hB_inv : S T '' B ⊆ B)
    (hlad : IsLadyzhenskayaWith 𝕜 S B T X_n
      (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)) n η κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (Real.sqrt (1 - η ^ 2))) :
    HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1
      (Real.sqrt (σ ^ 2 + η ^ 2)) ((1 + 2 * κ / σ) ^ rclikeRealDim 𝕜 n) := by
  have hη_nn := hlad.eta_nonneg; have hη_lt := hlad.eta_lt_one
  have hκ_pos := hlad.kappa_pos; have hσ_pos := hσ.1
  have hη_sq_lt : η ^ 2 < 1 := by nlinarith
  have hσ_sq_lt : σ ^ 2 < 1 - η ^ 2 := by
    have hsq := (sq_lt_sq₀ hσ_pos.le (Real.sqrt_nonneg _)).mpr hσ.2
    rwa [Real.sq_sqrt (by linarith)] at hsq
  have hq : Real.sqrt (σ ^ 2 + η ^ 2) ∈ Set.Ioo 0 1 :=
    ⟨Real.sqrt_pos_of_pos (by positivity), (Real.sqrt_lt' zero_lt_one).mpr (by linarith)⟩
  set H : ℝ := (1 + 2 * κ / σ) ^ rclikeRealDim 𝕜 n
  have hH : 1 ≤ H := one_le_pow₀ (by linarith [div_pos (mul_pos two_pos hκ_pos) hσ_pos])
  have hmax_pos : 0 < max (Metric.diam B) 1 := zero_lt_one.trans_le (le_max_right _ _)
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · exact hasIteratedBallCover_iff.mpr ⟨by positivity, zero_lt_one, hq, hH, fun k _ ↦ by simp⟩
  · refine hasIteratedBallCover_of_step_diamCoveringNumber hS hB_ne hB_bdd hB_inv hq hH
      fun A hAB _ ε hε hfin ↦ ?_
    obtain ⟨hcov_ex, hdiam_le⟩ :=
      diamCoveringNumber_image_sqrt_le_of_isLadyzhenskayaWith_orthogonalProjection
        hlad hB_bdd hAB hε hσ_pos hfin
    refine ⟨_, Nat.sInf_mem
      (s := {m : ℕ | Metric.HasDiamCover (2 * (Real.sqrt (σ ^ 2 + η ^ 2) * ε)) (S T '' A) m})
      hcov_ex, (show (Metric.diamCoveringNumber (2 * (Real.sqrt (σ ^ 2 + η ^ 2) * ε))
        (S T '' A) : ℝ) ≤ (Metric.diamCoveringNumber (2 * ε) A : ℝ) *
          (diamRestrictedDistinguishableSup
            (fun x y : V ↦ ‖X_n.starProjection ((S T x : X) - (S T y : X))‖) A ε (σ * ε) : ℝ)
        by exact_mod_cast hdiam_le).trans (mul_le_mul_of_nonneg_left
          (diamRestrictedDistinguishableSup_starProjection_le hlad hAB hε hσ_pos)
          (Nat.cast_nonneg _))⟩

end PythagoreanCovering

section HilbertDiscreteAttractor

variable {𝒯 : Type*} [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯]
  [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ]
  [SMulPosMono 𝒯 ℝ] [SMulPosStrictMono 𝒯 ℝ] {𝕜 : Type*} [RCLike 𝕜]
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]

/-- **Sharpened $T$-discrete exponential attractor existence for Hilbert Ladyzhenskaya
semigroups** on a nonempty closed subset `V` of a Hilbert space `X` over `𝕜`. -/
theorem exists_isDiscreteExponentialAttractor_of_isLadyzhenskayaWith_orthogonalProjection
    {V : Set X} (hV_ne : V.Nonempty) (hV_closed : IsClosed V)
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T)
    {B₀ : Set V} (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    (hcl_or : IsAsymptoticallyClosed S ∨ IsClosed B₀)
    (X_n : Submodule 𝕜 X) [FiniteDimensional 𝕜 X_n] {n : ℕ} {η κ : ℝ}
    (hlad : IsLadyzhenskayaWith 𝕜 S B₀ T X_n
      (fun v : V ↦ X_n.orthogonalProjectionOnto (v : X)) n η κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (Real.sqrt (1 - η ^ 2))) :
    ∃ M₀ : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧ M₀ ⊆ B₀ ∧
      Metric.realUpperBoxDim M₀ ≤ (rclikeRealDim 𝕜 n : ℝ) *
        Real.logb (1 / Real.sqrt (σ ^ 2 + η ^ 2)) (1 + 2 * κ / σ) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (Real.sqrt (σ ^ 2 + η ^ 2))) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀) ∧
      (IsAsymptoticallyClosed S → ∃ A : Set V, IsGlobalAttractorSemigroup S A ∧ A ⊆ M₀ ∧
        Metric.realUpperBoxDim A ≤ (rclikeRealDim 𝕜 n : ℝ) *
          Real.logb (1 / Real.sqrt (σ ^ 2 + η ^ 2)) (1 + 2 * κ / σ)) := by
  have : Nonempty V := hV_ne.to_subtype
  have : CompleteSpace V := hV_closed.completeSpace_coe
  obtain ⟨M₀, hM₀, hM₀_sub, hM₀_dim, hM₀_attr, hA_ex⟩ :=
    exists_isDiscreteExponentialAttractor_of_asymptoticallyClosed_or_isClosed hS hT hB₀_bdd hB₀_abs
      (hcl_or.imp_right fun hclB ↦ ⟨hclB, hlad.continuousOn⟩)
      fun B hB_sub _ hB_bdd hB_inv ↦ ⟨0, (3 / 2) * max (Metric.diam B) 1, 1,
        hasIteratedBallCover_of_isLadyzhenskayaWith_orthogonalProjection hS hB_bdd
          (isPositivelyInvariant_iff.mp hB_inv T) (hlad.mono hB_sub) hσ⟩
  rw [Real.logb_pow] at hM₀_dim
  refine ⟨M₀, hM₀, hM₀_sub, hM₀_dim, hM₀_attr, fun hcl ↦ ?_⟩
  obtain ⟨A, hA, hA_sub, hA_dim⟩ := hA_ex hcl
  exact ⟨A, hA, hA_sub, by rwa [Real.logb_pow] at hA_dim⟩

end HilbertDiscreteAttractor

end SharpenedHilbertCoveringAndAttractor

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `IsLadyzhenskayaOn` on any nontrivial real normed space `X`
via `expContractionFlow 1`, moving a unit vector at `T = 1`. -/
theorem exists_isLadyzhenskayaOn_expContractionFlow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] :
    ∃ (F : Submodule ℝ X) (_ : FiniteDimensional ℝ F),
      ∃ v ∈ ({u : ↥(Set.univ : Set X) | ‖(u : X)‖ ≤ 1} : Set ↥(Set.univ : Set X)),
        (⟨expContractionFlow 1 (1 : ℝ) (v : X), trivial⟩ : ↥(Set.univ : Set X)) ≠ v ∧
        IsLadyzhenskayaOn ℝ
          (fun (t : ℝ≥0) (u : ↥(Set.univ : Set X)) ↦ ⟨expContractionFlow 1 t u.1, trivial⟩)
          {u | ‖(u : X)‖ ≤ 1} (1 : ℝ≥0) F 1 (Real.exp (-1)) 1 := by
  rcases exists_ne (0 : X) with ⟨w, hw⟩
  let F : Submodule ℝ X := ℝ ∙ w
  have hfd : FiniteDimensional ℝ F := FiniteDimensional.span_singleton ℝ w
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let x : X := ‖w‖⁻¹ • w
  let v : ↥(Set.univ : Set X) := ⟨x, trivial⟩
  have hx_norm : ‖x‖ = 1 := by
    dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']
  have hmove : (⟨expContractionFlow 1 (1 : ℝ) x, trivial⟩ : ↥(Set.univ : Set X)) ≠ v := fun heq ↦ by
    have hx_eq : expContractionFlow 1 (1 : ℝ) x = x := congrArg Subtype.val heq
    rw [expContractionFlow_apply, neg_mul, mul_one] at hx_eq
    have hsub : (Real.exp (-1) - 1) • x = 0 := by rw [sub_smul, one_smul, hx_eq, sub_self]
    exact smul_ne_zero (inv_ne_zero hw_pos.ne') hw ((smul_eq_zero.mp hsub).resolve_left
      (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by norm_num)).ne))
  refine ⟨F, hfd, v, hx_norm.le, hmove, ⟨fun _ ↦ 0, hfd, finrank_span_singleton hw,
    (Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by norm_num), zero_lt_one, fun a _ b _ ↦ ?_,
    fun _ _ _ _ ↦ by simp⟩⟩
  simp only [Submodule.coe_zero, sub_zero, NNReal.coe_one, expContractionFlow_apply, neg_mul,
    one_mul, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, le_rfl]

/-- **Non-contractive positive witness for orthogonal-projection `IsLadyzhenskayaWith` on
`EuclideanSpace ℝ (Fin 2)`**: `S t (x₀, x₁) = (e^t x₀, e^{-t} x₁)` satisfies `IsLadyzhenskayaWith`
with `η = e^{-1} < 1` and `κ = e`, while strictly expanding along the first axis. -/
theorem exists_isLadyzhenskayaWith_not_contraction_euclideanSpace :
    ∃ (S : ℝ≥0 → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) →
        ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
      (X_1 : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (_ : FiniteDimensional ℝ X_1)
      (x y : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))),
      IsTimeSemigroup S ∧
      IsLadyzhenskayaWith ℝ S Set.univ (1 : ℝ≥0) X_1
        (fun v ↦ X_1.orthogonalProjectionOnto v.1) 1 (Real.exp (-1)) (Real.exp 1) ∧
      x ≠ y ∧ ‖(x : EuclideanSpace ℝ (Fin 2)) - (y : EuclideanSpace ℝ (Fin 2))‖ <
        ‖(S 1 x : EuclideanSpace ℝ (Fin 2)) - (S 1 y : EuclideanSpace ℝ (Fin 2))‖ := by
  let U := ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
  let S : ℝ≥0 → U → U := fun t u ↦ ⟨WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then Real.exp (t : ℝ) * u.1.ofLp 0 else Real.exp (-(t : ℝ)) * u.1.ofLp 1), trivial⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let X_1 : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  have hfd : FiniteDimensional ℝ X_1 := FiniteDimensional.span_singleton ℝ e₀
  have hnorm_sq : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ^ 2 = (w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2 := by
    intro w; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have he₀_norm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
  have hproj_eq : ∀ w : EuclideanSpace ℝ (Fin 2), X_1.starProjection w = (w.ofLp 0) • e₀ :=
    fun w ↦ by rw [Submodule.starProjection_unit_singleton ℝ he₀_norm w,
      EuclideanSpace.inner_single_left 0 (1 : ℝ) w]; simp
  have hS_semi : IsTimeSemigroup S := isTimeSemigroup_iff.mpr
    ⟨fun u ↦ by ext i; fin_cases i <;> simp [S],
      fun s t u ↦ by ext i; fin_cases i <;> (simp [S, NNReal.coe_add, Real.exp_add]; ring)⟩
  have hlad : IsLadyzhenskayaWith ℝ S Set.univ (1 : ℝ≥0) X_1
      (fun v ↦ X_1.orthogonalProjectionOnto v.1) 1 (Real.exp (-1)) (Real.exp 1) := by
    refine (isLadyzhenskayaWith_orthogonalProjectionOnto_iff X_1).mpr
      ⟨finrank_span_singleton he₀_ne, (Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by norm_num),
        Real.exp_pos _, fun a _ b _ ↦ ?_, fun a _ b _ ↦ ?_⟩
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hproj_eq, hnorm_sq, mul_pow, hnorm_sq]
      simp only [S, e₀, EuclideanSpace.single, PiLp.single_apply, NNReal.coe_one, WithLp.ofLp_sub,
        WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte, Fin.isValue,
        one_ne_zero]; nlinarith [sq_nonneg (Real.exp (-1) * (a.1.ofLp 0 - b.1.ofLp 0))]
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hproj_eq, hnorm_sq, mul_pow, hnorm_sq]
      simp only [S, e₀, EuclideanSpace.single, PiLp.single_apply, NNReal.coe_one, WithLp.ofLp_sub,
        WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte, Fin.isValue,
        one_ne_zero]; nlinarith [sq_nonneg (Real.exp 1 * (a.1.ofLp 1 - b.1.ofLp 1))]
  let x : U := ⟨e₀, trivial⟩; let y : U := ⟨0, trivial⟩
  have hSxy : (S 1 x : EuclideanSpace ℝ (Fin 2)) - (S 1 y : EuclideanSpace ℝ (Fin 2)) =
      Real.exp 1 • e₀ := by ext i; fin_cases i <;> simp [S, x, y, e₀, EuclideanSpace.single]
  refine ⟨S, X_1, hfd, x, y, hS_semi, hlad, fun h ↦ he₀_ne (congrArg Subtype.val h), ?_⟩
  rw [show ‖(x : EuclideanSpace ℝ (Fin 2)) - (y : EuclideanSpace ℝ (Fin 2))‖ = 1 by
    simpa [x, y] using he₀_norm, hSxy, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    he₀_norm, mul_one]
  exact Real.one_lt_exp_iff.mpr zero_lt_one

/-- **Infinite-dimensional negative witness for `IsLadyzhenskayaOn` on `ℓ^∞(ℕ, ℝ)`**. -/
theorem not_isLadyzhenskayaOn_id_closedBall_lp_top
    (X_n : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤)) (n : ℕ) (η κ : ℝ) :
    ¬ IsLadyzhenskayaOn ℝ (fun (_ : ℝ≥0) (v : ↥(Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) ⊤))) ↦ v)
        (Metric.closedBall ⟨0, trivial⟩ 1) (1 : ℝ≥0) X_n n η κ := fun hlad ↦
  not_hasGeneralizedSqueezingOn_id_closedBall_lp_top X_n n η 1 κ (hlad.mono fun _ hv ↦ by
    rwa [Metric.mem_closedBall, Subtype.dist_eq, dist_zero_right]).hasGeneralizedSqueezingOn

end Witnesses

end Papers.arxiv_2506_10388
