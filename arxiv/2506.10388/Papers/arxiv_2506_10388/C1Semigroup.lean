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
public import Papers.arxiv_2506_10388.DiscreteCriteria

import PaperLib.Dynamics.Semigroup.GlobalAttractor

/-!
# Construction of Discrete Exponential Attractors for $C^1$ Semigroups

This module formalizes the dynamical part of Section 8 (`\label{sec:C1}`, lines 1313–1530) of
R. Czaja and S. Sonner, *A panoramic view of exponential attractors* (arXiv:2506.10388), uniformly
over `{𝕜 : Type*} [RCLike 𝕜]` (`ℝ` or `ℂ`), general ordered time monoids `𝒯` (`ℝ≥0`, `ℕ`, etc.),
and arbitrary normed spaces `X` over `𝕜` without assuming completeness of `X`:
1. **Assumption $C^1$** (`Papers.arxiv_2506_10388.SatisfiesAssumptionC1`): existence of a global
   attractor `A`, continuous Fréchet differentiability of `S T` on the open `δ₀`-neighborhood
   `B_{δ₀}(A) = ⋃ x ∈ A, Metric.ball x δ₀`, and decomposition `fderiv 𝕜 (S T) y = K_y + C_y` into a
   compact operator `K_y` plus a contraction `C_y` of operator norm `< λ` with `λ ∈ (0, 1 / 4)`,
   together with attainment of `ν_λ(D_y S(T))` (`Papers.arxiv_2506_10388.approxSubspaceDim`).
2. **Guarded suprema** `Papers.arxiv_2506_10388.supApproxSubspaceDim` and
   `Papers.arxiv_2506_10388.supFDerivNorm` over a subset `B ⊆ X`, accompanied by explicit
   `BddAbove` and maximum-attainment proofs on the absorbing set constructed in Section 8.
3. **Covering criterion for $C^1$ semigroups**
   (`Papers.arxiv_2506_10388.exists_hasIteratedBallCover_of_satisfiesAssumptionC1`): for every
   `σ ∈ (0, 1 - 4λ)`, construction of `δ ∈ (0, δ₀)`, `r₀ > 0`, `b₀ > 0`, and a nonempty bounded
   absorbing `S(T)`-positively invariant set `B ⊆ B_δ(A) ⊆ B_{δ₀}(A)` (strictly contained in
   `B_{δ₀}(A)` whenever `X` is nontrivial) satisfying `HasIteratedBallCover` at scale
   `q = σ + 4λ ∈ (0, 1)` with growth factor `(1 + 8 √n M / σ) ^ 𝐧`.
4. **Existence of $T$-discrete exponential attractors**
   (`Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_satisfiesAssumptionC1`):
   combination with Corollary 2.9
   (`exists_isDiscreteExponentialAttractor_of_isGlobalAttractorSemigroup`)
   yielding `M₀ = A ∪ E₀ = closure E₀ ⊆ B` with upper box-counting dimension bounded by
   `𝐧 log_{1 / (σ + 4λ)} (1 + 8 √n M / σ)` and exponential attraction at every rate
   `ξ ∈ (0, (1 / T) ln (1 / (σ + 4λ)))`.
5. **Iterated derivative decomposition for `λ₀ ∈ (0, 1)`**
   (`Papers.arxiv_2506_10388.contDiffOn_and_fderiv_decomp_nsmul_of_lt_one`,
   `Papers.arxiv_2506_10388.satisfiesAssumptionC1_nsmul_of_lt_one`,
   `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_nsmul_of_c1_lt_one`): when
   `S T '' B_{δ₀}(A) ⊆ B_{δ₀}(A)` and `‖C_y‖ < λ₀ < 1`, induction on `k ≥ 1` upgrades `S (k • T)` to
   compact-plus-`λ₀^k` derivative form, producing a `(k₀ • T)`-discrete exponential attractor once
   `λ₀ ^ k₀ < 1 / 4`.
6. **Domain-authentic `[Nontrivial]` witnesses**: positive witness via `expContractionFlow 2` on any
   nontrivial real normed space, and infinite-dimensional negative witnesses on
   `lp (fun _ : ℕ ↦ ℝ) ⊤`.

## Main declarations

* `Papers.arxiv_2506_10388.SatisfiesAssumptionC1`: Section 8 Assumption $C^1$ predicate, with
  `satisfiesAssumptionC1_def`, `satisfiesAssumptionC1_iff`, projection lemmas, and
  `SatisfiesAssumptionC1.exists_submodule_finrank_eq_approxSubspaceDim`.
* `Papers.arxiv_2506_10388.supApproxSubspaceDim`, `Papers.arxiv_2506_10388.supFDerivNorm`:
  supremum of `approxSubspaceDim (fderiv 𝕜 f y) lam` and `‖fderiv 𝕜 f y‖` over `y ∈ B`, with `_def`,
  `_apply`, boundedness, and attainment lemmas.
* `Papers.arxiv_2506_10388.exists_hasIteratedBallCover_of_satisfiesAssumptionC1`: covering theorem
  for $C^1$ semigroups with compact-plus-small-contraction derivatives.
* `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_satisfiesAssumptionC1`:
  existence and dimension bound for $T$-discrete exponential attractors under Assumption $C^1$.
* `Papers.arxiv_2506_10388.contDiffOn_and_fderiv_decomp_nsmul_of_lt_one`,
  `Papers.arxiv_2506_10388.satisfiesAssumptionC1_nsmul_of_lt_one`,
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_nsmul_of_c1_lt_one`: iterated
  `k • T` upgrade from `λ₀ ∈ (0, 1)` to `λ₀ ^ k₀ < 1 / 4`.
* `Papers.arxiv_2506_10388.satisfiesAssumptionC1_nnreal_expContractionFlow_two`,
  `Papers.arxiv_2506_10388.exists_satisfiesAssumptionC1_nnreal`,
  `Papers.arxiv_2506_10388.not_satisfiesAssumptionC1_id_lp_top`,
  `Papers.arxiv_2506_10388.not_satisfiesAssumptionC1_expContractionFlow_half_lp_top`: positive and
  negative witnesses.

## Source correspondence

Corresponds to `Czaja-Sonner.tex`, Section 8:
* Assumption $C^1$ (`\begin{assc1}`, lines 1317–1325) and well-definedness of
  `\nu_\lambda(D_y S(T))` (`\label{e:SMALLLAM2}`, lines 1349–1358) in `Papers.arxiv_2506_10388`:
  `SatisfiesAssumptionC1`, `SatisfiesAssumptionC1.exists_finiteDimensional_unitBallApproxDefect_lt`,
  `SatisfiesAssumptionC1.exists_submodule_finrank_eq_approxSubspaceDim`.
* Note: Lemma 8.1 and Lemma 8.2 are proved in
  `Papers/arxiv_2506_10388/BanachMazurCovering.lean` and reused directly here.
* Theorem 8.3 (`\label{thm:C1SEMIGROUP}`, lines 1390–1503):
  `Papers.arxiv_2506_10388.exists_hasIteratedBallCover_of_satisfiesAssumptionC1`.
* Corollary 8.4 (lines 1507–1514):
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_satisfiesAssumptionC1`.
* Remark 8.5 (lines 1516–1530):
  `Papers.arxiv_2506_10388.contDiffOn_and_fderiv_decomp_nsmul_of_lt_one`,
  `Papers.arxiv_2506_10388.satisfiesAssumptionC1_nsmul_of_lt_one`,
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_nsmul_of_c1_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology Bornology
open scoped NNReal ENNReal ContDiff

namespace Papers.arxiv_2506_10388

open Metric Dynamics.Semigroup

/-! ### Assumption $C^1$ and guarded derivative suprema -/

section AssumptionC1Predicate

/-- **Assumption $C^1$** for a dynamical semigroup `S : 𝒯 → X → X` on a normed space `X` over `𝕜`
with global attractor `A`, time step `T > 0`, neighborhood radius `δ₀ > 0`, and contraction bound
`lam ∈ (0, 1 / 4)`: `S T` is `C^1` on the open `δ₀`-neighborhood `⋃ x ∈ A, Metric.ball x δ₀`, and
at every point `y` of that neighborhood its Fréchet derivative splits as `K + C` with `K` compact
and `‖C‖ < lam`. -/
def SatisfiesAssumptionC1 (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [AddZeroClass 𝒯] [Preorder 𝒯]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (S : 𝒯 → X → X) (A : Set X) (T : 𝒯)
    (δ₀ lam : ℝ) : Prop :=
  IsTimeSemigroup S ∧ IsGlobalAttractorSemigroup S A ∧ 0 < T ∧ 0 < δ₀ ∧
    lam ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
    ContDiffOn 𝕜 1 (S T) (⋃ x ∈ A, Metric.ball x δ₀) ∧
    ∀ y ∈ ⋃ x ∈ A, Metric.ball x δ₀,
      ∃ K C : X →L[𝕜] X,
        fderiv 𝕜 (S T) y = K + C ∧ IsCompactOperator (K : X → X) ∧ ‖C‖ < lam

/-- Uncurried defining formula for `SatisfiesAssumptionC1`. -/
theorem satisfiesAssumptionC1_def (𝕜 : Type*) [RCLike 𝕜] {𝒯 X : Type*} [AddZeroClass 𝒯]
    [Preorder 𝒯] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    SatisfiesAssumptionC1 (𝒯 := 𝒯) (X := X) 𝕜 = fun S A T δ₀ lam ↦
      IsTimeSemigroup S ∧ IsGlobalAttractorSemigroup S A ∧ 0 < T ∧ 0 < δ₀ ∧
        lam ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
        ContDiffOn 𝕜 1 (S T) (⋃ x ∈ A, Metric.ball x δ₀) ∧
        ∀ y ∈ ⋃ x ∈ A, Metric.ball x δ₀,
          ∃ K C : X →L[𝕜] X,
            fderiv 𝕜 (S T) y = K + C ∧ IsCompactOperator (K : X → X) ∧ ‖C‖ < lam := rfl

section Projections

variable {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*} [AddZeroClass 𝒯] [Preorder 𝒯]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {S : 𝒯 → X → X} {A : Set X} {T : 𝒯} {δ₀ lam : ℝ}

@[simp, grind =]
theorem satisfiesAssumptionC1_iff :
    SatisfiesAssumptionC1 𝕜 S A T δ₀ lam ↔
      IsTimeSemigroup S ∧ IsGlobalAttractorSemigroup S A ∧ 0 < T ∧ 0 < δ₀ ∧
        lam ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
        ContDiffOn 𝕜 1 (S T) (⋃ x ∈ A, Metric.ball x δ₀) ∧
        ∀ y ∈ ⋃ x ∈ A, Metric.ball x δ₀,
          ∃ K C : X →L[𝕜] X,
            fderiv 𝕜 (S T) y = K + C ∧ IsCompactOperator (K : X → X) ∧ ‖C‖ < lam := Iff.rfl

/-- Semigroup projection of `SatisfiesAssumptionC1`. -/
theorem SatisfiesAssumptionC1.isTimeSemigroup (h : SatisfiesAssumptionC1 𝕜 S A T δ₀ lam) :
    IsTimeSemigroup S := h.1

/-- Global-attractor projection of `SatisfiesAssumptionC1`. -/
theorem SatisfiesAssumptionC1.isGlobalAttractorSemigroup
    (h : SatisfiesAssumptionC1 𝕜 S A T δ₀ lam) : IsGlobalAttractorSemigroup S A := h.2.1

/-- Positivity `0 < T` of the discrete time step in `SatisfiesAssumptionC1`. -/
theorem SatisfiesAssumptionC1.pos_T (h : SatisfiesAssumptionC1 𝕜 S A T δ₀ lam) : 0 < T := h.2.2.1

/-- Positivity `0 < δ₀` of the neighborhood radius in `SatisfiesAssumptionC1`. -/
theorem SatisfiesAssumptionC1.pos_radius (h : SatisfiesAssumptionC1 𝕜 S A T δ₀ lam) : 0 < δ₀ :=
  h.2.2.2.1

/-- Membership `lam ∈ (0, 1 / 4)` in `SatisfiesAssumptionC1`. -/
theorem SatisfiesAssumptionC1.lam_mem_Ioo (h : SatisfiesAssumptionC1 𝕜 S A T δ₀ lam) :
    lam ∈ Set.Ioo (0 : ℝ) (1 / 4) := h.2.2.2.2.1

/-- Continuous differentiability of `S T` on `⋃ x ∈ A, Metric.ball x δ₀` from
`SatisfiesAssumptionC1`. -/
theorem SatisfiesAssumptionC1.contDiffOn (h : SatisfiesAssumptionC1 𝕜 S A T δ₀ lam) :
    ContDiffOn 𝕜 1 (S T) (⋃ x ∈ A, Metric.ball x δ₀) := h.2.2.2.2.2.1

/-- Compact-plus-contraction decomposition of `fderiv 𝕜 (S T) y` at `y ∈ ⋃ x ∈ A, Metric.ball x δ₀`
from `SatisfiesAssumptionC1`. -/
theorem SatisfiesAssumptionC1.exists_fderiv_decomp (h : SatisfiesAssumptionC1 𝕜 S A T δ₀ lam)
    {y : X} (hy : y ∈ ⋃ x ∈ A, Metric.ball x δ₀) :
    ∃ K C : X →L[𝕜] X,
      fderiv 𝕜 (S T) y = K + C ∧ IsCompactOperator (K : X → X) ∧ ‖C‖ < lam :=
  h.2.2.2.2.2.2 y hy

/-- Under `SatisfiesAssumptionC1`, at every `y ∈ ⋃ x ∈ A, Metric.ball x δ₀` there exists a
finite-dimensional subspace `F` of `X` with
`unitBallApproxDefect (fderiv 𝕜 (S T) y) F < 2 * lam`. -/
theorem SatisfiesAssumptionC1.exists_finiteDimensional_unitBallApproxDefect_lt
    (h : SatisfiesAssumptionC1 𝕜 S A T δ₀ lam) {y : X}
    (hy : y ∈ ⋃ x ∈ A, Metric.ball x δ₀) :
    ∃ F : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧
      unitBallApproxDefect (fderiv 𝕜 (S T) y) F < 2 * lam := by
  obtain ⟨K, C, hdecomp, hK, hC⟩ := h.exists_fderiv_decomp hy
  rw [hdecomp]
  exact exists_finiteDimensional_unitBallApproxDefect_lt_of_isCompactOperator hK hC

/-- **Well-definedness and attainment of `approxSubspaceDim (fderiv 𝕜 (S T) y) lam`** under
`SatisfiesAssumptionC1`: for every `y ∈ ⋃ x ∈ A, Metric.ball x δ₀`, there exists a
finite-dimensional subspace `F` of `X` achieving dimension
`approxSubspaceDim (fderiv 𝕜 (S T) y) lam` and unit-ball approximation defect `< 2 * lam`. -/
theorem SatisfiesAssumptionC1.exists_submodule_finrank_eq_approxSubspaceDim
    (h : SatisfiesAssumptionC1 𝕜 S A T δ₀ lam) {y : X}
    (hy : y ∈ ⋃ x ∈ A, Metric.ball x δ₀) :
    ∃ F : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧
      Module.finrank 𝕜 F = approxSubspaceDim (fderiv 𝕜 (S T) y) lam ∧
      unitBallApproxDefect (fderiv 𝕜 (S T) y) F < 2 * lam := by
  obtain ⟨K, C, hdecomp, hK, hC⟩ := h.exists_fderiv_decomp hy
  exact Papers.arxiv_2506_10388.exists_submodule_finrank_eq_approxSubspaceDim hdecomp hK hC

end Projections

end AssumptionC1Predicate

section GuardedSuprema

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Supremum `sup_{y ∈ B} ν_λ(D_y f)` of the minimal approximating subspace dimensions
`approxSubspaceDim (fderiv 𝕜 f y) lam` over `y ∈ B`. -/
noncomputable def supApproxSubspaceDim (f : X → X) (lam : ℝ) (B : Set X) : ℕ :=
  sSup ((fun y ↦ approxSubspaceDim (fderiv 𝕜 f y) lam) '' B)

/-- Uncurried defining formula for `supApproxSubspaceDim`. -/
theorem supApproxSubspaceDim_def :
    supApproxSubspaceDim (X := X) 𝕜 = fun f lam B ↦
      sSup ((fun y ↦ approxSubspaceDim (fderiv 𝕜 f y) lam) '' B) := rfl

@[grind =]
theorem supApproxSubspaceDim_apply (f : X → X) (lam : ℝ) (B : Set X) :
    supApproxSubspaceDim 𝕜 f lam B =
      sSup ((fun y ↦ approxSubspaceDim (fderiv 𝕜 f y) lam) '' B) := rfl

@[simp, grind =]
theorem supApproxSubspaceDim_empty (f : X → X) (lam : ℝ) :
    supApproxSubspaceDim 𝕜 f lam (∅ : Set X) = 0 := by simp [supApproxSubspaceDim_apply]

/-- Supremum `sup_{y ∈ B} ‖D_y f‖` of the Fréchet derivative operator norm `‖fderiv 𝕜 f y‖` over
`y ∈ B`. -/
noncomputable def supFDerivNorm (f : X → X) (B : Set X) : ℝ :=
  sSup ((fun y ↦ ‖fderiv 𝕜 f y‖) '' B)

/-- Uncurried defining formula for `supFDerivNorm`. -/
theorem supFDerivNorm_def :
    supFDerivNorm (X := X) 𝕜 = fun f B ↦ sSup ((fun y ↦ ‖fderiv 𝕜 f y‖) '' B) := rfl

@[grind =]
theorem supFDerivNorm_apply (f : X → X) (B : Set X) :
    supFDerivNorm 𝕜 f B = sSup ((fun y ↦ ‖fderiv 𝕜 f y‖) '' B) := rfl

@[simp, grind =]
theorem supFDerivNorm_empty (f : X → X) :
    supFDerivNorm 𝕜 f (∅ : Set X) = 0 := by simp [supFDerivNorm_apply]

/-- Nonnegativity of `supFDerivNorm`. -/
theorem supFDerivNorm_nonneg (f : X → X) (B : Set X) : 0 ≤ supFDerivNorm 𝕜 f B :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

variable {𝕜}

/-- Pointwise upper bound by `supApproxSubspaceDim` when the image of `B` is bounded above in
`ℕ`. -/
theorem le_supApproxSubspaceDim {f : X → X} {lam : ℝ} {B : Set X}
    (hbdd : BddAbove ((fun y ↦ approxSubspaceDim (fderiv 𝕜 f y) lam) '' B)) {y : X}
    (hy : y ∈ B) :
    approxSubspaceDim (fderiv 𝕜 f y) lam ≤ supApproxSubspaceDim 𝕜 f lam B :=
  le_csSup hbdd ⟨y, hy, rfl⟩

/-- Because `ℕ` is discrete, whenever `B` is nonempty and the approximating subspace dimensions on
`B` are bounded above, `supApproxSubspaceDim 𝕜 f lam B` is attained as a maximum at some `y₀ ∈ B`.
-/
theorem exists_mem_eq_supApproxSubspaceDim {f : X → X} {lam : ℝ} {B : Set X} (hne : B.Nonempty)
    (hbdd : BddAbove ((fun y ↦ approxSubspaceDim (fderiv 𝕜 f y) lam) '' B)) :
    ∃ y₀ ∈ B, approxSubspaceDim (fderiv 𝕜 f y₀) lam = supApproxSubspaceDim 𝕜 f lam B := by
  obtain ⟨y₀, hy₀, heq⟩ := Nat.sSup_mem (hne.image _) hbdd
  exact ⟨y₀, hy₀, heq⟩

/-- Pointwise upper bound by `supFDerivNorm` when the derivative norms on `B` are bounded above. -/
theorem norm_fderiv_le_supFDerivNorm {f : X → X} {B : Set X}
    (hbdd : BddAbove ((fun y ↦ ‖fderiv 𝕜 f y‖) '' B)) {y : X} (hy : y ∈ B) :
    ‖fderiv 𝕜 f y‖ ≤ supFDerivNorm 𝕜 f B :=
  le_csSup hbdd ⟨y, hy, rfl⟩

end GuardedSuprema

/-! ### Covering criterion and discrete exponential attractors for $C^1$ semigroups -/

section C1SemigroupTheorem

/-- Tube lemma for open neighborhoods of a compact subset `A` of a metric space: if `A ⊆ U` with
`IsOpen U` and `0 < δ_max`, there exists `δ ∈ (0, δ_max)` whose `δ`-neighborhood of `A` lies inside
`U`. -/
private lemma exists_tube_ball_subset_of_isCompact {V : Type*} [MetricSpace V] {A U : Set V}
    (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) {δ_max : ℝ} (hδ_max : 0 < δ_max) :
    ∃ δ ∈ Set.Ioo 0 δ_max, (⋃ x ∈ A, Metric.ball x δ) ⊆ U := by
  by_contra hnone
  push Not at hnone
  let d : ℕ → ℝ := fun m ↦ min (δ_max / 2) (1 / ((m : ℝ) + 1))
  have hd_mem : ∀ m : ℕ, d m ∈ Set.Ioo 0 δ_max := fun m ↦ by
    refine ⟨lt_min (half_pos hδ_max) (by positivity), ?_⟩
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_max)
  have hex : ∀ m : ℕ, ∃ a ∈ A, ∃ z : V, dist z a < d m ∧ z ∉ U := fun m ↦ by
    obtain ⟨z, hz_in, hz_not⟩ := Set.not_subset.1 (hnone (d m) (hd_mem m))
    rcases mem_iUnion₂.1 hz_in with ⟨a, haA, hza⟩
    exact ⟨a, haA, z, Metric.mem_ball.1 hza, hz_not⟩
  choose a haA z hza hz_not using hex
  obtain ⟨a₀, ha₀A, φ, hφ, ha_lim⟩ := hA.isSeqCompact haA
  have hz_lim : Tendsto (fun j ↦ z (φ j)) atTop (𝓝 a₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hinv : Tendsto (fun j : ℕ ↦ 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    filter_upwards [(Metric.tendsto_nhds.1 ha_lim) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.1 hinv) (ε / 2) (half_pos hε)] with j hj₁ hj₂
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hj₂
    have hzd : dist (z (φ j)) (a (φ j)) < ε / 2 :=
      ((hza (φ j)).trans_le (min_le_right _ _)).trans hj₂
    dsimp only [Function.comp_apply] at hj₁
    change dist (z (φ j)) a₀ < ε
    linarith [dist_triangle (z (φ j)) (a (φ j)) a₀]
  have hev : ∀ᶠ j in atTop, z (φ j) ∈ U := hz_lim.eventually (hU.mem_nhds (hAU ha₀A))
  obtain ⟨j, hj⟩ := hev.exists
  exact hz_not (φ j) hj

/-- On any nontrivial normed space `X`, if `A` is nonempty and bounded and `0 < δ < δ₀`, then any
subset `B` of the open `δ`-neighborhood of `A` is strictly contained in the open `δ₀`-neighborhood
of `A`. -/
private lemma ssubset_biUnion_ball_of_lt {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [Nontrivial X] {A B : Set X} (hA_ne : A.Nonempty) (hA_bdd : IsBounded A)
    {δ δ₀ : ℝ} (hδ : 0 < δ) (hδlt : δ < δ₀) (hB : B ⊆ ⋃ x ∈ A, Metric.ball x δ) :
    B ⊂ ⋃ x ∈ A, Metric.ball x δ₀ := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hsub : B ⊆ ⋃ x ∈ A, Metric.ball x δ₀ :=
    hB.trans (iUnion₂_mono fun _ _ ↦ Metric.ball_subset_ball hδlt.le)
  refine ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ ?_⟩
  have ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨R, hAR⟩ := hA_bdd.subset_closedBall a₀
  have hR_nn : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.1 (hAR ha₀))
  let t₁ : ℝ := (R + δ₀) / ‖v‖
  have ht₁_pos : 0 < t₁ := div_pos (by linarith) hv_pos
  let γ : ℝ → X := fun t ↦ a₀ + t • v
  let φ : ℝ → ℝ := fun t ↦ Metric.infDist (γ t) A
  have hφ_cont : Continuous φ :=
    (Metric.continuous_infDist_pt A).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hφ0 : φ 0 = 0 := by simp [φ, γ, Metric.infDist_zero_of_mem ha₀]
  have hφ1 : δ₀ ≤ φ t₁ := (Metric.le_infDist hA_ne).2 fun x hxA ↦ by
    have hxa₀ : ‖x - a₀‖ ≤ R := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 (hAR hxA)
    have hγa₀ : ‖γ t₁ - a₀‖ = R + δ₀ := by
      simp [γ, t₁, norm_smul, Real.norm_of_nonneg ht₁_pos.le, div_mul_cancel₀ _ hv_pos.ne']
    have htri := norm_sub_le_norm_sub_add_norm_sub (γ t₁) x a₀
    rw [dist_eq_norm]; linarith
  let μ : ℝ := (δ + δ₀) / 2
  have hμ_mem : μ ∈ Icc (φ 0) (φ t₁) := by
    rw [hφ0]; exact ⟨by dsimp [μ]; linarith, (by dsimp [μ]; linarith : μ ≤ δ₀).trans hφ1⟩
  obtain ⟨t, _, hφt⟩ := intermediate_value_Icc ht₁_pos.le hφ_cont.continuousOn hμ_mem
  have hlt_δ₀ : Metric.infDist (γ t) A < δ₀ := by change φ t < δ₀; rw [hφt]; dsimp [μ]; linarith
  obtain ⟨x₀, hx₀A, hdist_lt⟩ := (Metric.infDist_lt_iff hA_ne).1 hlt_δ₀
  have hmem_δ₀ : γ t ∈ ⋃ x ∈ A, Metric.ball x δ₀ :=
    mem_iUnion₂.2 ⟨x₀, hx₀A, Metric.mem_ball.2 hdist_lt⟩
  rcases mem_iUnion₂.1 (hB (heq.symm ▸ hmem_δ₀)) with ⟨x₁, hx₁A, hdist₁⟩
  have hle : μ ≤ dist (γ t) x₁ := hφt ▸ Metric.infDist_le_dist_of_mem hx₁A
  linarith [Metric.mem_ball.1 hdist₁, show (δ + δ₀) / 2 = μ from rfl]

/-- Construction of the `S(T)`-positively invariant bounded absorbing set
`B = ⋃ k ≥ k₀, S (k • T) '' B_δ ⊆ B_δ` containing the global attractor `A`. -/
private lemma exists_absorbing_invariant_subset_biUnion_ball {𝒯 V : Type*} [AddCommMonoid 𝒯]
    [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯] [CanonicallyOrderedAdd 𝒯] [Archimedean 𝒯]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {A : Set V}
    (hA : IsGlobalAttractorSemigroup S A) {T : 𝒯} (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Set V, B ⊆ (⋃ x ∈ A, Metric.ball x δ) ∧ A ⊆ B ∧ B.Nonempty ∧ IsBounded B ∧
      IsAbsorbingSemigroup S B ∧ S T '' B ⊆ B := by
  let Bδ : Set V := ⋃ x ∈ A, Metric.ball x δ
  obtain ⟨hBδ_bdd, hBδ_abs⟩ := isAbsorbingSemigroup_biUnion_ball_of_attractsBoundedSets
    hA.isCompact.isBounded hA.attractsBoundedSets hδ
  obtain ⟨t₀, ht₀⟩ := hBδ_abs Bδ hBδ_bdd
  obtain ⟨k₀, hk₀⟩ := Archimedean.arch t₀ hT
  let B : Set V := ⋃ k ≥ k₀, S (k • T) '' Bδ
  have hB_sub : B ⊆ Bδ := fun y hy ↦ by
    rcases mem_iUnion₂.1 hy with ⟨k, hk, hyk⟩
    exact ht₀ (hk₀.trans (nsmul_le_nsmul_left hT.le hk)) hyk
  have hA_sub_Bδ : A ⊆ Bδ := fun x hx ↦ mem_iUnion₂.2 ⟨x, hx, Metric.mem_ball_self hδ⟩
  have hA_sub_B : A ⊆ B := fun x hx ↦ by
    have hx_img : x ∈ S (k₀ • T) '' A := by rwa [hA.isInvariantSemigroup (k₀ • T)]
    exact mem_iUnion₂.2 ⟨k₀, le_rfl, image_mono hA_sub_Bδ hx_img⟩
  have hB_inv : S T '' B ⊆ B := by
    rintro _ ⟨y, hy, rfl⟩
    rcases mem_iUnion₂.1 hy with ⟨k, hk, x, hxBδ, rfl⟩
    refine mem_iUnion₂.2 ⟨k + 1, hk.trans (Nat.le_succ k), x, hxBδ, ?_⟩
    rw [add_nsmul, one_nsmul, add_comm (k • T) T, hS.map_add]
  have hB_abs : IsAbsorbingSemigroup S B := fun G hG ↦ by
    obtain ⟨t_G, ht_G⟩ := hBδ_abs G hG
    refine ⟨t_G + k₀ • T, fun t ht ↦ ?_⟩
    rintro _ ⟨g, hgG, rfl⟩
    obtain ⟨d, rfl⟩ := exists_add_of_le ht
    rw [show t_G + k₀ • T + d = k₀ • T + (t_G + d) by abel, hS.map_add]
    exact mem_iUnion₂.2 ⟨k₀, le_rfl, S (t_G + d) g, ht_G le_self_add ⟨g, hgG, rfl⟩, rfl⟩
  exact ⟨B, hB_sub, hA_sub_B, hA.nonempty.mono hA_sub_B, hBδ_bdd.subset hB_sub, hB_abs, hB_inv⟩

/-- Linearized closed-ball covering estimate at `y ∈ B`: for every `r > 0`, the image
`L '' closedBall 0 r` of a bounded operator `L` admitting an `n_y`-dimensional subspace with
`unitBallApproxDefect L F < 2 * lam` (`n_y ≤ n`, `‖L‖ ≤ M`) is covered by at most
`(1 + 8 √n M / σ) ^ rclikeRealDim 𝕜 n` balls of radius `(σ / 4 + 2 * lam) * r` centered at `L z_i`.
-/
private lemma exists_fderiv_closedBall_cover {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {L : X →L[𝕜] X} {n : ℕ} {M lam σ r : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    (hr : 0 < r) (hL_norm : ‖L‖ ≤ M)
    (hexF : ∃ F : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ Module.finrank 𝕜 F ≤ n ∧
      unitBallApproxDefect L F < 2 * lam) :
    ∃ Z : Finset X,
      (Z.card : ℝ) ≤ (1 + 8 * Real.sqrt n * M / σ) ^ rclikeRealDim 𝕜 n ∧
      L '' Metric.closedBall 0 r ⊆
        ⋃ z ∈ Z, Metric.ball (L z) ((σ / 4 + 2 * lam) * r) := by
  classical
  have hM_nn : 0 ≤ M := (norm_nonneg L).trans hL_norm
  let H : ℝ := (1 + 8 * Real.sqrt n * M / σ) ^ rclikeRealDim 𝕜 n
  have hbase : 1 ≤ 1 + 8 * Real.sqrt n * M / σ := by
    have hterm : 0 ≤ 8 * Real.sqrt n * M / σ :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hM_nn) hσ.le
    linarith
  have h1H : 1 ≤ H := one_le_pow₀ hbase
  by_cases hL0 : L = 0
  · refine ⟨{0}, by simpa using h1H, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    simp only [hL0, zero_apply, Finset.mem_singleton, iUnion_iUnion_eq_left]
    exact Metric.mem_ball_self (mul_pos (by linarith) hr)
  · have hL_pos : 0 < ‖L‖ := norm_pos_iff.2 hL0
    obtain ⟨F, hF_fd, hF_rank_le, hF_def⟩ := hexF
    let n_y : ℕ := Module.finrank 𝕜 F
    let ε_y : ℝ := σ * r / (4 * ‖L‖)
    have hε_pos : 0 < ε_y := div_pos (mul_pos hσ hr) (by positivity)
    obtain ⟨C, _, hC_cov, hC_card⟩ :=
      exists_finset_openBall_cover_closedBall_sqrt (𝕜 := 𝕜) (X_n := F) rfl hr.le hε_pos
    let Z : Finset X := C.image Subtype.val
    refine ⟨Z, ?_, ?_⟩
    · have hratio : 2 * Real.sqrt n_y * r / ε_y = 8 * Real.sqrt n_y * ‖L‖ / σ := by
        dsimp [ε_y]
        field_simp [hr.ne', hσ.ne', hL_pos.ne']
        ring
      have hsqrt_le : Real.sqrt n_y ≤ Real.sqrt n :=
        Real.sqrt_le_sqrt (by exact_mod_cast hF_rank_le)
      have hfac_le : 1 + 8 * Real.sqrt n_y * ‖L‖ / σ ≤ 1 + 8 * Real.sqrt n * M / σ := by
        have hmul_le : 8 * Real.sqrt n_y * ‖L‖ ≤ 8 * Real.sqrt n * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hL_norm (norm_nonneg L)
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        linarith [div_le_div_of_nonneg_right hmul_le hσ.le]
      have hfac_nn : 0 ≤ 1 + 8 * Real.sqrt n_y * ‖L‖ / σ := by positivity
      calc (Z.card : ℝ)
        _ ≤ (C.card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ ≤ (1 + 2 * Real.sqrt n_y * r / ε_y) ^ rclikeRealDim 𝕜 n_y := hC_card
        _ = (1 + 8 * Real.sqrt n_y * ‖L‖ / σ) ^ rclikeRealDim 𝕜 n_y := by rw [hratio]
        _ ≤ (1 + 8 * Real.sqrt n * M / σ) ^ rclikeRealDim 𝕜 n_y :=
            pow_le_pow_left₀ hfac_nn hfac_le _
        _ ≤ H := pow_le_pow_right₀ hbase (rclikeRealDim_mono 𝕜 hF_rank_le)
    · rintro _ ⟨w, hw, rfl⟩
      have hw_norm : ‖w‖ ≤ r := mem_closedBall_zero_iff.1 hw
      obtain ⟨z, hzF, hz_norm, hLwz⟩ :=
        exists_mem_norm_le_and_norm_sub_lt_of_unitBallApproxDefect_lt hF_def hr hw_norm
      have hz_mem : (⟨z, hzF⟩ : F) ∈ Metric.closedBall (0 : F) r :=
        mem_closedBall_zero_iff.2 hz_norm
      rcases mem_iUnion₂.1 (hC_cov hz_mem) with ⟨c, hcC, hzc⟩
      have hzc_norm : ‖z - c.1‖ < ε_y := by
        simpa [dist_eq_norm] using Metric.mem_ball.1 hzc
      refine mem_iUnion₂.2 ⟨c.1, Finset.mem_image.2 ⟨c, hcC, rfl⟩, Metric.mem_ball.2 ?_⟩
      rw [dist_eq_norm]
      have hsplit : L w - L c.1 = L (w - z) + L (z - c.1) := by
        rw [← map_add, sub_add_sub_cancel, map_sub]
      have hLc : ‖L (z - c.1)‖ ≤ σ * r / 4 := by
        calc ‖L (z - c.1)‖ ≤ ‖L‖ * ‖z - c.1‖ := L.le_opNorm _
          _ ≤ ‖L‖ * ε_y := mul_le_mul_of_nonneg_left hzc_norm.le (norm_nonneg L)
          _ = σ * r / 4 := by
              dsimp [ε_y]
              field_simp [hL_pos.ne']
      calc ‖L w - L c.1‖ = ‖L (w - z) + L (z - c.1)‖ := by rw [hsplit]
        _ ≤ ‖L (w - z)‖ + ‖L (z - c.1)‖ := norm_add_le _ _
        _ < 2 * lam * r + σ * r / 4 := add_lt_add_of_lt_of_le hLwz hLc
        _ = (σ / 4 + 2 * lam) * r := by ring

/-- Single-step nonlinear covering of `S T '' (Metric.ball y r ∩ G)` by at most `H` internal open
balls of radius `(σ + 4 * lam) * r`. -/
private lemma exists_finset_cover_image_ball_inter {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {f : X → X} {y : X} {n : ℕ}
    {M lam σ r r₀ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) (hr : 0 < r) (hrr₀ : r ≤ r₀)
    (hL_norm : ‖fderiv 𝕜 f y‖ ≤ M)
    (hexF : ∃ F : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ Module.finrank 𝕜 F ≤ n ∧
      unitBallApproxDefect (fderiv 𝕜 f y) F < 2 * lam)
    (htaylor : ∀ z ∈ Metric.ball y r₀, ‖f z - f y - fderiv 𝕜 f y (z - y)‖ ≤ (σ / 4) * ‖z - y‖)
    (G : Set X) :
    ∃ Y : Finset X,
      (Y : Set X) ⊆ f '' (Metric.ball y r ∩ G) ∧
      f '' (Metric.ball y r ∩ G) ⊆ ⋃ u ∈ Y, Metric.ball u ((σ + 4 * lam) * r) ∧
      (Y.card : ℝ) ≤ (1 + 8 * Real.sqrt n * M / σ) ^ rclikeRealDim 𝕜 n := by
  classical
  obtain ⟨Z, hZ_card, hZ_cov⟩ :=
    exists_fderiv_closedBall_cover hlam hσ hr hL_norm hexF
  let target : Set X := f '' (Metric.ball y r ∩ G)
  let rad : ℝ := (σ + 4 * lam) * r / 2
  have hext : target ⊆ ⋃ z_i ∈ Z, Metric.ball (f y + fderiv 𝕜 f y z_i) rad := by
    rintro _ ⟨z, ⟨hzy, _⟩, rfl⟩
    have hzy_norm : ‖z - y‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.1 hzy
    have hzy_cb : z - y ∈ Metric.closedBall (0 : X) r := mem_closedBall_zero_iff.2 hzy_norm.le
    have hmem_img : fderiv 𝕜 f y (z - y) ∈ fderiv 𝕜 f y '' Metric.closedBall 0 r :=
      ⟨z - y, hzy_cb, rfl⟩
    rcases mem_iUnion₂.1 (hZ_cov hmem_img) with ⟨z_i, hziZ, hdist_i⟩
    have hlin : ‖fderiv 𝕜 f y (z - y) - fderiv 𝕜 f y z_i‖ < (σ / 4 + 2 * lam) * r := by
      simpa [dist_eq_norm] using Metric.mem_ball.1 hdist_i
    have hrem : ‖f z - f y - fderiv 𝕜 f y (z - y)‖ ≤ (σ / 4) * r :=
      (htaylor z (Metric.ball_subset_ball hrr₀ hzy)).trans
        (mul_le_mul_of_nonneg_left hzy_norm.le (by positivity))
    refine mem_iUnion₂.2 ⟨z_i, hziZ, Metric.mem_ball.2 ?_⟩
    rw [dist_eq_norm]
    have hsplit : f z - (f y + fderiv 𝕜 f y z_i) =
        (f z - f y - fderiv 𝕜 f y (z - y)) + (fderiv 𝕜 f y (z - y) - fderiv 𝕜 f y z_i) := by
      abel
    calc ‖f z - (f y + fderiv 𝕜 f y z_i)‖
      _ ≤ ‖f z - f y - fderiv 𝕜 f y (z - y)‖ + ‖fderiv 𝕜 f y (z - y) - fderiv 𝕜 f y z_i‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ < (σ / 4) * r + (σ / 4 + 2 * lam) * r := add_lt_add_of_le_of_lt hrem hlin
      _ = rad := by dsimp [rad]; ring
  let Z' : Finset X :=
    Z.filter fun z_i ↦ (target ∩ Metric.ball (f y + fderiv 𝕜 f y z_i) rad).Nonempty
  have hne : ∀ z_i ∈ Z', (target ∩ Metric.ball (f y + fderiv 𝕜 f y z_i) rad).Nonempty :=
    fun _ hz ↦ (Finset.mem_filter.1 hz).2
  let Y : Finset X := Z'.attach.image fun z_i ↦ (hne z_i.1 z_i.2).some
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_image.1 hu with ⟨z_i, _, rfl⟩
    exact (hne z_i.1 z_i.2).some_mem.1
  · intro v hv
    rcases mem_iUnion₂.1 (hext hv) with ⟨z_i, hziZ, hv_ball⟩
    have hziZ' : z_i ∈ Z' := Finset.mem_filter.2 ⟨hziZ, ⟨v, hv, hv_ball⟩⟩
    refine mem_iUnion₂.2 ⟨(hne z_i hziZ').some,
      Finset.mem_image.2 ⟨⟨z_i, hziZ'⟩, Finset.mem_attach _ _, rfl⟩, Metric.mem_ball.2 ?_⟩
    have hu_ball : dist (hne z_i hziZ').some (f y + fderiv 𝕜 f y z_i) < rad :=
      Metric.mem_ball.1 (hne z_i hziZ').some_mem.2
    have hv_dist : dist v (f y + fderiv 𝕜 f y z_i) < rad := Metric.mem_ball.1 hv_ball
    have htri := dist_triangle_right v (hne z_i hziZ').some (f y + fderiv 𝕜 f y z_i)
    have h2rad : rad + rad = (σ + 4 * lam) * r := by dsimp [rad]; ring
    linarith
  · calc (Y.card : ℝ) ≤ (Z'.card : ℝ) := by
          exact_mod_cast Finset.card_image_le.trans Finset.card_attach.le
      _ ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ (1 + 8 * Real.sqrt n * M / σ) ^ rclikeRealDim 𝕜 n := hZ_card

/-- Uniform neighborhood, derivative-norm, approximating-dimension, and first-order Taylor bounds
around a compact global attractor `A` under `SatisfiesAssumptionC1`. -/
private lemma exists_c1_uniform_neighborhood_bounds {𝕜 : Type*} [RCLike 𝕜]
    {𝒯 X : Type*} [AddCommMonoid 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯]
    [CanonicallyOrderedAdd 𝒯] [Archimedean 𝒯] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {S : 𝒯 → X → X} {A : Set X} {T : 𝒯} {δ₀ lam : ℝ}
    (h : SatisfiesAssumptionC1 𝕜 S A T δ₀ lam) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) (1 - 4 * lam)) :
    ∃ (r₀ δ : ℝ) (B : Set X),
      0 < r₀ ∧ 0 < δ ∧ δ < δ₀ ∧ δ < (σ + 4 * lam) * r₀ ∧
      B ⊆ (⋃ x ∈ A, Metric.ball x δ) ∧
      B ⊆ (⋃ x ∈ A, Metric.ball x δ₀) ∧
      A ⊆ B ∧ B.Nonempty ∧ IsBounded B ∧ IsAbsorbingSemigroup S B ∧ S T '' B ⊆ B ∧
      BddAbove ((fun y ↦ approxSubspaceDim (fderiv 𝕜 (S T) y) lam) '' B) ∧
      BddAbove ((fun y ↦ ‖fderiv 𝕜 (S T) y‖) '' B) ∧
      ∀ y ∈ B, ∀ z ∈ Metric.ball y r₀,
        ‖S T z - S T y - fderiv 𝕜 (S T) y (z - y)‖ ≤ (σ / 4) * ‖z - y‖ := by
  classical
  have hS := h.isTimeSemigroup; have hA := h.isGlobalAttractorSemigroup
  have hT := h.pos_T; have hδ₀ := h.pos_radius; have hlam := h.lam_mem_Ioo
  let q : ℝ := σ + 4 * lam
  have hq_pos : 0 < q := by dsimp [q]; linarith [hσ.1, hlam.1]
  let U₀ : Set X := ⋃ x ∈ A, Metric.ball x δ₀
  have hU₀_open : IsOpen U₀ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hfderiv_cont : ContinuousOn (fderiv 𝕜 (S T)) U₀ :=
    h.contDiffOn.continuousOn_fderiv_of_isOpen hU₀_open le_rfl
  have hdiffOn : DifferentiableOn 𝕜 (S T) U₀ := h.contDiffOn.differentiableOn_one
  have hdiffAt : ∀ w ∈ U₀, DifferentiableAt 𝕜 (S T) w :=
    fun w hw ↦ (hdiffOn w hw).differentiableAt (hU₀_open.mem_nhds hw)
  have hxU₀ : ∀ x : A, x.1 ∈ U₀ := fun x ↦ mem_iUnion₂.2 ⟨x.1, x.2, Metric.mem_ball_self hδ₀⟩
  choose Kx Cx hKCx_eq hKx_comp hCx_lt using fun x : A ↦ h.exists_fderiv_decomp (hxU₀ x)
  have hr_ex : ∀ x : A, ∃ r > 0, r ≤ δ₀ ∧ ∀ y ∈ Metric.ball x.1 r,
      ‖fderiv 𝕜 (S T) y - fderiv 𝕜 (S T) x.1‖ < 1 ∧
      ‖fderiv 𝕜 (S T) y - fderiv 𝕜 (S T) x.1‖ < (lam - ‖Cx x‖) / 2 ∧
      ‖fderiv 𝕜 (S T) y - fderiv 𝕜 (S T) x.1‖ < σ / 8 := fun x ↦ by
    let εx : ℝ := min 1 (min ((lam - ‖Cx x‖) / 2) (σ / 8))
    have hεx : 0 < εx := lt_min zero_lt_one (lt_min (by linarith [hCx_lt x]) (by linarith [hσ.1]))
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.1
      (hfderiv_cont.continuousAt (hU₀_open.mem_nhds (hxU₀ x))) εx hεx
    refine ⟨min δ₀ ρ, lt_min hδ₀ hρ_pos, min_le_left _ _, fun y hy ↦ ?_⟩
    have hlt : ‖fderiv 𝕜 (S T) y - fderiv 𝕜 (S T) x.1‖ < εx := by
      simpa [dist_eq_norm] using hρ ((Metric.mem_ball.1 hy).trans_le (min_le_right _ _))
    exact ⟨hlt.trans_le (min_le_left _ _),
      hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  choose rx hrx_pos hrx_le hrx_est using hr_ex
  obtain ⟨s, hs_cov⟩ := hA.isCompact.elim_finite_subcover (fun x : A ↦ Metric.ball x.1 (rx x / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun a ha ↦ mem_iUnion.2 ⟨⟨a, ha⟩, Metric.mem_ball_self (half_pos (hrx_pos ⟨a, ha⟩))⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA.nonempty
    rcases mem_iUnion₂.1 (hs_cov ha₀) with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  let r₀ : ℝ := (s.inf' hs_ne rx) / 2
  have hr₀_pos : 0 < r₀ := half_pos ((Finset.lt_inf'_iff hs_ne).2 fun i _ ↦ hrx_pos i)
  have hr₀_le : ∀ i ∈ s, r₀ ≤ rx i / 2 :=
    fun i hi ↦ div_le_div_of_nonneg_right (Finset.inf'_le rx hi) zero_le_two
  let U : Set X := ⋃ i ∈ s, Metric.ball i.1 (rx i / 2)
  obtain ⟨δ, hδ_mem', hBδ_sub_U⟩ := exists_tube_ball_subset_of_isCompact hA.isCompact
    (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball) hs_cov (lt_min hδ₀ (mul_pos hq_pos hr₀_pos))
  have hδ_pos : 0 < δ := hδ_mem'.1
  have hδ_lt_δ₀ : δ < δ₀ := hδ_mem'.2.trans_le (min_le_left _ _)
  have hδ_lt_qr₀ : δ < q * r₀ := hδ_mem'.2.trans_le (min_le_right _ _)
  obtain ⟨B, hB_sub_Bδ, hA_sub_B, hB_ne, hB_bdd, hB_abs, hB_inv⟩ :=
    exists_absorbing_invariant_subset_biUnion_ball hS hA hT hδ_pos
  have hB_sub_U₀ : B ⊆ U₀ :=
    hB_sub_Bδ.trans (iUnion₂_mono fun _ _ ↦ Metric.ball_subset_ball hδ_lt_δ₀.le)
  have hnorm_bdd : BddAbove ((fun y ↦ ‖fderiv 𝕜 (S T) y‖) '' B) := by
    refine ⟨1 + s.sup' hs_ne (fun i ↦ ‖fderiv 𝕜 (S T) i.1‖), ?_⟩
    rintro _ ⟨y, hyB, rfl⟩
    rcases mem_iUnion₂.1 (hBδ_sub_U (hB_sub_Bδ hyB)) with ⟨i, his, hyi⟩
    have hy_ri : y ∈ Metric.ball i.1 (rx i) :=
      Metric.ball_subset_ball (half_le_self (hrx_pos i).le) hyi
    have hdiff_lt : ‖fderiv 𝕜 (S T) y - fderiv 𝕜 (S T) i.1‖ < 1 := (hrx_est i y hy_ri).1
    have hi_le := Finset.le_sup' (fun j : A ↦ ‖fderiv 𝕜 (S T) j.1‖) his
    calc ‖fderiv 𝕜 (S T) y‖
      _ ≤ ‖fderiv 𝕜 (S T) y - fderiv 𝕜 (S T) i.1‖ + ‖fderiv 𝕜 (S T) i.1‖ := by
          simpa [sub_add_cancel] using norm_add_le (fderiv 𝕜 (S T) y - fderiv 𝕜 (S T) i.1)
            (fderiv 𝕜 (S T) i.1)
      _ ≤ 1 + s.sup' hs_ne (fun j ↦ ‖fderiv 𝕜 (S T) j.1‖) := add_le_add hdiff_lt.le hi_le
  have hFx_ex : ∀ x : A, ∃ F : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧
      unitBallApproxDefect (fderiv 𝕜 (S T) x.1) F < lam + ‖Cx x‖ := fun x ↦ by
    obtain ⟨F, hF_fd, hF_lt⟩ :=
      exists_finiteDimensional_unitBallApproxDefect_lt_of_isCompactOperator (hKx_comp x)
        (show ‖Cx x‖ < (lam + ‖Cx x‖) / 2 by linarith [hCx_lt x])
    exact ⟨F, hF_fd, by rw [hKCx_eq x]; linarith⟩
  choose Fx hFx_fd hFx_lt using hFx_ex
  have hdim_bdd : BddAbove ((fun y ↦ approxSubspaceDim (fderiv 𝕜 (S T) y) lam) '' B) := by
    refine ⟨s.sup' hs_ne (fun i ↦ Module.finrank 𝕜 (Fx i)), ?_⟩
    rintro _ ⟨y, hyB, rfl⟩
    rcases mem_iUnion₂.1 (hBδ_sub_U (hB_sub_Bδ hyB)) with ⟨i, his, hyi⟩
    have hy_ri : y ∈ Metric.ball i.1 (rx i) :=
      Metric.ball_subset_ball (half_le_self (hrx_pos i).le) hyi
    have hdef_y : unitBallApproxDefect (fderiv 𝕜 (S T) y) (Fx i) < 2 * lam := by
      have hpert := unitBallApproxDefect_le_add_two_mul_norm_sub
        (fderiv 𝕜 (S T) y) (fderiv 𝕜 (S T) i.1) (Fx i)
      linarith [(hrx_est i y hy_ri).2.1, hFx_lt i]
    have _ : FiniteDimensional 𝕜 (Fx i) := hFx_fd i
    exact (approxSubspaceDim_le_of_unitBallApproxDefect_lt (Fx i) hdef_y).trans
      (Finset.le_sup' (fun j : A ↦ Module.finrank 𝕜 (Fx j)) his)
  have htaylor : ∀ y ∈ B, ∀ z ∈ Metric.ball y r₀,
      ‖S T z - S T y - fderiv 𝕜 (S T) y (z - y)‖ ≤ (σ / 4) * ‖z - y‖ := by
    let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    intro y hyB z hzy
    rcases mem_iUnion₂.1 (hBδ_sub_U (hB_sub_Bδ hyB)) with ⟨i, his, hyi⟩
    have hy_ball : y ∈ Metric.ball i.1 (rx i) :=
      Metric.ball_subset_ball (half_le_self (hrx_pos i).le) hyi
    have hz_ball : z ∈ Metric.ball i.1 (rx i) := Metric.mem_ball.2 <| by
      linarith [Metric.mem_ball.1 hzy, Metric.mem_ball.1 hyi, hr₀_le i his,
        dist_triangle z y i.1]
    have hball_sub_U₀ : Metric.ball i.1 (rx i) ⊆ U₀ :=
      (Metric.ball_subset_ball (hrx_le i)).trans fun w hw ↦ mem_iUnion₂.2 ⟨i.1, i.2, hw⟩
    have hbound : ∀ w ∈ Metric.ball i.1 (rx i),
        ‖fderiv 𝕜 (S T) w - fderiv 𝕜 (S T) y‖ ≤ σ / 4 := fun w hw ↦ by
      have htri : ‖fderiv 𝕜 (S T) w - fderiv 𝕜 (S T) y‖ ≤
          ‖fderiv 𝕜 (S T) w - fderiv 𝕜 (S T) i.1‖ +
            ‖fderiv 𝕜 (S T) y - fderiv 𝕜 (S T) i.1‖ := by
        simpa [sub_sub_sub_cancel_right] using
          norm_sub_le (fderiv 𝕜 (S T) w - fderiv 𝕜 (S T) i.1)
            (fderiv 𝕜 (S T) y - fderiv 𝕜 (S T) i.1)
      linarith [(hrx_est i w hw).2.2, (hrx_est i y hy_ball).2.2]
    exact (convex_ball i.1 (rx i)).norm_image_sub_le_of_norm_fderiv_le'
      (fun w hw ↦ hdiffAt w (hball_sub_U₀ hw)) hbound hy_ball hz_ball
  exact ⟨r₀, δ, B, hr₀_pos, hδ_pos, hδ_lt_δ₀, hδ_lt_qr₀, hB_sub_Bδ, hB_sub_U₀, hA_sub_B,
    hB_ne, hB_bdd, hB_abs, hB_inv, hdim_bdd, hnorm_bdd, htaylor⟩

/-- **Iterated open-ball covering criterion for $C^1$ semigroups**: if `SatisfiesAssumptionC1`
holds for `S` with global attractor `A`, time step `T > 0`, radius `δ₀ > 0`, and
`lam ∈ (0, 1 / 4)`, then for every `σ ∈ (0, 1 - 4 * lam)` there exist `r₀ > 0`, `b₀ > 0`,
`δ ∈ (0, δ₀)`, and a nonempty bounded absorbing `S(T)`-positively invariant set `B` contained in
`⋃ x ∈ A, Metric.ball x δ` (hence strictly contained in `⋃ x ∈ A, Metric.ball x δ₀` whenever `X`
is nontrivial) such that both `supApproxSubspaceDim 𝕜 (S T) lam B` (attained as a maximum on `B`)
and `supFDerivNorm 𝕜 (S T) B` are bounded above, and `HasIteratedBallCover` holds at `k₀ = 1` with
contraction factor `σ + 4 * lam` and growth factor `(1 + 8 * √n * M / σ) ^ rclikeRealDim 𝕜 n`. -/
theorem exists_hasIteratedBallCover_of_satisfiesAssumptionC1 {𝕜 : Type*} [RCLike 𝕜]
    {𝒯 X : Type*} [AddCommMonoid 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯]
    [CanonicallyOrderedAdd 𝒯] [Archimedean 𝒯] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {S : 𝒯 → X → X} {A : Set X} {T : 𝒯} {δ₀ lam : ℝ}
    (h : SatisfiesAssumptionC1 𝕜 S A T δ₀ lam) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) (1 - 4 * lam)) :
    ∃ (r₀ b₀ δ : ℝ) (B : Set X),
      0 < r₀ ∧ 0 < b₀ ∧ δ ∈ Set.Ioo 0 δ₀ ∧
      B ⊆ (⋃ x ∈ A, Metric.ball x δ) ∧ B ⊆ (⋃ x ∈ A, Metric.ball x δ₀) ∧
      (Nontrivial X → B ⊂ ⋃ x ∈ A, Metric.ball x δ₀) ∧
      A ⊆ B ∧ B.Nonempty ∧ IsBounded B ∧ IsAbsorbingSemigroup S B ∧ S T '' B ⊆ B ∧
      BddAbove ((fun y ↦ approxSubspaceDim (fderiv 𝕜 (S T) y) lam) '' B) ∧
      (∃ y₀ ∈ B,
        approxSubspaceDim (fderiv 𝕜 (S T) y₀) lam = supApproxSubspaceDim 𝕜 (S T) lam B) ∧
      BddAbove ((fun y ↦ ‖fderiv 𝕜 (S T) y‖) '' B) ∧ 0 ≤ supFDerivNorm 𝕜 (S T) B ∧
      HasIteratedBallCover S T B 1 r₀ b₀ (σ + 4 * lam)
        ((1 + 8 * Real.sqrt (supApproxSubspaceDim 𝕜 (S T) lam B) *
          supFDerivNorm 𝕜 (S T) B / σ) ^
            rclikeRealDim 𝕜 (supApproxSubspaceDim 𝕜 (S T) lam B)) := by
  classical
  have hS := h.isTimeSemigroup; have hA := h.isGlobalAttractorSemigroup; have hlam := h.lam_mem_Ioo
  let q : ℝ := σ + 4 * lam
  have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [q]; linarith [hσ.1, hlam.1], by dsimp [q]; linarith [hσ.2]⟩
  obtain ⟨r₀, δ, B, hr₀_pos, hδ_pos, hδ_lt_δ₀, hδ_lt_qr₀, hB_sub_Bδ, hB_sub_U₀, hA_sub_B,
    hB_ne, hB_bdd, hB_abs, hB_inv, hdim_bdd, hnorm_bdd, htaylor⟩ :=
    exists_c1_uniform_neighborhood_bounds h hσ
  let Bδ : Set X := ⋃ x ∈ A, Metric.ball x δ
  let n : ℕ := supApproxSubspaceDim 𝕜 (S T) lam B
  let M : ℝ := supFDerivNorm 𝕜 (S T) B
  have hM_nn : 0 ≤ M := supFDerivNorm_nonneg 𝕜 (S T) B
  let H : ℝ := (1 + 8 * Real.sqrt n * M / σ) ^ rclikeRealDim 𝕜 n
  have h1H : 1 ≤ H := one_le_pow₀ <| by
    have := div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
      (Real.sqrt_nonneg n)) hM_nn) hσ.1.le
    linarith
  have hH_pos : 0 < H := zero_lt_one.trans_le h1H
  obtain ⟨sA, hsA_cov⟩ := hA.isCompact.elim_finite_subcover
    (fun a : A ↦ Metric.ball a.1 ((q * r₀ - δ) / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun a ha ↦ mem_iUnion.2 ⟨⟨a, ha⟩, Metric.mem_ball_self (half_pos (sub_pos.2 hδ_lt_qr₀))⟩)
  let W₁ : Finset X := sA.image Subtype.val
  have hW₁_sub_STB : (W₁ : Set X) ⊆ S (1 • T) '' B := by
    rw [one_nsmul]
    have hW₁_A : (W₁ : Set X) ⊆ A := fun y hy ↦ by
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨a, _, rfl⟩; exact a.2
    exact hW₁_A.trans ((hA.isInvariantSemigroup T).symm.subset.trans (image_mono hA_sub_B))
  have hBδ_cov_W₁ : Bδ ⊆ ⋃ w ∈ W₁, Metric.ball w (r₀ * q ^ 1) := fun y hy ↦ by
    rcases mem_iUnion₂.1 hy with ⟨x, hxA, hyx⟩
    rcases mem_iUnion₂.1 (hsA_cov hxA) with ⟨a, hasA, hxa⟩
    refine mem_iUnion₂.2 ⟨a.1, Finset.mem_image.2 ⟨a, hasA, rfl⟩, Metric.mem_ball.2 ?_⟩
    rw [pow_one]; linarith [Metric.mem_ball.1 hyx, Metric.mem_ball.1 hxa, dist_triangle y x a.1]
  have hW₁_ne : W₁.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA.nonempty
    rcases mem_iUnion₂.1 (hsA_cov ha₀) with ⟨a, hasA, _⟩
    exact ⟨a.1, Finset.mem_image.2 ⟨a, hasA, rfl⟩⟩
  let b₀ : ℝ := (W₁.card : ℝ) / H
  have hb₀_pos : 0 < b₀ := div_pos (Nat.cast_pos.2 (Finset.card_pos.2 hW₁_ne)) hH_pos
  have hiter_sub_B : ∀ m : ℕ, S (m • T) '' B ⊆ B := fun m ↦ by
    induction m with
    | zero => simp [hS.image_zero]
    | succ m ih =>
        rw [add_nsmul, one_nsmul, add_comm (m • T) T, hS.image_add]
        exact (image_mono ih).trans hB_inv
  have hcover_m : ∀ m : ℕ, ∃ W : Finset X,
      (W : Set X) ⊆ S ((m + 1) • T) '' B ∧
      S ((m + 1) • T) '' B ⊆ ⋃ w ∈ W, Metric.ball w (r₀ * q ^ (m + 1)) ∧
      (W.card : ℝ) ≤ (W₁.card : ℝ) * H ^ m := fun m ↦ by
    induction m with
    | zero =>
        exact ⟨W₁, hW₁_sub_STB, by rw [zero_add, one_nsmul]; exact
          (hB_inv.trans hB_sub_Bδ).trans hBδ_cov_W₁, by simp⟩
    | succ m ih =>
        obtain ⟨W, hW_sub, hW_cov, hW_card⟩ := ih
        let rm : ℝ := r₀ * q ^ (m + 1)
        have hrm_pos : 0 < rm := mul_pos hr₀_pos (pow_pos hq_mem.1 (m + 1))
        have hrm_le : rm ≤ r₀ :=
          mul_le_of_le_one_right hr₀_pos.le (pow_le_one₀ hq_mem.1.le hq_mem.2.le)
        have hY_ex : ∀ w : W, ∃ Y : Finset X,
            (Y : Set X) ⊆ S T '' (Metric.ball w.1 rm ∩ S ((m + 1) • T) '' B) ∧
            S T '' (Metric.ball w.1 rm ∩ S ((m + 1) • T) '' B) ⊆
              ⋃ u ∈ Y, Metric.ball u (q * rm) ∧
            (Y.card : ℝ) ≤ H := fun w ↦ by
          have hwB : w.1 ∈ B := hiter_sub_B (m + 1) (hW_sub w.2)
          obtain ⟨Fy, hFy_fd, hFy_eq, hFy_lt⟩ :=
            h.exists_submodule_finrank_eq_approxSubspaceDim (hB_sub_U₀ hwB)
          exact exists_finset_cover_image_ball_inter hlam.1 hσ.1 hrm_pos hrm_le
            (norm_fderiv_le_supFDerivNorm hnorm_bdd hwB)
            ⟨Fy, hFy_fd, hFy_eq.trans_le (le_supApproxSubspaceDim hdim_bdd hwB), hFy_lt⟩
            (htaylor w.1 hwB) (S ((m + 1) • T) '' B)
        choose Y hY_sub hY_cov hY_card using hY_ex
        let W' : Finset X := W.attach.biUnion Y
        have himg_eq : S ((m + 1 + 1) • T) '' B = S T '' (S ((m + 1) • T) '' B) := by
          rw [add_nsmul, one_nsmul, add_comm ((m + 1) • T) T, hS.image_add]
        refine ⟨W', fun u hu ↦ ?_, ?_, ?_⟩
        · rcases Finset.mem_biUnion.1 (Finset.mem_coe.1 hu) with ⟨w, _, huY⟩
          rw [himg_eq]; exact image_mono inter_subset_right (hY_sub w huY)
        · rw [himg_eq]
          rintro _ ⟨z, hz, rfl⟩
          rcases mem_iUnion₂.1 (hW_cov hz) with ⟨w, hwW, hzw⟩
          rcases mem_iUnion₂.1 (hY_cov ⟨w, hwW⟩ ⟨z, ⟨hzw, hz⟩, rfl⟩) with ⟨u, huY, hdist_u⟩
          refine mem_iUnion₂.2 ⟨u,
            Finset.mem_biUnion.2 ⟨⟨w, hwW⟩, Finset.mem_attach _ _, huY⟩, ?_⟩
          rwa [← show q * rm = r₀ * q ^ (m + 1 + 1) by dsimp [rm]; rw [pow_succ]; ring]
        · calc (W'.card : ℝ)
            _ ≤ ∑ w ∈ W.attach, ((Y w).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ W.attach, H := Finset.sum_le_sum fun w _ ↦ hY_card w
            _ = (W.card : ℝ) * H := by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
            _ ≤ ((W₁.card : ℝ) * H ^ m) * H := mul_le_mul_of_nonneg_right hW_card hH_pos.le
            _ = (W₁.card : ℝ) * H ^ (m + 1) := by rw [pow_succ, mul_assoc]
  have hcov : HasIteratedBallCover S T B 1 r₀ b₀ q H := by
    rw [hasIteratedBallCover_iff]
    refine ⟨hr₀_pos, hb₀_pos, hq_mem, h1H, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    obtain ⟨W, hW_sub, hW_cov, hW_card⟩ := hcover_m m
    have hbh_nn : 0 ≤ b₀ * H ^ (m + 1) := mul_nonneg hb₀_pos.le (pow_nonneg hH_pos.le _)
    refine (coe_internalOpenCoveringNumber_le_ofReal_iff hbh_nn).2 ⟨W, hW_sub, hW_cov, ?_⟩
    exact hW_card.trans_eq (by dsimp [b₀]; rw [pow_succ]; field_simp [hH_pos.ne'])
  exact ⟨r₀, b₀, δ, B, hr₀_pos, hb₀_pos, ⟨hδ_pos, hδ_lt_δ₀⟩, hB_sub_Bδ, hB_sub_U₀,
    fun hnt ↦ by
      have := hnt
      exact ssubset_biUnion_ball_of_lt (𝕜 := 𝕜) hA.nonempty hA.isCompact.isBounded hδ_pos
        hδ_lt_δ₀ hB_sub_Bδ,
    hA_sub_B, hB_ne, hB_bdd, hB_abs, hB_inv, hdim_bdd,
    exists_mem_eq_supApproxSubspaceDim hB_ne hdim_bdd, hnorm_bdd, hM_nn, hcov⟩

/-- **Existence and fractal-dimension bound for $T$-discrete exponential attractors of $C^1$
semigroups**: under `SatisfiesAssumptionC1 𝕜 S A T δ₀ lam` on an arbitrary normed space `X` over
`𝕜` (without assuming completeness of `X` or asymptotic closedness of `S`), for every
`σ ∈ (0, 1 - 4 * lam)` there exist `δ ∈ (0, δ₀)`, a nonempty bounded absorbing `S(T)`-positively
invariant set `B ⊆ ⋃ x ∈ A, Metric.ball x δ` (strictly contained in `⋃ x ∈ A, Metric.ball x δ₀`
whenever `X` is nontrivial), a countable subset `E₀ ⊆ B`, and a $T$-discrete exponential attractor
`M₀ = A ∪ E₀ = closure E₀ ⊆ B` whose upper box-counting dimension is bounded by
`rclikeRealDim 𝕜 n * Real.logb (1 / (σ + 4 * lam)) (1 + 8 * √n * M / σ)` (where `n` is the
attained maximum of `approxSubspaceDim` on `B` and `M = supFDerivNorm 𝕜 (S T) B`) and which
exponentially attracts all bounded sets at every rate
`ξ ∈ (0, -(Real.log (σ + 4 * lam)) / (T • 1))`. -/
theorem exists_isDiscreteExponentialAttractor_of_satisfiesAssumptionC1 {𝕜 : Type*} [RCLike 𝕜]
    {𝒯 X : Type*} [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯]
    [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ]
    [SMulPosMono 𝒯 ℝ] [SMulPosStrictMono 𝒯 ℝ] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {S : 𝒯 → X → X} {A : Set X} {T : 𝒯} {δ₀ lam : ℝ}
    (h : SatisfiesAssumptionC1 𝕜 S A T δ₀ lam) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) (1 - 4 * lam)) :
    ∃ (B M₀ E₀ : Set X) (δ : ℝ),
      δ ∈ Set.Ioo 0 δ₀ ∧ B ⊆ (⋃ x ∈ A, Metric.ball x δ) ∧ B ⊆ (⋃ x ∈ A, Metric.ball x δ₀) ∧
      (Nontrivial X → B ⊂ ⋃ x ∈ A, Metric.ball x δ₀) ∧
      A ⊆ B ∧ B.Nonempty ∧ IsBounded B ∧ IsAbsorbingSemigroup S B ∧ S T '' B ⊆ B ∧
      BddAbove ((fun y ↦ approxSubspaceDim (fderiv 𝕜 (S T) y) lam) '' B) ∧
      (∃ y₀ ∈ B,
        approxSubspaceDim (fderiv 𝕜 (S T) y₀) lam = supApproxSubspaceDim 𝕜 (S T) lam B) ∧
      BddAbove ((fun y ↦ ‖fderiv 𝕜 (S T) y‖) '' B) ∧ 0 ≤ supFDerivNorm 𝕜 (S T) B ∧
      IsDiscreteExponentialAttractor S T M₀ ∧
      E₀.Countable ∧ E₀ ⊆ B ∧ M₀ ⊆ B ∧ M₀ = A ∪ E₀ ∧ M₀ = closure E₀ ∧
      Metric.realUpperBoxDim M₀ ≤
        (rclikeRealDim 𝕜 (supApproxSubspaceDim 𝕜 (S T) lam B) : ℝ) *
          Real.logb (1 / (σ + 4 * lam))
            (1 + 8 * Real.sqrt (supApproxSubspaceDim 𝕜 (S T) lam B) *
              supFDerivNorm 𝕜 (S T) B / σ) ∧
      Metric.realUpperBoxDim A ≤
        (rclikeRealDim 𝕜 (supApproxSubspaceDim 𝕜 (S T) lam B) : ℝ) *
          Real.logb (1 / (σ + 4 * lam))
            (1 + 8 * Real.sqrt (supApproxSubspaceDim 𝕜 (S T) lam B) *
              supFDerivNorm 𝕜 (S T) B / σ) ∧
      ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (σ + 4 * lam)) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀ := by
  obtain ⟨r₀, b₀, δ, B, _, _, hδ_mem, hB_δ, hB_δ₀, hB_ssub, hA_B, hB_ne, hB_bdd, hB_abs,
    hB_inv, hdim_bdd, hdim_max, hnorm_bdd, hM_nn, hcov⟩ :=
    exists_hasIteratedBallCover_of_satisfiesAssumptionC1 h hσ
  obtain ⟨M₀, E₀, hM₀, hE₀_count, hE₀_sub, hM₀_sub, hM₀_union, hM₀_cl, hM₀_dim, hA_dim,
    hM₀_attr⟩ :=
    exists_isDiscreteExponentialAttractor_of_isGlobalAttractorSemigroup h.isTimeSemigroup
      h.isGlobalAttractorSemigroup h.pos_T hB_ne hB_bdd hB_abs hcov
  rw [Real.logb_pow] at hM₀_dim hA_dim
  exact ⟨B, M₀, E₀, δ, hδ_mem, hB_δ, hB_δ₀, hB_ssub, hA_B, hB_ne, hB_bdd, hB_abs, hB_inv,
    hdim_bdd, hdim_max, hnorm_bdd, hM_nn, hM₀, hE₀_count, hE₀_sub, hM₀_sub, hM₀_union, hM₀_cl,
    hM₀_dim, hA_dim, hM₀_attr⟩

end C1SemigroupTheorem

/-! ### Iterated `k • T` derivative upgrade from `lam₀ ∈ (0, 1)` -/

section IteratedContractionUpgrade

/-- If `U` is open, positively invariant under `S T`, and `S T` is `C^1` on `U` with derivative
decomposition `fderiv 𝕜 (S T) y = K_y + C_y` (`K_y` compact, `‖C_y‖ < lam₀` with `0 < lam₀`), then
for every `k ≥ 1`, `S (k • T)` maps `U` into `U`, is `C^1` on `U`, and its Fréchet derivative on
`U` splits into a compact operator plus a contraction of norm `< lam₀ ^ k`. -/
theorem contDiffOn_and_fderiv_decomp_nsmul_of_lt_one {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*}
    [AddCommMonoid 𝒯] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {S : 𝒯 → X → X}
    (hS : IsTimeSemigroup S) {T : 𝒯} {U : Set X} (hU_open : IsOpen U)
    (hinv : S T '' U ⊆ U) (hc1 : ContDiffOn 𝕜 1 (S T) U) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hdecomp : ∀ y ∈ U, ∃ K C : X →L[𝕜] X,
      fderiv 𝕜 (S T) y = K + C ∧ IsCompactOperator (K : X → X) ∧ ‖C‖ < lam₀)
    {k : ℕ} (hk : 0 < k) :
    S (k • T) '' U ⊆ U ∧ ContDiffOn 𝕜 1 (S (k • T)) U ∧
      ∀ y ∈ U, ∃ K' C' : X →L[𝕜] X,
        fderiv 𝕜 (S (k • T)) y = K' + C' ∧ IsCompactOperator (K' : X → X) ∧ ‖C'‖ < lam₀ ^ k := by
  have hdiff_T : DifferentiableOn 𝕜 (S T) U := hc1.differentiableOn_one
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  induction m with
  | zero =>
      rw [zero_add, one_nsmul, pow_one]
      exact ⟨hinv, hc1, hdecomp⟩
  | succ m ih =>
      obtain ⟨hinv_m, hc1_m, hdecomp_m⟩ := ih (Nat.succ_pos m)
      have hfun_eq : S ((m + 1 + 1) • T) = S T ∘ S ((m + 1) • T) := by
        funext x
        rw [add_nsmul, one_nsmul, add_comm ((m + 1) • T) T, hS.map_add, Function.comp_apply]
      have hmaps_m : MapsTo (S ((m + 1) • T)) U U := mapsTo_iff_image_subset.2 hinv_m
      have hinv_next : S ((m + 1 + 1) • T) '' U ⊆ U := by
        rw [hfun_eq, image_comp]
        exact (image_mono hinv_m).trans hinv
      have hc1_next : ContDiffOn 𝕜 1 (S ((m + 1 + 1) • T)) U := by
        rw [hfun_eq]
        exact hc1.comp hc1_m hmaps_m
      refine ⟨hinv_next, hc1_next, fun y hy ↦ ?_⟩
      have hdiff_m : DifferentiableOn 𝕜 (S ((m + 1) • T)) U := hc1_m.differentiableOn_one
      have hzU : S ((m + 1) • T) y ∈ U := hmaps_m hy
      have hchain : fderiv 𝕜 (S ((m + 1 + 1) • T)) y =
          (fderiv 𝕜 (S T) (S ((m + 1) • T) y)).comp (fderiv 𝕜 (S ((m + 1) • T)) y) := by
        rw [hfun_eq]
        exact fderiv_comp y ((hdiff_T _ hzU).differentiableAt (hU_open.mem_nhds hzU))
          ((hdiff_m y hy).differentiableAt (hU_open.mem_nhds hy))
      obtain ⟨K₁, C₁, h1, hK₁, hC₁⟩ := hdecomp _ hzU
      obtain ⟨K₂, C₂, h2, hK₂, hC₂⟩ := hdecomp_m y hy
      let K' : X →L[𝕜] X := K₁.comp (K₂ + C₂) + C₁.comp K₂
      let C' : X →L[𝕜] X := C₁.comp C₂
      have hK'_comp : IsCompactOperator (K' : X → X) :=
        (hK₁.comp_clm (K₂ + C₂)).add (hK₂.clm_comp C₁)
      have hC'_lt : ‖C'‖ < lam₀ ^ (m + 1 + 1) := by
        have hcomp_le : ‖C'‖ ≤ ‖C₁‖ * ‖C₂‖ := ContinuousLinearMap.opNorm_comp_le C₁ C₂
        rcases eq_or_lt_of_le (norm_nonneg C₁) with hC₁0 | hC₁_pos
        · refine hcomp_le.trans_lt ?_
          rw [← hC₁0, zero_mul]
          exact pow_pos hlam₀ _
        · calc ‖C'‖ ≤ ‖C₁‖ * ‖C₂‖ := hcomp_le
            _ < ‖C₁‖ * lam₀ ^ (m + 1) := mul_lt_mul_of_pos_left hC₂ hC₁_pos
            _ < lam₀ * lam₀ ^ (m + 1) := mul_lt_mul_of_pos_right hC₁ (pow_pos hlam₀ _)
            _ = lam₀ ^ (m + 1 + 1) := (pow_succ' lam₀ (m + 1)).symm
      refine ⟨K', C', ?_, hK'_comp, hC'_lt⟩
      rw [hchain, h1, h2]
      ext v
      simp only [K', C', add_apply, ContinuousLinearMap.comp_apply, map_add]
      abel

/-- **Upgrade from `lam₀ ∈ (0, 1)` to `SatisfiesAssumptionC1` at `k₀ • T`**: when
`S T '' (⋃ x ∈ A, Metric.ball x δ₀) ⊆ ⋃ x ∈ A, Metric.ball x δ₀` and the contraction parts on
`⋃ x ∈ A, Metric.ball x δ₀` satisfy `‖C_y‖ < lam₀` with `lam₀ > 0`, any positive iterate `k₀ > 0`
satisfying `lam₀ ^ k₀ < 1 / 4` satisfies `SatisfiesAssumptionC1 𝕜 S A (k₀ • T) δ₀ (lam₀ ^ k₀)`. -/
theorem satisfiesAssumptionC1_nsmul_of_lt_one {𝕜 : Type*} [RCLike 𝕜] {𝒯 X : Type*}
    [AddCommMonoid 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯] [CanonicallyOrderedAdd 𝒯]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {S : 𝒯 → X → X} (hS : IsTimeSemigroup S)
    {A : Set X} (hA : IsGlobalAttractorSemigroup S A) {T : 𝒯} (hT : 0 < T) {δ₀ lam₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hlam₀ : 0 < lam₀)
    (hinv : S T '' (⋃ x ∈ A, Metric.ball x δ₀) ⊆ ⋃ x ∈ A, Metric.ball x δ₀)
    (hc1 : ContDiffOn 𝕜 1 (S T) (⋃ x ∈ A, Metric.ball x δ₀))
    (hdecomp : ∀ y ∈ ⋃ x ∈ A, Metric.ball x δ₀, ∃ K C : X →L[𝕜] X,
      fderiv 𝕜 (S T) y = K + C ∧ IsCompactOperator (K : X → X) ∧ ‖C‖ < lam₀)
    {k₀ : ℕ} (hk₀ : 0 < k₀) (hpow : lam₀ ^ k₀ < 1 / 4) :
    SatisfiesAssumptionC1 𝕜 S A (k₀ • T) δ₀ (lam₀ ^ k₀) := by
  have hk₀T : 0 < k₀ • T := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
    rw [succ_nsmul']
    exact add_pos_of_pos_of_nonneg hT (zero_le : 0 ≤ m • T)
  have hU₀_open : IsOpen (⋃ x ∈ A, Metric.ball x δ₀) :=
    isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  obtain ⟨_, hc1_k, hdecomp_k⟩ :=
    contDiffOn_and_fderiv_decomp_nsmul_of_lt_one hS hU₀_open hinv hc1 hlam₀ hdecomp hk₀
  exact ⟨hS, hA, hk₀T, hδ₀, ⟨pow_pos hlam₀ k₀, hpow⟩, hc1_k, hdecomp_k⟩

/-- **Existence of a `(k₀ • T)`-discrete exponential attractor under the weaker `lam₀ ∈ (0, 1)`
derivative decomposition**: if `S T` maps `⋃ x ∈ A, Metric.ball x δ₀` into itself and its Fréchet
derivatives decompose as compact plus contraction of norm `< lam₀ < 1`, there exists `k₀ > 0` with
`lam₀ ^ k₀ < 1 / 4` such that `SatisfiesAssumptionC1 𝕜 S A (k₀ • T) δ₀ (lam₀ ^ k₀)` holds and
`S` admits a `(k₀ • T)`-discrete exponential attractor `M₀ = A ∪ E₀ = closure E₀`. -/
theorem exists_isDiscreteExponentialAttractor_nsmul_of_c1_lt_one {𝕜 : Type*} [RCLike 𝕜]
    {𝒯 X : Type*} [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯]
    [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ]
    [SMulPosMono 𝒯 ℝ] [SMulPosStrictMono 𝒯 ℝ] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {S : 𝒯 → X → X} (hS : IsTimeSemigroup S) {A : Set X} (hA : IsGlobalAttractorSemigroup S A)
    {T : 𝒯} (hT : 0 < T) {δ₀ lam₀ : ℝ} (hδ₀ : 0 < δ₀) (hlam₀ : lam₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hinv : S T '' (⋃ x ∈ A, Metric.ball x δ₀) ⊆ ⋃ x ∈ A, Metric.ball x δ₀)
    (hc1 : ContDiffOn 𝕜 1 (S T) (⋃ x ∈ A, Metric.ball x δ₀))
    (hdecomp : ∀ y ∈ ⋃ x ∈ A, Metric.ball x δ₀, ∃ K C : X →L[𝕜] X,
      fderiv 𝕜 (S T) y = K + C ∧ IsCompactOperator (K : X → X) ∧ ‖C‖ < lam₀) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ lam₀ ^ k₀ < 1 / 4 ∧
      SatisfiesAssumptionC1 𝕜 S A (k₀ • T) δ₀ (lam₀ ^ k₀) ∧
      ∃ M₀ E₀ : Set X,
        IsDiscreteExponentialAttractor S (k₀ • T) M₀ ∧
        E₀.Countable ∧ M₀ ⊆ (⋃ x ∈ A, Metric.ball x δ₀) ∧
        M₀ = A ∪ E₀ ∧ M₀ = closure E₀ := by
  have htend : Tendsto (fun k : ℕ ↦ lam₀ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hlam₀.1.le hlam₀.2
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1
    (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let k₀ : ℕ := max 1 K₁
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpow : lam₀ ^ k₀ < 1 / 4 := hK₁ k₀ (le_max_right _ _)
  have hc1_k₀ : SatisfiesAssumptionC1 𝕜 S A (k₀ • T) δ₀ (lam₀ ^ k₀) :=
    satisfiesAssumptionC1_nsmul_of_lt_one hS hA hT hδ₀ hlam₀.1 hinv hc1 hdecomp hk₀_pos hpow
  let σ : ℝ := (1 - 4 * lam₀ ^ k₀) / 2
  have hσ : σ ∈ Set.Ioo (0 : ℝ) (1 - 4 * lam₀ ^ k₀) := ⟨by dsimp [σ]; linarith,
    by dsimp [σ]; linarith⟩
  obtain ⟨B, M₀, E₀, _, _, _, hB_U₀, _, _, _, _, _, _, _, _, _, _, hM₀, hE₀_count, _, hM₀_B,
    hM₀_union, hM₀_cl, _⟩ :=
    exists_isDiscreteExponentialAttractor_of_satisfiesAssumptionC1 hc1_k₀ hσ
  exact ⟨k₀, hk₀_pos, hpow, hc1_k₀, M₀, E₀, hM₀, hE₀_count, hM₀_B.trans hB_U₀, hM₀_union, hM₀_cl⟩

end IteratedContractionUpgrade

/-! ### Domain-authentic `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Positive witness: on any real normed space `X`, the exponential contraction semigroup
`expContractionFlow 2` restricted to `ℝ≥0` has global attractor `{0}` and satisfies
`SatisfiesAssumptionC1` at `T = 1`, `δ₀ = 1`, `lam = 1 / 5` (since `e^{-2} < 1 / 5 < 1 / 4`). -/
theorem satisfiesAssumptionC1_nnreal_expContractionFlow_two {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SatisfiesAssumptionC1 ℝ (fun t : ℝ≥0 ↦ expContractionFlow (E := X) 2 t) ({0} : Set X) 1 1
      (1 / 5) := by
  have hS : IsTimeSemigroup (fun t : ℝ≥0 ↦ expContractionFlow (E := X) 2 t) :=
    isTimeSemigroup_nnreal_expContractionFlow 2
  have hA : IsGlobalAttractorSemigroup (fun t : ℝ≥0 ↦ expContractionFlow (E := X) 2 t)
      ({0} : Set X) :=
    isGlobalAttractorSemigroup_nnreal_iff_isCompactGlobalAttractor.2
      (isCompactGlobalAttractor_singleton_zero_expContractionFlow two_pos)
  let L : X →L[ℝ] X := Real.exp (-2) • ContinuousLinearMap.id ℝ X
  have hfun : expContractionFlow (E := X) 2 ((1 : ℝ≥0) : ℝ) = (L : X → X) := by
    funext x
    simp [L, expContractionFlow_apply]
  have hexp_lt : Real.exp (-2) < 1 / 5 := by
    have h12 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hpow : (81 / 16 : ℝ) ≤ Real.exp 2 := by
      calc (81 / 16 : ℝ) = (3 / 2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp (1 / 2)) ^ 4 := pow_le_pow_left₀ (by norm_num) h12 4
        _ = Real.exp 2 := by
            rw [← Real.exp_nat_mul]
            norm_num
    have h5 : (5 : ℝ) < Real.exp 2 := lt_of_lt_of_le (by norm_num) hpow
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) h5
  have hL_norm : ‖L‖ < 1 / 5 := by
    calc ‖L‖ ≤ ‖Real.exp (-2)‖ * ‖ContinuousLinearMap.id ℝ X‖ := norm_smul_le _ _
      _ = Real.exp (-2) * ‖ContinuousLinearMap.id ℝ X‖ := by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ Real.exp (-2) * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_pos _).le
      _ < 1 / 5 := by linarith
  refine ⟨hS, hA, zero_lt_one, zero_lt_one, ⟨by norm_num, by norm_num⟩, ?_, fun y _ ↦ ?_⟩
  · dsimp only
    rw [hfun]
    exact L.contDiff.contDiffOn
  · refine ⟨0, L, ?_, isCompactOperator_zero, hL_norm⟩
    dsimp only
    rw [hfun, L.fderiv, zero_add]

/-- Non-vacuity witness on any nontrivial real normed space `X`: there exists a non-stationary,
non-zero semigroup `S : ℝ≥0 → X → X` satisfying `SatisfiesAssumptionC1`. -/
theorem exists_satisfiesAssumptionC1_nnreal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] :
    ∃ (S : ℝ≥0 → X → X) (A : Set X),
      SatisfiesAssumptionC1 ℝ S A 1 1 (1 / 5) ∧ ∃ v : X, S 1 v ≠ v ∧ S 1 v ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  refine ⟨fun t ↦ expContractionFlow 2 t, {0},
    satisfiesAssumptionC1_nnreal_expContractionFlow_two, v, ?_, ?_⟩
  · intro heq
    have h1 : (Real.exp (-2) - 1) • v = 0 := by
      rw [sub_smul, one_smul]
      have h2 : Real.exp (-2) • v = v := by simpa [expContractionFlow_apply] using heq
      rw [h2, sub_self]
    exact hv ((smul_eq_zero.1 h1).resolve_left
      (sub_ne_zero.2 (Real.exp_lt_one_iff.2 (by norm_num)).ne))
  · intro h0
    have h2 : Real.exp (-2) • v = 0 := by simpa [expContractionFlow_apply] using h0
    exact hv ((smul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne')

/-- The Banach space `ℓ^∞(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) ⊤`) is infinite-dimensional over `ℝ`. -/
private lemma not_finiteDimensional_lp_top :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) := by
  intro hfd
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ n (1 : ℝ)) := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    have hval := congr_fun (congr_arg Subtype.val hc) j
    rw [lp.coeFn_sum, lp.coeFn_zero, Pi.zero_apply, Finset.sum_apply] at hval
    simpa [lp.coeFn_smul, lp.single_apply, Pi.single_apply, hj] using hval
  exact Infinite.not_finite hli.finite

/-- On an infinite-dimensional real normed space `E`, `c • id` with `1 / 2 ≤ |c|` admits no
compact-plus-contraction decomposition `K + C` with `‖C‖ < 1 / 4`. -/
private lemma not_exists_compact_add_lt_quarter_smul_id {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hinf : ¬ FiniteDimensional ℝ E) {c : ℝ} (hc : 1 / 2 ≤ |c|) :
    ¬ ∃ K C : E →L[ℝ] E,
      c • ContinuousLinearMap.id ℝ E = K + C ∧ IsCompactOperator (K : E → E) ∧ ‖C‖ < 1 / 4 := by
  rintro ⟨K, C, hdecomp, hK, hC⟩
  have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hc; linarith
  let K' : E →L[ℝ] E := c⁻¹ • K
  let C' : E →L[ℝ] E := c⁻¹ • C
  have hid : ContinuousLinearMap.id ℝ E = K' + C' := by
    dsimp [K', C']
    rw [← smul_add, ← hdecomp, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have hK' : IsCompactOperator (K' : E → E) := hK.smul c⁻¹
  have hC' : ‖C'‖ < 1 / 2 := by
    have hinv_le : |c|⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hc
      norm_num at this
      exact this
    calc ‖C'‖ ≤ ‖c⁻¹‖ * ‖C‖ := norm_smul_le _ _
      _ = |c|⁻¹ * ‖C‖ := by rw [Real.norm_eq_abs, abs_inv]
      _ ≤ 2 * ‖C‖ := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg C)
      _ < 2 * (1 / 4) := by linarith
      _ = 1 / 2 := by norm_num
  obtain ⟨F, hF_fd, hF_lt⟩ :=
    exists_finiteDimensional_unitBallApproxDefect_lt_of_isCompactOperator hK' hC'
  rw [← hid] at hF_lt
  have hF_top : F = ⊤ := by
    by_contra hF_ne
    rw [unitBallApproxDefect_id_eq_one_of_ne_top F.isClosed_of_finiteDimensional hF_ne]
      at hF_lt
    norm_num at hF_lt
  have : FiniteDimensional ℝ ↥(⊤ : Submodule ℝ E) := hF_top ▸ hF_fd
  exact hinf (Module.Finite.equiv Submodule.topEquiv)

/-- Negative witness on `ℓ^∞(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) ⊤`): the identity semigroup does not
satisfy `SatisfiesAssumptionC1` for any global-attractor candidate `A`, time step `T`, radius
`δ₀`, and contraction parameter `lam`. -/
theorem not_satisfiesAssumptionC1_id_lp_top (A : Set (lp (fun _ : ℕ ↦ ℝ) ⊤)) (T : ℝ≥0)
    (δ₀ lam : ℝ) :
    ¬ SatisfiesAssumptionC1 ℝ (fun _ : ℝ≥0 ↦ (id : lp (fun _ : ℕ ↦ ℝ) ⊤ → lp (fun _ : ℕ ↦ ℝ) ⊤))
      A T δ₀ lam := by
  intro h
  obtain ⟨a₀, ha₀⟩ := h.isGlobalAttractorSemigroup.nonempty
  have ha₀_mem : a₀ ∈ ⋃ x ∈ A, Metric.ball x δ₀ :=
    mem_iUnion₂.2 ⟨a₀, ha₀, Metric.mem_ball_self h.pos_radius⟩
  obtain ⟨K, C, hdecomp, hK, hC⟩ := h.exists_fderiv_decomp ha₀_mem
  refine not_exists_compact_add_lt_quarter_smul_id not_finiteDimensional_lp_top
    (c := 1) (by norm_num) ⟨K, C, ?_, hK, hC.trans h.lam_mem_Ioo.2⟩
  simpa [one_smul] using hdecomp

/-- Threshold-sharpness witness on `ℓ^∞(ℕ, ℝ)`: even though `expContractionFlow (1 / 2)` restricted
to `ℝ≥0` is a smooth contracting semigroup with global attractor `{0}`, at time step `T = 1`
(`e^{-1/2} ≥ 1 / 2`) it fails `SatisfiesAssumptionC1` because its derivative lacks a compact-plus-
`< 1 / 4` decomposition. -/
theorem not_satisfiesAssumptionC1_expContractionFlow_half_lp_top (δ₀ lam : ℝ) :
    ¬ SatisfiesAssumptionC1 ℝ
      (fun t : ℝ≥0 ↦ expContractionFlow (E := lp (fun _ : ℕ ↦ ℝ) ⊤) (1 / 2) t)
      ({0} : Set (lp (fun _ : ℕ ↦ ℝ) ⊤)) 1 δ₀ lam := by
  intro h
  have h0_mem : (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) ∈
      ⋃ x ∈ ({0} : Set (lp (fun _ : ℕ ↦ ℝ) ⊤)), Metric.ball x δ₀ :=
    mem_iUnion₂.2 ⟨0, rfl, Metric.mem_ball_self h.pos_radius⟩
  obtain ⟨K, C, hdecomp, hK, hC⟩ := h.exists_fderiv_decomp h0_mem
  let L : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    Real.exp (-(1 / 2)) • ContinuousLinearMap.id ℝ _
  have hfun : expContractionFlow (E := lp (fun _ : ℕ ↦ ℝ) ⊤) (1 / 2) ((1 : ℝ≥0) : ℝ) =
      (L : _ → _) := by
    funext x
    simp [L, expContractionFlow_apply]
  have hfderiv : fderiv ℝ (expContractionFlow (E := lp (fun _ : ℕ ↦ ℝ) ⊤) (1 / 2) (1 : ℝ≥0)) 0 =
      Real.exp (-(1 / 2)) • ContinuousLinearMap.id ℝ _ := by
    rw [hfun, L.fderiv]
  have hexp_ge : 1 / 2 ≤ |Real.exp (-(1 / 2))| := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_neg, one_div]
    have hle2 : Real.exp (1 / 2) ≤ 2 := by
      have h2 := Real.add_one_le_exp (-1 / 2 : ℝ)
      have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith
      nlinarith [Real.exp_pos (1 / 2)]
    simpa only [one_div] using inv_anti₀ (Real.exp_pos (1 / 2)) hle2
  exact not_exists_compact_add_lt_quarter_smul_id not_finiteDimensional_lp_top hexp_ge
    ⟨K, C, hfderiv ▸ hdecomp, hK, hC.trans h.lam_mem_Ioo.2⟩

end Witnesses

end Papers.arxiv_2506_10388
