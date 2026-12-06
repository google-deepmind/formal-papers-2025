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

public import PaperLib.Dynamics.Semigroup.ExponentialAttractor
public import Papers.arxiv_2506_10388.OpenBallCovering

import PaperLib.Dynamics.Semigroup.GlobalAttractor

/-!
# Global Attractors and Exponential Attractor Definitions for General-Time Semigroups

This module develops the foundational Section 2 and Section 10 dynamical-semigroup framework of
R. Czaja and S. Sonner, *A panoramic view of
exponential attractors* (arXiv:2506.10388), uniformly over general additive time monoids `𝒯`
covering both continuous time `ℝ≥0` and discrete time `ℕ`:
1. Semigroup axioms (`Papers.arxiv_2506_10388.IsTimeSemigroup`), positive and strict invariance
   (`Papers.arxiv_2506_10388.IsPositivelyInvariant`,
   `Papers.arxiv_2506_10388.IsInvariantSemigroup`), absorbing sets
   (`Papers.arxiv_2506_10388.IsAbsorbingSemigroup`), attraction of bounded sets
   (`Papers.arxiv_2506_10388.AttractsBoundedSets`), and global attractors
   (`Papers.arxiv_2506_10388.IsGlobalAttractorSemigroup`) with minimality and uniqueness.
2. Asymptotic closedness (`Papers.arxiv_2506_10388.IsAsymptoticallyClosed`), sequential
   graph-closedness (`Papers.arxiv_2506_10388.IsSeqClosedMapOn`), tail-closure `ω`-limit
   characterization, asymptotic compactness
   (`Papers.arxiv_2506_10388.IsAsymptoticallyCompactSemigroup`), and the four-way global attractor
   existence equivalence (`Papers.arxiv_2506_10388.tfae_exists_isGlobalAttractorSemigroup`).
3. Exponential attraction at rate `ξ` (`Papers.arxiv_2506_10388.ExponentiallyAttractsAt`),
   exponential attractors (`Papers.arxiv_2506_10388.IsExponentialAttractorSemigroup`), and
   $T$-discrete exponential attractors (`Papers.arxiv_2506_10388.IsDiscreteExponentialAttractor`),
   together with their bridges to `Dynamics.Semigroup.IsCompactGlobalAttractor` and
   `Dynamics.Semigroup.IsExponentialAttractor` on `ℝ≥0`.

## Main declarations

* `Papers.arxiv_2506_10388.IsTimeSemigroup`, `Papers.arxiv_2506_10388.IsPositivelyInvariant`,
  `Papers.arxiv_2506_10388.IsInvariantSemigroup`,
  `Papers.arxiv_2506_10388.IsAbsorbingSemigroup`, `Papers.arxiv_2506_10388.AttractsBoundedSets`,
  `Papers.arxiv_2506_10388.IsGlobalAttractorSemigroup`: general-time dynamical semigroup
  definitions, absorbing-neighborhood construction, minimality, and uniqueness.
* `Papers.arxiv_2506_10388.IsAsymptoticallyClosed`, `Papers.arxiv_2506_10388.IsSeqClosedMapOn`,
  `omegaLimit_atTop_eq_iInter_closure_iUnion`, `IsAsymptoticallyCompactSemigroup`,
  `isGlobalAttractorSemigroup_omegaLimit_of_isAbsorbingSemigroup`,
  `isGlobalAttractorSemigroup_omegaLimit_of_isCompact_attractsBoundedSets`,
  `tfae_exists_isGlobalAttractorSemigroup`: Theorem 2.3 and Section 10 asymptotic-compactness
  equivalence for global attractors.
* `ExponentiallyAttractsAt`, `IsExponentialAttractorSemigroup`, `IsDiscreteExponentialAttractor`,
  `IsDiscreteExponentialAttractor.exists_isGlobalAttractorSemigroup_subset`: Definition 2.5
  predicates, time-step rescaling, and global-attractor containment.

## Source correspondence

* `Czaja-Sonner.tex`, Section 2 (`\label{sec:EXPO}`, Definitions
  2.1–2.2, Theorem 2.3 `\label{thm:existglobal}`, Remark 2.4, Definition 2.5 `\label{defn:EXPAT}`,
  lines 224–336) and Section 10 (`\label{sec:FC}`, lines 1795–1798).

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology Bornology Dynamics.Semigroup
open scoped NNReal ENNReal

namespace Papers.arxiv_2506_10388

/-! ### Semigroups over general additive time monoids -/

section TimeSemigroup

/-- A family `S : 𝒯 → V → V` indexed by an additive monoid with zero `𝒯` is a dynamical semigroup
if `S 0 = id` and `S t (S s x) = S (t + s) x` for all `t, s : 𝒯` and `x : V`. -/
def IsTimeSemigroup {𝒯 V : Type*} [AddZeroClass 𝒯] (S : 𝒯 → V → V) : Prop :=
  (∀ x : V, S 0 x = x) ∧ ∀ t s : 𝒯, ∀ x : V, S t (S s x) = S (t + s) x

lemma isTimeSemigroup_def {𝒯 V : Type*} [AddZeroClass 𝒯] :
    IsTimeSemigroup (𝒯 := 𝒯) (V := V) =
      fun S ↦ (∀ x : V, S 0 x = x) ∧ ∀ t s : 𝒯, ∀ x : V, S t (S s x) = S (t + s) x := rfl

@[simp, grind =]
lemma isTimeSemigroup_iff {𝒯 V : Type*} [AddZeroClass 𝒯] {S : 𝒯 → V → V} :
    IsTimeSemigroup S ↔
      (∀ x : V, S 0 x = x) ∧ ∀ t s : 𝒯, ∀ x : V, S t (S s x) = S (t + s) x := Iff.rfl

lemma IsTimeSemigroup.map_zero {𝒯 V : Type*} [AddZeroClass 𝒯] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) (x : V) : S 0 x = x := hS.1 x

lemma IsTimeSemigroup.map_add {𝒯 V : Type*} [AddZeroClass 𝒯] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) (t s : 𝒯) (x : V) : S (t + s) x = S t (S s x) := (hS.2 t s x).symm

lemma IsTimeSemigroup.image_zero {𝒯 V : Type*} [AddZeroClass 𝒯] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) (G : Set V) : S 0 '' G = G := by
  ext y; simp [hS.map_zero]

lemma IsTimeSemigroup.image_add {𝒯 V : Type*} [AddZeroClass 𝒯] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) (t s : 𝒯) (G : Set V) :
    S (t + s) '' G = S t '' (S s '' G) := by
  ext y; simp only [mem_image]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨S s x, ⟨x, hx, rfl⟩, (hS.map_add t s x).symm.trans hy⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, (hS.map_add t s x).trans hy⟩⟩

lemma IsTimeSemigroup.nsmul_apply {𝒯 V : Type*} [AddMonoid 𝒯] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) (k : ℕ) (T : 𝒯) (x : V) : S (k • T) x = (S T)^[k] x := by
  induction k generalizing x with
  | zero => simp [hS.map_zero]
  | succ k ih =>
      rw [add_nsmul, one_nsmul, hS.map_add, Function.iterate_succ_apply, ih (S T x)]

lemma IsTimeSemigroup.image_nsmul {𝒯 V : Type*} [AddMonoid 𝒯] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) (k : ℕ) (T : 𝒯) (G : Set V) :
    S (k • T) '' G = (S T)^[k] '' G := by
  ext y; simp [hS.nsmul_apply]

/-- Iterates `fun n : ℕ ↦ f^[n]` of any self-map `f : V → V` form a discrete-time semigroup. -/
lemma isTimeSemigroup_iterate {V : Type*} (f : V → V) :
    IsTimeSemigroup (fun n : ℕ ↦ f^[n]) :=
  ⟨fun _ ↦ rfl, fun t s x ↦ (Function.iterate_add_apply f t s x).symm⟩

/-- Restricting a continuous dynamical semigroup `S : ℝ → V → V` to `ℝ≥0` produces an
`IsTimeSemigroup`. -/
lemma IsContinuousSemigroup.isTimeSemigroup_nnreal {V : Type*} [TopologicalSpace V]
    {S : ℝ → V → V} (hS : IsContinuousSemigroup S) :
    IsTimeSemigroup (fun t : ℝ≥0 ↦ S t) :=
  ⟨hS.map_zero, fun t s x ↦ (hS.map_add t.coe_nonneg s.coe_nonneg x).symm⟩

/-- Restriction of `Dynamics.Semigroup.expContractionFlow` to `ℝ≥0` is a dynamical semigroup. -/
lemma isTimeSemigroup_nnreal_expContractionFlow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (γ : ℝ) :
    IsTimeSemigroup (fun t : ℝ≥0 ↦ expContractionFlow (E := E) γ t) :=
  IsContinuousSemigroup.isTimeSemigroup_nnreal (isContinuousSemigroup_expContractionFlow γ)

/-- Positive invariance $S(t)B \subseteq B$ for all $t \in \mathcal{T}$. -/
def IsPositivelyInvariant {𝒯 V : Type*} (S : 𝒯 → V → V) (B : Set V) : Prop :=
  ∀ t : 𝒯, S t '' B ⊆ B

lemma isPositivelyInvariant_def {𝒯 V : Type*} :
    IsPositivelyInvariant (𝒯 := 𝒯) (V := V) = fun S B ↦ ∀ t : 𝒯, S t '' B ⊆ B := rfl

@[simp, grind =]
lemma isPositivelyInvariant_iff {𝒯 V : Type*} {S : 𝒯 → V → V} {B : Set V} :
    IsPositivelyInvariant S B ↔ ∀ t : 𝒯, S t '' B ⊆ B := Iff.rfl

lemma IsPositivelyInvariant.mem_of_mem {𝒯 V : Type*} {S : 𝒯 → V → V} {B : Set V}
    (hB : IsPositivelyInvariant S B) (t : 𝒯) {x : V} (hx : x ∈ B) : S t x ∈ B :=
  hB t ⟨x, hx, rfl⟩

/-- Strict invariance $S(t)A = A$ for all $t \in \mathcal{T}$. -/
def IsInvariantSemigroup {𝒯 V : Type*} (S : 𝒯 → V → V) (A : Set V) : Prop :=
  ∀ t : 𝒯, S t '' A = A

lemma isInvariantSemigroup_def {𝒯 V : Type*} :
    IsInvariantSemigroup (𝒯 := 𝒯) (V := V) = fun S A ↦ ∀ t : 𝒯, S t '' A = A := rfl

@[simp, grind =]
lemma isInvariantSemigroup_iff {𝒯 V : Type*} {S : 𝒯 → V → V} {A : Set V} :
    IsInvariantSemigroup S A ↔ ∀ t : 𝒯, S t '' A = A := Iff.rfl

lemma IsInvariantSemigroup.isPositivelyInvariant {𝒯 V : Type*} {S : 𝒯 → V → V} {A : Set V}
    (hA : IsInvariantSemigroup S A) : IsPositivelyInvariant S A :=
  fun t ↦ (hA t).subset

end TimeSemigroup

/-! ### Absorbing sets, attraction of bounded sets, and global attractors -/

section GlobalAttractorGeneral

/-- A subset `B ⊆ V` is an absorbing set for `S : 𝒯 → V → V` if every bounded subset `G ⊆ V` enters
`B` eventually along `𝒯`. -/
def IsAbsorbingSemigroup {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V]
    (S : 𝒯 → V → V) (B : Set V) : Prop :=
  ∀ G : Set V, IsBounded G → ∃ t_G : 𝒯, ∀ ⦃t : 𝒯⦄, t_G ≤ t → S t '' G ⊆ B

lemma isAbsorbingSemigroup_def {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V] :
    IsAbsorbingSemigroup (𝒯 := 𝒯) (V := V) =
      fun S B ↦ ∀ G : Set V, IsBounded G → ∃ t_G : 𝒯, ∀ ⦃t : 𝒯⦄, t_G ≤ t → S t '' G ⊆ B := rfl

@[simp, grind =]
lemma isAbsorbingSemigroup_iff {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {B : Set V} :
    IsAbsorbingSemigroup S B ↔
      ∀ G : Set V, IsBounded G → ∃ t_G : 𝒯, ∀ ⦃t : 𝒯⦄, t_G ≤ t → S t '' G ⊆ B := Iff.rfl

/-- A subset `K ⊆ V` attracts all bounded subsets of `V` under `S : 𝒯 → V → V` if
`Metric.hausdorffESemidist (S t '' G) K → 0` along `Filter.atTop` for every bounded `G ⊆ V`. -/
def AttractsBoundedSets {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V]
    (S : 𝒯 → V → V) (K : Set V) : Prop :=
  ∀ G : Set V, IsBounded G →
    Tendsto (fun t : 𝒯 ↦ Metric.hausdorffESemidist (S t '' G) K) atTop (𝓝 0)

lemma attractsBoundedSets_def {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V] :
    AttractsBoundedSets (𝒯 := 𝒯) (V := V) = fun S K ↦ ∀ G : Set V, IsBounded G →
      Tendsto (fun t : 𝒯 ↦ Metric.hausdorffESemidist (S t '' G) K) atTop (𝓝 0) := rfl

@[simp, grind =]
lemma attractsBoundedSets_iff {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {K : Set V} :
    AttractsBoundedSets S K ↔ ∀ G : Set V, IsBounded G →
      Tendsto (fun t : 𝒯 ↦ Metric.hausdorffESemidist (S t '' G) K) atTop (𝓝 0) := Iff.rfl

lemma AttractsBoundedSets.mono_right {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {K₁ K₂ : Set V} (h : AttractsBoundedSets S K₁) (hsub : K₁ ⊆ K₂) :
    AttractsBoundedSets S K₂ :=
  fun G hG ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h G hG)
    (fun _ ↦ zero_le) (fun _ ↦ Metric.hausdorffESemidist_anti_right hsub)

/-- Guarded real `Metric.hausdorffSemidist` characterization of `AttractsBoundedSets` when `K` is
nonempty and bounded. -/
theorem attractsBoundedSets_iff_hausdorffSemidist {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {K : Set V} (hK_ne : K.Nonempty) (hK_bdd : IsBounded K) :
    AttractsBoundedSets S K ↔ ∀ G : Set V, IsBounded G →
      (∀ᶠ t in atTop, IsBounded (S t '' G)) ∧
        Tendsto (fun t : 𝒯 ↦ Metric.hausdorffSemidist (S t '' G) K) atTop (𝓝 0) := by
  refine forall₂_congr fun G _ ↦ ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hbdd, htend⟩ ↦ ?_⟩
  · have hev := (ENNReal.tendsto_nhds_zero.mp h) (ENNReal.ofReal 1) (by simp)
    filter_upwards [hev] with t ht
    exact isBounded_of_hausdorffESemidist_le_ofReal hK_bdd hK_ne ht
  · have h_toReal : Tendsto (fun t : 𝒯 ↦ (Metric.hausdorffESemidist (S t '' G) K).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    exact h_toReal.congr fun t ↦ Metric.toReal_hausdorffESemidist (S t '' G) K
  · have heq : (fun t : 𝒯 ↦ ENNReal.ofReal (Metric.hausdorffSemidist (S t '' G) K)) =ᶠ[atTop]
        fun t ↦ Metric.hausdorffESemidist (S t '' G) K := by
      filter_upwards [hbdd] with t ht using Metric.ofReal_hausdorffSemidist ht hK_ne
    have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
    exact (h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp htend).congr' heq

/-- Any open `r`-neighborhood (`r > 0`) of a nonempty bounded set `K` attracting bounded sets is a
nonempty bounded absorbing set. -/
lemma isAbsorbingSemigroup_biUnion_ball_of_attractsBoundedSets {𝒯 V : Type*} [Preorder 𝒯]
    [IsDirectedOrder 𝒯] [Nonempty 𝒯] [PseudoMetricSpace V] {S : 𝒯 → V → V} {K : Set V}
    (hK_bdd : IsBounded K) (hattr : AttractsBoundedSets S K) {r : ℝ} (hr : 0 < r) :
    IsBounded (⋃ x ∈ K, Metric.ball x r) ∧
      IsAbsorbingSemigroup S (⋃ x ∈ K, Metric.ball x r) := by
  refine ⟨?_, fun G hG ↦ ?_⟩
  · rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · simp
    · refine (isBounded_of_infEDist_le_ofReal hK_bdd hK_ne r).subset fun y hy ↦ ?_
      rcases mem_iUnion₂.mp hy with ⟨x, hxK, hyx⟩
      exact (Metric.infEDist_le_edist_of_mem hxK).trans
        ((edist_dist y x).trans_le (ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hyx).le))
  · have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (r / 2) := ENNReal.ofReal_pos.mpr (half_pos hr)
    rcases eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp (hattr G hG)) _ hpos) with ⟨t_G, ht⟩
    refine ⟨t_G, fun t hle y hy ↦ ?_⟩
    have hlt : Metric.hausdorffESemidist (S t '' G) K < ENNReal.ofReal r :=
      (ht t hle).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr))
    rcases Metric.exists_dist_lt_of_hausdorffESemidist_lt hlt hy with ⟨x, hxK, hyx⟩
    exact mem_iUnion₂.mpr ⟨x, hxK, Metric.mem_ball.mpr hyx⟩

/-- A **global attractor** of `S : 𝒯 → V → V` on `V` is a nonempty compact strictly invariant subset
`A ⊆ V` (`S t '' A = A` for all `t : 𝒯`) that attracts every bounded subset of `V`. -/
def IsGlobalAttractorSemigroup {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V]
    (S : 𝒯 → V → V) (A : Set V) : Prop :=
  A.Nonempty ∧ IsCompact A ∧ IsInvariantSemigroup S A ∧ AttractsBoundedSets S A

lemma isGlobalAttractorSemigroup_def {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V] :
    IsGlobalAttractorSemigroup (𝒯 := 𝒯) (V := V) = fun S A ↦
      A.Nonempty ∧ IsCompact A ∧ IsInvariantSemigroup S A ∧ AttractsBoundedSets S A := rfl

@[simp, grind =]
lemma isGlobalAttractorSemigroup_iff {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {A : Set V} :
    IsGlobalAttractorSemigroup S A ↔
      A.Nonempty ∧ IsCompact A ∧ IsInvariantSemigroup S A ∧ AttractsBoundedSets S A := Iff.rfl

lemma IsGlobalAttractorSemigroup.nonempty {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {A : Set V} (hA : IsGlobalAttractorSemigroup S A) : A.Nonempty := hA.1

lemma IsGlobalAttractorSemigroup.isCompact {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {A : Set V} (hA : IsGlobalAttractorSemigroup S A) : IsCompact A := hA.2.1

lemma IsGlobalAttractorSemigroup.isInvariantSemigroup {𝒯 V : Type*} [Preorder 𝒯]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {A : Set V} (hA : IsGlobalAttractorSemigroup S A) :
    IsInvariantSemigroup S A := hA.2.2.1

lemma IsGlobalAttractorSemigroup.attractsBoundedSets {𝒯 V : Type*} [Preorder 𝒯]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {A : Set V} (hA : IsGlobalAttractorSemigroup S A) :
    AttractsBoundedSets S A := hA.2.2.2

/-- Every global attractor `A` is contained in any absorbing set `B` of `S`. -/
lemma IsGlobalAttractorSemigroup.subset_of_isAbsorbingSemigroup {𝒯 V : Type*} [Preorder 𝒯]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {A B : Set V}
    (hA : IsGlobalAttractorSemigroup S A) (hB : IsAbsorbingSemigroup S B) : A ⊆ B := by
  rcases hB A hA.isCompact.isBounded with ⟨t_A, ht_A⟩
  simpa [hA.isInvariantSemigroup t_A] using ht_A le_rfl

/-- Minimality of a global attractor among closed sets attracting bounded sets. -/
theorem IsGlobalAttractorSemigroup.subset_of_isClosed_attractsBoundedSets {𝒯 V : Type*}
    [SemilatticeSup 𝒯] [Nonempty 𝒯] [PseudoMetricSpace V] {S : 𝒯 → V → V} {A K : Set V}
    (hA : IsGlobalAttractorSemigroup S A) (hK : IsClosed K) (hattr : AttractsBoundedSets S K) :
    A ⊆ K := by
  have hlim : Tendsto (fun _ : 𝒯 ↦ Metric.hausdorffESemidist A K) atTop (𝓝 0) :=
    (hattr A hA.isCompact.isBounded).congr fun t ↦ by rw [hA.isInvariantSemigroup t]
  exact hK.hausdorffESemidist_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Minimality of a global attractor among compact sets attracting bounded sets in a metric space.
-/
theorem IsGlobalAttractorSemigroup.subset_of_isCompact_attractsBoundedSets {𝒯 V : Type*}
    [SemilatticeSup 𝒯] [Nonempty 𝒯] [MetricSpace V] {S : 𝒯 → V → V} {A K : Set V}
    (hA : IsGlobalAttractorSemigroup S A) (hK : IsCompact K) (hattr : AttractsBoundedSets S K) :
    A ⊆ K :=
  hA.subset_of_isClosed_attractsBoundedSets hK.isClosed hattr

/-- Uniqueness of the global attractor `IsGlobalAttractorSemigroup` on a metric space. -/
theorem IsGlobalAttractorSemigroup.eq_of_isGlobalAttractorSemigroup {𝒯 V : Type*}
    [SemilatticeSup 𝒯] [Nonempty 𝒯] [MetricSpace V] {S : 𝒯 → V → V} {A₁ A₂ : Set V}
    (hA₁ : IsGlobalAttractorSemigroup S A₁) (hA₂ : IsGlobalAttractorSemigroup S A₂) : A₁ = A₂ :=
  Subset.antisymm
    (hA₁.subset_of_isCompact_attractsBoundedSets hA₂.isCompact hA₂.attractsBoundedSets)
    (hA₂.subset_of_isCompact_attractsBoundedSets hA₁.isCompact hA₁.attractsBoundedSets)

/-- Equivalence between `IsGlobalAttractorSemigroup` on `ℝ≥0` and
`Dynamics.Semigroup.IsCompactGlobalAttractor` on `ℝ` over a nonempty pseudometric space. -/
theorem isGlobalAttractorSemigroup_nnreal_iff_isCompactGlobalAttractor {V : Type*}
    [PseudoMetricSpace V] [Nonempty V] {S : ℝ → V → V} {A : Set V} :
    IsGlobalAttractorSemigroup (fun t : ℝ≥0 ↦ S t) A ↔ IsCompactGlobalAttractor S A := by
  rw [isGlobalAttractorSemigroup_iff, isCompactGlobalAttractor_iff]
  have hinv : IsInvariantSemigroup (fun t : ℝ≥0 ↦ S t) A ↔ IsStrictlyInvariant S A :=
    ⟨fun h t ht ↦ h ⟨t, ht⟩, fun h t ↦ h t.coe_nonneg⟩
  have hattr : AttractsBoundedSets (fun t : ℝ≥0 ↦ S t) A ↔
      ∀ D : Set V, IsBounded D → UniformlyAttracts S A D := by
    refine forall₂_congr fun D _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.comp (NNReal.tendsto_coe_atTop.mpr
      tendsto_id)⟩
    rw [uniformlyAttracts_iff]
    have htop : Tendsto Real.toNNReal atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun t ht ↦ Real.le_toNNReal_iff_coe_le
        (b.coe_nonneg.trans ht) |>.mpr ht⟩
    refine (h.comp htop).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [Real.coe_toNNReal t ht]
  rw [hinv, hattr]
  constructor
  · exact fun ⟨_, hcomp, hsi, hat⟩ ↦ ⟨hcomp, hsi, hat⟩
  · intro ⟨hcomp, hsi, hat⟩
    inhabit V
    exact ⟨(hat {default} isBounded_singleton).nonempty_of_nonempty (singleton_nonempty _),
      hcomp, hsi, hat⟩

end GlobalAttractorGeneral

/-! ### Asymptotically closed semigroups, sequential closed maps, and global-attractor TFAE -/

section GlobalAttractorExistence

/-- A semigroup `S : 𝒯 → V → V` is **asymptotically closed** if for every `t : 𝒯`, sequence
`τ_k → ∞` in `𝒯`, and bounded sequence `x_k` in `V`, `S (τ_k) x_k → x₀` and
`S (t + τ_k) x_k → y₀` imply `S t x₀ = y₀`. -/
def IsAsymptoticallyClosed {𝒯 V : Type*} [Add 𝒯] [Preorder 𝒯] [PseudoMetricSpace V]
    (S : 𝒯 → V → V) : Prop :=
  ∀ (t : 𝒯) (τ : ℕ → 𝒯), Tendsto τ atTop atTop →
    ∀ (x : ℕ → V), IsBounded (range x) →
      ∀ {x₀ y₀ : V}, Tendsto (fun k ↦ S (τ k) (x k)) atTop (𝓝 x₀) →
        Tendsto (fun k ↦ S (t + τ k) (x k)) atTop (𝓝 y₀) → S t x₀ = y₀

lemma isAsymptoticallyClosed_def {𝒯 V : Type*} [Add 𝒯] [Preorder 𝒯] [PseudoMetricSpace V] :
    IsAsymptoticallyClosed (𝒯 := 𝒯) (V := V) = fun S ↦
      ∀ (t : 𝒯) (τ : ℕ → 𝒯), Tendsto τ atTop atTop →
        ∀ (x : ℕ → V), IsBounded (range x) →
          ∀ {x₀ y₀ : V}, Tendsto (fun k ↦ S (τ k) (x k)) atTop (𝓝 x₀) →
            Tendsto (fun k ↦ S (t + τ k) (x k)) atTop (𝓝 y₀) → S t x₀ = y₀ := rfl

@[simp, grind =]
lemma isAsymptoticallyClosed_iff {𝒯 V : Type*} [Add 𝒯] [Preorder 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} :
    IsAsymptoticallyClosed S ↔
      ∀ (t : 𝒯) (τ : ℕ → 𝒯), Tendsto τ atTop atTop →
        ∀ (x : ℕ → V), IsBounded (range x) →
          ∀ {x₀ y₀ : V}, Tendsto (fun k ↦ S (τ k) (x k)) atTop (𝓝 x₀) →
            Tendsto (fun k ↦ S (t + τ k) (x k)) atTop (𝓝 y₀) → S t x₀ = y₀ := Iff.rfl

/-- Every semigroup of continuous maps on a metric space is asymptotically closed. -/
theorem IsTimeSemigroup.isAsymptoticallyClosed_of_continuous {𝒯 V : Type*} [AddZeroClass 𝒯]
    [Preorder 𝒯] [MetricSpace V] {S : 𝒯 → V → V} (hS : IsTimeSemigroup S)
    (hcont : ∀ t : 𝒯, Continuous (S t)) : IsAsymptoticallyClosed S := by
  intro t τ _ x _ x₀ y₀ h₁ h₂
  have hcomp : Tendsto (fun k ↦ S (t + τ k) (x k)) atTop (𝓝 (S t x₀)) :=
    (((hcont t).tendsto x₀).comp h₁).congr fun k ↦ (hS.map_add t (τ k) (x k)).symm
  exact tendsto_nhds_unique hcomp h₂

/-- A map `f : V → V` is **sequentially closed** on `C ⊆ V` if for every sequence `x_k ∈ C` and
limits `x₀, y₀ ∈ C`, `x_k → x₀` and `f x_k → y₀` imply `f x₀ = y₀`. -/
def IsSeqClosedMapOn {V : Type*} [TopologicalSpace V] (f : V → V) (C : Set V) : Prop :=
  ∀ (x : ℕ → V), (∀ k, x k ∈ C) → ∀ {x₀ : V}, x₀ ∈ C → ∀ {y₀ : V}, y₀ ∈ C →
    Tendsto x atTop (𝓝 x₀) → Tendsto (fun k ↦ f (x k)) atTop (𝓝 y₀) → f x₀ = y₀

lemma isSeqClosedMapOn_def {V : Type*} [TopologicalSpace V] :
    IsSeqClosedMapOn (V := V) = fun f C ↦
      ∀ (x : ℕ → V), (∀ k, x k ∈ C) → ∀ {x₀ : V}, x₀ ∈ C → ∀ {y₀ : V}, y₀ ∈ C →
        Tendsto x atTop (𝓝 x₀) → Tendsto (fun k ↦ f (x k)) atTop (𝓝 y₀) → f x₀ = y₀ := rfl

@[simp, grind =]
lemma isSeqClosedMapOn_iff {V : Type*} [TopologicalSpace V] {f : V → V} {C : Set V} :
    IsSeqClosedMapOn f C ↔
      ∀ (x : ℕ → V), (∀ k, x k ∈ C) → ∀ {x₀ : V}, x₀ ∈ C → ∀ {y₀ : V}, y₀ ∈ C →
        Tendsto x atTop (𝓝 x₀) → Tendsto (fun k ↦ f (x k)) atTop (𝓝 y₀) → f x₀ = y₀ := Iff.rfl

/-- Every map continuous on `C` in a `T2Space` is sequentially closed on `C`. -/
theorem isSeqClosedMapOn_of_continuousOn {V : Type*} [TopologicalSpace V] [T2Space V]
    {f : V → V} {C : Set V} (hf : ContinuousOn f C) : IsSeqClosedMapOn f C := by
  intro x hx x₀ hx₀ y₀ _ hx_lim hf_lim
  have hwithin : Tendsto x atTop (𝓝[C] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Eventually.of_forall hx⟩
  exact tendsto_nhds_unique ((hf x₀ hx₀).tendsto.comp hwithin) hf_lim

/-- Every map Lipschitz on `C` in a metric space is sequentially closed on `C`. -/
theorem isSeqClosedMapOn_of_lipschitzOnWith {V : Type*} [MetricSpace V] {K : ℝ≥0}
    {f : V → V} {C : Set V} (hf : LipschitzOnWith K f C) : IsSeqClosedMapOn f C :=
  isSeqClosedMapOn_of_continuousOn hf.continuousOn

/-- Tail-closure intersection formula
`omegaLimit atTop S G = ⋂ s : 𝒯, closure (⋃ t ≥ s, S t '' G)`. -/
theorem omegaLimit_atTop_eq_iInter_closure_iUnion {𝒯 V : Type*} [SemilatticeSup 𝒯] [Nonempty 𝒯]
    [TopologicalSpace V] (S : 𝒯 → V → V) (G : Set V) :
    omegaLimit atTop S G = ⋂ s : 𝒯, closure (⋃ t ≥ s, S t '' G) := by
  ext y
  simp only [omegaLimit_def, mem_iInter]
  have heq : ∀ s : 𝒯, (⋃ t ≥ s, S t '' G) = image2 S (Ici s) G := fun s ↦ by
    ext z; simp [mem_image2]
  constructor
  · intro h s
    rw [heq s]; exact h (Ici s) (Ici_mem_atTop s)
  · intro h u hu
    rcases mem_atTop_sets.mp hu with ⟨s, hs⟩
    refine closure_mono ?_ (h s)
    rw [heq s]
    exact image2_subset (fun t ht ↦ hs t (mem_Ici.mp ht)) Subset.rfl

/-- A semigroup `S : 𝒯 → V → V` is **asymptotically compact** if for every bounded `B ⊆ V` whose
forward orbit has a bounded shifted image `S t₀ '' (⋃ t, S t '' B)`, every sequence `S (τ_k) x_k`
with `τ_k → ∞` and `x_k ∈ B` admits a convergent subsequence. -/
def IsAsymptoticallyCompactSemigroup {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V]
    (S : 𝒯 → V → V) : Prop :=
  ∀ B : Set V, IsBounded B → (∃ t₀ : 𝒯, IsBounded (S t₀ '' (⋃ t : 𝒯, S t '' B))) →
    ∀ (τ : ℕ → 𝒯), Tendsto τ atTop atTop → ∀ (x : ℕ → V), (∀ k, x k ∈ B) →
      ∃ y : V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ S (τ (φ j)) (x (φ j))) atTop (𝓝 y)

lemma isAsymptoticallyCompactSemigroup_def {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V] :
    IsAsymptoticallyCompactSemigroup (𝒯 := 𝒯) (V := V) = fun S ↦
      ∀ B : Set V, IsBounded B → (∃ t₀ : 𝒯, IsBounded (S t₀ '' (⋃ t : 𝒯, S t '' B))) →
        ∀ (τ : ℕ → 𝒯), Tendsto τ atTop atTop → ∀ (x : ℕ → V), (∀ k, x k ∈ B) →
          ∃ y : V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
            Tendsto (fun j ↦ S (τ (φ j)) (x (φ j))) atTop (𝓝 y) := rfl

@[simp, grind =]
lemma isAsymptoticallyCompactSemigroup_iff {𝒯 V : Type*} [Preorder 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} :
    IsAsymptoticallyCompactSemigroup S ↔
      ∀ B : Set V, IsBounded B → (∃ t₀ : 𝒯, IsBounded (S t₀ '' (⋃ t : 𝒯, S t '' B))) →
        ∀ (τ : ℕ → 𝒯), Tendsto τ atTop atTop → ∀ (x : ℕ → V), (∀ k, x k ∈ B) →
          ∃ y : V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
            Tendsto (fun j ↦ S (τ (φ j)) (x (φ j))) atTop (𝓝 y) := Iff.rfl

section OrderedTimeMonoid

private lemma exists_cofinal_seq {𝒯 : Type*} [AddCommMonoid 𝒯] [LinearOrder 𝒯]
    [CanonicallyOrderedAdd 𝒯] [Archimedean 𝒯] : ∃ s : ℕ → 𝒯, Tendsto s atTop atTop := by
  by_cases hsub : Subsingleton 𝒯
  · exact ⟨fun _ ↦ 0, tendsto_atTop_atTop.mpr fun b ↦ ⟨0, fun _ _ ↦ (hsub.elim 0 b).symm.le⟩⟩
  · have : Nontrivial 𝒯 := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨T₀, hT₀⟩ := exists_ne (0 : 𝒯)
    have hpos : 0 < T₀ := lt_of_le_of_ne (zero_le : 0 ≤ T₀) hT₀.symm
    refine ⟨fun k ↦ k • T₀, tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
    rcases Archimedean.arch b hpos with ⟨k, hk⟩
    exact ⟨k, fun m hm ↦ hk.trans (nsmul_le_nsmul_left hpos.le hm)⟩

private lemma tendsto_tsub_atTop_right {𝒯 : Type*} [AddCommMonoid 𝒯] [LinearOrder 𝒯]
    [IsOrderedCancelAddMonoid 𝒯] [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯] (t₀ : 𝒯) :
    Tendsto (fun t : 𝒯 ↦ t - t₀) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ ⟨M + t₀, fun t ht ↦ by
    have ht₀ : t₀ ≤ t := le_add_self.trans ht
    exact le_of_add_le_add_right (ht.trans_eq (tsub_add_cancel_of_le ht₀).symm)⟩

private lemma mem_omegaLimit_atTop_of_tendsto {𝒯 V : Type*} [SemilatticeSup 𝒯] [Nonempty 𝒯]
    [TopologicalSpace V] {S : 𝒯 → V → V} {G : Set V} {τ : ℕ → 𝒯} {x : ℕ → V} {y : V}
    (hτ : Tendsto τ atTop atTop) (hx : ∀ᶠ k in atTop, x k ∈ G)
    (hy : Tendsto (fun k ↦ S (τ k) (x k)) atTop (𝓝 y)) :
    y ∈ omegaLimit atTop S G := by
  rw [omegaLimit_atTop_eq_iInter_closure_iUnion, mem_iInter]
  intro s
  refine mem_closure_of_tendsto hy ?_
  filter_upwards [hτ.eventually (eventually_ge_atTop s), hx] with k hk hxk
  exact mem_iUnion₂.mpr ⟨τ k, hk, ⟨x k, hxk, rfl⟩⟩

private lemma exists_seq_tendsto_of_mem_omegaLimit_atTop {𝒯 V : Type*} [SemilatticeSup 𝒯]
    [Nonempty 𝒯] [PseudoMetricSpace V] {S : 𝒯 → V → V} {G : Set V} {y : V}
    (hy : y ∈ omegaLimit atTop S G) {T : ℕ → 𝒯} (hT : Tendsto T atTop atTop) :
    ∃ (τ : ℕ → 𝒯) (x : ℕ → V), (∀ k, T k ≤ τ k) ∧ (∀ k, x k ∈ G) ∧
      Tendsto τ atTop atTop ∧ Tendsto (fun k ↦ S (τ k) (x k)) atTop (𝓝 y) := by
  rw [omegaLimit_atTop_eq_iInter_closure_iUnion, mem_iInter] at hy
  have h_ex : ∀ k : ℕ, ∃ τ ≥ T k, ∃ x ∈ G, dist (S τ x) y < 1 / ((k : ℝ) + 1) := fun k ↦ by
    rcases Metric.mem_closure_iff.mp (hy (T k)) (1 / ((k : ℝ) + 1)) (by positivity) with
      ⟨z, hz, hyz⟩
    rcases mem_iUnion₂.mp hz with ⟨τ, hτ, x, hxG, rfl⟩
    exact ⟨τ, hτ, x, hxG, by rwa [dist_comm]⟩
  choose τ hτ x hx hdist using h_ex
  refine ⟨τ, x, hτ, hx, tendsto_atTop_mono hτ hT, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) ε hε] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk
  exact (hdist k).trans hk

variable {𝒯 V : Type*} [AddCommMonoid 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯]
  [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯]

/-- **Global attractor construction from a sequentially precompact absorbing set**: for an
asymptotically closed semigroup `S` on a metric space `V` with a nonempty bounded absorbing set
`B` whose asymptotic trajectories admit convergent subsequences, `omegaLimit atTop S B` is the
global attractor of `S`. -/
theorem isGlobalAttractorSemigroup_omegaLimit_of_isAbsorbingSemigroup [MetricSpace V]
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S) {B : Set V}
    (hB_ne : B.Nonempty) (hB_bdd : IsBounded B) (hB_abs : IsAbsorbingSemigroup S B)
    (hB_seq : ∀ (τ : ℕ → 𝒯), Tendsto τ atTop atTop → ∀ (x : ℕ → V), (∀ k, x k ∈ B) →
      ∃ y : V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ S (τ (φ j)) (x (φ j))) atTop (𝓝 y)) :
    IsGlobalAttractorSemigroup S (omegaLimit atTop S B) := by
  let A := omegaLimit atTop S B
  rcases exists_cofinal_seq (𝒯 := 𝒯) with ⟨s, hs_top⟩
  have hA_ne : A.Nonempty := by
    rcases hB_ne with ⟨x₀, hx₀⟩
    rcases hB_seq s hs_top (fun _ ↦ x₀) (fun _ ↦ hx₀) with ⟨y, φ, hφ, hlim⟩
    exact ⟨y, mem_omegaLimit_atTop_of_tendsto (hs_top.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun _ ↦ hx₀) hlim⟩
  have hA_comp : IsCompact A := by
    rw [isCompact_iff_isSeqCompact]
    intro a ha
    have hex : ∀ k : ℕ, ∃ τ ≥ s k, ∃ x ∈ B, dist (S τ x) (a k) < 1 / ((k : ℝ) + 1) := fun k ↦ by
      have hk : a k ∈ omegaLimit atTop S B := ha k
      rw [omegaLimit_atTop_eq_iInter_closure_iUnion, mem_iInter] at hk
      rcases Metric.mem_closure_iff.mp (hk (s k)) (1 / ((k : ℝ) + 1)) (by positivity) with
        ⟨z, hz, haz⟩
      rcases mem_iUnion₂.mp hz with ⟨τ, hτ, x, hxB, rfl⟩
      exact ⟨τ, hτ, x, hxB, by rwa [dist_comm]⟩
    choose τ hτ x hxB hdist using hex
    have hτ_top : Tendsto τ atTop atTop := tendsto_atTop_mono hτ hs_top
    rcases hB_seq τ hτ_top x hxB with ⟨y, φ, hφ, hlim⟩
    have hyA : y ∈ A := mem_omegaLimit_atTop_of_tendsto (hτ_top.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun j ↦ hxB (φ j)) hlim
    refine ⟨y, hyA, φ, hφ, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    have hinv : Tendsto (fun j : ℕ ↦ 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    filter_upwards [(Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hinv) (ε / 2) (half_pos hε)] with j hj₁ hj₂
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hj₂
    have h1 : dist (a (φ j)) (S (τ (φ j)) (x (φ j))) < ε / 2 := by
      rw [dist_comm]; exact (hdist (φ j)).trans hj₂
    change dist (a (φ j)) y < ε
    linarith [dist_triangle (a (φ j)) (S (τ (φ j)) (x (φ j))) y]
  have hA_inv : IsInvariantSemigroup S A := fun t ↦ by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x₀, hx₀, rfl⟩
      rcases exists_seq_tendsto_of_mem_omegaLimit_atTop hx₀ hs_top with
        ⟨τ, x, _, hxB, hτ_top, hx_lim⟩
      have htτ_top : Tendsto (fun k ↦ t + τ k) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ le_add_self) hτ_top
      rcases hB_seq (fun k ↦ t + τ k) htτ_top x hxB with ⟨y₀, φ, hφ, hy_lim⟩
      have hyA : y₀ ∈ A := mem_omegaLimit_atTop_of_tendsto (htτ_top.comp hφ.tendsto_atTop)
        (Eventually.of_forall fun j ↦ hxB (φ j)) hy_lim
      have heq : S t x₀ = y₀ := hcl t (τ ∘ φ) (hτ_top.comp hφ.tendsto_atTop) (x ∘ φ)
        (hB_bdd.subset (range_subset_iff.mpr fun j ↦ hxB (φ j)))
        (hx_lim.comp hφ.tendsto_atTop) hy_lim
      exact heq ▸ hyA
    · intro y₀ hy₀
      have hts_top : Tendsto (fun k ↦ t + s k) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ le_add_self) hs_top
      rcases exists_seq_tendsto_of_mem_omegaLimit_atTop hy₀ hts_top with
        ⟨τ, x, hτ_ge, hxB, _, hy_lim⟩
      let σ : ℕ → 𝒯 := fun k ↦ τ k - t
      have hσ_ge : ∀ k, s k ≤ σ k := fun k ↦ by
        have ht_le : t ≤ τ k := le_self_add.trans (hτ_ge k)
        exact le_of_add_le_add_left ((hτ_ge k).trans_eq (add_tsub_cancel_of_le ht_le).symm)
      have hσ_top : Tendsto σ atTop atTop := tendsto_atTop_mono hσ_ge hs_top
      rcases hB_seq σ hσ_top x hxB with ⟨x₀, φ, hφ, hx_lim⟩
      have hxA : x₀ ∈ A := mem_omegaLimit_atTop_of_tendsto (hσ_top.comp hφ.tendsto_atTop)
        (Eventually.of_forall fun j ↦ hxB (φ j)) hx_lim
      have hy_lim' : Tendsto (fun j ↦ S (t + σ (φ j)) (x (φ j))) atTop (𝓝 y₀) := by
        refine (hy_lim.comp hφ.tendsto_atTop).congr fun j ↦ ?_
        have ht_le : t ≤ τ (φ j) := le_self_add.trans (hτ_ge (φ j))
        dsimp [σ]; rw [add_tsub_cancel_of_le ht_le]
      have heq : S t x₀ = y₀ := hcl t (σ ∘ φ) (hσ_top.comp hφ.tendsto_atTop) (x ∘ φ)
        (hB_bdd.subset (range_subset_iff.mpr fun j ↦ hxB (φ j))) hx_lim hy_lim'
      exact ⟨x₀, hxA, heq⟩
  have hA_attr : AttractsBoundedSets S A := fun G hG ↦ by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_contra hnot
    rw [eventually_atTop] at hnot
    push Not at hnot
    have hex : ∀ k : ℕ, ∃ τ ≥ s k, ∃ g ∈ G, ε < Metric.infEDist (S τ g) A := fun k ↦ by
      rcases hnot (s k) with ⟨τ, hτ, hgt⟩
      rcases Metric.lt_hausdorffESemidist_iff.mp hgt with ⟨_, ⟨g, hgG, rfl⟩, hlt⟩
      exact ⟨τ, hτ, g, hgG, hlt⟩
    choose τ hτ g hgG hgt using hex
    have hτ_top : Tendsto τ atTop atTop := tendsto_atTop_mono hτ hs_top
    rcases hB_abs G hG with ⟨t_G, ht_G⟩
    rcases eventually_atTop.mp (hτ_top.eventually (eventually_ge_atTop t_G)) with ⟨K₀, hK₀⟩
    let σ : ℕ → 𝒯 := fun m ↦ τ (m + K₀) - t_G
    let x' : ℕ → V := fun m ↦ S t_G (g (m + K₀))
    have hx' : ∀ m, x' m ∈ B := fun m ↦ ht_G le_rfl ⟨g (m + K₀), hgG _, rfl⟩
    have hσ_top : Tendsto σ atTop atTop :=
      (tendsto_tsub_atTop_right t_G).comp (hτ_top.comp (tendsto_add_atTop_nat K₀))
    rcases hB_seq σ hσ_top x' hx' with ⟨y, φ, hφ, hlim⟩
    have hyA : y ∈ A := mem_omegaLimit_atTop_of_tendsto (hσ_top.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun j ↦ hx' (φ j)) hlim
    have hlim' : Tendsto (fun j ↦ S (τ (φ j + K₀)) (g (φ j + K₀))) atTop (𝓝 y) := by
      refine hlim.congr fun j ↦ ?_
      dsimp [σ, x']
      rw [← hS.map_add, tsub_add_cancel_of_le (hK₀ _ (Nat.le_add_left K₀ (φ j)))]
    rcases ((EMetric.tendsto_nhds.mp hlim') ε hε).exists with ⟨j, hj⟩
    exact not_lt_of_ge (Metric.infEDist_le_edist_of_mem hyA) (hj.trans (hgt (φ j + K₀)))
  exact ⟨hA_ne, hA_comp, hA_inv, hA_attr⟩

/-- **Global attractor construction from a compact set attracting bounded sets**: for an
asymptotically closed semigroup `S` on a metric space `V`, if `K` is nonempty, compact, and
attracts bounded sets, then `omegaLimit atTop S K` is the global attractor of `S`. -/
theorem isGlobalAttractorSemigroup_omegaLimit_of_isCompact_attractsBoundedSets [MetricSpace V]
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S) {K : Set V}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hattr : AttractsBoundedSets S K) :
    IsGlobalAttractorSemigroup S (omegaLimit atTop S K) := by
  let B : Set V := ⋃ x ∈ K, Metric.ball x 1
  have hB_ne : B.Nonempty := ⟨hK_ne.some, mem_iUnion₂.mpr ⟨hK_ne.some, hK_ne.some_mem,
    Metric.mem_ball_self zero_lt_one⟩⟩
  obtain ⟨hB_bdd, hB_abs⟩ :=
    isAbsorbingSemigroup_biUnion_ball_of_attractsBoundedSets hK_comp.isBounded hattr zero_lt_one
  have hB_seq : ∀ (τ : ℕ → 𝒯), Tendsto τ atTop atTop → ∀ (x : ℕ → V), (∀ k, x k ∈ B) →
      ∃ y : V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ S (τ (φ j)) (x (φ j))) atTop (𝓝 y) := fun τ hτ x hx ↦ by
    have hpair :=
      (attractsBoundedSets_iff_hausdorffSemidist hK_ne hK_comp.isBounded).mp
        hattr B hB_bdd
    have hlim : Tendsto (fun k ↦ Metric.hausdorffSemidist (S (τ k) '' B) K) atTop (𝓝 0) :=
      hpair.2.comp hτ
    have hbdd_ev : ∀ᶠ k in atTop, IsBounded (S (τ k) '' B) := hτ.eventually hpair.1
    choose p hpK hp_dist using fun k ↦ hK_comp.exists_infDist_eq_dist hK_ne (S (τ k) (x k))
    rcases hK_comp.isSeqCompact hpK with ⟨y, _, φ, hφ, hp_lim⟩
    refine ⟨y, φ, hφ, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    have hd0 : Tendsto (fun j ↦ dist (S (τ (φ j)) (x (φ j))) (p (φ j))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
        (hlim.comp hφ.tendsto_atTop)
      filter_upwards [hφ.tendsto_atTop.eventually hbdd_ev] with j hbj
      rw [← hp_dist (φ j)]
      exact Metric.infDist_le_hausdorffSemidist hbj ⟨x (φ j), hx (φ j), rfl⟩
    filter_upwards [(Metric.tendsto_nhds.mp hd0) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hp_lim) (ε / 2) (half_pos hε)] with j hj₁ hj₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hj₁
    exact ((dist_triangle (S (τ (φ j)) (x (φ j))) (p (φ j)) y).trans_lt
      (add_lt_add hj₁ hj₂)).trans_eq (add_halves ε)
  have hA_B : IsGlobalAttractorSemigroup S (omegaLimit atTop S B) :=
    isGlobalAttractorSemigroup_omegaLimit_of_isAbsorbingSemigroup hS hcl hB_ne hB_bdd hB_abs hB_seq
  have hsub_K : omegaLimit atTop S B ⊆ K :=
    hA_B.subset_of_isCompact_attractsBoundedSets hK_comp hattr
  have heq : omegaLimit atTop S K = omegaLimit atTop S B := by
    refine Subset.antisymm ?_ ?_
    · intro y hy
      rcases hB_abs K hK_comp.isBounded with ⟨t_K, ht_K⟩
      rcases exists_cofinal_seq (𝒯 := 𝒯) with ⟨s, hs_top⟩
      have hts : Tendsto (fun k ↦ t_K + s k) atTop atTop :=
        tendsto_atTop_mono (fun _ ↦ le_add_self) hs_top
      rcases exists_seq_tendsto_of_mem_omegaLimit_atTop hy hts with ⟨τ, x, hτ_ge, hxK, _, hlim⟩
      let σ : ℕ → 𝒯 := fun k ↦ τ k - t_K
      have hσ_ge : ∀ k, s k ≤ σ k := fun k ↦ by
        have ht_le : t_K ≤ τ k := le_self_add.trans (hτ_ge k)
        exact le_of_add_le_add_left ((hτ_ge k).trans_eq (add_tsub_cancel_of_le ht_le).symm)
      have hlim' : Tendsto (fun k ↦ S (σ k) (S t_K (x k))) atTop (𝓝 y) := by
        refine hlim.congr fun k ↦ ?_
        have ht_le : t_K ≤ τ k := le_self_add.trans (hτ_ge k)
        dsimp [σ]; rw [← hS.map_add, tsub_add_cancel_of_le ht_le]
      exact mem_omegaLimit_atTop_of_tendsto (tendsto_atTop_mono hσ_ge hs_top)
        (Eventually.of_forall fun k ↦ ht_K le_rfl ⟨x k, hxK k, rfl⟩) hlim'
    · have hself : omegaLimit atTop S B ⊆ omegaLimit atTop S (omegaLimit atTop S B) := fun y hy ↦ by
        rw [omegaLimit_atTop_eq_iInter_closure_iUnion, mem_iInter]
        intro s
        exact subset_closure <| mem_iUnion₂.mpr ⟨s, le_rfl, by rwa [hA_B.isInvariantSemigroup s]⟩
      exact hself.trans (omegaLimit_mono_right atTop S hsub_K)
  rwa [heq]

/-- **Four-way global attractor existence equivalence** for an asymptotically closed semigroup
`S : 𝒯 → V → V` on a metric space `V`. -/
theorem tfae_exists_isGlobalAttractorSemigroup [MetricSpace V] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S) :
    [∃ A : Set V, IsGlobalAttractorSemigroup S A,
     ∃ B : Set V, B.Nonempty ∧ IsBounded B ∧ IsAbsorbingSemigroup S B ∧
       ∀ (τ : ℕ → 𝒯), Tendsto τ atTop atTop → ∀ (x : ℕ → V), (∀ k, x k ∈ B) →
         ∃ y : V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
           Tendsto (fun j ↦ S (τ (φ j)) (x (φ j))) atTop (𝓝 y),
     ∃ K : Set V, K.Nonempty ∧ IsCompact K ∧ AttractsBoundedSets S K,
     (∃ B : Set V, B.Nonempty ∧ IsBounded B ∧ IsAbsorbingSemigroup S B) ∧
       IsAsymptoticallyCompactSemigroup S].TFAE := by
  tfae_have 1 → 3 := fun ⟨A, hA⟩ ↦ ⟨A, hA.nonempty, hA.isCompact, hA.attractsBoundedSets⟩
  tfae_have 3 → 4 := by
    rintro ⟨K, hK_ne, hK_comp, hattr⟩
    obtain ⟨hB_bdd, hB_abs⟩ := isAbsorbingSemigroup_biUnion_ball_of_attractsBoundedSets
      hK_comp.isBounded hattr zero_lt_one
    have hB_ne : (⋃ x ∈ K, Metric.ball x 1).Nonempty :=
      ⟨hK_ne.some, mem_iUnion₂.mpr ⟨hK_ne.some, hK_ne.some_mem, Metric.mem_ball_self zero_lt_one⟩⟩
    refine ⟨⟨_, hB_ne, hB_bdd, hB_abs⟩, fun D hD _ τ hτ x hx ↦ ?_⟩
    have hpair := (attractsBoundedSets_iff_hausdorffSemidist hK_ne hK_comp.isBounded).mp hattr D hD
    have hbdd_ev : ∀ᶠ k in atTop, IsBounded (S (τ k) '' D) := hτ.eventually hpair.1
    choose p hpK hp_dist using fun k ↦ hK_comp.exists_infDist_eq_dist hK_ne (S (τ k) (x k))
    rcases hK_comp.isSeqCompact hpK with ⟨y, _, φ, hφ, hp_lim⟩
    refine ⟨y, φ, hφ, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    have hd0 : Tendsto (fun j ↦ dist (S (τ (φ j)) (x (φ j))) (p (φ j))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
        ((hpair.2.comp hτ).comp hφ.tendsto_atTop)
      filter_upwards [hφ.tendsto_atTop.eventually hbdd_ev] with j hbj
      rw [← hp_dist (φ j)]
      exact Metric.infDist_le_hausdorffSemidist hbj ⟨x (φ j), hx (φ j), rfl⟩
    filter_upwards [(Metric.tendsto_nhds.mp hd0) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hp_lim) (ε / 2) (half_pos hε)] with j hj₁ hj₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hj₁
    exact (dist_triangle (S (τ (φ j)) (x (φ j))) (p (φ j)) y).trans_lt (add_lt_add hj₁ hj₂)
      |>.trans_eq (add_halves ε)
  tfae_have 4 → 2 := by
    rintro ⟨⟨B, hB_ne, hB_bdd, hB_abs⟩, hac⟩
    rcases hB_abs B hB_bdd with ⟨t_B, ht_B⟩
    have hshift_bdd : IsBounded (S t_B '' (⋃ t : 𝒯, S t '' B)) := by
      refine hB_bdd.subset ?_
      rintro _ ⟨_, hy, rfl⟩
      rcases mem_iUnion.mp hy with ⟨t, x, hxB, rfl⟩
      rw [← hS.map_add]
      exact ht_B le_self_add ⟨x, hxB, rfl⟩
    exact ⟨B, hB_ne, hB_bdd, hB_abs, hac B hB_bdd ⟨t_B, hshift_bdd⟩⟩
  tfae_have 2 → 1 := fun ⟨B, hB_ne, hB_bdd, hB_abs, hB_seq⟩ ↦
    ⟨omegaLimit atTop S B,
      isGlobalAttractorSemigroup_omegaLimit_of_isAbsorbingSemigroup hS hcl hB_ne hB_bdd hB_abs
        hB_seq⟩
  tfae_finish

end OrderedTimeMonoid

end GlobalAttractorExistence

/-! ### Exponential attraction, exponential attractors, and $T$-discrete exponential attractors -/

section DiscreteExponentialAttractorDefs

/-- A subset `M ⊆ V` exponentially attracts bounded sets under `S : 𝒯 → V → V` at rate `ξ : ℝ` if
`ENNReal.ofReal (Real.exp (ξ * (t • 1))) * Metric.hausdorffESemidist (S t '' G) M → 0` as
`t → ∞` for every bounded `G ⊆ V`. -/
def ExponentiallyAttractsAt {𝒯 V : Type*} [Preorder 𝒯] [SMul 𝒯 ℝ] [PseudoMetricSpace V]
    (S : 𝒯 → V → V) (ξ : ℝ) (M : Set V) : Prop :=
  ∀ G : Set V, IsBounded G →
    Tendsto
      (fun t : 𝒯 ↦
        ENNReal.ofReal (Real.exp (ξ * (t • (1 : ℝ)))) * Metric.hausdorffESemidist (S t '' G) M)
      atTop (𝓝 0)

lemma exponentiallyAttractsAt_def {𝒯 V : Type*} [Preorder 𝒯] [SMul 𝒯 ℝ] [PseudoMetricSpace V] :
    ExponentiallyAttractsAt (𝒯 := 𝒯) (V := V) = fun S ξ M ↦ ∀ G : Set V, IsBounded G →
      Tendsto (fun t : 𝒯 ↦
        ENNReal.ofReal (Real.exp (ξ * (t • (1 : ℝ)))) * Metric.hausdorffESemidist (S t '' G) M)
        atTop (𝓝 0) := rfl

@[simp, grind =]
lemma exponentiallyAttractsAt_iff {𝒯 V : Type*} [Preorder 𝒯] [SMul 𝒯 ℝ] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {ξ : ℝ} {M : Set V} :
    ExponentiallyAttractsAt S ξ M ↔ ∀ G : Set V, IsBounded G →
      Tendsto (fun t : 𝒯 ↦
        ENNReal.ofReal (Real.exp (ξ * (t • (1 : ℝ)))) * Metric.hausdorffESemidist (S t '' G) M)
        atTop (𝓝 0) := Iff.rfl

lemma ExponentiallyAttractsAt.mono_right {𝒯 V : Type*} [Preorder 𝒯] [SMul 𝒯 ℝ]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {ξ : ℝ} {M₁ M₂ : Set V}
    (h : ExponentiallyAttractsAt S ξ M₁) (hsub : M₁ ⊆ M₂) : ExponentiallyAttractsAt S ξ M₂ :=
  fun G hG ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h G hG)
    (fun _ ↦ zero_le)
    (fun _ ↦ mul_le_mul_of_nonneg_left (Metric.hausdorffESemidist_anti_right hsub) zero_le)

lemma exponentiallyAttractsAt_closure_iff {𝒯 V : Type*} [Preorder 𝒯] [SMul 𝒯 ℝ]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {ξ : ℝ} {M : Set V} :
    ExponentiallyAttractsAt S ξ (closure M) ↔ ExponentiallyAttractsAt S ξ M := by
  simp only [exponentiallyAttractsAt_iff, Metric.hausdorffESemidist_closure_right]

private lemma smul_one_nonneg_of_canonicallyOrdered {𝒯 : Type*} [AddCommMonoid 𝒯] [LinearOrder 𝒯]
    [CanonicallyOrderedAdd 𝒯] [SMulWithZero 𝒯 ℝ] [SMulPosMono 𝒯 ℝ] (t : 𝒯) :
    0 ≤ t • (1 : ℝ) := by
  simpa [zero_smul] using smul_le_smul_of_nonneg_right (zero_le : 0 ≤ t) (zero_le_one : (0 : ℝ) ≤ 1)

/-- Exponential attraction at rate `ξ ≥ 0` implies `AttractsBoundedSets`. -/
theorem ExponentiallyAttractsAt.attractsBoundedSets {𝒯 V : Type*} [AddCommMonoid 𝒯] [LinearOrder 𝒯]
    [CanonicallyOrderedAdd 𝒯] [SMulWithZero 𝒯 ℝ] [SMulPosMono 𝒯 ℝ] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {ξ : ℝ} (hξ : 0 ≤ ξ) {M : Set V} (h : ExponentiallyAttractsAt S ξ M) :
    AttractsBoundedSets S M := fun G hG ↦ by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h G hG) (fun _ ↦ zero_le)
    fun t ↦ ?_
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (ξ * (t • (1 : ℝ)))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_exp (mul_nonneg hξ (smul_one_nonneg_of_canonicallyOrdered t)))
  simpa using mul_le_mul_of_nonneg_right h1 zero_le

/-- Guarded real `Metric.hausdorffSemidist` characterization of `ExponentiallyAttractsAt` when `M`
is nonempty and bounded and `ξ ≥ 0`. -/
theorem exponentiallyAttractsAt_iff_hausdorffSemidist {𝒯 V : Type*} [AddCommMonoid 𝒯]
    [LinearOrder 𝒯] [CanonicallyOrderedAdd 𝒯] [SMulWithZero 𝒯 ℝ] [SMulPosMono 𝒯 ℝ]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {ξ : ℝ} (hξ : 0 ≤ ξ) {M : Set V}
    (hM_ne : M.Nonempty) (hM_bdd : IsBounded M) :
    ExponentiallyAttractsAt S ξ M ↔ ∀ G : Set V, IsBounded G →
      (∀ᶠ t in atTop, IsBounded (S t '' G)) ∧
        Tendsto (fun t : 𝒯 ↦
          Real.exp (ξ * (t • (1 : ℝ))) * Metric.hausdorffSemidist (S t '' G) M) atTop (𝓝 0) := by
  constructor
  · intro h G hG
    have hattr := h.attractsBoundedSets hξ
    have hbdd := ((attractsBoundedSets_iff_hausdorffSemidist hM_ne hM_bdd).mp hattr G hG).1
    refine ⟨hbdd, ?_⟩
    have h_toReal : Tendsto (fun t : 𝒯 ↦
        (ENNReal.ofReal (Real.exp (ξ * (t • (1 : ℝ)))) *
          Metric.hausdorffESemidist (S t '' G) M).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h G hG)
    refine h_toReal.congr' ?_
    filter_upwards [hbdd] with t ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Metric.toReal_hausdorffESemidist]
  · intro h G hG
    rcases h G hG with ⟨hbdd, htend⟩
    have heq : (fun t : 𝒯 ↦ ENNReal.ofReal
        (Real.exp (ξ * (t • (1 : ℝ))) * Metric.hausdorffSemidist (S t '' G) M)) =ᶠ[atTop]
        fun t ↦ ENNReal.ofReal (Real.exp (ξ * (t • (1 : ℝ)))) *
          Metric.hausdorffESemidist (S t '' G) M := by
      filter_upwards [hbdd] with t ht
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, Metric.ofReal_hausdorffSemidist ht hM_ne]
    have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
    exact (h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp htend).congr' heq

/-- An **exponential attractor** for `S : 𝒯 → V → V` on `V` is a nonempty compact positively
invariant subset `M ⊆ V` of finite upper box-counting dimension that exponentially attracts all
bounded subsets of `V` at some positive rate `ξ > 0`. -/
def IsExponentialAttractorSemigroup {𝒯 V : Type*} [Preorder 𝒯] [SMul 𝒯 ℝ] [PseudoMetricSpace V]
    (S : 𝒯 → V → V) (M : Set V) : Prop :=
  M.Nonempty ∧ IsCompact M ∧ IsPositivelyInvariant S M ∧ Metric.HasFiniteUpperBoxDim M ∧
    ∃ ξ > 0, ExponentiallyAttractsAt S ξ M

lemma isExponentialAttractorSemigroup_def {𝒯 V : Type*} [Preorder 𝒯] [SMul 𝒯 ℝ]
    [PseudoMetricSpace V] :
    IsExponentialAttractorSemigroup (𝒯 := 𝒯) (V := V) = fun S M ↦
      M.Nonempty ∧ IsCompact M ∧ IsPositivelyInvariant S M ∧ Metric.HasFiniteUpperBoxDim M ∧
        ∃ ξ > 0, ExponentiallyAttractsAt S ξ M := rfl

@[simp, grind =]
lemma isExponentialAttractorSemigroup_iff {𝒯 V : Type*} [Preorder 𝒯] [SMul 𝒯 ℝ]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {M : Set V} :
    IsExponentialAttractorSemigroup S M ↔
      M.Nonempty ∧ IsCompact M ∧ IsPositivelyInvariant S M ∧ Metric.HasFiniteUpperBoxDim M ∧
        ∃ ξ > 0, ExponentiallyAttractsAt S ξ M := Iff.rfl

/-- A **$T$-discrete exponential attractor** (`T > 0`) for `S : 𝒯 → V → V` on `V` is a nonempty
compact subset `M₀ ⊆ V` of finite upper box-counting dimension satisfying `S T '' M₀ ⊆ M₀` and
exponentially attracting all bounded subsets of `V` at some positive rate `ξ > 0`. -/
def IsDiscreteExponentialAttractor {𝒯 V : Type*} [Zero 𝒯] [Preorder 𝒯] [SMul 𝒯 ℝ]
    [PseudoMetricSpace V] (S : 𝒯 → V → V) (T : 𝒯) (M₀ : Set V) : Prop :=
  0 < T ∧ M₀.Nonempty ∧ IsCompact M₀ ∧ S T '' M₀ ⊆ M₀ ∧ Metric.HasFiniteUpperBoxDim M₀ ∧
    ∃ ξ > 0, ExponentiallyAttractsAt S ξ M₀

lemma isDiscreteExponentialAttractor_def {𝒯 V : Type*} [Zero 𝒯] [Preorder 𝒯] [SMul 𝒯 ℝ]
    [PseudoMetricSpace V] :
    IsDiscreteExponentialAttractor (𝒯 := 𝒯) (V := V) = fun S T M₀ ↦
      0 < T ∧ M₀.Nonempty ∧ IsCompact M₀ ∧ S T '' M₀ ⊆ M₀ ∧ Metric.HasFiniteUpperBoxDim M₀ ∧
        ∃ ξ > 0, ExponentiallyAttractsAt S ξ M₀ := rfl

@[simp, grind =]
lemma isDiscreteExponentialAttractor_iff {𝒯 V : Type*} [Zero 𝒯] [Preorder 𝒯] [SMul 𝒯 ℝ]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {T : 𝒯} {M₀ : Set V} :
    IsDiscreteExponentialAttractor S T M₀ ↔
      0 < T ∧ M₀.Nonempty ∧ IsCompact M₀ ∧ S T '' M₀ ⊆ M₀ ∧ Metric.HasFiniteUpperBoxDim M₀ ∧
        ∃ ξ > 0, ExponentiallyAttractsAt S ξ M₀ := Iff.rfl

lemma IsDiscreteExponentialAttractor.pos {𝒯 V : Type*} [Zero 𝒯] [Preorder 𝒯] [SMul 𝒯 ℝ]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {T : 𝒯} {M₀ : Set V}
    (h : IsDiscreteExponentialAttractor S T M₀) : 0 < T := h.1

lemma IsDiscreteExponentialAttractor.nonempty {𝒯 V : Type*} [Zero 𝒯] [Preorder 𝒯] [SMul 𝒯 ℝ]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {T : 𝒯} {M₀ : Set V}
    (h : IsDiscreteExponentialAttractor S T M₀) : M₀.Nonempty := h.2.1

lemma IsDiscreteExponentialAttractor.isCompact {𝒯 V : Type*} [Zero 𝒯] [Preorder 𝒯] [SMul 𝒯 ℝ]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {T : 𝒯} {M₀ : Set V}
    (h : IsDiscreteExponentialAttractor S T M₀) : IsCompact M₀ := h.2.2.1

lemma IsDiscreteExponentialAttractor.image_subset {𝒯 V : Type*} [Zero 𝒯] [Preorder 𝒯] [SMul 𝒯 ℝ]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {T : 𝒯} {M₀ : Set V}
    (h : IsDiscreteExponentialAttractor S T M₀) : S T '' M₀ ⊆ M₀ := h.2.2.2.1

lemma IsDiscreteExponentialAttractor.hasFiniteUpperBoxDim {𝒯 V : Type*} [Zero 𝒯] [Preorder 𝒯]
    [SMul 𝒯 ℝ] [PseudoMetricSpace V] {S : 𝒯 → V → V} {T : 𝒯} {M₀ : Set V}
    (h : IsDiscreteExponentialAttractor S T M₀) : Metric.HasFiniteUpperBoxDim M₀ := h.2.2.2.2.1

lemma IsDiscreteExponentialAttractor.exists_rate {𝒯 V : Type*} [Zero 𝒯] [Preorder 𝒯] [SMul 𝒯 ℝ]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {T : 𝒯} {M₀ : Set V}
    (h : IsDiscreteExponentialAttractor S T M₀) : ∃ ξ > 0, ExponentiallyAttractsAt S ξ M₀ :=
  h.2.2.2.2.2

/-- Explicit finite dimension-bound characterization (`∃ χ ≥ 0, eUpperBoxDim M₀ ≤ χ`) of
`IsDiscreteExponentialAttractor`. -/
theorem isDiscreteExponentialAttractor_iff_exists_dim_bound {𝒯 V : Type*} [Zero 𝒯] [Preorder 𝒯]
    [SMul 𝒯 ℝ] [PseudoMetricSpace V] {S : 𝒯 → V → V} {T : 𝒯} {M₀ : Set V} :
    IsDiscreteExponentialAttractor S T M₀ ↔
      0 < T ∧ M₀.Nonempty ∧ IsCompact M₀ ∧ S T '' M₀ ⊆ M₀ ∧
        (∃ χ ≥ (0 : ℝ), Metric.eUpperBoxDim M₀ ≤ (χ : EReal)) ∧
        ∃ ξ > 0, ExponentiallyAttractsAt S ξ M₀ := by
  rw [isDiscreteExponentialAttractor_iff]
  refine and_congr_right' (and_congr_right' (and_congr_right fun hcomp ↦
    and_congr_right' (and_congr_left' ?_)))
  rw [Metric.hasFiniteUpperBoxDim_iff]
  constructor
  · intro ⟨_, hlt⟩
    exact ⟨Metric.realUpperBoxDim M₀, Metric.realUpperBoxDim_nonneg M₀,
      (Metric.coe_realUpperBoxDim_of_lt_top hlt).ge⟩
  · rintro ⟨χ, _, hle⟩
    exact ⟨hcomp.totallyBounded, hle.trans_lt (EReal.coe_lt_top χ)⟩

/-- Every exponential attractor `M` is a `T`-discrete exponential attractor for every `0 < T`. -/
lemma IsExponentialAttractorSemigroup.isDiscreteExponentialAttractor {𝒯 V : Type*} [Zero 𝒯]
    [Preorder 𝒯] [SMul 𝒯 ℝ] [PseudoMetricSpace V] {S : 𝒯 → V → V} {M : Set V}
    (hM : IsExponentialAttractorSemigroup S M) {T : 𝒯} (hT : 0 < T) :
    IsDiscreteExponentialAttractor S T M :=
  ⟨hT, hM.1, hM.2.1, hM.2.2.1 T, hM.2.2.2.1, hM.2.2.2.2⟩

/-- Every `T`-discrete exponential attractor is a `(k • T)`-discrete exponential attractor for
every positive integer `k > 0`. -/
theorem IsDiscreteExponentialAttractor.isDiscreteExponentialAttractor_nsmul {𝒯 V : Type*}
    [AddCommMonoid 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯] [CanonicallyOrderedAdd 𝒯]
    [SMul 𝒯 ℝ] [PseudoMetricSpace V] {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯}
    {M₀ : Set V} (hM₀ : IsDiscreteExponentialAttractor S T M₀) {k : ℕ} (hk : 0 < k) :
    IsDiscreteExponentialAttractor S (k • T) M₀ := by
  have hkT : 0 < k • T := by
    rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨m, rfl⟩
    rw [succ_nsmul']
    exact add_pos_of_pos_of_nonneg hM₀.pos (zero_le : 0 ≤ m • T)
  have himg : ∀ n : ℕ, (S T)^[n] '' M₀ ⊆ M₀ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Function.iterate_succ', image_comp]
        exact (image_mono ih).trans hM₀.image_subset
  exact ⟨hkT, hM₀.nonempty, hM₀.isCompact, (hS.image_nsmul k T M₀).trans_subset (himg k),
    hM₀.hasFiniteUpperBoxDim, hM₀.exists_rate⟩

/-- Any `T`-discrete exponential attractor `M₀` of an asymptotically closed semigroup `S` on a
metric space induces the global attractor `A = omegaLimit atTop S M₀ ⊆ M₀` of finite upper
box-counting dimension at most `realUpperBoxDim M₀`. -/
theorem IsDiscreteExponentialAttractor.exists_isGlobalAttractorSemigroup_subset {𝒯 V : Type*}
    [AddCommMonoid 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯] [CanonicallyOrderedAdd 𝒯]
    [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [SMulWithZero 𝒯 ℝ] [SMulPosMono 𝒯 ℝ]
    [MetricSpace V] {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S)
    {T : 𝒯} {M₀ : Set V} (hM₀ : IsDiscreteExponentialAttractor S T M₀) :
    IsGlobalAttractorSemigroup S (omegaLimit atTop S M₀) ∧
      omegaLimit atTop S M₀ ⊆ M₀ ∧
      Metric.HasFiniteUpperBoxDim (omegaLimit atTop S M₀) ∧
      Metric.realUpperBoxDim (omegaLimit atTop S M₀) ≤ Metric.realUpperBoxDim M₀ := by
  rcases hM₀.exists_rate with ⟨ξ, hξ, hattr⟩
  have hA : IsGlobalAttractorSemigroup S (omegaLimit atTop S M₀) :=
    isGlobalAttractorSemigroup_omegaLimit_of_isCompact_attractsBoundedSets hS hcl
      hM₀.nonempty hM₀.isCompact (hattr.attractsBoundedSets hξ.le)
  have hsub : omegaLimit atTop S M₀ ⊆ M₀ :=
    hA.subset_of_isCompact_attractsBoundedSets hM₀.isCompact (hattr.attractsBoundedSets hξ.le)
  exact ⟨hA, hsub, hM₀.hasFiniteUpperBoxDim.mono hsub,
    Metric.realUpperBoxDim_mono_of_hasFiniteUpperBoxDim hsub hM₀.hasFiniteUpperBoxDim⟩

/-- Every `Dynamics.Semigroup.IsExponentialAttractor` on `ℝ` induces an
`IsExponentialAttractorSemigroup` on `ℝ≥0`. -/
theorem IsExponentialAttractor.isExponentialAttractorSemigroup_nnreal {V : Type*}
    [PseudoMetricSpace V] {S : ℝ → V → V} {M : Set V} (hM : IsExponentialAttractor S M) :
    IsExponentialAttractorSemigroup (fun t : ℝ≥0 ↦ S t) M := by
  rcases isExponentiallyAttractingSet_iff.mp hM.isExponentiallyAttractingSet with ⟨ω, hω, hattr⟩
  refine ⟨hM.nonempty, hM.isCompact,
    fun t ↦ isForwardInvariant_iff_image_subset.mp hM.isForwardInvariant t.coe_nonneg,
    hM.hasFiniteUpperBoxDim, ω / 2, half_pos hω, fun G hG ↦ ?_⟩
  rcases exponentiallyAttractsAtRate_iff.mp (hattr G hG) with ⟨C, hC, hle⟩
  have hlim : Tendsto (fun t : ℝ≥0 ↦ ENNReal.ofReal (C * Real.exp (-(ω / 2) * (t : ℝ))))
      atTop (𝓝 0) := by
    have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
    exact h0 ▸ ((ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_const_mul_exp_neg_mul_atTop_nhds_zero (half_pos hω) C)).comp
        (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun t ↦ ?_
  have hsmul : t • (1 : ℝ) = (t : ℝ) := by simp [NNReal.smul_def]
  rw [hsmul]
  refine (mul_le_mul_of_nonneg_left (hle t.coe_nonneg) zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  calc Real.exp (ω / 2 * (t : ℝ)) * (C * Real.exp (-ω * (t : ℝ)))
    _ = C * (Real.exp (ω / 2 * (t : ℝ)) * Real.exp (-ω * (t : ℝ))) := by ring
    _ = C * Real.exp (-(ω / 2) * (t : ℝ)) := by rw [← Real.exp_add]; congr 2; ring

/-- Equivalence between `IsExponentialAttractorSemigroup` on `ℝ≥0` and
`Dynamics.Semigroup.IsExponentialAttractor` on `ℝ` when bounded sets have bounded trajectories on
compact time intervals `[0, T]`. -/
theorem isExponentialAttractorSemigroup_nnreal_iff_isExponentialAttractor {V : Type*}
    [PseudoMetricSpace V] {S : ℝ → V → V} {M : Set V}
    (hbdd : ∀ D : Set V, IsBounded D → ∀ T ≥ 0, IsBounded (⋃ t ∈ Icc (0 : ℝ) T, S t '' D)) :
    IsExponentialAttractorSemigroup (fun t : ℝ≥0 ↦ S t) M ↔ IsExponentialAttractor S M := by
  refine ⟨fun hM ↦ ?_, fun hM ↦ IsExponentialAttractor.isExponentialAttractorSemigroup_nnreal hM⟩
  rcases hM with ⟨hM_ne, hM_comp, hM_inv, hM_dim, ξ, hξ, hattr⟩
  refine ⟨hM_comp, hM_ne, hM_dim,
    isForwardInvariant_iff_image_subset.mpr fun t ht ↦ hM_inv ⟨t, ht⟩,
    isExponentiallyAttractingSet_iff.mpr ⟨ξ, hξ, fun D hD ↦ ?_⟩⟩
  have hev := (ENNReal.tendsto_nhds_zero.mp (hattr D hD)) (ENNReal.ofReal 1) (by simp)
  rcases eventually_atTop.mp hev with ⟨T₀, hT₀⟩
  let U : Set V := ⋃ t ∈ Icc (0 : ℝ) T₀, S t '' D
  have hU_bdd : IsBounded U := hbdd D hD T₀ T₀.coe_nonneg
  let C : ℝ := max 1 (Metric.diam (U ∪ M) * Real.exp (ξ * (T₀ : ℝ)))
  refine exponentiallyAttractsAtRate_iff.mpr ⟨C, le_trans zero_le_one (le_max_left _ _),
    fun t ht ↦ ?_⟩
  rcases le_or_gt (T₀ : ℝ) t with ht_ge | ht_lt
  · have h1 : ENNReal.ofReal (Real.exp (ξ * ((⟨t, ht⟩ : ℝ≥0) • (1 : ℝ)))) *
        Metric.hausdorffESemidist (S t '' D) M ≤ ENNReal.ofReal 1 :=
      hT₀ ⟨t, ht⟩ ht_ge
    have hsmul : (⟨t, ht⟩ : ℝ≥0) • (1 : ℝ) = t := by simp
    rw [hsmul] at h1
    have hfin : Metric.hausdorffESemidist (S t '' D) M ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at h1
      exact ENNReal.ofReal_ne_top (top_unique h1)
    rw [← Metric.ofReal_hausdorffSemidist_of_ne_top hfin] at h1 ⊢
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : Metric.hausdorffSemidist (S t '' D) M ≤ Real.exp (-ξ * t) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-ξ * t)).le
      rw [← mul_assoc, ← Real.exp_add, show -ξ * t + ξ * t = 0 by ring, Real.exp_zero,
        one_mul, mul_one] at hmul
      exact hmul
    exact h2.trans (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 _) (Real.exp_pos _).le)
  · have hsub : S t '' D ⊆ U := subset_biUnion_of_mem (u := fun s ↦ S s '' D) ⟨ht, ht_lt.le⟩
    have hfin_bdd : IsBounded (S t '' D) := hU_bdd.subset hsub
    rw [← Metric.ofReal_hausdorffSemidist hfin_bdd hM_ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd : Metric.hausdorffSemidist (S t '' D) M ≤ Metric.diam (U ∪ M) :=
      (Metric.hausdorffSemidist_mono_left hsub hU_bdd).trans
        (Metric.hausdorffSemidist_le_diam hU_bdd hM_ne hM_comp.isBounded)
    calc Metric.hausdorffSemidist (S t '' D) M
      _ ≤ Metric.diam (U ∪ M) * (Real.exp (ξ * t) * Real.exp (-ξ * t)) := by
          rw [← Real.exp_add, show ξ * t + -ξ * t = 0 by ring, Real.exp_zero, mul_one]; exact hd
      _ ≤ (Metric.diam (U ∪ M) * Real.exp (ξ * (T₀ : ℝ))) * Real.exp (-ξ * t) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_lt.le hξ.le)) Metric.diam_nonneg)
            (Real.exp_pos _).le
      _ ≤ C * Real.exp (-ξ * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end DiscreteExponentialAttractorDefs

end Papers.arxiv_2506_10388
