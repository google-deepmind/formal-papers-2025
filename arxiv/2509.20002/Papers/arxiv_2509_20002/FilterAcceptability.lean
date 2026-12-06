module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, M. Manskova, "Norms of partial
   sums operators for a basis with respect to a filter", arXiv:2509.20002 (v1),
   https://arxiv.org/abs/2509.20002v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.Summable
public import Papers.arxiv_2509_20002.WeakStarAcceptable
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.PSeries
import Papers.arxiv_2509_20002.LpAcceptability
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Weak-Star Filter Acceptability and `(F, p)`-Admissibility

Formalization of Section 3 of V. Kadets and M. Manskova, *Norms of partial sums operators for a
basis with respect to a filter* (`arXiv:2509.20002` (v1),
`Norms_partial_sums_for_F-basis.tex`): the stationary convergence
characterization for filters on `ℕ`, `(w^*, E^*, F)`-acceptable
sequences, `(F, p)`-admissible sequences,
universal `ℓ₁`-admissibility on real Banach spaces, complete `ℓ₁` and
`c₀`-dual characterizations, separable Hilbert
space characterization, `ℓ_p` sufficiency and Gaussian necessity for
`1 < p < 2`, and concrete witnesses on `ℓ₁`, `ℓ₂`, and `ℓ_{3/2}` for
`Filter.cofinite` and `Filter.summableFilter`.

## Main declarations

- `Papers.arxiv_2509_20002.tendsto_isPositiveSet_tfae`,
  `Papers.arxiv_2509_20002.tendsto_isPositiveSet_free_tfae`: stationary convergence
  characterizations for arbitrary and free filters on `ℕ`.
- `Papers.arxiv_2509_20002.IsWeakStarFilterAcceptable`,
  `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_def`,
  `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_iff`,
  `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_iff_forall_tendsto`,
  `Papers.arxiv_2509_20002.IsWeakStarFilterAcceptable.mono_filter`,
  `Papers.arxiv_2509_20002.IsWeakStarFilterAcceptable.isWeakStarAcceptable`,
  `Papers.arxiv_2509_20002.IsWeakStarFilterAcceptable.isWeakStarAcceptable_nat_nth`:
  `(w^*, E^*, F)`-acceptability and its basic stability properties.
- `Papers.arxiv_2509_20002.IsPAdmissible`, `Papers.arxiv_2509_20002.isPAdmissible_def`,
  `Papers.arxiv_2509_20002.isPAdmissible_iff`,
  `Papers.arxiv_2509_20002.isPAdmissible_one_iff`,
  `Papers.arxiv_2509_20002.isPAdmissible_two_iff`,
  `Papers.arxiv_2509_20002.IsPAdmissible.mono_filter`,
  `Papers.arxiv_2509_20002.isPAdmissible_iff_nat_nth`,
  `Papers.arxiv_2509_20002.isPAdmissible_iff_le_summableFilter`: `(F, p)`-admissibility and its
  equivalence with `Nat.nth` subseries divergence and `Filter.summableFilter` refinement.
- `Papers.arxiv_2509_20002.not_summable_inv_of_isWeakStarFilterAcceptable`,
  `Papers.arxiv_2509_20002.isPAdmissible_one_of_isWeakStarFilterAcceptable`: universal
  `(F, 1)`-admissibility of `(w^*, E^*, F)`-acceptable sequences in any real Banach space.
- `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_lp_one_tfae`,
  `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_lp_one_iff_isPAdmissible`: 4-way TFAE
  characterization of `(w^*, ℓ₁^*, F)`-acceptability.
- `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_iff_isPAdmissible_one_of_embedding_c0`:
  equivalence of `(w^*, E^*, F)`-acceptability and `(F, 1)`-admissibility whenever `C₀(ℕ, ℝ)`
  embeds isomorphically into `StrongDual ℝ E`.
- `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_hilbert_tfae`,
  `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_hilbert_iff`,
  `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_lp_two_iff_isPAdmissible`: complete
  `(F, 2)`-admissibility characterization on separable infinite-dimensional real Hilbert spaces and
  `ℓ₂`.
- `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_lp_of_isPAdmissible`,
  `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_lp_ofReal_of_isPAdmissible`,
  `Papers.arxiv_2509_20002.isPAdmissible_of_isWeakStarFilterAcceptable_lp`,
  `Papers.arxiv_2509_20002.isPAdmissible_of_isWeakStarFilterAcceptable_lp_ofReal`,
  `Papers.arxiv_2509_20002.lp_filterAcceptability_bounds`,
  `Papers.arxiv_2509_20002.lp_filterAcceptability_bounds_ofReal`: general-exponent `ℓ_p`
  sufficiency (`1 ≤ p < ∞`), Shkarin's Gaussian necessity (`1 < p < 2`, `1 ≤ s < p`), and the
  combined `1 < p < 2` bounds.
- Concrete positive, negative, and separation witnesses on `ℓ₁`, `ℓ₂`, and `ℓ_{3/2}` with
  `Filter.cofinite` and `Filter.summableFilter`.

## Source correspondence

`Norms_partial_sums_for_F-basis.tex` (Section 3):
- `\label{stationary-thm}`: `Papers.arxiv_2509_20002.tendsto_isPositiveSet_tfae`,
  `Papers.arxiv_2509_20002.tendsto_isPositiveSet_free_tfae`.
- `\label{def-w*-F-accept}`: `Papers.arxiv_2509_20002.IsWeakStarFilterAcceptable`.
- `\label{thmA(gener)}`: `Papers.arxiv_2509_20002.not_summable_inv_of_isWeakStarFilterAcceptable`,
  `Papers.arxiv_2509_20002.isPAdmissible_one_of_isWeakStarFilterAcceptable`.
- `\label{thmA(ellinf)}`: `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_lp_one_tfae`,
  `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_lp_one_iff_isPAdmissible`.
- `\label{remthmA(ellinf)}`:
  `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_iff_isPAdmissible_one_of_embedding_c0`.
- `\label{thmA(H)}`: `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_hilbert_tfae`,
  `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_hilbert_iff`,
  `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_lp_two_iff_isPAdmissible`.
- `\label{theorE*=ell_pforF}`:
  `Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_lp_of_isPAdmissible`,
  `Papers.arxiv_2509_20002.isPAdmissible_of_isWeakStarFilterAcceptable_lp`,
  `Papers.arxiv_2509_20002.lp_filterAcceptability_bounds`.
- `\label{def-p-admis}`: `Papers.arxiv_2509_20002.IsPAdmissible`.
-/

@[expose] public section

namespace Papers.arxiv_2509_20002

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace Real

/-! ### 1. Stationary convergence for filters on `ℕ` and enumeration helpers -/

section StationaryFree

private noncomputable def natNthEquiv {I : Set ℕ} (hI : I.Infinite) : ℕ ≃ ↥I :=
  Equiv.ofBijective (fun k ↦ ⟨Nat.nth (· ∈ I) k, Nat.nth_mem_of_infinite hI k⟩)
    ⟨fun _ _ h ↦ (Nat.nth_strictMono hI).injective (congrArg Subtype.val h),
     fun ⟨n, hn⟩ ↦ by
       have hI' : (Set.ofPred (fun m : ℕ ↦ m ∈ I)).Infinite := hI
       have hmem : n ∈ Set.range (Nat.nth (· ∈ I)) := by
         rw [Nat.range_nth_of_infinite hI']
         exact hn
       obtain ⟨k, hk⟩ := hmem
       exact ⟨k, Subtype.ext hk⟩⟩

private lemma summable_subtype_iff_nat_nth {I : Set ℕ} (hI : I.Infinite) (f : ℕ → ℝ) :
    Summable (fun n : ↥I ↦ f n) ↔ Summable (fun k : ℕ ↦ f (Nat.nth (· ∈ I) k)) :=
  (natNthEquiv hI).summable_iff.symm

/-- **Stationary convergence characterization for arbitrary filters on `ℕ`**: for any filter `F`
on `ℕ` and map `seq : ℕ → X` into a topological space `X`, convergence along `F` is equivalent to
trace convergence on all `F`-positive sets and cluster points on `Filter.principal I` for all
`F`-positive sets `I`. -/
theorem tendsto_isPositiveSet_tfae {X : Type*} [TopologicalSpace X] {F : Filter ℕ}
    {seq : ℕ → X} {x : X} :
    List.TFAE
      [Filter.Tendsto seq F (𝓝 x),
       ∀ I : Set ℕ, F.IsPositiveSet I → Filter.Tendsto seq (F ⊓ Filter.principal I) (𝓝 x),
       ∀ I : Set ℕ, F.IsPositiveSet I → ClusterPt x (Filter.map seq (Filter.principal I))] :=
  Filter.tendsto_isPositiveSet_tfae

/-- **Cascales–Kadets–Leonov–Aviles Stationary Convergence Theorem for free filters on `ℕ`**: for a
free filter `F` on `ℕ` and any map `seq : ℕ → X` into a topological space `X`, convergence along
`F` is equivalent to trace convergence on all `F`-positive sets, cluster points on
`Filter.principal I`, cluster points on `Filter.atTop ⊓ Filter.principal I`, and cluster points of
the increasing subsequence `seq ∘ Nat.nth (· ∈ I)` along `Filter.atTop`. -/
theorem tendsto_isPositiveSet_free_tfae {X : Type*} [TopologicalSpace X] {F : Filter ℕ}
    (hF : F.IsFree) {seq : ℕ → X} {x : X} :
    List.TFAE
      [Filter.Tendsto seq F (𝓝 x),
       ∀ I : Set ℕ, F.IsPositiveSet I → Filter.Tendsto seq (F ⊓ Filter.principal I) (𝓝 x),
       ∀ I : Set ℕ, F.IsPositiveSet I → ClusterPt x (Filter.map seq (Filter.principal I)),
       ∀ I : Set ℕ, F.IsPositiveSet I →
         ClusterPt x (Filter.map seq (Filter.atTop ⊓ Filter.principal I)),
       ∀ I : Set ℕ, F.IsPositiveSet I →
         ClusterPt x (Filter.map (seq ∘ Nat.nth (· ∈ I)) Filter.atTop)] := by
  have h1 := Filter.tendsto_isPositiveSet_tfae (F := F) (seq := seq) (x := x)
  have h2 := Filter.tendsto_isPositiveSet_atTop_tfae hF.le_atTop (seq := seq) (x := x)
  tfae_have 1 → 2 := (h1.out 1 2).mp
  tfae_have 2 → 3 := fun h ↦ (h1.out 1 3).mp ((h1.out 1 2).mpr h)
  tfae_have 3 → 4 := fun h ↦ (h2.out 1 3).mp ((h1.out 1 3).mpr h)
  tfae_have 4 → 5 := fun h ↦ (h2.out 1 4).mp ((h2.out 1 3).mpr h)
  tfae_have 5 → 1 := (h2.out 1 4).mpr
  tfae_finish

end StationaryFree

/-! ### 2. `(w^*, E^*, F)`-acceptability and `(F, p)`-admissibility -/

section BasicDefs

/-- A sequence of positive reals `a : ℕ → ℝ` is **`(w^*, E^*, F)`-acceptable** if there exists
`x : ℕ → StrongDual ℝ E` with `‖x n‖ = a n` for all `n` such that `x n → 0` along `F` in the
weak-star topology `WeakDual ℝ E`. -/
def IsWeakStarFilterAcceptable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Filter ℕ) (a : ℕ → ℝ) : Prop :=
  (∀ n, 0 < a n) ∧ ∃ x : ℕ → StrongDual ℝ E, (∀ n, ‖x n‖ = a n) ∧
    Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (x n)) F (𝓝 (0 : WeakDual ℝ E))

/-- Definitional unfolding of `Papers.arxiv_2509_20002.IsWeakStarFilterAcceptable`. -/
lemma isWeakStarFilterAcceptable_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Filter ℕ) (a : ℕ → ℝ) :
    IsWeakStarFilterAcceptable E F a = ((∀ n, 0 < a n) ∧ ∃ x : ℕ → StrongDual ℝ E,
      (∀ n, ‖x n‖ = a n) ∧
        Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (x n)) F (𝓝 (0 : WeakDual ℝ E))) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2509_20002.IsWeakStarFilterAcceptable`. -/
@[simp, grind =]
lemma isWeakStarFilterAcceptable_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Filter ℕ} {a : ℕ → ℝ} :
    IsWeakStarFilterAcceptable E F a ↔ (∀ n, 0 < a n) ∧ ∃ x : ℕ → StrongDual ℝ E,
      (∀ n, ‖x n‖ = a n) ∧
        Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (x n)) F (𝓝 (0 : WeakDual ℝ E)) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2509_20002.IsWeakStarFilterAcceptable` by pointwise
evaluation convergence `x n v → 0` along `F` for every `v : E`. -/
theorem isWeakStarFilterAcceptable_iff_forall_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Filter ℕ} {a : ℕ → ℝ} :
    IsWeakStarFilterAcceptable E F a ↔ (∀ n, 0 < a n) ∧ ∃ x : ℕ → StrongDual ℝ E,
      (∀ n, ‖x n‖ = a n) ∧ ∀ v : E, Filter.Tendsto (fun n ↦ x n v) F (𝓝 0) := by
  rw [isWeakStarFilterAcceptable_iff]
  refine and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  exact forall_congr' fun _ ↦ Iff.rfl

/-- Filter monotonicity for `(w^*, E^*, F)`-acceptability: passing to a finer filter `G ≤ F`
preserves acceptability. -/
theorem IsWeakStarFilterAcceptable.mono_filter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F G : Filter ℕ} {a : ℕ → ℝ}
    (h : IsWeakStarFilterAcceptable E F a) (hGF : G ≤ F) :
    IsWeakStarFilterAcceptable E G a := by
  obtain ⟨ha, x, hx_norm, hx_tend⟩ := isWeakStarFilterAcceptable_iff.mp h
  exact isWeakStarFilterAcceptable_iff.mpr ⟨ha, x, hx_norm, hx_tend.mono_left hGF⟩

/-- For a free filter `F`, every `(w^*, E^*, F)`-acceptable sequence is `(w^*, E^*)`-acceptable. -/
theorem IsWeakStarFilterAcceptable.isWeakStarAcceptable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Filter ℕ} {a : ℕ → ℝ}
    (h : IsWeakStarFilterAcceptable E F a) (hF : F.IsFree) :
    IsWeakStarAcceptable E a := by
  obtain ⟨ha, x, hx_norm, hx_tend⟩ := isWeakStarFilterAcceptable_iff.mp h
  have : F.NeBot := hF.neBot
  exact isWeakStarAcceptable_iff.mpr
    ⟨ha, x, hx_norm, hx_tend.mapClusterPt.mono (Filter.map_mono hF.le_atTop)⟩

/-- For a free filter `F` and an `F`-positive set `I`, the increasing subsequence
`a ∘ Nat.nth (· ∈ I)` of a `(w^*, E^*, F)`-acceptable sequence `a` is `(w^*, E^*)`-acceptable. -/
theorem IsWeakStarFilterAcceptable.isWeakStarAcceptable_nat_nth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Filter ℕ} {a : ℕ → ℝ}
    (h : IsWeakStarFilterAcceptable E F a) (hF : F.IsFree) {I : Set ℕ} (hI : F.IsPositiveSet I) :
    IsWeakStarAcceptable E (a ∘ Nat.nth (· ∈ I)) := by
  obtain ⟨ha, x, hx_norm, hx_tend⟩ := isWeakStarFilterAcceptable_iff.mp h
  have hcl :=
    (Filter.tendsto_iff_forall_isPositiveSet_clusterPt_nat_nth hF.le_atTop).mp hx_tend I hI
  exact isWeakStarAcceptable_iff.mpr
    ⟨fun k ↦ ha _, fun k ↦ x (Nat.nth (· ∈ I) k), fun k ↦ hx_norm _, hcl⟩

/-- A sequence of positive reals `a : ℕ → ℝ` is **`(F, p)`-admissible**
if for every `F`-positive set `I`, the subseries `∑_{n ∈ I} (a n) ^ (-p)` diverges. -/
def IsPAdmissible (F : Filter ℕ) (p : ℝ) (a : ℕ → ℝ) : Prop :=
  (∀ n, 0 < a n) ∧ ∀ I : Set ℕ, F.IsPositiveSet I → ¬ Summable (fun n : ↥I ↦ (a n) ^ (-p))

/-- Definitional unfolding of `Papers.arxiv_2509_20002.IsPAdmissible`. -/
lemma isPAdmissible_def (F : Filter ℕ) (p : ℝ) (a : ℕ → ℝ) :
    IsPAdmissible F p a = ((∀ n, 0 < a n) ∧
      ∀ I : Set ℕ, F.IsPositiveSet I → ¬ Summable (fun n : ↥I ↦ (a n) ^ (-p))) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2509_20002.IsPAdmissible`. -/
@[simp, grind =]
lemma isPAdmissible_iff {F : Filter ℕ} {p : ℝ} {a : ℕ → ℝ} :
    IsPAdmissible F p a ↔ (∀ n, 0 < a n) ∧
      ∀ I : Set ℕ, F.IsPositiveSet I → ¬ Summable (fun n : ↥I ↦ (a n) ^ (-p)) :=
  Iff.rfl

/-- Specialization of `Papers.arxiv_2509_20002.IsPAdmissible` at exponent `p = 1` via
`(a n)⁻¹`. -/
theorem isPAdmissible_one_iff {F : Filter ℕ} {a : ℕ → ℝ} :
    IsPAdmissible F 1 a ↔ (∀ n, 0 < a n) ∧
      ∀ I : Set ℕ, F.IsPositiveSet I → ¬ Summable (fun n : ↥I ↦ (a n)⁻¹) := by
  simp [Real.rpow_neg_one]

/-- Specialization of `Papers.arxiv_2509_20002.IsPAdmissible` at exponent `p = 2` via
`((a n) ^ 2)⁻¹`. -/
theorem isPAdmissible_two_iff {F : Filter ℕ} {a : ℕ → ℝ} :
    IsPAdmissible F 2 a ↔ (∀ n, 0 < a n) ∧
      ∀ I : Set ℕ, F.IsPositiveSet I → ¬ Summable (fun n : ↥I ↦ ((a n) ^ 2)⁻¹) := by
  rw [isPAdmissible_iff]
  refine and_congr_right fun ha ↦ forall₂_congr fun I _ ↦ not_congr <| summable_congr fun n ↦ ?_
  rw [Real.rpow_neg (ha n).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Filter monotonicity for `(F, p)`-admissibility: passing to a finer filter `G ≤ F` preserves
admissibility. -/
theorem IsPAdmissible.mono_filter {F G : Filter ℕ} {p : ℝ} {a : ℕ → ℝ}
    (h : IsPAdmissible F p a) (hGF : G ≤ F) :
    IsPAdmissible G p a :=
  ⟨h.1, fun _ hI ↦ h.2 _ (hI.of_le hGF)⟩

/-- Characterization of `(F, p)`-admissibility for a free filter `F` via increasing enumerations
`Nat.nth (· ∈ I)`. -/
theorem isPAdmissible_iff_nat_nth {F : Filter ℕ} (hF : F.IsFree) {p : ℝ} {a : ℕ → ℝ} :
    IsPAdmissible F p a ↔ (∀ n, 0 < a n) ∧
      ∀ I : Set ℕ, F.IsPositiveSet I →
        ¬ Summable (fun k : ℕ ↦ (a (Nat.nth (· ∈ I) k)) ^ (-p)) := by
  rw [isPAdmissible_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun I hI ↦ not_congr ?_
  exact summable_subtype_iff_nat_nth (hF.isPositiveSet_infinite hI) (fun n ↦ (a n) ^ (-p))

/-- Characterization of `(F, p)`-admissibility in terms of `Filter.summableFilter`: `a` is
`(F, p)`-admissible iff `a > 0` everywhere and `F ≤ Filter.summableFilter (fun n ↦ (a n) ^ (-p))`.
-/
theorem isPAdmissible_iff_le_summableFilter {F : Filter ℕ} {p : ℝ} {a : ℕ → ℝ} :
    IsPAdmissible F p a ↔
      (∀ n, 0 < a n) ∧ F ≤ Filter.summableFilter (fun n ↦ (a n) ^ (-p)) := by
  rw [isPAdmissible_iff, Filter.le_summableFilter_iff]

end BasicDefs

/-! ### 3. Universal `ℓ₁`-obstruction, `ℓ₁` characterization, and `c₀` embedding -/

section BanachAndL1

/-- **Universal `(F, 1)`-admissibility obstruction**: for every real
Banach space `E` and every free filter `F` on `ℕ`, any `(w^*, E^*, F)`-acceptable sequence `a`
satisfies `¬ Summable (fun n : ↥I ↦ (a n)⁻¹)` on every `F`-positive set `I`. -/
theorem not_summable_inv_of_isWeakStarFilterAcceptable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : Filter ℕ} (hF : F.IsFree) {a : ℕ → ℝ}
    (h : IsWeakStarFilterAcceptable E F a) {I : Set ℕ} (hI : F.IsPositiveSet I) :
    ¬ Summable (fun n : ↥I ↦ (a n)⁻¹) := by
  have hsub : IsWeakStarAcceptable E (a ∘ Nat.nth (· ∈ I)) :=
    h.isWeakStarAcceptable_nat_nth hF hI
  have hdiv := Papers.arxiv_2509_20002.not_summable_inv_of_isWeakStarAcceptable hsub
  dsimp only [Function.comp_apply] at hdiv
  rwa [← summable_subtype_iff_nat_nth (hF.isPositiveSet_infinite hI) (fun n ↦ (a n)⁻¹)] at hdiv

/-- **Universal `(F, 1)`-admissibility**: on any real Banach space `E` and
free filter `F`, every `(w^*, E^*, F)`-acceptable sequence is `(F, 1)`-admissible. -/
theorem isPAdmissible_one_of_isWeakStarFilterAcceptable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : Filter ℕ} (hF : F.IsFree) {a : ℕ → ℝ}
    (h : IsWeakStarFilterAcceptable E F a) :
    IsPAdmissible F 1 a :=
  isPAdmissible_one_iff.mpr
    ⟨h.1, fun _ hI ↦ not_summable_inv_of_isWeakStarFilterAcceptable hF h hI⟩

/-- **Complete characterization of `(w^*, ℓ₁^*, F)`-acceptability**:
for a free filter `F` on `ℕ` and positive reals `a : ℕ → ℝ`, the following are equivalent:
1. `a` is `(w^*, ℓ₁^*, F)`-acceptable;
2. `a n • e n → 0` along `F` in the weak-star topology `WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)`;
3. for every `F`-positive set `I`, `0` is a weak-star cluster point of `a n • e n` along
   `Filter.atTop ⊓ Filter.principal I`;
4. for every `F`-positive set `I`, `∑_{n ∈ I} (a n)⁻¹` diverges. -/
theorem isWeakStarFilterAcceptable_lp_one_tfae {F : Filter ℕ} (hF : F.IsFree) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) :
    List.TFAE
      [IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) 1) F a,
       Filter.Tendsto (fun n ↦ StrongDual.toWeakDual
         (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top (a n • lp.single ∞ n (1 : ℝ)))) F (𝓝 0),
       ∀ I : Set ℕ, F.IsPositiveSet I →
         ClusterPt (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
           (Filter.map (fun n ↦ StrongDual.toWeakDual
             (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top (a n • lp.single ∞ n (1 : ℝ))))
             (Filter.atTop ⊓ Filter.principal I)),
       ∀ I : Set ℕ, F.IsPositiveSet I → ¬ Summable (fun n : ↥I ↦ (a n)⁻¹)] := by
  tfae_have 1 → 4 := fun h I hI ↦ not_summable_inv_of_isWeakStarFilterAcceptable hF h hI
  tfae_have 4 → 3 := fun hdiv I hI ↦ by
    have hI_inf : I.Infinite := hF.isPositiveSet_infinite hI
    let φ : ℕ → ℕ := Nat.nth (· ∈ I)
    have hφ_inj : Function.Injective φ := (Nat.nth_strictMono hI_inf).injective
    let g : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := fun k ↦
      lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top (lp.single ∞ (φ k) (1 : ℝ))
    have hA : ∃ C : ℝ, 0 < C ∧ ∀ x : lp (fun _ : ℕ ↦ ℝ) 1,
        Summable (fun m ↦ |g m x|) ∧ ∑' m, |g m x| ≤ C * ‖x‖ := by
      refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
      have hgm : ∀ m, |g m x| = ‖x (φ m)‖ := fun m ↦ by
        simp only [g, lp.dualEquiv_apply, lp.single_apply, Pi.single_apply, ite_mul, one_mul,
          zero_mul, tsum_ite_eq, Real.norm_eq_abs]
      have hhas := lp.hasSum_norm_one x
      have hcomp : Summable (fun m ↦ ‖x (φ m)‖) := hhas.summable.comp_injective hφ_inj
      simp_rw [hgm]
      refine ⟨hcomp, ?_⟩
      rw [one_mul, ← hhas.tsum_eq]
      refine hcomp.tsum_le_of_sum_le fun s ↦ ?_
      have hsum_eq : ∑ m ∈ s, ‖x (φ m)‖ = ∑ i ∈ s.image φ, ‖x i‖ := by
        symm
        exact Finset.sum_image fun _ _ _ _ h ↦ hφ_inj h
      rw [hsum_eq]
      exact hhas.summable.sum_le_tsum (s.image φ) fun _ _ ↦ norm_nonneg _
    have hdiv_φ : ¬ Summable (fun k ↦ (a (φ k))⁻¹) := fun hsum ↦
      hdiv I hI ((summable_subtype_iff_nat_nth hI_inf (fun n ↦ (a n)⁻¹)).mpr hsum)
    have hcl := clusterPt_zero_smul_of_tsum_abs_le g hA (a ∘ φ) (fun k ↦ ha (φ k)) hdiv_φ
    rw [← Filter.map_nat_nth_atTop_eq_inf_principal hI_inf, Filter.map_map]
    simpa only [Function.comp_def, g, map_smul] using hcl
  tfae_have 3 → 2 :=
    (Filter.tendsto_iff_forall_isPositiveSet_clusterPt_atTop_inf_principal hF.le_atTop).mpr
  tfae_have 2 → 1 := fun htend ↦ by
    refine isWeakStarFilterAcceptable_iff.mpr ⟨ha, _, fun n ↦ ?_, htend⟩
    rw [(lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).norm_map, norm_smul,
      Real.norm_of_nonneg (ha n).le, lp.norm_single (by simp : (0 : ℝ≥0∞) < ∞), norm_one, mul_one]
  tfae_finish

/-- Equivalence of `(w^*, ℓ₁^*, F)`-acceptability and `(F, 1)`-admissibility. -/
theorem isWeakStarFilterAcceptable_lp_one_iff_isPAdmissible {F : Filter ℕ} (hF : F.IsFree)
    {a : ℕ → ℝ} :
    IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) 1) F a ↔ IsPAdmissible F 1 a :=
  ⟨isPAdmissible_one_of_isWeakStarFilterAcceptable hF, fun hadm ↦
    ((isWeakStarFilterAcceptable_lp_one_tfae hF a hadm.1).out 1 4).mpr
      ((isPAdmissible_one_iff.mp hadm).2)⟩

/-- **Characterization under an isomorphic `c₀`-embedding into `E^*`**:
for any real Banach space `E` and free filter `F` on `ℕ`, if `ZeroAtInftyContinuousMap ℕ ℝ` embeds
isomorphically into `StrongDual ℝ E`, then `(w^*, E^*, F)`-acceptability coincides with
`(F, 1)`-admissibility. -/
theorem isWeakStarFilterAcceptable_iff_isPAdmissible_one_of_embedding_c0 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : Filter ℕ} (hF : F.IsFree)
    (T : ZeroAtInftyContinuousMap ℕ ℝ →L[ℝ] StrongDual ℝ E)
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ f : ZeroAtInftyContinuousMap ℕ ℝ, c * ‖f‖ ≤ ‖T f‖)
    {a : ℕ → ℝ} :
    IsWeakStarFilterAcceptable E F a ↔ IsPAdmissible F 1 a := by
  refine ⟨isPAdmissible_one_of_isWeakStarFilterAcceptable hF, fun hadm ↦ ?_⟩
  obtain ⟨ha, hdiv⟩ := isPAdmissible_one_iff.mp hadm
  obtain ⟨c, hc_pos, hc_le⟩ := hT
  let g : ℕ → StrongDual ℝ E := fun n ↦ T (ZeroAtInftyContinuousMap.single n (1 : ℝ))
  have hg_low : ∀ n, c ≤ ‖g n‖ := fun n ↦ by
    have h1 := hc_le (ZeroAtInftyContinuousMap.single n (1 : ℝ))
    simpa [g, ZeroAtInftyContinuousMap.norm_single] using h1
  have hg_pos : ∀ n, 0 < ‖g n‖ := fun n ↦ lt_of_lt_of_le hc_pos (hg_low n)
  let x : ℕ → StrongDual ℝ E := fun n ↦ (a n / ‖g n‖) • g n
  refine isWeakStarFilterAcceptable_iff.mpr ⟨ha, x, fun n ↦ ?_, ?_⟩
  · dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg (div_pos (ha n) (hg_pos n)).le,
      div_mul_cancel₀ _ (hg_pos n).ne']
  · refine (Filter.tendsto_iff_forall_isPositiveSet_clusterPt_nat_nth hF.le_atTop).mpr
      fun I hI ↦ ?_
    have hI_inf : I.Infinite := hF.isPositiveSet_infinite hI
    let φ : ℕ → ℕ := Nat.nth (· ∈ I)
    have hφ_inj : Function.Injective φ := (Nat.nth_strictMono hI_inf).injective
    let g' : ℕ → StrongDual ℝ E := fun k ↦ g (φ k)
    let b : ℕ → ℝ := fun k ↦ a (φ k) / ‖g (φ k)‖
    have hb_pos : ∀ k, 0 < b k := fun k ↦ div_pos (ha (φ k)) (hg_pos (φ k))
    have hdiv_b : ¬ Summable (fun k ↦ (b k)⁻¹) := by
      intro hsum_b
      have hle : ∀ k, c * (a (φ k))⁻¹ ≤ (b k)⁻¹ := fun k ↦ by
        dsimp only [b]
        rw [inv_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hg_low (φ k)) (inv_pos.mpr (ha (φ k))).le
      have hsum_c : Summable (fun k ↦ c * (a (φ k))⁻¹) :=
        hsum_b.of_nonneg_of_le (fun k ↦ mul_nonneg hc_pos.le (inv_pos.mpr (ha (φ k))).le) hle
      have hsum_a : Summable (fun k ↦ (a (φ k))⁻¹) := by
        simpa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne'] using hsum_c.mul_left c⁻¹
      rw [← summable_subtype_iff_nat_nth hI_inf (fun n ↦ (a n)⁻¹)] at hsum_a
      exact hdiv I hI hsum_a
    have hA : ∃ C : ℝ, 0 < C ∧ ∀ v : E,
        Summable (fun m ↦ |g' m v|) ∧ ∑' m, |g' m v| ≤ C * ‖v‖ := by
      refine ⟨max ‖T‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun v ↦ ?_⟩
      have hfin_le : ∀ s : Finset ℕ, ∑ m ∈ s, |g' m v| ≤ max ‖T‖ 1 * ‖v‖ := fun s ↦ by
        let ψ : ℕ → ℝ := fun i ↦ if 0 ≤ g i v then 1 else -1
        let f_s : ZeroAtInftyContinuousMap ℕ ℝ :=
          ∑ i ∈ s.image φ, ZeroAtInftyContinuousMap.single i (ψ i)
        have hf_eq : f_s = ∑ m ∈ s, ZeroAtInftyContinuousMap.single (φ m) (ψ (φ m)) := by
          dsimp only [f_s]
          exact Finset.sum_image fun _ _ _ _ h ↦ hφ_inj h
        have hf_norm : ‖f_s‖ ≤ 1 := by
          rw [← coe_nnNorm]
          have hnn : ‖f_s‖₊ ≤ 1 := by
            dsimp only [f_s]
            rw [ZeroAtInftyContinuousMap.nnnorm_sum_single]
            refine Finset.sup_le fun i _ ↦ ?_
            dsimp only [ψ]
            split_ifs <;> simp
          exact_mod_cast hnn
        have hTf_val : (T f_s) v = ∑ m ∈ s, |g' m v| := by
          rw [hf_eq, map_sum]
          simp only [FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← ZeroAtInftyContinuousMap.smul_single_one, map_smul, smul_apply, smul_eq_mul]
          change ψ (φ m) * g' m v = |g' m v|
          dsimp only [ψ, g']
          split_ifs with h0
          · rw [one_mul, abs_of_nonneg h0]
          · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
        calc ∑ m ∈ s, |g' m v| = (T f_s) v := hTf_val.symm
          _ ≤ |(T f_s) v| := le_abs_self _
          _ ≤ ‖T f_s‖ * ‖v‖ := (T f_s).le_opNorm v
          _ ≤ (‖T‖ * ‖f_s‖) * ‖v‖ := mul_le_mul_of_nonneg_right (T.le_opNorm f_s) (norm_nonneg v)
          _ ≤ (‖T‖ * 1) * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hf_norm (norm_nonneg T)) (norm_nonneg v)
          _ ≤ max ‖T‖ 1 * ‖v‖ := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)
      have hsum_v : Summable (fun m ↦ |g' m v|) :=
        summable_of_sum_le (fun _ ↦ abs_nonneg _) hfin_le
      exact ⟨hsum_v, hsum_v.tsum_le_of_sum_le hfin_le⟩
    have hcl := clusterPt_zero_smul_of_tsum_abs_le g' hA b hb_pos hdiv_b
    simpa only [Function.comp_def, x, b, g'] using hcl

end BanachAndL1

/-! ### 4. Hilbert spaces and `ℓ_p` filter acceptability -/

section HilbertAndLp

/-- **Hilbert-space `(w^*, H^*, F)`-acceptability characterization**: for a
real Hilbert space `H` with countable orthonormal basis `e : HilbertBasis ℕ ℝ H`, a free filter
`F` on `ℕ`, and positive reals `a : ℕ → ℝ`, the following are equivalent:
1. `a` is `(w^*, H^*, F)`-acceptable;
2. for every `h : H`, `⟪a n • e n, h⟫_ℝ → 0` along `F`;
3. for every `F`-positive set `I`, `∑_{n ∈ I} ((a n) ^ 2)⁻¹` diverges. -/
theorem isWeakStarFilterAcceptable_hilbert_tfae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (e : HilbertBasis ℕ ℝ H)
    {F : Filter ℕ} (hF : F.IsFree) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    List.TFAE
      [IsWeakStarFilterAcceptable H F a,
       ∀ h : H, Filter.Tendsto (fun n ↦ ⟪a n • e n, h⟫_ℝ) F (𝓝 0),
       ∀ I : Set ℕ, F.IsPositiveSet I → ¬ Summable (fun n : ↥I ↦ ((a n) ^ 2)⁻¹)] := by
  tfae_have 2 → 1 := fun h2 ↦ by
    refine isWeakStarFilterAcceptable_iff_forall_tendsto.mpr
      ⟨ha, fun n ↦ InnerProductSpace.toDual ℝ H (a n • e n), fun n ↦ ?_, fun h ↦ ?_⟩
    · rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (ha n).le,
        e.orthonormal.1 n, mul_one]
    · simpa only [InnerProductSpace.toDual_apply_apply] using h2 h
  tfae_have 1 → 3 := fun h1 I hI ↦ by
    have hsub := h1.isWeakStarAcceptable_nat_nth hF hI
    have hdiv := ((isWeakStarAcceptable_hilbert_tfae e (a ∘ Nat.nth (· ∈ I))
      (fun k ↦ ha _)).out 1 3).mp hsub
    dsimp only [Function.comp_apply] at hdiv
    rwa [← summable_subtype_iff_nat_nth (hF.isPositiveSet_infinite hI) (fun n ↦ ((a n) ^ 2)⁻¹)]
      at hdiv
  tfae_have 3 → 2 := fun hdiv h ↦ by
    refine (Filter.tendsto_iff_forall_isPositiveSet_clusterPt_nat_nth hF.le_atTop).mpr
      fun I hI ↦ ?_
    have hI_inf : I.Infinite := hF.isPositiveSet_infinite hI
    let φ : ℕ → ℕ := Nat.nth (· ∈ I)
    have hφ_inj : Function.Injective φ := (Nat.nth_strictMono hI_inf).injective
    by_contra hnot
    rw [Metric.nhds_basis_ball.clusterPt_iff_frequently] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hnot⟩ := hnot
    rw [Filter.eventually_map, Filter.eventually_atTop] at hnot
    obtain ⟨N, hN⟩ := hnot
    have hsum_e : Summable (fun n : ℕ ↦ ⟪e n, h⟫_ℝ ^ 2) :=
      (e.summable_inner_mul_inner h h).congr fun n ↦ by rw [real_inner_comm h (e n), sq]
    have hsum_φ : Summable (fun k : ℕ ↦ ⟪e (φ k), h⟫_ℝ ^ 2) := hsum_e.comp_injective hφ_inj
    have hle_tail : ∀ k : ℕ, ε ^ 2 * ((a (φ (k + N))) ^ 2)⁻¹ ≤ ⟪e (φ (k + N)), h⟫_ℝ ^ 2 :=
        fun k ↦ by
      have hk := hN (k + N) (Nat.le_add_left N k)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt] at hk
      have hsq : ε ^ 2 ≤ (a (φ (k + N))) ^ 2 * ⟪e (φ (k + N)), h⟫_ℝ ^ 2 := by
        have h1 : ε ^ 2 ≤ |⟪a (φ (k + N)) • e (φ (k + N)), h⟫_ℝ| ^ 2 :=
          pow_le_pow_left₀ hε.le hk 2
        simpa [real_inner_smul_left, abs_mul, abs_of_pos (ha _), mul_pow, sq_abs] using h1
      have hmul := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (sq_nonneg (a (φ (k + N)))))
      have ha_ne : a (φ (k + N)) ≠ 0 := (ha _).ne'
      calc ε ^ 2 * ((a (φ (k + N))) ^ 2)⁻¹
          = ((a (φ (k + N))) ^ 2)⁻¹ * ε ^ 2 := mul_comm _ _
        _ ≤ ((a (φ (k + N))) ^ 2)⁻¹ * ((a (φ (k + N))) ^ 2 * ⟪e (φ (k + N)), h⟫_ℝ ^ 2) := hmul
        _ = ⟪e (φ (k + N)), h⟫_ℝ ^ 2 := by field_simp [ha_ne]
    have hsum_tail : Summable (fun k : ℕ ↦ ε ^ 2 * ((a (φ (k + N))) ^ 2)⁻¹) :=
      (hsum_φ.comp_injective (add_left_injective N)).of_nonneg_of_le
        (fun _ ↦ by positivity) hle_tail
    have hsum_inv : Summable (fun k ↦ ((a (φ k)) ^ 2)⁻¹) := by
      rw [← summable_nat_add_iff N]
      have hmul_inv := hsum_tail.mul_left (ε ^ 2)⁻¹
      have hε2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
      simpa [← mul_assoc, inv_mul_cancel₀ hε2] using hmul_inv
    rw [← summable_subtype_iff_nat_nth hI_inf (fun n ↦ ((a n) ^ 2)⁻¹)] at hsum_inv
    exact hdiv I hI hsum_inv
  tfae_finish

/-- Basis-free Hilbert-space filter-acceptability criterion: on any separable
infinite-dimensional real Hilbert space `H` and free filter `F`, `(w^*, H^*, F)`-acceptability is
equivalent to `(F, 2)`-admissibility. -/
theorem isWeakStarFilterAcceptable_hilbert_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℝ H) {F : Filter ℕ} (hF : F.IsFree) {a : ℕ → ℝ} :
    IsWeakStarFilterAcceptable H F a ↔ IsPAdmissible F 2 a := by
  obtain ⟨e⟩ := exists_real_hilbertBasis_nat hH
  refine ⟨fun hacc ↦ isPAdmissible_two_iff.mpr ⟨hacc.1, ?_⟩, fun hadm ↦ ?_⟩
  · exact ((isWeakStarFilterAcceptable_hilbert_tfae e hF a hacc.1).out 1 3).mp hacc
  · exact ((isWeakStarFilterAcceptable_hilbert_tfae e hF a hadm.1).out 1 3).mpr
      ((isPAdmissible_two_iff.mp hadm).2)

/-- Equivalence of `(w^*, ℓ₂^*, F)`-acceptability and `(F, 2)`-admissibility.
-/
theorem isWeakStarFilterAcceptable_lp_two_iff_isPAdmissible {F : Filter ℕ} (hF : F.IsFree)
    {a : ℕ → ℝ} :
    IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) 2) F a ↔ IsPAdmissible F 2 a := by
  let e : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  refine ⟨fun hacc ↦ isPAdmissible_two_iff.mpr ⟨hacc.1, ?_⟩, fun hadm ↦ ?_⟩
  · exact ((isWeakStarFilterAcceptable_hilbert_tfae e hF a hacc.1).out 1 3).mp hacc
  · exact ((isWeakStarFilterAcceptable_hilbert_tfae e hF a hadm.1).out 1 3).mpr
      ((isPAdmissible_two_iff.mp hadm).2)

/-- **General `ℓ_p` sufficiency for `(w^*, ℓ_p^*, F)`-acceptability**:
for `1 ≤ p < ∞` and a free filter `F` on `ℕ`, every `(F, p)`-admissible sequence `a` is
`(w^*, ℓ_p^*, F)`-acceptable. -/
theorem isWeakStarFilterAcceptable_lp_of_isPAdmissible {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {F : Filter ℕ} (hF : F.IsFree) {a : ℕ → ℝ} (hadm : IsPAdmissible F p.toReal a) :
    IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) p) F a := by
  obtain ⟨ha, hdiv⟩ := (isPAdmissible_iff_nat_nth hF).mp hadm
  have hp1 : 1 ≤ p := Fact.out
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hpR_pos : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
  let q : ℝ≥0∞ := p.conjExponent
  have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1.out
  let x : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p) := fun n ↦
    lp.dualEquiv ℝ ℕ q p hp (a n • lp.single q n (1 : ℝ))
  have hx_apply (n : ℕ) (y : lp (fun _ : ℕ ↦ ℝ) p) : x n y = a n * y n := by
    simp only [x, map_smul, smul_apply, smul_eq_mul,
      lp.dualEquiv_apply, lp.single_apply, Pi.single_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
  refine isWeakStarFilterAcceptable_iff.mpr ⟨ha, x, fun n ↦ ?_, ?_⟩
  · dsimp only [x]
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (ha n).le,
      lp.norm_single hq_pos, norm_one, mul_one]
  · refine (Filter.tendsto_iff_forall_isPositiveSet_clusterPt_nat_nth hF.le_atTop).mpr
      fun I hI ↦ ?_
    let φ : ℕ → ℕ := Nat.nth (· ∈ I)
    have hφ_inj : Function.Injective φ :=
      (Nat.nth_strictMono (hF.isPositiveSet_infinite hI)).injective
    by_contra hnot
    rw [weakDualClusterPt_zero_iff_forall_finset_lt] at hnot
    push Not at hnot
    obtain ⟨s, ε, hε, K, hK⟩ := hnot
    have hsum_s : Summable (fun k ↦ ∑ y ∈ s, |y (φ k)| ^ p.toReal) := by
      refine summable_sum fun y _ ↦ ?_
      simpa only [Function.comp_def, Real.norm_eq_abs] using
        ((lp.memℓp y).summable hpR_pos).comp_injective hφ_inj
    have hle_sum : ∀ k ≥ K, ε ^ p.toReal * (a (φ k)) ^ (-p.toReal) ≤
        ∑ y ∈ s, |y (φ k)| ^ p.toReal := fun k hk ↦ by
      obtain ⟨y, hys, hy_ge⟩ := hK k hk
      have hxn : |(x (φ k)) y| = a (φ k) * |y (φ k)| := by
        simp [hx_apply, abs_mul, abs_of_pos (ha (φ k))]
      rw [Function.comp_apply, StrongDual.toWeakDual_apply] at hy_ge
      have hdiv_le : ε * (a (φ k))⁻¹ ≤ |y (φ k)| := by
        have hmul := mul_le_mul_of_nonneg_left hy_ge (inv_pos.mpr (ha (φ k))).le
        rw [hxn, ← mul_assoc, inv_mul_cancel₀ (ha (φ k)).ne', one_mul] at hmul
        linarith [mul_comm ε (a (φ k))⁻¹]
      have hrpow_le : (ε * (a (φ k))⁻¹) ^ p.toReal ≤ |y (φ k)| ^ p.toReal :=
        Real.rpow_le_rpow (mul_nonneg hε.le (inv_pos.mpr (ha (φ k))).le) hdiv_le hpR_pos.le
      rw [Real.mul_rpow hε.le (inv_pos.mpr (ha (φ k))).le, Real.inv_rpow (ha (φ k)).le,
        ← Real.rpow_neg (ha (φ k)).le] at hrpow_le
      exact hrpow_le.trans
        (Finset.single_le_sum (fun z _ ↦ Real.rpow_nonneg (abs_nonneg (z (φ k))) p.toReal) hys)
    have htail : Summable (fun m ↦ ε ^ p.toReal * (a (φ (m + K))) ^ (-p.toReal)) :=
      (hsum_s.comp_injective (add_left_injective K)).of_nonneg_of_le
        (fun m ↦ mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg (ha _).le _))
        fun m ↦ hle_sum (m + K) (Nat.le_add_left K m)
    apply hdiv I hI
    rw [← summable_nat_add_iff K]
    have hmul_inv := htail.mul_left (ε ^ p.toReal)⁻¹
    have hεp : ε ^ p.toReal ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    simpa [← mul_assoc, inv_mul_cancel₀ hεp] using hmul_inv

/-- Real-exponent version of
`Papers.arxiv_2509_20002.isWeakStarFilterAcceptable_lp_of_isPAdmissible`. -/
theorem isWeakStarFilterAcceptable_lp_ofReal_of_isPAdmissible {p : ℝ}
    (hp1 : 1 ≤ p) {F : Filter ℕ} (hF : F.IsFree) {a : ℕ → ℝ} (hadm : IsPAdmissible F p a) :
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
    IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) F a := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
  refine isWeakStarFilterAcceptable_lp_of_isPAdmissible ENNReal.ofReal_ne_top hF ?_
  rwa [ENNReal.toReal_ofReal (zero_le_one.trans hp1)]

/-- **Gaussian necessity for `1 < p < 2`**: if `1 < p < 2` and `F` is
a free filter on `ℕ`, then every `(w^*, ℓ_p^*, F)`-acceptable sequence is `(F, s)`-admissible for
every `1 ≤ s < p`. -/
theorem isPAdmissible_of_isWeakStarFilterAcceptable_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p < 2) {F : Filter ℕ} (hF : F.IsFree) {a : ℕ → ℝ}
    (hacc : IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) p) F a)
    {s : ℝ} (hs1 : 1 ≤ s) (hsp : s < p.toReal) :
    IsPAdmissible F s a := by
  refine isPAdmissible_iff.mpr ⟨hacc.1, fun I hI ↦ ?_⟩
  have hsub := hacc.isWeakStarAcceptable_nat_nth hF hI
  have hdiv := not_summable_rpow_neg_of_isWeakStarAcceptable_lp_of_le hp1 hp2 hsub s hs1 hsp
  dsimp only [Function.comp_apply] at hdiv
  rwa [← summable_subtype_iff_nat_nth (hF.isPositiveSet_infinite hI) (fun n ↦ (a n) ^ (-s))]
    at hdiv

/-- Real-exponent version of
`Papers.arxiv_2509_20002.isPAdmissible_of_isWeakStarFilterAcceptable_lp`. -/
theorem isPAdmissible_of_isWeakStarFilterAcceptable_lp_ofReal {p : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) :
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
    ∀ {F : Filter ℕ}, F.IsFree →
      ∀ {a : ℕ → ℝ}, IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) F a →
        ∀ {s : ℝ}, 1 ≤ s → s < p → IsPAdmissible F s a := by
  intro _ F hF a hacc s hs1 hsp
  have hp0 : 0 ≤ p := zero_le_one.trans hp1.le
  have hp1' : 1 < ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < p)).mpr hp1
  have hp2' : ENNReal.ofReal p < 2 := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hp2
  have hsp' : s < (ENNReal.ofReal p).toReal := by rwa [ENNReal.toReal_ofReal hp0]
  exact isPAdmissible_of_isWeakStarFilterAcceptable_lp hp1' hp2' hF hacc hs1 hsp'

/-- **`ℓ_p` filter-acceptability bounds for `1 < p < 2`**:
for a free filter `F` on `ℕ` and positive reals `a : ℕ → ℝ`:
- if `∑_{n ∈ I} (a n) ^ (-p) = ∞` for every `F`-positive set `I`, then `a` is
  `(w^*, ℓ_p^*, F)`-acceptable;
- if `a` is `(w^*, ℓ_p^*, F)`-acceptable, then `∑_{n ∈ I} (a n) ^ (-s) = ∞` for every `1 < s < p`
  and every `F`-positive set `I`. -/
theorem lp_filterAcceptability_bounds {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < 2)
    {F : Filter ℕ} (hF : F.IsFree) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    ((∀ I : Set ℕ, F.IsPositiveSet I → ¬ Summable (fun n : ↥I ↦ (a n) ^ (-p.toReal))) →
      IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) p) F a) ∧
    (IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) p) F a →
      ∀ s : ℝ, 1 < s → s < p.toReal →
        ∀ I : Set ℕ, F.IsPositiveSet I → ¬ Summable (fun n : ↥I ↦ (a n) ^ (-s))) := by
  have hp_ne_top : p ≠ ⊤ := (hp2.trans (by norm_num)).ne
  refine ⟨fun hdiv ↦ isWeakStarFilterAcceptable_lp_of_isPAdmissible hp_ne_top hF ⟨ha, hdiv⟩,
    fun hacc s hs1 hsp I hI ↦ ?_⟩
  exact (isPAdmissible_of_isWeakStarFilterAcceptable_lp hp1 hp2 hF hacc hs1.le hsp).2 I hI

/-- Real-exponent version of `Papers.arxiv_2509_20002.lp_filterAcceptability_bounds`. -/
theorem lp_filterAcceptability_bounds_ofReal {p : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) {F : Filter ℕ} (hF : F.IsFree) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) :
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
    ((∀ I : Set ℕ, F.IsPositiveSet I → ¬ Summable (fun n : ↥I ↦ (a n) ^ (-p))) →
      IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) F a) ∧
    (IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) F a →
      ∀ s : ℝ, 1 < s → s < p →
        ∀ I : Set ℕ, F.IsPositiveSet I → ¬ Summable (fun n : ↥I ↦ (a n) ^ (-s))) := by
  dsimp only
  refine ⟨fun hdiv ↦ isWeakStarFilterAcceptable_lp_ofReal_of_isPAdmissible hp1.le hF ⟨ha, hdiv⟩,
    fun hacc s hs1 hsp I hI ↦ ?_⟩
  exact (isPAdmissible_of_isWeakStarFilterAcceptable_lp_ofReal hp1 hp2 hF hacc hs1.le hsp).2 I hI

end HilbertAndLp

/-! ### 5. Concrete infinite-dimensional witnesses (`cofinite` and `summableFilter`) -/

section Witnesses

private lemma not_summable_const_one_of_isPositiveSet_cofinite {I : Set ℕ}
    (hI : (Filter.cofinite : Filter ℕ).IsPositiveSet I) (c : ℝ) (hc : 0 < c) :
    ¬ Summable (fun _ : ↥I ↦ c) := by
  have : Infinite ↥I := Set.infinite_coe_iff.mpr (Filter.isFree_cofinite.isPositiveSet_infinite hI)
  intro hsum
  have : Finite ↥I := Finite.of_summable_const hc hsum
  exact not_finite ↥I

private lemma summable_nat_succ_rpow_neg' {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-r)) := by
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ r)⁻¹) := Real.summable_nat_rpow_inv.mpr hr
  have h' : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ r)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  exact h'.congr fun n ↦ (Real.rpow_neg (by positivity) r).symm

private lemma isPositiveSet_univ_harmonic :
    (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))).IsPositiveSet Set.univ := by
  have : (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))).NeBot :=
    Filter.isFree_summableFilter_harmonic.neBot
  exact Filter.isPositiveSet_univ _

/-- Positive witness for `Filter.cofinite` on `ℓ₁(ℕ, ℝ)`: `a n = 1` is
`(w^*, ℓ₁^*, Filter.cofinite)`-acceptable. -/
theorem isWeakStarFilterAcceptable_lp_one_cofinite_const_one :
    IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) 1) Filter.cofinite (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine (isWeakStarFilterAcceptable_lp_one_iff_isPAdmissible Filter.isFree_cofinite).mpr ?_
  refine isPAdmissible_one_iff.mpr ⟨fun _ ↦ zero_lt_one, fun _ hI ↦ ?_⟩
  simpa only [inv_one] using not_summable_const_one_of_isPositiveSet_cofinite hI 1 zero_lt_one

/-- Positive witness for `Filter.cofinite` on `ℓ₂(ℕ, ℝ)`: `a n = 1` is
`(w^*, ℓ₂^*, Filter.cofinite)`-acceptable. -/
theorem isWeakStarFilterAcceptable_lp_two_cofinite_const_one :
    IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) 2) Filter.cofinite (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine (isWeakStarFilterAcceptable_lp_two_iff_isPAdmissible Filter.isFree_cofinite).mpr ?_
  refine isPAdmissible_two_iff.mpr ⟨fun _ ↦ zero_lt_one, fun _ hI ↦ ?_⟩
  simpa only [one_pow, inv_one] using
    not_summable_const_one_of_isPositiveSet_cofinite hI 1 zero_lt_one

/-- Positive witness for `Filter.cofinite` on `ℓ_{3/2}(ℕ, ℝ)`: `a n = 1` is
`(w^*, ℓ_{3/2}^*, Filter.cofinite)`-acceptable. -/
theorem isWeakStarFilterAcceptable_lp_three_halves_cofinite_const_one :
    let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
    IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (3 / 2)))
      Filter.cofinite (fun _ : ℕ ↦ (1 : ℝ)) := by
  dsimp only
  let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
  refine isWeakStarFilterAcceptable_lp_ofReal_of_isPAdmissible (p := 3 / 2) (by norm_num)
    Filter.isFree_cofinite ?_
  refine isPAdmissible_iff.mpr ⟨fun _ ↦ zero_lt_one, fun _ hI ↦ ?_⟩
  simpa only [Real.one_rpow] using not_summable_const_one_of_isPositiveSet_cofinite hI 1 zero_lt_one

/-- Negative witness for `Filter.cofinite` on `ℓ₁(ℕ, ℝ)`: `a n = n + 1` is NOT
`(w^*, ℓ₁^*, Filter.cofinite)`-acceptable, witnessed by the `cofinite`-positive set
`{2 ^ k | k : ℕ}` (contrasting with Section 2 `IsWeakStarAcceptable`). -/
theorem not_isWeakStarFilterAcceptable_lp_one_cofinite_nat_succ :
    ¬ IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) 1) Filter.cofinite
      (fun n : ℕ ↦ (n : ℝ) + 1) := by
  intro hacc
  let I : Set ℕ := Set.range (fun k : ℕ ↦ 2 ^ k)
  have hpow_strict : StrictMono (fun k : ℕ ↦ 2 ^ k) :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)
  have hpow_inj : Function.Injective (fun k : ℕ ↦ 2 ^ k) := hpow_strict.injective
  have hI_pos : (Filter.cofinite : Filter ℕ).IsPositiveSet I :=
    Filter.isPositiveSet_cofinite_iff.mpr (Set.infinite_range_of_injective hpow_inj)
  have hdiv := not_summable_inv_of_isWeakStarFilterAcceptable Filter.isFree_cofinite hacc hI_pos
  apply hdiv
  let e : ℕ ≃ ↥I := Equiv.ofBijective (fun k ↦ ⟨2 ^ k, ⟨k, rfl⟩⟩)
    ⟨fun _ _ h ↦ hpow_inj (congrArg Subtype.val h), fun ⟨_, k, rfl⟩ ↦ ⟨k, rfl⟩⟩
  have he : ∀ k : ℕ, (e k : ℕ) = 2 ^ k := fun _ ↦ rfl
  have hsum : Summable (fun k : ℕ ↦ (((2 ^ k : ℕ) : ℝ) + 1)⁻¹) := by
    refine summable_geometric_two.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hle : (2 : ℝ) ^ k ≤ ((2 ^ k : ℕ) : ℝ) + 1 := by
      norm_cast
      exact Nat.le_succ _
    calc (((2 ^ k : ℕ) : ℝ) + 1)⁻¹
        ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ (pow_pos zero_lt_two k) hle
      _ = (1 / 2 : ℝ) ^ k := by rw [← inv_pow, one_div]
  exact e.summable_iff.mp (hsum.congr fun k ↦ by dsimp only [Function.comp_apply]; rw [he k])

/-- Positive witness for `Filter.summableFilter` on `ℓ₁(ℕ, ℝ)`: `a n = n + 1` IS
`(w^*, ℓ₁^*, Filter.summableFilter (fun n ↦ 1 / (n + 1)))`-acceptable (separating the harmonic
summable filter from `Filter.cofinite`). -/
theorem isWeakStarFilterAcceptable_lp_one_summableFilter_harmonic_nat_succ :
    IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) 1)
      (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)))
      (fun n : ℕ ↦ (n : ℝ) + 1) := by
  refine (isWeakStarFilterAcceptable_lp_one_iff_isPAdmissible
    Filter.isFree_summableFilter_harmonic).mpr ?_
  refine isPAdmissible_one_iff.mpr ⟨fun _ ↦ by positivity, fun _ hI ↦ ?_⟩
  simpa only [one_div] using Filter.isPositiveSet_summableFilter_iff.mp hI

/-- Negative separation witness for `Filter.summableFilter` on `ℓ₂(ℕ, ℝ)`: `a n = n + 1` is NOT
`(w^*, ℓ₂^*, Filter.summableFilter (fun n ↦ 1 / (n + 1)))`-acceptable. -/
theorem not_isWeakStarFilterAcceptable_lp_two_summableFilter_harmonic_nat_succ :
    ¬ IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) 2)
      (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)))
      (fun n : ℕ ↦ (n : ℝ) + 1) := by
  intro hacc
  have hadm := (isWeakStarFilterAcceptable_lp_two_iff_isPAdmissible
    Filter.isFree_summableFilter_harmonic).mp hacc
  have hdiv := (isPAdmissible_two_iff.mp hadm).2 Set.univ isPositiveSet_univ_harmonic
  apply hdiv
  have hsum : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) :=
    (summable_nat_succ_rpow_neg' (r := 2) (by norm_num)).congr fun n ↦ by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
  exact hsum.comp_injective Subtype.coe_injective

/-- Negative separation witness for `Filter.summableFilter` on `ℓ_{3/2}(ℕ, ℝ)`: `a n = n + 1` is
NOT `(w^*, ℓ_{3/2}^*, Filter.summableFilter (fun n ↦ 1 / (n + 1)))`-acceptable (witnessed by
`s = 5 / 4`), separating `ℓ₁` from `ℓ_{3/2}`. -/
theorem not_isWeakStarFilterAcceptable_lp_three_halves_summableFilter_harmonic_nat_succ :
    let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
    ¬ IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (3 / 2)))
      (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)))
      (fun n : ℕ ↦ (n : ℝ) + 1) := by
  dsimp only
  let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
  intro hacc
  have hadm := isPAdmissible_of_isWeakStarFilterAcceptable_lp_ofReal (p := 3 / 2)
    (by norm_num) (by norm_num) Filter.isFree_summableFilter_harmonic hacc
    (s := 5 / 4) (by norm_num) (by norm_num)
  have hdiv := hadm.2 Set.univ isPositiveSet_univ_harmonic
  exact hdiv ((summable_nat_succ_rpow_neg' (r := 5 / 4) (by norm_num)).comp_injective
    Subtype.coe_injective)

/-- Positive witness for `Filter.summableFilter` on `ℓ_{3/2}(ℕ, ℝ)`: `a n = (n + 1) ^ (2 / 3)` IS
`(w^*, ℓ_{3/2}^*, Filter.summableFilter (fun n ↦ 1 / (n + 1)))`-acceptable. -/
theorem isWeakStarFilterAcceptable_lp_three_halves_summableFilter_harmonic_rpow :
    let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
    IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (3 / 2)))
      (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)))
      (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ((2 : ℝ) / 3)) := by
  dsimp only
  let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
  refine isWeakStarFilterAcceptable_lp_ofReal_of_isPAdmissible (p := 3 / 2) (by norm_num)
    Filter.isFree_summableFilter_harmonic ?_
  refine isPAdmissible_iff.mpr
    ⟨fun _ ↦ Real.rpow_pos_of_pos (by positivity) _, fun I hI ↦ ?_⟩
  have heq : (fun n : ↥I ↦ (((n : ℝ) + 1) ^ ((2 : ℝ) / 3)) ^ (-(3 / 2 : ℝ))) =
      fun n : ↥I ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
    ext n
    rw [← Real.rpow_mul (by positivity), show ((2 : ℝ) / 3) * -(3 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  rw [heq]
  exact Filter.isPositiveSet_summableFilter_iff.mp hI

/-- Negative separation witness for `Filter.summableFilter` on `ℓ₂(ℕ, ℝ)`:
`a n = (n + 1) ^ (2 / 3)` is NOT `(w^*, ℓ₂^*, Filter.summableFilter (fun n ↦ 1 / (n + 1)))`-
acceptable, separating `ℓ_{3/2}` from `ℓ₂`. -/
theorem not_isWeakStarFilterAcceptable_lp_two_summableFilter_harmonic_rpow :
    ¬ IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) 2)
      (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)))
      (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ((2 : ℝ) / 3)) := by
  intro hacc
  have hadm := (isWeakStarFilterAcceptable_lp_two_iff_isPAdmissible
    Filter.isFree_summableFilter_harmonic).mp hacc
  have hdiv := (isPAdmissible_two_iff.mp hadm).2 Set.univ isPositiveSet_univ_harmonic
  apply hdiv
  have hsum : Summable (fun n : ℕ ↦ ((((n : ℝ) + 1) ^ ((2 : ℝ) / 3)) ^ 2)⁻¹) :=
    (summable_nat_succ_rpow_neg' (r := 4 / 3) (by norm_num)).congr fun n ↦ by
      rw [← Real.rpow_natCast (((n : ℝ) + 1) ^ ((2 : ℝ) / 3)) 2,
        ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1
      norm_num
  exact hsum.comp_injective Subtype.coe_injective

/-- Positive witness for `Filter.summableFilter` on `ℓ₂(ℕ, ℝ)`: `a n = √(n + 1)` IS
`(w^*, ℓ₂^*, Filter.summableFilter (fun n ↦ 1 / (n + 1)))`-acceptable. -/
theorem isWeakStarFilterAcceptable_lp_two_summableFilter_harmonic_sqrt :
    IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) 2)
      (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)))
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) := by
  refine (isWeakStarFilterAcceptable_lp_two_iff_isPAdmissible
    Filter.isFree_summableFilter_harmonic).mpr ?_
  refine isPAdmissible_two_iff.mpr
    ⟨fun _ ↦ Real.sqrt_pos.mpr (by positivity), fun I hI ↦ ?_⟩
  have heq : (fun n : ↥I ↦ (Real.sqrt ((n : ℝ) + 1) ^ 2)⁻¹) =
      fun n : ↥I ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
    ext n
    rw [Real.sq_sqrt (by positivity), one_div]
  rw [heq]
  exact Filter.isPositiveSet_summableFilter_iff.mp hI

/-- Negative refutation witness for `Filter.summableFilter` on `ℓ₁(ℕ, ℝ)`: `a n = 2 ^ n` is NOT
`(w^*, ℓ₁^*, Filter.summableFilter (fun n ↦ 1 / (n + 1)))`-acceptable. -/
theorem not_isWeakStarFilterAcceptable_lp_one_summableFilter_harmonic_two_pow :
    ¬ IsWeakStarFilterAcceptable (lp (fun _ : ℕ ↦ ℝ) 1)
      (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)))
      (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  intro hacc
  have hdiv := not_summable_inv_of_isWeakStarFilterAcceptable
    Filter.isFree_summableFilter_harmonic hacc isPositiveSet_univ_harmonic
  apply hdiv
  have hsum : Summable (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) := by
    simpa only [← inv_pow, one_div] using summable_geometric_two
  exact hsum.comp_injective Subtype.coe_injective

/-- Concrete joint-satisfiability witness for Remark 3.5: `ZeroAtInftyContinuousMap ℕ ℝ` embeds
isometrically (with lower constant `c = 1`) into `StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)`. -/
theorem exists_embedding_c0_strongDual_lp_one :
    ∃ T : ZeroAtInftyContinuousMap ℕ ℝ →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
      ∃ c : ℝ, 0 < c ∧ ∀ f : ZeroAtInftyContinuousMap ℕ ℝ, c * ‖f‖ ≤ ‖T f‖ := by
  let T : ZeroAtInftyContinuousMap ℕ ℝ →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).toLinearIsometry.toContinuousLinearMap.comp
      (ZeroAtInftyContinuousMap.toLpInfty ℝ).toContinuousLinearMap
  refine ⟨T, 1, zero_lt_one, fun f ↦ ?_⟩
  simp [T]

end Witnesses

end Papers.arxiv_2509_20002
