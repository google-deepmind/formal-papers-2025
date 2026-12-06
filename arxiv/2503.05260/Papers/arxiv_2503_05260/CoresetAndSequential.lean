module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Ceccarello, Andrea Pietracaprina,
   Geppino Pucci, Francesco VisonÃ, "Fair Center Clustering in Sliding Windows",
   arXiv:2503.05260, https://arxiv.org/abs/2503.05260. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import Papers.arxiv_2503_05260.Preliminaries
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Coreset Conditions (Lemma 2) and Sequential 3-Approximation for Fair Center

Formalizes Lemma 2 (`lem:coreset-conditions`) of Ceccarello, Pietracaprina, Pucci, and Visonà,
*"Fair Center Clustering in Sliding Windows"* (`arXiv:2503.05260`), together with a self-contained
3-approximation sequential algorithm for fair center clustering (`jonesFairCenter`, following
Jones–Nguyen–Nguyen, ICML 2020) built directly on
`Cslib.Algorithms.Lean.MaxFlow.bipartiteMatching` and
`Cslib.Algorithms.Lean.KCenter.length_le_card_of_pairwise_lt`.

## Main definitions

* `Papers.arxiv_2503_05260.IsCoreset`: conditions `(C1)` and `(C2)` of Lemma 2.
* `Papers.arxiv_2503_05260.IsApproxFairCenterAlg`: specification of an `α`-approximate
  sequential fair center algorithm `𝒜`.
* `Papers.arxiv_2503_05260.greedySeparated`: greedy maximal `2r`-separated subset of a list.
* `Papers.arxiv_2503_05260.jonesFairCenter`: sequential 3-approximation fair center algorithm
  via maximum bipartite matching (`Cslib.Algorithms.Lean.MaxFlow.bipartiteMatching`).

## Main results

* `coreset_property_P1` and `coreset_property_P2`: Lemma 2 (`lem:coreset-conditions`), proving
  `(P1)` and `(P2)` from `(C1)` and `(C2)`.
* `coreset_optFairRadiusReal_le`: `OPT_Q ≤ OPT_W + 2 * r₀` (and the sharper `OPT_W + r₀`).
* `jonesFairCenter_isApproxFairCenterAlg`: unconditional 3-approximation guarantee for
  `jonesFairCenter` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_05260

open Cslib.Algorithms.Lean.KCenter
open Cslib.Algorithms.Lean.MaxFlow

/-! ### Lemma 2: Coreset conditions `(C1)`–`(C2)` imply `(P1)`–`(P2)` -/

section CoresetLemma

variable {V ι : Type*}

/-- Coreset conditions `(C1)` and `(C2)` of Lemma 2 (`lem:coreset-conditions`) for a subset
`Q ⊆ W` with precision `r₀` (representing `δ * γ`). -/
structure IsCoreset (d : V → V → ℝ) (W Q : Finset V) (col : V → ι) (cap : ι → ℕ)
    (r₀ : ℝ) : Prop where
  /-- Coreset containment `Q ⊆ W`. -/
  subset : Q ⊆ W
  /-- Condition `(C1)`: every `p ∈ W` is within distance `r₀` of some point in `Q`. -/
  c1 : ∀ p ∈ W, ∃ q ∈ Q, d p q ≤ r₀
  /-- Condition `(C2)`: every fair-independent `X ⊆ W` admits an injective map `π : X → Q`
  preserving independence with `d x (π x) ≤ r₀`. -/
  c2 : ∀ X : Finset V, IsFairSolution W col cap X →
    ∃ π : V → V, Set.InjOn π (X : Set V) ∧
      (∀ x ∈ X, π x ∈ Q) ∧
      (∀ x ∈ X, d x (π x) ≤ r₀) ∧
      (∀ (S : Finset V), (∀ y, y ∈ S ↔ ∃ x ∈ X, π x = y) → IsFairSolution Q col cap S)

/-- **Lemma 2 (`lem:coreset-conditions`), Property `(P1)` (sharp form)**: under `(C2)`, there
exists a feasible fair center solution `S ⊆ Q` whose radius for `W` is at most `OPT_W + r₀`. -/
theorem coreset_property_P1_sharp {d : V → V → ℝ}
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {W Q : Finset V} {col : V → ι} {cap : ι → ℕ} {r₀ : ℝ}
    (hQ : IsCoreset d W Q col cap r₀) (hW : W.Nonempty) (hcap : ∀ i, 0 < cap i) :
    ∃ S : Finset V, IsFairSolution Q col cap S ∧
      clusterRadius d W S ≤ ((optFairRadiusReal d W col cap + r₀ : ℝ) : WithTop ℝ) := by
  classical
  obtain ⟨C, hC, _, hCrad⟩ := exists_optFairSolution_real (d := d) (col := col) hW hcap
  obtain ⟨π, _, _, hdist, hSol⟩ := hQ.c2 C hC
  refine ⟨C.image π, hSol (C.image π) (fun y ↦ Finset.mem_image), ?_⟩
  rw [clusterRadius_le_coe_iff hW]
  intro p hpW
  obtain ⟨c, hcC, hpc⟩ := (clusterRadius_le_coe_iff hW).mp hCrad.le p hpW
  refine ⟨π c, Finset.mem_image_of_mem π hcC, ?_⟩
  exact (htri p c (π c)).trans (add_le_add hpc (hdist c hcC))

/-- **Lemma 2 (`lem:coreset-conditions`), Property `(P1)`**: there exists a feasible fair center
solution `S ⊆ Q` whose radius for `W` (and hence for `Q`) is at most `OPT_W + 2 * r₀`. -/
theorem coreset_property_P1 {d : V → V → ℝ}
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {W Q : Finset V} {col : V → ι} {cap : ι → ℕ} {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (hQ : IsCoreset d W Q col cap r₀) (hW : W.Nonempty) (hcap : ∀ i, 0 < cap i) :
    ∃ S : Finset V, IsFairSolution Q col cap S ∧
      clusterRadius d W S ≤ ((optFairRadiusReal d W col cap + 2 * r₀ : ℝ) : WithTop ℝ) := by
  obtain ⟨S, hS, hrad⟩ := coreset_property_P1_sharp htri hQ hW hcap
  refine ⟨S, hS, hrad.trans ?_⟩
  exact WithTop.coe_le_coe.mpr (by linarith)

/-- Immediate corollary of `(P1)`: `OPT_Q ≤ OPT_W + r₀` (and hence `≤ OPT_W + 2 * r₀`). -/
theorem coreset_optFairRadiusReal_le_sharp {d : V → V → ℝ}
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {W Q : Finset V} {col : V → ι} {cap : ι → ℕ} {r₀ : ℝ}
    (hQ : IsCoreset d W Q col cap r₀) (hW : W.Nonempty) (hcap : ∀ i, 0 < cap i) :
    optFairRadiusReal d Q col cap ≤ optFairRadiusReal d W col cap + r₀ := by
  have hQne : Q.Nonempty := by
    obtain ⟨w, hw⟩ := hW
    obtain ⟨q, hq, _⟩ := hQ.c1 w hw
    exact ⟨q, hq⟩
  obtain ⟨S, hS, hSrad⟩ := coreset_property_P1_sharp htri hQ hW hcap
  have hle : optFairRadius d Q col cap ≤ clusterRadius d Q S :=
    optFairRadius_le_clusterRadius hS
  have hmono : clusterRadius d Q S ≤ clusterRadius d W S :=
    clusterRadius_mono_points hQne hQ.subset
  have htot := (hle.trans hmono).trans hSrad
  rw [optFairRadius_eq_coe hQne hcap] at htot
  exact WithTop.coe_le_coe.mp htot

/-- Immediate corollary of `(P1)` matching the paper's bound `OPT_Q ≤ OPT_W + 2 * r₀`. -/
theorem coreset_optFairRadiusReal_le {d : V → V → ℝ}
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {W Q : Finset V} {col : V → ι} {cap : ι → ℕ} {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (hQ : IsCoreset d W Q col cap r₀) (hW : W.Nonempty) (hcap : ∀ i, 0 < cap i) :
    optFairRadiusReal d Q col cap ≤ optFairRadiusReal d W col cap + 2 * r₀ := by
  have h := coreset_optFairRadiusReal_le_sharp htri hQ hW hcap
  linarith

/-- **Lemma 2 (`lem:coreset-conditions`), Property `(P2)`**: every feasible fair center solution
`S ⊆ Q` of radius `r` for `Q` is also a feasible fair center solution for `W` of radius at most
`r + r₀`. -/
theorem coreset_property_P2 {d : V → V → ℝ}
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {W Q S : Finset V} {col : V → ι} {cap : ι → ℕ} {r₀ r : ℝ}
    (hQ : IsCoreset d W Q col cap r₀) (hW : W.Nonempty)
    (hS : IsFairSolution Q col cap S) (hSrad : clusterRadius d Q S ≤ (r : WithTop ℝ)) :
    IsFairSolution W col cap S ∧ clusterRadius d W S ≤ ((r + r₀ : ℝ) : WithTop ℝ) := by
  have hQne : Q.Nonempty := by
    obtain ⟨w, hw⟩ := hW
    obtain ⟨q, hq, _⟩ := hQ.c1 w hw
    exact ⟨q, hq⟩
  refine ⟨hS.mono_ground hQ.subset, ?_⟩
  rw [clusterRadius_le_coe_iff hW]
  intro p hpW
  obtain ⟨q, hqQ, hpq⟩ := hQ.c1 p hpW
  obtain ⟨s, hsS, hqs⟩ := (clusterRadius_le_coe_iff hQne).mp hSrad q hqQ
  exact ⟨s, hsS, (htri p q s).trans (by linarith)⟩

/-- Zero-radius transfer for Lemma 2 when `r₀ < d_min` and every positive pairwise distance in `W`
is at least `d_min`: if `OPT_W = 0`, then `OPT_Q = 0` and any radius-`0` solution on `Q` has
radius `0` on `W`. -/
theorem coreset_zero_radius_transfer {d : V → V → ℝ}
    (hnonneg : ∀ x y, 0 ≤ d x y) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {W Q S : Finset V} {col : V → ι} {cap : ι → ℕ} {r₀ dmin : ℝ}
    (hQ : IsCoreset d W Q col cap r₀) (hW : W.Nonempty) (hcap : ∀ i, 0 < cap i)
    (hgap : ∀ u ∈ W, ∀ v ∈ W, d u v = 0 ∨ dmin ≤ d u v) (hr₀_lt : r₀ < dmin)
    (hOpt0 : optFairRadiusReal d W col cap = 0)
    (hSrad : clusterRadius d Q S ≤ ((0 : ℝ) : WithTop ℝ)) :
    optFairRadiusReal d Q col cap = 0 ∧
      clusterRadius d W S ≤ ((0 : ℝ) : WithTop ℝ) := by
  have hQne : Q.Nonempty := by
    obtain ⟨w, hw⟩ := hW
    obtain ⟨q, hq, _⟩ := hQ.c1 w hw
    exact ⟨q, hq⟩
  have hQ0 : optFairRadiusReal d Q col cap = 0 := by
    have hle := coreset_optFairRadiusReal_le_sharp htri hQ hW hcap
    rw [hOpt0, zero_add] at hle
    obtain ⟨p, hpQ, c, hcQ, hpc⟩ := optFairRadiusReal_exists_dist (d := d) (col := col) hQne hcap
    rcases hgap p (hQ.subset hpQ) c (hQ.subset hcQ) with h0 | hge
    · linarith
    · linarith
  refine ⟨hQ0, ?_⟩
  rw [clusterRadius_le_coe_iff hW]
  intro p hpW
  obtain ⟨q, hqQ, hpq⟩ := hQ.c1 p hpW
  have hpq0 : d p q = 0 := by
    rcases hgap p hpW q (hQ.subset hqQ) with h0 | hge
    · exact h0
    · linarith
  obtain ⟨s, hsS, hqs⟩ := (clusterRadius_le_coe_iff hQne).mp hSrad q hqQ
  have hqs0 : d q s = 0 := le_antisymm hqs (hnonneg q s)
  exact ⟨s, hsS, (htri p q s).trans (by linarith)⟩

end CoresetLemma

/-! ### Sequential `α`-approximate fair center specification and Jones 3-approximation -/

section SequentialAlgorithm

variable {V ι : Type*}

/-- Specification of a sequential `α`-approximate fair center algorithm `𝒜`: on any nonempty finite
subset `Q`, it returns a feasible fair center solution `𝒜 Q ⊆ Q` of radius at most `α * OPT_Q`. -/
@[nolint defsWithUnderscore]
def IsApproxFairCenterAlg (d : V → V → ℝ) (col : V → ι) (cap : ι → ℕ) (α : ℝ)
    (alg : Finset V → Finset V) : Prop :=
  ∀ Q : Finset V, Q.Nonempty →
    IsFairSolution Q col cap (alg Q) ∧
      clusterRadius d Q (alg Q) ≤ ((α * optFairRadiusReal d Q col cap : ℝ) : WithTop ℝ)

/-- Apply an `α`-approximate sequential fair center algorithm specification on a nonempty `Q`. -/
theorem IsApproxFairCenterAlg.apply {d : V → V → ℝ} {col : V → ι} {cap : ι → ℕ} {α : ℝ}
    {alg : Finset V → Finset V} (h : IsApproxFairCenterAlg d col cap α alg)
    {Q : Finset V} (hQ : Q.Nonempty) :
    IsFairSolution Q col cap (alg Q) ∧
      clusterRadius d Q (alg Q) ≤ ((α * optFairRadiusReal d Q col cap : ℝ) : WithTop ℝ) :=
  h Q hQ

/-- Greedy maximal `2r`-separated subsequence of a list `L`. -/
@[nolint defsWithUnderscore]
noncomputable def greedySeparated (d : V → V → ℝ) (r : ℝ) : List V → List V
  | [] => []
  | p :: ps =>
    let rest := greedySeparated d r ps
    by
      classical
      exact if ∀ s ∈ rest, 2 * r < d p s then p :: rest else rest

/-- Every point chosen by `greedySeparated` belongs to the input list. -/
theorem mem_of_mem_greedySeparated {d : V → V → ℝ} {r : ℝ} {L : List V} {s : V}
    (hs : s ∈ greedySeparated d r L) : s ∈ L := by
  induction L with
  | nil => simp [greedySeparated] at hs
  | cons p ps ih =>
    simp only [greedySeparated] at hs
    split_ifs at hs with h
    · rcases List.mem_cons.mp hs with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (ih hmem)
    · exact List.mem_cons_of_mem p (ih hs)

/-- Points chosen by `greedySeparated d r L` are pairwise farther than `2 * r` apart. -/
theorem greedySeparated_pairwise {d : V → V → ℝ} {r : ℝ} (L : List V) :
    (greedySeparated d r L).Pairwise (fun a b ↦ 2 * r < d a b) := by
  induction L with
  | nil => simp [greedySeparated]
  | cons p ps ih =>
    simp only [greedySeparated]
    split_ifs with h
    · exact List.pairwise_cons.mpr ⟨h, ih⟩
    · exact ih

/-- Every element of `L` is within distance `2 * r` of some element of `greedySeparated d r L`. -/
theorem greedySeparated_cover {d : V → V → ℝ} (hself : ∀ x, d x x = 0) {r : ℝ} (hr : 0 ≤ r)
    {L : List V} {p : V} (hp : p ∈ L) :
    ∃ s ∈ greedySeparated d r L, d p s ≤ 2 * r := by
  induction L with
  | nil => simp at hp
  | cons a as ih =>
    simp only [greedySeparated]
    split_ifs with h
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact ⟨p, List.mem_cons_self, by rw [hself]; linarith⟩
      · obtain ⟨s, hs, hds⟩ := ih hmem
        exact ⟨s, List.mem_cons_of_mem a hs, hds⟩
    · push Not at h
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact h
      · exact ih hmem

/-- Color-slot type `Σ i : ι, Fin (cap i)` with total cardinality `∑ i, cap i`. -/
@[nolint defsWithUnderscore]
abbrev ColorSlot (cap : ι → ℕ) :=
  Σ i : ι, Fin (cap i)

/-- Equivalence between `ColorSlot cap` and `Fin (∑ i, cap i)`. -/
@[nolint defsWithUnderscore]
noncomputable def colorSlotEquiv [Fintype ι] (cap : ι → ℕ) :
    ColorSlot cap ≃ Fin (∑ i : ι, cap i) :=
  (Fintype.equivFin (ColorSlot cap)).trans
    (finCongr (by rw [Fintype.card_sigma]; simp))

/-- The bipartite adjacency matrix `G_r : Fin |S| × Fin k → Bool` of Jones–Nguyen–Nguyen (2020):
left vertex `u` (representing `S[u]`) connects to right color-slot `v` (of color `i`) iff `Q`
contains a point of color `i` within distance `r` of `S[u]`. -/
@[nolint defsWithUnderscore]
noncomputable def jonesGraph [Fintype ι] (d : V → V → ℝ) (Q : Finset V) (col : V → ι)
    (cap : ι → ℕ) (S : List V) (r : ℝ) : Fin S.length × Fin (∑ i : ι, cap i) → Bool := by
  classical
  exact fun e ↦
    decide (∃ q ∈ Q, col q = (colorSlotEquiv cap |>.symm e.2).1 ∧ d (S.get e.1) q ≤ r)

/-- Predicate asserting that the Edmonds–Karp maximum bipartite matching
`Cslib.Algorithms.Lean.MaxFlow.bipartiteMatching` saturates all left vertices `S` at radius `r`. -/
@[nolint defsWithUnderscore]
noncomputable def jonesFeasibleRadius [Fintype ι] (d : V → V → ℝ) (Q : Finset V) (col : V → ι)
    (cap : ι → ℕ) (L : List V) (r : ℝ) : Prop :=
  let S := greedySeparated d r L
  (bipartiteMatching (jonesGraph d Q col cap S r)).matching.card = S.length

/-- Extract a center set `C ⊆ Q` from a left-saturating bipartite matching at radius `r`. -/
@[nolint defsWithUnderscore]
noncomputable def jonesExtractCenters [Fintype ι] (d : V → V → ℝ) (Q : Finset V) (col : V → ι)
    (cap : ι → ℕ) (S : List V) (r : ℝ) : Finset V := by
  classical
  let M := (bipartiteMatching (jonesGraph d Q col cap S r)).matching
  exact Finset.univ.image fun u : Fin S.length ↦
    if h : ∃ v, (u, v) ∈ M ∧ ∃ q ∈ Q,
        col q = (colorSlotEquiv cap |>.symm v).1 ∧ d (S.get u) q ≤ r then
      Classical.choose (Classical.choose_spec h).2
    else
      S.get u

/-- For a left-saturating matching `M` on `Fin m × Fin k`, every `u : Fin m` has a unique
matched partner `v : Fin k`. -/
private theorem exists_partner_of_matching_card_eq {m k : ℕ} {G : Fin m × Fin k → Bool}
    {M : Finset (Fin m × Fin k)} (hM : IsMatching G M) (hcard : M.card = m) (u : Fin m) :
    ∃ v : Fin k, (u, v) ∈ M := by
  classical
  have hinj : Set.InjOn Prod.fst (M : Set (Fin m × Fin k)) := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (hu : u₁ = u₂)
    subst hu
    exact Prod.ext rfl (hM.2.1 u₁ v₁ v₂ h₁ h₂)
  have himg : M.image Prod.fst = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_univ, Fintype.card_fin]
  have hu : u ∈ M.image Prod.fst := by rw [himg]; exact Finset.mem_univ u
  obtain ⟨⟨u', v⟩, hmem, rfl⟩ := Finset.mem_image.mp hu
  exact ⟨v, hmem⟩

/-- Soundness of center extraction: whenever `jonesFeasibleRadius d Q col cap L r` holds (with
`Q.toList`-equivalent `L` and `0 ≤ r`), `jonesExtractCenters` produces a feasible fair center
solution for `Q` of radius at most `3 * r`. -/
theorem jonesExtractCenters_spec [Fintype ι] {d : V → V → ℝ}
    (hself : ∀ x, d x x = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {Q : Finset V} (hQ : Q.Nonempty) {col : V → ι} {cap : ι → ℕ}
    {L : List V} (hL : ∀ q, q ∈ L ↔ q ∈ Q) {r : ℝ} (hr : 0 ≤ r)
    (hfeas : jonesFeasibleRadius d Q col cap L r) :
    let S := greedySeparated d r L
    IsFairSolution Q col cap (jonesExtractCenters d Q col cap S r) ∧
      clusterRadius d Q (jonesExtractCenters d Q col cap S r) ≤ ((3 * r : ℝ) : WithTop ℝ) := by
  classical
  intro S
  let G := jonesGraph d Q col cap S r
  let M := (bipartiteMatching G).matching
  have hM : IsMatching G M := (bipartiteMatching_correct G).1.1
  have hMcard : M.card = S.length := hfeas
  -- Every left vertex `u : Fin S.length` has a matched partner and a valid witness in `Q`.
  have hmatch : ∀ u : Fin S.length,
      ∃ v, (u, v) ∈ M ∧ ∃ q ∈ Q, col q = (colorSlotEquiv cap |>.symm v).1 ∧ d (S.get u) q ≤ r := by
    intro u
    obtain ⟨v, hv⟩ := exists_partner_of_matching_card_eq hM hMcard u
    have hedge : G (u, v) = true := hM.1 (u, v) hv
    simp only [G, jonesGraph, decide_eq_true_eq] at hedge
    exact ⟨v, hv, hedge⟩
  let f : Fin S.length → V := fun u ↦ Classical.choose (Classical.choose_spec (hmatch u)).2
  let slot : Fin S.length → Fin (∑ i : ι, cap i) := fun u ↦ Classical.choose (hmatch u)
  have hf_eq : jonesExtractCenters d Q col cap S r = Finset.univ.image f := by
    ext x
    simp only [jonesExtractCenters, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu⟩
      split_ifs at hu with h'
      · exact ⟨u, hu⟩
      · exact absurd (hmatch u) h'
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      split_ifs with h'
      · exact hu
      · exact absurd (hmatch u) h'
  have hslot_mem : ∀ u, (u, slot u) ∈ M := fun u ↦ (Classical.choose_spec (hmatch u)).1
  have hslot_inj : Function.Injective slot := fun u₁ u₂ hEq ↦
    hM.2.2 u₁ u₂ (slot u₁) (hslot_mem u₁) (hEq ▸ hslot_mem u₂)
  have hf_spec : ∀ u, f u ∈ Q ∧ col (f u) = (colorSlotEquiv cap |>.symm (slot u)).1 ∧
      d (S.get u) (f u) ≤ r := fun u ↦
    Classical.choose_spec (Classical.choose_spec (hmatch u)).2
  constructor
  · rw [isFairSolution_iff, hf_eq]
    refine ⟨?_, fun i ↦ ?_⟩
    · intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hf_spec u).1
    · have hsub : (Finset.univ.image f).filter (fun v ↦ col v = i) ⊆
          (Finset.univ.filter fun u : Fin S.length ↦
            (colorSlotEquiv cap |>.symm (slot u)).1 = i).image f := by
        intro x hx
        obtain ⟨hxImg, hxCol⟩ := Finset.mem_filter.mp hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxImg
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
          ⟨Finset.mem_univ u, (hf_spec u).2.1.symm.trans hxCol⟩, rfl⟩
      have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
      -- Inject filtered `u`s into `Fin (cap i)` via `colorSlotEquiv.symm (slot u)`.
      let U := Finset.univ.filter fun u : Fin S.length ↦
        (colorSlotEquiv cap |>.symm (slot u)).1 = i
      let g : U → Fin (cap i) := fun u ↦
        Fin.cast (congrArg cap (Finset.mem_filter.mp u.2).2)
          (colorSlotEquiv cap |>.symm (slot u.1)).2
      have hginj : Function.Injective g := by
        intro u₁ u₂ hEq
        have h1' : (colorSlotEquiv cap |>.symm (slot u₁.1)).1 = i :=
          (Finset.mem_filter.mp u₁.2).2
        have h2' : (colorSlotEquiv cap |>.symm (slot u₂.1)).1 = i :=
          (Finset.mem_filter.mp u₂.2).2
        have hval : ((colorSlotEquiv cap |>.symm (slot u₁.1)).2 : ℕ) =
            ((colorSlotEquiv cap |>.symm (slot u₂.1)).2 : ℕ) := by
          simpa [g] using congrArg Fin.val hEq
        have hSigma : (colorSlotEquiv cap |>.symm (slot u₁.1)) =
            (colorSlotEquiv cap |>.symm (slot u₂.1)) := by
          rcases hs₁ : (colorSlotEquiv cap |>.symm (slot u₁.1)) with ⟨i₁, k₁⟩
          rcases hs₂ : (colorSlotEquiv cap |>.symm (slot u₂.1)) with ⟨i₂, k₂⟩
          rw [hs₁] at h1' hval
          rw [hs₂] at h2' hval
          subst h1'
          subst h2'
          exact congrArg (Sigma.mk _) (Fin.ext hval)
        exact Subtype.ext (hslot_inj ((colorSlotEquiv cap).symm.injective hSigma))
      have h2 : U.card ≤ cap i := by
        have := Fintype.card_le_of_injective g hginj
        simpa only [Fintype.card_coe, Fintype.card_fin] using this
      exact h1.trans h2
  · rw [clusterRadius_le_coe_iff hQ, hf_eq]
    intro p hpQ
    obtain ⟨s, hsS, hps⟩ := greedySeparated_cover hself hr ((hL p).mpr hpQ)
    obtain ⟨u, rfl⟩ := List.mem_iff_get.mp hsS
    refine ⟨f u, Finset.mem_image_of_mem f (Finset.mem_univ u), ?_⟩
    exact (htri p (S.get u) (f u)).trans (by linarith [(hf_spec u).2.2])

/-- Completeness at `r = OPT_Q`: the optimal fair center radius `optFairRadiusReal d Q col cap`
always satisfies `jonesFeasibleRadius d Q col cap L (optFairRadiusReal d Q col cap)`. -/
theorem jonesFeasibleRadius_opt [Fintype ι] {d : V → V → ℝ}
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {Q : Finset V} (hQ : Q.Nonempty) {col : V → ι} {cap : ι → ℕ}
    (hcap : ∀ i, 0 < cap i) {L : List V} (hL : ∀ q, q ∈ L ↔ q ∈ Q) :
    jonesFeasibleRadius d Q col cap L (optFairRadiusReal d Q col cap) := by
  classical
  let r := optFairRadiusReal d Q col cap
  let S := greedySeparated d r L
  let G := jonesGraph d Q col cap S r
  obtain ⟨C, hC, _, hCrad⟩ := exists_optFairSolution_real (d := d) (col := col) hQ hcap
  have hCiff := isFairSolution_iff.mp hC
  -- Every `S[u]` lies in `Q`, hence within `r` of some optimal center `c(u) ∈ C`.
  have hcov : ∀ u : Fin S.length, ∃ c ∈ C, d (S.get u) c ≤ r := fun u ↦
    (clusterRadius_le_coe_iff hQ).mp hCrad.le (S.get u)
      ((hL _).mp (mem_of_mem_greedySeparated (List.get_mem S u)))
  choose cStar hcStarMem hcStarDist using hcov
  -- By `2r`-separation of `S`, `cStar : Fin S.length → V` is injective.
  have hcStarInj : Function.Injective cStar := by
    intro u₁ u₂ hEq
    by_contra hne
    have hpair := greedySeparated_pairwise (d := d) (r := r) L
    have hgt : 2 * r < d (S.get u₁) (S.get u₂) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
      · exact List.pairwise_iff_get.mp hpair u₁ u₂ hlt
      · rw [hsymm]
        exact List.pairwise_iff_get.mp hpair u₂ u₁ hgt'
    have htri' : d (S.get u₁) (S.get u₂) ≤ d (S.get u₁) (cStar u₁) + d (cStar u₁) (S.get u₂) :=
      htri _ _ _
    have hd2 : d (cStar u₁) (S.get u₂) ≤ r := by
      rw [hsymm, hEq]
      exact hcStarDist u₂
    linarith [hcStarDist u₁]
  -- Assign each `c ∈ C` a distinct color slot of color `col c`.
  have hslot_exist : ∀ i : ι,
      ∃ e : {x // x ∈ C.filter fun v ↦ col v = i} ↪ Fin (cap i), True := fun i ↦ by
    have hle : Fintype.card {x // x ∈ C.filter fun v ↦ col v = i} ≤ Fintype.card (Fin (cap i)) := by
      simpa only [Fintype.card_coe, Fintype.card_fin] using hCiff.2 i
    exact ⟨Function.Embedding.nonempty_of_card_le hle |>.some, trivial⟩
  choose eColor _ using hslot_exist
  let φ : Fin S.length → Fin (∑ i : ι, cap i) := fun u ↦
    colorSlotEquiv cap ⟨col (cStar u),
      eColor (col (cStar u)) ⟨cStar u, Finset.mem_filter.mpr ⟨hcStarMem u, rfl⟩⟩⟩
  have hφInj : Function.Injective φ := by
    intro u₁ u₂ hEq
    have hSig := (colorSlotEquiv cap).injective hEq
    have hcol : col (cStar u₁) = col (cStar u₂) := congrArg Sigma.fst hSig
    have hheq : HEq
        (eColor (col (cStar u₁)) ⟨cStar u₁, Finset.mem_filter.mpr ⟨hcStarMem u₁, rfl⟩⟩)
        (eColor (col (cStar u₂)) ⟨cStar u₂, Finset.mem_filter.mpr ⟨hcStarMem u₂, rfl⟩⟩) :=
      (Sigma.mk.inj_iff.mp hSig).2
    have hsubEq : ∀ (i₁ i₂ : ι) (hi : i₁ = i₂)
        (x₁ : {x // x ∈ C.filter fun v ↦ col v = i₁})
        (x₂ : {x // x ∈ C.filter fun v ↦ col v = i₂}),
        HEq (eColor i₁ x₁) (eColor i₂ x₂) → x₁.1 = x₂.1 := by
      rintro i₁ _ rfl x₁ x₂ h
      exact congrArg Subtype.val ((eColor i₁).injective (eq_of_heq h))
    exact hcStarInj (hsubEq _ _ hcol _ _ hheq)
  let MStar : Finset (Fin S.length × Fin (∑ i : ι, cap i)) :=
    Finset.univ.image fun u ↦ (u, φ u)
  have hMStar : IsMatching G MStar := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
      simp only [G, jonesGraph, decide_eq_true_eq]
      refine ⟨cStar u, hCiff.1 (hcStarMem u), ?_, hcStarDist u⟩
      simp [φ]
    · intro u v₁ v₂ h₁ h₂
      obtain ⟨u₁, _, he₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨u₂, _, he₂⟩ := Finset.mem_image.mp h₂
      have hu₁ : u₁ = u := (Prod.mk.inj he₁).1
      have hu₂ : u₂ = u := (Prod.mk.inj he₂).1
      subst hu₁; subst hu₂
      exact (Prod.mk.inj he₁).2.symm.trans (Prod.mk.inj he₂).2
    · intro u₁ u₂ v h₁ h₂
      obtain ⟨a₁, _, he₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨a₂, _, he₂⟩ := Finset.mem_image.mp h₂
      have ha₁ : a₁ = u₁ := (Prod.mk.inj he₁).1
      have ha₂ : a₂ = u₂ := (Prod.mk.inj he₂).1
      subst ha₁; subst ha₂
      exact hφInj ((Prod.mk.inj he₁).2.trans (Prod.mk.inj he₂).2.symm)
  have hMStarCard : MStar.card = S.length := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨hMax, _, _⟩ := bipartiteMatching_correct G
  have hge : S.length ≤ (bipartiteMatching G).matching.card :=
    le_trans hMStarCard.ge (hMax.2 MStar hMStar)
  have hle : (bipartiteMatching G).matching.card ≤ S.length := by
    have hinj : Set.InjOn Prod.fst
        ((bipartiteMatching G).matching : Set (Fin S.length × Fin (∑ i : ι, cap i))) := by
      rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (hu : u₁ = u₂)
      subst hu
      exact Prod.ext rfl (hMax.1.2.1 u₁ v₁ v₂ h₁ h₂)
    calc
      (bipartiteMatching G).matching.card = ((bipartiteMatching G).matching.image Prod.fst).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin S.length)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = S.length := by simp
  exact le_antisymm hle hge

/-- **Sequential 3-approximation algorithm for fair center clustering** (Jones–Nguyen–Nguyen,
ICML 2020): searches over all pairwise distances in `Q` for the smallest threshold `r` passing
the maximum-bipartite-matching test (`Cslib.Algorithms.Lean.MaxFlow.bipartiteMatching`), and
returns the extracted feasible center set. -/
@[nolint defsWithUnderscore]
noncomputable def jonesFairCenter [Fintype ι] (d : V → V → ℝ) (col : V → ι) (cap : ι → ℕ)
    (Q : Finset V) : Finset V := by
  classical
  let L := Q.toList
  let cand := ((Q ×ˢ Q).image fun p ↦ d p.1 p.2).filter (jonesFeasibleRadius d Q col cap L)
  exact if h : cand.Nonempty then
    let rMin := cand.min' h
    jonesExtractCenters d Q col cap (greedySeparated d rMin L) rMin
  else
    ∅

/-- **Unconditional 3-approximation theorem for `jonesFairCenter`** (Jones–Nguyen–Nguyen 2020):
on any metric/pseudometric distance `d` and positive capacities `cap`, `jonesFairCenter` is a
3-approximate sequential fair center algorithm under standard Lean axioms. -/
theorem jonesFairCenter_isApproxFairCenterAlg [Fintype ι] {d : V → V → ℝ}
    (hself : ∀ x, d x x = 0) (hnonneg : ∀ x y, 0 ≤ d x y)
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (col : V → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i) :
    IsApproxFairCenterAlg d col cap 3 (jonesFairCenter d col cap) := by
  classical
  intro Q hQ
  let L := Q.toList
  have hL : ∀ q, q ∈ L ↔ q ∈ Q := fun q ↦ Finset.mem_toList
  let cand := ((Q ×ˢ Q).image fun p ↦ d p.1 p.2).filter (jonesFeasibleRadius d Q col cap L)
  have hopt_mem : optFairRadiusReal d Q col cap ∈ cand := by
    obtain ⟨p, hp, c, hc, hpc⟩ := optFairRadiusReal_exists_dist (d := d) (col := col) hQ hcap
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p, c), Finset.mem_product.mpr ⟨hp, hc⟩,
      hpc⟩, jonesFeasibleRadius_opt hsymm htri hQ hcap hL⟩
  have hne : cand.Nonempty := ⟨optFairRadiusReal d Q col cap, hopt_mem⟩
  let rMin := cand.min' hne
  have hrMin_mem : rMin ∈ cand := Finset.min'_mem cand hne
  have hrMin_feas : jonesFeasibleRadius d Q col cap L rMin := (Finset.mem_filter.mp hrMin_mem).2
  have hrMin_nonneg : 0 ≤ rMin := by
    obtain ⟨⟨x, y⟩, _, hxy⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hrMin_mem).1
    exact hxy ▸ hnonneg x y
  have hrMin_le : rMin ≤ optFairRadiusReal d Q col cap := Finset.min'_le cand _ hopt_mem
  have hspec := jonesExtractCenters_spec hself htri hQ hL hrMin_nonneg hrMin_feas
  have hEq : jonesFairCenter d col cap Q =
      jonesExtractCenters d Q col cap (greedySeparated d rMin L) rMin := by
    simp only [jonesFairCenter, L, cand, hne, ↓reduceDIte, rMin]
  rw [hEq]
  refine ⟨hspec.1, hspec.2.trans ?_⟩
  exact WithTop.coe_le_coe.mpr (by linarith)

end SequentialAlgorithm

end Papers.arxiv_2503_05260
