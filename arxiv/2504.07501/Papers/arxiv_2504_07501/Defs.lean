module

/-
Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Xiangge Liu, Yong Lu, Caili Jia, Qiannan
  Zhou, Yue Cui, "Distance signless Laplacian spectral radius and tough graphs involving
  minimun degree", arXiv:2504.07501, https://arxiv.org/abs/2504.07501v2. Public domain dedication
  under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
  warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
  formalized in Lean 4; no endorsement by the original authors is implied. See
  README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.ExtremalGraphTheory.SeparatedPartition
public import PaperLib.Combinatorics.SimpleGraph.Fragment
public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Structural Graph Helpers for `arXiv:2504.07501`

Defines `t`-toughness (`IsTough`), Enomoto's toughness variant (`HasTauPrimeGe`), and
transmission-regularity (`IsTransmissionRegular`) on canonical `SimpleGraph` and
`SimpleGraph.componentsCard` carriers, together with spanning-subgraph distance monotonicity,
`2`-connectivity cut lower bounds, and deleted-vertex component counts and diameter-2 distance
identities for `SimpleGraph.joinCliqueUnion` and `SimpleGraph.extremalJoinClique`, proved under
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2504_07501.IsTough`: Chvátal's `t`-toughness on `SimpleGraph`.
- `Papers.arxiv_2504_07501.HasTauPrimeGe`: Enomoto's toughness variant `τ'(G) ≥ t`.
- `Papers.arxiv_2504_07501.IsTransmissionRegular`: equal vertex transmissions in a finite graph.
- `Papers.arxiv_2504_07501.dist_joinCliqueUnion`, `dist_extremalJoinClique`: exact distances in
  clique-join graphs.
- `Papers.arxiv_2504_07501.componentsCard_extremalJoinClique_inl`,
  `not_isTough_extremalJoinClique`: component counts and non-toughness of extremal clique joins.

## Source correspondence
- `arXiv:2504.07501v2` (`lu.tex`, Section 1 definitions, lines
  54–93).

## Formalization Notes
- None in this module; see `README.md#formalization-notes` for statement discrepancies in later
  sections.
-/

public section

namespace Papers.arxiv_2504_07501

open SimpleGraph

/-! ### 1. Toughness, Enomoto's Parameter `τ'`, and Transmission-Regularity -/

section Definitions

variable {V W : Type*}

/-- A simple graph `G` is **`t`-tough** if `G` is connected and every finite vertex cut `S`
(meaning `2 ≤ G.componentsCard (S : Set V)`) satisfies `t * c(G - S) ≤ |S|`. -/
def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  G.Connected ∧
    ∀ S : Finset V, 2 ≤ G.componentsCard (S : Set V) →
      t * (G.componentsCard (S : Set V) : ℝ) ≤ (S.card : ℝ)

theorem isTough_def (G : SimpleGraph V) (t : ℝ) :
    IsTough G t =
      (G.Connected ∧
        ∀ S : Finset V, 2 ≤ G.componentsCard (S : Set V) →
          t * (G.componentsCard (S : Set V) : ℝ) ≤ (S.card : ℝ)) := by rfl

@[simp]
theorem isTough_iff {G : SimpleGraph V} {t : ℝ} :
    IsTough G t ↔
      G.Connected ∧
        ∀ S : Finset V, 2 ≤ G.componentsCard (S : Set V) →
          t * (G.componentsCard (S : Set V) : ℝ) ≤ (S.card : ℝ) := by rfl

/-- Every `t`-tough graph is connected. -/
theorem IsTough.connected {G : SimpleGraph V} {t : ℝ} (h : IsTough G t) :
    G.Connected := by exact h.1

/-- In a `t`-tough graph, every finite vertex cut `S` (`2 ≤ c(G - S)`) satisfies
`t * c(G - S) ≤ |S|`. -/
theorem IsTough.mul_componentsCard_le {G : SimpleGraph V} {t : ℝ} (h : IsTough G t)
    {S : Finset V} (hS : 2 ≤ G.componentsCard (S : Set V)) :
    t * (G.componentsCard (S : Set V) : ℝ) ≤ (S.card : ℝ) := by
  exact h.2 S hS

/-- A connected graph fails to be `t`-tough iff there exists a finite vertex subset `S` with
`2 ≤ c(G - S)` and `|S| < t * c(G - S)`. -/
theorem not_isTough_iff_of_connected {G : SimpleGraph V} (hG : G.Connected) {t : ℝ} :
    ¬ IsTough G t ↔
      ∃ S : Finset V, 2 ≤ G.componentsCard (S : Set V) ∧
        (S.card : ℝ) < t * (G.componentsCard (S : Set V) : ℝ) := by
  simp only [isTough_iff, hG, true_and, not_forall, not_le, exists_prop]

/-- Set-level characterization of `IsTough` on finite vertex types. -/
theorem isTough_iff_set [Finite V] {G : SimpleGraph V} {t : ℝ} :
    IsTough G t ↔
      G.Connected ∧
        ∀ S : Set V, 2 ≤ G.componentsCard S →
          t * (G.componentsCard S : ℝ) ≤ (S.ncard : ℝ) := by
  classical
  constructor
  · rintro ⟨hG, hS⟩
    refine ⟨hG, fun S hcomp ↦ ?_⟩
    have hfin := Set.toFinite S
    have hle := hS hfin.toFinset (by simpa [Set.Finite.coe_toFinset] using hcomp)
    simpa [Set.ncard_eq_toFinset_card S hfin] using hle
  · rintro ⟨hG, hS⟩
    refine ⟨hG, fun S hcomp ↦ ?_⟩
    have hset := hS (S : Set V) hcomp
    simpa [Set.ncard_coe_finset] using hset

private lemma iso_map_symm_coe {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Finset W) :
    ((S.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) = e ⁻¹' (S : Set W) := by
  ext v
  rw [Finset.mem_coe, Finset.mem_map, Set.mem_preimage]
  constructor
  · rintro ⟨w, hw, hwv⟩
    change e.symm w = v at hwv
    rw [← hwv, e.apply_symm_apply]
    exact hw
  · intro hv
    exact ⟨e v, hv, e.symm_apply_apply v⟩

private lemma iso_isTough_mp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {t : ℝ} (hG : IsTough G t) : IsTough H t := by
  refine ⟨e.connected_iff.mp hG.connected, fun S hS ↦ ?_⟩
  let S' : Finset V := S.map e.symm.toEquiv.toEmbedding
  have hcomp : G.componentsCard (S' : Set V) = H.componentsCard (S : Set W) := by
    rw [iso_map_symm_coe e S, e.componentsCard_preimage]
  have hcard : S'.card = S.card := Finset.card_map _
  have hle := hG.2 S' (hcomp.symm ▸ hS)
  rwa [hcomp, hcard] at hle

/-- Graph isomorphisms preserve and reflect `IsTough`. -/
theorem iso_isTough_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {t : ℝ} : IsTough G t ↔ IsTough H t :=
  ⟨iso_isTough_mp e, iso_isTough_mp e.symm⟩

/-- Every nonempty complete graph `⊤` is `t`-tough for all `t`. -/
theorem isTough_top [Nonempty V] (t : ℝ) : IsTough (⊤ : SimpleGraph V) t := by
  classical
  refine ⟨connected_top, fun S hcomp ↦ ?_⟩
  exfalso
  rcases isEmpty_or_nonempty ((S : Set V)ᶜ : Set V) with hE | hNE
  · have : IsEmpty ((⊤ : SimpleGraph V).induce (S : Set V)ᶜ).ConnectedComponent :=
      ⟨fun c ↦ by
        induction c using Quot.ind with
        | _ v => exact hE.false v⟩
    have hzero : (⊤ : SimpleGraph V).componentsCard (S : Set V) = 0 := by
      rw [componentsCard_def]
      exact Nat.card_of_isEmpty
    omega
  · have hconn : ((⊤ : SimpleGraph V).induce (S : Set V)ᶜ).Connected := by
      refine ⟨fun x y ↦ ?_⟩
      by_cases hxy : x = y
      · subst hxy; exact Reachable.refl _
      · exact Adj.reachable (Subtype.coe_ne_coe.mpr hxy)
    have hone : (⊤ : SimpleGraph V).componentsCard (S : Set V) = 1 := by
      rw [componentsCard_def]
      have : Unique ((⊤ : SimpleGraph V).induce (S : Set V)ᶜ).ConnectedComponent :=
        ⟨⟨((⊤ : SimpleGraph V).induce (S : Set V)ᶜ).connectedComponentMk hNE.some⟩, fun c ↦ by
          induction c using Quot.ind with
          | _ v => exact Quot.sound (hconn v hNE.some)⟩
      exact Nat.card_unique
    omega

/-- Enomoto's toughness-variant condition `τ'(G) ≥ t`: `G` is connected and every finite `S` with
`2 ≤ c(G - S)` satisfies `t * (c(G - S) - 1) ≤ |S|`. -/
def HasTauPrimeGe (G : SimpleGraph V) (t : ℝ) : Prop :=
  G.Connected ∧
    ∀ S : Finset V, 2 ≤ G.componentsCard (S : Set V) →
      t * ((G.componentsCard (S : Set V) - 1 : ℕ) : ℝ) ≤ (S.card : ℝ)

theorem hasTauPrimeGe_def (G : SimpleGraph V) (t : ℝ) :
    HasTauPrimeGe G t =
      (G.Connected ∧
        ∀ S : Finset V, 2 ≤ G.componentsCard (S : Set V) →
          t * ((G.componentsCard (S : Set V) - 1 : ℕ) : ℝ) ≤ (S.card : ℝ)) := by rfl

@[simp]
theorem hasTauPrimeGe_iff {G : SimpleGraph V} {t : ℝ} :
    HasTauPrimeGe G t ↔
      G.Connected ∧
        ∀ S : Finset V, 2 ≤ G.componentsCard (S : Set V) →
          t * ((G.componentsCard (S : Set V) - 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by rfl

/-- Every graph satisfying `HasTauPrimeGe G t` is connected. -/
theorem HasTauPrimeGe.connected {G : SimpleGraph V} {t : ℝ} (h : HasTauPrimeGe G t) :
    G.Connected := by exact h.1

/-- A connected graph fails `HasTauPrimeGe G t` iff some finite cut `S` has `2 ≤ c(G - S)` and
`|S| < t * (c(G - S) - 1)`. -/
theorem not_hasTauPrimeGe_iff_of_connected {G : SimpleGraph V}
    (hG : G.Connected) {t : ℝ} :
    ¬ HasTauPrimeGe G t ↔
      ∃ S : Finset V, 2 ≤ G.componentsCard (S : Set V) ∧
        (S.card : ℝ) < t * ((G.componentsCard (S : Set V) - 1 : ℕ) : ℝ) := by
  simp only [hasTauPrimeGe_iff, hG, true_and, not_forall, not_le, exists_prop]

/-- For `0 ≤ t`, `t`-toughness implies Enomoto's condition `HasTauPrimeGe G t`. -/
theorem IsTough.hasTauPrimeGe {G : SimpleGraph V} {t : ℝ} (ht : 0 ≤ t)
    (h : IsTough G t) : HasTauPrimeGe G t := by
  refine ⟨h.connected, fun S hS ↦ ?_⟩
  have h1 : ((G.componentsCard (S : Set V) - 1 : ℕ) : ℝ) ≤ (G.componentsCard (S : Set V) : ℝ) := by
    exact_mod_cast Nat.sub_le _ 1
  exact (mul_le_mul_of_nonneg_left h1 ht).trans (h.2 S hS)

private lemma iso_hasTauPrimeGe_mp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {t : ℝ} (hG : HasTauPrimeGe G t) : HasTauPrimeGe H t := by
  refine ⟨e.connected_iff.mp hG.connected, fun S hS ↦ ?_⟩
  let S' : Finset V := S.map e.symm.toEquiv.toEmbedding
  have hcomp : G.componentsCard (S' : Set V) = H.componentsCard (S : Set W) := by
    rw [iso_map_symm_coe e S, e.componentsCard_preimage]
  have hcard : S'.card = S.card := Finset.card_map _
  have hle := hG.2 S' (hcomp.symm ▸ hS)
  rwa [hcomp, hcard] at hle

/-- Graph isomorphisms preserve and reflect `HasTauPrimeGe`. -/
theorem iso_hasTauPrimeGe_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {t : ℝ} : HasTauPrimeGe G t ↔ HasTauPrimeGe H t :=
  ⟨iso_hasTauPrimeGe_mp e, iso_hasTauPrimeGe_mp e.symm⟩

/-- A finite simple graph `G` is **transmission-regular** if all vertices have equal
transmission. -/
def IsTransmissionRegular [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ u v : V, G.transmission u = G.transmission v

theorem isTransmissionRegular_def [Fintype V] (G : SimpleGraph V) :
    IsTransmissionRegular G = ∀ u v : V, G.transmission u = G.transmission v := by rfl

@[simp]
theorem isTransmissionRegular_iff [Fintype V] {G : SimpleGraph V} :
    IsTransmissionRegular G ↔ ∀ u v : V, G.transmission u = G.transmission v := by rfl

/-- A nonempty finite graph is transmission-regular iff all vertices share a common transmission
`k`. -/
theorem isTransmissionRegular_iff_exists [Fintype V] [Nonempty V] {G : SimpleGraph V} :
    IsTransmissionRegular G ↔ ∃ k : ℕ, ∀ v : V, G.transmission v = k := by
  constructor
  · intro h
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨G.transmission v₀, fun v ↦ h v v₀⟩
  · rintro ⟨k, hk⟩ u v
    rw [hk u, hk v]

end Definitions

/-! ### 2. Distance Monotonicity and Vertex-Cut Lower Bounds -/

section DistanceAndConnectivity

variable {V : Type*}

/-- Spanning supergraphs do not increase shortest-path distances between reachable vertices. -/
theorem dist_anti_of_le_reachable {G G' : SimpleGraph V} (hle : G ≤ G') {u v : V}
    (hreach : G.Reachable u v) : G'.dist u v ≤ G.dist u v := by
  have hreach' : G'.Reachable u v := hreach.mono hle
  rw [← Nat.cast_le (α := ENat), hreach.coe_dist_eq_edist, hreach'.coe_dist_eq_edist]
  exact edist_anti hle

/-- In a connected graph, any separator `S` leaving at least `2` components is nonempty. -/
theorem nonempty_of_two_le_componentsCard {G : SimpleGraph V} (hG : G.Connected) {S : Finset V}
    (hS : 2 ≤ G.componentsCard (S : Set V)) : S.Nonempty := by
  by_contra hE
  rw [Finset.not_nonempty_iff_eq_empty] at hE
  subst hE
  rw [Finset.coe_empty, componentsCard_empty_of_connected hG] at hS
  omega

/-- A separator `S` leaving at least `2` components is a vertex cutset (`IsVertexCut`). -/
theorem isVertexCut_of_two_le_componentsCard {G : SimpleGraph V} {S : Finset V}
    (hS : 2 ≤ G.componentsCard (S : Set V)) : G.IsVertexCut (S : Set V) := by
  rw [isVertexCut_def]
  left
  intro hconn
  have : Subsingleton (G.induce (S : Set V)ᶜ).ConnectedComponent := by
    obtain ⟨v₀⟩ := hconn.nonempty
    exact ⟨fun a b ↦ by
      induction a using Quot.ind with
      | _ u =>
        induction b using Quot.ind with
        | _ w => exact Quot.sound (hconn u w)⟩
  have hone : G.componentsCard (S : Set V) = 1 := by
    rw [componentsCard_def]
    have : Nonempty (G.induce (S : Set V)ᶜ).ConnectedComponent :=
      ⟨(G.induce (S : Set V)ᶜ).connectedComponentMk hconn.nonempty.some⟩
    exact Nat.card_unique
  omega

/-- In a `2`-vertex-connected graph, every separator leaving at least `2` components has
cardinality at least `2`. -/
theorem two_le_card_of_two_le_componentsCard {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {S : Finset V} (hS : 2 ≤ G.componentsCard (S : Set V)) :
    2 ≤ S.card := by
  have hcut := isVertexCut_of_two_le_componentsCard hS
  have henc := h2.le_encard_of_isVertexCut hcut
  simpa using henc

/-- For `s ≥ 2` and `1 ≤ a + b * p`, `extremalJoinClique s a b p` is `2`-vertex-connected. -/
theorem isVertexConnected_two_extremalJoinClique {s a b p : ℕ} (hs : 2 ≤ s)
    (hrest : 1 ≤ a + b * p) :
    (extremalJoinClique s a b p).IsVertexConnected 2 := by
  classical
  rw [isVertexConnected_iff]
  have hcard3 : (2 : ℕ∞) + 1 ≤ Fintype.card (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) := by
    rw [card_extremalJoinClique_verts, show (2 : ℕ∞) + 1 = ((3 : ℕ) : ℕ∞) from rfl]
    exact_mod_cast (by omega : 3 ≤ s + a + b * p)
  refine ⟨by simpa using hcard3, fun S hS ↦ ?_⟩
  have hfin : S.Finite := Set.toFinite S
  let Sf : Finset (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) := hfin.toFinset
  have hSf_card : Sf.card < 2 := by
    have henc : (Sf.card : ℕ∞) < (2 : ℕ∞) := by
      rwa [← hfin.encard_eq_coe_toFinset_card]
    exact_mod_cast henc
  have hex : ∃ u : Fin s, Sum.inl u ∉ S := by
    let im : Finset (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) := Finset.univ.image Sum.inl
    have him_card : im.card = s := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    have hsub : ∃ x ∈ im, x ∉ Sf := by
      by_contra! hall
      have hle := Finset.card_le_card hall
      omega
    obtain ⟨x, hx_im, hx_not⟩ := hsub
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx_im
    exact ⟨u, fun hxS ↦ hx_not (hfin.mem_toFinset.mpr hxS)⟩
  obtain ⟨u₀, hu₀⟩ := hex
  have hreach : ∀ y : ↥(Sᶜ : Set _),
      ((extremalJoinClique s a b p).induce Sᶜ).Reachable ⟨.inl u₀, hu₀⟩ y := by
    rintro ⟨v | w, hv⟩
    · by_cases huv : u₀ = v
      · subst huv; exact Reachable.refl _
      · exact Adj.reachable (by simp [huv])
    · exact Adj.reachable (by simp)
  exact fun x y ↦ (hreach x).symm.trans (hreach y)

end DistanceAndConnectivity

/-! ### 3. Distances, Edge Counts, and Non-Toughness for Clique Joins -/

section JoinDistancesAndComponents

variable {V ι : Type*}

/-- Every pair of distinct vertices in `joinCliqueUnion s ns` (`s ≥ 1`) has distance `1` if they
are adjacent and `2` otherwise. -/
theorem dist_joinCliqueUnion {ι : Type*} {s : ℕ} (hs : 1 ≤ s) (ns : ι → ℕ)
    {u v : Fin s ⊕ Σ i : ι, Fin (ns i)} (hne : u ≠ v) [Decidable ((joinCliqueUnion s ns).Adj u v)] :
    (joinCliqueUnion s ns).dist u v = if (joinCliqueUnion s ns).Adj u v then 1 else 2 := by
  split_ifs with hadj
  · exact dist_eq_one_iff_adj.mpr hadj
  · have hconn := connected_joinCliqueUnion hs ns
    have hgt1 : 1 < (joinCliqueUnion s ns).dist u v :=
      hconn.one_lt_dist_of_ne_of_not_adj hne hadj
    let w0 : Fin s ⊕ Σ i : ι, Fin (ns i) := .inl ⟨0, hs⟩
    have h1 : (joinCliqueUnion s ns).Adj u w0 := by
      rcases u with a | a
      · intro h0
        apply hadj
        rcases v with b | b
        · simp only [joinCliqueUnion_adj_inl]
          intro hab
          exact hne (congrArg Sum.inl hab)
        · exact joinCliqueUnion_adj_inl_inr a b
      · exact joinCliqueUnion_adj_inr_inl a ⟨0, hs⟩
    have h2 : (joinCliqueUnion s ns).Adj w0 v := by
      rcases v with b | b
      · intro h0
        apply hadj
        rcases u with a | a
        · simp only [joinCliqueUnion_adj_inl]
          intro hab
          exact hne (congrArg Sum.inl hab)
        · exact joinCliqueUnion_adj_inr_inl a b
      · exact joinCliqueUnion_adj_inl_inr ⟨0, hs⟩ b
    have hle2 : (joinCliqueUnion s ns).dist u v ≤ 2 :=
      (dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans (by simp)
    omega

/-- Every pair of distinct vertices in `extremalJoinClique s a b p` (`s ≥ 1`) has distance `1` if
adjacent and `2` otherwise. -/
theorem dist_extremalJoinClique {s : ℕ} (hs : 1 ≤ s) (a b p : ℕ)
    {u v : Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)} (hne : u ≠ v)
    [Decidable ((extremalJoinClique s a b p).Adj u v)] :
    (extremalJoinClique s a b p).dist u v =
      if (extremalJoinClique s a b p).Adj u v then 1 else 2 := by
  split_ifs with hadj
  · exact dist_eq_one_iff_adj.mpr hadj
  · have hconn := connected_extremalJoinClique hs a b p
    have hgt1 : 1 < (extremalJoinClique s a b p).dist u v :=
      hconn.one_lt_dist_of_ne_of_not_adj hne hadj
    let w0 : Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p) := .inl ⟨0, hs⟩
    have h1 : (extremalJoinClique s a b p).Adj u w0 := by
      rcases u with x | x
      · intro h0
        apply hadj
        rcases v with y | y
        · exact extremalJoinClique_adj_inl.mpr fun hxy ↦ hne (congrArg Sum.inl hxy)
        · exact extremalJoinClique_adj_inl_inr x y
      · exact extremalJoinClique_adj_inr_inl x ⟨0, hs⟩
    have h2 : (extremalJoinClique s a b p).Adj w0 v := by
      rcases v with y | y
      · intro h0
        apply hadj
        rcases u with x | x
        · exact extremalJoinClique_adj_inl.mpr fun hxy ↦ hne (congrArg Sum.inl hxy)
        · exact extremalJoinClique_adj_inr_inl x y
      · exact extremalJoinClique_adj_inl_inr ⟨0, hs⟩ y
    have hle2 : (extremalJoinClique s a b p).dist u v ≤ 2 :=
      (dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans (by simp)
    omega

/-- Exact transmission of every vertex in a finite graph where every distinct non-adjacent pair has
distance at most `2`: `Tr(v) = 2 * (n - 1) - deg(v)`. -/
theorem transmission_eq_two_mul_sub_degree_of_dist_le_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hdiam : ∀ u v : V, G.dist u v ≤ 2) (v : V) :
    G.transmission v = 2 * (Fintype.card V - 1) - G.degree v := by
  classical
  have hsum : G.transmission v + G.degree v = 2 * (Fintype.card V - 1) := by
    rw [transmission_def, ← card_neighborFinset_eq_degree]
    have hcard_eq : (G.neighborFinset v).card = ∑ u : V, if G.Adj u v then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp [mem_neighborFinset, adj_comm]
    rw [hcard_eq]
    have hcomm : ∑ x : V, G.dist v x = ∑ u : V, G.dist u v :=
      Finset.sum_congr rfl fun u _ ↦ G.dist_comm
    rw [hcomm, ← Finset.sum_add_distrib]
    have hterm : ∀ u : V, G.dist u v + (if G.Adj u v then 1 else 0) = if u = v then 0 else 2 := by
      intro u
      by_cases huv : u = v
      · subst huv; simp
      · by_cases hadj : G.Adj u v
        · simp [huv, hadj, dist_eq_one_iff_adj.mpr hadj]
        · have hgt : 1 < G.dist u v := hG.one_lt_dist_of_ne_of_not_adj huv hadj
          have hle : G.dist u v ≤ 2 := hdiam u v
          simp [huv, hadj]
          omega
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, smul_eq_mul]
    have hfilt : (Finset.univ.filter fun u : V ↦ ¬ u = v) = Finset.univ.erase v := by
      ext u; simp [ne_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, mul_comm]
  omega

/-- Exact Wiener index identity when every pair of vertices has distance at most `2`:
`W(G) + #E(G) = n * (n - 1)`. -/
theorem wienerIndex_add_card_edgeFinset_of_dist_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hdiam : ∀ u v : V, G.dist u v ≤ 2) :
    G.wienerIndex + G.edgeFinset.card = Fintype.card V * (Fintype.card V - 1) := by
  classical
  have h2 : 2 * (G.wienerIndex + G.edgeFinset.card) =
      2 * (Fintype.card V * (Fintype.card V - 1)) := by
    rw [mul_add, two_mul_wienerIndex, ← sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
    have hdeg_le : ∀ v : V, G.degree v ≤ 2 * (Fintype.card V - 1) := fun v ↦ by
      have h1 : G.degree v ≤ Fintype.card V - 1 := Nat.le_pred_of_lt (G.degree_lt_card_verts v)
      omega
    have hsum : ∀ v : V, G.transmission v + G.degree v = 2 * (Fintype.card V - 1) := fun v ↦ by
      rw [transmission_eq_two_mul_sub_degree_of_dist_le_two hG hdiam v]
      exact Nat.sub_add_cancel (hdeg_le v)
    simp only [Finset.sum_congr rfl fun v _ ↦ hsum v, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    ring
  omega

/-- Deleting the left clique `Fin s` from `extremalJoinClique s a b p` (`a ≥ 1`, `p ≥ 1`) leaves
exactly `1 + b` connected components. -/
theorem componentsCard_extremalJoinClique_inl {s a b p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p) :
    (extremalJoinClique s a b p).componentsCard
        ((Finset.univ.image (Sum.inl : Fin s → Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) :
          Finset _) : Set _) = 1 + b := by
  classical
  let Sfin : Finset (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) := Finset.univ.image Sum.inl
  let Sset : Set (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) := Sfin
  let H := (extremalJoinClique s a b p).induce Ssetᶜ
  let Grhs := (⊤ : SimpleGraph (Fin a)) ⊕g cliqueUnion (fun _ : Fin b ↦ p)
  let eH : H ≃g Grhs :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | .inl _, hx => False.elim (hx (by simp [Sset, Sfin]))
        | .inr w, _ => w
      invFun := fun w ↦ ⟨.inr w, by simp [Sset, Sfin]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with _ | _
        · exact False.elim (hx (by simp [Sset, Sfin]))
        · rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨x₁ | w₁, hx₁⟩ ⟨x₂ | w₂, hx₂⟩
        · exact False.elim (hx₁ (by simp [Sset, Sfin]))
        · exact False.elim (hx₁ (by simp [Sset, Sfin]))
        · exact False.elim (hx₂ (by simp [Sset, Sfin]))
        · simp [H, Grhs, extremalJoinClique_def] }
  rw [componentsCard_eq_fintypeCard, Fintype.card_congr eH.connectedComponentEquiv]
  let f : (Fin a ⊕ Σ _ : Fin b, Fin p) → Unit ⊕ Fin b
    | .inl _ => .inl ()
    | .inr ⟨i, _⟩ => .inr i
  let cls : Grhs.ConnectedComponent ≃ Unit ⊕ Fin b :=
    { toFun := Quot.lift f (by
        intro w₁ w₂ hreach
        obtain ⟨q⟩ := hreach
        induction q with
        | nil => rfl
        | @cons x y z hxy _ ih =>
          have hstep : f x = f y := by
            rcases x with x₁ | ⟨i₁, y₁⟩ <;> rcases y with x₂ | ⟨i₂, y₂⟩
            · rfl
            · simp [Grhs] at hxy
            · simp [Grhs] at hxy
            · have hi : i₁ = i₂ := (by simpa [Grhs] using hxy : _ ∧ i₁ = i₂).2
              subst hi; rfl
          exact hstep.trans ih)
      invFun := fun
        | .inl () => Grhs.connectedComponentMk (.inl ⟨0, ha⟩)
        | .inr i => Grhs.connectedComponentMk (.inr ⟨i, ⟨0, hp⟩⟩)
      left_inv := by
        intro c
        induction c using Quot.ind with
        | _ w =>
          rcases w with x | ⟨i, y⟩
          · dsimp only
            apply Quot.sound
            by_cases hx : x = ⟨0, ha⟩
            · subst hx; exact Reachable.refl _
            · exact Adj.reachable (by simp [Grhs, Ne.symm hx])
          · dsimp only
            apply Quot.sound
            by_cases hy : y = ⟨0, hp⟩
            · subst hy; exact Reachable.refl _
            · exact Adj.reachable (by simp [Grhs, Ne.symm hy])
      right_inv := by
        rintro (⟨⟩ | i) <;> rfl }
  rw [Fintype.card_congr cls, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]

/-- When `a ≥ 1, b ≥ 1, p ≥ 1` and `s < t * (1 + b)`, `extremalJoinClique s a b p` is not
`t`-tough. -/
theorem not_isTough_extremalJoinClique {s a b p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : 1 ≤ p) {t : ℝ} (ht : (s : ℝ) < t * ((1 + b : ℕ) : ℝ)) :
    ¬ IsTough (extremalJoinClique s a b p) t := by
  let S : Finset (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) := Finset.univ.image Sum.inl
  have hcomp : (extremalJoinClique s a b p).componentsCard (S : Set _) = 1 + b :=
    componentsCard_extremalJoinClique_inl ha hp
  have hS_card : S.card = s := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  intro hT
  have hle := hT.2 S (by rw [hcomp]; omega)
  rw [hcomp, hS_card] at hle
  linarith

end JoinDistancesAndComponents

end Papers.arxiv_2504_07501
