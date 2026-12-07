module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Jinia Ghosh,
   "Boxicity and Cubicity of Divisor Graphs and Power Graphs", arXiv:2501.16233 (v2),
   https://arxiv.org/abs/2501.16233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Boxicity, Cubicity, Interval Graphs, and Graph Joins

This module formalizes the definitions and core structural properties of interval graphs, unit
interval graphs, boxicity, and cubicity over arbitrary simple graphs, together with Roberts'
intersection characterization, monotonicity under induced subgraphs and graph embeddings, additivity
of boxicity under binary and indexed complete graph joins, and small non-vacuity witnesses.

## Main declarations

- **Intervals and interval graphs**: `IsClosedInterval`, `IsUnitInterval`, `IsIntervalRep`,
  `IsUnitIntervalRep`, `IsIntervalGraph`, `IsUnitIntervalGraph`,
  `isUnitIntervalGraph_of_constLengthRep`, `IsIntervalGraph.join_top_right`,
  `IsIntervalGraph.join_top_left`.
- **Boxicity and cubicity**: `IsKBox`, `IsKCube`, `IsBoxRep`, `IsCubeRep`, `HasBoxRep`,
  `HasCubeRep`, `boxicity`, `cubicity`.
- **Roberts' intersection theorem and finiteness**: `hasBoxRep_iff_exists_iInf_intervalGraph`,
  `hasCubeRep_iff_exists_iInf_unitIntervalGraph`, `HasBoxRep.mono`, `HasCubeRep.mono`,
  `exists_hasCubeRep_of_finite`, `hasBoxRep_boxicity`, `hasCubeRep_cubicity`, `boxicity_le_iff`,
  `cubicity_le_iff`, `boxicity_le_of_iInf_intervalGraph`, `cubicity_le_of_iInf_unitIntervalGraph`,
  `boxicity_le_of_supergraph_sep`, `cubicity_le_of_supergraph_sep`,
  `boxicity_eq_sInf_pos_of_ne_top`, `cubicity_eq_sInf_pos_of_ne_top`.
- **Basic bounds, isomorphism, and induced subgraphs**: `boxicity_top`, `cubicity_top`,
  `boxicity_eq_zero_iff`, `cubicity_eq_zero_iff`, `boxicity_pos_iff`, `cubicity_pos_iff`,
  `boxicity_le_one_iff`, `cubicity_le_one_iff`, `boxicity_le_cubicity`, `boxicity_congr`,
  `cubicity_congr`, `boxicity_le_of_embedding`, `cubicity_le_of_embedding`, `boxicity_induce_le`,
  `cubicity_induce_le`.
- **Complete joins**: `boxicity_join`, `boxicity_sigmaJoin`,
  `sum_boxicity_induce_le_of_pairwise_join`.
- **Non-vacuity witnesses**: `boxicity_bot_fin_two`, `cubicity_bot_fin_two`,
  `boxicity_join_bot_fin_two`.

## Source correspondence

- Introduction (lines 188, 207): `IsClosedInterval`, `IsUnitInterval`, `IsIntervalRep`,
  `IsUnitIntervalRep`, `IsIntervalGraph`, `IsUnitIntervalGraph`,
  `isUnitIntervalGraph_of_constLengthRep`, `boxicity_le_one_iff`, `cubicity_le_one_iff`,
  `boxicity_le_cubicity`.
- `\label{box cub def}`: `IsKBox`, `IsKCube`, `IsBoxRep`, `IsCubeRep`, `HasBoxRep`, `HasCubeRep`,
  `boxicity`, `cubicity`.
- `\label{subgraph}`: `boxicity_le_of_embedding`, `cubicity_le_of_embedding`, `boxicity_induce_le`,
  `cubicity_induce_le`.
- Section `\label{preli}` (Roberts' lemma) & `\label{boxicity def 2}`:
  `hasBoxRep_iff_exists_iInf_intervalGraph`, `hasCubeRep_iff_exists_iInf_unitIntervalGraph`,
  `boxicity_le_of_iInf_intervalGraph`, `cubicity_le_of_iInf_unitIntervalGraph`,
  `boxicity_le_of_supergraph_sep`, `cubicity_le_of_supergraph_sep`,
  `boxicity_eq_sInf_pos_of_ne_top`, `cubicity_eq_sInf_pos_of_ne_top`.
- `\label{join}`: `boxicity_join`.
- `\label{general join}`: `boxicity_sigmaJoin`.

## Formalization Notes

None.
-/

@[expose] public section

/-! ### Closed intervals, unit intervals, and interval graphs -/

/-- A subset `s : Set ℝ` is a nonempty closed interval `[a, b]` with `a ≤ b`. -/
def Papers.arxiv_2501_16233.IsClosedInterval (s : Set ℝ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ s = Set.Icc a b

open Papers.arxiv_2501_16233

/-- Definitional unfolding of `IsClosedInterval`. -/
theorem Papers.arxiv_2501_16233.isClosedInterval_def (s : Set ℝ) :
    IsClosedInterval s = (∃ a b : ℝ, a ≤ b ∧ s = Set.Icc a b) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.isClosedInterval_iff {s : Set ℝ} :
    IsClosedInterval s ↔ ∃ a b : ℝ, a ≤ b ∧ s = Set.Icc a b := Iff.rfl

/-- Every `Set.Icc a b` with `a ≤ b` is a closed interval. -/
theorem Papers.arxiv_2501_16233.isClosedInterval_Icc {a b : ℝ} (h : a ≤ b) :
    IsClosedInterval (Set.Icc a b) :=
  ⟨a, b, h, rfl⟩

/-- Every closed interval in `ℝ` is nonempty. -/
theorem Papers.arxiv_2501_16233.IsClosedInterval.nonempty {s : Set ℝ}
    (hs : IsClosedInterval s) : s.Nonempty := by
  rcases hs with ⟨a, b, hab, rfl⟩
  exact ⟨a, le_rfl, hab⟩

/-- A subset `s : Set ℝ` is a closed unit interval `[a, a + 1]`. -/
def Papers.arxiv_2501_16233.IsUnitInterval (s : Set ℝ) : Prop :=
  ∃ a : ℝ, s = Set.Icc a (a + 1)

/-- Definitional unfolding of `IsUnitInterval`. -/
theorem Papers.arxiv_2501_16233.isUnitInterval_def (s : Set ℝ) :
    IsUnitInterval s = (∃ a : ℝ, s = Set.Icc a (a + 1)) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.isUnitInterval_iff {s : Set ℝ} :
    IsUnitInterval s ↔ ∃ a : ℝ, s = Set.Icc a (a + 1) := Iff.rfl

/-- Every `Set.Icc a (a + 1)` is a unit interval. -/
theorem Papers.arxiv_2501_16233.isUnitInterval_Icc (a : ℝ) :
    IsUnitInterval (Set.Icc a (a + 1)) :=
  ⟨a, rfl⟩

/-- Every unit interval is a closed interval. -/
theorem Papers.arxiv_2501_16233.IsUnitInterval.isClosedInterval {s : Set ℝ}
    (hs : IsUnitInterval s) : IsClosedInterval s := by
  rcases hs with ⟨a, rfl⟩
  exact ⟨a, a + 1, by linarith, rfl⟩

/-- Every unit interval is nonempty. -/
theorem Papers.arxiv_2501_16233.IsUnitInterval.nonempty {s : Set ℝ}
    (hs : IsUnitInterval s) : s.Nonempty :=
  hs.isClosedInterval.nonempty

/-- `f : V → Set ℝ` is an interval representation of `G` if each `f u` is a nonempty closed
interval and distinct vertices are adjacent iff their intervals intersect. -/
def Papers.arxiv_2501_16233.IsIntervalRep {V : Type*} (G : SimpleGraph V)
    (f : V → Set ℝ) : Prop :=
  (∀ u, IsClosedInterval (f u)) ∧ ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ (f u ∩ f v).Nonempty)

/-- Definitional unfolding of `IsIntervalRep`. -/
theorem Papers.arxiv_2501_16233.isIntervalRep_def {V : Type*} (G : SimpleGraph V)
    (f : V → Set ℝ) :
    IsIntervalRep G f =
      ((∀ u, IsClosedInterval (f u)) ∧ ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ (f u ∩ f v).Nonempty)) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.isIntervalRep_iff {V : Type*} {G : SimpleGraph V}
    {f : V → Set ℝ} :
    IsIntervalRep G f ↔
      (∀ u, IsClosedInterval (f u)) ∧ ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ (f u ∩ f v).Nonempty) :=
  Iff.rfl

/-- `f : V → Set ℝ` is a unit interval representation of `G` if each `f u` is a closed unit
interval and distinct vertices are adjacent iff their intervals intersect. -/
def Papers.arxiv_2501_16233.IsUnitIntervalRep {V : Type*} (G : SimpleGraph V)
    (f : V → Set ℝ) : Prop :=
  (∀ u, IsUnitInterval (f u)) ∧ ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ (f u ∩ f v).Nonempty)

/-- Definitional unfolding of `IsUnitIntervalRep`. -/
theorem Papers.arxiv_2501_16233.isUnitIntervalRep_def {V : Type*} (G : SimpleGraph V)
    (f : V → Set ℝ) :
    IsUnitIntervalRep G f =
      ((∀ u, IsUnitInterval (f u)) ∧ ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ (f u ∩ f v).Nonempty)) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.isUnitIntervalRep_iff {V : Type*} {G : SimpleGraph V}
    {f : V → Set ℝ} :
    IsUnitIntervalRep G f ↔
      (∀ u, IsUnitInterval (f u)) ∧ ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ (f u ∩ f v).Nonempty) :=
  Iff.rfl

/-- Every interval in an interval representation is a closed interval. -/
theorem Papers.arxiv_2501_16233.IsIntervalRep.isClosedInterval {V : Type*}
    {G : SimpleGraph V} {f : V → Set ℝ} (hf : IsIntervalRep G f) (u : V) :
    IsClosedInterval (f u) :=
  hf.1 u

/-- Adjacency characterization for distinct vertices in an interval representation. -/
theorem Papers.arxiv_2501_16233.IsIntervalRep.adj_iff {V : Type*} {G : SimpleGraph V}
    {f : V → Set ℝ} (hf : IsIntervalRep G f) {u v : V} (huv : u ≠ v) :
    G.Adj u v ↔ (f u ∩ f v).Nonempty :=
  hf.2 huv

/-- Every interval in a unit interval representation is a unit interval. -/
theorem Papers.arxiv_2501_16233.IsUnitIntervalRep.isUnitInterval {V : Type*}
    {G : SimpleGraph V} {f : V → Set ℝ} (hf : IsUnitIntervalRep G f) (u : V) :
    IsUnitInterval (f u) :=
  hf.1 u

/-- Adjacency characterization for distinct vertices in a unit interval representation. -/
theorem Papers.arxiv_2501_16233.IsUnitIntervalRep.adj_iff {V : Type*} {G : SimpleGraph V}
    {f : V → Set ℝ} (hf : IsUnitIntervalRep G f) {u v : V} (huv : u ≠ v) :
    G.Adj u v ↔ (f u ∩ f v).Nonempty :=
  hf.2 huv

/-- Every unit interval representation is an interval representation. -/
theorem Papers.arxiv_2501_16233.IsUnitIntervalRep.isIntervalRep {V : Type*} {G : SimpleGraph V}
    {f : V → Set ℝ} (hf : IsUnitIntervalRep G f) : IsIntervalRep G f :=
  ⟨fun u ↦ (hf.1 u).isClosedInterval, hf.2⟩

/-- A simple graph `G` is an interval graph if it admits an interval representation. -/
def Papers.arxiv_2501_16233.IsIntervalGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ f : V → Set ℝ, IsIntervalRep G f

/-- Definitional unfolding of `IsIntervalGraph`. -/
theorem Papers.arxiv_2501_16233.isIntervalGraph_def {V : Type*} (G : SimpleGraph V) :
    IsIntervalGraph G = (∃ f : V → Set ℝ, IsIntervalRep G f) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.isIntervalGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsIntervalGraph G ↔ ∃ f : V → Set ℝ, IsIntervalRep G f := Iff.rfl

/-- Every interval representation witnesses `IsIntervalGraph`. -/
theorem Papers.arxiv_2501_16233.IsIntervalRep.isIntervalGraph {V : Type*} {G : SimpleGraph V}
    {f : V → Set ℝ} (hf : IsIntervalRep G f) : IsIntervalGraph G :=
  ⟨f, hf⟩

/-- A simple graph `G` is a unit interval graph if it admits a unit interval representation. -/
def Papers.arxiv_2501_16233.IsUnitIntervalGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ f : V → Set ℝ, IsUnitIntervalRep G f

/-- Definitional unfolding of `IsUnitIntervalGraph`. -/
theorem Papers.arxiv_2501_16233.isUnitIntervalGraph_def {V : Type*} (G : SimpleGraph V) :
    IsUnitIntervalGraph G = (∃ f : V → Set ℝ, IsUnitIntervalRep G f) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.isUnitIntervalGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsUnitIntervalGraph G ↔ ∃ f : V → Set ℝ, IsUnitIntervalRep G f := Iff.rfl

/-- Every unit interval representation witnesses `IsUnitIntervalGraph`. -/
theorem Papers.arxiv_2501_16233.IsUnitIntervalRep.isUnitIntervalGraph {V : Type*}
    {G : SimpleGraph V} {f : V → Set ℝ} (hf : IsUnitIntervalRep G f) :
    IsUnitIntervalGraph G :=
  ⟨f, hf⟩

/-- Every unit interval graph is an interval graph. -/
theorem Papers.arxiv_2501_16233.IsUnitIntervalGraph.isIntervalGraph {V : Type*}
    {G : SimpleGraph V} (hG : IsUnitIntervalGraph G) : IsIntervalGraph G :=
  let ⟨f, hf⟩ := hG
  ⟨f, hf.isIntervalRep⟩

/-- Every complete graph `⊤` is a unit interval graph. -/
theorem Papers.arxiv_2501_16233.isUnitIntervalGraph_top (V : Type*) :
    IsUnitIntervalGraph (⊤ : SimpleGraph V) := by
  refine ⟨fun _ ↦ Set.Icc 0 1, fun _ ↦ ⟨0, by norm_num⟩, fun {u v} huv ↦ ?_⟩
  simp only [SimpleGraph.top_adj, huv, ne_eq, not_false_eq_true, Set.inter_self, true_iff]
  exact ⟨0, by norm_num, by norm_num⟩

/-- Every complete graph `⊤` is an interval graph. -/
theorem Papers.arxiv_2501_16233.isIntervalGraph_top (V : Type*) :
    IsIntervalGraph (⊤ : SimpleGraph V) :=
  (isUnitIntervalGraph_top V).isIntervalGraph

/-- Constant-length closed interval representations can be rescaled to unit interval
representations when the common length `L` is positive. -/
theorem Papers.arxiv_2501_16233.isUnitIntervalGraph_of_constLengthRep
    {V : Type*} {G : SimpleGraph V} {L : ℝ} (hL : 0 < L) (a : V → ℝ)
    (hadj : ∀ ⦃u v⦄, u ≠ v →
      (G.Adj u v ↔ (Set.Icc (a u) (a u + L) ∩ Set.Icc (a v) (a v + L)).Nonempty)) :
    IsUnitIntervalGraph G := by
  refine ⟨fun u ↦ Set.Icc (a u / L) (a u / L + 1), fun u ↦ ⟨a u / L, rfl⟩, fun {u v} huv ↦ ?_⟩
  rw [hadj huv]
  constructor
  · rintro ⟨x, hx1, hx2⟩
    refine ⟨x / L, ⟨div_le_div_of_nonneg_right hx1.1 hL.le, ?_⟩,
      ⟨div_le_div_of_nonneg_right hx2.1 hL.le, ?_⟩⟩
    · have hdiv : x / L ≤ (a u + L) / L := div_le_div_of_nonneg_right hx1.2 hL.le
      rwa [add_div, div_self hL.ne'] at hdiv
    · have hdiv : x / L ≤ (a v + L) / L := div_le_div_of_nonneg_right hx2.2 hL.le
      rwa [add_div, div_self hL.ne'] at hdiv
  · rintro ⟨y, hy1, hy2⟩
    refine ⟨y * L, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · calc a u = (a u / L) * L := (div_mul_cancel₀ (a u) hL.ne').symm
        _ ≤ y * L := mul_le_mul_of_nonneg_right hy1.1 hL.le
    · calc y * L ≤ (a u / L + 1) * L := mul_le_mul_of_nonneg_right hy1.2 hL.le
        _ = a u + L := by rw [add_mul, one_mul, div_mul_cancel₀ (a u) hL.ne']
    · calc a v = (a v / L) * L := (div_mul_cancel₀ (a v) hL.ne').symm
        _ ≤ y * L := mul_le_mul_of_nonneg_right hy2.1 hL.le
    · calc y * L ≤ (a v / L + 1) * L := mul_le_mul_of_nonneg_right hy2.2 hL.le
        _ = a v + L := by rw [add_mul, one_mul, div_mul_cancel₀ (a v) hL.ne']

/-- Pulling back a unit interval graph along an injective map gives a unit interval graph. -/
theorem Papers.arxiv_2501_16233.IsUnitIntervalGraph.comap {V W : Type*} {H : SimpleGraph W}
    (hH : IsUnitIntervalGraph H) {f : V → W} (hf : Function.Injective f) :
    IsUnitIntervalGraph (H.comap f) := by
  obtain ⟨r, hr1, hr2⟩ := hH
  refine ⟨fun u ↦ r (f u), fun u ↦ hr1 (f u), fun {u v} huv ↦ ?_⟩
  simpa only [SimpleGraph.comap_adj] using hr2 (hf.ne huv)

/-- Pulling back an interval graph along an injective map gives an interval graph. -/
theorem Papers.arxiv_2501_16233.IsIntervalGraph.comap {V W : Type*} {H : SimpleGraph W}
    (hH : IsIntervalGraph H) {f : V → W} (hf : Function.Injective f) :
    IsIntervalGraph (H.comap f) := by
  obtain ⟨r, hr1, hr2⟩ := hH
  refine ⟨fun u ↦ r (f u), fun u ↦ hr1 (f u), fun {u v} huv ↦ ?_⟩
  simpa only [SimpleGraph.comap_adj] using hr2 (hf.ne huv)

/-- Induced subgraphs (via graph embeddings) of unit interval graphs are unit interval graphs. -/
theorem Papers.arxiv_2501_16233.IsUnitIntervalGraph.of_embedding {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ↪g H) (hH : IsUnitIntervalGraph H) :
    IsUnitIntervalGraph G := by
  obtain ⟨r, hr1, hr2⟩ := hH
  refine ⟨fun u ↦ r (e u), fun u ↦ hr1 (e u), fun {u v} huv ↦ ?_⟩
  rw [← e.map_adj_iff]
  exact hr2 (e.injective.ne huv)

/-- Induced subgraphs (via graph embeddings) of interval graphs are interval graphs. -/
theorem Papers.arxiv_2501_16233.IsIntervalGraph.of_embedding {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ↪g H) (hH : IsIntervalGraph H) :
    IsIntervalGraph G := by
  obtain ⟨r, hr1, hr2⟩ := hH
  refine ⟨fun u ↦ r (e u), fun u ↦ hr1 (e u), fun {u v} huv ↦ ?_⟩
  rw [← e.map_adj_iff]
  exact hr2 (e.injective.ne huv)

/-- Being an interval graph is invariant under graph isomorphism. -/
theorem Papers.arxiv_2501_16233.isIntervalGraph_congr {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsIntervalGraph G ↔ IsIntervalGraph H :=
  ⟨fun hG ↦ hG.of_embedding e.symm.toEmbedding, fun hH ↦ hH.of_embedding e.toEmbedding⟩

/-- Being a unit interval graph is invariant under graph isomorphism. -/
theorem Papers.arxiv_2501_16233.isUnitIntervalGraph_congr {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsUnitIntervalGraph G ↔ IsUnitIntervalGraph H :=
  ⟨fun hG ↦ hG.of_embedding e.symm.toEmbedding, fun hH ↦ hH.of_embedding e.toEmbedding⟩

/-- Adding universal vertices `W` on the right preserves the interval graph property for finite
graphs `G`. -/
theorem Papers.arxiv_2501_16233.IsIntervalGraph.join_top_right
    {V : Type*} [Finite V] (W : Type*) {G : SimpleGraph V} (hG : IsIntervalGraph G) :
    IsIntervalGraph (G.join (⊤ : SimpleGraph W)) := by
  classical
  obtain ⟨f, hf1, hf2⟩ := hG
  choose a b hab hfab using hf1
  by_cases hV : IsEmpty V
  · refine ⟨fun _ ↦ Set.Icc (0 : ℝ) 0, fun _ ↦ ⟨0, 0, le_rfl, rfl⟩, fun {x y} hxy ↦ ?_⟩
    rcases x with u | w₁ <;> rcases y with v | w₂
    · exact (hV.false u).elim
    · exact (hV.false u).elim
    · exact (hV.false v).elim
    · have hne : w₁ ≠ w₂ := fun h ↦ hxy (congrArg Sum.inr h)
      rw [SimpleGraph.join_adj_inr, SimpleGraph.top_adj]
      exact ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ hne⟩
  · have hneV : Nonempty V := not_isEmpty_iff.mp hV
    let finV : Fintype V := Fintype.ofFinite V
    let L : ℝ := Finset.univ.inf' Finset.univ_nonempty a
    let R : ℝ := Finset.univ.sup' Finset.univ_nonempty b
    have hLR : L ≤ R := by
      obtain ⟨u₀⟩ := hneV
      calc L ≤ a u₀ := Finset.inf'_le a (Finset.mem_univ u₀)
        _ ≤ b u₀ := hab u₀
        _ ≤ R := Finset.le_sup' b (Finset.mem_univ u₀)
    let g : V ⊕ W → Set ℝ := Sum.elim f (fun _ ↦ Set.Icc L R)
    refine ⟨g, fun x ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · rcases x with u | w
      · exact ⟨a u, b u, hab u, hfab u⟩
      · exact ⟨L, R, hLR, rfl⟩
    · rcases x with u | w₁ <;> rcases y with v | w₂
      · simp only [SimpleGraph.join_adj_inl, g, Sum.elim_inl]
        exact hf2 (fun h ↦ hxy (congrArg Sum.inl h))
      · simp only [SimpleGraph.join_adj_inl_inr, g, Sum.elim_inl, Sum.elim_inr, true_iff]
        refine ⟨a u, ?_, ?_⟩
        · rw [hfab u]; exact ⟨le_rfl, hab u⟩
        · exact ⟨Finset.inf'_le a (Finset.mem_univ u),
            (hab u).trans (Finset.le_sup' b (Finset.mem_univ u))⟩
      · simp only [SimpleGraph.join_adj_inr_inl, g, Sum.elim_inr, Sum.elim_inl, true_iff]
        refine ⟨a v, ?_, ?_⟩
        · exact ⟨Finset.inf'_le a (Finset.mem_univ v),
            (hab v).trans (Finset.le_sup' b (Finset.mem_univ v))⟩
        · rw [hfab v]; exact ⟨le_rfl, hab v⟩
      · have hne : w₁ ≠ w₂ := fun h ↦ hxy (congrArg Sum.inr h)
        rw [SimpleGraph.join_adj_inr, SimpleGraph.top_adj]
        exact ⟨fun _ ↦ ⟨L, ⟨le_rfl, hLR⟩, ⟨le_rfl, hLR⟩⟩, fun _ ↦ hne⟩

/-- Adding universal vertices `V` on the left preserves the interval graph property for finite
graphs `H`. -/
theorem Papers.arxiv_2501_16233.IsIntervalGraph.join_top_left
    (V : Type*) {W : Type*} [Finite W] {H : SimpleGraph W} (hH : IsIntervalGraph H) :
    IsIntervalGraph ((⊤ : SimpleGraph V).join H) :=
  (isIntervalGraph_congr (SimpleGraph.Iso.joinComm :
    H.join (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V).join H)).mp (hH.join_top_right V)

/-! ### `k`-boxes, `k`-cubes, boxicity, and cubicity -/

/-- A subset `B : Set (Fin k → ℝ)` is a `k`-box if it is the Cartesian product of `k` nonempty
closed intervals. -/
def Papers.arxiv_2501_16233.IsKBox (k : ℕ) (B : Set (Fin k → ℝ)) : Prop :=
  ∃ I : Fin k → Set ℝ, (∀ i, IsClosedInterval (I i)) ∧ B = Set.pi Set.univ I

/-- Definitional unfolding of `IsKBox`. -/
theorem Papers.arxiv_2501_16233.isKBox_def (k : ℕ) (B : Set (Fin k → ℝ)) :
    IsKBox k B = (∃ I : Fin k → Set ℝ, (∀ i, IsClosedInterval (I i)) ∧ B = Set.pi Set.univ I) :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.isKBox_iff {k : ℕ} {B : Set (Fin k → ℝ)} :
    IsKBox k B ↔ ∃ I : Fin k → Set ℝ, (∀ i, IsClosedInterval (I i)) ∧ B = Set.pi Set.univ I :=
  Iff.rfl

/-- Every `k`-box is nonempty. -/
theorem Papers.arxiv_2501_16233.IsKBox.nonempty {k : ℕ} {B : Set (Fin k → ℝ)}
    (hB : IsKBox k B) : B.Nonempty := by
  rcases hB with ⟨I, hI, rfl⟩
  choose x hx using fun i ↦ (hI i).nonempty
  exact ⟨x, fun i _ ↦ hx i⟩

/-- A subset `B : Set (Fin k → ℝ)` is a `k`-cube if it is the Cartesian product of `k` closed
unit intervals. -/
def Papers.arxiv_2501_16233.IsKCube (k : ℕ) (B : Set (Fin k → ℝ)) : Prop :=
  ∃ I : Fin k → Set ℝ, (∀ i, IsUnitInterval (I i)) ∧ B = Set.pi Set.univ I

/-- Definitional unfolding of `IsKCube`. -/
theorem Papers.arxiv_2501_16233.isKCube_def (k : ℕ) (B : Set (Fin k → ℝ)) :
    IsKCube k B = (∃ I : Fin k → Set ℝ, (∀ i, IsUnitInterval (I i)) ∧ B = Set.pi Set.univ I) :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.isKCube_iff {k : ℕ} {B : Set (Fin k → ℝ)} :
    IsKCube k B ↔ ∃ I : Fin k → Set ℝ, (∀ i, IsUnitInterval (I i)) ∧ B = Set.pi Set.univ I :=
  Iff.rfl

/-- Every `k`-cube is a `k`-box. -/
theorem Papers.arxiv_2501_16233.IsKCube.isKBox {k : ℕ} {B : Set (Fin k → ℝ)}
    (hB : IsKCube k B) : IsKBox k B :=
  let ⟨I, hI, hBI⟩ := hB
  ⟨I, fun i ↦ (hI i).isClosedInterval, hBI⟩

/-- Every `k`-cube is nonempty. -/
theorem Papers.arxiv_2501_16233.IsKCube.nonempty {k : ℕ} {B : Set (Fin k → ℝ)}
    (hB : IsKCube k B) : B.Nonempty :=
  hB.isKBox.nonempty

/-- `f : V → Set (Fin k → ℝ)` is a `k`-box representation of `G` if each `f u` is a `k`-box
and distinct vertices are adjacent iff their boxes intersect. -/
def Papers.arxiv_2501_16233.IsBoxRep {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (f : V → Set (Fin k → ℝ)) : Prop :=
  (∀ u, IsKBox k (f u)) ∧ ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ (f u ∩ f v).Nonempty)

/-- Definitional unfolding of `IsBoxRep`. -/
theorem Papers.arxiv_2501_16233.isBoxRep_def {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (f : V → Set (Fin k → ℝ)) :
    IsBoxRep G k f =
      ((∀ u, IsKBox k (f u)) ∧ ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ (f u ∩ f v).Nonempty)) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.isBoxRep_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : V → Set (Fin k → ℝ)} :
    IsBoxRep G k f ↔
      (∀ u, IsKBox k (f u)) ∧ ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ (f u ∩ f v).Nonempty) := Iff.rfl

/-- `f : V → Set (Fin k → ℝ)` is a `k`-cube representation of `G` if each `f u` is a `k`-cube
and distinct vertices are adjacent iff their cubes intersect. -/
def Papers.arxiv_2501_16233.IsCubeRep {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (f : V → Set (Fin k → ℝ)) : Prop :=
  (∀ u, IsKCube k (f u)) ∧ ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ (f u ∩ f v).Nonempty)

/-- Definitional unfolding of `IsCubeRep`. -/
theorem Papers.arxiv_2501_16233.isCubeRep_def {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (f : V → Set (Fin k → ℝ)) :
    IsCubeRep G k f =
      ((∀ u, IsKCube k (f u)) ∧ ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ (f u ∩ f v).Nonempty)) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.isCubeRep_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : V → Set (Fin k → ℝ)} :
    IsCubeRep G k f ↔
      (∀ u, IsKCube k (f u)) ∧ ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ (f u ∩ f v).Nonempty) := Iff.rfl

/-- Every vertex image in a `k`-box representation is a `k`-box. -/
theorem Papers.arxiv_2501_16233.IsBoxRep.isKBox {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : V → Set (Fin k → ℝ)} (hf : IsBoxRep G k f) (u : V) : IsKBox k (f u) :=
  hf.1 u

/-- Adjacency characterization for distinct vertices in a `k`-box representation. -/
theorem Papers.arxiv_2501_16233.IsBoxRep.adj_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : V → Set (Fin k → ℝ)} (hf : IsBoxRep G k f) {u v : V} (huv : u ≠ v) :
    G.Adj u v ↔ (f u ∩ f v).Nonempty :=
  hf.2 huv

/-- Every vertex image in a `k`-cube representation is a `k`-cube. -/
theorem Papers.arxiv_2501_16233.IsCubeRep.isKCube {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : V → Set (Fin k → ℝ)} (hf : IsCubeRep G k f) (u : V) : IsKCube k (f u) :=
  hf.1 u

/-- Adjacency characterization for distinct vertices in a `k`-cube representation. -/
theorem Papers.arxiv_2501_16233.IsCubeRep.adj_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : V → Set (Fin k → ℝ)} (hf : IsCubeRep G k f) {u v : V} (huv : u ≠ v) :
    G.Adj u v ↔ (f u ∩ f v).Nonempty :=
  hf.2 huv

/-- Every `k`-cube representation is a `k`-box representation. -/
theorem Papers.arxiv_2501_16233.IsCubeRep.isBoxRep {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : V → Set (Fin k → ℝ)} (hf : IsCubeRep G k f) : IsBoxRep G k f :=
  ⟨fun u ↦ (hf.1 u).isKBox, hf.2⟩

/-- `HasBoxRep G k` holds if `G` admits a `k`-box representation. -/
def Papers.arxiv_2501_16233.HasBoxRep {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f, IsBoxRep G k f

/-- Definitional unfolding of `HasBoxRep`. -/
theorem Papers.arxiv_2501_16233.hasBoxRep_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    HasBoxRep G k = (∃ f, IsBoxRep G k f) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.hasBoxRep_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasBoxRep G k ↔ ∃ f, IsBoxRep G k f := Iff.rfl

/-- Every `k`-box representation witnesses `HasBoxRep`. -/
theorem Papers.arxiv_2501_16233.IsBoxRep.hasBoxRep {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : V → Set (Fin k → ℝ)} (hf : IsBoxRep G k f) : HasBoxRep G k :=
  ⟨f, hf⟩

/-- `HasCubeRep G k` holds if `G` admits a `k`-cube representation. -/
def Papers.arxiv_2501_16233.HasCubeRep {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f, IsCubeRep G k f

/-- Definitional unfolding of `HasCubeRep`. -/
theorem Papers.arxiv_2501_16233.hasCubeRep_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    HasCubeRep G k = (∃ f, IsCubeRep G k f) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.hasCubeRep_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasCubeRep G k ↔ ∃ f, IsCubeRep G k f := Iff.rfl

/-- Every `k`-cube representation witnesses `HasCubeRep`. -/
theorem Papers.arxiv_2501_16233.IsCubeRep.hasCubeRep {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : V → Set (Fin k → ℝ)} (hf : IsCubeRep G k f) : HasCubeRep G k :=
  ⟨f, hf⟩

/-- Every graph with a `k`-cube representation also has a `k`-box representation. -/
theorem Papers.arxiv_2501_16233.HasCubeRep.hasBoxRep {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : HasCubeRep G k) : HasBoxRep G k :=
  let ⟨f, hf⟩ := h
  ⟨f, hf.isBoxRep⟩

/-- The boxicity of a simple graph `G` is the smallest `k : ℕ` such that `G` admits a `k`-box
representation (totalized to `0` by `Nat.sInf` if no finite `k`-box representation exists). -/
noncomputable def Papers.arxiv_2501_16233.boxicity {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasBoxRep G k}

/-- Definitional unfolding of `boxicity`. -/
theorem Papers.arxiv_2501_16233.boxicity_def {V : Type*} (G : SimpleGraph V) :
    boxicity G = sInf {k : ℕ | HasBoxRep G k} := rfl

/-- The cubicity of a simple graph `G` is the smallest `k : ℕ` such that `G` admits a `k`-cube
representation (totalized to `0` by `Nat.sInf` if no finite `k`-cube representation exists). -/
noncomputable def Papers.arxiv_2501_16233.cubicity {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasCubeRep G k}

/-- Definitional unfolding of `cubicity`. -/
theorem Papers.arxiv_2501_16233.cubicity_def {V : Type*} (G : SimpleGraph V) :
    cubicity G = sInf {k : ℕ | HasCubeRep G k} := rfl

/-! ### Roberts' intersection equivalence and finiteness -/

private lemma pi_univ_inter_nonempty_iff {k : ℕ} {I J : Fin k → Set ℝ} :
    (Set.pi Set.univ I ∩ Set.pi Set.univ J).Nonempty ↔ ∀ i, (I i ∩ J i).Nonempty := by
  constructor
  · rintro ⟨x, hxI, hxJ⟩ i
    exact ⟨x i, hxI i trivial, hxJ i trivial⟩
  · intro h
    choose x hx using h
    exact ⟨x, fun i _ ↦ (hx i).1, fun i _ ↦ (hx i).2⟩

/-- Roberts' intersection equivalence for boxicity: `G` has a `k`-box representation iff `G` is
the intersection (`⨅`) of `k` interval graphs on `V`. -/
theorem Papers.arxiv_2501_16233.hasBoxRep_iff_exists_iInf_intervalGraph
    {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasBoxRep G k ↔
      ∃ I : Fin k → SimpleGraph V, (∀ i, IsIntervalGraph (I i)) ∧ (⨅ i, I i) = G := by
  constructor
  · rintro ⟨f, hfbox, hfadj⟩
    choose J hJint hfJ using hfbox
    let I : Fin k → SimpleGraph V := fun i ↦
      { Adj := fun u v ↦ u ≠ v ∧ (J u i ∩ J v i).Nonempty
        symm := ⟨fun {u v} ⟨hne, hint⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
        loopless := ⟨fun u ⟨hne, _⟩ ↦ hne rfl⟩ }
    refine ⟨I, fun i ↦ ⟨fun u ↦ J u i, fun u ↦ hJint u i, fun {u v} huv ↦ ?_⟩, ?_⟩
    · simp only [I, huv, ne_eq, not_false_eq_true, true_and]
    · ext u v
      simp only [SimpleGraph.iInf_adj, I]
      constructor
      · rintro ⟨hall, huv⟩
        refine (hfadj huv).mpr ?_
        rw [hfJ u, hfJ v, pi_univ_inter_nonempty_iff]
        exact fun i ↦ (hall i).2
      · intro hadj
        have huv : u ≠ v := G.ne_of_adj hadj
        refine ⟨fun i ↦ ⟨huv, ?_⟩, huv⟩
        have hnon : (Set.pi Set.univ (J u) ∩ Set.pi Set.univ (J v)).Nonempty := by
          rw [← hfJ u, ← hfJ v]
          exact (hfadj huv).mp hadj
        exact pi_univ_inter_nonempty_iff.mp hnon i
  · rintro ⟨I, hI, rfl⟩
    choose g hg using hI
    refine ⟨fun u ↦ Set.pi Set.univ (fun i ↦ g i u),
      fun u ↦ ⟨fun i ↦ g i u, fun i ↦ (hg i).1 u, rfl⟩, fun {u v} huv ↦ ?_⟩
    simp only [SimpleGraph.iInf_adj, huv, ne_eq, not_false_eq_true, and_true,
      pi_univ_inter_nonempty_iff]
    exact forall_congr' fun i ↦ (hg i).2 huv

/-- Roberts' intersection equivalence for cubicity: `G` has a `k`-cube representation iff `G` is
the intersection (`⨅`) of `k` unit interval graphs on `V`. -/
theorem Papers.arxiv_2501_16233.hasCubeRep_iff_exists_iInf_unitIntervalGraph
    {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasCubeRep G k ↔
      ∃ I : Fin k → SimpleGraph V, (∀ i, IsUnitIntervalGraph (I i)) ∧ (⨅ i, I i) = G := by
  constructor
  · rintro ⟨f, hfcube, hfadj⟩
    choose J hJint hfJ using hfcube
    let I : Fin k → SimpleGraph V := fun i ↦
      { Adj := fun u v ↦ u ≠ v ∧ (J u i ∩ J v i).Nonempty
        symm := ⟨fun {u v} ⟨hne, hint⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
        loopless := ⟨fun u ⟨hne, _⟩ ↦ hne rfl⟩ }
    refine ⟨I, fun i ↦ ⟨fun u ↦ J u i, fun u ↦ hJint u i, fun {u v} huv ↦ ?_⟩, ?_⟩
    · simp only [I, huv, ne_eq, not_false_eq_true, true_and]
    · ext u v
      simp only [SimpleGraph.iInf_adj, I]
      constructor
      · rintro ⟨hall, huv⟩
        refine (hfadj huv).mpr ?_
        rw [hfJ u, hfJ v, pi_univ_inter_nonempty_iff]
        exact fun i ↦ (hall i).2
      · intro hadj
        have huv : u ≠ v := G.ne_of_adj hadj
        refine ⟨fun i ↦ ⟨huv, ?_⟩, huv⟩
        have hnon : (Set.pi Set.univ (J u) ∩ Set.pi Set.univ (J v)).Nonempty := by
          rw [← hfJ u, ← hfJ v]
          exact (hfadj huv).mp hadj
        exact pi_univ_inter_nonempty_iff.mp hnon i
  · rintro ⟨I, hI, rfl⟩
    choose g hg using hI
    refine ⟨fun u ↦ Set.pi Set.univ (fun i ↦ g i u),
      fun u ↦ ⟨fun i ↦ g i u, fun i ↦ (hg i).1 u, rfl⟩, fun {u v} huv ↦ ?_⟩
    simp only [SimpleGraph.iInf_adj, huv, ne_eq, not_false_eq_true, and_true,
      pi_univ_inter_nonempty_iff]
    exact forall_congr' fun i ↦ (hg i).2 huv

/-- Monotonicity of `HasBoxRep`: padding extra coordinates with `⊤` preserves `HasBoxRep`. -/
theorem Papers.arxiv_2501_16233.HasBoxRep.mono {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    (h : HasBoxRep G k) (hkm : k ≤ m) : HasBoxRep G m := by
  rw [hasBoxRep_iff_exists_iInf_intervalGraph] at h ⊢
  obtain ⟨I, hI, rfl⟩ := h
  refine ⟨fun j ↦ if hj : (j : ℕ) < k then I ⟨j, hj⟩ else ⊤, fun j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · exact hI ⟨j, hj⟩
    · exact isIntervalGraph_top V
  · ext u v
    simp only [SimpleGraph.iInf_adj]
    constructor
    · rintro ⟨hall, huv⟩
      refine ⟨fun i ↦ ?_, huv⟩
      have hi := hall (Fin.castLE hkm i)
      have hlt : ((Fin.castLE hkm i : Fin m) : ℕ) < k := i.isLt
      simp only [hlt, ↓reduceDIte] at hi
      exact hi
    · rintro ⟨hall, huv⟩
      refine ⟨fun j ↦ ?_, huv⟩
      split_ifs with hj
      · exact hall ⟨j, hj⟩
      · simpa only [SimpleGraph.top_adj] using huv

/-- Monotonicity of `HasCubeRep`: padding extra coordinates with `⊤` preserves `HasCubeRep`. -/
theorem Papers.arxiv_2501_16233.HasCubeRep.mono {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    (h : HasCubeRep G k) (hkm : k ≤ m) : HasCubeRep G m := by
  rw [hasCubeRep_iff_exists_iInf_unitIntervalGraph] at h ⊢
  obtain ⟨I, hI, rfl⟩ := h
  refine ⟨fun j ↦ if hj : (j : ℕ) < k then I ⟨j, hj⟩ else ⊤, fun j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · exact hI ⟨j, hj⟩
    · exact isUnitIntervalGraph_top V
  · ext u v
    simp only [SimpleGraph.iInf_adj]
    constructor
    · rintro ⟨hall, huv⟩
      refine ⟨fun i ↦ ?_, huv⟩
      have hi := hall (Fin.castLE hkm i)
      have hlt : ((Fin.castLE hkm i : Fin m) : ℕ) < k := i.isLt
      simp only [hlt, ↓reduceDIte] at hi
      exact hi
    · rintro ⟨hall, huv⟩
      refine ⟨fun j ↦ ?_, huv⟩
      split_ifs with hj
      · exact hall ⟨j, hj⟩
      · simpa only [SimpleGraph.top_adj] using huv

/-- If `I : Fin k → SimpleGraph V` is a family of supergraphs of `G` separating every non-edge of
`G`, then `⨅ i, I i = G`. -/
theorem Papers.arxiv_2501_16233.iInf_eq_of_supergraph_sep {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (I : Fin k → SimpleGraph V) (hle : ∀ i, G ≤ I i)
    (hsep : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∃ i, ¬ (I i).Adj u v) :
    (⨅ i, I i) = G := by
  ext u v
  simp only [SimpleGraph.iInf_adj]
  constructor
  · rintro ⟨hall, huv⟩
    by_contra hnot
    obtain ⟨i, hi⟩ := hsep huv hnot
    exact hi (hall i)
  · intro hadj
    exact ⟨fun i ↦ hle i hadj, G.ne_of_adj hadj⟩

/-- Every finite simple graph admits a `k`-cube representation for some `k : ℕ`. -/
theorem Papers.arxiv_2501_16233.exists_hasCubeRep_of_finite
    {V : Type*} [Finite V] (G : SimpleGraph V) : ∃ k : ℕ, HasCubeRep G k := by
  classical
  let Q := {q : V × V // q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2}
  let _ : Fintype Q := Fintype.ofFinite Q
  let k := Fintype.card Q
  let e : Q ≃ Fin k := Fintype.equivFin Q
  let g : Q → V → Set ℝ := fun p u ↦
    if u = p.1.1 then Set.Icc (0 : ℝ) 1
    else if u = p.1.2 then Set.Icc (2 : ℝ) 3
    else Set.Icc (1 : ℝ) 2
  let J : Q → SimpleGraph V := fun p ↦
    { Adj := fun u v ↦ u ≠ v ∧ (g p u ∩ g p v).Nonempty
      symm := ⟨fun {u v} ⟨hne, hint⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
      loopless := ⟨fun u ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hJunit : ∀ p, IsUnitIntervalGraph (J p) := by
    intro p
    refine ⟨g p, fun u ↦ ?_, fun {u v} huv ↦ ?_⟩
    · dsimp only [g]
      split_ifs
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
    · simp only [J, huv, ne_eq, not_false_eq_true, true_and]
  have hmem_one : ∀ (p : Q) (w : V), w ≠ p.1.2 → (1 : ℝ) ∈ g p w := by
    intro p w hw2
    dsimp only [g]
    by_cases hw1 : w = p.1.1 <;> simp only [hw1, hw2, ↓reduceIte, Set.mem_Icc] <;> norm_num
  have hmem_two : ∀ (p : Q) (w : V), w ≠ p.1.1 → (2 : ℝ) ∈ g p w := by
    intro p w hw1
    dsimp only [g]
    by_cases hw2 : w = p.1.2
    · subst hw2; simp only [p.2.1.symm, ↓reduceIte, Set.mem_Icc]; norm_num
    · simp only [hw1, hw2, ↓reduceIte, Set.mem_Icc]; norm_num
  have hJle : ∀ p, G ≤ J p := by
    intro p u v hadj
    refine ⟨G.ne_of_adj hadj, ?_⟩
    by_cases h1 : u = p.1.1 ∨ v = p.1.1
    · have hu2 : u ≠ p.1.2 := fun hu ↦ by
        rcases h1 with rfl | rfl
        · exact p.2.1 hu
        · exact p.2.2 (hu ▸ hadj.symm)
      have hv2 : v ≠ p.1.2 := fun hv ↦ by
        rcases h1 with rfl | rfl
        · exact p.2.2 (hv ▸ hadj)
        · exact p.2.1 hv
      exact ⟨1, hmem_one p u hu2, hmem_one p v hv2⟩
    · push Not at h1
      exact ⟨2, hmem_two p u h1.1, hmem_two p v h1.2⟩
  have hJsep : ∀ p : Q, ¬ (J p).Adj p.1.1 p.1.2 := by
    intro p ⟨_, x, hx1, hx2⟩
    have h1 : g p p.1.1 = Set.Icc (0 : ℝ) 1 := by simp only [g, ↓reduceIte]
    have h2 : g p p.1.2 = Set.Icc (2 : ℝ) 3 := by
      simp only [g, p.2.1.symm, ↓reduceIte]
    rw [h1] at hx1
    rw [h2] at hx2
    linarith [hx1.2, hx2.1]
  refine ⟨k, (hasCubeRep_iff_exists_iInf_unitIntervalGraph).mpr
    ⟨fun i ↦ J (e.symm i), fun i ↦ hJunit (e.symm i), ?_⟩⟩
  refine iInf_eq_of_supergraph_sep (fun i ↦ J (e.symm i)) (fun i ↦ hJle (e.symm i)) ?_
  intro u v huv hnot
  refine ⟨e ⟨(u, v), huv, hnot⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using hJsep ⟨(u, v), huv, hnot⟩

/-- Every finite simple graph admits a `k`-box representation for some `k : ℕ`. -/
theorem Papers.arxiv_2501_16233.exists_hasBoxRep_of_finite
    {V : Type*} [Finite V] (G : SimpleGraph V) : ∃ k : ℕ, HasBoxRep G k :=
  let ⟨k, hk⟩ := exists_hasCubeRep_of_finite G
  ⟨k, hk.hasBoxRep⟩

/-- Upper bound on `boxicity G` from an explicit `k`-box representation. -/
theorem Papers.arxiv_2501_16233.boxicity_le_of_hasBoxRep {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (h : HasBoxRep G k) : boxicity G ≤ k :=
  Nat.sInf_le h

/-- Upper bound on `cubicity G` from an explicit `k`-cube representation. -/
theorem Papers.arxiv_2501_16233.cubicity_le_of_hasCubeRep {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (h : HasCubeRep G k) : cubicity G ≤ k :=
  Nat.sInf_le h

/-- Every finite simple graph admits a box representation of dimension `boxicity G`. -/
theorem Papers.arxiv_2501_16233.hasBoxRep_boxicity {V : Type*} [Finite V]
    (G : SimpleGraph V) : HasBoxRep G (boxicity G) :=
  Nat.sInf_mem (show {k : ℕ | HasBoxRep G k}.Nonempty from exists_hasBoxRep_of_finite G)

/-- Every finite simple graph admits a cube representation of dimension `cubicity G`. -/
theorem Papers.arxiv_2501_16233.hasCubeRep_cubicity {V : Type*} [Finite V]
    (G : SimpleGraph V) : HasCubeRep G (cubicity G) :=
  Nat.sInf_mem (show {k : ℕ | HasCubeRep G k}.Nonempty from exists_hasCubeRep_of_finite G)

/-- For finite graphs, `boxicity G ≤ k` iff `G` admits a `k`-box representation. -/
theorem Papers.arxiv_2501_16233.boxicity_le_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} : boxicity G ≤ k ↔ HasBoxRep G k :=
  ⟨fun hk ↦ (hasBoxRep_boxicity G).mono hk, boxicity_le_of_hasBoxRep⟩

/-- For finite graphs, `cubicity G ≤ k` iff `G` admits a `k`-cube representation. -/
theorem Papers.arxiv_2501_16233.cubicity_le_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} : cubicity G ≤ k ↔ HasCubeRep G k :=
  ⟨fun hk ↦ (hasCubeRep_cubicity G).mono hk, cubicity_le_of_hasCubeRep⟩

/-- Roberts' upper bound for boxicity: `boxicity G ≤ k` whenever `G` is the intersection of `k`
interval graphs. -/
theorem Papers.arxiv_2501_16233.boxicity_le_of_iInf_intervalGraph
    {V : Type*} {G : SimpleGraph V} {k : ℕ} (I : Fin k → SimpleGraph V)
    (hI : ∀ i, IsIntervalGraph (I i)) (hinf : (⨅ i, I i) = G) : boxicity G ≤ k :=
  boxicity_le_of_hasBoxRep (hasBoxRep_iff_exists_iInf_intervalGraph.mpr ⟨I, hI, hinf⟩)

/-- Roberts' upper bound for cubicity: `cubicity G ≤ k` whenever `G` is the intersection of `k`
unit interval graphs. -/
theorem Papers.arxiv_2501_16233.cubicity_le_of_iInf_unitIntervalGraph
    {V : Type*} {G : SimpleGraph V} {k : ℕ} (I : Fin k → SimpleGraph V)
    (hI : ∀ i, IsUnitIntervalGraph (I i)) (hinf : (⨅ i, I i) = G) : cubicity G ≤ k :=
  cubicity_le_of_hasCubeRep (hasCubeRep_iff_exists_iInf_unitIntervalGraph.mpr ⟨I, hI, hinf⟩)

/-- Supergraph-separation helper for boxicity: if `k` interval supergraphs of `G` separate every
non-edge of `G`, then `boxicity G ≤ k`. -/
theorem Papers.arxiv_2501_16233.boxicity_le_of_supergraph_sep
    {V : Type*} {G : SimpleGraph V} {k : ℕ} (I : Fin k → SimpleGraph V)
    (hI : ∀ i, IsIntervalGraph (I i)) (hle : ∀ i, G ≤ I i)
    (hsep : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∃ i, ¬ (I i).Adj u v) : boxicity G ≤ k :=
  boxicity_le_of_iInf_intervalGraph I hI (iInf_eq_of_supergraph_sep I hle hsep)

/-- Supergraph-separation helper for cubicity: if `k` unit interval supergraphs of `G` separate
every non-edge of `G`, then `cubicity G ≤ k`. -/
theorem Papers.arxiv_2501_16233.cubicity_le_of_supergraph_sep
    {V : Type*} {G : SimpleGraph V} {k : ℕ} (I : Fin k → SimpleGraph V)
    (hI : ∀ i, IsUnitIntervalGraph (I i)) (hle : ∀ i, G ≤ I i)
    (hsep : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∃ i, ¬ (I i).Adj u v) : cubicity G ≤ k :=
  cubicity_le_of_iInf_unitIntervalGraph I hI (iInf_eq_of_supergraph_sep I hle hsep)

/-! ### Complete graphs, dimension at most `1`, `box ≤ cub`, and embeddings -/

/-- `G` has a `0`-box representation iff `G` is complete (`G = ⊤`). -/
theorem Papers.arxiv_2501_16233.hasBoxRep_zero_iff {V : Type*} {G : SimpleGraph V} :
    HasBoxRep G 0 ↔ G = ⊤ := by
  constructor
  · rintro ⟨f, hfbox, hfadj⟩
    ext u v
    simp only [SimpleGraph.top_adj]
    refine ⟨fun hadj ↦ G.ne_of_adj hadj, fun huv ↦ (hfadj huv).mpr ?_⟩
    rcases hfbox u with ⟨Iu, _, hfu⟩
    rcases hfbox v with ⟨Iv, _, hfv⟩
    refine ⟨Fin.elim0, ?_, ?_⟩
    · rw [hfu]; intro i; exact i.elim0
    · rw [hfv]; intro i; exact i.elim0
  · rintro rfl
    refine ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, by ext x; simp⟩,
      fun {u v} huv ↦ ?_⟩
    simp only [SimpleGraph.top_adj, huv, ne_eq, not_false_eq_true, Set.inter_self, true_iff]
    exact ⟨Fin.elim0, trivial⟩

/-- `G` has a `0`-cube representation iff `G` is complete (`G = ⊤`). -/
theorem Papers.arxiv_2501_16233.hasCubeRep_zero_iff {V : Type*} {G : SimpleGraph V} :
    HasCubeRep G 0 ↔ G = ⊤ := by
  constructor
  · rintro ⟨f, hfcube, hfadj⟩
    exact hasBoxRep_zero_iff.mp ⟨f, ⟨fun u ↦ (hfcube u).isKBox, hfadj⟩⟩
  · rintro rfl
    refine ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, by ext x; simp⟩,
      fun {u v} huv ↦ ?_⟩
    simp only [SimpleGraph.top_adj, huv, ne_eq, not_false_eq_true, Set.inter_self, true_iff]
    exact ⟨Fin.elim0, trivial⟩

/-- The boxicity of any complete graph `⊤` is `0`. -/
theorem Papers.arxiv_2501_16233.boxicity_top (V : Type*) :
    boxicity (⊤ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero (boxicity_le_of_hasBoxRep (hasBoxRep_zero_iff.mpr rfl))

/-- The cubicity of any complete graph `⊤` is `0`. -/
theorem Papers.arxiv_2501_16233.cubicity_top (V : Type*) :
    cubicity (⊤ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero (cubicity_le_of_hasCubeRep (hasCubeRep_zero_iff.mpr rfl))

/-- For a finite graph `G`, `boxicity G = 0` iff `G = ⊤`. -/
theorem Papers.arxiv_2501_16233.boxicity_eq_zero_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} : boxicity G = 0 ↔ G = ⊤ :=
  ⟨fun h ↦ hasBoxRep_zero_iff.mp (h ▸ hasBoxRep_boxicity G), fun h ↦ h ▸ boxicity_top V⟩

/-- For a finite graph `G`, `cubicity G = 0` iff `G = ⊤`. -/
theorem Papers.arxiv_2501_16233.cubicity_eq_zero_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} : cubicity G = 0 ↔ G = ⊤ :=
  ⟨fun h ↦ hasCubeRep_zero_iff.mp (h ▸ hasCubeRep_cubicity G), fun h ↦ h ▸ cubicity_top V⟩

/-- For a finite graph `G`, `0 < boxicity G` iff `G` is non-complete (`G ≠ ⊤`). -/
theorem Papers.arxiv_2501_16233.boxicity_pos_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} : 0 < boxicity G ↔ G ≠ ⊤ :=
  Nat.pos_iff_ne_zero.trans boxicity_eq_zero_iff.not

/-- For a finite graph `G`, `0 < cubicity G` iff `G` is non-complete (`G ≠ ⊤`). -/
theorem Papers.arxiv_2501_16233.cubicity_pos_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} : 0 < cubicity G ↔ G ≠ ⊤ :=
  Nat.pos_iff_ne_zero.trans cubicity_eq_zero_iff.not

/-- Alternate positive-dimension intersection characterization of `boxicity` for non-complete
graphs. -/
theorem Papers.arxiv_2501_16233.boxicity_eq_sInf_pos_of_ne_top {V : Type*}
    {G : SimpleGraph V} (hG : G ≠ ⊤) :
    boxicity G = sInf {k : ℕ | 0 < k ∧
      ∃ I : Fin k → SimpleGraph V, (∀ i, IsIntervalGraph (I i)) ∧ (⨅ i, I i) = G} := by
  rw [boxicity_def]
  congr 1
  ext k
  constructor
  · intro hk
    have hpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hG (hasBoxRep_zero_iff.mp (hk0 ▸ hk))
    exact ⟨hpos, hasBoxRep_iff_exists_iInf_intervalGraph.mp hk⟩
  · rintro ⟨_, hI⟩
    exact hasBoxRep_iff_exists_iInf_intervalGraph.mpr hI

/-- Alternate positive-dimension intersection characterization of `cubicity` for non-complete
graphs. -/
theorem Papers.arxiv_2501_16233.cubicity_eq_sInf_pos_of_ne_top {V : Type*}
    {G : SimpleGraph V} (hG : G ≠ ⊤) :
    cubicity G = sInf {k : ℕ | 0 < k ∧
      ∃ I : Fin k → SimpleGraph V, (∀ i, IsUnitIntervalGraph (I i)) ∧ (⨅ i, I i) = G} := by
  rw [cubicity_def]
  congr 1
  ext k
  constructor
  · intro hk
    have hpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hG (hasCubeRep_zero_iff.mp (hk0 ▸ hk))
    exact ⟨hpos, hasCubeRep_iff_exists_iInf_unitIntervalGraph.mp hk⟩
  · rintro ⟨_, hI⟩
    exact hasCubeRep_iff_exists_iInf_unitIntervalGraph.mpr hI

/-- A graph has a `1`-box representation iff it is an interval graph. -/
theorem Papers.arxiv_2501_16233.hasBoxRep_one_iff {V : Type*} {G : SimpleGraph V} :
    HasBoxRep G 1 ↔ IsIntervalGraph G := by
  rw [hasBoxRep_iff_exists_iInf_intervalGraph]
  constructor
  · rintro ⟨I, hI, rfl⟩
    rw [iInf_unique]
    exact hI default
  · intro hG
    refine ⟨fun _ ↦ G, fun _ ↦ hG, ?_⟩
    exact iInf_unique (f := fun _ : Fin 1 ↦ G)

/-- A graph has a `1`-cube representation iff it is a unit interval graph. -/
theorem Papers.arxiv_2501_16233.hasCubeRep_one_iff {V : Type*} {G : SimpleGraph V} :
    HasCubeRep G 1 ↔ IsUnitIntervalGraph G := by
  rw [hasCubeRep_iff_exists_iInf_unitIntervalGraph]
  constructor
  · rintro ⟨I, hI, rfl⟩
    rw [iInf_unique]
    exact hI default
  · intro hG
    refine ⟨fun _ ↦ G, fun _ ↦ hG, ?_⟩
    exact iInf_unique (f := fun _ : Fin 1 ↦ G)

/-- A finite graph has boxicity at most `1` iff it is an interval graph. -/
theorem Papers.arxiv_2501_16233.boxicity_le_one_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} : boxicity G ≤ 1 ↔ IsIntervalGraph G :=
  boxicity_le_iff.trans hasBoxRep_one_iff

/-- A finite graph has cubicity at most `1` iff it is a unit interval graph. -/
theorem Papers.arxiv_2501_16233.cubicity_le_one_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} : cubicity G ≤ 1 ↔ IsUnitIntervalGraph G :=
  cubicity_le_iff.trans hasCubeRep_one_iff

/-- For every finite simple graph `G`, `boxicity G ≤ cubicity G`. -/
theorem Papers.arxiv_2501_16233.boxicity_le_cubicity {V : Type*} [Finite V]
    (G : SimpleGraph V) : boxicity G ≤ cubicity G :=
  boxicity_le_of_hasBoxRep (hasCubeRep_cubicity G).hasBoxRep

/-- Pullback of a `k`-box representation along an induced graph embedding. -/
theorem Papers.arxiv_2501_16233.HasBoxRep.of_embedding {V W : Type*}
    {H : SimpleGraph V} {G : SimpleGraph W} {k : ℕ} (f : H ↪g G) (h : HasBoxRep G k) :
    HasBoxRep H k := by
  obtain ⟨r, hrbox, hradj⟩ := h
  refine ⟨fun u ↦ r (f u), fun u ↦ hrbox (f u), fun {u v} huv ↦ ?_⟩
  rw [← f.map_adj_iff]
  exact hradj (f.injective.ne huv)

/-- Pullback of a `k`-cube representation along an induced graph embedding. -/
theorem Papers.arxiv_2501_16233.HasCubeRep.of_embedding {V W : Type*}
    {H : SimpleGraph V} {G : SimpleGraph W} {k : ℕ} (f : H ↪g G) (h : HasCubeRep G k) :
    HasCubeRep H k := by
  obtain ⟨r, hrcube, hradj⟩ := h
  refine ⟨fun u ↦ r (f u), fun u ↦ hrcube (f u), fun {u v} huv ↦ ?_⟩
  rw [← f.map_adj_iff]
  exact hradj (f.injective.ne huv)

/-- Boxicity is invariant under graph isomorphism. -/
theorem Papers.arxiv_2501_16233.boxicity_congr {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : boxicity G = boxicity H := by
  simp only [boxicity_def]
  congr 1
  ext k
  exact ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Cubicity is invariant under graph isomorphism. -/
theorem Papers.arxiv_2501_16233.cubicity_congr {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : cubicity G = cubicity H := by
  simp only [cubicity_def]
  congr 1
  ext k
  exact ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Induced-subgraph monotonicity of boxicity via graph embeddings. -/
theorem Papers.arxiv_2501_16233.boxicity_le_of_embedding {V W : Type*} [Finite W]
    {G : SimpleGraph W} {H : SimpleGraph V} (f : H ↪g G) : boxicity H ≤ boxicity G :=
  boxicity_le_of_hasBoxRep ((hasBoxRep_boxicity G).of_embedding f)

/-- Induced-subgraph monotonicity of cubicity via graph embeddings. -/
theorem Papers.arxiv_2501_16233.cubicity_le_of_embedding {V W : Type*} [Finite W]
    {G : SimpleGraph W} {H : SimpleGraph V} (f : H ↪g G) : cubicity H ≤ cubicity G :=
  cubicity_le_of_hasCubeRep ((hasCubeRep_cubicity G).of_embedding f)

/-- Boxicity of an induced subgraph is at most the boxicity of the ambient finite graph. -/
theorem Papers.arxiv_2501_16233.boxicity_induce_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (s : Set V) : boxicity (G.induce s) ≤ boxicity G :=
  boxicity_le_of_embedding (SimpleGraph.Embedding.induce s)

/-- Cubicity of an induced subgraph is at most the cubicity of the ambient finite graph. -/
theorem Papers.arxiv_2501_16233.cubicity_induce_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (s : Set V) : cubicity (G.induce s) ≤ cubicity G :=
  cubicity_le_of_embedding (SimpleGraph.Embedding.induce s)

/-! ### Additivity of boxicity under binary and indexed complete graph joins -/

private lemma interval_no_both_nonedges {V W : Type*} {H : SimpleGraph (V ⊕ W)}
    (hH : IsIntervalGraph H) (hcross : ∀ u : V, ∀ w : W, H.Adj (.inl u) (.inr w))
    (hV : ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ ¬ H.Adj (.inl u₁) (.inl u₂))
    (hW : ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ ¬ H.Adj (.inr w₁) (.inr w₂)) : False := by
  obtain ⟨f, hf1, hf2⟩ := hH
  obtain ⟨u₁, u₂, hu, hnu⟩ := hV
  obtain ⟨w₁, w₂, hw, hnw⟩ := hW
  rcases hf1 (.inl u₁) with ⟨a₁, b₁, hab₁, hf_u₁⟩
  rcases hf1 (.inl u₂) with ⟨a₂, b₂, hab₂, hf_u₂⟩
  rcases hf1 (.inr w₁) with ⟨c₁, d₁, hcd₁, hf_w₁⟩
  rcases hf1 (.inr w₂) with ⟨c₂, d₂, hcd₂, hf_w₂⟩
  have hdisj_u : b₁ < a₂ ∨ b₂ < a₁ := by
    by_contra h
    push Not at h
    have hnon : (f (.inl u₁) ∩ f (.inl u₂)).Nonempty := by
      refine ⟨max a₁ a₂, ?_, ?_⟩
      · rw [hf_u₁]; exact ⟨le_max_left _ _, max_le hab₁ h.1⟩
      · rw [hf_u₂]; exact ⟨le_max_right _ _, max_le h.2 hab₂⟩
    exact hnu ((hf2 (fun heq ↦ hu (Sum.inl.inj heq))).mpr hnon)
  have hdisj_w : d₁ < c₂ ∨ d₂ < c₁ := by
    by_contra h
    push Not at h
    have hnon : (f (.inr w₁) ∩ f (.inr w₂)).Nonempty := by
      refine ⟨max c₁ c₂, ?_, ?_⟩
      · rw [hf_w₁]; exact ⟨le_max_left _ _, max_le hcd₁ h.1⟩
      · rw [hf_w₂]; exact ⟨le_max_right _ _, max_le h.2 hcd₂⟩
    exact hnw ((hf2 (fun heq ↦ hw (Sum.inr.inj heq))).mpr hnon)
  have hadj_11 : a₁ ≤ d₁ ∧ c₁ ≤ b₁ := by
    obtain ⟨x, hx1, hx2⟩ := (hf2 Sum.inl_ne_inr).mp (hcross u₁ w₁)
    rw [hf_u₁] at hx1; rw [hf_w₁] at hx2
    exact ⟨hx1.1.trans hx2.2, hx2.1.trans hx1.2⟩
  have hadj_12 : a₁ ≤ d₂ ∧ c₂ ≤ b₁ := by
    obtain ⟨x, hx1, hx2⟩ := (hf2 Sum.inl_ne_inr).mp (hcross u₁ w₂)
    rw [hf_u₁] at hx1; rw [hf_w₂] at hx2
    exact ⟨hx1.1.trans hx2.2, hx2.1.trans hx1.2⟩
  have hadj_21 : a₂ ≤ d₁ ∧ c₁ ≤ b₂ := by
    obtain ⟨x, hx1, hx2⟩ := (hf2 Sum.inl_ne_inr).mp (hcross u₂ w₁)
    rw [hf_u₂] at hx1; rw [hf_w₁] at hx2
    exact ⟨hx1.1.trans hx2.2, hx2.1.trans hx1.2⟩
  have hadj_22 : a₂ ≤ d₂ ∧ c₂ ≤ b₂ := by
    obtain ⟨x, hx1, hx2⟩ := (hf2 Sum.inl_ne_inr).mp (hcross u₂ w₂)
    rw [hf_u₂] at hx1; rw [hf_w₂] at hx2
    exact ⟨hx1.1.trans hx2.2, hx2.1.trans hx1.2⟩
  rcases hdisj_u with hbu | hbu <;> rcases hdisj_w with hdw | hdw <;> linarith

private lemma boxicity_join_le {V W : Type*} [Finite V] [Finite W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    boxicity (G₁.join G₂) ≤ boxicity G₁ + boxicity G₂ := by
  obtain ⟨I₁, hI₁, hinf₁⟩ :=
    hasBoxRep_iff_exists_iInf_intervalGraph.mp (hasBoxRep_boxicity G₁)
  obtain ⟨I₂, hI₂, hinf₂⟩ :=
    hasBoxRep_iff_exists_iInf_intervalGraph.mp (hasBoxRep_boxicity G₂)
  let J : Fin (boxicity G₁ + boxicity G₂) → SimpleGraph (V ⊕ W) := fun t ↦
    Sum.elim (fun i ↦ (I₁ i).join (⊤ : SimpleGraph W))
      (fun j ↦ (⊤ : SimpleGraph V).join (I₂ j)) (finSumFinEquiv.symm t)
  refine boxicity_le_of_supergraph_sep J (fun t ↦ ?_) (fun t ↦ ?_) (fun {x y} hxy hnot ↦ ?_)
  · dsimp only [J]
    rcases finSumFinEquiv.symm t with i | j
    · exact (hI₁ i).join_top_right W
    · exact (hI₂ j).join_top_left V
  · dsimp only [J]
    rcases finSumFinEquiv.symm t with i | j
    · intro x y hadj
      rcases x with u | w₁ <;> rcases y with v | w₂
      · simp only [Sum.elim_inl, SimpleGraph.join_adj_inl] at hadj ⊢
        have hinf_adj : (⨅ s, I₁ s).Adj u v := hinf₁.symm ▸ hadj
        exact (SimpleGraph.iInf_adj.mp hinf_adj).1 i
      · simp only [Sum.elim_inl, SimpleGraph.join_adj_inl_inr]
      · simp only [Sum.elim_inl, SimpleGraph.join_adj_inr_inl]
      · simp only [Sum.elim_inl, SimpleGraph.join_adj_inr, SimpleGraph.top_adj]
        exact G₂.ne_of_adj (by simpa only [SimpleGraph.join_adj_inr] using hadj)
    · intro x y hadj
      rcases x with u₁ | w <;> rcases y with u₂ | z
      · simp only [Sum.elim_inr, SimpleGraph.join_adj_inl, SimpleGraph.top_adj]
        exact G₁.ne_of_adj (by simpa only [SimpleGraph.join_adj_inl] using hadj)
      · simp only [Sum.elim_inr, SimpleGraph.join_adj_inl_inr]
      · simp only [Sum.elim_inr, SimpleGraph.join_adj_inr_inl]
      · simp only [Sum.elim_inr, SimpleGraph.join_adj_inr] at hadj ⊢
        have hinf_adj : (⨅ s, I₂ s).Adj w z := hinf₂.symm ▸ hadj
        exact (SimpleGraph.iInf_adj.mp hinf_adj).1 j
  · rcases x with u | w₁ <;> rcases y with v | w₂
    · have hne : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
      have hnot₁ : ¬ G₁.Adj u v := fun hadj ↦ hnot (by simpa only [SimpleGraph.join_adj_inl])
      have hnot_inf : ¬ (⨅ i, I₁ i).Adj u v := by rwa [hinf₁]
      rw [SimpleGraph.iInf_adj, not_and_or] at hnot_inf
      rcases hnot_inf with hnot_all | hne'
      · push Not at hnot_all
        obtain ⟨i, hi⟩ := hnot_all
        refine ⟨finSumFinEquiv (.inl i), ?_⟩
        simpa only [J, Equiv.symm_apply_apply, Sum.elim_inl, SimpleGraph.join_adj_inl] using hi
      · exact (hne' hne).elim
    · exact False.elim (hnot (SimpleGraph.join_adj_inl_inr u w₂))
    · exact False.elim (hnot (SimpleGraph.join_adj_inr_inl w₁ v))
    · have hne : w₁ ≠ w₂ := fun h ↦ hxy (congrArg Sum.inr h)
      have hnot₂ : ¬ G₂.Adj w₁ w₂ := fun hadj ↦ hnot (by simpa only [SimpleGraph.join_adj_inr])
      have hnot_inf : ¬ (⨅ j, I₂ j).Adj w₁ w₂ := by rwa [hinf₂]
      rw [SimpleGraph.iInf_adj, not_and_or] at hnot_inf
      rcases hnot_inf with hnot_all | hne'
      · push Not at hnot_all
        obtain ⟨j, hj⟩ := hnot_all
        refine ⟨finSumFinEquiv (.inr j), ?_⟩
        simpa only [J, Equiv.symm_apply_apply, Sum.elim_inr, SimpleGraph.join_adj_inr] using hj
      · exact (hne' hne).elim

private lemma boxicity_le_card_comap {V U : Type*} {k : ℕ} {G : SimpleGraph V}
    {I : Fin k → SimpleGraph U} (hI : ∀ i, IsIntervalGraph (I i))
    {f : V → U} (hf : Function.Injective f) (hle : ∀ i, G ≤ (I i).comap f)
    {S : Finset (Fin k)}
    (hsep : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∃ i ∈ S, ¬ (I i).Adj (f u) (f v)) :
    boxicity G ≤ S.card := by
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let J : Fin (Fintype.card S) → SimpleGraph V := fun t ↦ (I (e t).1).comap f
  have hle_card : boxicity G ≤ Fintype.card S := by
    refine boxicity_le_of_supergraph_sep J (fun t ↦ (hI (e t).1).comap hf)
      (fun t ↦ hle (e t).1) (fun {u v} huv hnot ↦ ?_)
    obtain ⟨i, hiS, hi⟩ := hsep huv hnot
    refine ⟨e.symm ⟨i, hiS⟩, ?_⟩
    simpa only [J, SimpleGraph.comap_adj, Equiv.apply_symm_apply] using hi
  simpa only [Fintype.card_coe] using hle_card

private lemma le_boxicity_join {V W : Type*} [Finite V] [Finite W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    boxicity G₁ + boxicity G₂ ≤ boxicity (G₁.join G₂) := by
  classical
  obtain ⟨I, hI, hinf⟩ :=
    hasBoxRep_iff_exists_iInf_intervalGraph.mp (hasBoxRep_boxicity (G₁.join G₂))
  let k := boxicity (G₁.join G₂)
  let S₁ : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ ¬ (I i).Adj (.inl u₁) (.inl u₂)
  let S₂ : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ ¬ (I i).Adj (.inr w₁) (.inr w₂)
  have hI_sup : ∀ i, G₁.join G₂ ≤ I i := by
    intro i x y hadj
    have hadj' : (⨅ s, I s).Adj x y := hinf.symm ▸ hadj
    exact (SimpleGraph.iInf_adj.mp hadj').1 i
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi₂
    exact interval_no_both_nonedges (hI i)
      (fun u w ↦ hI_sup i (SimpleGraph.join_adj_inl_inr u w)) hi₁ hi₂
  have hbox₁ : boxicity G₁ ≤ S₁.card := by
    refine boxicity_le_card_comap hI Sum.inl_injective (fun i u v hadj ↦ ?_)
      (fun {u v} huv hnot ↦ ?_)
    · simpa only [SimpleGraph.comap_adj] using
        hI_sup i (by simpa only [SimpleGraph.join_adj_inl] using hadj)
    · have hnot' : ¬ (⨅ i, I i).Adj (.inl u) (.inl v) := by
        rw [hinf]; simpa only [SimpleGraph.join_adj_inl] using hnot
      rw [SimpleGraph.iInf_adj, not_and_or] at hnot'
      rcases hnot' with hnot_all | hne'
      · push Not at hnot_all
        obtain ⟨i, hi⟩ := hnot_all
        refine ⟨i, ?_, hi⟩
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u, v, huv, hi⟩
      · exact (hne' (fun h ↦ huv (Sum.inl.inj h))).elim
  have hbox₂ : boxicity G₂ ≤ S₂.card := by
    refine boxicity_le_card_comap hI Sum.inr_injective (fun i u v hadj ↦ ?_)
      (fun {u v} huv hnot ↦ ?_)
    · simpa only [SimpleGraph.comap_adj] using
        hI_sup i (by simpa only [SimpleGraph.join_adj_inr] using hadj)
    · have hnot' : ¬ (⨅ i, I i).Adj (.inr u) (.inr v) := by
        rw [hinf]; simpa only [SimpleGraph.join_adj_inr] using hnot
      rw [SimpleGraph.iInf_adj, not_and_or] at hnot'
      rcases hnot' with hnot_all | hne'
      · push Not at hnot_all
        obtain ⟨i, hi⟩ := hnot_all
        refine ⟨i, ?_, hi⟩
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u, v, huv, hi⟩
      · exact (hne' (fun h ↦ huv (Sum.inr.inj h))).elim
  calc boxicity G₁ + boxicity G₂
      ≤ S₁.card + S₂.card := Nat.add_le_add hbox₁ hbox₂
    _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = boxicity (G₁.join G₂) := Fintype.card_fin k

/-- Additivity of boxicity under the binary complete join of finite graphs. -/
theorem Papers.arxiv_2501_16233.boxicity_join {V W : Type*} [Finite V] [Finite W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    boxicity (G₁.join G₂) = boxicity G₁ + boxicity G₂ :=
  le_antisymm (boxicity_join_le G₁ G₂) (le_boxicity_join G₁ G₂)

private def isoSigmaJoinFinSucc {n : ℕ} {V : Fin (n + 1) → Type*}
    (G : ∀ i : Fin (n + 1), SimpleGraph (V i)) :
    (SimpleGraph.sigmaJoin (fun i : Fin n ↦ G i.castSucc)).join (G (Fin.last n)) ≃g
      SimpleGraph.sigmaJoin G :=
  let toFun : (Σ i : Fin n, V i.castSucc) ⊕ V (Fin.last n) → Σ i : Fin (n + 1), V i
    | .inl ⟨i, x⟩ => ⟨i.castSucc, x⟩
    | .inr x => ⟨Fin.last n, x⟩
  let invFun : (Σ i : Fin (n + 1), V i) → (Σ i : Fin n, V i.castSucc) ⊕ V (Fin.last n) :=
    fun p ↦ Fin.lastCases (motive := fun j ↦ V j → (Σ k : Fin n, V k.castSucc) ⊕ V (Fin.last n))
      (fun y ↦ .inr y) (fun k y ↦ .inl ⟨k, y⟩) p.1 p.2
  { toFun := toFun
    invFun := invFun
    left_inv := fun
      | .inl ⟨k, x⟩ => by simp only [toFun, invFun, Fin.lastCases_castSucc]
      | .inr x => by simp only [toFun, invFun, Fin.lastCases_last]
    right_inv := fun ⟨i, x⟩ ↦ by
      refine Fin.lastCases (motive := fun j ↦ ∀ y : V j, toFun (invFun ⟨j, y⟩) = ⟨j, y⟩)
        (fun y ↦ by simp only [invFun, Fin.lastCases_last, toFun])
        (fun k y ↦ by simp only [invFun, Fin.lastCases_castSucc, toFun]) i x
    map_rel_iff' := fun {p q} ↦ by
      rcases p with ⟨i, x⟩ | x <;> rcases q with ⟨j, y⟩ | y
      · by_cases h : i = j
        · subst h
          simp only [Equiv.coe_fn_mk, toFun, SimpleGraph.join_adj_inl,
            SimpleGraph.sigmaJoin_adj_mk_same]
        · simp only [Equiv.coe_fn_mk, toFun, SimpleGraph.join_adj_inl]
          exact ⟨fun _ ↦ SimpleGraph.sigmaJoin_adj.mpr (Or.inl h),
            fun _ ↦ SimpleGraph.sigmaJoin_adj.mpr (Or.inl (Fin.castSucc_inj.ne.mpr h))⟩
      · simp only [Equiv.coe_fn_mk, toFun, SimpleGraph.join_adj_inl_inr]
        exact ⟨fun _ ↦ trivial,
          fun _ ↦ SimpleGraph.sigmaJoin_adj.mpr (Or.inl (Fin.castSucc_ne_last i))⟩
      · simp only [Equiv.coe_fn_mk, toFun, SimpleGraph.join_adj_inr_inl]
        exact ⟨fun _ ↦ trivial,
          fun _ ↦ SimpleGraph.sigmaJoin_adj.mpr (Or.inl (Fin.castSucc_ne_last j).symm)⟩
      · simp only [Equiv.coe_fn_mk, toFun, SimpleGraph.join_adj_inr,
          SimpleGraph.sigmaJoin_adj_mk_same] }

private lemma boxicity_sigmaJoin_fin : ∀ (n : ℕ) {V : Fin n → Type*} [∀ i, Finite (V i)]
    (G : ∀ i : Fin n, SimpleGraph (V i)),
    boxicity (SimpleGraph.sigmaJoin G) = ∑ i : Fin n, boxicity (G i)
  | 0, V, _, G => by
    have htop : SimpleGraph.sigmaJoin G = ⊤ := by
      ext ⟨i, _⟩; exact i.elim0
    rw [htop, boxicity_top, Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, V, _, G => by
    rw [← boxicity_congr (isoSigmaJoinFinSucc G), boxicity_join,
      boxicity_sigmaJoin_fin n (fun i : Fin n ↦ G i.castSucc), Fin.sum_univ_castSucc]

private lemma boxicity_congr_idx {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) {i j : ι} (h : i = j) :
    boxicity (G i) = boxicity (G j) := by
  subst h; rfl

/-- Additivity of boxicity under the indexed complete join `SimpleGraph.sigmaJoin G` of a finite
family of finite graphs. -/
theorem Papers.arxiv_2501_16233.boxicity_sigmaJoin
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Finite (V i)]
    (G : ∀ i, SimpleGraph (V i)) :
    boxicity (SimpleGraph.sigmaJoin G) = ∑ i, boxicity (G i) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let iso : SimpleGraph.sigmaJoin (fun k : Fin (Fintype.card ι) ↦ G (e.symm k)) ≃g
      SimpleGraph.sigmaJoin G :=
    ⟨e.symm.sigmaCongrLeft, fun {p q} ↦ by
      rcases p with ⟨k₁, x₁⟩; rcases q with ⟨k₂, x₂⟩
      by_cases h : k₁ = k₂
      · subst h
        simp only [Equiv.sigmaCongrLeft_apply, SimpleGraph.sigmaJoin_adj_mk_same]
      · simp only [Equiv.sigmaCongrLeft_apply]
        exact ⟨fun _ ↦ SimpleGraph.sigmaJoin_adj.mpr (Or.inl h),
          fun _ ↦ SimpleGraph.sigmaJoin_adj.mpr (Or.inl (e.symm.injective.ne h))⟩⟩
  rw [← boxicity_congr iso, boxicity_sigmaJoin_fin]
  exact (Fintype.sum_equiv e (fun i ↦ boxicity (G i))
    (fun k ↦ boxicity (G (e.symm k)))
    (fun i ↦ (boxicity_congr_idx G (e.symm_apply_apply i)).symm)).symm

/-- Downstream helper: if `S : ι → Set W` is a family of pairwise disjoint vertex subsets of `H`
such that distinct blocks are completely joined in `H`, then the sum of the boxicities of the
induced subgraphs `H.induce (S i)` is at most `boxicity H`. -/
theorem Papers.arxiv_2501_16233.sum_boxicity_induce_le_of_pairwise_join
    {ι W : Type*} [Fintype ι] [Finite W] {H : SimpleGraph W}
    (S : ι → Set W) (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hjoin : ∀ ⦃i j⦄, i ≠ j → ∀ ⦃x⦄, x ∈ S i → ∀ ⦃y⦄, y ∈ S j → H.Adj x y) :
    ∑ i, boxicity (H.induce (S i)) ≤ boxicity H := by
  let f : SimpleGraph.sigmaJoin (fun i ↦ H.induce (S i)) ↪g H :=
    { toFun := fun p ↦ p.2.1
      inj' := by
        rintro ⟨i, x⟩ ⟨j, y⟩ heq
        dsimp at heq
        by_cases hij : i = j
        · subst hij
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext heq))
        · exact False.elim (Set.disjoint_left.mp (hdisj hij) x.2 (heq ▸ y.2))
      map_rel_iff' := by
        rintro ⟨i, x⟩ ⟨j, y⟩
        by_cases hij : i = j
        · subst hij
          simp only [SimpleGraph.sigmaJoin_adj_mk_same, SimpleGraph.induce_adj]
          rfl
        · exact ⟨fun _ ↦ SimpleGraph.sigmaJoin_adj.mpr (Or.inl hij),
            fun _ ↦ hjoin hij x.2 y.2⟩ }
  rw [← boxicity_sigmaJoin (fun i ↦ H.induce (S i))]
  exact boxicity_le_of_embedding f

/-! ### Benchmark non-vacuity witnesses -/

/-- Witness: the edgeless graph on `2` vertices has boxicity `1`. -/
theorem Papers.arxiv_2501_16233.boxicity_bot_fin_two :
    boxicity (⊥ : SimpleGraph (Fin 2)) = 1 := by
  have hne : (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ := by
    intro h
    have hadj : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 :=
      h ▸ (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    exact hadj
  have hpos : 1 ≤ boxicity (⊥ : SimpleGraph (Fin 2)) := boxicity_pos_iff.mpr hne
  have hle : boxicity (⊥ : SimpleGraph (Fin 2)) ≤ 1 := by
    rw [boxicity_le_one_iff]
    refine ⟨fun u ↦ if u = 0 then Set.Icc 0 1 else Set.Icc 2 3, fun u ↦ ?_, fun {u v} huv ↦ ?_⟩
    · fin_cases u
      · exact ⟨0, 1, by norm_num, rfl⟩
      · exact ⟨2, 3, by norm_num, rfl⟩
    · fin_cases u <;> fin_cases v
      · exact (huv rfl).elim
      · simp only [SimpleGraph.bot_adj, false_iff, Set.not_nonempty_iff_eq_empty]
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro hx; linarith [hx.1.2, hx.2.1]
      · simp only [SimpleGraph.bot_adj, false_iff, Set.not_nonempty_iff_eq_empty]
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro hx; linarith [hx.1.1, hx.2.2]
      · exact (huv rfl).elim
  omega

/-- Witness: the edgeless graph on `2` vertices has cubicity `1`. -/
theorem Papers.arxiv_2501_16233.cubicity_bot_fin_two :
    cubicity (⊥ : SimpleGraph (Fin 2)) = 1 := by
  have hpos : 1 ≤ cubicity (⊥ : SimpleGraph (Fin 2)) := by
    have h1 := boxicity_le_cubicity (⊥ : SimpleGraph (Fin 2))
    rw [boxicity_bot_fin_two] at h1
    exact h1
  have hle : cubicity (⊥ : SimpleGraph (Fin 2)) ≤ 1 := by
    rw [cubicity_le_one_iff]
    refine ⟨fun u ↦ if u = 0 then Set.Icc 0 1 else Set.Icc 2 3, fun u ↦ ?_, fun {u v} huv ↦ ?_⟩
    · fin_cases u
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
    · fin_cases u <;> fin_cases v
      · exact (huv rfl).elim
      · simp only [SimpleGraph.bot_adj, false_iff, Set.not_nonempty_iff_eq_empty]
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro hx; linarith [hx.1.2, hx.2.1]
      · simp only [SimpleGraph.bot_adj, false_iff, Set.not_nonempty_iff_eq_empty]
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro hx; linarith [hx.1.1, hx.2.2]
      · exact (huv rfl).elim
  omega

/-- Witness: the complete join of two edgeless graphs on `2` vertices (`C_4`) has boxicity `2`. -/
theorem Papers.arxiv_2501_16233.boxicity_join_bot_fin_two :
    boxicity ((⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))) = 2 := by
  rw [boxicity_join, boxicity_bot_fin_two]

end
