module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Sun, Alex Markham, Pratik Misra,
   Carsten Marr, "Addressing pitfalls in implicit unobserved confounding synthesis using
   explicit block hierarchical ancestral sampling", arXiv:2503.09194 (v2),
   https://arxiv.org/abs/2503.09194. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.AncestralGraph
public import PaperLib.Statistics.Causal.DSeparation

/-!
# Causal Graph Conditional Independence Semantics and Ancestral Mixed Graphs

This module formalizes the graph-theoretic notations, directed acyclic graph (DAG) conditional
independence semantics, latent-confounder representation limits for observable DAGs, ancestral
mixed graphs (with both directed/bidirected ADMGs and general mixed graphs admitting undirected
edges), inducing-path and maximal ancestral graph (MAG) properties, and $O$-Markov / distribution
equivalence relations from Appendices A–C of `arXiv:2503.09194v2` under standard Lean axioms.

## Main declarations

- **Graph notations & DAG CI semantics**: `CIRel`, `parents`, `children`, `neighbors`,
  `IsSourceVertex`, `isAcyclic_of_rank`, `SatisfiesLocalCausalMarkov`, `IsIMap`,
  `satisfiesLocalCausalMarkov_of_isIMap`, `satisfiesLocalCausalMarkov_isDSeparated`,
  `SatisfiesMinimality`, `SatisfiesFaithfulness`, `IsFaithfulTo`,
  `IsFaithfulTo.satisfiesMinimality`, `exists_satisfiesMinimality_and_not_isFaithfulTo`,
  `AreMarkovEquivalent`, `areMarkovEquivalent_iff_isDSeparated`.
- **Latent-confounder representation limits**: `spirtesLatentDAG`, `spirtesIncompleteObsDAG`,
  `spirtesAugmentedObsDAG`, `no_observable_digraph_matches_spirtesLatentDAG`.
- **Ancestral mixed graphs, inducing paths, MAGs & equivalence relations**:
  `sgs_thm6_1_not_isMSeparated_of_hasInducingPath`, `isMAG_pureDirected_of_isAcyclic`,
  `isMAG_inducingPathGraph_univ_eq`, `nonAncestralExampleADMG`,
  `not_isAncestral_nonAncestralExampleADMG`, `MixedGraph`, `MixedGraph.ofDirectedMixedGraph`,
  `MixedGraph.HasUndirectedArrowheadViolation`, `MixedGraph.IsAncestral`,
  `MixedGraph.isAncestral_ofDirectedMixedGraph_iff`, `nonAncestralRightExampleGraph`,
  `not_isAncestral_nonAncestralRightExampleGraph`, `sgsInducingPathGraph`,
  `spirtesInducingPathDAG`, `isInducing_spirtesInducingPathWalk`, `almostCycleLatentDAG`,
  `not_isAncestral_inducingPathGraph_almostCycleLatentDAG`, `AreOMarkovEquivalent`,
  `AreDistributionEquivalent`, `SatisfiesOLocalCausalMarkov`, `AreODistributionEquivalent`.

## Source correspondence

- Appendix A (`\label{sec:notations}`, `notations.tex`): `parents`, `children`, `neighbors`,
  `IsSourceVertex`.
- Appendix B.1 (`\label{sec:dag_ci}`, `preliminary_dag.tex`): `CIRel`,
  `SatisfiesLocalCausalMarkov`, `IsIMap`, `satisfiesLocalCausalMarkov_of_isIMap`,
  `SatisfiesMinimality`, `SatisfiesFaithfulness`, `IsFaithfulTo`,
  `IsFaithfulTo.satisfiesMinimality`, `exists_satisfiesMinimality_and_not_isFaithfulTo`,
  `AreMarkovEquivalent`, `areMarkovEquivalent_iff_isDSeparated`.
- Appendix B.2 (`\label{sec:dag_problem}`, `preliminary_dag.tex`):
  `spirtesLatentDAG`, `spirtesIncompleteObsDAG`, `spirtesAugmentedObsDAG`,
  `no_observable_digraph_matches_spirtesLatentDAG`.
- Appendix C (`\label{sec:ancestral_graph}`, `preliminary_ancestral_graph.tex`):
  `Statistics.DirectedMixedGraph` from `PaperLib.Statistics.Causal.AncestralGraph`,
  `sgs_thm6_1_not_isMSeparated_of_hasInducingPath` (Remark on Spirtes–Glymour–Scheines Thm 6.1),
  `isMAG_pureDirected_of_isAcyclic` ("A DAG is also a MAG"),
  `isMAG_inducingPathGraph_univ_eq` (MAG inducing-path proposition), `nonAncestralExampleADMG`
  (Fig. 9 left), `MixedGraph` and `nonAncestralRightExampleGraph` (Fig. 9 right),
  `sgsInducingPathGraph`, `spirtesInducingPathDAG` (Figs. 7–8), `almostCycleLatentDAG` and
  `not_isAncestral_inducingPathGraph_almostCycleLatentDAG` (Prop. 7 / Example 1),
  `AreOMarkovEquivalent`, `AreDistributionEquivalent`, `AreODistributionEquivalent`.
-/

public section

open Relation Statistics

namespace Papers.arxiv_2503_09194

/-! ### Graph-Theoretic Notations and DAG Conditional Independence Semantics -/

section PreliminariesDAG
variable {V : Type*}

/-- A ternary conditional independence relation $X \perp Y \mid Z$ on subsets of `V`. -/
abbrev CIRel (V : Type*) : Type _ := Set V → Set V → Set V → Prop
/-- The parent set $\mathrm{pa}(v) = \{u \in V \mid u \to v\}$ of a vertex `v` in a digraph `D`. -/
def parents (D : Digraph V) (v : V) : Set V := {u | D.Adj u v}
/-- Definitional equation for `parents`. -/
lemma parents_def (D : Digraph V) (v : V) : parents D v = {u | D.Adj u v} := by rfl
/-- Membership characterization for `parents D v`. -/
@[simp, grind =] theorem mem_parents_iff {D : Digraph V} {v u : V} :
    u ∈ parents D v ↔ D.Adj u v := .rfl
/-- `parents D v` coincides with `D.inNeighborSet v`. -/
theorem parents_eq_inNeighborSet (D : Digraph V) (v : V) :
    parents D v = D.inNeighborSet v := by rfl
/-- The child set $\mathrm{ch}(v) = \{w \in V \mid v \to w\}$ of a vertex `v` in a digraph `D`. -/
def children (D : Digraph V) (v : V) : Set V := {w | D.Adj v w}
/-- Definitional equation for `children`. -/
lemma children_def (D : Digraph V) (v : V) : children D v = {w | D.Adj v w} := by rfl
/-- Membership characterization for `children D v`. -/
@[simp, grind =] theorem mem_children_iff {D : Digraph V} {v w : V} :
    w ∈ children D v ↔ D.Adj v w := .rfl
/-- `children D v` coincides with `D.outNeighborSet v`. -/
theorem children_eq_outNeighborSet (D : Digraph V) (v : V) :
    children D v = D.outNeighborSet v := by rfl
/-- The neighbor set $\mathrm{ne}(v) = \mathrm{pa}(v) \cup \mathrm{ch}(v)$ of `v` in `D`. -/
def neighbors (D : Digraph V) (v : V) : Set V := parents D v ∪ children D v
/-- Definitional equation for `neighbors`. -/
lemma neighbors_def (D : Digraph V) (v : V) :
    neighbors D v = parents D v ∪ children D v := by rfl
/-- Membership characterization for `neighbors D v`. -/
@[simp, grind =] theorem mem_neighbors_iff {D : Digraph V} {v u : V} :
    u ∈ neighbors D v ↔ D.Adj u v ∨ D.Adj v u := .rfl
/-- A vertex `v` in a digraph `D` is a root (source) variable if its parent set is empty. -/
def IsSourceVertex (D : Digraph V) (v : V) : Prop := parents D v = ∅
/-- Definitional equation for `IsSourceVertex`. -/
lemma isSourceVertex_def (D : Digraph V) (v : V) :
    IsSourceVertex D v = (parents D v = ∅) := by rfl
/-- Characterization of `IsSourceVertex D v` by absence of incoming directed edges. -/
theorem isSourceVertex_iff {D : Digraph V} {v : V} :
    IsSourceVertex D v ↔ ∀ u : V, ¬ D.Adj u v := Set.eq_empty_iff_forall_notMem
/-- The local causal Markov condition for a pair `(D, ci)`: every variable `y` is conditionally
independent of its non-descendants outside its parent set given its parents
$y \perp (V \setminus (\mathrm{de}(y) \cup \mathrm{pa}(y))) \mid \mathrm{pa}(y)$. -/
def SatisfiesLocalCausalMarkov (D : Digraph V) (ci : CIRel V) : Prop :=
  ∀ y : V, ci {y} (Set.univ \ (D.descendantSet {y} ∪ parents D y)) (parents D y)
/-- Definitional equation for `SatisfiesLocalCausalMarkov`. -/
lemma satisfiesLocalCausalMarkov_def (D : Digraph V) (ci : CIRel V) :
    SatisfiesLocalCausalMarkov D ci =
      ∀ y : V, ci {y} (Set.univ \ (D.descendantSet {y} ∪ parents D y)) (parents D y) := by rfl
/-- Characterization of `SatisfiesLocalCausalMarkov D ci`. -/
@[grind =] theorem satisfiesLocalCausalMarkov_iff {D : Digraph V} {ci : CIRel V} :
    SatisfiesLocalCausalMarkov D ci ↔
      ∀ y : V, ci {y} (Set.univ \ (D.descendantSet {y} ∪ parents D y)) (parents D y) := .rfl
/-- A digraph `D` is an I-map (independence map) of a conditional independence relation `ci` if
every $d$-separation assertion in `D` holds in `ci` ($\mathrm{CI}(D) \subseteq \mathrm{CI}(P)$). -/
def IsIMap (D : Digraph V) (ci : CIRel V) : Prop :=
  ∀ X Y Z : Set V, D.IsDSeparated X Y Z → ci X Y Z
/-- Definitional equation for `IsIMap`. -/
lemma isIMap_def (D : Digraph V) (ci : CIRel V) :
    IsIMap D ci = ∀ X Y Z : Set V, D.IsDSeparated X Y Z → ci X Y Z := by rfl
/-- Characterization of `IsIMap D ci`. -/
@[grind =] theorem isIMap_iff {D : Digraph V} {ci : CIRel V} :
    IsIMap D ci ↔ ∀ X Y Z : Set V, D.IsDSeparated X Y Z → ci X Y Z := .rfl
/-- Every digraph `D` is an I-map of its own $d$-separation relation `D.IsDSeparated`. -/
@[simp] theorem isIMap_isDSeparated (D : Digraph V) : IsIMap D D.IsDSeparated := fun _ _ _ h ↦ h
/-- In any acyclic digraph `D`, if `D` is an I-map of `ci`, then `(D, ci)` satisfies the local
causal Markov condition. -/
theorem satisfiesLocalCausalMarkov_of_isIMap {D : Digraph V} {ci : CIRel V}
    (hD : D.IsAcyclic) (hI : IsIMap D ci) : SatisfiesLocalCausalMarkov D ci := by
  intro y
  have hset : Set.univ \ (D.descendantSet {y} ∪ parents D y) =
      (Set.univ \ D.descendantSet {y}) \ D.inNeighborSet y := by
    rw [Set.sdiff_sdiff, parents_eq_inNeighborSet]
  rw [hset]; exact hI _ _ _ (hD.isDSeparated_singleton_nonDescendant y)
/-- Every acyclic digraph `D` satisfies the local causal Markov condition with respect to its own
$d$-separation relation `D.IsDSeparated`. -/
theorem satisfiesLocalCausalMarkov_isDSeparated {D : Digraph V} (hD : D.IsAcyclic) :
    SatisfiesLocalCausalMarkov D D.IsDSeparated :=
  satisfiesLocalCausalMarkov_of_isIMap hD (isIMap_isDSeparated D)
/-- The minimality condition for `(D, ci)`: `D` is an I-map of `ci` and no proper spanning
subdigraph `D' < D` is an I-map of `ci`. -/
def SatisfiesMinimality (D : Digraph V) (ci : CIRel V) : Prop :=
  IsIMap D ci ∧ ∀ D' : Digraph V, D' < D → ¬ IsIMap D' ci
/-- Definitional equation for `SatisfiesMinimality`. -/
lemma satisfiesMinimality_def (D : Digraph V) (ci : CIRel V) :
    SatisfiesMinimality D ci =
      (IsIMap D ci ∧ ∀ D' : Digraph V, D' < D → ¬ IsIMap D' ci) := by rfl
/-- Characterization of `SatisfiesMinimality D ci`. -/
@[grind =] theorem satisfiesMinimality_iff {D : Digraph V} {ci : CIRel V} :
    SatisfiesMinimality D ci ↔ IsIMap D ci ∧ ∀ D' : Digraph V, D' < D → ¬ IsIMap D' ci := .rfl
/-- The faithfulness condition for `(D, ci)`: every conditional independence assertion in `ci` is
encoded by $d$-separation in `D` ($\mathrm{CI}(P) \subseteq \mathrm{CI}(D)$). -/
def SatisfiesFaithfulness (D : Digraph V) (ci : CIRel V) : Prop :=
  ∀ X Y Z : Set V, ci X Y Z → D.IsDSeparated X Y Z
/-- Definitional equation for `SatisfiesFaithfulness`. -/
lemma satisfiesFaithfulness_def (D : Digraph V) (ci : CIRel V) :
    SatisfiesFaithfulness D ci = ∀ X Y Z : Set V, ci X Y Z → D.IsDSeparated X Y Z := by rfl
/-- Characterization of `SatisfiesFaithfulness D ci`. -/
@[grind =] theorem satisfiesFaithfulness_iff {D : Digraph V} {ci : CIRel V} :
    SatisfiesFaithfulness D ci ↔ ∀ X Y Z : Set V, ci X Y Z → D.IsDSeparated X Y Z := .rfl
/-- A conditional independence relation `ci` is faithful to a digraph `D` if `D` is an I-map of
`ci` and `(D, ci)` satisfies the faithfulness condition ($\mathrm{CI}(P) = \mathrm{CI}(D)$). -/
def IsFaithfulTo (D : Digraph V) (ci : CIRel V) : Prop :=
  IsIMap D ci ∧ SatisfiesFaithfulness D ci
/-- Definitional equation for `IsFaithfulTo`. -/
lemma isFaithfulTo_def (D : Digraph V) (ci : CIRel V) :
    IsFaithfulTo D ci = (IsIMap D ci ∧ SatisfiesFaithfulness D ci) := by rfl
/-- Characterization of `IsFaithfulTo D ci` as exact pointwise agreement with `D.IsDSeparated`. -/
theorem isFaithfulTo_iff_forall {D : Digraph V} {ci : CIRel V} :
    IsFaithfulTo D ci ↔ ∀ X Y Z : Set V, ci X Y Z ↔ D.IsDSeparated X Y Z :=
  ⟨fun ⟨hI, hF⟩ X Y Z ↦ ⟨hF X Y Z, hI X Y Z⟩,
    fun h ↦ ⟨fun X Y Z hD ↦ (h X Y Z).mpr hD, fun X Y Z hc ↦ (h X Y Z).mp hc⟩⟩
/-- Every digraph `D` has its own $d$-separation relation `D.IsDSeparated` faithful to `D`. -/
@[simp] theorem isFaithfulTo_isDSeparated (D : Digraph V) : IsFaithfulTo D D.IsDSeparated :=
  ⟨isIMap_isDSeparated D, fun _ _ _ h ↦ h⟩
/-- Adjacent vertices in a digraph `D` cannot be $d$-separated by any conditioning set `Z` that
excludes both endpoints. -/
theorem not_isDSeparated_singleton_of_adj {D : Digraph V} {u v : V} {Z : Set V}
    (huv : D.Adj u v) (hu : u ∉ Z) (hv : v ∉ Z) : ¬ D.IsDSeparated {u} {v} Z :=
  fun hsep ↦ hsep ⟨u, rfl, v, rfl, .consFwd huv .nil, hu, hv⟩
/-- In any acyclic digraph `D`, faithfulness of `ci` to `D` implies the minimality condition
`SatisfiesMinimality D ci`. -/
theorem IsFaithfulTo.satisfiesMinimality {D : Digraph V} {ci : CIRel V}
    (hD : D.IsAcyclic) (hF : IsFaithfulTo D ci) : SatisfiesMinimality D ci := by
  refine ⟨hF.1, fun D' hlt hI' ↦ ?_⟩
  have hnotle : ¬ D ≤ D' := not_le_of_gt hlt
  have hex : ∃ u v : V, D.Adj u v ∧ ¬ D'.Adj u v := by
    by_contra! hle; exact hnotle fun u v huv ↦ hle u v huv
  obtain ⟨u, v, huv, hnotuv⟩ := hex
  have hD' : D'.IsAcyclic := hD.anti hlt.le
  have hndesc : u ∉ D'.descendantSet {v} := by
    rintro ⟨w, hw, hvw⟩
    have hweq : w = v := Set.mem_singleton_iff.mp hw
    have hvwD : ReflTransGen D.Adj v u :=
      ReflTransGen.mono (fun _ _ h ↦ hlt.le h) v u (hweq ▸ hvw)
    exact hD.not_transGen_self u (TransGen.head' huv hvwD)
  have hu_mem : u ∈ (Set.univ \ D'.descendantSet {v}) \ D'.inNeighborSet v :=
    ⟨⟨Set.mem_univ u, hndesc⟩, hnotuv⟩
  have hsepD' : D'.IsDSeparated {u} {v} (D'.inNeighborSet v) :=
    ((hD'.isDSeparated_singleton_nonDescendant v).mono_right
      (Set.singleton_subset_iff.mpr hu_mem)).symm
  have hsepD : D.IsDSeparated {u} {v} (D'.inNeighborSet v) := hF.2 _ _ _ (hI' _ _ _ hsepD')
  exact not_isDSeparated_singleton_of_adj huv hnotuv (hD'.isLoopless.not_adj_self v) hsepD
/-- A digraph `D` admitting a strictly edge-increasing natural-number ranking `f : V → ℕ` is
acyclic. -/
theorem isAcyclic_of_rank {D : Digraph V} (f : V → ℕ)
    (hf : ∀ ⦃a b : V⦄, D.Adj a b → f a < f b) : D.IsAcyclic := by
  have hlt : ∀ ⦃u v : V⦄, TransGen D.Adj u v → f u < f v := by
    intro u v ht; induction ht with | single h => exact hf h | tail _ h ih => exact ih.trans (hf h)
  exact fun v hv ↦ Nat.lt_irrefl (f v) (hlt hv)
/-- Minimality does not imply faithfulness: there exists a 3-vertex acyclic digraph `D` on `Fin 3`
(`0 → 1`, `0 → 2`, `1 → 2`) and a symmetric conditional independence relation `ci` (adding the
path-cancellation marginal independence `{0} ⊥ {2} | ∅`) such that `SatisfiesMinimality D ci`
holds while `SatisfiesFaithfulness D ci` and `IsFaithfulTo D ci` fail. -/
theorem exists_satisfiesMinimality_and_not_isFaithfulTo :
    ∃ (D : Digraph (Fin 3)) (ci : CIRel (Fin 3)),
      D.IsAcyclic ∧ (∀ X Y Z, ci X Y Z ↔ ci Y X Z) ∧ SatisfiesMinimality D ci ∧
        ¬ SatisfiesFaithfulness D ci ∧ ¬ IsFaithfulTo D ci := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ u.val < v.val⟩
  let ci : CIRel (Fin 3) := fun X Y Z ↦
    D.IsDSeparated X Y Z ∨ (X = {0} ∧ Y = {2} ∧ Z = ∅) ∨ (X = {2} ∧ Y = {0} ∧ Z = ∅)
  have hD : D.IsAcyclic := isAcyclic_of_rank (fun i ↦ i.val) (fun _ _ h ↦ h)
  have hsymm : ∀ X Y Z, ci X Y Z ↔ ci Y X Z := fun X Y Z ↦ by
    constructor <;> rintro (h | h | h)
    · exact .inl h.symm
    · exact .inr (.inr ⟨h.2.1, h.1, h.2.2⟩)
    · exact .inr (.inl ⟨h.2.1, h.1, h.2.2⟩)
    · exact .inl h.symm
    · exact .inr (.inr ⟨h.2.1, h.1, h.2.2⟩)
    · exact .inr (.inl ⟨h.2.1, h.1, h.2.2⟩)
  have hnot_sep02 : ¬ D.IsDSeparated {0} {2} ∅ :=
    not_isDSeparated_singleton_of_adj (D := D) (by decide : (0 : Fin 3).val < (2 : Fin 3).val)
      (by simp) (by simp)
  have hmin : SatisfiesMinimality D ci := by
    refine ⟨fun _ _ _ h ↦ .inl h, fun D' hlt hI' ↦ ?_⟩
    have hsub : ∀ u v : Fin 3, D'.Adj u v → u.val < v.val := fun u v h ↦ hlt.le h
    have hex : ∃ u v : Fin 3, u.val < v.val ∧ ¬ D'.Adj u v := by
      by_contra hall; push Not at hall
      exact not_le_of_gt hlt (fun u v huv ↦ hall u v huv)
    obtain ⟨u, v, huv, hnot⟩ := hex
    have hcases : (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by
      fin_cases u <;> fin_cases v <;> simp_all
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hadj' : ∀ a b : Fin 3, D'.Adj a b → (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by
        intro a b hab
        have hltab := hsub a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      have hsep' : D'.IsDSeparated {0} {1} ∅ := by
        rintro ⟨x, hx, y, hy, w, hact⟩
        rw [Set.mem_singleton_iff] at hx hy; subst hx hy
        cases w with
        | consFwd h1 rest =>
          rcases hadj' _ _ h1 with ⟨_, rfl⟩ | ⟨h01, _⟩
          · cases rest with
            | consFwd h2 _ =>
              rcases hadj' _ _ h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
            | consBwd h2 _ =>
              rw [Digraph.SignedWalk.isActive_consFwd_consBwd] at hact
              rcases hact.2.1 with ⟨_, hz, _⟩; exact hz
          · exact absurd h01 (by decide)
        | consBwd h1 _ => rcases hadj' _ _ h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
      rcases hI' {0} {1} ∅ hsep' with hsepD | ⟨_, h12, _⟩ | ⟨h02, _, _⟩
      · exact not_isDSeparated_singleton_of_adj (D := D) (by decide) (by simp) (by simp) hsepD
      · have hmem : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := h12 ▸ rfl
        exact absurd (Set.mem_singleton_iff.mp hmem) (by decide)
      · have hmem : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := h02 ▸ rfl
        exact absurd (Set.mem_singleton_iff.mp hmem) (by decide)
    · have hadj' : ∀ a b : Fin 3, D'.Adj a b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by
        intro a b hab
        have hltab := hsub a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      have hno02 : ∀ (k : ℕ) (w : D'.SignedWalk 0 2), w.length ≤ k → ¬ w.IsActive {1} := by
        intro k; induction k with
        | zero =>
          intro w hlen
          cases w <;>
            simp [Digraph.SignedWalk.length_consFwd, Digraph.SignedWalk.length_consBwd] at hlen
        | succ k ih =>
          intro w hlen hact
          cases w with
          | consFwd h1 rest =>
            rcases hadj' _ _ h1 with ⟨_, rfl⟩ | ⟨h, _⟩
            · cases rest with
              | consFwd h2 rest2 =>
                rw [Digraph.SignedWalk.isActive_consFwd_consFwd] at hact
                exact hact.2.start_notMem (Set.mem_singleton (1 : Fin 3))
              | consBwd h2 rest2 =>
                rcases hadj' _ _ h2 with ⟨rfl, _⟩ | ⟨_, h⟩
                · rw [Digraph.SignedWalk.isActive_consFwd_consBwd] at hact
                  simp only [Digraph.SignedWalk.length_consFwd,
                    Digraph.SignedWalk.length_consBwd] at hlen
                  exact ih rest2 (by omega) hact.2.2
                · exact absurd h (by decide)
            · exact absurd h (by decide)
          | consBwd h1 _ =>
            rcases hadj' _ _ h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
      have hsep' : D'.IsDSeparated {0} {2} {1} := by
        rintro ⟨x, hx, y, hy, w, hact⟩
        rw [Set.mem_singleton_iff] at hx hy; subst hx hy
        exact hno02 w.length w le_rfl hact
      rcases hI' {0} {2} {1} hsep' with hsepD | ⟨_, _, h1e⟩ | ⟨_, _, h1e⟩
      · exact not_isDSeparated_singleton_of_adj (D := D) (by decide) (by simp) (by simp) hsepD
      · exact Set.singleton_ne_empty (1 : Fin 3) h1e
      · exact Set.singleton_ne_empty (1 : Fin 3) h1e
    · have hadj' : ∀ a b : Fin 3, D'.Adj a b → (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) := by
        intro a b hab
        have hltab := hsub a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      have hsep' : D'.IsDSeparated {1} {2} {0} := by
        rintro ⟨x, hx, y, hy, w, hact⟩
        rw [Set.mem_singleton_iff] at hx hy; subst hx hy
        cases w with
        | consFwd h1 _ => rcases hadj' _ _ h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        | consBwd h1 rest =>
          rcases hadj' _ _ h1 with ⟨rfl, _⟩ | ⟨_, h⟩
          · rw [Digraph.SignedWalk.isActive_consBwd] at hact
            exact hact.2.start_notMem (Set.mem_singleton (0 : Fin 3))
          · exact absurd h (by decide)
      rcases hI' {1} {2} {0} hsep' with hsepD | ⟨_, _, h0e⟩ | ⟨_, _, h0e⟩
      · exact not_isDSeparated_singleton_of_adj (D := D) (by decide) (by simp) (by simp) hsepD
      · exact Set.singleton_ne_empty (0 : Fin 3) h0e
      · exact Set.singleton_ne_empty (0 : Fin 3) h0e
  have hnotF : ¬ SatisfiesFaithfulness D ci :=
    fun hF ↦ hnot_sep02 (hF {0} {2} ∅ (.inr (.inl ⟨rfl, rfl, rfl⟩)))
  exact ⟨D, ci, hD, hsymm, hmin, hnotF, fun h ↦ hnotF h.2⟩
/-- Two digraphs `D₁` and `D₂` on `V` are Markov equivalent if the sets of conditional independence
relations faithful to them coincide. -/
def AreMarkovEquivalent (D₁ D₂ : Digraph V) : Prop :=
  ∀ ci : CIRel V, IsFaithfulTo D₁ ci ↔ IsFaithfulTo D₂ ci
/-- Definitional equation for `AreMarkovEquivalent`. -/
lemma areMarkovEquivalent_def (D₁ D₂ : Digraph V) :
    AreMarkovEquivalent D₁ D₂ =
      ∀ ci : CIRel V, IsFaithfulTo D₁ ci ↔ IsFaithfulTo D₂ ci := by rfl
/-- Two digraphs `D₁` and `D₂` are Markov equivalent if and only if they encode the exact same
$d$-separation statements across all vertex subsets `X, Y, Z : Set V`. -/
theorem areMarkovEquivalent_iff_isDSeparated {D₁ D₂ : Digraph V} :
    AreMarkovEquivalent D₁ D₂ ↔
      ∀ X Y Z : Set V, D₁.IsDSeparated X Y Z ↔ D₂.IsDSeparated X Y Z := by
  constructor
  · intro h X Y Z
    have h₂ : IsFaithfulTo D₂ D₁.IsDSeparated :=
      (h D₁.IsDSeparated).mp (isFaithfulTo_isDSeparated D₁)
    exact isFaithfulTo_iff_forall.mp h₂ X Y Z
  · intro h ci; simp only [isFaithfulTo_iff_forall, h]
/-- `AreMarkovEquivalent` is an equivalence relation on `Digraph V`. -/
theorem equivalence_areMarkovEquivalent : Equivalence (AreMarkovEquivalent (V := V)) where
  refl _ _ := Iff.rfl
  symm h ci := (h ci).symm
  trans h₁ h₂ ci := (h₁ ci).trans (h₂ ci)
end PreliminariesDAG

/-! ### Problems of DAG Representation with Unobserved Confounders -/

section LatentConfounderDAGProblem
/-- The 5-vertex latent-confounder DAG on `Fin 5` (`{U = 0, A₁ = 1, Y₁ = 2, A₂ = 3, Y₂ = 4}`) with
directed edges `U → Y₁` (`0 → 2`), `U → Y₂` (`0 → 4`), `A₁ → Y₁` (`1 → 2`), and `A₂ → Y₂`
(`3 → 4`). -/
def spirtesLatentDAG : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4)
/-- Definitional equation for `spirtesLatentDAG`. -/
lemma spirtesLatentDAG_def :
    spirtesLatentDAG =
      ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4)⟩ := by
  rfl
/-- Adjacency characterization for `spirtesLatentDAG`. -/
@[simp, grind =] theorem spirtesLatentDAG_adj (u v : Fin 5) :
    spirtesLatentDAG.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4) := .rfl
/-- `spirtesLatentDAG` is acyclic. -/
theorem isAcyclic_spirtesLatentDAG : spirtesLatentDAG.IsAcyclic :=
  isAcyclic_of_rank (fun i ↦ i.val)
    (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
/-- In `spirtesLatentDAG`, `Y₁` (`2`) and `Y₂` (`4`) are not $d$-separated given `∅` because of the
latent confounder fork `Y₁ ← U → Y₂` (`2 ← 0 → 4`). -/
theorem not_isDSeparated_spirtesLatentDAG_Y1_Y2_empty :
    ¬ spirtesLatentDAG.IsDSeparated {2} {4} ∅ := by
  intro hsep
  have h02 : spirtesLatentDAG.Adj 0 2 := .inl ⟨rfl, rfl⟩
  have h04 : spirtesLatentDAG.Adj 0 4 := .inr (.inl ⟨rfl, rfl⟩)
  exact hsep ⟨2, rfl, 4, rfl, .consBwd h02 (.consFwd h04 .nil), by simp, by simp, by simp⟩
/-- In `spirtesLatentDAG`, `A₁` (`1`) and `Y₁` (`2`) are not $d$-separated given `∅`. -/
theorem not_isDSeparated_spirtesLatentDAG_A1_Y1_empty :
    ¬ spirtesLatentDAG.IsDSeparated {1} {2} ∅ :=
  not_isDSeparated_singleton_of_adj (.inr (.inr (.inl ⟨rfl, rfl⟩))) (by simp) (by simp)
/-- In `spirtesLatentDAG`, `A₂` (`3`) and `Y₂` (`4`) are not $d$-separated given `∅`. -/
theorem not_isDSeparated_spirtesLatentDAG_A2_Y2_empty :
    ¬ spirtesLatentDAG.IsDSeparated {3} {4} ∅ :=
  not_isDSeparated_singleton_of_adj (.inr (.inr (.inr ⟨rfl, rfl⟩))) (by simp) (by simp)
/-- In `spirtesLatentDAG`, `A₁` (`1`) is $d$-separated from `{A₂, Y₂}` (`{3, 4}`) given `∅`, since
every walk leaving `A₁` enters the unconditioned collider `Y₁` (`2`). -/
theorem isDSeparated_spirtesLatentDAG_A1_A2Y2_empty :
    spirtesLatentDAG.IsDSeparated {1} {3, 4} ∅ := by
  rintro ⟨x, hx, y, hy, w, hw⟩; rw [Set.mem_singleton_iff] at hx; subst hx
  cases w with
  | nil => simp at hy
  | consFwd h₁ rest =>
    rcases h₁ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · cases rest with
      | nil => simp at hy
      | consFwd h₂ _ =>
        rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      | consBwd _ _ => have hm := hw.2.1; rw [Digraph.ancestorSet_empty] at hm; exact hm
    · exact absurd h (by decide)
  | consBwd h₁ _ =>
    rcases h₁ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
/-- In `spirtesLatentDAG`, `A₁` (`1`) and `A₂` (`3`) are $d$-separated given `∅`. -/
theorem isDSeparated_spirtesLatentDAG_A1_A2_empty :
    spirtesLatentDAG.IsDSeparated {1} {3} ∅ :=
  isDSeparated_spirtesLatentDAG_A1_A2Y2_empty.mono_right (by simp)
/-- In `spirtesLatentDAG`, `A₁` (`1`) and `Y₂` (`4`) are $d$-separated given `∅`. -/
theorem isDSeparated_spirtesLatentDAG_A1_Y2_empty :
    spirtesLatentDAG.IsDSeparated {1} {4} ∅ :=
  isDSeparated_spirtesLatentDAG_A1_A2Y2_empty.mono_right (by simp)
/-- In `spirtesLatentDAG`, `A₂` (`3`) is $d$-separated from `{A₁, Y₁}` (`{1, 2}`) given `∅`, since
every walk leaving `A₂` enters the unconditioned collider `Y₂` (`4`). -/
theorem isDSeparated_spirtesLatentDAG_A2_A1Y1_empty :
    spirtesLatentDAG.IsDSeparated {3} {1, 2} ∅ := by
  rintro ⟨x, hx, y, hy, w, hw⟩; rw [Set.mem_singleton_iff] at hx; subst hx
  cases w with
  | nil => simp at hy
  | consFwd h₁ rest =>
    rcases h₁ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · cases rest with
      | nil => simp at hy
      | consFwd h₂ _ =>
        rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      | consBwd _ _ => have hm := hw.2.1; rw [Digraph.ancestorSet_empty] at hm; exact hm
  | consBwd h₁ _ =>
    rcases h₁ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
/-- In `spirtesLatentDAG`, `Y₁` (`2`) and `A₂` (`3`) are $d$-separated given `∅`. -/
theorem isDSeparated_spirtesLatentDAG_Y1_A2_empty :
    spirtesLatentDAG.IsDSeparated {2} {3} ∅ :=
  (isDSeparated_spirtesLatentDAG_A2_A1Y1_empty.mono_right (by simp)).symm
/-- The incomplete observable-only DAG on `Fin 4` (`{A₁ = 0, Y₁ = 1, A₂ = 2, Y₂ = 3}`) obtained by
dropping `U`, keeping only `A₁ → Y₁` (`0 → 1`) and `A₂ → Y₂` (`2 → 3`). -/
def spirtesIncompleteObsDAG : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3)
/-- Definitional equation for `spirtesIncompleteObsDAG`. -/
lemma spirtesIncompleteObsDAG_def :
    spirtesIncompleteObsDAG = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3)⟩ := by rfl
/-- Adjacency characterization for `spirtesIncompleteObsDAG`. -/
@[simp, grind =] theorem spirtesIncompleteObsDAG_adj (u v : Fin 4) :
    spirtesIncompleteObsDAG.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) := .rfl
/-- `spirtesIncompleteObsDAG` is acyclic. -/
theorem isAcyclic_spirtesIncompleteObsDAG : spirtesIncompleteObsDAG.IsAcyclic :=
  isAcyclic_of_rank (fun i ↦ i.val) (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
private lemma not_mem_two_three_of_walk_zero_one {D : Digraph (Fin 4)}
    (hno : ∀ u ∈ ({0, 1} : Set (Fin 4)), ∀ v ∉ ({0, 1} : Set (Fin 4)),
      ¬ D.Adj u v ∧ ¬ D.Adj v u) :
    ∀ {u v : Fin 4}, Digraph.SignedWalk D u v →
      u ∈ ({0, 1} : Set (Fin 4)) → v ∈ ({0, 1} : Set (Fin 4))
  | _, _, .nil, hu => hu
  | _, _, @Digraph.SignedWalk.consFwd _ _ _ m _ h rest, hu =>
      not_mem_two_three_of_walk_zero_one hno rest (by_contra fun hm ↦ (hno _ hu m hm).1 h)
  | _, _, @Digraph.SignedWalk.consBwd _ _ _ m _ h rest, hu =>
      not_mem_two_three_of_walk_zero_one hno rest (by_contra fun hm ↦ (hno _ hu m hm).2 h)
/-- The incomplete observable DAG `spirtesIncompleteObsDAG` falsely imposes the extra conditional
independence statement $Y_1 \perp Y_2 \mid \emptyset$ (`{1}` and `{3}` are $d$-separated given
`∅`), which fails in `spirtesLatentDAG`. -/
theorem isDSeparated_spirtesIncompleteObsDAG_Y1_Y2_empty :
    spirtesIncompleteObsDAG.IsDSeparated {1} {3} ∅ := by
  rintro ⟨x, hx, y, hy, w, _⟩; rw [Set.mem_singleton_iff] at hx hy; subst hx hy
  have hmem : (3 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) :=
    not_mem_two_three_of_walk_zero_one
      (by rintro u (rfl | rfl) v hv <;>
          refine ⟨fun h ↦ hv ?_, fun h ↦ hv ?_⟩ <;>
          rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp_all)
      w (.inr rfl)
  simp at hmem
/-- The augmented observable-only DAG on `Fin 4` (`{A₁ = 0, Y₁ = 1, A₂ = 2, Y₂ = 3}`) with edges
`A₁ → Y₁` (`0 → 1`), `A₂ → Y₂` (`2 → 3`), `Y₁ → Y₂` (`1 → 3`), and `A₁ → Y₂` (`0 → 3`). -/
def spirtesAugmentedObsDAG : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 3)
/-- Definitional equation for `spirtesAugmentedObsDAG`. -/
lemma spirtesAugmentedObsDAG_def :
    spirtesAugmentedObsDAG =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 3)⟩ := by
  rfl
/-- Adjacency characterization for `spirtesAugmentedObsDAG`. -/
@[simp, grind =] theorem spirtesAugmentedObsDAG_adj (u v : Fin 4) :
    spirtesAugmentedObsDAG.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 3) := .rfl
/-- `spirtesAugmentedObsDAG` is acyclic. -/
theorem isAcyclic_spirtesAugmentedObsDAG : spirtesAugmentedObsDAG.IsAcyclic :=
  isAcyclic_of_rank (fun i ↦ i.val)
    (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
/-- The augmented observable DAG `spirtesAugmentedObsDAG` violates the conditional independence
statement $A_1 \perp Y_2 \mid \emptyset$ (`{0}` and `{3}` are not $d$-separated given `∅`), which
holds in `spirtesLatentDAG`. -/
theorem not_isDSeparated_spirtesAugmentedObsDAG_A1_Y2_empty :
    ¬ spirtesAugmentedObsDAG.IsDSeparated {0} {3} ∅ :=
  not_isDSeparated_singleton_of_adj (.inr (.inr (.inr ⟨rfl, rfl⟩))) (by simp) (by simp)
private lemma stay_at_singleton_of_isolated {D : Digraph (Fin 4)} {a : Fin 4}
    (hiso : ∀ b : Fin 4, b ≠ a → ¬ D.Adj a b ∧ ¬ D.Adj b a) :
    ∀ {u v : Fin 4}, Digraph.SignedWalk D u v → u = a → v = a
  | _, _, .nil, rfl => rfl
  | _, _, @Digraph.SignedWalk.consFwd _ _ _ m _ h rest, rfl =>
      stay_at_singleton_of_isolated hiso rest (by_contra fun hm ↦ (hiso m hm).1 h)
  | _, _, @Digraph.SignedWalk.consBwd _ _ _ m _ h rest, rfl =>
      stay_at_singleton_of_isolated hiso rest (by_contra fun hm ↦ (hiso m hm).2 h)
/-- **Observable DAG impossibility theorem**: no digraph `D` on the 4 observable vertices
`{A₁ = 0, Y₁ = 1, A₂ = 2, Y₂ = 3}` has the same pairwise marginal ($Z = \emptyset$) $d$-separation
relations as `spirtesLatentDAG` on `{A₁ = 1, Y₁ = 2, A₂ = 3, Y₂ = 4}`. -/
theorem no_observable_digraph_matches_spirtesLatentDAG (D : Digraph (Fin 4)) :
    ¬ ∀ i j : Fin 4,
      D.IsDSeparated {i} {j} ∅ ↔ spirtesLatentDAG.IsDSeparated {i.succ} {j.succ} ∅ := by
  intro hmatch
  have hsep02 : D.IsDSeparated {0} {2} ∅ :=
    (hmatch 0 2).mpr isDSeparated_spirtesLatentDAG_A1_A2_empty
  have hsep03 : D.IsDSeparated {0} {3} ∅ :=
    (hmatch 0 3).mpr isDSeparated_spirtesLatentDAG_A1_Y2_empty
  have hsep12 : D.IsDSeparated {1} {2} ∅ :=
    (hmatch 1 2).mpr isDSeparated_spirtesLatentDAG_Y1_A2_empty
  have hnot01 : ¬ D.IsDSeparated {0} {1} ∅ :=
    fun h ↦ not_isDSeparated_spirtesLatentDAG_A1_Y1_empty ((hmatch 0 1).mp h)
  have hnot13 : ¬ D.IsDSeparated {1} {3} ∅ :=
    fun h ↦ not_isDSeparated_spirtesLatentDAG_Y1_Y2_empty ((hmatch 1 3).mp h)
  have hnot23 : ¬ D.IsDSeparated {2} {3} ∅ :=
    fun h ↦ not_isDSeparated_spirtesLatentDAG_A2_Y2_empty ((hmatch 2 3).mp h)
  have hno_edge : ∀ u v : Fin 4, D.IsDSeparated {u} {v} ∅ → ¬ D.Adj u v ∧ ¬ D.Adj v u :=
    fun u v hsep ↦
      ⟨fun huv ↦ not_isDSeparated_singleton_of_adj huv (by simp) (by simp) hsep,
        fun hvu ↦ not_isDSeparated_singleton_of_adj hvu (by simp) (by simp) hsep.symm⟩
  have ⟨hno02, hno20⟩ := hno_edge 0 2 hsep02
  have ⟨hno03, hno30⟩ := hno_edge 0 3 hsep03
  have ⟨hno12, hno21⟩ := hno_edge 1 2 hsep12
  have hadj01 : D.Adj 0 1 ∨ D.Adj 1 0 := by
    by_contra! h; refine hnot01 ?_; rintro ⟨x, hx, y, hy, w, _⟩
    rw [Set.mem_singleton_iff] at hx hy; subst hx hy
    have heq : (1 : Fin 4) = 0 :=
      stay_at_singleton_of_isolated
        (by intro b hb; fin_cases b
            exacts [(hb rfl).elim, h, ⟨hno02, hno20⟩, ⟨hno03, hno30⟩])
        w rfl
    exact absurd heq (by decide)
  have hadj23 : D.Adj 2 3 ∨ D.Adj 3 2 := by
    by_contra! h; refine hnot23 ?_; rintro ⟨x, hx, y, hy, w, _⟩
    rw [Set.mem_singleton_iff] at hx hy; subst hx hy
    have heq : (3 : Fin 4) = 2 :=
      stay_at_singleton_of_isolated
        (by intro b hb; fin_cases b
            exacts [⟨hno20, hno02⟩, ⟨hno21, hno12⟩, (hb rfl).elim, h])
        w rfl
    exact absurd heq (by decide)
  have hno13 : ¬ D.Adj 1 3 := by
    intro h13; rcases hadj01 with h01 | h10
    · exact hsep03 ⟨0, rfl, 3, rfl, .consFwd h01 (.consFwd h13 .nil), by simp, by simp, by simp⟩
    · exact hsep03 ⟨0, rfl, 3, rfl, .consBwd h10 (.consFwd h13 .nil), by simp, by simp, by simp⟩
  have hno31 : ¬ D.Adj 3 1 := by
    intro h31; rcases hadj23 with h23 | h32
    · exact hsep12.symm ⟨2, rfl, 1, rfl, .consFwd h23 (.consFwd h31 .nil),
        by simp, by simp, by simp⟩
    · exact hsep12.symm ⟨2, rfl, 1, rfl, .consBwd h32 (.consFwd h31 .nil),
        by simp, by simp, by simp⟩
  refine hnot13 ?_; rintro ⟨x, hx, y, hy, w, _⟩
  rw [Set.mem_singleton_iff] at hx hy; subst hx hy
  have hmem : (3 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) :=
    not_mem_two_three_of_walk_zero_one
      (by rintro u (rfl | rfl) v hv
          · fin_cases v
            exacts [(hv (.inl rfl)).elim, (hv (.inr rfl)).elim, ⟨hno02, hno20⟩, ⟨hno03, hno30⟩]
          · fin_cases v
            exacts [(hv (.inl rfl)).elim, (hv (.inr rfl)).elim, ⟨hno12, hno21⟩, ⟨hno13, hno31⟩])
      w (.inr rfl)
  simp at hmem
end LatentConfounderDAGProblem

/-! ### Ancestral Mixed Graphs, Inducing Paths, MAGs, and Equivalence Relations -/

section AncestralGraphs
variable {V : Type*}

/-- **Spirtes–Glymour–Scheines inducing-path non-separation**: if `A` and `B` are connected by an
inducing path relative to `O : Set V` in `G : DirectedMixedGraph V`, then no conditioning subset
`S ⊆ O \ {A, B}` can $m$-separate `{A}` and `{B}` in `G`. -/
theorem sgs_thm6_1_not_isMSeparated_of_hasInducingPath
    {G : DirectedMixedGraph V} {O S : Set V} {A B : V}
    (hp : G.HasInducingPath O A B) (hSO : S ⊆ O \ {A, B}) : ¬ G.IsMSeparated {A} {B} S :=
  hp.not_isMSeparated_of_subset_diff hSO
/-- Every directed acyclic graph `D` embedded as a purely directed mixed graph is a maximal
ancestral graph (MAG). -/
theorem isMAG_pureDirected_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic) :
    (DirectedMixedGraph.pureDirected D).IsMAG :=
  DirectedMixedGraph.isMAG_pureDirected_iff.mpr hD
/-- **Maximal ancestral graph inducing-path invariance**: every maximal ancestral graph `G`
(without undirected edges) equals its own inducing path graph over observable set `O = Set.univ`.
-/
theorem isMAG_inducingPathGraph_univ_eq {G : DirectedMixedGraph V} (hG : G.IsMAG) :
    G.inducingPathGraph Set.univ = G :=
  hG.inducingPathGraph_univ_eq
/-- The 4-vertex non-ancestral mixed graph example on `Fin 4` (`{A = 0, B = 1, C = 2, D = 3}`) with
directed path `C → D → B → A` (`2 → 3 → 1 → 0`) and bidirected edge `A ↔ C` (`0 ↔ 2`). -/
def nonAncestralExampleADMG : DirectedMixedGraph (Fin 4) where
  directed := ⟨fun u v ↦ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 0)⟩
  bidirected :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
      symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ }
/-- Directed adjacency characterization for `nonAncestralExampleADMG`. -/
@[simp, grind =] theorem nonAncestralExampleADMG_directed_adj (u v : Fin 4) :
    nonAncestralExampleADMG.directed.Adj u v ↔
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := .rfl
/-- Bidirected adjacency characterization for `nonAncestralExampleADMG`. -/
@[simp, grind =] theorem nonAncestralExampleADMG_bidirected_adj (u v : Fin 4) :
    nonAncestralExampleADMG.bidirected.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := .rfl
/-- Definitional equation for `nonAncestralExampleADMG`. -/
lemma nonAncestralExampleADMG_def :
    nonAncestralExampleADMG =
      { directed := ⟨fun u v ↦ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 0)⟩
        bidirected :=
          { Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
            symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
            loopless := ⟨fun _ h ↦ by
              rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ } } := by rfl
/-- The directed part of `nonAncestralExampleADMG` (`C → D → B → A`) is acyclic. -/
theorem isAcyclic_dir_nonAncestralExampleADMG : nonAncestralExampleADMG.directed.IsAcyclic :=
  isAcyclic_of_rank (fun | 2 => 0 | 3 => 1 | 1 => 2 | 0 => 3)
    (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
/-- `nonAncestralExampleADMG` contains an almost-directed cycle (`C → D → B → A` with `C ↔ A`). -/
theorem hasAlmostDirectedCycle_nonAncestralExampleADMG :
    nonAncestralExampleADMG.HasAlmostDirectedCycle := by
  rw [DirectedMixedGraph.hasAlmostDirectedCycle_iff]
  refine ⟨2, 0, .inr ⟨rfl, rfl⟩, ?_⟩
  rw [DirectedMixedGraph.mem_strictAncestors_iff]
  have h23 : nonAncestralExampleADMG.directed.Adj 2 3 := .inl ⟨rfl, rfl⟩
  have h31 : nonAncestralExampleADMG.directed.Adj 3 1 := .inr (.inl ⟨rfl, rfl⟩)
  have h10 : nonAncestralExampleADMG.directed.Adj 1 0 := .inr (.inr ⟨rfl, rfl⟩)
  exact ((TransGen.single h23).tail h31).tail h10
/-- `nonAncestralExampleADMG` is not an ancestral graph. -/
theorem not_isAncestral_nonAncestralExampleADMG : ¬ nonAncestralExampleADMG.IsAncestral :=
  fun h ↦ h.not_hasAlmostDirectedCycle hasAlmostDirectedCycle_nonAncestralExampleADMG

/-- A general mixed graph on vertex type `V` supporting directed edges (`→`), bidirected edges
(`↔`), and undirected edges (`—`), extending `DirectedMixedGraph V` to capture the
undirected-endpoint ancestral condition. -/
@[ext]
structure MixedGraph (V : Type*) where
  /-- The directed edge relation `u → v`. -/
  dir : Digraph V
  /-- The bidirected edge graph `u ↔ v`. -/
  bidir : SimpleGraph V
  /-- The undirected edge graph `u — v`. -/
  undir : SimpleGraph V
/-- Embed a directed mixed graph `G : DirectedMixedGraph V` (without undirected edges) into
`MixedGraph V`. -/
def MixedGraph.ofDirectedMixedGraph (G : DirectedMixedGraph V) : MixedGraph V where
  dir := G.directed
  bidir := G.bidirected
  undir := ⊥
/-- Definitional equation for `MixedGraph.ofDirectedMixedGraph`. -/
lemma MixedGraph.ofDirectedMixedGraph_def (G : DirectedMixedGraph V) :
    MixedGraph.ofDirectedMixedGraph G =
      { dir := G.directed, bidir := G.bidirected, undir := ⊥ } := by rfl
/-- The directed component of `MixedGraph.ofDirectedMixedGraph G` is `G.directed`. -/
@[simp, grind =] theorem MixedGraph.ofDirectedMixedGraph_dir (G : DirectedMixedGraph V) :
    (MixedGraph.ofDirectedMixedGraph G).dir = G.directed := by rfl
/-- The bidirected component of `MixedGraph.ofDirectedMixedGraph G` is `G.bidirected`. -/
@[simp, grind =] theorem MixedGraph.ofDirectedMixedGraph_bidir (G : DirectedMixedGraph V) :
    (MixedGraph.ofDirectedMixedGraph G).bidir = G.bidirected := by rfl
/-- `MixedGraph.ofDirectedMixedGraph G` has no undirected edges. -/
@[simp, grind =] theorem MixedGraph.ofDirectedMixedGraph_undir (G : DirectedMixedGraph V) :
    (MixedGraph.ofDirectedMixedGraph G).undir = ⊥ := by rfl
/-- A mixed graph `G` has an almost-directed cycle if some bidirected-adjacent pair `u ↔ v` is
also connected by a positive-length directed path `u →⁺ v`. -/
def MixedGraph.HasAlmostDirectedCycle (G : MixedGraph V) : Prop :=
  ∃ u v : V, G.bidir.Adj u v ∧ TransGen G.dir.Adj u v
/-- Definitional equation for `MixedGraph.HasAlmostDirectedCycle`. -/
lemma MixedGraph.hasAlmostDirectedCycle_def (G : MixedGraph V) :
    G.HasAlmostDirectedCycle = ∃ u v : V, G.bidir.Adj u v ∧ TransGen G.dir.Adj u v := by rfl
/-- Characterization of `MixedGraph.HasAlmostDirectedCycle`. -/
@[grind =] theorem MixedGraph.hasAlmostDirectedCycle_iff {G : MixedGraph V} :
    G.HasAlmostDirectedCycle ↔ ∃ u v : V, G.bidir.Adj u v ∧ TransGen G.dir.Adj u v := .rfl
/-- A mixed graph `G` violates the undirected-endpoint ancestral condition if some vertex `u`
incident to an undirected edge `u — w` also receives an incoming arrowhead (`v → u` or `v ↔ u`).
-/
def MixedGraph.HasUndirectedArrowheadViolation (G : MixedGraph V) : Prop :=
  ∃ u v w : V, G.undir.Adj u w ∧ (G.dir.Adj v u ∨ G.bidir.Adj v u)
/-- Definitional equation for `MixedGraph.HasUndirectedArrowheadViolation`. -/
lemma MixedGraph.hasUndirectedArrowheadViolation_def (G : MixedGraph V) :
    G.HasUndirectedArrowheadViolation =
      ∃ u v w : V, G.undir.Adj u w ∧ (G.dir.Adj v u ∨ G.bidir.Adj v u) := by rfl
/-- Characterization of `MixedGraph.HasUndirectedArrowheadViolation`. -/
@[grind =] theorem MixedGraph.hasUndirectedArrowheadViolation_iff {G : MixedGraph V} :
    G.HasUndirectedArrowheadViolation ↔
      ∃ u v w : V, G.undir.Adj u w ∧ (G.dir.Adj v u ∨ G.bidir.Adj v u) := .rfl
/-- A general mixed graph `G` is ancestral if its directed part is acyclic, it has no
almost-directed cycle, and no endpoint of an undirected edge receives an incoming arrowhead. -/
def MixedGraph.IsAncestral (G : MixedGraph V) : Prop :=
  G.dir.IsAcyclic ∧ ¬ G.HasAlmostDirectedCycle ∧ ¬ G.HasUndirectedArrowheadViolation
/-- Definitional equation for `MixedGraph.IsAncestral`. -/
lemma MixedGraph.isAncestral_def (G : MixedGraph V) :
    G.IsAncestral =
      (G.dir.IsAcyclic ∧ ¬ G.HasAlmostDirectedCycle ∧ ¬ G.HasUndirectedArrowheadViolation) := by
  rfl
/-- Characterization of `MixedGraph.IsAncestral`. -/
@[grind =] theorem MixedGraph.isAncestral_iff {G : MixedGraph V} :
    G.IsAncestral ↔
      G.dir.IsAcyclic ∧ ¬ G.HasAlmostDirectedCycle ∧ ¬ G.HasUndirectedArrowheadViolation := .rfl
/-- For a `DirectedMixedGraph` embedded via `MixedGraph.ofDirectedMixedGraph`,
`MixedGraph.IsAncestral` coincides with `Statistics.DirectedMixedGraph.IsAncestral`. -/
theorem MixedGraph.isAncestral_ofDirectedMixedGraph_iff (G : DirectedMixedGraph V) :
    (MixedGraph.ofDirectedMixedGraph G).IsAncestral ↔ G.IsAncestral := by
  rw [MixedGraph.isAncestral_iff, DirectedMixedGraph.isAncestral_iff,
    DirectedMixedGraph.isADMG_iff, MixedGraph.hasAlmostDirectedCycle_iff,
    DirectedMixedGraph.hasAlmostDirectedCycle_iff, MixedGraph.hasUndirectedArrowheadViolation_iff]
  simp
/-- The 4-vertex non-ancestral mixed graph example with an undirected edge on `Fin 4`
(`{A = 0, B = 1, C = 2, D = 3}`), having bidirected edge `A ↔ C` (`0 ↔ 2`), directed edges
`A → B` (`0 → 1`) and `C → D` (`2 → 3`), and undirected edge `B — D` (`1 — 3`). -/
def nonAncestralRightExampleGraph : MixedGraph (Fin 4) where
  dir := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3)⟩
  bidir :=
    { Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
      symm := ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ }
  undir :=
    { Adj u v := (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
      symm := ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ }
/-- Directed adjacency characterization for `nonAncestralRightExampleGraph`. -/
@[simp, grind =] theorem nonAncestralRightExampleGraph_dir_adj (u v : Fin 4) :
    nonAncestralRightExampleGraph.dir.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) := .rfl
/-- Bidirected adjacency characterization for `nonAncestralRightExampleGraph`. -/
@[simp, grind =] theorem nonAncestralRightExampleGraph_bidir_adj (u v : Fin 4) :
    nonAncestralRightExampleGraph.bidir.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := .rfl
/-- Undirected adjacency characterization for `nonAncestralRightExampleGraph`. -/
@[simp, grind =] theorem nonAncestralRightExampleGraph_undir_adj (u v : Fin 4) :
    nonAncestralRightExampleGraph.undir.Adj u v ↔ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := .rfl
/-- Definitional equation for `nonAncestralRightExampleGraph`. -/
lemma nonAncestralRightExampleGraph_def :
    nonAncestralRightExampleGraph =
      { dir := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3)⟩
        bidir :=
          { Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
            symm := ⟨by
              rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]⟩
            loopless := ⟨fun _ h ↦ by
              rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ }
        undir :=
          { Adj u v := (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
            symm := ⟨by
              rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]⟩
            loopless := ⟨fun _ h ↦ by
              rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ } } := by rfl
/-- The directed part of `nonAncestralRightExampleGraph` (`A → B`, `C → D`) is acyclic. -/
theorem isAcyclic_dir_nonAncestralRightExampleGraph :
    nonAncestralRightExampleGraph.dir.IsAcyclic :=
  isAcyclic_of_rank (fun i ↦ i.val) (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
/-- `nonAncestralRightExampleGraph` has no almost-directed cycle. -/
theorem not_hasAlmostDirectedCycle_nonAncestralRightExampleGraph :
    ¬ nonAncestralRightExampleGraph.HasAlmostDirectedCycle := by
  rintro ⟨u, v, hbidir, htr⟩
  have hstep : ∀ {a b : Fin 4}, TransGen nonAncestralRightExampleGraph.dir.Adj a b →
      (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) := by
    intro a b hab; induction hab with
    | single h => exact h
    | tail _ h ih =>
      rcases ih with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases h with ⟨h₀, _⟩ | ⟨h₀, _⟩ <;> exact absurd h₀ (by decide)
  rcases hbidir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hstep htr with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact absurd h₂ (by decide)
/-- `nonAncestralRightExampleGraph` violates the undirected-endpoint ancestral condition at `B`
(`1`), which has undirected edge `B — D` (`1 — 3`) and incoming arrowhead `A → B` (`0 → 1`). -/
theorem hasUndirectedArrowheadViolation_nonAncestralRightExampleGraph :
    nonAncestralRightExampleGraph.HasUndirectedArrowheadViolation :=
  ⟨1, 0, 3, .inl ⟨rfl, rfl⟩, .inl (.inl ⟨rfl, rfl⟩)⟩
/-- `nonAncestralRightExampleGraph` is not an ancestral mixed graph. -/
theorem not_isAncestral_nonAncestralRightExampleGraph :
    ¬ nonAncestralRightExampleGraph.IsAncestral :=
  fun h ↦ h.2.2 hasUndirectedArrowheadViolation_nonAncestralRightExampleGraph

/-- The Spirtes–Glymour–Scheines endpoint-oriented inducing path graph of a directed mixed graph
`G` relative to observable vertices `O : Set V`:
- a directed edge `u → v` (`u, v ∈ O`, `u ≠ v`) exists iff there is an inducing walk
  `p : G.Walk u v` relative to `O` out of `u` and into `v`
  (`p.hasInitHead = false ∧ p.hasTermHead = true`);
- a bidirected edge `u ↔ v` (`u, v ∈ O`, `u ≠ v`) exists iff there is an inducing walk
  `p : G.Walk u v` relative to `O` into both `u` and `v`
  (`p.hasInitHead = true ∧ p.hasTermHead = true`). -/
def sgsInducingPathGraph (G : DirectedMixedGraph V) (O : Set V) : DirectedMixedGraph V where
  directed :=
    { Adj u v := u ∈ O ∧ v ∈ O ∧ u ≠ v ∧
        ∃ p : G.Walk u v, p.IsInducing O ∧ p.hasInitHead = false ∧ p.hasTermHead = true }
  bidirected :=
    { Adj u v := u ∈ O ∧ v ∈ O ∧ u ≠ v ∧
        ∃ p : G.Walk u v, p.IsInducing O ∧ p.hasInitHead = true ∧ p.hasTermHead = true
      symm := ⟨fun _ _ ⟨hu, hv, hne, p, hp, hI, hT⟩ ↦
        ⟨hv, hu, hne.symm, p.reverse, hp.reverse, by simpa using hT, by simpa using hI⟩⟩
      loopless := ⟨fun _ ⟨_, _, hne, _⟩ ↦ hne rfl⟩ }
/-- Directed adjacency characterization in `sgsInducingPathGraph G O`. -/
@[simp, grind =] theorem sgsInducingPathGraph_directed_adj (G : DirectedMixedGraph V) (O : Set V)
    (u v : V) :
    (sgsInducingPathGraph G O).directed.Adj u v ↔
      u ∈ O ∧ v ∈ O ∧ u ≠ v ∧
        ∃ p : G.Walk u v, p.IsInducing O ∧ p.hasInitHead = false ∧ p.hasTermHead = true := .rfl
/-- Bidirected adjacency characterization in `sgsInducingPathGraph G O`. -/
@[simp, grind =] theorem sgsInducingPathGraph_bidirected_adj (G : DirectedMixedGraph V) (O : Set V)
    (u v : V) :
    (sgsInducingPathGraph G O).bidirected.Adj u v ↔
      u ∈ O ∧ v ∈ O ∧ u ≠ v ∧
        ∃ p : G.Walk u v, p.IsInducing O ∧ p.hasInitHead = true ∧ p.hasTermHead = true := .rfl
/-- The 6-vertex inducing-path example DAG on `Fin 6`
(`{A = 0, O₁ = 1, U₁ = 2, O₂ = 3, U₂ = 4, B = 5}`) with directed edges
`A → O₁` (`0 → 1`), `U₁ → O₁` (`2 → 1`), `U₁ → O₂` (`2 → 3`), `O₂ → O₁` (`3 → 1`),
`O₁ → B` (`1 → 5`), `U₂ → O₂` (`4 → 3`), `U₂ → B` (`4 → 5`), and `O₂ → B` (`3 → 5`). -/
def spirtesInducingPathDAG : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 1 ∧ v = 5) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 3 ∧ v = 5)
/-- Definitional equation for `spirtesInducingPathDAG`. -/
lemma spirtesInducingPathDAG_def :
    spirtesInducingPathDAG =
      ⟨fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
        (u = 1 ∧ v = 5) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 3 ∧ v = 5)⟩ := by rfl
/-- Adjacency characterization for `spirtesInducingPathDAG`. -/
@[simp, grind =] theorem spirtesInducingPathDAG_adj (u v : Fin 6) :
    spirtesInducingPathDAG.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 1 ∧ v = 5) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 3 ∧ v = 5) := .rfl
/-- The observable vertex subset `O = {A, O₁, O₂, B} = {0, 1, 3, 5}` in `spirtesInducingPathDAG`. -/
def spirtesInducingObsSet : Set (Fin 6) := {0, 1, 3, 5}
/-- Definitional equation for `spirtesInducingObsSet`. -/
lemma spirtesInducingObsSet_def : spirtesInducingObsSet = {0, 1, 3, 5} := by rfl
/-- `spirtesInducingPathDAG` is acyclic. -/
theorem isAcyclic_spirtesInducingPathDAG : spirtesInducingPathDAG.IsAcyclic :=
  isAcyclic_of_rank (fun | 0 => 0 | 2 => 1 | 4 => 2 | 3 => 3 | 1 => 4 | 5 => 5)
    (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
/-- The 5-step mixed walk `A → O₁ ← U₁ → O₂ ← U₂ → B` (`0 → 1 ← 2 → 3 ← 4 → 5`) in
`DirectedMixedGraph.pureDirected spirtesInducingPathDAG` is a valid inducing path between `A = 0`
and `B = 5` relative to `spirtesInducingObsSet = {0, 1, 3, 5}`. -/
theorem isInducing_spirtesInducingPathWalk :
    ∃ p : (DirectedMixedGraph.pureDirected spirtesInducingPathDAG).Walk 0 5,
      p.IsInducing spirtesInducingObsSet ∧
        p.hasInitHead = false ∧ p.hasTermHead = true := by
  let G := DirectedMixedGraph.pureDirected spirtesInducingPathDAG
  have h01 : G.directed.Adj 0 1 := by simp [G]
  have h21 : G.directed.Adj 2 1 := by simp [G]
  have h23 : G.directed.Adj 2 3 := by simp [G]
  have h15 : G.directed.Adj 1 5 := by simp [G]
  have h43 : G.directed.Adj 4 3 := by simp [G]
  have h45 : G.directed.Adj 4 5 := by simp [G]
  have h35 : G.directed.Adj 3 5 := by simp [G]
  let p : G.Walk 0 5 :=
    .cons (.fwd h01) (.cons (.bwd h21) (.cons (.fwd h23) (.cons (.bwd h43) (.single (.fwd h45)))))
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [DirectedMixedGraph.Walk.isInducing_iff]
    refine ⟨by simp [p], ?_, ?_⟩
    · intro v hv
      simp only [p, DirectedMixedGraph.Walk.nonColliders_cons_cons,
        DirectedMixedGraph.Walk.nonColliders_cons_nil, DirectedMixedGraph.Step.hasTermHead_fwd,
        DirectedMixedGraph.Step.hasTermHead_bwd, DirectedMixedGraph.Step.hasInitHead_fwd,
        DirectedMixedGraph.Step.hasInitHead_bwd, Bool.and_true, Bool.and_false,
        ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp [spirtesInducingObsSet]
    · intro v hv
      simp only [p, DirectedMixedGraph.Walk.colliders_cons_cons,
        DirectedMixedGraph.Walk.colliders_cons_nil, DirectedMixedGraph.Step.hasTermHead_fwd,
        DirectedMixedGraph.Step.hasTermHead_bwd, DirectedMixedGraph.Step.hasInitHead_fwd,
        DirectedMixedGraph.Step.hasInitHead_bwd, Bool.and_true, Bool.and_false,
        ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact .inr (DirectedMixedGraph.mem_ancestors_iff.mpr
          (.inl (DirectedMixedGraph.mem_strictAncestors_iff.mpr (.single h15))))
      · exact .inr (DirectedMixedGraph.mem_ancestors_iff.mpr
          (.inl (DirectedMixedGraph.mem_strictAncestors_iff.mpr (.single h35))))
  · simp [p]
  · simp [p]
/-- Consequently, `A = 0` and `B = 5` have a directed inducing edge `0 → 5` in both the
ancestral inducing path graph and the endpoint-oriented SGS inducing path graph of
`spirtesInducingPathDAG` relative to `spirtesInducingObsSet`, and cannot be $m$-separated by any
subset `S ⊆ spirtesInducingObsSet \ {0, 5}`. -/
theorem inducingPathGraph_and_not_isMSeparated_spirtesInducingPathDAG :
    ((DirectedMixedGraph.pureDirected spirtesInducingPathDAG).inducingPathGraph
        spirtesInducingObsSet).directed.Adj 0 5 ∧
      (sgsInducingPathGraph (DirectedMixedGraph.pureDirected spirtesInducingPathDAG)
        spirtesInducingObsSet).directed.Adj 0 5 ∧
      ∀ S : Set (Fin 6), S ⊆ spirtesInducingObsSet \ {0, 5} →
        ¬ (DirectedMixedGraph.pureDirected spirtesInducingPathDAG).IsMSeparated {0} {5} S := by
  let G := DirectedMixedGraph.pureDirected spirtesInducingPathDAG
  obtain ⟨p, hp, hI, hT⟩ := isInducing_spirtesInducingPathWalk
  have h01 : G.directed.Adj 0 1 := by simp [G]
  have h15 : G.directed.Adj 1 5 := by simp [G]
  have h0anc5 : (0 : Fin 6) ∈ G.ancestors 5 :=
    DirectedMixedGraph.mem_ancestors_iff.mpr
      (.inl (DirectedMixedGraph.mem_strictAncestors_iff.mpr ((TransGen.single h01).tail h15)))
  have h5notanc0 : (5 : Fin 6) ∉ G.ancestors 0 := by
    intro h50
    rcases DirectedMixedGraph.mem_ancestors_iff.mp h50 with htr | heq
    · have htr' : TransGen G.directed.Adj 0 5 := (TransGen.single h01).tail h15
      have hG : G.IsADMG :=
        DirectedMixedGraph.isADMG_pureDirected_iff.mpr isAcyclic_spirtesInducingPathDAG
      exact (DirectedMixedGraph.isADMG_iff.mp hG) 5
        ((DirectedMixedGraph.mem_strictAncestors_iff.mp htr).trans htr')
    · exact absurd heq (by decide)
  have hhas : G.HasInducingPath spirtesInducingObsSet 0 5 :=
    DirectedMixedGraph.hasInducingPath_iff.mpr ⟨p, hp⟩
  exact ⟨(DirectedMixedGraph.inducingPathGraph_directed_adj _ _ _ _).mpr
      ⟨by simp [spirtesInducingObsSet], by simp [spirtesInducingObsSet], by decide,
        hhas, h0anc5, h5notanc0⟩,
    ⟨by simp [spirtesInducingObsSet], by simp [spirtesInducingObsSet], by decide, p, hp, hI, hT⟩,
    fun S hSO ↦ sgs_thm6_1_not_isMSeparated_of_hasInducingPath hhas hSO⟩
/-- The 4-vertex latent-confounder DAG on `Fin 4` (`{A = 0, B = 1, C = 2, U = 3}`) with directed
edges `U → A` (`3 → 0`), `U → B` (`3 → 1`), `A → C` (`0 → 2`), and `C → B` (`2 → 1`). -/
def almostCycleLatentDAG : Digraph (Fin 4) where
  Adj u v := (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
/-- Definitional equation for `almostCycleLatentDAG`. -/
lemma almostCycleLatentDAG_def :
    almostCycleLatentDAG =
      ⟨fun u v ↦ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩ := by
  rfl
/-- Adjacency characterization for `almostCycleLatentDAG`. -/
@[simp, grind =] theorem almostCycleLatentDAG_adj (u v : Fin 4) :
    almostCycleLatentDAG.Adj u v ↔
      (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := .rfl
/-- The observable subset `O = {A, B, C} = {0, 1, 2}` of `almostCycleLatentDAG`. -/
def almostCycleObsSet : Set (Fin 4) := {0, 1, 2}
/-- Definitional equation for `almostCycleObsSet`. -/
lemma almostCycleObsSet_def : almostCycleObsSet = {0, 1, 2} := by rfl
/-- `almostCycleLatentDAG` is acyclic. -/
theorem isAcyclic_almostCycleLatentDAG : almostCycleLatentDAG.IsAcyclic :=
  isAcyclic_of_rank (fun | 3 => 0 | 0 => 1 | 2 => 2 | 1 => 3)
    (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
/-- In `sgsInducingPathGraph (DirectedMixedGraph.pureDirected almostCycleLatentDAG)
almostCycleObsSet`, `A` (`0`) and `B` (`1`) are connected by a bidirected edge `0 ↔ 1` via the
inducing path `A ← U → B`, while `A → C → B` (`0 → 2 → 1`) is a directed path, forming an
almost-directed cycle. -/
theorem hasAlmostDirectedCycle_inducingPathGraph_almostCycleLatentDAG :
    (sgsInducingPathGraph (DirectedMixedGraph.pureDirected almostCycleLatentDAG)
      almostCycleObsSet).HasAlmostDirectedCycle := by
  let G := DirectedMixedGraph.pureDirected almostCycleLatentDAG
  let G' := sgsInducingPathGraph G almostCycleObsSet
  have h30 : G.directed.Adj 3 0 := by simp [G]
  have h31 : G.directed.Adj 3 1 := by simp [G]
  have h02 : G.directed.Adj 0 2 := by simp [G]
  have h21 : G.directed.Adj 2 1 := by simp [G]
  have h0O : (0 : Fin 4) ∈ almostCycleObsSet := by simp [almostCycleObsSet]
  have h1O : (1 : Fin 4) ∈ almostCycleObsSet := by simp [almostCycleObsSet]
  have h2O : (2 : Fin 4) ∈ almostCycleObsSet := by simp [almostCycleObsSet]
  have hbidir : G'.bidirected.Adj 0 1 := by
    refine ⟨h0O, h1O, by decide, .cons (.bwd h30) (.single (.fwd h31)), ?_, by simp, by simp⟩
    rw [DirectedMixedGraph.Walk.isInducing_iff]
    refine ⟨by simp, ?_, ?_⟩
    · intro v hv
      simp only [DirectedMixedGraph.Walk.nonColliders_cons_cons,
        DirectedMixedGraph.Walk.nonColliders_cons_nil, DirectedMixedGraph.Step.hasTermHead_bwd,
        DirectedMixedGraph.Step.hasInitHead_fwd, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv; simp [almostCycleObsSet]
    · intro v hv
      simp only [DirectedMixedGraph.Walk.colliders_cons_cons,
        DirectedMixedGraph.Walk.colliders_cons_nil, DirectedMixedGraph.Step.hasTermHead_bwd,
        DirectedMixedGraph.Step.hasInitHead_fwd, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        List.not_mem_nil] at hv
  have hdir02 : G'.directed.Adj 0 2 :=
    ⟨h0O, h2O, by decide, .single (.fwd h02), DirectedMixedGraph.Walk.isInducing_single _,
      by simp, by simp⟩
  have hdir21 : G'.directed.Adj 2 1 :=
    ⟨h2O, h1O, by decide, .single (.fwd h21), DirectedMixedGraph.Walk.isInducing_single _,
      by simp, by simp⟩
  exact DirectedMixedGraph.hasAlmostDirectedCycle_iff.mpr
    ⟨0, 1, hbidir, DirectedMixedGraph.mem_strictAncestors_iff.mpr
      ((TransGen.single hdir02).tail hdir21)⟩
/-- **An endpoint-oriented inducing path graph of a DAG is not necessarily an ancestral graph
(nor a MAG)**: `sgsInducingPathGraph (DirectedMixedGraph.pureDirected almostCycleLatentDAG)
almostCycleObsSet` is neither an ancestral graph nor a maximal ancestral graph. -/
theorem not_isAncestral_inducingPathGraph_almostCycleLatentDAG :
    ¬ (sgsInducingPathGraph (DirectedMixedGraph.pureDirected almostCycleLatentDAG)
        almostCycleObsSet).IsAncestral ∧
      ¬ (sgsInducingPathGraph (DirectedMixedGraph.pureDirected almostCycleLatentDAG)
        almostCycleObsSet).IsMAG :=
  ⟨fun h ↦ h.not_hasAlmostDirectedCycle
      hasAlmostDirectedCycle_inducingPathGraph_almostCycleLatentDAG,
    fun h ↦ h.isAncestral.not_hasAlmostDirectedCycle
      hasAlmostDirectedCycle_inducingPathGraph_almostCycleLatentDAG⟩
/-- Two digraphs `D₁` and `D₂` on `V` are $O$-Markov equivalent relative to an observable subset
`O : Set V` if they encode the exact same $d$-separation assertions on subsets of `O`. -/
def AreOMarkovEquivalent (D₁ D₂ : Digraph V) (O : Set V) : Prop :=
  ∀ X Y Z : Set V, X ⊆ O → Y ⊆ O → Z ⊆ O →
    (D₁.IsDSeparated X Y Z ↔ D₂.IsDSeparated X Y Z)
/-- Definitional equation for `AreOMarkovEquivalent`. -/
lemma areOMarkovEquivalent_def (D₁ D₂ : Digraph V) (O : Set V) :
    AreOMarkovEquivalent D₁ D₂ O =
      (∀ X Y Z : Set V, X ⊆ O → Y ⊆ O → Z ⊆ O →
        (D₁.IsDSeparated X Y Z ↔ D₂.IsDSeparated X Y Z)) := by rfl
/-- `AreOMarkovEquivalent · · O` is an equivalence relation on `Digraph V`. -/
theorem equivalence_areOMarkovEquivalent (O : Set V) :
    Equivalence (fun D₁ D₂ : Digraph V ↦ AreOMarkovEquivalent D₁ D₂ O) where
  refl _ _ _ _ _ _ _ := Iff.rfl
  symm h X Y Z hX hY hZ := (h X Y Z hX hY hZ).symm
  trans h₁ h₂ X Y Z hX hY hZ := (h₁ X Y Z hX hY hZ).trans (h₂ X Y Z hX hY hZ)
/-- Markov equivalence on all of `V` implies $O$-Markov equivalence on every observable subset
`O : Set V`. -/
theorem AreMarkovEquivalent.areOMarkovEquivalent {D₁ D₂ : Digraph V}
    (h : AreMarkovEquivalent D₁ D₂) (O : Set V) : AreOMarkovEquivalent D₁ D₂ O :=
  fun X Y Z _ _ _ ↦ areMarkovEquivalent_iff_isDSeparated.mp h X Y Z
/-- Two digraphs `D₁` and `D₂` on `V` are distribution equivalent if they encode the same local
causal Markov properties. -/
def AreDistributionEquivalent (D₁ D₂ : Digraph V) : Prop :=
  ∀ ci : CIRel V, SatisfiesLocalCausalMarkov D₁ ci ↔ SatisfiesLocalCausalMarkov D₂ ci
/-- Definitional equation for `AreDistributionEquivalent`. -/
lemma areDistributionEquivalent_def (D₁ D₂ : Digraph V) :
    AreDistributionEquivalent D₁ D₂ =
      (∀ ci : CIRel V,
        SatisfiesLocalCausalMarkov D₁ ci ↔ SatisfiesLocalCausalMarkov D₂ ci) := by rfl
/-- `AreDistributionEquivalent` is an equivalence relation on `Digraph V`. -/
theorem equivalence_areDistributionEquivalent :
    Equivalence (AreDistributionEquivalent (V := V)) where
  refl _ _ := Iff.rfl
  symm h ci := (h ci).symm
  trans h₁ h₂ ci := (h₁ ci).trans (h₂ ci)
/-- Observable-restricted local causal Markov condition relative to `O : Set V`. -/
def SatisfiesOLocalCausalMarkov (D : Digraph V) (O : Set V) (ci : CIRel V) : Prop :=
  ∀ y ∈ O, ci {y} (O \ (D.descendantSet {y} ∪ parents D y)) (parents D y ∩ O)
/-- Definitional equation for `SatisfiesOLocalCausalMarkov`. -/
lemma satisfiesOLocalCausalMarkov_def (D : Digraph V) (O : Set V) (ci : CIRel V) :
    SatisfiesOLocalCausalMarkov D O ci =
      (∀ y ∈ O, ci {y} (O \ (D.descendantSet {y} ∪ parents D y)) (parents D y ∩ O)) := by rfl
/-- Two digraphs `D₁` and `D₂` on `V` are $O$-distribution equivalent relative to an observable
subset `O : Set V` if they encode the same observable-restricted local causal Markov properties. -/
def AreODistributionEquivalent (D₁ D₂ : Digraph V) (O : Set V) : Prop :=
  ∀ ci : CIRel V, SatisfiesOLocalCausalMarkov D₁ O ci ↔ SatisfiesOLocalCausalMarkov D₂ O ci
/-- Definitional equation for `AreODistributionEquivalent`. -/
lemma areODistributionEquivalent_def (D₁ D₂ : Digraph V) (O : Set V) :
    AreODistributionEquivalent D₁ D₂ O =
      (∀ ci : CIRel V,
        SatisfiesOLocalCausalMarkov D₁ O ci ↔ SatisfiesOLocalCausalMarkov D₂ O ci) := by rfl
/-- `AreODistributionEquivalent · · O` is an equivalence relation on `Digraph V`. -/
theorem equivalence_areODistributionEquivalent (O : Set V) :
    Equivalence (fun D₁ D₂ : Digraph V ↦ AreODistributionEquivalent D₁ D₂ O) where
  refl _ _ := Iff.rfl
  symm h ci := (h ci).symm
  trans h₁ h₂ ci := (h₁ ci).trans (h₂ ci)
/-- At `O = Set.univ`, `AreODistributionEquivalent D₁ D₂ Set.univ` is equivalent to
`AreDistributionEquivalent D₁ D₂`. -/
theorem areODistributionEquivalent_univ_iff {D₁ D₂ : Digraph V} :
    AreODistributionEquivalent D₁ D₂ Set.univ ↔ AreDistributionEquivalent D₁ D₂ := by
  have haux : ∀ D : Digraph V, ∀ ci : CIRel V,
      SatisfiesOLocalCausalMarkov D Set.univ ci ↔ SatisfiesLocalCausalMarkov D ci := by
    intro D ci; simp [SatisfiesOLocalCausalMarkov, SatisfiesLocalCausalMarkov]
  exact ⟨fun h ci ↦ (haux D₁ ci).symm.trans ((h ci).trans (haux D₂ ci)),
    fun h ci ↦ (haux D₁ ci).trans ((h ci).trans (haux D₂ ci).symm)⟩
end AncestralGraphs

end Papers.arxiv_2503_09194
