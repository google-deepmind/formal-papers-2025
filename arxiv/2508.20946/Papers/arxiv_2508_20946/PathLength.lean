module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Localization: A Framework to Generalize Extremal Graph Problems", arXiv:2508.20946v4,
   https://arxiv.org/abs/2508.20946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2508_20946.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2508_20946.EdgeDegree
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Path-Length Clique Localization and the Chakraborti–Chen Bound

Formalizes the edge-localized longest-path invariant `edgeLongestPath` (`p(e)`), the edge-deletion
reduction (Lemma 3), the inductive path-and-cycle claims (Claims 1–4 in Section 3.5), the
localized path-length clique theorem (Theorem 10), and the recovery of the Chakraborti–Chen
edge-bounded clique theorem (Theorem 5) together with a concrete counterexample witnessing the
`r < t` equality edge case.

## Main declarations

* Longest-path edge invariant API: `Papers.arxiv_2508_20946.bddAbove_edgeLongestPath`,
  `Papers.arxiv_2508_20946.one_le_edgeLongestPath`,
  `Papers.arxiv_2508_20946.edgeLongestPath_le_card_sub_one`,
  `Papers.arxiv_2508_20946.le_edgeLongestPath_of_isPath`,
  `Papers.arxiv_2508_20946.edgeLongestPath_le_of_le`.
* Edge-deletion reduction (Lemma 3):
  `Papers.arxiv_2508_20946.edgeLongestPath_deleteEdges_eq`,
  `Papers.arxiv_2508_20946.lem3_edgeLongestPath_ge`,
  `Papers.arxiv_2508_20946.lem3_reduction`, `Papers.arxiv_2508_20946.lem3_ineq_iff`,
  `Papers.arxiv_2508_20946.lem3_eq_iff`.
* Inductive claims: `Papers.arxiv_2508_20946.thm3_cl3_4`,
  `Papers.arxiv_2508_20946.hamiltonian_cycle_edgeLongestPath`,
  `Papers.arxiv_2508_20946.thm3_light`, `Papers.arxiv_2508_20946.thm3_claim3_6`,
  `Papers.arxiv_2508_20946.thm3_claim3_7_nat`, `Papers.arxiv_2508_20946.thm3_claim3_7`.
* Path-length localization bound (Theorem 10):
  `Papers.arxiv_2508_20946.choose_add_one_div_choose_two`,
  `Papers.arxiv_2508_20946.thm3_ineq`, `Papers.arxiv_2508_20946.thm3`.
* Chakraborti–Chen bound and counterexample (Theorem 5):
  `Papers.arxiv_2508_20946.chakchen_ineq`, `Papers.arxiv_2508_20946.chakchen`,
  `Papers.arxiv_2508_20946.completeBipartiteGraph_one_three_chakchen_counterexample`.

## Source correspondence

Corresponds to Section 1 (Theorem 5), Section 2 (`p(e)` and Theorem 10), Section 2.1
("From Theorem 10 to Theorem 5"), and Section 3.5 (Lemma 3, Claims 1–4, and the inductive proof
of Theorem 10) of Rajat Adak and L. Sunil Chandran, *Localization: A Framework to Generalize
Extremal Graph Problems*, `arXiv:2508.20946v4`.

## Formalization notes

1. In Theorem 5 (`arXiv:2508.20946v4`), the bound requires $2 \le r$ so $\binom{r}{2} \ne 0$,
   and the equality characterization omits the $r < t$ regime: when $r < t$, both $N(G, K_t)$ and
   $\frac{m}{\binom{r}{2}}\binom{r}{t}$ vanish for every $P_{r+1}$-free graph, so equality holds
   without $G$ being a disjoint union of copies of $K_r$ and isolated vertices
   (`completeBipartiteGraph_one_three_chakchen_counterexample` on $K_{1,3}$ at $r = 3, t = 4$).
-/

@[expose] public section

namespace Papers.arxiv_2508_20946

open Finset SimpleGraph

/-! ### 1. Longest-Path Edge Invariant API -/

section EdgeLongestPathAPI

variable {V : Type*}

/-- For a finite graph, the set of lengths of simple paths containing `e` is bounded above. -/
theorem bddAbove_edgeLongestPath [Finite V] (G : SimpleGraph V) (e : Sym2 V) :
    BddAbove {k : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ e ∈ p.edges ∧ p.length = k} := by
  have _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V - 1, ?_⟩
  rintro k ⟨_, _, p, hp, _, rfl⟩
  have hlt := hp.length_lt; omega

/-- Every path length containing `e` is bounded by `|V| - 1` on a finite vertex type. -/
theorem edgeLongestPath_le_card_sub_one [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    edgeLongestPath G e ≤ Fintype.card V - 1 := by
  refine csSup_le' ?_
  rintro k ⟨_, _, p, hp, _, rfl⟩
  have hlt := hp.length_lt; omega

/-- Any simple path containing `e` witnesses `p.length ≤ edgeLongestPath G e`. -/
theorem le_edgeLongestPath_of_isPath [Finite V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {e : Sym2 V} (he : e ∈ p.edges) :
    p.length ≤ edgeLongestPath G e :=
  le_csSup (bddAbove_edgeLongestPath G e) ⟨u, v, p, hp, he, rfl⟩

/-- Every edge of a finite graph lies on a path of length at least `1`. -/
theorem one_le_edgeLongestPath [Finite V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : 1 ≤ edgeLongestPath G e := by
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  exact le_edgeLongestPath_of_isPath huv.isPath_toWalk (by simp)

/-- Monotonicity of `edgeLongestPath` under subgraph inclusion. -/
theorem edgeLongestPath_le_of_le [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H) (e : Sym2 V) :
    edgeLongestPath G e ≤ edgeLongestPath H e := by
  refine csSup_le' ?_
  rintro k ⟨u, v, p, hp, he, rfl⟩
  simpa [Walk.length_mapLe] using
    le_edgeLongestPath_of_isPath (p := p.mapLe hGH) (hp.mapLe hGH) (by simpa using he)

/-- Every edge of a finite graph lies on a simple path achieving `edgeLongestPath G e`. -/
theorem exists_isPath_length_eq_edgeLongestPath [Finite V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    ∃ (u v : V) (p : G.Walk u v),
      p.IsPath ∧ e ∈ p.edges ∧ p.length = edgeLongestPath G e := by
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  have hne : {k : ℕ | ∃ (u' v' : V) (p : G.Walk u' v'),
      p.IsPath ∧ s(u, v) ∈ p.edges ∧ p.length = k}.Nonempty :=
    ⟨1, u, v, huv.toWalk, huv.isPath_toWalk, by simp, by simp⟩
  have hmem := Nat.sSup_mem hne (bddAbove_edgeLongestPath G s(u, v))
  rw [Set.mem_ofPred_eq] at hmem; exact hmem

private lemma exists_isPath_of_isClique {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsClique (S : Set V)) {a : V} (ha : a ∈ S) :
    ∃ (b : V) (p : G.Walk a b), p.IsPath ∧ p.length = S.card - 1 ∧ ∀ x ∈ p.support, x ∈ S := by
  classical
  induction hn : S.card using Nat.strongRecOn generalizing S a with
  | ind n ih =>
    by_cases hne : (S.erase a).Nonempty
    · obtain ⟨c, hc⟩ := hne
      have hac : G.Adj a c := hS ha (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc).symm
      have hS' : G.IsClique ((S.erase a : Finset V) : Set V) :=
        fun x hx y hy hxy ↦ hS (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
      have hcard : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
      obtain ⟨b, q, hq, hqlen, hqS⟩ := ih (S.erase a).card (by omega) hS' hc rfl
      refine ⟨b, Walk.cons hac q, hq.cons fun h ↦ Finset.notMem_erase a S (hqS a h), ?_, ?_⟩
      · have hcpos : 1 ≤ (S.erase a).card := Finset.card_pos.mpr ⟨c, hc⟩
        rw [Walk.length_cons, hqlen, hcard]; omega
      · intro x hx; rw [Walk.support_cons, List.mem_cons] at hx
        exact hx.elim (· ▸ ha) (fun h ↦ Finset.mem_of_mem_erase (hqS x h))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hS_eq : S = {a} := Finset.Subset.antisymm (fun x hx ↦ by
        by_contra hxa
        have hmem : x ∈ S.erase a := Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hxa, hx⟩
        rw [hne] at hmem; exact Finset.notMem_empty _ hmem) (Finset.singleton_subset_iff.mpr ha)
      have hn1 : n = 1 := by rw [← hn, hS_eq, Finset.card_singleton]
      refine ⟨a, .nil, .nil, by simp [hn1], fun x hx ↦ (Walk.mem_support_nil_iff.mp hx) ▸ ha⟩

private lemma le_edgeLongestPath_of_isNClique [Finite V] {G : SimpleGraph V} {t : ℕ}
    {K : Finset V} (hK : G.IsNClique t K) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (heK : ∀ x ∈ e, x ∈ K) :
    t - 1 ≤ edgeLongestPath G e := by
  classical
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  have huK : u ∈ K := heK u (by simp)
  have hvK : v ∈ K := heK v (by simp)
  have hcl : G.IsClique ((K.erase u : Finset V) : Set V) :=
    fun x hx y hy hxy ↦ hK.1 (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
  obtain ⟨w, q, hq, hqlen, hqS⟩ :=
    exists_isPath_of_isClique hcl (Finset.mem_erase.mpr ⟨huv.ne.symm, hvK⟩)
  let p : G.Walk u w := Walk.cons huv q
  have hlen : p.length = t - 1 := by
    have hcard : (K.erase u).card = t - 1 := by rw [Finset.card_erase_of_mem huK, hK.2]
    have hsub : ({u, v} : Finset V) ⊆ K := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact huK
      · exact (Finset.mem_singleton.mp hx) ▸ hvK
    have h2 : 2 ≤ t := by simpa [Finset.card_pair huv.ne, hK.2] using Finset.card_le_card hsub
    rw [Walk.length_cons, hqlen, hcard]; omega
  exact hlen ▸ le_edgeLongestPath_of_isPath
    (hq.cons fun h ↦ Finset.notMem_erase u K (hqS u h)) (by simp)

private lemma edgeLongestPath_induce_connectedComponent [Finite V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) {e : Sym2 C.supp} (he : e ∈ (G.induce C.supp).edgeSet) :
    edgeLongestPath (G.induce C.supp) e = edgeLongestPath G (e.map Subtype.val) := by
  apply le_antisymm
  · refine csSup_le' ?_
    rintro k ⟨u, v, p, hp, hep, rfl⟩
    let q := p.map (Embedding.induce C.supp).toHom
    have hq : q.IsPath := hp.map Subtype.val_injective
    have heq : e.map Subtype.val ∈ q.edges := by
      rw [Walk.edges_map]; exact List.mem_map.mpr ⟨e, hep, rfl⟩
    exact (Walk.length_map _ _).symm ▸ le_edgeLongestPath_of_isPath hq heq
  · refine csSup_le' ?_
    rintro k ⟨u, v, p, hp, hep, rfl⟩
    induction e using Sym2.ind with | _ a b =>
    have hab : s(a.1, b.1) ∈ p.edges := by simpa using hep
    have ha_supp : a.1 ∈ p.support := p.fst_mem_support_of_mem_edges hab
    have hpC : ∀ x ∈ p.support, x ∈ C.supp := fun x hx ↦ by
      rw [ConnectedComponent.mem_supp_iff]
      have haC : G.connectedComponentMk a.1 = C := (ConnectedComponent.mem_supp_iff C a.1).mp a.2
      exact (ConnectedComponent.sound (Walk.reachable_of_mem_support ha_supp hx)).symm.trans haC
    let q := p.induce C.supp hpC
    have hq_map : q.map (Embedding.induce C.supp).toHom = p := p.map_induce hpC
    have hq : q.IsPath := (hq_map.symm ▸ hp).of_map
    have heq : s(a, b) ∈ q.edges := by
      have hmem : s(a.1, b.1) ∈ (q.map (Embedding.induce C.supp).toHom).edges := by
        rw [hq_map]; exact hab
      rw [Walk.edges_map, List.mem_map] at hmem
      obtain ⟨e', he', heq'⟩ := hmem
      change Sym2.map Subtype.val e' = Sym2.map Subtype.val s(a, b) at heq'
      exact (Sym2.map.injective Subtype.val_injective heq') ▸ he'
    have hlen : q.length = p.length :=
      (Walk.length_map (Embedding.induce C.supp).toHom q).symm.trans (congrArg Walk.length hq_map)
    exact hlen ▸ le_edgeLongestPath_of_isPath hq heq

end EdgeLongestPathAPI

/-! ### 2. Edge-Deletion Reduction -/

section EdgeDeletionReduction

variable {V : Type*}

/-- Deleting edges with `edgeLongestPath G e + 1 < t` preserves `edgeLongestPath` on all remaining
edges. -/
theorem edgeLongestPath_deleteEdges_eq [Finite V] (G : SimpleGraph V) (t : ℕ) {e : Sym2 V}
    (he : e ∈ (G.deleteEdges {e | e ∈ G.edgeSet ∧ edgeLongestPath G e + 1 < t}).edgeSet) :
    edgeLongestPath (G.deleteEdges {e | e ∈ G.edgeSet ∧ edgeLongestPath G e + 1 < t}) e =
      edgeLongestPath G e := by
  let Z : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ edgeLongestPath G e + 1 < t}
  apply le_antisymm (edgeLongestPath_le_of_le (G.deleteEdges_le Z) e)
  rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_ofPred_eq] at he
  obtain ⟨heG, heZ⟩ := he
  have hge : t ≤ edgeLongestPath G e + 1 := by by_contra hlt; exact heZ ⟨heG, by omega⟩
  obtain ⟨u, v, p, hp, hep, hplen⟩ := exists_isPath_length_eq_edgeLongestPath heG
  have hpZ : ∀ e' ∈ p.edges, e' ∉ Z := fun e' he' hmem ↦ by
    rw [Set.mem_ofPred_eq] at hmem
    have hle : p.length ≤ edgeLongestPath G e' := le_edgeLongestPath_of_isPath hp he'
    omega
  let q : (G.deleteEdges Z).Walk u v := p.toDeleteEdges Z hpZ
  have hq : q.IsPath := Walk.IsPath.toDeleteEdges G Z hp hpZ
  have heq : e ∈ q.edges := by simpa [q] using hep
  have hqlen : q.length = edgeLongestPath G e := by simpa [q] using hplen
  exact hqlen ▸ le_edgeLongestPath_of_isPath hq heq

/-- Every edge remaining after deleting `Z = {e ∈ E(G) | p(e) + 1 < t}` has intrinsic longest-path
length at least `t - 1`. -/
theorem lem3_edgeLongestPath_ge [Finite V] (G : SimpleGraph V) (t : ℕ) :
    let Z : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ edgeLongestPath G e + 1 < t}
    ∀ e ∈ (G.deleteEdges Z).edgeSet, t - 1 ≤ edgeLongestPath (G.deleteEdges Z) e := by
  intro Z e he
  rw [edgeLongestPath_deleteEdges_eq G t he]
  rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_ofPred_eq] at he
  by_contra hlt; exact he.2 ⟨he.1, by omega⟩

/-- Deleting edges of `G` with `edgeLongestPath G e + 1 < t` preserves both `cliqueCount G t`
and the sum of `(edgeLongestPath _ e - 1).choose (t - 2)`. -/
theorem lem3_reduction [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) :
    let Z : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ edgeLongestPath G e + 1 < t}
    cliqueCount (G.deleteEdges Z) t = cliqueCount G t ∧
      ∑ e ∈ (G.deleteEdges Z).edgeFinset,
          (edgeLongestPath (G.deleteEdges Z) e - 1).choose (t - 2) =
        ∑ e ∈ G.edgeFinset, (edgeLongestPath G e - 1).choose (t - 2) := by
  classical
  intro Z
  have hsub : G.deleteEdges Z ≤ G := G.deleteEdges_le Z
  refine ⟨le_antisymm (cliqueCount_mono hsub t) ?_, ?_⟩
  · rw [cliqueCount_def, cliqueCount_def]
    refine Finset.card_le_card fun K hK ↦ ?_
    rw [mem_cliqueFinset_iff] at hK ⊢
    refine ⟨fun u hu v hv huv ↦ deleteEdges_adj.mpr ⟨hK.1 hu hv huv, fun hZ ↦ ?_⟩, hK.2⟩
    rw [Set.mem_ofPred_eq] at hZ
    have hle : t - 1 ≤ edgeLongestPath G s(u, v) :=
      le_edgeLongestPath_of_isNClique hK (G.mem_edgeSet.mpr (hK.1 hu hv huv)) fun x hx ↦ by
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    omega
  · rw [Finset.sum_congr rfl fun e he ↦ by
        rw [edgeLongestPath_deleteEdges_eq G t (mem_edgeFinset.mp he)]]
    refine Finset.sum_subset (edgeFinset_mono hsub) fun e heG heZ ↦ ?_
    have he_set : e ∈ G.edgeSet := G.mem_edgeFinset.mp heG
    have h1 := one_le_edgeLongestPath he_set
    have hmemZ : e ∈ Z := by
      by_contra hnot
      exact heZ (mem_edgeFinset.mpr (by rw [edgeSet_deleteEdges]; exact ⟨he_set, hnot⟩))
    rw [Set.mem_ofPred_eq] at hmemZ; exact Nat.choose_eq_zero_of_lt (by omega)

/-- Binomial identity `((p + 1).choose t : ℝ) / ((p + 1).choose 2 : ℝ) =
(1 / (t.choose 2 : ℝ)) * ((p - 1).choose (t - 2) : ℝ)` for `2 ≤ t` and `1 ≤ p`. -/
theorem choose_add_one_div_choose_two {t : ℕ} (ht : 2 ≤ t) {p : ℕ} (hp : 1 ≤ p) :
    ((p + 1).choose t : ℝ) / ((p + 1).choose 2 : ℝ) =
      (1 / (t.choose 2 : ℝ)) * ((p - 1).choose (t - 2) : ℝ) := by
  have h := choose_add_two_div_choose_two ht (p - 1)
  rwa [show p - 1 + 2 = p + 1 by omega] at h

/-- Sum form of `choose_add_one_div_choose_two` over `G.edgeFinset`. -/
theorem sum_edgeFinset_choose_add_one_div_choose_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ e ∈ G.edgeFinset,
        ((edgeLongestPath G e + 1).choose t : ℝ) /
          ((edgeLongestPath G e + 1).choose 2 : ℝ) =
      (1 / (t.choose 2 : ℝ)) *
        ∑ e ∈ G.edgeFinset, ((edgeLongestPath G e - 1).choose (t - 2) : ℝ) := by
  have hterm : ∀ e ∈ G.edgeFinset,
      ((edgeLongestPath G e + 1).choose t : ℝ) / ((edgeLongestPath G e + 1).choose 2 : ℝ) =
        (1 / (t.choose 2 : ℝ)) * ((edgeLongestPath G e - 1).choose (t - 2) : ℝ) :=
    fun e he ↦ choose_add_one_div_choose_two ht (one_le_edgeLongestPath (G.mem_edgeFinset.mp he))
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

private lemma lem3_sum_div_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) :
    let Z : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ edgeLongestPath G e + 1 < t}
    cliqueCount (G.deleteEdges Z) t = cliqueCount G t ∧
      ∑ e ∈ (G.deleteEdges Z).edgeFinset,
          ((edgeLongestPath (G.deleteEdges Z) e + 1).choose t : ℝ) /
            ((edgeLongestPath (G.deleteEdges Z) e + 1).choose 2 : ℝ) =
        ∑ e ∈ G.edgeFinset,
          ((edgeLongestPath G e + 1).choose t : ℝ) / ((edgeLongestPath G e + 1).choose 2 : ℝ) := by
  classical
  intro Z
  obtain ⟨hcl, hsum⟩ := lem3_reduction G ht
  refine ⟨hcl, ?_⟩
  rw [sum_edgeFinset_choose_add_one_div_choose_two G ht,
    sum_edgeFinset_choose_add_one_div_choose_two (G.deleteEdges Z) ht]
  congr 1; exact_mod_cast hsum

/-- Edge-deletion equivalence for the localized path-length clique inequality. -/
theorem lem3_ineq_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) :
    let Z : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ edgeLongestPath G e + 1 < t}
    ((cliqueCount G t : ℝ) ≤
      ∑ e ∈ G.edgeFinset,
        ((edgeLongestPath G e + 1).choose t : ℝ) / ((edgeLongestPath G e + 1).choose 2 : ℝ)) ↔
    ((cliqueCount (G.deleteEdges Z) t : ℝ) ≤
      ∑ e ∈ (G.deleteEdges Z).edgeFinset,
        ((edgeLongestPath (G.deleteEdges Z) e + 1).choose t : ℝ) /
          ((edgeLongestPath (G.deleteEdges Z) e + 1).choose 2 : ℝ)) := by
  intro Z; obtain ⟨hcl, hsum⟩ := lem3_sum_div_eq G ht; rw [hcl, hsum]

/-- Edge-deletion equivalence for equality in the localized path-length clique bound. -/
theorem lem3_eq_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) :
    let Z : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ edgeLongestPath G e + 1 < t}
    ((cliqueCount G t : ℝ) =
      ∑ e ∈ G.edgeFinset,
        ((edgeLongestPath G e + 1).choose t : ℝ) / ((edgeLongestPath G e + 1).choose 2 : ℝ)) ↔
    ((cliqueCount (G.deleteEdges Z) t : ℝ) =
      ∑ e ∈ (G.deleteEdges Z).edgeFinset,
        ((edgeLongestPath (G.deleteEdges Z) e + 1).choose t : ℝ) /
          ((edgeLongestPath (G.deleteEdges Z) e + 1).choose 2 : ℝ)) := by
  intro Z; obtain ⟨hcl, hsum⟩ := lem3_sum_div_eq G ht; rw [hcl, hsum]

end EdgeDeletionReduction

/-! ### 3. Inductive Proof Claims -/

section InductiveClaims

variable {V : Type*}

private lemma length_eq_card_of_isCycle_spanning [Fintype V] {G : SimpleGraph V}
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) (hall : ∀ w : V, w ∈ c.support) :
    c.length = Fintype.card V := by
  classical
  have hcard : c.support.tail.toFinset = Finset.univ := by
    ext w
    have hw : w ∈ c.support := hall w
    rw [← Walk.cons_support_tail hc.not_nil, Walk.support_tail_of_not_nil _ hc.not_nil,
      List.mem_cons] at hw
    have ha_tail : a ∈ c.support.tail := c.end_mem_tail_support hc.not_nil
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hw.elim (fun h ↦ h ▸ ha_tail) id
  have hlen_tail : c.support.tail.length = c.length := by
    have h1 := c.length_support
    rw [← c.cons_support_tail hc.not_nil, Walk.support_tail_of_not_nil _ hc.not_nil,
      List.length_cons] at h1
    omega
  calc c.length = c.support.tail.length := hlen_tail.symm
    _ = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup hc.support_nodup).symm
    _ = (Finset.univ : Finset V).card := by rw [hcard]
    _ = Fintype.card V := Finset.card_univ

private lemma mem_support_take_iff {G : SimpleGraph V} {u v : V} (p : G.Walk u v) {i : ℕ}
    (hi : i ≤ p.length) (z : V) :
    z ∈ (p.take i).support ↔ ∃ j ≤ i, p.getVert j = z := by
  rw [Walk.mem_support_iff_exists_getVert]
  have hlen : (p.take i).length = i := by simp [Nat.min_eq_left hi]
  exact ⟨fun ⟨j, h, hj⟩ ↦
      ⟨j, hlen ▸ hj, by rw [← h, Walk.take_getVert, min_eq_right (hlen ▸ hj)]⟩,
    fun ⟨j, hji, h⟩ ↦ ⟨j, by rw [Walk.take_getVert, min_eq_right hji, h], hlen.symm ▸ hji⟩⟩

private lemma mem_support_drop_iff {G : SimpleGraph V} {u v : V} (p : G.Walk u v) {i : ℕ}
    (hi : i ≤ p.length) (z : V) :
    z ∈ (p.drop i).support ↔ ∃ j, i ≤ j ∧ j ≤ p.length ∧ p.getVert j = z := by
  rw [Walk.mem_support_iff_exists_getVert]
  exact ⟨fun ⟨j, h, hj⟩ ↦ ⟨i + j, by omega, by rw [Walk.drop_length] at hj; omega,
      by rw [← h, Walk.drop_getVert]⟩,
    fun ⟨j, hij, hjL, h⟩ ↦ ⟨j - i,
      by rw [Walk.drop_getVert, show i + (j - i) = j by omega, h],
      by rw [Walk.drop_length]; omega⟩⟩

/-- Every cycle of length `k + 1` in a connected finite graph whose longest path has length `k`
visits every vertex of the graph, so `Fintype.card V = k + 1`. -/
theorem thm3_cl3_4 [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ}
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ k)
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) (hlen : c.length = k + 1) :
    (∀ w : V, w ∈ c.support) ∧ Fintype.card V = k + 1 := by
  classical
  have hall : ∀ w : V, w ∈ c.support := fun w ↦ by
    by_contra hwc
    obtain ⟨W⟩ := hconn.preconnected w a
    obtain ⟨b, B, _, _, hbF, hBF, _⟩ :=
      Walk.exists_eq_append_of_exists_mem_support c.support.toFinset W
        ⟨a, W.end_mem_support, List.mem_toFinset.mpr c.start_mem_support⟩
    have hbc : b ∈ c.support := List.mem_toFinset.mp hbF
    have hBne : ¬ B.Nil := fun hnil ↦ hwc (hnil.eq ▸ hbc)
    have hadj : G.Adj B.penultimate b := B.adj_penultimate hBne
    have hxc : B.penultimate ∉ c.support := fun h ↦
      hBF _ (List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hBne))
        hadj.ne (List.mem_toFinset.mpr h)
    obtain ⟨z, q, hq, hqlen, hqsupp⟩ := hc.exists_isPath_from_mem_support hbc
    have hle := hmax (Walk.cons hadj q) (hq.cons fun h ↦ hxc ((hqsupp _).mp h))
    rw [Walk.length_cons, hqlen, hlen] at hle; omega
  exact ⟨hall, hlen ▸ (length_eq_card_of_isCycle_spanning hc hall).symm⟩

/-- If `c` is a spanning cycle of a finite graph `G`, every edge of `G` lies on a Hamiltonian path
of length `Fintype.card V - 1`, so `edgeLongestPath G e = Fintype.card V - 1`. -/
theorem hamiltonian_cycle_edgeLongestPath [Fintype V] {G : SimpleGraph V}
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) (hall : ∀ w : V, w ∈ c.support)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    edgeLongestPath G e = Fintype.card V - 1 := by
  classical
  induction e using Sym2.ind with | _ x y =>
  have hxy : G.Adj x y := he
  let c' : G.Walk x x := c.rotate x (hall x)
  have hc' : c'.IsCycle := hc.rotate (hall x)
  have hall' : ∀ w : V, w ∈ c'.support := fun w ↦
    (Walk.mem_support_rotate_iff c x (hall x)).mpr (hall w)
  have hlen_c' : c'.length = Fintype.card V := length_eq_card_of_isCycle_spanning hc' hall'
  have h3 : 3 ≤ c'.length := hc'.three_le_length
  obtain ⟨j, hjy, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp (hall' y)
  have hj0 : j ≠ 0 := fun h0 ↦ hxy.ne (by simpa [h0] using hjy)
  have hj_end : j ≠ c'.length := fun hlen ↦ hxy.ne (by simpa [hlen] using hjy)
  have hj_lt : j ≤ c'.length - 1 := by omega
  let P₁ : G.Walk x (c'.getVert (j - 1)) := c'.take (j - 1)
  have hQ_start : c'.dropLast.getVert j = y := by rw [Walk.getVert_dropLast (by omega), hjy]
  let P₂ : G.Walk y c'.penultimate := (c'.dropLast.drop j).copy hQ_start rfl
  have hdisj : P₁.reverse.support.Disjoint P₂.support := by
    intro z hz₁ hz₂
    rw [Walk.support_reverse, List.mem_reverse] at hz₁
    obtain ⟨i₁, hi₁, h1⟩ := (mem_support_take_iff c' (by omega) z).mp hz₁
    rw [Walk.support_copy] at hz₂
    obtain ⟨i, hi, hi_end, h2⟩ :=
      (mem_support_drop_iff c'.dropLast (by rw [Walk.length_dropLast]; omega) z).mp hz₂
    rw [Walk.length_dropLast] at hi_end
    rw [Walk.getVert_dropLast (by omega)] at h2
    have heq := hc'.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) (h1.trans h2.symm)
    omega
  let q : G.Walk (c'.getVert (j - 1)) c'.penultimate := P₁.reverse.append (Walk.cons hxy P₂)
  have hq : q.IsPath := (Walk.isPath_append _ _).mpr
    ⟨(hc'.isPath_take (n := j - 1) (by omega)).reverse,
      by simpa using (Walk.isPath_copy _ _ _).mpr ((hc'.isPath_dropLast).drop j), hdisj⟩
  have hq_len : q.length = Fintype.card V - 1 := by
    simp only [q, P₁, P₂, Walk.length_append, Walk.length_reverse, Walk.take_length,
      Walk.length_cons, Walk.length_copy, Walk.drop_length, Walk.length_dropLast]
    rw [Nat.min_eq_left (by omega : j - 1 ≤ c'.length), hlen_c']; omega
  exact le_antisymm (edgeLongestPath_le_card_sub_one G s(x, y))
    (hq_len ▸ le_edgeLongestPath_of_isPath hq (by simp [q]))

private lemma mem_support_of_adj_start_longest {G : SimpleGraph V} {u v w : V} {p : G.Walk u v}
    (hp : p.IsPath) {k : ℕ} (hlen : p.length = k)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ k)
    (hadj : G.Adj u w) : w ∈ p.support := by
  by_contra hw
  have hle := hmax (Walk.cons hadj.symm p) (hp.cons hw)
  rw [Walk.length_cons, hlen] at hle; omega

private lemma mem_support_of_adj_end_longest {G : SimpleGraph V} {u v w : V} {p : G.Walk u v}
    (hp : p.IsPath) {k : ℕ} (hlen : p.length = k)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ k)
    (hadj : G.Adj v w) : w ∈ p.support := by
  simpa using mem_support_of_adj_start_longest hp.reverse (by simpa using hlen) hmax hadj

/-- For a longest path `p : G.Walk u v` of length `k ≥ 2` in a finite graph with no `(k + 1)`-cycle,
`G.degree u + G.degree v ≤ k`, and hence `min (G.degree u) (G.degree v) ≤ k / 2`. -/
theorem thm3_light [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) {k : ℕ} (hk : 2 ≤ k) (hlen : p.length = k)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ k)
    (hnocyc : ∀ ⦃a : V⦄ (c : G.Walk a a), c.IsCycle → c.length ≠ k + 1) :
    G.degree u + G.degree v ≤ k ∧ min (G.degree u) (G.degree v) ≤ k / 2 := by
  classical
  let A : Finset ℕ := (Finset.range k).filter fun i ↦ G.Adj u (p.getVert (i + 1))
  let B : Finset ℕ := (Finset.range k).filter fun i ↦ G.Adj v (p.getVert i)
  have hdegU : G.degree u = A.card := by
    rw [← G.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun i _ ↦ p.getVert (i + 1))
      (fun i hi ↦ (G.mem_neighborFinset u _).mpr (Finset.mem_filter.mp hi).2)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega) ?_).symm
    intro w hw; rw [G.mem_neighborFinset] at hw
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp
      (mem_support_of_adj_start_longest hp hlen hmax hw)
    have hj0 : j ≠ 0 := fun h0 ↦ hw.ne (by simp [h0])
    exact ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by rwa [show j - 1 + 1 = j by omega]⟩, by congr 1; omega⟩
  have hdegV : G.degree v = B.card := by
    rw [← G.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun i _ ↦ p.getVert i)
      (fun i hi ↦ (G.mem_neighborFinset v _).mpr (Finset.mem_filter.mp hi).2)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        exact hp.getVert_injOn (by simp; omega) (by simp; omega) heq) ?_).symm
    intro w hw; rw [G.mem_neighborFinset] at hw
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp
      (mem_support_of_adj_end_longest hp hlen hmax hw)
    have hik : i ≠ k := fun h0 ↦ hw.ne (by rw [h0, ← hlen, p.getVert_length])
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw⟩, rfl⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [A, B, Finset.mem_filter, Finset.mem_range] at hiA hiB
    obtain ⟨hik, hadjU⟩ := hiA
    obtain ⟨_, hadjV⟩ := hiB
    have hdisjP : (p.take i).support.Disjoint (p.drop (i + 1)).support := fun z hz₁ hz₂ ↦ by
      obtain ⟨j₁, hj₁, hj1⟩ := (mem_support_take_iff p (by omega) z).mp hz₁
      obtain ⟨j₂, hj₂, hj₂L, hj2⟩ := (mem_support_drop_iff p (by omega) z).mp hz₂
      have heq' : p.getVert j₁ = p.getVert j₂ := hj1.trans hj2.symm
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq'; omega
    have hne_edge : s(u, p.getVert (i + 1)) ≠ s(v, p.getVert i) := fun heq ↦ by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨huv, _⟩ | ⟨hui, hvi⟩
      · have huv' : p.getVert 0 = p.getVert p.length := by simpa using huv
        have := hp.getVert_injOn (by simp) (by simp) huv'; omega
      · have hui' : p.getVert 0 = p.getVert i := by simpa using hui
        have hvi' : p.getVert (i + 1) = p.getVert p.length := by simpa using hvi
        have h1 := hp.getVert_injOn (by simp) (by simp; omega) hui'
        have h2 := hp.getVert_injOn (by simp; omega) (by simp) hvi'
        omega
    let c : G.Walk u u :=
      Walk.cons hadjU ((p.drop (i + 1)).append (Walk.cons hadjV (p.take i).reverse))
    have hc : c.IsCycle := (hp.take i).isCycle_cons_append_cons_reverse (hp.drop (i + 1)) hdisjP
      hadjU hadjV hne_edge
    have hclen : c.length = k + 1 := by
      simp only [c, Walk.length_cons, Walk.length_append, Walk.length_reverse, Walk.take_length,
        Walk.drop_length, Nat.min_eq_left (by omega : i ≤ p.length)]
      omega
    exact hnocyc c hc hclen
  have hsum : G.degree u + G.degree v ≤ k := by
    rw [hdegU, hdegV, ← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans_eq (Finset.card_range k)
  exact ⟨hsum, by omega⟩

/-- Every edge incident to an endpoint of a longest path of length `k` has
`edgeLongestPath G e = k`. -/
theorem thm3_claim3_6 [Finite V] {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {k : ℕ} (hlen : p.length = k) (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ k)
    {e : Sym2 V} (he : e ∈ G.incidenceSet v) :
    edgeLongestPath G e = k := by
  have hle : edgeLongestPath G e ≤ k := by
    refine csSup_le' ?_
    rintro m ⟨_, _, q, hq, _, rfl⟩; exact hmax q hq
  apply le_antisymm hle
  obtain ⟨heG, hv⟩ := he
  induction e using Sym2.ind with | _ a b =>
  have hab : G.Adj a b := heG
  obtain ⟨w, hvw, he_eq⟩ : ∃ w : V, G.Adj v w ∧ s(a, b) = s(v, w) := by
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨b, hab, rfl⟩
    · exact ⟨a, hab.symm, Sym2.eq_swap⟩
  rw [he_eq]
  obtain ⟨i, rfl, hile⟩ := Walk.mem_support_iff_exists_getVert.mp
    (mem_support_of_adj_end_longest hp hlen hmax hvw)
  have hik : i < p.length := by
    by_contra hge; exact hvw.ne (by rw [show i = p.length by omega, p.getVert_length])
  let P₁ : G.Walk (p.getVert (i + 1)) v := p.drop (i + 1)
  let P₂ : G.Walk (p.getVert i) u := (p.take i).reverse
  let q : G.Walk (p.getVert (i + 1)) u := P₁.append (Walk.cons hvw P₂)
  have hdisj : P₁.support.Disjoint P₂.support := fun z hz₁ hz₂ ↦ by
    obtain ⟨j₁, hj₁, hj₁L, h1⟩ := (mem_support_drop_iff p (by omega) z).mp hz₁
    rw [Walk.support_reverse, List.mem_reverse] at hz₂
    obtain ⟨j₂, hj₂, h2⟩ := (mem_support_take_iff p hik.le z).mp hz₂
    have := hp.getVert_injOn (by simp; omega) (by simp; omega) (h1.trans h2.symm); omega
  have hq_path : q.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hp.drop (i + 1), ?_, fun z hz₁ hz₂ ↦ hdisj hz₁ (by simpa using hz₂)⟩
    simpa [P₂] using hp.take i
  have hq_len : q.length = k := by
    simp only [q, P₁, P₂, Walk.length_append, Walk.drop_length, Walk.length_cons,
      Walk.length_reverse, Walk.take_length, Nat.min_eq_left hik.le]; omega
  exact hq_len ▸ le_edgeLongestPath_of_isPath hq_path (by simp [q])

private lemma lt_two_pow_of_two_le {m : ℕ} (hm : 2 ≤ m) : m + 1 < 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hm with h2 | hk
    · have hk1 : k = 1 := by omega
      subst hk1; norm_num
    · have := ih (by omega); have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ']; omega

private lemma two_pow_mul_descFactorial_le (d : ℕ) :
    ∀ {m : ℕ}, m ≤ d → 2 ^ m * d.descFactorial m ≤ (2 * d).descFactorial m
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := two_pow_mul_descFactorial_le d (by omega : m ≤ d)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    calc (2 ^ m * 2) * ((d - m) * d.descFactorial m)
        = (2 ^ m * d.descFactorial m) * (2 * (d - m)) := by ring
      _ ≤ (2 * d).descFactorial m * (2 * d - m) := Nat.mul_le_mul ih (by omega)
      _ = (2 * d - m) * (2 * d).descFactorial m := by ring

/-- Integer form of the strict local inequality comparing `choose d (t - 1)` against
`d * choose (k - 1) (t - 2) / choose t 2`. -/
theorem thm3_claim3_7_nat {t d k : ℕ} (ht : 3 ≤ t) (hd : 0 < d) (hdk : 2 * d ≤ k)
    (htk : t - 1 ≤ k) :
    t.choose 2 * d.choose (t - 1) < d * (k - 1).choose (t - 2) := by
  rcases lt_or_ge d (t - 1) with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]; exact Nat.mul_pos hd (Nat.choose_pos (by omega))
  · have hmul1 : t.choose 2 * 2 = t * (t - 1) := by
      rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self t).two_dvd
    have hmul2 : 2 * d * (2 * d - 1).choose (t - 2) = (t - 1) * (2 * d).choose (t - 1) := by
      have h := Nat.add_one_mul_choose_eq (2 * d - 1) (t - 2)
      rw [show 2 * d - 1 + 1 = 2 * d by omega, show t - 2 + 1 = t - 1 by omega] at h; linarith
    let m : ℕ := t - 1
    have hdesc_lt : (m + 1) * d.descFactorial m < (2 * d).descFactorial m :=
      (Nat.mul_lt_mul_of_pos_right (lt_two_pow_of_two_le (by omega))
        (Nat.descFactorial_pos.mpr hge)).trans_le (two_pow_mul_descFactorial_le d hge)
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      at hdesc_lt
    have hlt_choose : t * d.choose (t - 1) < (2 * d).choose (t - 1) := by
      have h1 : m.factorial * (t * d.choose m) < m.factorial * (2 * d).choose m := by
        simpa [show t = m + 1 by omega, mul_left_comm, mul_assoc] using hdesc_lt
      exact Nat.lt_of_mul_lt_mul_left h1
    have h2lt : 2 * (t.choose 2 * d.choose (t - 1)) < 2 * (d * (k - 1).choose (t - 2)) := by
      calc 2 * (t.choose 2 * d.choose (t - 1))
          = (t - 1) * (t * d.choose (t - 1)) := by rw [← mul_assoc, mul_comm 2, hmul1]; ring
        _ < (t - 1) * (2 * d).choose (t - 1) := Nat.mul_lt_mul_of_pos_left hlt_choose (by omega)
        _ = 2 * d * (2 * d - 1).choose (t - 2) := hmul2.symm
        _ ≤ 2 * d * (k - 1).choose (t - 2) :=
            Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
        _ = 2 * (d * (k - 1).choose (t - 2)) := by ring
    omega

/-- Strict local inequality comparing `(d.choose (t - 1) : ℝ)` against
`(d : ℝ) / (t.choose 2 : ℝ) * ((k - 1).choose (t - 2) : ℝ)`. -/
theorem thm3_claim3_7 {t d k : ℕ} (ht : 3 ≤ t) (hd : 0 < d) (hdk : 2 * d ≤ k)
    (htk : t - 1 ≤ k) :
    (d.choose (t - 1) : ℝ) < (d : ℝ) / (t.choose 2 : ℝ) * ((k - 1).choose (t - 2) : ℝ) := by
  have hnat : ((t.choose 2 * d.choose (t - 1) : ℕ) : ℝ) <
      ((d * (k - 1).choose (t - 2) : ℕ) : ℝ) := Nat.cast_lt.mpr (thm3_claim3_7_nat ht hd hdk htk)
  push_cast at hnat
  rw [div_mul_eq_mul_div, lt_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]; linarith

end InductiveClaims

/-! ### 4. Localized Path-Length Clique Theorem -/

section PathLengthLocalization

variable {V : Type*}

private lemma choose_eq_choose_iff_of_le_path {k w n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hwn : w ≤ n) :
    w.choose k = n.choose k ↔ w = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  have hlt : w < n := lt_of_le_of_ne hwn hne
  rcases lt_or_ge w k with hwk | hkw
  · rw [Nat.choose_eq_zero_of_lt hwk] at h; exact absurd h.symm (Nat.ne_of_gt (Nat.choose_pos hkn))
  · have hsucc : (w + 1).choose k = w.choose (k - 1) + w.choose k := by
      rw [← show k - 1 + 1 = k by omega]; exact Nat.choose_succ_succ w (k - 1)
    have hpos : 0 < w.choose (k - 1) := Nat.choose_pos (by omega)
    have hle : (w + 1).choose k ≤ n.choose k := Nat.choose_le_choose k (by omega)
    omega

private lemma sum_edgeFinset_eq_sum_connectedComponent [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C.supp] (f : Sym2 V → ℝ) :
    ∑ e ∈ G.edgeFinset, f e =
      ∑ C : G.ConnectedComponent, ∑ e ∈ (G.induce C.supp).edgeFinset, f (e.map Subtype.val) := by
  classical
  have h1 :
      (∑ p : (Σ C : G.ConnectedComponent,
          {e : Sym2 C.supp // e ∈ (G.induce C.supp).edgeFinset}),
          f (p.2.1.map Subtype.val)) =
        ∑ C : G.ConnectedComponent,
          ∑ e ∈ (G.induce C.supp).edgeFinset, f (e.map Subtype.val) := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun C _ ↦
      Finset.sum_coe_sort (G.induce C.supp).edgeFinset (fun e ↦ f (e.map Subtype.val))
  rw [← h1]
  refine (Finset.sum_bij (fun p _ ↦ p.2.1.map Subtype.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · rintro ⟨C, ⟨e, he⟩⟩ _
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ u v => exact G.mem_edgeFinset.mpr he
  · rintro ⟨C₁, ⟨e₁, he₁⟩⟩ _ ⟨C₂, ⟨e₂, he₂⟩⟩ _ heq
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    have hC : C₁ = C₂ := by
      rcases heq with ⟨hu, _⟩ | ⟨hu, _⟩
      · exact ConnectedComponent.eq_of_common_vertex u₁.2 (hu ▸ u₂.2)
      · exact ConnectedComponent.eq_of_common_vertex u₁.2 (hu ▸ v₂.2)
    subst hC
    have hee : s(u₁, v₁) = s(u₂, v₂) := Sym2.eq_iff.mpr (by
      rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩
      · exact Or.inr ⟨Subtype.ext hu, Subtype.ext hv⟩)
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hee))
  · intro e he
    rw [G.mem_edgeFinset] at he
    induction e using Sym2.ind with | _ u v =>
    let C := G.connectedComponentMk u
    exact ⟨⟨C, ⟨s(⟨u, rfl⟩, ⟨v, C.mem_supp_of_adj_mem_supp rfl he⟩),
      (G.induce C.supp).mem_edgeFinset.mpr he⟩⟩, Finset.mem_univ _, rfl⟩

private lemma cliqueCount_eq_induce_ne_add_vertexCliqueCount [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (t : ℕ) :
    cliqueCount G t =
      cliqueCount (G.induce {y : V | y ≠ x}) t + vertexCliqueCount G x t := by
  classical
  rw [cliqueCount_def, cliqueCount_def, vertexCliqueCount_def,
    ← Finset.card_filter_add_card_filter_not (s := G.cliqueFinset t) (p := fun K ↦ x ∈ K),
    add_comm (#((G.cliqueFinset t).filter (x ∈ ·)))]
  congr 1
  refine (Finset.card_bij (fun K _ ↦ K.map (Function.Embedding.subtype _)) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_).symm
  · intro K hK
    rw [mem_cliqueFinset_iff, isNClique_induce_iff] at hK
    refine Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr hK, fun hx ↦ ?_⟩
    rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, _, hyx⟩; exact hy hyx
  · intro K hK
    rw [Finset.mem_filter, mem_cliqueFinset_iff] at hK
    let S : Finset {y : V | y ≠ x} := K.subtype (· ≠ x)
    have hmap : S.map (Function.Embedding.subtype _) = K := by
      ext y
      simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right, S]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨fun hyx ↦ hK.2 (hyx ▸ hy), hy⟩⟩
    exact ⟨S, by rw [mem_cliqueFinset_iff, isNClique_induce_iff, hmap]; exact hK.1, hmap⟩

private lemma sum_edgeFinset_split_vertex [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (f : Sym2 V → ℝ) :
    ∑ e ∈ G.edgeFinset, f e =
      (∑ e ∈ (G.induce {y : V | y ≠ x}).edgeFinset, f (e.map Subtype.val)) +
        ∑ e ∈ G.edgeFinset.filter (x ∈ ·), f e := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s := G.edgeFinset) (p := fun e ↦ x ∈ e), add_comm]
  congr 1
  refine (Finset.sum_bij (fun e _ ↦ e.map Subtype.val) ?_
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_ (fun _ _ ↦ rfl)).symm
  · intro e he; rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
    refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he, ?_⟩
    simp only [Sym2.map_mk, Sym2.mem_iff, not_or]; exact ⟨a.2.symm, b.2.symm⟩
  · intro e he; rw [Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
    exact ⟨s(⟨a, fun h ↦ he.2 (by simp [h])⟩, ⟨b, fun h ↦ he.2 (by simp [h])⟩),
      mem_edgeFinset.mpr he.1, rfl⟩

private lemma cliqueCount_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    cliqueCount G 2 = G.edgeFinset.card := by
  have h := sum_edgeFinset_cliqueCount_commonNeighbors G le_rfl
  have hzero : ∀ e ∈ G.edgeFinset,
      cliqueCount (G.induce (edgeCommonNeighbors G e : Set V)) 0 = 1 := fun e _ ↦ by
    rw [cliqueCount_def]
    have hs : (G.induce (edgeCommonNeighbors G e : Set V)).cliqueFinset 0 = {∅} := by
      ext s
      simp only [mem_cliqueFinset_iff, isNClique_iff, Finset.card_eq_zero, Finset.mem_singleton]
      exact ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨h0 ▸ by simp, h0⟩⟩
    rw [hs, Finset.card_singleton]
  simp only [Nat.choose_self, one_mul, Nat.sub_self] at h
  rwa [Finset.sum_congr rfl hzero, Finset.sum_const, smul_eq_mul, mul_one] at h

private lemma isComponentCliques_of_connected_forall_edgeWeight_eq [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeSet)
    (hw : ∀ e ∈ G.edgeFinset, edgeWeight G e = Fintype.card V - 2) :
    G = ⊤ := by
  classical
  have hadj_all : ∀ {a b : V}, G.Adj a b → ∀ z : V, z ≠ a → G.Adj a z := fun {a b} hab z hza ↦ by
    by_cases hzb : z = b
    · exact hzb ▸ hab
    · have hwe : edgeWeight G s(a, b) = Fintype.card V - 2 := hw s(a, b) (G.mem_edgeFinset.mpr hab)
      let S : Finset V := insert a (insert b (edgeCommonNeighbors G s(a, b)))
      have ha : a ∉ insert b (edgeCommonNeighbors G s(a, b)) := by
        simp only [Finset.mem_insert, edgeCommonNeighbors_mk, Finset.mem_filter, Finset.mem_univ,
          true_and, not_or]
        exact ⟨hab.ne, fun h ↦ G.loopless.irrefl a h.1⟩
      have hb : b ∉ edgeCommonNeighbors G s(a, b) := by
        simp only [edgeCommonNeighbors_mk, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h ↦ G.loopless.irrefl b h.2
      have hcard : S.card = Fintype.card V := by
        have h2 : 2 ≤ Fintype.card V := by
          have : ({a, b} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
          simpa [Finset.card_pair hab.ne, Finset.card_univ] using Finset.card_le_card this
        dsimp only [S]
        rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, ← edgeWeight_def, hwe]
        omega
      have hzS : z ∈ S := (Finset.eq_of_subset_of_card_le (Finset.subset_univ S) hcard.ge) ▸
        Finset.mem_univ z
      simp only [S, Finset.mem_insert, hza, hzb, false_or, edgeCommonNeighbors_mk,
        Finset.mem_filter, Finset.mem_univ, true_and] at hzS
      exact hzS.1
  induction e₀ using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he₀
  rw [eq_top_iff_forall_ne_adj]
  intro a b hab
  by_cases hau : a = u
  · subst hau; exact hadj_all huv b hab.symm
  · exact hadj_all (hadj_all huv a hau).symm b hab.symm

private noncomputable def topIsoFin {W : Type*} [Fintype W] {G : SimpleGraph W}
    (htop : G = ⊤) {n : ℕ} (hn : Fintype.card W = n) :
    G ≃g (⊤ : SimpleGraph (Fin n)) :=
  let e := Fintype.equivFinOfCardEq hn
  { toEquiv := e
    map_rel_iff' := fun {a b} ↦ by rw [htop, top_adj, top_adj, e.injective.ne_iff] }

private lemma edgeLongestPath_eq_card_sub_one_of_top [Fintype V] {G : SimpleGraph V}
    (htop : G = ⊤) (h3 : 3 ≤ Fintype.card V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    edgeLongestPath G e = Fintype.card V - 1 := by
  let iso := topIsoFin htop rfl
  have hham : (⊤ : SimpleGraph (Fin (Fintype.card V))).IsHamiltonian :=
    isHamiltonian_top (by simpa using h3)
  have hnt : Nontrivial (Fin (Fintype.card V)) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_fin]; omega
  obtain ⟨c_top, hc_top⟩ := hham.exists_isHamiltonianCycle ⟨0, by omega⟩
  let c : G.Walk (iso.symm ⟨0, by omega⟩) (iso.symm ⟨0, by omega⟩) := c_top.map iso.symm.toHom
  have hc : c.IsCycle := hc_top.isCycle.map iso.symm.injective
  exact hamiltonian_cycle_edgeLongestPath hc (fun w ↦ by
    rw [Walk.support_map, List.mem_map]; exact ⟨iso w, hc_top.mem_support _, by simp⟩) he

private lemma thm3_eq_of_isComponentCliques_and_ge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t)
    (hge : ∀ e ∈ G.edgeSet, t - 1 ≤ edgeLongestPath G e)
    (hcomp : IsComponentCliques G) :
    (cliqueCount G t : ℝ) =
      (1 / (t.choose 2 : ℝ)) *
        ∑ e ∈ G.edgeFinset, ((edgeLongestPath G e - 1).choose (t - 2) : ℝ) := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have htop : ∀ C : G.ConnectedComponent, G.induce C.supp = ⊤ :=
    (isComponentCliques_iff_induce_eq_top G).mp hcomp
  have hcl_sum : cliqueCount G t = ∑ C : G.ConnectedComponent, (Fintype.card C.supp).choose t := by
    rw [cliqueCount_eq_sum_connectedComponent G (by omega : 1 ≤ t)]
    exact Finset.sum_congr rfl fun C _ ↦ by
      rw [cliqueCount_iso_congr (topIsoFin (htop C) rfl) t, cliqueCount_top_fin]
  have hedge_sum :
      ∑ e ∈ G.edgeFinset, ((edgeLongestPath G e - 1).choose (t - 2) : ℝ) =
        ∑ C : G.ConnectedComponent, ((Fintype.card C.supp).choose 2 : ℝ) *
          (((Fintype.card C.supp - 2).choose (t - 2)) : ℝ) := by
    rw [sum_edgeFinset_eq_sum_connectedComponent G
      (fun e ↦ ((edgeLongestPath G e - 1).choose (t - 2) : ℝ))]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have hterm : ∀ e ∈ (G.induce C.supp).edgeFinset,
        ((edgeLongestPath G (e.map Subtype.val) - 1).choose (t - 2) : ℝ) =
          (((Fintype.card C.supp - 2).choose (t - 2)) : ℝ) := fun e he ↦ by
      rw [← edgeLongestPath_induce_connectedComponent G C (mem_edgeFinset.mp he)]
      have h3 : 3 ≤ Fintype.card C.supp := by
        have hlen := hge (e.map Subtype.val) (by
          induction e using Sym2.ind with | _ a b => exact (mem_edgeFinset.mp he : G.Adj a.1 b.1))
        rw [← edgeLongestPath_induce_connectedComponent G C (mem_edgeFinset.mp he)] at hlen
        have hlt := edgeLongestPath_le_card_sub_one (G.induce C.supp) e; omega
      rw [edgeLongestPath_eq_card_sub_one_of_top (htop C) h3 (mem_edgeFinset.mp he),
        show Fintype.card C.supp - 1 - 1 = Fintype.card C.supp - 2 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      edgeFinset_inj.mpr (htop C), card_edgeFinset_top_eq_card_choose_two]
  rw [hcl_sum, hedge_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rcases Nat.lt_or_ge (Fintype.card C.supp) 2 with hlt | hge2
  · rw [Nat.choose_eq_zero_of_lt (by omega : Fintype.card C.supp < t),
      Nat.choose_eq_zero_of_lt hlt]; simp
  · have hdiv := choose_add_two_div_choose_two (by omega : 2 ≤ t) (Fintype.card C.supp - 2)
    rw [show Fintype.card C.supp - 2 + 2 = Fintype.card C.supp by omega] at hdiv
    have hc2 : ((Fintype.card C.supp).choose 2 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hge2))
    rw [div_eq_iff hc2] at hdiv; linarith

private lemma thm3_aux_connected_cycle [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {t k : ℕ} (ht : 3 ≤ t) (hconn : H.Connected)
    (hgeH : ∀ e ∈ H.edgeSet, t - 1 ≤ edgeLongestPath H e) {e₀ : Sym2 V} (he₀ : e₀ ∈ H.edgeFinset)
    (hmax : ∀ ⦃a b : V⦄ (q : H.Walk a b), q.IsPath → q.length ≤ k)
    {a : V} {c : H.Walk a a} (hc : c.IsCycle) (hclen : c.length = k + 1) :
    ((cliqueCount H t : ℝ) ≤
      (1 / (t.choose 2 : ℝ)) *
        ∑ e ∈ H.edgeFinset, ((edgeLongestPath H e - 1).choose (t - 2) : ℝ)) ∧
    (((cliqueCount H t : ℝ) =
      (1 / (t.choose 2 : ℝ)) *
        ∑ e ∈ H.edgeFinset, ((edgeLongestPath H e - 1).choose (t - 2) : ℝ)) ↔
      IsComponentCliques H) := by
  obtain ⟨hall, hcardV⟩ := thm3_cl3_4 hconn hmax hc hclen
  have hedge_lp : ∀ e ∈ H.edgeFinset, edgeLongestPath H e = Fintype.card V - 1 :=
    fun e he ↦ hamiltonian_cycle_edgeLongestPath hc hall (H.mem_edgeFinset.mp he)
  have hthm1 := (thm1_ineq H (by omega : 2 ≤ t)).1.trans_eq (thm1_ineq H (by omega : 2 ≤ t)).2
  have hw_le : ∀ e ∈ H.edgeFinset, edgeWeight H e ≤ Fintype.card V - 2 := fun e he ↦ by
    induction e using Sym2.ind with | _ x y =>
    have hxy : H.Adj x y := H.mem_edgeFinset.mp he
    let S : Finset V := insert x (insert y (edgeCommonNeighbors H s(x, y)))
    have hx : x ∉ insert y (edgeCommonNeighbors H s(x, y)) := by
      simp only [Finset.mem_insert, edgeCommonNeighbors_mk, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or]; exact ⟨hxy.ne, fun h ↦ H.loopless.irrefl x h.1⟩
    have hy : y ∉ edgeCommonNeighbors H s(x, y) := by
      simp only [edgeCommonNeighbors_mk, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h ↦ H.loopless.irrefl y h.2
    have hcard_S : S.card = edgeWeight H s(x, y) + 2 := by
      dsimp only [S]; rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy,
        ← edgeWeight_def]
    have hle := Finset.card_le_univ S; omega
  have hsum_le :
      ∑ e ∈ H.edgeFinset, ((edgeWeight H e).choose (t - 2) : ℝ) ≤
        ∑ e ∈ H.edgeFinset, ((edgeLongestPath H e - 1).choose (t - 2) : ℝ) :=
    Finset.sum_le_sum fun e he ↦ by
      rw [hedge_lp e he]
      exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by have := hw_le e he; omega))
  have ht2_pos : (0 : ℝ) < 1 / (t.choose 2 : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  refine ⟨hthm1.trans (mul_le_mul_of_nonneg_left hsum_le ht2_pos.le), ⟨fun hEq ↦ ?_,
    fun hcomp ↦ thm3_eq_of_isComponentCliques_and_ge H ht hgeH hcomp⟩⟩
  have hsum_eqR := le_antisymm (mul_le_mul_of_nonneg_left hsum_le ht2_pos.le) (hEq ▸ hthm1)
  have hrew : ∑ e ∈ H.edgeFinset, ((edgeLongestPath H e - 1).choose (t - 2) : ℝ) =
      ∑ e ∈ H.edgeFinset, (((Fintype.card V - 2).choose (t - 2)) : ℝ) :=
    Finset.sum_congr rfl fun e he ↦ by
      rw [hedge_lp e he, show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega]
  have hsum_nat : ∑ e ∈ H.edgeFinset, (edgeWeight H e).choose (t - 2) =
      ∑ _e ∈ H.edgeFinset, (Fintype.card V - 2).choose (t - 2) := by
    exact_mod_cast hrew ▸ mul_left_cancel₀ ht2_pos.ne' hsum_eqR
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le
    (fun e he ↦ Nat.choose_le_choose _ (hw_le e he))).mp hsum_nat
  have hge0 := hgeH e₀ (H.mem_edgeFinset.mp he₀); have hlp0 := hedge_lp e₀ he₀
  have hwe_eq : ∀ e ∈ H.edgeFinset, edgeWeight H e = Fintype.card V - 2 := fun e he ↦
    (choose_eq_choose_iff_of_le_path (by omega) (by omega) (hw_le e he)).mp (hterm_eq e he)
  have htop :=
    isComponentCliques_of_connected_forall_edgeWeight_eq H (H.mem_edgeFinset.mp he₀) hwe_eq
  exact (isComponentCliques_iff_induce_eq_top H).mpr fun C ↦ by ext ⟨x, _⟩ ⟨y, _⟩; simp [htop]

private lemma thm3_aux_connected_no_cycle [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {t k : ℕ} (ht : 3 ≤ t) (hk_ge : t - 1 ≤ k)
    (hgeH : ∀ e ∈ H.edgeSet, t - 1 ≤ edgeLongestPath H e) {u v : V} {p : H.Walk u v}
    (hp : p.IsPath) (hplen : p.length = k)
    (hmax : ∀ ⦃a b : V⦄ (q : H.Walk a b), q.IsPath → q.length ≤ k)
    (hcyc : ¬ ∃ (a : V) (c : H.Walk a a), c.IsCycle ∧ c.length = k + 1)
    (hih_fn : ∀ (x : V),
      (cliqueCount (H.induce {z : V | z ≠ x}) t : ℝ) ≤
        (1 / (t.choose 2 : ℝ)) *
          ∑ e ∈ (H.induce {z : V | z ≠ x}).edgeFinset,
            ((edgeLongestPath (H.induce {z : V | z ≠ x}) e - 1).choose (t - 2) : ℝ)) :
    ((cliqueCount H t : ℝ) ≤
      (1 / (t.choose 2 : ℝ)) *
        ∑ e ∈ H.edgeFinset, ((edgeLongestPath H e - 1).choose (t - 2) : ℝ)) ∧
    (((cliqueCount H t : ℝ) =
      (1 / (t.choose 2 : ℝ)) *
        ∑ e ∈ H.edgeFinset, ((edgeLongestPath H e - 1).choose (t - 2) : ℝ)) ↔
      IsComponentCliques H) := by
  have hk2 : 2 ≤ k := by omega
  have hlight := (thm3_light hp hk2 hplen hmax fun a c hc hcl ↦ hcyc ⟨a, c, hc, hcl⟩).1
  obtain ⟨x, y, p_x, hp_x, hplen_x, hx_deg, hx_pos⟩ :
      ∃ (x y : V) (p_x : H.Walk y x), p_x.IsPath ∧ p_x.length = k ∧
        2 * H.degree x ≤ k ∧ 0 < H.degree x := by
    by_cases hduv : H.degree u ≤ H.degree v
    · exact ⟨u, v, p.reverse, hp.reverse, by simpa using hplen, by omega,
        (H.degree_pos_iff_exists_adj u).mpr ⟨p.snd,
          p.adj_snd (fun hnil ↦ by rw [hnil.length_eq_zero] at hplen; omega)⟩⟩
    · exact ⟨v, u, p, hp, hplen, by omega, (H.degree_pos_iff_exists_adj v).mpr
        ⟨p.penultimate, (p.adj_penultimate
          (fun hnil ↦ by rw [hnil.length_eq_zero] at hplen; omega)).symm⟩⟩
  have hcl_x : ∀ e ∈ H.edgeFinset.filter (x ∈ ·), edgeLongestPath H e = k := fun e he ↦
    thm3_claim3_6 hp_x hplen_x hmax
      ⟨H.mem_edgeFinset.mp (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  let H' := H.induce {z : V | z ≠ x}
  have hlp_le : ∀ e ∈ H'.edgeFinset,
      edgeLongestPath H' e ≤ edgeLongestPath H (e.map Subtype.val) := fun e _ ↦ by
    refine csSup_le' ?_; rintro m ⟨a, b, q, hq, heq, rfl⟩
    have he_map : e.map Subtype.val ∈ (q.map (Embedding.induce _).toHom).edges := by
      rw [Walk.edges_map]; exact List.mem_map.mpr ⟨e, heq, rfl⟩
    exact (Walk.length_map _ _).symm ▸
      le_edgeLongestPath_of_isPath (hq.map Subtype.val_injective) he_map
  have hsum_H' :
      ∑ e ∈ H'.edgeFinset, ((edgeLongestPath H' e - 1).choose (t - 2) : ℝ) ≤
        ∑ e ∈ H'.edgeFinset, ((edgeLongestPath H (e.map Subtype.val) - 1).choose (t - 2) : ℝ) :=
    Finset.sum_le_sum fun e he ↦
      Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le_sub_right (hlp_le e he) 1))
  have hcl_split : (cliqueCount H t : ℝ) ≤
      (cliqueCount H' t : ℝ) + ((H.degree x).choose (t - 1) : ℝ) := by
    exact_mod_cast (cliqueCount_eq_induce_ne_add_vertexCliqueCount H x t).trans_le
      (Nat.add_le_add_left (vertexCliqueCount_le_choose H x (by omega : 1 ≤ t)) _)
  have hsum_inc :
      ∑ e ∈ H.edgeFinset.filter (x ∈ ·), ((edgeLongestPath H e - 1).choose (t - 2) : ℝ) =
        (H.degree x : ℝ) * ((k - 1).choose (t - 2) : ℝ) := by
    rw [Finset.sum_congr rfl fun e he ↦ by rw [hcl_x e he], Finset.sum_const,
      ← H.card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, nsmul_eq_mul]
  have hsplit := sum_edgeFinset_split_vertex H x
    (fun e ↦ ((edgeLongestPath H e - 1).choose (t - 2) : ℝ))
  have ht2_pos : (0 : ℝ) ≤ 1 / (t.choose 2 : ℝ) := by positivity
  have hstrict :
      (cliqueCount H t : ℝ) <
        (1 / (t.choose 2 : ℝ)) *
          ∑ e ∈ H.edgeFinset, ((edgeLongestPath H e - 1).choose (t - 2) : ℝ) := by
    calc (cliqueCount H t : ℝ)
        ≤ (cliqueCount H' t : ℝ) + ((H.degree x).choose (t - 1) : ℝ) := hcl_split
      _ < (1 / (t.choose 2 : ℝ)) *
            ∑ e ∈ H'.edgeFinset, ((edgeLongestPath H' e - 1).choose (t - 2) : ℝ) +
          (H.degree x : ℝ) / (t.choose 2 : ℝ) * ((k - 1).choose (t - 2) : ℝ) :=
          add_lt_add_of_le_of_lt (hih_fn x) (thm3_claim3_7 ht hx_pos hx_deg hk_ge)
      _ ≤ (1 / (t.choose 2 : ℝ)) *
            ∑ e ∈ H'.edgeFinset,
              ((edgeLongestPath H (e.map Subtype.val) - 1).choose (t - 2) : ℝ) +
          (1 / (t.choose 2 : ℝ)) * ((H.degree x : ℝ) * ((k - 1).choose (t - 2) : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hsum_H' ht2_pos
          have hdiv : (H.degree x : ℝ) / (t.choose 2 : ℝ) * ((k - 1).choose (t - 2) : ℝ) =
              (1 / (t.choose 2 : ℝ)) * ((H.degree x : ℝ) * ((k - 1).choose (t - 2) : ℝ)) := by ring
          linarith
      _ = (1 / (t.choose 2 : ℝ)) *
            ∑ e ∈ H.edgeFinset, ((edgeLongestPath H e - 1).choose (t - 2) : ℝ) := by
          rw [hsplit, hsum_inc]; ring
  exact ⟨hstrict.le, ⟨fun hEq ↦ (hstrict.ne hEq).elim, fun hcomp ↦
    (hstrict.ne (thm3_eq_of_isComponentCliques_and_ge H ht hgeH hcomp)).elim⟩⟩

private lemma thm3_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {t : ℕ}, 3 ≤ t → Fintype.card V = n →
      ((cliqueCount G t : ℝ) ≤
        (1 / (t.choose 2 : ℝ)) *
          ∑ e ∈ G.edgeFinset, ((edgeLongestPath G e - 1).choose (t - 2) : ℝ)) ∧
      (((cliqueCount G t : ℝ) =
        (1 / (t.choose 2 : ℝ)) *
          ∑ e ∈ G.edgeFinset, ((edgeLongestPath G e - 1).choose (t - 2) : ℝ)) ↔
        IsComponentCliques (G.deleteEdges
          {e | e ∈ G.edgeSet ∧ edgeLongestPath G e + 1 < t})) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ G _ t ht hn
    classical
    let Z : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ edgeLongestPath G e + 1 < t}
    let H : SimpleGraph V := G.deleteEdges Z
    obtain ⟨hclZ, hsumZ⟩ := lem3_reduction G (by omega : 2 ≤ t)
    have hsumZR :
        ∑ e ∈ H.edgeFinset, ((edgeLongestPath H e - 1).choose (t - 2) : ℝ) =
          ∑ e ∈ G.edgeFinset, ((edgeLongestPath G e - 1).choose (t - 2) : ℝ) := by
      exact_mod_cast hsumZ
    have hgeH : ∀ e ∈ H.edgeSet, t - 1 ≤ edgeLongestPath H e := lem3_edgeLongestPath_ge G t
    suffices hsuff :
        ((cliqueCount H t : ℝ) ≤
          (1 / (t.choose 2 : ℝ)) *
            ∑ e ∈ H.edgeFinset, ((edgeLongestPath H e - 1).choose (t - 2) : ℝ)) ∧
        (((cliqueCount H t : ℝ) =
          (1 / (t.choose 2 : ℝ)) *
            ∑ e ∈ H.edgeFinset, ((edgeLongestPath H e - 1).choose (t - 2) : ℝ)) ↔
          IsComponentCliques H) by
      dsimp only [H, Z] at hsumZR hsuff
      exact ⟨by rw [← hclZ, ← hsumZR]; exact hsuff.1, by rw [← hclZ, ← hsumZR]; exact hsuff.2⟩
    by_cases hne : Nonempty V
    · by_cases hconn : H.Connected
      · by_cases hE : H.edgeFinset.Nonempty
        · obtain ⟨e₀, he₀, hmax_e⟩ := Finset.exists_max_image H.edgeFinset (edgeLongestPath H) hE
          let k : ℕ := edgeLongestPath H e₀
          have hk_ge : t - 1 ≤ k := hgeH e₀ (H.mem_edgeFinset.mp he₀)
          obtain ⟨u, v, p, hp, _, hplen⟩ :=
            exists_isPath_length_eq_edgeLongestPath (H.mem_edgeFinset.mp he₀)
          have hmax : ∀ ⦃a b : V⦄ (q : H.Walk a b), q.IsPath → q.length ≤ k := fun a b q hq ↦ by
            by_cases hq0 : q.length = 0
            · omega
            · have hqne : q.edges ≠ [] := fun hemp ↦ by
                have := congrArg List.length hemp
                rw [q.length_edges, List.length_nil] at this; omega
              obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil q.edges hqne
              exact (le_edgeLongestPath_of_isPath hq he').trans
                (hmax_e e' (H.mem_edgeFinset.mpr (q.edges_subset_edgeSet he')))
          by_cases hcyc : ∃ (a : V) (c : H.Walk a a), c.IsCycle ∧ c.length = k + 1
          · obtain ⟨a, c, hc, hclen⟩ := hcyc
            exact thm3_aux_connected_cycle H ht hconn hgeH he₀ hmax hc hclen
          · exact thm3_aux_connected_no_cycle H ht hk_ge hgeH hp hplen hmax hcyc fun x ↦ by
              have hcard' : Fintype.card {z : V | z ≠ x} = n - 1 := by
                rw [Fintype.card_of_subtype (Finset.univ.erase x) (by simp),
                  Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hn]
              have hn_pos : 1 ≤ n := hn ▸ Fintype.card_pos
              exact (ih (n - 1) (by omega) (H.induce {z : V | z ≠ x}) ht hcard').1
        · rw [Finset.not_nonempty_iff_eq_empty] at hE
          have hbot : H = ⊥ := by rw [← edgeSet_eq_empty, ← H.coe_edgeFinset, hE, coe_empty]
          have hsub : Subsingleton V := ⟨fun x y ↦ by
            obtain ⟨w⟩ := hconn.preconnected x y
            cases w with | nil => rfl | cons hadj _ => rw [hbot] at hadj; exact hadj.elim⟩
          have hcl0 : cliqueCount H t = 0 := cliqueCount_eq_zero_of_card_lt H
            (Nat.lt_of_le_of_lt (Fintype.card_le_one_iff_subsingleton.mpr hsub) (by omega))
          have hcomp : IsComponentCliques H :=
            fun _ u _ v _ huv ↦ (huv (Subsingleton.elim u v)).elim
          simp [hE, hcl0, hcomp]
      · have hnotpre : ¬ H.Preconnected := fun hp ↦ hconn ⟨hp⟩
        unfold Preconnected at hnotpre; push Not at hnotpre
        obtain ⟨x, y, hxy⟩ := hnotpre
        have : Fintype H.ConnectedComponent := Fintype.ofFinite _
        have hcomp_lt : ∀ C : H.ConnectedComponent, Fintype.card C.supp < n := fun C ↦ by
          by_cases hxC : x ∈ C.supp
          · exact hn ▸ Fintype.card_subtype_lt (x := y) fun hyC ↦
              hxy (C.reachable_of_mem_supp hxC hyC)
          · exact hn ▸ Fintype.card_subtype_lt (x := x) hxC
        have hihC : ∀ C : H.ConnectedComponent,
            ((cliqueCount (H.induce C.supp) t : ℝ) ≤ (1 / (t.choose 2 : ℝ)) *
              ∑ e ∈ (H.induce C.supp).edgeFinset,
                ((edgeLongestPath (H.induce C.supp) e - 1).choose (t - 2) : ℝ)) ∧
            (((cliqueCount (H.induce C.supp) t : ℝ) = (1 / (t.choose 2 : ℝ)) *
              ∑ e ∈ (H.induce C.supp).edgeFinset,
                ((edgeLongestPath (H.induce C.supp) e - 1).choose (t - 2) : ℝ)) ↔
              IsComponentCliques (H.induce C.supp)) := fun C ↦ by
          have ihC := ih (Fintype.card C.supp) (hcomp_lt C) (H.induce C.supp) ht rfl
          have hZC_empty : {e | e ∈ (H.induce C.supp).edgeSet ∧
              edgeLongestPath (H.induce C.supp) e + 1 < t} = ∅ := by
            ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro he hlt
            have hgeC := hgeH (e.map Subtype.val) (by
              induction e using Sym2.ind with | _ a b => exact he)
            rw [edgeLongestPath_induce_connectedComponent H C he] at hlt; omega
          rwa [hZC_empty, deleteEdges_empty] at ihC
        have hsum_comp :
            ∑ e ∈ H.edgeFinset, ((edgeLongestPath H e - 1).choose (t - 2) : ℝ) =
              ∑ C : H.ConnectedComponent, ∑ e ∈ (H.induce C.supp).edgeFinset,
                ((edgeLongestPath (H.induce C.supp) e - 1).choose (t - 2) : ℝ) := by
          rw [sum_edgeFinset_eq_sum_connectedComponent H _]
          refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
          rw [edgeLongestPath_induce_connectedComponent H C (mem_edgeFinset.mp he)]
        rw [cliqueCount_eq_sum_connectedComponent H (by omega : 1 ≤ t), Nat.cast_sum,
          hsum_comp, Finset.mul_sum]
        refine ⟨Finset.sum_le_sum fun C _ ↦ (hihC C).1, ?_⟩
        rw [Finset.sum_eq_sum_iff_of_le (fun C _ ↦ (hihC C).1)]
        have hcomp_iff : (∀ C : H.ConnectedComponent, IsComponentCliques (H.induce C.supp)) ↔
            IsComponentCliques H := by
          refine ⟨fun h C u hu v hv huv ↦ ?_, fun h C C' u hu v hv huv ↦
            h C u.1 u.2 v.1 v.2 (fun heq ↦ huv (Subtype.ext heq))⟩
          obtain ⟨w⟩ := C.connected_toSimpleGraph.preconnected ⟨u, hu⟩ ⟨v, hv⟩
          exact h C ((H.induce C.supp).connectedComponentMk ⟨u, hu⟩) ⟨u, hu⟩ rfl ⟨v, hv⟩
            (ConnectedComponent.eq.mpr ⟨w⟩).symm (fun heq ↦ huv (congrArg Subtype.val heq))
        rw [← hcomp_iff]
        exact (by simp : (∀ C ∈ (Finset.univ : Finset H.ConnectedComponent), _) ↔ _).trans
          (forall_congr' fun C ↦ (hihC C).2)
    · have : IsEmpty V := not_nonempty_iff.mp hne
      have hE : H.edgeFinset = ∅ := by
        ext e; induction e using Sym2.ind with | _ a _ => exact isEmptyElim a
      have hcl0 : cliqueCount H t = 0 := cliqueCount_eq_zero_of_card_lt H (by simp; omega)
      have hcomp : IsComponentCliques H := fun _ u ↦ isEmptyElim u
      simp [hE, hcl0, hcomp]

/-- Path-length localized clique inequality for `2 ≤ t`:
`N(G, K_t) ≤ ∑ e ∈ E(G), choose (p(e) + 1) t / choose (p(e) + 1) 2 = (1 / choose t 2) * ∑ ...`. -/
theorem thm3_ineq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) :
    ((cliqueCount G t : ℝ) ≤
      ∑ e ∈ G.edgeFinset,
        ((edgeLongestPath G e + 1).choose t : ℝ) / ((edgeLongestPath G e + 1).choose 2 : ℝ)) ∧
    (∑ e ∈ G.edgeFinset,
        ((edgeLongestPath G e + 1).choose t : ℝ) / ((edgeLongestPath G e + 1).choose 2 : ℝ) =
      (1 / (t.choose 2 : ℝ)) *
        ∑ e ∈ G.edgeFinset, ((edgeLongestPath G e - 1).choose (t - 2) : ℝ)) := by
  have hsum := sum_edgeFinset_choose_add_one_div_choose_two G ht
  refine ⟨?_, hsum⟩
  rw [hsum]
  rcases eq_or_lt_of_le ht with rfl | ht3
  · rw [cliqueCount_two]; simp
  · exact (thm3_aux (Fintype.card V) G ht3 rfl).1

/-- Path-length localized clique bound with exact equality characterization for `2 ≤ t`:
equality always holds for `t = 2`, and for `3 ≤ t` holds iff every connected component of
`G.deleteEdges {e | e ∈ G.edgeSet ∧ edgeLongestPath G e + 1 < t}` is a clique. -/
theorem thm3 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) :
    ((cliqueCount G t : ℝ) ≤
      ∑ e ∈ G.edgeFinset,
        ((edgeLongestPath G e + 1).choose t : ℝ) / ((edgeLongestPath G e + 1).choose 2 : ℝ)) ∧
    (∑ e ∈ G.edgeFinset,
        ((edgeLongestPath G e + 1).choose t : ℝ) / ((edgeLongestPath G e + 1).choose 2 : ℝ) =
      (1 / (t.choose 2 : ℝ)) *
        ∑ e ∈ G.edgeFinset, ((edgeLongestPath G e - 1).choose (t - 2) : ℝ)) ∧
    ((t = 2 →
      (cliqueCount G t : ℝ) =
        ∑ e ∈ G.edgeFinset,
          ((edgeLongestPath G e + 1).choose t : ℝ) / ((edgeLongestPath G e + 1).choose 2 : ℝ)) ∧
     (3 ≤ t →
      ((cliqueCount G t : ℝ) =
        ∑ e ∈ G.edgeFinset,
          ((edgeLongestPath G e + 1).choose t : ℝ) / ((edgeLongestPath G e + 1).choose 2 : ℝ) ↔
        IsComponentCliques (G.deleteEdges
          {e | e ∈ G.edgeSet ∧ edgeLongestPath G e + 1 < t})))) := by
  obtain ⟨hineq, hsum⟩ := thm3_ineq G ht
  refine ⟨hineq, hsum, ?_, ?_⟩
  · rintro rfl; rw [hsum, cliqueCount_two]; simp
  · intro ht3; rw [hsum]; exact (thm3_aux (Fintype.card V) G ht3 rfl).2

end PathLengthLocalization

/-! ### 5. Chakraborti–Chen Bound and Counterexample -/

section ChakrabortiChen

variable {V : Type*}

/-- In a `pathGraph (r + 1)`-free graph, every edge satisfies `edgeLongestPath G e ≤ r - 1`. -/
theorem edgeLongestPath_le_sub_one_of_free_pathGraph {G : SimpleGraph V} {r : ℕ}
    (hfree : (pathGraph (r + 1)).Free G) (e : Sym2 V) :
    edgeLongestPath G e ≤ r - 1 := by
  have hpf : G.IsPathGraphFree r :=
    (free_pathGraph_iff_isPathGraphFree (by omega : 1 ≤ r + 1)).mp hfree
  refine csSup_le' ?_
  rintro k ⟨u, v, p, hp, _, rfl⟩
  have hlt := hpf p hp; omega

private lemma chakchen_ineq_aux [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hfree : (pathGraph (r + 1)).Free G) :
    ((cliqueCount G t : ℝ) ≤
      (G.edgeFinset.card : ℝ) / (r.choose 2 : ℝ) * (r.choose t : ℝ)) ∧
    ((G.edgeFinset.card : ℝ) / (r.choose 2 : ℝ) * (r.choose t : ℝ) =
      (1 / (t.choose 2 : ℝ)) * ((G.edgeFinset.card : ℝ) * ((r - 2).choose (t - 2) : ℝ))) := by
  have hdiv : (r.choose t : ℝ) / (r.choose 2 : ℝ) =
      (1 / (t.choose 2 : ℝ)) * ((r - 2).choose (t - 2) : ℝ) := by
    have h := choose_add_one_div_choose_two ht (by omega : 1 ≤ r - 1)
    rwa [show r - 1 + 1 = r by omega, show r - 1 - 1 = r - 2 by omega] at h
  have heq : (G.edgeFinset.card : ℝ) / (r.choose 2 : ℝ) * (r.choose t : ℝ) =
      (1 / (t.choose 2 : ℝ)) * ((G.edgeFinset.card : ℝ) * ((r - 2).choose (t - 2) : ℝ)) := by
    calc (G.edgeFinset.card : ℝ) / (r.choose 2 : ℝ) * (r.choose t : ℝ)
        = (G.edgeFinset.card : ℝ) * ((r.choose t : ℝ) / (r.choose 2 : ℝ)) := by ring
      _ = _ := by rw [hdiv]; ring
  refine ⟨?_, heq⟩; rw [heq]
  have h1 := (thm3_ineq G ht).1.trans_eq (thm3_ineq G ht).2
  have hsum :
      ∑ e ∈ G.edgeFinset, ((edgeLongestPath G e - 1).choose (t - 2) : ℝ) ≤
        (G.edgeFinset.card : ℝ) * ((r - 2).choose (t - 2) : ℝ) := by
    calc ∑ e ∈ G.edgeFinset, ((edgeLongestPath G e - 1).choose (t - 2) : ℝ)
        ≤ ∑ _e ∈ G.edgeFinset, ((r - 2).choose (t - 2) : ℝ) := Finset.sum_le_sum fun e _ ↦
          Nat.cast_le.mpr (Nat.choose_le_choose _
            (Nat.sub_le_sub_right (edgeLongestPath_le_sub_one_of_free_pathGraph hfree e) 1))
      _ = (G.edgeFinset.card : ℝ) * ((r - 2).choose (t - 2) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  exact h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

private lemma cliqueCount_eq_zero_of_free_pathGraph_lt [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ}
    (hfree : (pathGraph (r + 1)).Free G) (hrt : r < t) :
    cliqueCount G t = 0 := by
  rw [cliqueCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro K hK; rw [mem_cliqueFinset_iff] at hK
  have hcard : K.card = t := hK.2
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  obtain ⟨w, p, hp, hplen, _⟩ := exists_isPath_of_isClique hK.1 hv
  have hlt := ((free_pathGraph_iff_isPathGraphFree (by omega : 1 ≤ r + 1)).mp hfree) p hp
  omega

/-- **Chakraborti–Chen edge-bounded clique inequality**: for `2 ≤ r`, `2 ≤ t`, and a
`pathGraph (r + 1)`-free finite graph `G` on `m` edges,
`N(G, K_t) ≤ mex(m, K_t, P_{r+1}) ≤ (m / choose r 2) * choose r t`. -/
theorem chakchen_ineq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) (hfree : (pathGraph (r + 1)).Free G) :
    ((cliqueCount G t : ℝ) ≤
      (edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
        (pathGraph (r + 1)) : ℝ)) ∧
    ((edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
        (pathGraph (r + 1)) : ℝ) ≤
      (G.edgeFinset.card : ℝ) / (r.choose 2 : ℝ) * (r.choose t : ℝ)) := by
  classical
  have hmex1 : (cliqueCount G t : ℝ) ≤
      (edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
        (pathGraph (r + 1)) : ℝ) := by
    exact_mod_cast (copyCount_top_fin_eq_cliqueCount G t) ▸
      copyCount_top_le_edgeExtremalNumber G ht rfl hfree
  let S : Set ℕ := {k : ℕ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
    H.edgeSet.ncard = G.edgeFinset.card ∧ (pathGraph (r + 1)).Free H ∧
      H.copyCount (⊤ : SimpleGraph (Fin t)) = k}
  have hmex2 :
      (edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
          (pathGraph (r + 1)) : ℝ) ≤
        (G.edgeFinset.card : ℝ) / (r.choose 2 : ℝ) * (r.choose t : ℝ) := by
    rw [edgeExtremalNumber_def]
    by_cases hSne : S.Nonempty
    · obtain ⟨n, H, hmH, hfreeH, hcopyH⟩ :=
        Nat.sSup_mem hSne (bddAbove_edgeExtremalNumber_top G.edgeFinset.card t ht _)
      have hmH' : H.edgeFinset.card = G.edgeFinset.card := by
        rwa [← H.coe_edgeFinset, Set.ncard_coe_finset] at hmH
      have hH := (chakchen_ineq_aux H hr ht hfreeH).1
      rwa [← copyCount_top_fin_eq_cliqueCount H t, hcopyH, hmH'] at hH
    · change ((sSup S : ℕ) : ℝ) ≤ _
      rw [Set.not_nonempty_iff_eq_empty.mp hSne, csSup_empty, Nat.bot_eq_zero, Nat.cast_zero]
      positivity
  exact ⟨hmex1, hmex2⟩

/-- **Chakraborti–Chen edge-bounded clique theorem**: for `2 ≤ r`, `2 ≤ t`, and a
`pathGraph (r + 1)`-free finite graph `G` on `m` edges,
`N(G, K_t) ≤ mex(m, K_t, P_{r+1}) ≤ (m / choose r 2) * choose r t`.
Equality always holds for `t = 2` or `r < t`, and for `3 ≤ t ≤ r` holds iff every connected
component of `G` has order `1` or is a `K_r`. -/
theorem chakchen [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) (hfree : (pathGraph (r + 1)).Free G) :
    ((cliqueCount G t : ℝ) ≤
      (edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
        (pathGraph (r + 1)) : ℝ)) ∧
    ((edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
        (pathGraph (r + 1)) : ℝ) ≤
      (G.edgeFinset.card : ℝ) / (r.choose 2 : ℝ) * (r.choose t : ℝ)) ∧
    ((t = 2 ∨ r < t →
      (cliqueCount G t : ℝ) =
        (G.edgeFinset.card : ℝ) / (r.choose 2 : ℝ) * (r.choose t : ℝ)) ∧
     (3 ≤ t → t ≤ r →
      ((cliqueCount G t : ℝ) =
        (G.edgeFinset.card : ℝ) / (r.choose 2 : ℝ) * (r.choose t : ℝ) ↔
        ∀ C : G.ConnectedComponent,
          Nat.card C.supp = 1 ∨
            (Nat.card C.supp = r ∧ G.induce C.supp = ⊤)))) := by
  classical
  obtain ⟨hmex1, hmex2⟩ := chakchen_ineq G hr ht hfree
  obtain ⟨_, heq_rhs⟩ := chakchen_ineq_aux G hr ht hfree
  refine ⟨hmex1, hmex2, ?_, ?_⟩
  · rintro (rfl | hgt)
    · rw [cliqueCount_two]
      have hr2 : (r.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hr))
      field_simp [hr2]
    · rw [cliqueCount_eq_zero_of_free_pathGraph_lt G hfree hgt, Nat.choose_eq_zero_of_lt hgt]; simp
  · intro ht3 htr
    constructor
    · intro hEq
      have h1 := (thm3_ineq G ht).1.trans_eq (thm3_ineq G ht).2
      have hsum_le : ∑ e ∈ G.edgeFinset, ((edgeLongestPath G e - 1).choose (t - 2) : ℝ) ≤
          ∑ _e ∈ G.edgeFinset, ((r - 2).choose (t - 2) : ℝ) := Finset.sum_le_sum fun e _ ↦
        Nat.cast_le.mpr (Nat.choose_le_choose _
          (Nat.sub_le_sub_right (edgeLongestPath_le_sub_one_of_free_pathGraph hfree e) 1))
      have hsum_const : (1 / (t.choose 2 : ℝ)) *
            ∑ _e ∈ G.edgeFinset, ((r - 2).choose (t - 2) : ℝ) =
          (G.edgeFinset.card : ℝ) / (r.choose 2 : ℝ) * (r.choose t : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, heq_rhs]
      have ht2 : (0 : ℝ) < t.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos ht)
      have hmul_eq : (1 / (t.choose 2 : ℝ)) *
            ∑ e ∈ G.edgeFinset, ((edgeLongestPath G e - 1).choose (t - 2) : ℝ) =
          (1 / (t.choose 2 : ℝ)) * ∑ _e ∈ G.edgeFinset, ((r - 2).choose (t - 2) : ℝ) :=
        le_antisymm (mul_le_mul_of_nonneg_left hsum_le (by positivity))
          (hsum_const ▸ hEq.symm.trans_le h1)
      have hsum_nat : ∑ e ∈ G.edgeFinset, (edgeLongestPath G e - 1).choose (t - 2) =
          ∑ _e ∈ G.edgeFinset, (r - 2).choose (t - 2) := by
        exact_mod_cast mul_left_cancel₀ (one_div_ne_zero ht2.ne') hmul_eq
      have hterm_eq := (Finset.sum_eq_sum_iff_of_le (fun e _ ↦ Nat.choose_le_choose _
        (Nat.sub_le_sub_right (edgeLongestPath_le_sub_one_of_free_pathGraph hfree e) 1))).mp
        hsum_nat
      have hlp_eq : ∀ e ∈ G.edgeFinset, edgeLongestPath G e = r - 1 := fun e he ↦ by
        have hch := (choose_eq_choose_iff_of_le_path (by omega) (by omega)
          (Nat.sub_le_sub_right (edgeLongestPath_le_sub_one_of_free_pathGraph hfree e) 1)).mp
          (hterm_eq e he)
        have h1e := one_le_edgeLongestPath (G.mem_edgeFinset.mp he); omega
      have hZ_empty : {e | e ∈ G.edgeSet ∧ edgeLongestPath G e + 1 < t} = ∅ := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro he; have := hlp_eq e (G.mem_edgeFinset.mpr he); omega
      have hcomp := ((thm3 G ht).2.2.2 ht3).mp (by rw [(thm3 G ht).2.1, hmul_eq, hsum_const, hEq])
      rw [hZ_empty, deleteEdges_empty] at hcomp
      have htop := (isComponentCliques_iff_induce_eq_top G).mp hcomp
      intro C
      rw [Nat.card_eq_fintype_card]
      by_cases h1 : Fintype.card C.supp = 1
      · exact Or.inl h1
      · refine Or.inr ⟨?_, htop C⟩
        obtain ⟨u, hu⟩ := C.nonempty_supp
        have hpos : 0 < Fintype.card C.supp := Fintype.card_pos_iff.mpr ⟨⟨u, hu⟩⟩
        have hnt := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card C.supp)
        obtain ⟨⟨v, hv⟩, huv⟩ := exists_ne (⟨u, hu⟩ : C.supp)
        have hadj : G.Adj u v := by
          have htop_adj : (⊤ : SimpleGraph C.supp).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv.symm
          rw [← htop C] at htop_adj; exact htop_adj
        have hadj_ind : (G.induce C.supp).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
        have h_ind_eq : edgeLongestPath (G.induce C.supp) s(⟨u, hu⟩, ⟨v, hv⟩) = r - 1 := by
          rw [edgeLongestPath_induce_connectedComponent G C
            ((G.induce C.supp).mem_edgeSet.mpr hadj_ind)]
          exact hlp_eq s(u, v) (G.mem_edgeFinset.mpr hadj)
        have hle_card := edgeLongestPath_le_card_sub_one (G.induce C.supp) s(⟨u, hu⟩, ⟨v, hv⟩)
        have hge_card := le_edgeLongestPath_of_isNClique
          (⟨fun a _ b _ hab ↦ by rw [htop C]; exact hab, Finset.card_univ⟩ :
            (G.induce C.supp).IsNClique (Fintype.card C.supp) Finset.univ)
          ((G.induce C.supp).mem_edgeSet.mpr hadj_ind) (fun _ _ ↦ Finset.mem_univ _)
        omega
    · intro hC
      let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
      let bigC : Finset G.ConnectedComponent := Finset.univ.filter fun C ↦ Nat.card C.supp = r
      have hcl_sum : cliqueCount G t = bigC.card * r.choose t := by
        rw [cliqueCount_eq_sum_connectedComponent G (by omega : 1 ≤ t)]
        have hcomp : ∀ C : G.ConnectedComponent, cliqueCount (G.induce C.supp) t =
            if Nat.card C.supp = r then r.choose t else 0 := fun C ↦ by
          rcases hC C with h1 | ⟨hrC, htop⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
            rw [Nat.card_eq_fintype_card] at h1; exact cliqueCount_eq_zero_of_card_lt _ (by omega)
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrC h]
            rw [Nat.card_eq_fintype_card] at hrC
            rw [cliqueCount_iso_congr (topIsoFin htop hrC) t, cliqueCount_top_fin]
        rw [Finset.sum_congr rfl fun C _ ↦ hcomp C, Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, smul_eq_mul]
      have hedge_sum : G.edgeFinset.card = bigC.card * r.choose 2 := by
        have hsum := G.sum_connectedComponent_ncard_edgeSet
        rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hsum
        have hcomp : ∀ C : G.ConnectedComponent, C.toSimpleGraph.edgeSet.ncard =
            if Nat.card C.supp = r then r.choose 2 else 0 := fun C ↦ by
          change (G.induce C.supp).edgeSet.ncard = _
          rw [← (G.induce C.supp).coe_edgeFinset, Set.ncard_coe_finset]
          rcases hC C with h1 | ⟨hrC, htop⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
            have hle := (G.induce C.supp).card_edgeFinset_le_card_choose_two
            rw [← Nat.card_eq_fintype_card, h1] at hle; simpa using hle
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrC h, edgeFinset_inj.mpr htop,
              card_edgeFinset_top_eq_card_choose_two, ← Nat.card_eq_fintype_card, hrC]
        rw [← hsum, Finset.sum_congr rfl fun C _ ↦ hcomp C, Finset.sum_ite,
          Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      rw [hcl_sum, hedge_sum]; push_cast
      have hr2 : (r.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hr))
      field_simp [hr2]

/-- File-local decidable adjacency instance on `completeBipartiteGraph A B`. -/
local instance instDecidableRelCompleteBipartiteGraphAdj (A B : Type*) :
    DecidableRel (completeBipartiteGraph A B).Adj :=
  fun v w ↦ inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

/-- Counterexample witnessing the `r < t` equality edge case of the Chakraborti–Chen theorem:
`completeBipartiteGraph Unit (Fin 3)` (`K_{1,3}`, `m = 3`) is `pathGraph 4`-free (`r = 3`),
attains equality `0 = 0` at `t = 4`, yet is connected of order `4` (neither `K_3` nor `K_1`). -/
theorem completeBipartiteGraph_one_three_chakchen_counterexample :
    let K := completeBipartiteGraph Unit (Fin 3)
    K.edgeFinset.card = 3 ∧
    (pathGraph 4).Free K ∧
    (cliqueCount K 4 : ℝ) = 0 ∧
    (K.edgeFinset.card : ℝ) / ((3 : ℕ).choose 2 : ℝ) * ((3 : ℕ).choose 4 : ℝ) = 0 ∧
    (cliqueCount K 4 : ℝ) =
      (K.edgeFinset.card : ℝ) / ((3 : ℕ).choose 2 : ℝ) * ((3 : ℕ).choose 4 : ℝ) ∧
    ¬ ∀ C : K.ConnectedComponent,
      Nat.card C.supp = 1 ∨ (Nat.card C.supp = 3 ∧ K.induce C.supp = ⊤) := by
  intro K
  have hncard : K.edgeSet.ncard = 3 := by
    have henc : K.edgeSet.encard = 3 := by
      simpa [K] using encard_edgeSet_completeBipartiteGraph (W₁ := Unit) (W₂ := Fin 3)
    rw [Set.ncard_def, henc]; rfl
  have hcard : K.edgeFinset.card = 3 := by rwa [← K.coe_edgeFinset, Set.ncard_coe_finset] at hncard
  have hfree : (pathGraph 4).Free K := by
    rw [free_pathGraph_iff_isPathGraphFree (by omega : 1 ≤ 4)]
    intro u v p hp
    match p with
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) => simp
    | .cons (v := b) h₁ (.cons (v := c) h₂ (.cons (v := d) h₃ _)) =>
      exfalso
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases u with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
      · simp [K] at h₁
      · rcases c with ⟨⟩ | l
        · exact hnd.1.2.1 rfl
        · simp [K] at h₂
      · rcases c with ⟨⟩ | l
        · simp [K] at h₂
        · rcases d with ⟨⟩ | m
          · exact hnd.2.1.2 (by simp)
          · simp [K] at h₃
      · simp [K] at h₁
  have hcl : (cliqueCount K 4 : ℝ) = 0 := by
    rw [cliqueCount_eq_zero_of_free_pathGraph_lt K hfree (by omega : 3 < 4), Nat.cast_zero]
  have hrhs : (K.edgeFinset.card : ℝ) / ((3 : ℕ).choose 2 : ℝ) * ((3 : ℕ).choose 4 : ℝ) = 0 := by
    rw [show (3 : ℕ).choose 4 = 0 by decide, Nat.cast_zero, mul_zero]
  refine ⟨hcard, hfree, hcl, hrhs, hcl.trans hrhs.symm, fun hC ↦ ?_⟩
  classical
  let C : K.ConnectedComponent := K.connectedComponentMk (.inl ())
  have hsupp : C.supp = Set.univ := by
    ext x; simp only [C, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
      Set.mem_univ, iff_true]
    rcases x with ⟨⟩ | i
    · exact Reachable.rfl
    · exact (by simp [K] : K.Adj (.inr i) (.inl ())).reachable
  have hcardC : Nat.card C.supp = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (hsupp ▸ Equiv.Set.univ (Unit ⊕ Fin 3))]
    decide
  rcases hC C with h1 | ⟨h3, _⟩ <;> omega

end ChakrabortiChen

end Papers.arxiv_2508_20946
