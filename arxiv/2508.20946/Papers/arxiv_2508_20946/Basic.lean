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

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Shared Graph Invariants, Localized Parameters, and Structural Predicates

Defines the shared extremal parameters and graph predicates for the localization framework on
`SimpleGraph`:

1. **Clique and copy counts**: `cliqueCount` (`N(G, K_t)`), `copyCount_top_fin_eq_cliqueCount`,
   `vertexCliqueCount` (`N(G, K_t, v)`), `totalCliqueCountGe` (`N(G, K_{≥ k})`), and
   `edgeExtremalNumber` (`mex(m, H, F)`).
2. **Edge-localized parameters**: `edgeGirth` (`g(e)`), `edgeCommonNeighbors`, `edgeWeight`
   (`w(e)` for triangles), `edgeLongestPath` (`p(e)`), and `edgeMaxCliqueOrder` (`w(e)` for
   cliques).
3. **Structural predicates**: `IsDiamondFree` (induced `SimpleGraph.diamondGraph`-freeness and
   common-neighbor clique characterization) and `IsComponentCliques`.

## Main declarations

* `Papers.arxiv_2508_20946.cliqueCount`,
  `Papers.arxiv_2508_20946.copyCount_top_fin_eq_cliqueCount`,
  `Papers.arxiv_2508_20946.vertexCliqueCount`,
  `Papers.arxiv_2508_20946.totalCliqueCountGe`,
  `Papers.arxiv_2508_20946.edgeExtremalNumber`.
* `Papers.arxiv_2508_20946.edgeGirth`,
  `Papers.arxiv_2508_20946.edgeCommonNeighbors`,
  `Papers.arxiv_2508_20946.edgeWeight`,
  `Papers.arxiv_2508_20946.edgeLongestPath`,
  `Papers.arxiv_2508_20946.edgeMaxCliqueOrder`.
* `Papers.arxiv_2508_20946.IsDiamondFree`,
  `Papers.arxiv_2508_20946.isDiamondFree_iff_forall_adj_isClique_inter`,
  `Papers.arxiv_2508_20946.IsComponentCliques`.

## Source correspondence

Corresponds to Section 1 (notation for `N(G, K_t)`, `N(G, K_{t ≥ k})`, and `mex(m, H, F)`),
Section 2 notation (`g(e)`, `w(e)`, `p(e)`, diamond-free, component cliques), and Section 3
vertex/edge clique-counting identities of Rajat Adak and L. Sunil Chandran, *Localization: A
Framework to Generalize Extremal Graph Problems*, `arXiv:2508.20946v4`.
-/

@[expose] public section

namespace Papers.arxiv_2508_20946

open Finset SimpleGraph

/-! ### Clique Counts and Edge-Bounded Extremal Numbers -/

section CliqueCounting

variable {V V' : Type*}

/-- Number `N(G, K_t)` of `t`-cliques (subgraphs isomorphic to `K_t`) in a finite simple
graph `G`. -/
def cliqueCount (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (t : ℕ) : ℕ :=
  (G.cliqueFinset t).card

/-- Definitional expansion of `cliqueCount`. -/
theorem cliqueCount_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (t : ℕ) :
    cliqueCount G t = (G.cliqueFinset t).card :=
  rfl

/-- `cliqueCount G t` agrees with Mathlib's unlabelled copy count `G.copyCount K_t`. -/
theorem copyCount_top_fin_eq_cliqueCount (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (t : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin t)) = cliqueCount G t := by
  have hlab : G.labelledCopyCount (⊤ : SimpleGraph (Fin t)) = t.factorial * cliqueCount G t := by
    rw [labelledCopyCount_top, Fintype.card_fin, cliqueCount_def]
  have haut :
      Nat.card ((⊤ : SimpleGraph (Fin t)) ≃g (⊤ : SimpleGraph (Fin t))) = t.factorial := by
    let e : ((⊤ : SimpleGraph (Fin t)) ≃g (⊤ : SimpleGraph (Fin t))) ≃ Equiv.Perm (Fin t) :=
      { toFun := fun σ ↦ σ.toEquiv
        invFun := fun σ ↦ ⟨σ, fun {a b} ↦ by simp [σ.injective.eq_iff]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount G (⊤ : SimpleGraph (Fin t))
  rw [hlab, haut] at horb
  exact (Nat.mul_left_cancel (Nat.factorial_pos t) horb).symm

/-- Graph isomorphisms preserve `cliqueCount`. -/
theorem cliqueCount_iso_congr [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
    {G : SimpleGraph V} {H : SimpleGraph V'} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (t : ℕ) :
    cliqueCount G t = cliqueCount H t := by
  rw [← copyCount_top_fin_eq_cliqueCount, ← copyCount_top_fin_eq_cliqueCount]
  exact copyCount_iso_congr e Iso.refl

/-- Monotonicity of `cliqueCount` under graph inclusion. -/
theorem cliqueCount_mono [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) (t : ℕ) :
    cliqueCount G t ≤ cliqueCount H t := by
  refine Finset.card_le_card fun s hs ↦ ?_
  rw [mem_cliqueFinset_iff] at hs ⊢
  exact hs.mono hGH

/-- Any `t`-clique count vanishes above `|V|`. -/
theorem cliqueCount_eq_zero_of_card_lt [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : Fintype.card V < t) :
    cliqueCount G t = 0 := by
  rw [cliqueCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rw [mem_cliqueFinset_iff] at hs
  have hle : s.card ≤ Fintype.card V := Finset.card_le_univ s
  rw [hs.card_eq] at hle
  omega

/-- Number of `t`-cliques in the complete graph `K_k`. -/
@[simp]
theorem cliqueCount_top_fin (k t : ℕ) :
    cliqueCount (⊤ : SimpleGraph (Fin k)) t = k.choose t := by
  rw [cliqueCount_def]
  have h : (⊤ : SimpleGraph (Fin k)).cliqueFinset t = Finset.univ.powersetCard t := by
    ext s
    simp [mem_cliqueFinset_iff, isNClique_iff]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ t`, `cliqueCount G t` splits additively over connected components of `G`. -/
theorem cliqueCount_eq_sum_connectedComponent [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C.supp]
    [∀ C : G.ConnectedComponent, DecidableEq C.supp] {t : ℕ} (ht : 1 ≤ t) :
    cliqueCount G t =
      ∑ C : G.ConnectedComponent, cliqueCount (G.induce C.supp) t := by
  classical
  have h := card_cliqueFinset_eq_sum_connectedComponent G ht
  refine h.trans (Finset.sum_congr rfl fun C _ ↦ ?_)
  simp only [cliqueCount_def]
  exact congrArg Finset.card (Finset.ext fun s ↦ by simp [mem_cliqueFinset_iff])

/-- Number `N(G, K_t, v)` of `t`-cliques in `G` containing vertex `v`. -/
def vertexCliqueCount (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) (t : ℕ) : ℕ :=
  ((G.cliqueFinset t).filter (v ∈ ·)).card

/-- Definitional expansion of `vertexCliqueCount`. -/
theorem vertexCliqueCount_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) (t : ℕ) :
    vertexCliqueCount G v t = ((G.cliqueFinset t).filter (v ∈ ·)).card :=
  rfl

/-- For `1 ≤ t`, `t`-cliques containing `v` biject with `(t - 1)`-cliques in `G[N(v)]`. -/
theorem vertexCliqueCount_eq_cliqueCount_neighborSet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {t : ℕ} (ht : 1 ≤ t) :
    vertexCliqueCount G v t = cliqueCount (G.induce (G.neighborSet v)) (t - 1) := by
  classical
  rw [vertexCliqueCount_def, cliqueCount_def]
  symm
  refine Finset.card_bij
    (fun s _ ↦ insert v (s.map (Function.Embedding.subtype (· ∈ G.neighborSet v))))
    ?_ ?_ ?_
  · intro s hs
    rw [mem_cliqueFinset_iff] at hs
    rw [Finset.mem_filter, mem_cliqueFinset_iff]
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self v _⟩
    · rw [Finset.coe_insert, isClique_insert]
      refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx _ ↦ ?_⟩
      · rcases Finset.mem_coe.mp hx |> Finset.mem_map.mp with ⟨a, ha, rfl⟩
        rcases Finset.mem_coe.mp hy |> Finset.mem_map.mp with ⟨b, hb, rfl⟩
        exact hs.1 ha hb (fun h ↦ hxy (congrArg Subtype.val h))
      · rcases Finset.mem_coe.mp hx |> Finset.mem_map.mp with ⟨a, _, rfl⟩
        exact (G.mem_neighborSet v a.1).mp a.2
    · have hvnot : v ∉ s.map (Function.Embedding.subtype _) := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨a, _, ha⟩
        exact G.ne_of_adj ((G.mem_neighborSet v a.1).mp a.2) ha.symm
      rw [Finset.card_insert_of_notMem hvnot, Finset.card_map, hs.2]
      omega
  · intro s₁ _ s₂ _ heq
    have herase := congrArg (fun u : Finset V ↦ u.erase v) heq
    have hv1 : v ∉ s₁.map (Function.Embedding.subtype _) := by
      intro hmem; rcases Finset.mem_map.mp hmem with ⟨a, _, ha⟩
      exact G.ne_of_adj ((G.mem_neighborSet v a.1).mp a.2) ha.symm
    have hv2 : v ∉ s₂.map (Function.Embedding.subtype _) := by
      intro hmem; rcases Finset.mem_map.mp hmem with ⟨a, _, ha⟩
      exact G.ne_of_adj ((G.mem_neighborSet v a.1).mp a.2) ha.symm
    simp only [Finset.erase_insert hv1, Finset.erase_insert hv2] at herase
    exact Finset.map_injective _ herase
  · intro K hK
    rw [Finset.mem_filter, mem_cliqueFinset_iff] at hK
    obtain ⟨hKcl, hvK⟩ := hK
    have hsub : ∀ x ∈ K.erase v, x ∈ G.neighborSet v := fun x hx ↦ by
      rw [Finset.mem_erase] at hx
      exact (G.mem_neighborSet v x).mpr (hKcl.1 hvK hx.2 hx.1.symm)
    let s : Finset (G.neighborSet v) := (K.erase v).subtype (· ∈ G.neighborSet v)
    have hmap : s.map (Function.Embedding.subtype _) = K.erase v := by
      ext x
      simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right, s]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hsub x hx, hx⟩⟩
    refine ⟨s, ?_, ?_⟩
    · rw [mem_cliqueFinset_iff]
      refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase, s] at ha hb
        exact hKcl.1 ha.2 hb.2 (fun h ↦ hab (Subtype.ext h))
      · have hs_card : s.card = (K.erase v).card := by
          rw [← hmap, Finset.card_map]
        rw [hs_card, Finset.card_erase_of_mem hvK, hKcl.2]
    · rw [hmap, Finset.insert_erase hvK]

/-- Bound `N(G, K_t, v) ≤ choose d(v) (t - 1)` for `1 ≤ t`. -/
theorem vertexCliqueCount_le_choose [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) {t : ℕ} (ht : 1 ≤ t) :
    vertexCliqueCount G v t ≤ (G.degree v).choose (t - 1) := by
  classical
  rw [vertexCliqueCount_eq_cliqueCount_neighborSet G v ht, cliqueCount_def]
  have hle : ((G.induce (G.neighborSet v)).cliqueFinset (t - 1)).card ≤
      (Finset.univ.powersetCard (t - 1) : Finset (Finset (G.neighborSet v))).card :=
    Finset.card_le_card fun s hs ↦ by
      rw [mem_cliqueFinset_iff] at hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs.card_eq⟩
  simpa only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe,
    G.card_neighborSet_eq_degree] using hle

/-- Double-counting identity `∑ v, N(G, K_t, v) = t * N(G, K_t)`. -/
theorem sum_univ_vertexCliqueCount [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) :
    ∑ v : V, vertexCliqueCount G v t = t * cliqueCount G t := by
  classical
  simp only [vertexCliqueCount_def, cliqueCount_def]
  have hL : (∑ v : V, (Finset.filter (v ∈ ·) (G.cliqueFinset t)).card) =
      ∑ s ∈ G.cliqueFinset t, ∑ v : V, if v ∈ s then 1 else 0 := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hL]
  calc
    ∑ s ∈ G.cliqueFinset t, ∑ v : V, (if v ∈ s then 1 else 0)
      = ∑ s ∈ G.cliqueFinset t, s.card := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp
    _ = ∑ _ ∈ G.cliqueFinset t, t := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        exact (mem_cliqueFinset_iff.mp hs).card_eq
    _ = t * (G.cliqueFinset t).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Total number `N(G, K_{t ≥ k})` of cliques of order at least `k`. -/
def totalCliqueCountGe (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc k (Fintype.card V), cliqueCount G t

/-- Definitional expansion of `totalCliqueCountGe`. -/
theorem totalCliqueCountGe_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) :
    totalCliqueCountGe G k = ∑ t ∈ Finset.Icc k (Fintype.card V), cliqueCount G t :=
  rfl

/-- Edge-bounded generalized Turán number `mex(m, H, F)`: maximum number of unlabelled copies of
`H` in an `F`-free simple graph on `m` edges (`0` if no such graph exists or the set is
unbounded). -/
noncomputable def edgeExtremalNumber (m : ℕ) {W U : Type*}
    (H : SimpleGraph W) (F : SimpleGraph U) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.edgeSet.ncard = m ∧ F.Free G ∧ G.copyCount H = k}

/-- Definitional expansion of `edgeExtremalNumber`. -/
theorem edgeExtremalNumber_def (m : ℕ) {W U : Type*}
    (H : SimpleGraph W) (F : SimpleGraph U) :
    edgeExtremalNumber m H F =
      sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.edgeSet.ncard = m ∧ F.Free G ∧ G.copyCount H = k} :=
  rfl

/-- For `2 ≤ t`, the number of `t`-cliques in any `m`-edge graph is bounded by `(2m).choose t`. -/
theorem bddAbove_edgeExtremalNumber_top (m t : ℕ) (ht : 2 ≤ t) {U : Type*}
    (F : SimpleGraph U) :
    BddAbove {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.edgeSet.ncard = m ∧ F.Free G ∧ G.copyCount (⊤ : SimpleGraph (Fin t)) = k} := by
  classical
  refine ⟨(2 * m).choose t, ?_⟩
  rintro _ ⟨n, G, hm, _, rfl⟩
  rw [copyCount_top_fin_eq_cliqueCount, cliqueCount_def]
  let S : Finset (Fin n) := Finset.univ.filter fun v ↦ 0 < G.degree v
  have hS_card : S.card ≤ 2 * m := by
    calc
      S.card = ∑ _v ∈ S, 1 := by simp
      _ ≤ ∑ v ∈ S, G.degree v :=
        Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : Fin n, G.degree v :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
      _ = 2 * m := by rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hm; rw [hm]
  have hsub : G.cliqueFinset t ⊆ S.powersetCard t := by
    intro K hK
    rw [mem_cliqueFinset_iff] at hK
    rw [Finset.mem_powersetCard]
    refine ⟨fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩, hK.card_eq⟩
    have hKpos : 1 < K.card := by rw [hK.card_eq]; omega
    obtain ⟨w, hw, hvw⟩ := Finset.exists_mem_ne hKpos v
    have hadj : G.Adj v w := hK.1 hv hw hvw.symm
    exact (G.degree_pos_iff_exists_adj v).mpr ⟨w, hadj⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_powersetCard t S).symm ▸ Nat.choose_le_choose t hS_card)

/-- Any `F`-free finite graph with `m` edges has `N(G, K_t) ≤ mex(m, K_t, F)` for `2 ≤ t`. -/
theorem copyCount_top_le_edgeExtremalNumber [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {m t : ℕ} (ht : 2 ≤ t) {U : Type*}
    {F : SimpleGraph U} (hm : G.edgeFinset.card = m) (hF : F.Free G) :
    G.copyCount (⊤ : SimpleGraph (Fin t)) ≤
      edgeExtremalNumber m (⊤ : SimpleGraph (Fin t)) F := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let iso := Iso.map e G
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e
  have hm' : G'.edgeSet.ncard = m := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr iso.mapEdgeSet, Nat.card_coe_set_eq,
      ← G.coe_edgeFinset, Set.ncard_coe_finset, hm]
  have hF' : F.Free G' := (SimpleGraph.free_congr Iso.refl iso).mp hF
  have hcopy : G.copyCount (⊤ : SimpleGraph (Fin t)) =
      G'.copyCount (⊤ : SimpleGraph (Fin t)) :=
    copyCount_iso_congr iso Iso.refl
  rw [hcopy]
  exact le_csSup (bddAbove_edgeExtremalNumber_top m t ht F) ⟨Fintype.card V, G', hm', hF', rfl⟩

/-- Upper-bound introduction for `edgeExtremalNumber m H F`. -/
theorem edgeExtremalNumber_le_of_forall {m M : ℕ} {W U : Type*}
    {H : SimpleGraph W} {F : SimpleGraph U}
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.edgeSet.ncard = m → F.Free G → G.copyCount H ≤ M) :
    edgeExtremalNumber m H F ≤ M := by
  refine csSup_le' ?_
  rintro k ⟨n, G, hm, hF, rfl⟩
  exact h n G hm hF

end CliqueCounting

/-! ### Edge-Localized Parameters and Graph Predicates -/

section LocalizedParameters

variable {V : Type*}

/-- Set of lengths of simple cycles in `G` passing through `e : Sym2 V`. -/
def edgeCycleLengths (G : SimpleGraph V) (e : Sym2 V) : Set ℕ :=
  {k : ℕ | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges ∧ c.length = k}

/-- Definitional expansion of `edgeCycleLengths`. -/
theorem edgeCycleLengths_def (G : SimpleGraph V) (e : Sym2 V) :
    edgeCycleLengths G e =
      {k : ℕ | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges ∧ c.length = k} :=
  rfl

/-- Localized girth `g(e)`: length of the shortest cycle in `G` containing `e`, or `2` if `e`
does not lie on any cycle. -/
noncomputable def edgeGirth (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  if sInf (edgeCycleLengths G e) = 0 then 2 else sInf (edgeCycleLengths G e)

/-- Definitional unfolding of `edgeGirth`. -/
theorem edgeGirth_def (G : SimpleGraph V) (e : Sym2 V) :
    edgeGirth G e =
      if sInf (edgeCycleLengths G e) = 0 then 2 else sInf (edgeCycleLengths G e) :=
  rfl

private lemma three_le_sInf_edgeCycleLengths {G : SimpleGraph V} {e : Sym2 V}
    (hex : ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges) :
    3 ≤ sInf (edgeCycleLengths G e) := by
  obtain ⟨u, c, hc, hec⟩ := hex
  have hmem : sInf (edgeCycleLengths G e) ∈ edgeCycleLengths G e :=
    Nat.sInf_mem (s := edgeCycleLengths G e) ⟨c.length, u, c, hc, hec, rfl⟩
  rw [edgeCycleLengths_def, Set.mem_ofPred_eq] at hmem
  obtain ⟨v, c', hc', _, hlen⟩ := hmem
  exact hlen ▸ hc'.three_le_length

/-- When `e` lies on at least one cycle in `G`, `edgeGirth G e` is the infimum of cycle lengths
containing `e`. -/
theorem edgeGirth_eq_sInf {G : SimpleGraph V} {e : Sym2 V}
    (hex : ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges) :
    edgeGirth G e = sInf (edgeCycleLengths G e) := by
  have h3 := three_le_sInf_edgeCycleLengths hex
  simp [edgeGirth_def, show sInf (edgeCycleLengths G e) ≠ 0 by omega]

/-- When `e` lies on no cycle in `G`, `edgeGirth G e = 2`. -/
theorem edgeGirth_eq_two_of_not_exists_isCycle {G : SimpleGraph V} {e : Sym2 V}
    (hno : ¬ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges) :
    edgeGirth G e = 2 := by
  have hemp : edgeCycleLengths G e = ∅ := by
    ext k
    simp only [edgeCycleLengths_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, c, hc, hec, _⟩
    exact hno ⟨u, c, hc, hec⟩
  rw [edgeGirth_def, hemp, Nat.sInf_empty]
  rfl

/-- Every edge has localized girth at least `2`. -/
theorem two_le_edgeGirth (G : SimpleGraph V) (e : Sym2 V) : 2 ≤ edgeGirth G e := by
  by_cases hex : ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges
  · rw [edgeGirth_eq_sInf hex]
    exact (by omega : 2 ≤ 3).trans (three_le_sInf_edgeCycleLengths hex)
  · rw [edgeGirth_eq_two_of_not_exists_isCycle hex]

/-- `3 ≤ edgeGirth G e` holds iff `e` lies on at least one cycle of `G`. -/
theorem three_le_edgeGirth_iff (G : SimpleGraph V) (e : Sym2 V) :
    3 ≤ edgeGirth G e ↔ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges := by
  constructor
  · intro h
    by_contra hno
    rw [edgeGirth_eq_two_of_not_exists_isCycle hno] at h
    omega
  · intro hex
    rw [edgeGirth_eq_sInf hex]
    exact three_le_sInf_edgeCycleLengths hex

/-- Finset of common neighbors of the endpoints of an unordered pair `e : Sym2 V`. -/
def edgeCommonNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (e : Sym2 V) : Finset V :=
  e.lift
    ⟨fun u v ↦ Finset.univ.filter fun x ↦ G.Adj u x ∧ G.Adj v x,
     fun u v ↦ by ext x; simp [and_comm]⟩

/-- Evaluation of `edgeCommonNeighbors` on `s(u, v)`. -/
@[simp, grind =]
theorem edgeCommonNeighbors_mk (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u v : V) :
    edgeCommonNeighbors G s(u, v) = Finset.univ.filter fun x ↦ G.Adj u x ∧ G.Adj v x :=
  rfl

/-- Coercion of `edgeCommonNeighbors G s(u, v)` to `Set V` equals `G.commonNeighbors u v`. -/
theorem coe_edgeCommonNeighbors_mk (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u v : V) :
    (edgeCommonNeighbors G s(u, v) : Set V) = G.commonNeighbors u v := by
  ext x
  simp [SimpleGraph.commonNeighbors]

/-- Localized edge degree `w(e)`: number of common neighbors of the endpoints of `e` (number of
triangles containing `e` when `e ∈ E(G)`). -/
def edgeWeight (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (e : Sym2 V) : ℕ :=
  (edgeCommonNeighbors G e).card

/-- Definitional expansion of `edgeWeight`. -/
theorem edgeWeight_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (e : Sym2 V) :
    edgeWeight G e = (edgeCommonNeighbors G e).card :=
  rfl

/-- Evaluation of `edgeWeight` on `s(u, v)`. -/
@[simp, grind =]
theorem edgeWeight_mk (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) :
    edgeWeight G s(u, v) = (Finset.univ.filter fun x ↦ G.Adj u x ∧ G.Adj v x).card :=
  rfl

/-- For `2 ≤ t`, `t.choose 2 * N(G, K_t)` equals the sum over `e ∈ E(G)` of `(t - 2)`-cliques in
`edgeCommonNeighbors G e`. -/
theorem sum_edgeFinset_cliqueCount_commonNeighbors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    t.choose 2 * cliqueCount G t =
      ∑ e ∈ G.edgeFinset,
        cliqueCount (G.induce (edgeCommonNeighbors G e : Set V)) (t - 2) := by
  classical
  let P₁ : Finset (Finset V × Sym2 V) :=
    (G.cliqueFinset t ×ˢ G.edgeFinset).filter fun p ↦ ∀ x ∈ p.2, x ∈ p.1
  have h1 : P₁.card = t.choose 2 * cliqueCount G t := by
    rw [cliqueCount_def]
    have hfib : P₁.card = ∑ K ∈ G.cliqueFinset t,
        (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ K).card := by
      have : P₁ = (G.cliqueFinset t).biUnion fun K ↦
          (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ K).map
            ⟨fun e ↦ (K, e), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
        ext ⟨K, e⟩
        simp only [P₁, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨⟨hK, he⟩, hsub⟩
          exact ⟨K, hK, e, ⟨he, hsub⟩, rfl⟩
        · rintro ⟨K', hK', e', ⟨he', hsub'⟩, hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨⟨hK', he'⟩, hsub'⟩
      rw [this, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun K _ ↦ Finset.card_map _
      · intro K₁ _ K₂ _ hne
        refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
        rw [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, heq⟩
        exact hne (Prod.ext_iff.mp heq).1.symm
    rw [hfib]
    calc
      ∑ K ∈ G.cliqueFinset t, (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ K).card
        = ∑ K ∈ G.cliqueFinset t, (K.powersetCard 2).card := by
          refine Finset.sum_congr rfl fun K hK ↦ ?_
          rw [mem_cliqueFinset_iff] at hK
          refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
          · intro e he
            rw [Finset.mem_filter] at he
            induction e using Sym2.ind with | _ u v =>
            have huv : G.Adj u v := G.mem_edgeFinset.mp he.1
            rw [Finset.mem_powersetCard, Sym2.toFinset_mk_eq]
            refine ⟨fun x hx ↦ he.2 x ?_, Finset.card_pair huv.ne⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp
          · intro e₁ he₁ e₂ he₂ heq
            rw [Finset.mem_filter] at he₁ he₂
            induction e₁ using Sym2.ind with | _ u₁ v₁ =>
            induction e₂ using Sym2.ind with | _ u₂ v₂ =>
            have h12 : ({u₁, v₁} : Finset V) = {u₂, v₂} := by
              simpa only [Sym2.toFinset_mk_eq] using heq
            have : ∀ z : V, z ∈ s(u₁, v₁) ↔ z ∈ s(u₂, v₂) := fun z ↦ by
              have hz := Finset.ext_iff.mp h12 z
              simpa only [Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton] using hz
            exact Sym2.ext this
          · intro s hs
            rw [Finset.mem_powersetCard] at hs
            obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs.2
            have hadj : G.Adj u v := hK.1 (hs.1 (Finset.mem_insert_self _ _))
              (hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) huv
            refine ⟨s(u, v), Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, fun x hx ↦ ?_⟩, ?_⟩
            · rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact hs.1 (Finset.mem_insert_self _ _)
              · exact hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            · simp [Sym2.toFinset_mk_eq]
      _ = ∑ _ ∈ G.cliqueFinset t, t.choose 2 := by
          refine Finset.sum_congr rfl fun K hK ↦ ?_
          rw [Finset.card_powersetCard, (mem_cliqueFinset_iff.mp hK).card_eq]
      _ = t.choose 2 * (G.cliqueFinset t).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : P₁.card = ∑ e ∈ G.edgeFinset,
      cliqueCount (G.induce (edgeCommonNeighbors G e : Set V)) (t - 2) := by
    let P₂ : Finset (Σ e : Sym2 V, Finset V) :=
      G.edgeFinset.sigma fun e ↦
        ((G.induce (edgeCommonNeighbors G e : Set V)).cliqueFinset (t - 2)).map
          ⟨fun s ↦ s.map (Function.Embedding.subtype _), Finset.map_injective _⟩
    have heq : P₁.card = P₂.card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1 \ p.2.toFinset⟩) ?_ ?_ ?_
      · intro ⟨K, e⟩ hmem
        simp only [P₁, Finset.mem_filter, Finset.mem_product] at hmem
        rcases hmem with ⟨⟨hK, he⟩, hsub⟩
        rw [mem_cliqueFinset_iff] at hK
        induction e using Sym2.ind with | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        rw [Finset.mem_sigma]
        refine ⟨he, Finset.mem_map.mpr ?_⟩
        have hsub_cn : ∀ x ∈ K \ s(u, v).toFinset, x ∈ (edgeCommonNeighbors G s(u, v) : Set V) :=
          fun x hx ↦ by
            rw [Finset.mem_sdiff, Sym2.toFinset_mk_eq, Finset.mem_insert,
              Finset.mem_singleton, not_or] at hx
            rw [Finset.mem_coe, edgeCommonNeighbors_mk, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hK.1 (hsub u (by simp)) hx.1 (Ne.symm hx.2.1),
              hK.1 (hsub v (by simp)) hx.1 (Ne.symm hx.2.2)⟩
        let s : Finset (edgeCommonNeighbors G s(u, v) : Set V) :=
          (K \ s(u, v).toFinset).subtype (· ∈ (edgeCommonNeighbors G s(u, v) : Set V))
        have hmap : s.map (Function.Embedding.subtype _) = K \ s(u, v).toFinset := by
          ext x
          simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
            Subtype.exists, exists_and_right, exists_eq_right, s]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hsub_cn x hx, hx⟩⟩
        refine ⟨s, ?_, hmap⟩
        rw [mem_cliqueFinset_iff]
        refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_subtype, Finset.mem_sdiff, s] at ha hb
          exact hK.1 ha.1 hb.1 (fun h ↦ hab (Subtype.ext h))
        · have hs_card : s.card = (K \ s(u, v).toFinset).card := by
            rw [← hmap, Finset.card_map]
          have hsub_toFinset : s(u, v).toFinset ⊆ K := fun x hx ↦ hsub x (by simpa using hx)
          rw [hs_card, Finset.card_sdiff_of_subset hsub_toFinset, hK.card_eq,
            Sym2.toFinset_mk_eq, Finset.card_pair huv.ne]
      · rintro ⟨K₁, e₁⟩ h1 ⟨K₂, e₂⟩ h2 heq'
        simp only [P₁, Finset.mem_filter, Finset.mem_product] at h1 h2
        dsimp only at heq' ⊢
        have heq_e : e₁ = e₂ := congrArg Sigma.fst heq'
        subst heq_e
        have heq_s : K₁ \ e₁.toFinset = K₂ \ e₁.toFinset := by
          simpa using congrArg Sigma.snd heq'
        have hs1 : e₁.toFinset ⊆ K₁ := fun x hx ↦ h1.2 x (by simpa using hx)
        have hs2 : e₁.toFinset ⊆ K₂ := fun x hx ↦ h2.2 x (by simpa using hx)
        refine Prod.ext (Finset.ext fun x ↦ ?_) rfl
        by_cases hx : x ∈ e₁.toFinset
        · exact ⟨fun _ ↦ hs2 hx, fun _ ↦ hs1 hx⟩
        · have hx1 : x ∈ K₁ ↔ x ∈ K₁ \ e₁.toFinset := by simp [hx]
          have hx2 : x ∈ K₂ ↔ x ∈ K₂ \ e₁.toFinset := by simp [hx]
          rw [hx1, hx2, heq_s]
      · intro ⟨e, S⟩ hmem
        rw [Finset.mem_sigma] at hmem
        obtain ⟨he, hS⟩ := hmem
        dsimp only at he hS
        rcases Finset.mem_map.mp hS with ⟨s, hs, hS_eq⟩
        rw [mem_cliqueFinset_iff] at hs
        induction e using Sym2.ind with | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        let K : Finset V := s(u, v).toFinset ∪ s.map (Function.Embedding.subtype _)
        have hdisj : Disjoint s(u, v).toFinset (s.map (Function.Embedding.subtype _)) := by
          rw [Finset.disjoint_left]
          intro x hx hxs
          rcases Finset.mem_map.mp hxs with ⟨⟨y, hy⟩, _, hyx⟩
          change y = x at hyx
          subst hyx
          have ha := Finset.mem_coe.mp hy
          rw [edgeCommonNeighbors_mk, Finset.mem_filter] at ha
          rw [Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h
          · exact G.loopless.irrefl _ (h ▸ ha.2.1)
          · exact G.loopless.irrefl _ (h ▸ ha.2.2)
        have hKcl : G.IsNClique t K := by
          refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
          · simp only [K, Finset.mem_coe, Finset.mem_union, Sym2.toFinset_mk_eq,
              Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
              Function.Embedding.coe_subtype, Subtype.exists, exists_and_right,
              exists_eq_right] at hx hy
            rcases hx with (rfl | rfl) | ⟨ha, ha_s⟩ <;>
              rcases hy with (rfl | rfl) | ⟨hb, hb_s⟩
            · exact (hxy rfl).elim
            · exact huv
            · rw [edgeCommonNeighbors_mk, Finset.mem_filter] at hb
              exact hb.2.1
            · exact huv.symm
            · exact (hxy rfl).elim
            · rw [edgeCommonNeighbors_mk, Finset.mem_filter] at hb
              exact hb.2.2
            · rw [edgeCommonNeighbors_mk, Finset.mem_filter] at ha
              exact ha.2.1.symm
            · rw [edgeCommonNeighbors_mk, Finset.mem_filter] at ha
              exact ha.2.2.symm
            · exact hs.1 ha_s hb_s (fun h ↦ hxy (congrArg Subtype.val h))
          · rw [Finset.card_union_of_disjoint hdisj, Sym2.toFinset_mk_eq,
              Finset.card_pair huv.ne, Finset.card_map, hs.card_eq]
            omega
        have hsub : ∀ x ∈ s(u, v), x ∈ K := fun x hx ↦
          Finset.mem_union_left _ (by simpa using hx)
        refine ⟨(K, s(u, v)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(mem_cliqueFinset_iff).mpr hKcl, he⟩, hsub⟩, ?_⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        dsimp only
        rw [show K \ s(u, v).toFinset = s.map (Function.Embedding.subtype _) by
          simp only [K, Finset.union_sdiff_cancel_left hdisj]]
        exact hS_eq
    rw [heq]
    simp only [P₂, Finset.card_sigma, Finset.card_map, cliqueCount_def]
  rw [← h1, h2]

/-- Edge-localized upper bound `choose t 2 * N(G, K_t) ≤ ∑ e ∈ E(G), choose w(e) (t - 2)` for
`2 ≤ t`. -/
theorem cliqueCount_mul_choose_two_le_sum_edgeWeight [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    t.choose 2 * cliqueCount G t ≤ ∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2) := by
  classical
  rw [sum_edgeFinset_cliqueCount_commonNeighbors G ht]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [cliqueCount_def]
  have hle : ((G.induce (edgeCommonNeighbors G e : Set V)).cliqueFinset (t - 2)).card ≤
      (Finset.univ.powersetCard (t - 2) :
        Finset (Finset (edgeCommonNeighbors G e : Set V))).card :=
    Finset.card_le_card fun s hs ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, (mem_cliqueFinset_iff.mp hs).card_eq⟩
  simpa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, edgeWeight_def] using hle

/-- Equality holds in `cliqueCount_mul_choose_two_le_sum_edgeWeight` for `4 ≤ t` iff every edge
of weight at least `t - 2` has a clique of common neighbors. -/
theorem cliqueCount_mul_choose_two_eq_sum_edgeWeight_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 4 ≤ t) :
    (t.choose 2 * cliqueCount G t = ∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2)) ↔
      ∀ e ∈ G.edgeFinset, t - 2 ≤ edgeWeight G e →
        G.IsClique (edgeCommonNeighbors G e : Set V) := by
  classical
  rw [sum_edgeFinset_cliqueCount_commonNeighbors G (by omega)]
  have hterm : ∀ e ∈ G.edgeFinset,
      cliqueCount (G.induce (edgeCommonNeighbors G e : Set V)) (t - 2) ≤
        (edgeWeight G e).choose (t - 2) := fun e _ ↦ by
    rw [cliqueCount_def]
    have hle : ((G.induce (edgeCommonNeighbors G e : Set V)).cliqueFinset (t - 2)).card ≤
        (Finset.univ.powersetCard (t - 2) :
          Finset (Finset (edgeCommonNeighbors G e : Set V))).card :=
      Finset.card_le_card fun s hs ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, (mem_cliqueFinset_iff.mp hs).card_eq⟩
    simpa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, edgeWeight_def] using hle
  rw [Finset.sum_eq_sum_iff_of_le hterm]
  refine forall₂_congr fun e _ ↦ ?_
  have hsub : ((G.induce (edgeCommonNeighbors G e : Set V)).cliqueFinset (t - 2)) ⊆
      Finset.univ.powersetCard (t - 2) := fun s hs ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, (mem_cliqueFinset_iff.mp hs).card_eq⟩
  have hcard_rhs : (edgeWeight G e).choose (t - 2) =
      (Finset.univ.powersetCard (t - 2) :
        Finset (Finset (edgeCommonNeighbors G e : Set V))).card := by
    simp [Finset.card_powersetCard, edgeWeight_def]
  have heq_iff :
      ((G.induce (edgeCommonNeighbors G e : Set V)).cliqueFinset (t - 2)).card =
          (Finset.univ.powersetCard (t - 2) :
            Finset (Finset (edgeCommonNeighbors G e : Set V))).card ↔
        ((G.induce (edgeCommonNeighbors G e : Set V)).cliqueFinset (t - 2)) =
          Finset.univ.powersetCard (t - 2) :=
    ⟨fun hcard ↦ Finset.eq_of_subset_of_card_le hsub (by omega), fun h ↦ by rw [h]⟩
  rw [cliqueCount_def, hcard_rhs, heq_iff]
  constructor
  · intro heq hw x hx y hy hxy
    let S := edgeCommonNeighbors G e
    have hS : t - 2 ≤ S.card := hw
    let pair : Finset (S : Set V) := {⟨x, hx⟩, ⟨y, hy⟩}
    have hpair_card : pair.card = 2 := Finset.card_pair (fun h ↦ hxy (congrArg Subtype.val h))
    have hrest_le : t - 2 - 2 ≤ (Finset.univ \ pair).card := by
      have hcard_S : Fintype.card (S : Set V) = S.card :=
        Fintype.card_of_subtype S (fun _ ↦ Iff.rfl)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_S,
        hpair_card]
      omega
    obtain ⟨rest, hrest_sub, hrest_card⟩ := Finset.exists_subset_card_eq hrest_le
    have hdisj : Disjoint pair rest :=
      Finset.disjoint_left.mpr fun z hz hz' ↦ (Finset.mem_sdiff.mp (hrest_sub hz')).2 hz
    let u := pair ∪ rest
    have hu_card : u.card = t - 2 := by
      rw [Finset.card_union_of_disjoint hdisj, hpair_card, hrest_card]
      omega
    have hu_mem : u ∈ (Finset.univ.powersetCard (t - 2) :
        Finset (Finset (S : Set V))) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ u, hu_card⟩
    rw [← heq, mem_cliqueFinset_iff] at hu_mem
    exact hu_mem.1 (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (fun h ↦ hxy (congrArg Subtype.val h))
  · intro hcl
    by_cases hw : t - 2 ≤ edgeWeight G e
    · ext s
      simp only [mem_cliqueFinset_iff, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        isNClique_iff]
      exact ⟨fun h ↦ h.2, fun hcard ↦ ⟨fun a _ b _ hab ↦
        hcl hw a.2 b.2 (fun h ↦ hab (Subtype.ext h)), hcard⟩⟩
    · have hzero1 :
          ((G.induce (edgeCommonNeighbors G e : Set V)).cliqueFinset (t - 2)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro s hs
        rw [mem_cliqueFinset_iff] at hs
        have h1 : s.card ≤ (edgeCommonNeighbors G e).card := by
          simpa using Finset.card_le_univ s
        rw [hs.card_eq, ← edgeWeight_def] at h1
        omega
      have hzero2 : (Finset.univ.powersetCard (t - 2) :
          Finset (Finset (edgeCommonNeighbors G e : Set V))).card = 0 := by
        have hcard_cn : Fintype.card (edgeCommonNeighbors G e : Set V) = edgeWeight G e :=
          (Fintype.card_of_subtype (edgeCommonNeighbors G e) (fun _ ↦ Iff.rfl)).trans
            (edgeWeight_def G e).symm
        rw [Finset.card_powersetCard, Finset.card_univ, hcard_cn]
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [Finset.card_eq_zero.mp hzero1, Finset.card_eq_zero.mp hzero2]

/-- Localized longest path length `p(e)`: maximum length of a simple path in `G` containing `e`
(`0` if `e` lies on no path, e.g., `e ∉ E(G)`). -/
noncomputable def edgeLongestPath (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  sSup {k : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ e ∈ p.edges ∧ p.length = k}

/-- Definitional expansion of `edgeLongestPath`. -/
theorem edgeLongestPath_def (G : SimpleGraph V) (e : Sym2 V) :
    edgeLongestPath G e =
      sSup {k : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ e ∈ p.edges ∧ p.length = k} :=
  rfl

/-- Maximum order `w(e)` of a clique in `G` containing both endpoints of `e` (`0` if `e` lies in
no clique). -/
noncomputable def edgeMaxCliqueOrder (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  sSup {k : ℕ | ∃ s : Finset V, G.IsNClique k s ∧ ∀ x ∈ e, x ∈ s}

/-- Definitional expansion of `edgeMaxCliqueOrder`. -/
theorem edgeMaxCliqueOrder_def (G : SimpleGraph V) (e : Sym2 V) :
    edgeMaxCliqueOrder G e =
      sSup {k : ℕ | ∃ s : Finset V, G.IsNClique k s ∧ ∀ x ∈ e, x ∈ s} :=
  rfl

/-- For a finite graph, the set of clique orders containing `e` is bounded above by `|V|`. -/
theorem bddAbove_edgeMaxCliqueOrder [Finite V] (G : SimpleGraph V) (e : Sym2 V) :
    BddAbove {k : ℕ | ∃ s : Finset V, G.IsNClique k s ∧ ∀ x ∈ e, x ∈ s} := by
  refine ⟨Nat.card V, ?_⟩
  rintro k ⟨s, hs, _⟩
  rw [← hs.card_eq]
  have _ : Fintype V := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card] using Finset.card_le_univ s

/-- Every edge in a finite graph belongs to a clique of order at least `2`. -/
theorem two_le_edgeMaxCliqueOrder [Finite V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    2 ≤ edgeMaxCliqueOrder G e := by
  classical
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  refine le_csSup (bddAbove_edgeMaxCliqueOrder G s(u, v)) ?_
  refine ⟨{u, v}, ⟨fun a ha b hb hab ↦ ?_, Finset.card_pair huv.ne⟩, ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact huv
    · exact huv.symm
    · exact (hab rfl).elim
  · intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp

/-- Any clique containing `u` and `v` has cardinality at most `edgeMaxCliqueOrder G s(u, v)`. -/
theorem card_le_edgeMaxCliqueOrder_of_isClique [Finite V] {G : SimpleGraph V}
    {K : Finset V} (hK : G.IsClique (K : Set V)) {u v : V} (hu : u ∈ K) (hv : v ∈ K) :
    K.card ≤ edgeMaxCliqueOrder G s(u, v) := by
  refine le_csSup (bddAbove_edgeMaxCliqueOrder G s(u, v)) ⟨K, ⟨hK, rfl⟩, fun x hx ↦ ?_⟩
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

/-- A graph is *diamond-free* if it contains no induced copy of `SimpleGraph.diamondGraph`. -/
def IsDiamondFree (G : SimpleGraph V) : Prop :=
  IsEmpty (SimpleGraph.diamondGraph ↪g G)

/-- Definitional expansion of `IsDiamondFree`. -/
theorem isDiamondFree_def (G : SimpleGraph V) :
    IsDiamondFree G ↔ IsEmpty (SimpleGraph.diamondGraph ↪g G) :=
  Iff.rfl

/-- A graph is diamond-free if and only if the common neighbors of every pair of adjacent
vertices induce a clique. -/
theorem isDiamondFree_iff_forall_adj_isClique_inter (G : SimpleGraph V) :
    IsDiamondFree G ↔
      ∀ ⦃u v : V⦄, G.Adj u v → G.IsClique (G.neighborSet u ∩ G.neighborSet v) := by
  rw [isDiamondFree_def, isEmpty_iff]
  constructor
  · intro hno u v huv x hx y hy hxy
    by_contra hnadj
    have hxu : G.Adj u x := (G.mem_neighborSet u x).mp hx.1
    have hxv : G.Adj v x := (G.mem_neighborSet v x).mp hx.2
    have hyu : G.Adj u y := (G.mem_neighborSet u y).mp hy.1
    have hyv : G.Adj v y := (G.mem_neighborSet v y).mp hy.2
    have hx_ne_u : x ≠ u := (G.ne_of_adj hxu).symm
    have hx_ne_v : x ≠ v := (G.ne_of_adj hxv).symm
    have hy_ne_u : y ≠ u := (G.ne_of_adj hyu).symm
    have hy_ne_v : y ≠ v := (G.ne_of_adj hyv).symm
    have hyx : ¬ G.Adj y x := fun h ↦ hnadj h.symm
    let f : Fin 4 → V := ![x, u, v, y]
    have hinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp only [f] at hab ⊢ <;>
        first
          | exact (hx_ne_u hab).elim
          | exact (hx_ne_v hab).elim
          | exact (hxy hab).elim
          | exact (hx_ne_u hab.symm).elim
          | exact (huv.ne hab).elim
          | exact (hy_ne_u hab.symm).elim
          | exact (hx_ne_v hab.symm).elim
          | exact (huv.ne hab.symm).elim
          | exact (hy_ne_v hab.symm).elim
          | exact (hxy hab.symm).elim
          | exact (hy_ne_u hab).elim
          | exact (hy_ne_v hab).elim
    refine hno ⟨⟨f, hinj⟩, ?_⟩
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [f, diamondGraph_adj, huv, huv.symm, hxu, hxu.symm, hxv, hxv.symm,
        hyu, hyu.symm, hyv, hyv.symm, hnadj, hyx]
  · intro hcl f
    have huv : G.Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
    have hx : f 0 ∈ G.neighborSet (f 1) ∩ G.neighborSet (f 2) :=
      ⟨f.map_rel_iff.mpr (by decide), f.map_rel_iff.mpr (by decide)⟩
    have hy : f 3 ∈ G.neighborSet (f 1) ∩ G.neighborSet (f 2) :=
      ⟨f.map_rel_iff.mpr (by decide), f.map_rel_iff.mpr (by decide)⟩
    have h03 : f 0 ≠ f 3 := f.injective.ne (by decide)
    have hadj : G.Adj (f 0) (f 3) := hcl huv hx hy h03
    have hfalse : diamondGraph.Adj 0 3 := f.map_rel_iff.mp hadj
    exact (by decide : ¬ diamondGraph.Adj 0 3) hfalse

/-- Every connected component of `G` induces a clique in `G`. -/
def IsComponentCliques (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, ∀ u ∈ C.supp, ∀ v ∈ C.supp, u ≠ v → G.Adj u v

/-- Definitional expansion of `IsComponentCliques`. -/
theorem isComponentCliques_def (G : SimpleGraph V) :
    IsComponentCliques G ↔
      ∀ C : G.ConnectedComponent, ∀ u ∈ C.supp, ∀ v ∈ C.supp, u ≠ v → G.Adj u v :=
  Iff.rfl

/-- `IsComponentCliques G` holds iff every connected component induces `⊤`. -/
theorem isComponentCliques_iff_induce_eq_top (G : SimpleGraph V) :
    IsComponentCliques G ↔ ∀ C : G.ConnectedComponent, G.induce C.supp = ⊤ := by
  constructor
  · intro h C
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
    exact ⟨fun hadj ↦ G.ne_of_adj hadj, fun huv ↦ h C u hu v hv huv⟩
  · intro h C u hu v hv huv
    have htop : (⊤ : SimpleGraph C.supp).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      simpa [Subtype.mk.injEq] using huv
    change (G.induce C.supp).Adj ⟨u, hu⟩ ⟨v, hv⟩
    rw [h C]
    exact htop

/-- Equivalence between `IsComponentCliques G` and transitivity of adjacency (each neighborhood is
a clique). -/
theorem isComponentCliques_iff_forall_neighborSet_isClique (G : SimpleGraph V) :
    IsComponentCliques G ↔ ∀ v : V, G.IsClique (G.neighborSet v) := by
  constructor
  · intro h v a ha b hb hab
    let C := G.connectedComponentMk v
    have haC : a ∈ C.supp :=
      (C.mem_supp_congr_adj ((G.mem_neighborSet v a).mp ha).symm).mpr rfl
    have hbC : b ∈ C.supp :=
      (C.mem_supp_congr_adj ((G.mem_neighborSet v b).mp hb).symm).mpr rfl
    exact h C a haC b hbC hab
  · intro h C u hu v hv huv
    have hreach : G.Reachable u v := ConnectedComponent.eq.mp (hu.trans hv.symm)
    obtain ⟨w⟩ := hreach
    have hadj : ∀ {a b : V} (p : G.Walk a b), a ≠ b → G.Adj a b := by
      intro a b p
      induction p with
      | nil => intro hne; exact (hne rfl).elim
      | @cons x y z hxy q ih =>
        intro hxz
        by_cases hyz : y = z
        · subst hyz; exact hxy
        · exact h y hxy.symm (ih hyz) hxz
    exact hadj w huv

end LocalizedParameters

end Papers.arxiv_2508_20946
