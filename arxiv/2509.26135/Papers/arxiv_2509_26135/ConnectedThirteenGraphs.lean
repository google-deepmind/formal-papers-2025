module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Demianowicz, "Progress in the study
   of the (non)existence of genuinely unextendible product bases", arXiv:2509.26135 (v3),
   https://arxiv.org/abs/2509.26135, DOI: https://doi.org/10.1007/s11128-026-05072-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26135.SmallObstructions

/-!
# Graph `M_{5057}` and `O_3` Minimality Witness Graphs

Formalization of Section III.C.2, Section III.C.3, Lemma 3, Eq. (5)–(6), and the four minimality
witness graphs showing no proper subset of `O_3 = {C_4, H_5, K_5, A_6}` suffices to
characterize 13-vertex 4-regular `FOR(3)` graphs.

## Main declarations

* `Papers.arxiv_2509_26135.graphM5057`, `Papers.arxiv_2509_26135.isRegularOfDegree_graphM5057`,
  `Papers.arxiv_2509_26135.connected_graphM5057`, `Papers.arxiv_2509_26135.hasFOR_graphM5057_3`,
  `Papers.arxiv_2509_26135.graphM5057_for3_projEq`,
  `Papers.arxiv_2509_26135.not_hasLocalSpanning_5_graphM5057`.
* `Papers.arxiv_2509_26135.graphM4`, `Papers.arxiv_2509_26135.graphM9048`,
  `Papers.arxiv_2509_26135.graphWK5`, `Papers.arxiv_2509_26135.graphM5059`,
  `Papers.arxiv_2509_26135.graphM503`.

## Source correspondence & errata

* Figures 4–8, Section III.C.2–III.C.3, Eq. (5)–(6), and Lemma 3 in
  `GUPB-forbidden-induced-arXiv-v2.tex` (`arXiv:2509.26135v3`).
* Figure 6 caption (line 1149) writes `$K_3$` highlighted in `$M_{503}$`; the highlighted 5-vertex
  induced subgraph `{v_1, v_2, v_3, v_4, v_8}` is `$K_5$` (the kite graph).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open scoped InnerProductSpace
open Finset Module SimpleGraph

private def mkFinEmbedding {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (g : Fin m → Fin n) (hinj : ∀ i j, g i = g j → i = j)
    (hrel : ∀ i j, H.Adj (g i) (g j) ↔ G.Adj i j) : G ↪g H :=
  { toFun := g, inj' := hinj, map_rel_iff' := fun {i j} ↦ hrel i j }

private lemma false_of_projEq_adj_not_adj {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {f : V → QuditSpace d} (hf : IsFaithfulOrthogonalRep G d f) {u v : V}
    (hp : ProjEq (f u) (f v)) (w : V) (huw : G.Adj u w) (hvw : ¬ G.Adj v w) : False := by
  have hm : w ∈ G.neighborSet u := huw; rw [hf.neighborSet_eq_of_projEq hp] at hm; exact hvw hm

private theorem isRegularOfDegree_fin13 {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj]
    (h : ∀ v : Fin 13, (univ.filter (fun w ↦ G.Adj v w)).card = 4) :
    G.IsRegularOfDegree 4 := fun v ↦ by
  rw [degree, neighborFinset_eq_filter]; exact h v

private lemma reachable_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (a b : V), l.head? = some a → l.getLast? = some b →
      l.IsChain G.Adj → G.Reachable a b
  | [], _, _, h, _, _ => by simp at h
  | [x], a, b, hh, hl, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hh; subst hl; exact Reachable.refl x
  | x :: y :: t, a, b, hh, hl, hc => by
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      rw [List.isChain_cons_cons] at hc
      have hlast : (y :: t).getLast? = some b := by simpa using hl
      exact (hc.1.reachable).trans (reachable_of_chain (y :: t) y b rfl hlast hc.2)

private theorem connected_fin13_of_paths {G : SimpleGraph (Fin 13)}
    (paths : Fin 13 → List (Fin 13))
    (h : ∀ i : Fin 13, (paths i).head? = some 0 ∧ (paths i).getLast? = some i ∧
      (paths i).IsChain G.Adj) : G.Connected :=
  ⟨fun u v ↦ ((reachable_of_chain (paths u) 0 u (h u).1 (h u).2.1 (h u).2.2).symm).trans
    (reachable_of_chain (paths v) 0 v (h v).1 (h v).2.1 (h v).2.2)⟩

private def nbrList13 (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj] (v : Fin 13) :
    List (Fin 13) :=
  (List.finRange 13).filter fun w ↦ decide (G.Adj v w)

private lemma mem_nbrList13 {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj] {v w : Fin 13} :
    w ∈ nbrList13 G v ↔ G.Adj v w := by
  simp [nbrList13, List.mem_filter, List.mem_finRange]

private def checkNoC4_13 (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj] : Bool :=
  !(List.finRange 13).any fun v0 ↦
    let N := nbrList13 G v0
    N.any fun v1 ↦ N.any fun v2 ↦ N.any fun v3 ↦
      decide (G.Adj v1 v2 ∧ G.Adj v1 v3 ∧ G.Adj v2 v3)

private theorem clique4Free_of_check {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj]
    (h : checkNoC4_13 G = true) : IsEmpty (clique4Graph ↪g G) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 : ∀ x, ¬ (x ∈ List.finRange 13 ∧
      ((nbrList13 G x).any fun v1 ↦ (nbrList13 G x).any fun v2 ↦
        (nbrList13 G x).any fun v3 ↦ decide (G.Adj v1 v2 ∧ G.Adj v1 v3 ∧ G.Adj v2 v3)) = true) := by
    simpa [checkNoC4_13] using h
  have hv := h1 (e 0)
  simp only [List.mem_finRange, true_and, List.any_eq_true, mem_nbrList13, decide_eq_true_eq,
    not_exists, not_and] at hv
  exact hv (e 1) (e.map_rel_iff.mpr (by decide : clique4Graph.Adj 0 1))
    (e 2) (e.map_rel_iff.mpr (by decide : clique4Graph.Adj 0 2))
    (e 3) (e.map_rel_iff.mpr (by decide : clique4Graph.Adj 0 3))
    (e.map_rel_iff.mpr (by decide : clique4Graph.Adj 1 2))
    (e.map_rel_iff.mpr (by decide : clique4Graph.Adj 1 3))
    (e.map_rel_iff.mpr (by decide : clique4Graph.Adj 2 3))

private def checkNoH5_13 (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj] : Bool :=
  !(List.finRange 13).any fun v0 ↦
    let N0 := nbrList13 G v0
    N0.any fun v1 ↦
      ((N0.filter fun v2 ↦ decide (G.Adj v1 v2)).any fun v2 ↦
        ((N0.filter fun v3 ↦ decide (¬ G.Adj v1 v3 ∧ ¬ G.Adj v2 v3 ∧ v3 ≠ v1 ∧ v3 ≠ v2)).any
          fun v3 ↦ ((nbrList13 G v1).filter fun v4 ↦
            decide (G.Adj v3 v4 ∧ ¬ G.Adj v0 v4 ∧ ¬ G.Adj v2 v4)).any fun _ ↦ true))

private theorem houseFree_of_check {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj]
    (h : checkNoH5_13 G = true) : IsEmpty (houseGraph ↪g G) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 : ∀ v0 : Fin 13, ∀ v1 ∈ nbrList13 G v0,
      ∀ v2 ∈ (nbrList13 G v0).filter fun v2 ↦ decide (G.Adj v1 v2),
      ∀ v3 ∈ (nbrList13 G v0).filter fun v3 ↦
        decide (¬ G.Adj v1 v3 ∧ ¬ G.Adj v2 v3 ∧ v3 ≠ v1 ∧ v3 ≠ v2),
      ∀ v4 ∈ (nbrList13 G v1).filter fun v4 ↦
        decide (G.Adj v3 v4 ∧ ¬ G.Adj v0 v4 ∧ ¬ G.Adj v2 v4), False := by
    simpa [checkNoH5_13] using h
  refine h1 (e 0) (e 1) (mem_nbrList13.mpr (e.map_rel_iff.mpr (by decide : houseGraph.Adj 0 1)))
    (e 2) (List.mem_filter.mpr
      ⟨mem_nbrList13.mpr (e.map_rel_iff.mpr (by decide : houseGraph.Adj 0 2)),
       decide_eq_true (e.map_rel_iff.mpr (by decide : houseGraph.Adj 1 2))⟩)
    (e 3) (List.mem_filter.mpr
      ⟨mem_nbrList13.mpr (e.map_rel_iff.mpr (by decide : houseGraph.Adj 0 3)),
       decide_eq_true ⟨fun hg ↦ (by decide : ¬ houseGraph.Adj 1 3) (e.map_rel_iff.mp hg),
         fun hg ↦ (by decide : ¬ houseGraph.Adj 2 3) (e.map_rel_iff.mp hg),
         e.injective.ne (by decide), e.injective.ne (by decide)⟩⟩)
    (e 4) (List.mem_filter.mpr
      ⟨mem_nbrList13.mpr (e.map_rel_iff.mpr (by decide : houseGraph.Adj 1 4)),
       decide_eq_true ⟨e.map_rel_iff.mpr (by decide : houseGraph.Adj 3 4),
         fun hg ↦ (by decide : ¬ houseGraph.Adj 0 4) (e.map_rel_iff.mp hg),
         fun hg ↦ (by decide : ¬ houseGraph.Adj 2 4) (e.map_rel_iff.mp hg)⟩⟩)

private def checkNoK5_13 (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj] : Bool :=
  !(List.finRange 13).any fun v0 ↦
    let N0 := nbrList13 G v0
    N0.any fun v1 ↦
      ((N0.filter fun v2 ↦ decide (G.Adj v1 v2)).any fun v2 ↦
        ((N0.filter fun v3 ↦ decide (G.Adj v1 v3 ∧ ¬ G.Adj v2 v3 ∧ v2 ≠ v3)).any fun v3 ↦
          ((nbrList13 G v2).filter fun v4 ↦
            decide (¬ G.Adj v0 v4 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v3 v4)).any fun _ ↦ true))

private theorem kiteFree_of_check {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj]
    (h : checkNoK5_13 G = true) : IsEmpty (kiteGraph ↪g G) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 : ∀ v0 : Fin 13, ∀ v1 ∈ nbrList13 G v0,
      ∀ v2 ∈ (nbrList13 G v0).filter fun v2 ↦ decide (G.Adj v1 v2),
      ∀ v3 ∈ (nbrList13 G v0).filter fun v3 ↦ decide (G.Adj v1 v3 ∧ ¬ G.Adj v2 v3 ∧ v2 ≠ v3),
      ∀ v4 ∈ (nbrList13 G v2).filter fun v4 ↦
        decide (¬ G.Adj v0 v4 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v3 v4), False := by
    simpa [checkNoK5_13] using h
  refine h1 (e 0) (e 1) (mem_nbrList13.mpr (e.map_rel_iff.mpr (by decide : kiteGraph.Adj 0 1)))
    (e 2) (List.mem_filter.mpr
      ⟨mem_nbrList13.mpr (e.map_rel_iff.mpr (by decide : kiteGraph.Adj 0 2)),
       decide_eq_true (e.map_rel_iff.mpr (by decide : kiteGraph.Adj 1 2))⟩)
    (e 3) (List.mem_filter.mpr
      ⟨mem_nbrList13.mpr (e.map_rel_iff.mpr (by decide : kiteGraph.Adj 0 3)),
       decide_eq_true ⟨e.map_rel_iff.mpr (by decide : kiteGraph.Adj 1 3),
         fun hg ↦ (by decide : ¬ kiteGraph.Adj 2 3) (e.map_rel_iff.mp hg),
         e.injective.ne (by decide)⟩⟩)
    (e 4) (List.mem_filter.mpr
      ⟨mem_nbrList13.mpr (e.map_rel_iff.mpr (by decide : kiteGraph.Adj 2 4)),
       decide_eq_true ⟨fun hg ↦ (by decide : ¬ kiteGraph.Adj 0 4) (e.map_rel_iff.mp hg),
         fun hg ↦ (by decide : ¬ kiteGraph.Adj 1 4) (e.map_rel_iff.mp hg),
         fun hg ↦ (by decide : ¬ kiteGraph.Adj 3 4) (e.map_rel_iff.mp hg)⟩⟩)

private def checkNoA6_13 (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj] : Bool :=
  !(List.finRange 13).any fun v4 ↦
    let N4 := nbrList13 G v4
    N4.any fun v0 ↦
      ((N4.filter fun v1 ↦ decide (v0 ≠ v1 ∧ ¬ G.Adj v0 v1)).any fun v1 ↦
        (((nbrList13 G v0).filter fun v5 ↦ decide (G.Adj v1 v5 ∧ ¬ G.Adj v4 v5 ∧ v4 ≠ v5)).any
          fun v5 ↦
            ((nbrList13 G v0).filter fun v3 ↦
              decide (¬ G.Adj v1 v3 ∧ ¬ G.Adj v4 v3 ∧ ¬ G.Adj v5 v3)).any fun v3 ↦
              ((nbrList13 G v5).filter fun v2 ↦
                decide (¬ G.Adj v0 v2 ∧ ¬ G.Adj v1 v2 ∧ ¬ G.Adj v4 v2 ∧ v2 ≠ v3)).any
                fun _ ↦ true))

private theorem a6Free_of_check {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj]
    (h : checkNoA6_13 G = true) : IsEmpty (a6Graph ↪g G) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 : ∀ v4 : Fin 13, ∀ v0 ∈ nbrList13 G v4,
      ∀ v1 ∈ (nbrList13 G v4).filter fun v1 ↦ decide (v0 ≠ v1 ∧ ¬ G.Adj v0 v1),
      ∀ v5 ∈ (nbrList13 G v0).filter fun v5 ↦ decide (G.Adj v1 v5 ∧ ¬ G.Adj v4 v5 ∧ v4 ≠ v5),
      ∀ v3 ∈ (nbrList13 G v0).filter fun v3 ↦
        decide (¬ G.Adj v1 v3 ∧ ¬ G.Adj v4 v3 ∧ ¬ G.Adj v5 v3),
      ∀ v2 ∈ (nbrList13 G v5).filter fun v2 ↦
        decide (¬ G.Adj v0 v2 ∧ ¬ G.Adj v1 v2 ∧ ¬ G.Adj v4 v2 ∧ v2 ≠ v3), False := by
    simpa [checkNoA6_13] using h
  refine h1 (e 4) (e 0) (mem_nbrList13.mpr (e.map_rel_iff.mpr (by decide : a6Graph.Adj 4 0)))
    (e 1) (List.mem_filter.mpr ⟨mem_nbrList13.mpr (e.map_rel_iff.mpr (by decide : a6Graph.Adj 4 1)),
      decide_eq_true ⟨e.injective.ne (by decide),
        fun hg ↦ (by decide : ¬ a6Graph.Adj 0 1) (e.map_rel_iff.mp hg)⟩⟩)
    (e 5) (List.mem_filter.mpr ⟨mem_nbrList13.mpr (e.map_rel_iff.mpr (by decide : a6Graph.Adj 0 5)),
      decide_eq_true ⟨e.map_rel_iff.mpr (by decide : a6Graph.Adj 1 5),
        fun hg ↦ (by decide : ¬ a6Graph.Adj 4 5) (e.map_rel_iff.mp hg),
        e.injective.ne (by decide)⟩⟩)
    (e 3) (List.mem_filter.mpr ⟨mem_nbrList13.mpr (e.map_rel_iff.mpr (by decide : a6Graph.Adj 0 3)),
      decide_eq_true ⟨fun hg ↦ (by decide : ¬ a6Graph.Adj 1 3) (e.map_rel_iff.mp hg),
        fun hg ↦ (by decide : ¬ a6Graph.Adj 4 3) (e.map_rel_iff.mp hg),
        fun hg ↦ (by decide : ¬ a6Graph.Adj 5 3) (e.map_rel_iff.mp hg)⟩⟩)
    (e 2) (List.mem_filter.mpr ⟨mem_nbrList13.mpr (e.map_rel_iff.mpr (by decide : a6Graph.Adj 5 2)),
      decide_eq_true ⟨fun hg ↦ (by decide : ¬ a6Graph.Adj 0 2) (e.map_rel_iff.mp hg),
        fun hg ↦ (by decide : ¬ a6Graph.Adj 1 2) (e.map_rel_iff.mp hg),
        fun hg ↦ (by decide : ¬ a6Graph.Adj 4 2) (e.map_rel_iff.mp hg),
        e.injective.ne (by decide)⟩⟩)

/-! ### 1. The Unique Connected 13-Vertex 4-Regular `FOR(3)` Graph `M_{5057}` -/

/-- The connected 13-vertex 4-regular graph `M_{5057}` (Figure 8, 0-indexed `v_1..v_{13}`). -/
abbrev graphM5057 : SimpleGraph (Fin 13) :=
  mkFinGraph (fun i j ↦ [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5),
    (2, 6), (2, 7), (3, 6), (3, 7), (4, 8), (4, 9), (4, 10), (5, 8), (5, 9), (5, 10),
    (6, 7), (6, 11), (7, 12), (8, 11), (8, 12), (9, 11), (9, 12), (10, 11), (10, 12)].any
      fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The graph `graphM5057` is 4-regular. -/
theorem isRegularOfDegree_graphM5057 : graphM5057.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin13 (by decide)

/-- The graph `graphM5057` is connected. -/
theorem connected_graphM5057 : graphM5057.Connected :=
  connected_fin13_of_paths
    ![[0], [0, 1], [0, 2], [0, 3], [0, 4], [0, 1, 5], [0, 2, 6], [0, 2, 7],
      [0, 4, 8], [0, 4, 9], [0, 4, 10], [0, 2, 6, 11], [0, 2, 7, 12]] (by decide)

/-- The graph `graphM5057` is `O_3`-free. -/
theorem isO3Free_graphM5057 : IsO3Free graphM5057 :=
  ⟨clique4Free_of_check (by decide), houseFree_of_check (by decide),
   kiteFree_of_check (by decide), a6Free_of_check (by decide)⟩

/-- Helper reducing a real-integer `FOR(3)` check to finite integer arithmetic. -/
private theorem isFOR3_of_intVecs {n : ℕ} (G : SimpleGraph (Fin n))
    (t : Fin n → ℤ × ℤ × ℤ)
    (hcheck : ∀ i j : Fin n, G.Adj i j ↔ (t i).1 * (t j).1 + (t i).2.1 * (t j).2.1 +
      (t i).2.2 * (t j).2.2 = 0) :
    IsFaithfulOrthogonalRep G 3 (fun i ↦ ket3 (t i).1 (t i).2.1 (t i).2.2) := fun i j ↦ by
  rw [hcheck i j, inner_ket3]
  have hstar (z : ℤ) : star (z : ℂ) = (z : ℂ) := Complex.conj_ofReal z
  simp only [hstar]
  norm_cast

/-- The graph `graphM5057` admits an explicit `FOR(3)` given in Equation (5). -/
theorem hasFOR_graphM5057_3 : HasFOR graphM5057 3 :=
  let t : Fin 13 → ℤ × ℤ × ℤ :=
    ![(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 1), (0, 2, -3), (2, 0, -1), (1, -1, 0),
      (1, 1, 0), (1, 3, 2), (1, 3, 2), (1, 3, 2), (1, 1, -2), (1, -1, 1)]
  ⟨_, isFOR3_of_intVecs graphM5057 t (by decide)⟩

/-- Lemma 3: in any `FOR(3)` of `graphM5057`, vertices `{v_3, v_4}`
(`2, 3`) and `{v_9, v_{10}, v_{11}}` (`8, 9, 10`) are pairwise projectively equal. -/
theorem graphM5057_for3_projEq {f : Fin 13 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphM5057 3 f) :
    ProjEq (f 2) (f 3) ∧ ProjEq (f 8) (f 9) ∧ ProjEq (f 9) (f 10) := by
  have h23 : ProjEq (f 2) (f 3) := (diamondGraph_for3_projEq
    (hf.comp_embedding (mkFinEmbedding ![0, 2, 1, 3] (by decide) (by decide)))).1
  have h45 : ¬ ProjEq (f 4) (f 5) := fun hp ↦
    false_of_projEq_adj_not_adj hf hp 0 (by decide) (by decide)
  have h9_10 : ProjEq (f 9) (f 10) := (squareGraph_for3_projEq
    (hf.comp_embedding (mkFinEmbedding ![4, 9, 5, 10] (by decide) (by decide)))).resolve_left h45
  have h8_10 : ProjEq (f 8) (f 10) := (squareGraph_for3_projEq
    (hf.comp_embedding (mkFinEmbedding ![4, 8, 5, 10] (by decide) (by decide)))).resolve_left h45
  exact ⟨h23, h8_10.trans h9_10.symm, h9_10⟩

/-- Equation (6): no `FOR(3)` of `graphM5057` satisfies the 5-tuple spanning condition
(`HasLocalSpanning 5`). -/
theorem not_hasLocalSpanning_5_graphM5057 {f : Fin 13 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphM5057 3 f) : ¬ HasLocalSpanning 5 f := by
  intro hspan
  obtain ⟨h23, h89, h910⟩ := graphM5057_for3_projEq hf
  rcases h23.symm with ⟨c₃, -, hc₃⟩
  rcases h89.symm with ⟨c₉, -, hc₉⟩
  rcases (h89.trans h910).symm with ⟨c₁₀, -, hc₁₀⟩
  let S : Finset (Fin 13) := {2, 3, 8, 9, 10}
  have htop : Submodule.span ℂ (f '' (S : Set (Fin 13))) = ⊤ := hspan S (by decide)
  let g : Fin 2 → QuditSpace 3 := ![f 2, f 8]
  let W := Submodule.span ℂ (Set.range g)
  have hle : Submodule.span ℂ (f '' (S : Set (Fin 13))) ≤ W := by
    rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩
    simp only [S, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> [exact Submodule.subset_span ⟨0, rfl⟩;
      exact hc₃ ▸ W.smul_mem c₃ (Submodule.subset_span ⟨0, rfl⟩);
      exact Submodule.subset_span ⟨1, rfl⟩;
      exact hc₉ ▸ W.smul_mem c₉ (Submodule.subset_span ⟨1, rfl⟩);
      exact hc₁₀ ▸ W.smul_mem c₁₀ (Submodule.subset_span ⟨1, rfl⟩)]
  rw [htop, top_le_iff] at hle
  have hfinW : finrank ℂ W ≤ 2 := by simpa [W, Set.finrank] using finrank_range_le_card g
  rw [hle, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hfinW; omega

/-! ### 2. Minimality Witnesses for `O_3` and Figure 6 Graph `M_{503}` -/

/-- The 13-vertex connected 4-regular graph `M_4` (Figure 4): contains `C_4` and avoids
`H_5`, `K_5`, and `A_6`. -/
abbrev graphM4 : SimpleGraph (Fin 13) :=
  mkFinGraph (fun i j ↦ [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4),
    (3, 5), (4, 5), (5, 6), (5, 7), (6, 8), (6, 9), (6, 10), (7, 8), (7, 9), (7, 10), (8, 11),
    (8, 12), (9, 11), (9, 12), (10, 11), (10, 12), (11, 12)].any
      fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

theorem isRegularOfDegree_graphM4 : graphM4.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin13 (by decide)

theorem connected_graphM4 : graphM4.Connected :=
  connected_fin13_of_paths
    ![[0], [0, 1], [0, 2], [0, 3], [0, 4], [0, 3, 5], [0, 3, 5, 6], [0, 3, 5, 7],
      [0, 3, 5, 6, 8], [0, 3, 5, 6, 9], [0, 3, 5, 6, 10], [0, 3, 5, 6, 8, 11],
      [0, 3, 5, 6, 8, 12]] (by decide)

theorem clique4Graph_embeds_graphM4 : Nonempty (clique4Graph ↪g graphM4) :=
  ⟨mkFinEmbedding ![0, 1, 2, 3] (by decide) (by decide)⟩

theorem graphM4_avoids_other_O3 :
    IsEmpty (houseGraph ↪g graphM4) ∧ IsEmpty (kiteGraph ↪g graphM4) ∧
      IsEmpty (a6Graph ↪g graphM4) :=
  ⟨houseFree_of_check (by decide), kiteFree_of_check (by decide), a6Free_of_check (by decide)⟩

/-- The 13-vertex connected 4-regular graph `M_{9048}` (Figure 5): contains `H_5` and avoids
`C_4`, `K_5`, and `A_6`. -/
abbrev graphM9048 : SimpleGraph (Fin 13) :=
  mkFinGraph (fun i j ↦ [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (2, 7), (2, 8),
    (3, 4), (3, 5), (3, 6), (4, 7), (4, 8), (5, 9), (5, 10), (6, 9), (6, 10), (7, 11), (7, 12),
    (8, 11), (8, 12), (9, 11), (9, 12), (10, 11), (10, 12)].any
      fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

theorem isRegularOfDegree_graphM9048 : graphM9048.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin13 (by decide)

theorem connected_graphM9048 : graphM9048.Connected :=
  connected_fin13_of_paths
    ![[0], [0, 1], [0, 2], [0, 3], [0, 4], [0, 1, 5], [0, 1, 6], [0, 2, 7],
      [0, 2, 8], [0, 1, 5, 9], [0, 1, 5, 10], [0, 2, 7, 11], [0, 2, 7, 12]] (by decide)

theorem houseGraph_embeds_graphM9048 : Nonempty (houseGraph ↪g graphM9048) :=
  ⟨mkFinEmbedding ![0, 1, 2, 3, 5] (by decide) (by decide)⟩

theorem graphM9048_avoids_other_O3 :
    IsEmpty (clique4Graph ↪g graphM9048) ∧ IsEmpty (kiteGraph ↪g graphM9048) ∧
      IsEmpty (a6Graph ↪g graphM9048) :=
  ⟨clique4Free_of_check (by decide), kiteFree_of_check (by decide), a6Free_of_check (by decide)⟩

/-- Witness graph `W_{K_5}` obtained from `M_{5057}` by swapping `{0,1},{6,11}` for
`{0,6},{1,11}`: contains `K_5` and avoids `C_4`, `H_5`, and `A_6`. -/
abbrev graphWK5 : SimpleGraph (Fin 13) :=
  mkFinGraph (fun i j ↦ [(0, 2), (0, 3), (0, 4), (0, 6), (1, 2), (1, 3), (1, 5), (1, 11),
    (2, 6), (2, 7), (3, 6), (3, 7), (4, 8), (4, 9), (4, 10), (5, 8), (5, 9), (5, 10),
    (6, 7), (7, 12), (8, 11), (8, 12), (9, 11), (9, 12), (10, 11), (10, 12)].any
      fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

theorem isRegularOfDegree_graphWK5 : graphWK5.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin13 (by decide)

theorem connected_graphWK5 : graphWK5.Connected :=
  connected_fin13_of_paths
    ![[0], [0, 2, 1], [0, 2], [0, 3], [0, 4], [0, 2, 1, 5], [0, 6], [0, 2, 7],
      [0, 4, 8], [0, 4, 9], [0, 4, 10], [0, 4, 8, 11], [0, 2, 7, 12]] (by decide)

theorem kiteGraph_embeds_graphWK5 : Nonempty (kiteGraph ↪g graphWK5) :=
  ⟨mkFinEmbedding ![2, 6, 0, 7, 4] (by decide) (by decide)⟩

theorem graphWK5_avoids_other_O3 :
    IsEmpty (clique4Graph ↪g graphWK5) ∧ IsEmpty (houseGraph ↪g graphWK5) ∧
      IsEmpty (a6Graph ↪g graphWK5) :=
  ⟨clique4Free_of_check (by decide), houseFree_of_check (by decide), a6Free_of_check (by decide)⟩

/-- The 13-vertex connected 4-regular graph `M_{5059}` (Figure 7): contains `A_6` and avoids
`C_4`, `H_5`, and `K_5`. -/
abbrev graphM5059 : SimpleGraph (Fin 13) :=
  mkFinGraph (fun i j ↦ [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 6), (2, 7),
    (3, 6), (3, 7), (4, 8), (4, 9), (4, 10), (5, 8), (5, 9), (5, 10), (6, 8), (6, 11), (7, 8),
    (7, 12), (9, 11), (9, 12), (10, 11), (10, 12), (11, 12)].any
      fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

theorem isRegularOfDegree_graphM5059 : graphM5059.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin13 (by decide)

theorem connected_graphM5059 : graphM5059.Connected :=
  connected_fin13_of_paths
    ![[0], [0, 1], [0, 2], [0, 3], [0, 4], [0, 1, 5], [0, 2, 6], [0, 2, 7],
      [0, 4, 8], [0, 4, 9], [0, 4, 10], [0, 2, 6, 11], [0, 2, 7, 12]] (by decide)

theorem a6Graph_embeds_graphM5059 : Nonempty (a6Graph ↪g graphM5059) :=
  ⟨mkFinEmbedding ![4, 5, 12, 0, 8, 9] (by decide) (by decide)⟩

theorem graphM5059_avoids_other_O3 :
    IsEmpty (clique4Graph ↪g graphM5059) ∧ IsEmpty (houseGraph ↪g graphM5059) ∧
      IsEmpty (kiteGraph ↪g graphM5059) :=
  ⟨clique4Free_of_check (by decide), houseFree_of_check (by decide), kiteFree_of_check (by decide)⟩

/-- No three-element subset of `O_3 = {C_4, H_5, K_5, A_6}` eliminates every connected 13-vertex
4-regular graph other than `graphM5057`. -/
theorem o3_minimality_witnesses :
    (graphM4.IsRegularOfDegree 4 ∧ graphM4.Connected ∧ ¬ Nonempty (graphM4 ≃g graphM5057) ∧
      IsEmpty (houseGraph ↪g graphM4) ∧ IsEmpty (kiteGraph ↪g graphM4) ∧
      IsEmpty (a6Graph ↪g graphM4)) ∧
    (graphM9048.IsRegularOfDegree 4 ∧ graphM9048.Connected ∧ ¬ Nonempty (graphM9048 ≃g graphM5057) ∧
      IsEmpty (clique4Graph ↪g graphM9048) ∧ IsEmpty (kiteGraph ↪g graphM9048) ∧
      IsEmpty (a6Graph ↪g graphM9048)) ∧
    (graphWK5.IsRegularOfDegree 4 ∧ graphWK5.Connected ∧ ¬ Nonempty (graphWK5 ≃g graphM5057) ∧
      IsEmpty (clique4Graph ↪g graphWK5) ∧ IsEmpty (houseGraph ↪g graphWK5) ∧
      IsEmpty (a6Graph ↪g graphWK5)) ∧
    (graphM5059.IsRegularOfDegree 4 ∧ graphM5059.Connected ∧ ¬ Nonempty (graphM5059 ≃g graphM5057) ∧
      IsEmpty (clique4Graph ↪g graphM5059) ∧ IsEmpty (houseGraph ↪g graphM5059) ∧
      IsEmpty (kiteGraph ↪g graphM5059)) := by
  have hiso1 : ¬ Nonempty (graphM4 ≃g graphM5057) := fun ⟨e⟩ ↦
    isO3Free_graphM5057.1.false (clique4Graph_embeds_graphM4.some.trans e.toEmbedding)
  have hiso2 : ¬ Nonempty (graphM9048 ≃g graphM5057) := fun ⟨e⟩ ↦
    isO3Free_graphM5057.2.1.false (houseGraph_embeds_graphM9048.some.trans e.toEmbedding)
  have hiso3 : ¬ Nonempty (graphWK5 ≃g graphM5057) := fun ⟨e⟩ ↦
    isO3Free_graphM5057.2.2.1.false (kiteGraph_embeds_graphWK5.some.trans e.toEmbedding)
  have hiso4 : ¬ Nonempty (graphM5059 ≃g graphM5057) := fun ⟨e⟩ ↦
    isO3Free_graphM5057.2.2.2.false (a6Graph_embeds_graphM5059.some.trans e.toEmbedding)
  exact ⟨⟨isRegularOfDegree_graphM4, connected_graphM4, hiso1, graphM4_avoids_other_O3⟩,
    ⟨isRegularOfDegree_graphM9048, connected_graphM9048, hiso2, graphM9048_avoids_other_O3⟩,
    ⟨isRegularOfDegree_graphWK5, connected_graphWK5, hiso3, graphWK5_avoids_other_O3⟩,
    ⟨isRegularOfDegree_graphM5059, connected_graphM5059, hiso4, graphM5059_avoids_other_O3⟩⟩

/-- The 13-vertex connected 4-regular graph `M_{503}` (Figure 6): contains `K_5` on
`{v_1, v_2, v_3, v_4, v_8}` (`0, 1, 2, 3, 7`). -/
abbrev graphM503 : SimpleGraph (Fin 13) :=
  mkFinGraph (fun i j ↦ [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6),
    (3, 5), (3, 7), (4, 5), (4, 8), (5, 6), (6, 7), (6, 9), (7, 10), (7, 11), (8, 10), (8, 11),
    (8, 12), (9, 10), (9, 11), (9, 12), (10, 12), (11, 12)].any
      fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

theorem isRegularOfDegree_graphM503 : graphM503.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin13 (by decide)

theorem kiteGraph_embeds_graphM503 : Nonempty (kiteGraph ↪g graphM503) :=
  ⟨mkFinEmbedding ![0, 1, 3, 2, 7] (by decide) (by decide)⟩

end Papers.arxiv_2509_26135
