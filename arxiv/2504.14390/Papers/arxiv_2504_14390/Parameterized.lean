module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Chaplick, Grzegorz Gutowski, Tomasz
   Krawczyk, "A Note on the Complexity of Defensive Domination", arXiv:2504.14390,
   https://arxiv.org/abs/2504.14390, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.35. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import Papers.arxiv_2504_14390.Defs

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Choose.Basic

/-!
# Parameterized Complexity of Defense Verification (Lemma 2)

Proof of **Lemma 2** (`defensive_domination.tex:225–245`) of *A Note on the
Complexity of Defensive Domination* (`arXiv:2504.14390`) under standard Lean axioms, using upstream
`Cslib.Complexity.Clique_npComplete` and `Cslib.Complexity.Clique_wHard`.

## Main definitions

* `cliqueToHallSet`: polynomial-time FPT reduction from `Clique` to `HallSet`
  (`defensive_domination.tex:233`, Cygan et al. 2015, Exercise 13.28).
* `hallSetToBadDefense`: polynomial-time FPT reduction from `HallSet` to `BadDefense`
  (`defensive_domination.tex:234–245`).

## Main results

* `polyTimeReducible_Clique_hallSet`, `fptReducible_Clique_hallSet`, `hallSet_npComplete`,
  `hallSet_wHard`: `HallSet` is `NP`-complete and `W[1]`-hard parameterized by `k`
  (`defensive_domination.tex:233`).
* `polyTimeReducible_hallSet_badDefense`, `fptReducible_hallSet_badDefense`,
  `badDefense_npComplete`, `badDefense_wHard`, `goodDefense_coNPComplete`: **Lemma 2**
  (`defensive_domination.tex:225–245`) — `GoodDefense` is `coNP`-complete, and
  `BadDefense` is `NP`-complete and `W[1]`-hard parameterized by `k`.
* `badDefense_and_goodDefense_star_witness`: non-degenerate joint witness on `K_{1, 3}` with
  `k = 2`.
-/

public section

namespace Papers.arxiv_2504_14390

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. `HallSet` is `NP`-complete and `W[1]`-hard (`Clique ≤_FPT HallSet`) -/

private def isBipartitionBool (x : HallSetInstance) : Bool :=
  decide (1 ≤ x.bound) &&
    (x.leftPart.all fun u => decide (u ∈ x.graph.vertices)) &&
    (x.rightPart.all fun w => decide (w ∈ x.graph.vertices)) &&
    (x.graph.vertices.all fun v => decide (v ∈ x.leftPart) || decide (v ∈ x.rightPart)) &&
    (x.leftPart.all fun u => decide (u ∉ x.rightPart)) &&
    (x.graph.distinctVertices.all fun u => x.graph.distinctVertices.all fun v =>
      !(x.graph.adjBool u v) ||
        ((decide (u ∈ x.leftPart) && decide (v ∈ x.rightPart)) ||
          (decide (u ∈ x.rightPart) && decide (v ∈ x.leftPart))))

private theorem isBipartitionBool_eq_true_iff (x : HallSetInstance) :
    isBipartitionBool x = true ↔ x.IsBipartition := by
  simp only [isBipartitionBool, HallSetInstance.isBipartition_iff, Bool.and_eq_true,
    List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Graph.mem_distinctVertices,
    Graph.adjBool_eq_false_iff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr
      ⟨fun h v ⟨h₁, h₂⟩ => h v h₁ h₂, fun h v h₁ h₂ => h v ⟨h₁, h₂⟩⟩ ?_
  constructor
  · intro h u v hadj
    exact (h u.1 u.2 v.1 v.2).resolve_left (not_not.mpr hadj)
  · intro h u hu v hv
    by_cases hadj : x.graph.toSimpleGraph.Adj u v
    · exact .inr (h ⟨u, hu⟩ ⟨v, hv⟩ hadj)
    · exact .inl hadj

private theorem computableInPolyTime_isBipartitionBool :
    ComputableInPolyTime isBipartitionBool encHallSet encBool := by
  have hL := encHallSet_leftPart_polyTime id'
  have hR := encHallSet_rightPart_polyTime id'
  have hV : ComputableInPolyTime (fun x : HallSetInstance => x.graph.vertices)
      encHallSet (encList encNat) := by fun_prop
  have hD := Graph.computableInPolyTime_distinctVertices.comp (encHallSet_graph_polyTime id')
  have h1 := allWithInput (test := fun (x : HallSetInstance) u => decide (u ∈ x.graph.vertices))
    hL (decide_mem (hV.comp (fst _ _)) (snd _ _))
  have h2 := allWithInput (test := fun (x : HallSetInstance) w => decide (w ∈ x.graph.vertices))
    hR (decide_mem (hV.comp (fst _ _)) (snd _ _))
  have h3 := allWithInput (test := fun (x : HallSetInstance) v =>
    decide (v ∈ x.leftPart) || decide (v ∈ x.rightPart)) hV (by fun_prop)
  have h4 := allWithInput (test := fun (x : HallSetInstance) u => decide (u ∉ x.rightPart))
    hL (by fun_prop)
  have h5 := allWithInput (test := fun (x : HallSetInstance) u =>
    x.graph.distinctVertices.all fun v => !(x.graph.adjBool u v) ||
      ((decide (u ∈ x.leftPart) && decide (v ∈ x.rightPart)) ||
        (decide (u ∈ x.rightPart) && decide (v ∈ x.leftPart)))) hD
    (allWithInput (test := fun (q : HallSetInstance × ℕ) v =>
      !(q.1.graph.adjBool q.2 v) || ((decide (q.2 ∈ q.1.leftPart) && decide (v ∈ q.1.rightPart)) ||
        (decide (q.2 ∈ q.1.rightPart) && decide (v ∈ q.1.leftPart))))
      (hD.comp (fst _ _)) (by fun_prop))
  have h0 : ComputableInPolyTime (fun x : HallSetInstance => decide (1 ≤ x.bound))
      encHallSet encBool := by fun_prop
  exact ((((h0.bool_and' h1).bool_and' h2).bool_and' h3).bool_and' h4).bool_and' h5

private theorem openNeighbor_eq_filter_right {x : HallSetInstance} (hbip : x.IsBipartition)
    {X : List ℕ} (hXU : ∀ u ∈ X, u ∈ x.leftPart) :
    (openNeighborFinset x.graph.induced (X.toFinset.subtype (· ∈ x.graph.vertices))).card =
      ((dedupNat x.rightPart).filter fun w => X.any fun u => x.graph.adjBool u w).length := by
  classical
  have hnd : ((dedupNat x.rightPart).filter fun w => X.any fun u => x.graph.adjBool u w).Nodup :=
    (nodup_dedupNat _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun w _ => w.1) (fun w hw => ?_) (fun _ _ _ _ => Subtype.ext)
    fun w hw => ?_
  · obtain ⟨hwN, hwX⟩ := mem_openNeighborFinset.mp hw
    obtain ⟨u, huX, hrel⟩ := mem_closedNbrFinset.mp hwN
    rcases hrel with rfl | hadj
    · exact (hwX huX).elim
    · have huL : u.1 ∈ x.leftPart := hXU u.1 (List.mem_toFinset.mp (Finset.mem_subtype.mp huX))
      have hwR : w.1 ∈ x.rightPart := by
        rcases hbip.2.2.2.2.2 u w hadj with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (hbip.2.2.2.2.1 u.1 ⟨huL, h⟩).elim
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_dedupNat.mpr hwR,
        List.any_eq_true.mpr ⟨u.1, List.mem_toFinset.mp (Finset.mem_subtype.mp huX),
          (Graph.adjBool_eq_true_iff _ _ _).mpr hadj⟩⟩)
  · obtain ⟨hwR, hany⟩ := List.mem_filter.mp (List.mem_toFinset.mp hw)
    have hwR' : w ∈ x.rightPart := mem_dedupNat.mp hwR
    have hwV : w ∈ x.graph.vertices := hbip.2.2.1 w hwR'
    obtain ⟨u, huX, hadj⟩ := List.any_eq_true.mp hany
    have huV : u ∈ x.graph.vertices := hbip.2.1 u (hXU u huX)
    refine ⟨⟨w, hwV⟩, mem_openNeighborFinset.mpr ⟨mem_closedNbrFinset.mpr
        ⟨⟨u, huV⟩, Finset.mem_subtype.mpr (List.mem_toFinset.mpr huX),
          .inr ((Graph.adjBool_eq_true_iff _ _ _).mp hadj)⟩,
      fun hmem => hbip.2.2.2.2.1 w ⟨hXU w (List.mem_toFinset.mp (Finset.mem_subtype.mp hmem)),
        hwR'⟩⟩, rfl⟩

/-- `HallSet` belongs to `NP`. -/
theorem hallSet_mem_NP : hallSet ∈ NP encHallSet := by
  let check : HallSetInstance × List ℕ → Bool := fun p =>
    isBipartitionBool p.1 &&
      (p.2.all fun u => decide (u ∈ p.1.leftPart)) &&
      decide (p.2.length ≤ p.1.bound) &&
      decide (((dedupNat p.1.rightPart).filter fun w =>
        p.2.any fun u => p.1.graph.adjBool u w).length < p.2.length)
  have hbp := computableInPolyTime_isBipartitionBool
  have h1 : ComputableInPolyTime
      (fun p : HallSetInstance × List ℕ => p.2.all fun u => decide (u ∈ p.1.leftPart))
      (encWithEntries encHallSet encNat) encBool := allWithInput (snd _ _) (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun p : HallSetInstance × List ℕ => (dedupNat p.1.rightPart).filter fun w =>
        p.2.any fun u => p.1.graph.adjBool u w)
      (encWithEntries encHallSet encNat) (encList encNat) :=
    filterWithInput (by fun_prop) (anyWithInput ((snd _ _).comp (fst _ _)) (by fun_prop))
  have hb := ComputableInPolyTime.unary_to_binary
  have hmem := mem_NP_of_subsetWitness (enc := encHallSet) (encγ := encNat)
    (vs := fun x => x.graph.distinctVertices) (by fun_prop)
    (check := check) (by dsimp only [check]; fun_prop)
    (P := fun x S => x.IsBipartition ∧ (∀ u ∈ S, u ∈ x.leftPart) ∧ S.card ≤ x.bound ∧
      (openNeighborFinset x.graph.induced (S.subtype (· ∈ x.graph.vertices))).card < S.card)
    fun x l hnd _ => by
      simp only [check, Bool.and_eq_true, isBipartitionBool_eq_true_iff, List.all_eq_true,
        decide_eq_true_eq, List.toFinset_card_of_nodup hnd, List.mem_toFinset, and_assoc]
      refine and_congr_right fun hbip => and_congr_right fun hLU => and_congr_right fun _ => ?_
      rw [openNeighbor_eq_filter_right hbip hLU]
  convert hmem using 1
  ext x
  simp only [mem_hallSet_iff, Graph.mem_distinctVertices]
  constructor
  · rintro ⟨hbip, X, hXL, hcard, hlt⟩
    have hmap : (X.map (.subtype _)).subtype (· ∈ x.graph.vertices) = X := subtype_map_subtype X
    refine ⟨X.map (.subtype _), fun v hv => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2, hbip,
      fun v hv => by obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv; exact hXL u hu,
      (Finset.card_map _).trans_le hcard, ?_⟩
    rwa [hmap, Finset.card_map]
  · rintro ⟨S, hSV, hbip, hSL, hcard, hlt⟩
    have hsc : (S.subtype (· ∈ x.graph.vertices)).card = S.card := by
      rw [← Finset.card_map (.subtype _), Finset.subtype_map, Finset.filter_eq_self.mpr hSV]
    exact ⟨hbip, S.subtype (· ∈ x.graph.vertices),
      fun u hu => hSL u.1 (Finset.mem_subtype.mp hu), hsc.trans_le hcard, hsc.symm ▸ hlt⟩

private def hallYes : HallSetInstance := ⟨⟨[0], []⟩, [0], [], 1⟩

private def hallNo : HallSetInstance := ⟨⟨[0, 1], [(0, 1)]⟩, [0], [1], 1⟩

private theorem hallYes_mem : hallYes ∈ hallSet := by
  have hbip : hallYes.IsBipartition := by
    rw [← isBipartitionBool_eq_true_iff]; decide
  refine ⟨hbip, Finset.univ, fun u _ => u.2, ?_, ?_⟩
  · rw [Finset.card_univ, hallYes.graph.card_vertexSubtype]; decide
  · have hemp : openNeighborFinset hallYes.graph.induced Finset.univ = ∅ := by
      ext w; simp [mem_openNeighborFinset]
    rw [hemp, Finset.card_empty, Finset.card_univ, hallYes.graph.card_vertexSubtype]; decide

private theorem hallNo_not_mem : hallNo ∉ hallSet := by
  rintro ⟨_, X, hXL, _, hlt⟩
  rcases X.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp [openNeighborFinset_empty] at hlt
  · have hu0 : u.1 = 0 := List.mem_singleton.mp (hXL u hu)
    have hXsub : X ⊆ {u} := fun w hw => Finset.mem_singleton.mpr
      (Subtype.ext ((List.mem_singleton.mp (hXL w hw)).trans hu0.symm))
    have hXc : X.card ≤ 1 := (Finset.card_le_card hXsub).trans (Finset.card_singleton u).le
    have hv1 : (1 : ℕ) ∈ hallNo.graph.vertices := by decide
    have h1mem : (⟨1, hv1⟩ : {v // v ∈ hallNo.graph.vertices}) ∈
        openNeighborFinset hallNo.graph.induced X :=
      mem_openNeighborFinset.mpr ⟨mem_closedNbrFinset.mpr ⟨u, hu, .inr (by
        rw [Graph.induced_adj, hu0]; simp [hallNo, Graph.toSimpleGraph_adj])⟩,
        fun hm => by have := List.mem_singleton.mp (hXL _ hm); cases this⟩
    have h1le : 1 ≤ (openNeighborFinset hallNo.graph.induced X).card :=
      Finset.one_le_card.mpr ⟨⟨1, hv1⟩, h1mem⟩
    omega

/-- Canonical duplicate-free list of undirected edges `(i, j)` (`i < j`) of `G` indexed by
positions in `vs = G.distinctVertices`. -/
private def canonEdges (G : Graph) (vs : List ℕ) : List (ℕ × ℕ) :=
  (List.range vs.length).flatMap fun i =>
    ((List.range vs.length).filter fun j =>
      decide (i < j) && G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun j => (i, j)

private theorem mem_canonEdges {G : Graph} {vs : List ℕ} {i j : ℕ} :
    (i, j) ∈ canonEdges G vs ↔
      i < vs.length ∧ j < vs.length ∧ i < j ∧ G.toSimpleGraph.Adj (vs.getD i 0) (vs.getD j 0) := by
  simp only [canonEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', ⟨hj', hij, ha⟩, rfl, rfl⟩; exact ⟨hi', hj', hij, ha⟩
  · rintro ⟨hi, hj, hij, ha⟩; exact ⟨i, hi, j, ⟨hj, hij, ha⟩, rfl, rfl⟩

private theorem nodup_canonEdges (G : Graph) (vs : List ℕ) : (canonEdges G vs).Nodup := by
  unfold canonEdges
  rw [List.nodup_flatMap]
  refine ⟨fun _ _ => (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2,
    List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne => ?_⟩
  rw [Function.onFun, List.disjoint_left]
  intro p h₁ h₂
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁
  obtain ⟨_, _, he⟩ := List.mem_map.mp h₂
  exact hne (Prod.mk.inj he).1.symm

/-- Executable small-clique check for `m ≤ 3`. -/
private def hasSmallClique (G : Graph) (m : ℕ) : Bool :=
  (G.distinctVertices.listsUpTo 3).any fun S =>
    let Sd := dedupNat S
    decide (Sd.length = m) &&
      Sd.all fun u => Sd.all fun v => decide (u = v) || G.adjBool u v

private theorem hasSmallClique_eq_true_iff {G : Graph} {m : ℕ} (hm : m ≤ 3) :
    hasSmallClique G m = true ↔ (⟨G, m⟩ : CliqueInstance) ∈ Clique := by
  simp only [hasSmallClique, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, List.mem_listsUpTo, Graph.mem_distinctVertices,
    Graph.adjBool_eq_true_iff, mem_Clique_iff]
  constructor
  · rintro ⟨S, ⟨_, hSV⟩, hlen, hcl⟩
    refine ⟨(dedupNat S).toFinset, fun v hv => hSV v (mem_dedupNat.mp (List.mem_toFinset.mp hv)),
      fun u hu v hv hne => (hcl u (List.mem_toFinset.mp hu) v
        (List.mem_toFinset.mp hv)).resolve_left hne,
      (List.toFinset_card_of_nodup (nodup_dedupNat S)).trans hlen⟩
  · rintro ⟨T, hTV, hcl, rfl⟩
    refine ⟨T.toList, ⟨by simpa using hm, fun v hv => hTV v (Finset.mem_toList.mp hv)⟩, ?_,
      fun u hu v hv => ?_⟩
    · rw [length_dedupNat, Finset.toList_toFinset]
    · by_cases heq : u = v
      · exact .inl heq
      · exact .inr (hcl (Finset.mem_toList.mp (mem_dedupNat.mp hu))
          (Finset.mem_toList.mp (mem_dedupNat.mp hv)) heq)

/-- Bipartite adjacency for the `Clique → HallSet` incidence graph (Cygan et al. Exercise 13.28):
`(false, eIdx)` represents edge `es[eIdx] = (i, j) ∈ U` and `(true, wIdx)` represents a vertex
`wIdx < n` of `G` or a padding vertex `n ≤ wIdx < n + pad` in `W`. -/
private def cliqueHallAdj (es : List (ℕ × ℕ)) (n : ℕ) (p q : Bool × ℕ) : Bool :=
  match p.1, q.1 with
  | false, true =>
    let e := es.getD p.2 (0, 0)
    decide (q.2 = e.1) || decide (q.2 = e.2) || decide (n ≤ q.2)
  | true, false =>
    let e := es.getD q.2 (0, 0)
    decide (p.2 = e.1) || decide (p.2 = e.2) || decide (n ≤ p.2)
  | _, _ => false

/-- Polynomial-time FPT reduction from `Clique` (parameter `m`) to `HallSet` (parameter `k'`). -/
@[nolint defsWithUnderscore]
def cliqueToHallSet (x : CliqueInstance) : HallSetInstance :=
  if x.m ≤ 3 then
    if hasSmallClique x.graph x.m then hallYes else hallNo
  else
    let vs := x.graph.distinctVertices
    let n := vs.length
    let es := canonEdges x.graph vs
    let cm2 := x.m * (x.m - 1) / 2
    if es.length < cm2 then hallNo
    else
      let pad := cm2 - x.m - 1
      let bvs : List (Bool × ℕ) :=
        ((List.range es.length).map fun e => (false, e)) ++
          ((List.range (n + pad)).map fun w => (true, w))
      ⟨Graph.ofAdj bvs (cliqueHallAdj es n),
        List.range es.length,
        (List.range (n + pad)).map (es.length + ·),
        cm2⟩

private theorem card_strictPairs (S : Finset ℕ) :
    ((S ×ˢ S).filter fun p : ℕ × ℕ => p.1 < p.2).card = S.card.choose 2 := by
  have hbij : ((S ×ˢ S).filter fun p : ℕ × ℕ => p.1 < p.2).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => {p.1, p.2}) (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ heq => ?_)
      fun T hT => ?_
    · obtain ⟨hprod, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
      refine Finset.mem_powersetCard.mpr ⟨fun z hz => ?_, Finset.card_pair (Nat.ne_of_lt hlt)⟩
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact h1
      · exact (Finset.mem_singleton.mp hz') ▸ h2
    · have hl₁ := (Finset.mem_filter.mp h₁).2
      have hl₂ := (Finset.mem_filter.mp h₂).2
      have hm₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset ℕ) := heq ▸ Finset.mem_insert_self p₁.1 {p₁.2}
      have hm₂ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset ℕ) := heq ▸ by simp
      have hn₁ : p₂.1 ∈ ({p₁.1, p₁.2} : Finset ℕ) := heq.symm ▸ Finset.mem_insert_self p₂.1 {p₂.2}
      have hn₂ : p₂.2 ∈ ({p₁.1, p₁.2} : Finset ℕ) := heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂ hn₁ hn₂
      exact Prod.ext (by omega) (by omega)
    · obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hTc
      have ha : a ∈ S := hTS (Finset.mem_insert_self a {b})
      have hb : b ∈ S := hTS (by simp)
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hgt⟩,
          Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard]

private theorem choose_two_gap {a b : ℕ} (hab : a < b) (hb4 : 4 ≤ b) :
    a * (a - 1) + 2 * (b - a) < b * (b - 1) := by
  rcases a with _ | s
  · simp only [zero_mul, zero_add, Nat.sub_zero]
    have h3 : b * 3 ≤ b * (b - 1) := Nat.mul_le_mul_left b (by omega)
    omega
  · obtain ⟨k, hk_pos, hbk⟩ : ∃ k, 1 ≤ k ∧ b = s + 1 + k := ⟨b - (s + 1), by omega, by omega⟩
    subst hbk
    have hsub1 : s + 1 - 1 = s := by omega
    have hsub2 : s + 1 + k - 1 = s + k := by omega
    have hsub3 : s + 1 + k - (s + 1) = k := by omega
    rw [hsub1, hsub2, hsub3]
    have hsk : k * s = s * k := Nat.mul_comm k s
    have hexp : (s + 1 + k) * (s + k) = (s + 1) * s + ((2 * s + 1 + k) * k) := by
      simp only [Nat.add_mul, Nat.mul_add, one_mul, two_mul, hsk]; omega
    have hgt : 2 * k < (2 * s + 1 + k) * k :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega

private theorem cliqueToHallSet_mem_iff (x : CliqueInstance) :
    cliqueToHallSet x ∈ hallSet ↔ x ∈ Clique := by
  classical
  unfold cliqueToHallSet
  by_cases hm3 : x.m ≤ 3
  · simp only [hm3, ↓reduceIte]
    by_cases hsc : hasSmallClique x.graph x.m = true
    · simp only [hsc, ↓reduceIte, hallYes_mem, true_iff]
      rcases x with ⟨G, m⟩; exact (hasSmallClique_eq_true_iff hm3).mp hsc
    · have hscF : hasSmallClique x.graph x.m = false := Bool.eq_false_iff.mpr hsc
      simp only [hscF, Bool.false_eq_true, ↓reduceIte, hallNo_not_mem, false_iff]
      rcases x with ⟨G, m⟩; exact fun h => hsc ((hasSmallClique_eq_true_iff hm3).mpr h)
  · simp only [hm3, ↓reduceIte]
    rcases x with ⟨G, m⟩
    dsimp only at hm3 ⊢
    have hm4 : 4 ≤ m := by omega
    set vs := G.distinctVertices
    set n := vs.length
    set es := canonEdges G vs
    let cm2 := m * (m - 1) / 2
    have hcm2_eq : cm2 = m.choose 2 := (Nat.choose_two_right m).symm
    have h2mc : 2 * cm2 = m * (m - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have hcm2_gt : m + 1 < cm2 := by
      have h4 : 2 * (m + 2) ≤ m * (m - 1) := by
        obtain ⟨d, hd⟩ : ∃ d, m = d + 4 := ⟨m - 4, by omega⟩
        rw [hd, show d + 4 - 1 = d + 3 by omega]
        simp only [Nat.add_mul, Nat.mul_add]
        omega
      omega
    have hclique_idx : (⟨G, m⟩ : CliqueInstance) ∈ Clique ↔
        ∃ K : Finset ℕ, K.card = m ∧ (∀ i ∈ K, i < n) ∧
          ∀ i ∈ K, ∀ j ∈ K, i < j → (i, j) ∈ es := by
      rw [mem_Clique_iff]
      constructor
      · rintro ⟨S, hSV, hcl, hcard⟩
        let K := S.image vs.idxOf
        have hinj : Set.InjOn vs.idxOf S := fun u hu _ _ h =>
          (List.idxOf_inj (Graph.mem_distinctVertices.mpr (hSV u hu))).mp h
        refine ⟨K, (Finset.card_image_of_injOn hinj).trans hcard, fun i hi => ?_,
          fun i hi j hj hij => ?_⟩
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
          exact List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr (hSV u hu))
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
          have hu' : u ∈ vs := Graph.mem_distinctVertices.mpr (hSV u hu)
          have hv' : v ∈ vs := Graph.mem_distinctVertices.mpr (hSV v hv)
          have hlu : vs.idxOf u < vs.length := List.idxOf_lt_length_of_mem hu'
          have hlv : vs.idxOf v < vs.length := List.idxOf_lt_length_of_mem hv'
          refine mem_canonEdges.mpr ⟨hlu, hlv, hij, ?_⟩
          have hgu : vs.getD (vs.idxOf u) 0 = u := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlu, Option.getD_some,
              List.getElem_idxOf]
          have hgv : vs.getD (vs.idxOf v) 0 = v := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlv, Option.getD_some,
              List.getElem_idxOf]
          rw [hgu, hgv]
          exact hcl hu hv fun e => by subst e; exact lt_irrefl _ hij
      · rintro ⟨K, hcard, hlt, hedg⟩
        let S := K.attach.image fun i : {i // i ∈ K} => vs[i.1]'(hlt i.1 i.2)
        have hS_inj : Function.Injective (fun i : K => vs[i.1]'(hlt i.1 i.2)) := fun _ _ heq =>
          Subtype.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp heq)
        refine ⟨S, fun v hv => by
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
            exact Graph.mem_distinctVertices.mp (List.getElem_mem _),
          fun u hu v hv hne => ?_,
          (Finset.card_image_of_injective _ hS_inj).trans (by rw [Finset.card_attach, hcard])⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
        have hgi : vs.getD i.1 0 = vs[i.1]'(hlt i.1 i.2) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlt i.1 i.2), Option.getD_some]
        have hgj : vs.getD j.1 0 = vs[j.1]'(hlt j.1 j.2) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlt j.1 j.2), Option.getD_some]
        have hij_ne : i.1 ≠ j.1 := fun e => hne (by simp [e])
        rcases lt_or_gt_of_ne hij_ne with hlt' | hgt'
        · have he := (mem_canonEdges.mp (hedg i.1 i.2 j.1 j.2 hlt')).2.2.2
          rwa [hgi, hgj] at he
        · have he := (mem_canonEdges.mp (hedg j.1 j.2 i.1 i.2 hgt')).2.2.2
          rw [hgj, hgi] at he; exact he.symm
    change (if es.length < cm2 then hallNo else _) ∈ hallSet ↔ _
    by_cases hlt_es : es.length < cm2
    · simp only [hlt_es, ↓reduceIte, hallNo_not_mem, false_iff, hclique_idx]
      rintro ⟨K, hKc, _, hedg⟩
      have hsub : ((K ×ˢ K).filter fun p : ℕ × ℕ => p.1 < p.2) ⊆ es.toFinset := fun p hp => by
        obtain ⟨hpr, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
        exact List.mem_toFinset.mpr (hedg p.1 h1 p.2 h2 hlt)
      have := (Finset.card_le_card hsub).trans (List.toFinset_card_le es)
      rw [card_strictPairs, hKc, ← hcm2_eq] at this; omega
    · simp only [hlt_es, ↓reduceIte]
      let pad := cm2 - m - 1
      have hpad_add : pad + m + 1 = cm2 := by dsimp only [pad]; omega
      set E := es.length
      set bvs : List (Bool × ℕ) :=
        ((List.range E).map fun e => (false, e)) ++
          ((List.range (n + pad)).map fun w => (true, w))
      have hbvs_len : bvs.length = E + (n + pad) := by simp [bvs]
      have hbvs_left : ∀ e (he : e < E), bvs[e]'(by omega) = (false, e) := fun e he => by
        rw [List.getElem_append_left (by simp [he]), List.getElem_map, List.getElem_range]
      have hbvs_right : ∀ v, E ≤ v → (hv : v < E + (n + pad)) →
          bvs[v]'(by rw [hbvs_len]; exact hv) = (true, v - E) := fun v hge hv => by
        have hstep : bvs[E + (v - E)]'(by rw [hbvs_len]; omega) = (true, v - E) := by
          rw [List.getElem_append_right (by simp), List.getElem_map]; simp
        have heq : E + (v - E) = v := by omega
        simpa only [heq] using hstep
      set B := Graph.ofAdj bvs (cliqueHallAdj es n)
      have hBadj : ∀ u v : ℕ, B.toSimpleGraph.Adj u v ↔
          (∃ (he : u < E), v - E < n + pad ∧ E ≤ v ∧
            (v - E = (es[u]'he).1 ∨ v - E = (es[u]'he).2 ∨ n ≤ v - E)) ∨
          (∃ (he : v < E), u - E < n + pad ∧ E ≤ u ∧
            (u - E = (es[v]'he).1 ∨ u - E = (es[v]'he).2 ∨ n ≤ u - E)) := by
        intro u v
        have hsym : ∀ p q, cliqueHallAdj es n p q = cliqueHallAdj es n q p := by
          rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> rfl
        rw [Graph.ofAdj_adj]
        constructor
        · rintro ⟨_, hu, hv, hor⟩
          rw [hsym bvs[v] bvs[u], Bool.or_self] at hor
          by_cases huE : u < E <;> by_cases hvE : v < E
          · simp [hbvs_left u huE, hbvs_left v hvE, cliqueHallAdj] at hor
          · have hbv := hbvs_right v (by omega) (by rw [hbvs_len] at hv; exact hv)
            simp only [hbvs_left u huE, hbv, cliqueHallAdj, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem huE, Option.getD_some, Bool.or_eq_true,
              decide_eq_true_eq, or_assoc] at hor
            rw [hbvs_len] at hv
            exact .inl ⟨huE, by omega, by omega, hor⟩
          · have hbu := hbvs_right u (by omega) (by rw [hbvs_len] at hu; exact hu)
            simp only [hbu, hbvs_left v hvE, cliqueHallAdj, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hvE, Option.getD_some, Bool.or_eq_true,
              decide_eq_true_eq, or_assoc] at hor
            rw [hbvs_len] at hu
            exact .inr ⟨hvE, by omega, by omega, hor⟩
          · simp [hbvs_right u (by omega) (by rw [hbvs_len] at hu; exact hu),
              hbvs_right v (by omega) (by rw [hbvs_len] at hv; exact hv), cliqueHallAdj] at hor
        · rintro (⟨huE, hw, hge, hor⟩ | ⟨hvE, hw, hge, hor⟩)
          · refine ⟨by omega, by rw [hbvs_len]; omega, by rw [hbvs_len]; omega,
              Bool.or_eq_true_iff.mpr (.inl ?_)⟩
            simp only [hbvs_left u huE, hbvs_right v hge (by omega), cliqueHallAdj,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem huE, Option.getD_some,
              Bool.or_eq_true, decide_eq_true_eq, or_assoc]
            exact hor
          · refine ⟨by omega, by rw [hbvs_len]; omega, by rw [hbvs_len]; omega,
              Bool.or_eq_true_iff.mpr (.inl ?_)⟩
            simp only [hbvs_right u hge (by omega), hbvs_left v hvE, cliqueHallAdj,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvE, Option.getD_some,
              Bool.or_eq_true, decide_eq_true_eq, or_assoc]
            exact hor
      let inst : HallSetInstance :=
        ⟨B, List.range E, (List.range (n + pad)).map (E + ·), cm2⟩
      have hbip : inst.IsBipartition := by
        refine ⟨(Nat.le_add_left 1 m).trans hcm2_gt.le, fun u hu => ?_, fun w hw => ?_,
          fun v hv => ?_, fun v ⟨h₁, h₂⟩ => ?_, fun u v hadj => ?_⟩
        · simp only [inst, B, Graph.ofAdj, List.mem_range, hbvs_len] at hu ⊢; omega
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
          simp only [inst, B, Graph.ofAdj, List.mem_range, hbvs_len] at hr ⊢; omega
        · simp only [inst, B, Graph.ofAdj, List.mem_range, hbvs_len, List.mem_map] at hv ⊢
          by_cases h : v < E
          · exact .inl h
          · exact .inr ⟨v - E, by omega, by omega⟩
        · obtain ⟨r, _, he⟩ := List.mem_map.mp h₂
          have := List.mem_range.mp h₁; omega
        · rcases (hBadj u.1 v.1).mp hadj with ⟨huE, hw, hge, _⟩ | ⟨hvE, hw, hge, _⟩
          · exact .inl ⟨List.mem_range.mpr huE, List.mem_map.mpr ⟨v.1 - E, List.mem_range.mpr hw,
              by omega⟩⟩
          · exact .inr ⟨List.mem_map.mpr ⟨u.1 - E, List.mem_range.mpr hw, by omega⟩,
              List.mem_range.mpr hvE⟩
      change inst ∈ hallSet ↔ (⟨G, m⟩ : CliqueInstance) ∈ Clique
      simp only [mem_hallSet_iff, hbip, true_and, hclique_idx]
      have hnbr_card : ∀ X : Finset {v // v ∈ B.vertices},
          (∀ u ∈ X, u.1 < E) → X.Nonempty →
          (openNeighborFinset B.induced X).card =
            ((Finset.range n).filter fun i =>
              ∃ u ∈ X, ∃ hu : u.1 < E, i = (es[u.1]'hu).1 ∨ i = (es[u.1]'hu).2).card + pad := by
        intro X hXE ⟨u₀, hu₀⟩
        set S : Finset ℕ := (Finset.range n).filter fun i =>
          ∃ u ∈ X, ∃ hu : u.1 < E, i = (es[u.1]'hu).1 ∨ i = (es[u.1]'hu).2
        have hu₀E : u₀.1 < E := hXE u₀ hu₀
        let Wset : Finset ℕ := S ∪ (Finset.range pad).image (n + ·)
        have hdisj : Disjoint S ((Finset.range pad).image (n + ·)) :=
          Finset.disjoint_left.mpr fun i hi hp => by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
            have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
        have hWc : Wset.card = S.card + pad := by
          rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ fun _ _ h => by omega, Finset.card_range]
        rw [← hWc]
        refine Finset.card_bij (fun w _ => w.1 - E) (fun w hw => ?_) (fun w₁ h₁ w₂ h₂ heq => ?_)
          fun i hi => ?_
        · obtain ⟨hwN, hwX⟩ := mem_openNeighborFinset.mp hw
          obtain ⟨u, huX, rfl | hadj⟩ := mem_closedNbrFinset.mp hwN
          · exact (hwX huX).elim
          · have huE := hXE u huX
            rcases (hBadj u.1 w.1).mp hadj with ⟨_, hww, _, hor⟩ | ⟨_, _, hge, _⟩
            · rcases hor with h1 | h2 | hpad
              · have hlt_n := (mem_canonEdges.mp (List.getElem_mem huE)).1
                exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (h1 ▸ hlt_n), u, huX, huE, .inl h1⟩)
              · have hlt_n := (mem_canonEdges.mp (List.getElem_mem huE)).2.1
                exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (h2 ▸ hlt_n), u, huX, huE, .inr h2⟩)
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨w.1 - E - n, Finset.mem_range.mpr (by omega), by omega⟩)
            · omega
        · have hge : ∀ w ∈ openNeighborFinset B.induced X, E ≤ w.1 := fun w hw => by
            obtain ⟨hwN, hwX⟩ := mem_openNeighborFinset.mp hw
            obtain ⟨u, huX, rfl | hadj⟩ := mem_closedNbrFinset.mp hwN
            · exact (hwX huX).elim
            · have := hXE u huX
              rcases (hBadj u.1 w.1).mp hadj with ⟨_, _, hg, _⟩ | ⟨_, _, hg, _⟩ <;> omega
          have := hge w₁ h₁; have := hge w₂ h₂
          exact Subtype.ext (by omega)
        · have hi_lt : i < n + pad := by
            rcases Finset.mem_union.mp hi with hS | hP
            · have := Finset.mem_range.mp (Finset.mem_filter.mp hS).1; omega
            · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hP
              have := Finset.mem_range.mp hr; omega
          have hwV : E + i ∈ B.vertices := by
            simp only [B, Graph.ofAdj, List.mem_range, hbvs_len]; omega
          refine ⟨⟨E + i, hwV⟩, mem_openNeighborFinset.mpr ⟨?_, fun hm => by
              have hlt' : E + i < E := hXE ⟨E + i, hwV⟩ hm; omega⟩, Nat.add_sub_cancel_left E i⟩
          rcases Finset.mem_union.mp hi with hS | hP
          · obtain ⟨_, u, huX, huE, hor⟩ := Finset.mem_filter.mp hS
            exact mem_closedNbrFinset.mpr ⟨u, huX, .inr ((hBadj u.1 (E + i)).mpr
              (.inl ⟨huE, by omega, by omega, by
                simpa only [Nat.add_sub_cancel_left] using hor.elim .inl (.inr ∘ .inl)⟩))⟩
          · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hP
            exact mem_closedNbrFinset.mpr ⟨u₀, hu₀, .inr ((hBadj u₀.1 (E + (n + r))).mpr
              (.inl ⟨hu₀E, by omega, by omega, .inr (.inr (by omega))⟩))⟩
      constructor
      · rintro ⟨X, hXL, hXcard, hXlt⟩
        dsimp only [inst] at hXL hXcard hXlt
        have hXE : ∀ u ∈ X, u.1 < E := fun u hu => List.mem_range.mp (hXL u hu)
        have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
        rw [hnbr_card X hXE hXne] at hXlt
        set S : Finset ℕ := (Finset.range n).filter fun i =>
          ∃ u ∈ X, ∃ hu : u.1 < E, i = (es[u.1]'hu).1 ∨ i = (es[u.1]'hu).2
        have hS_le_m : S.card ≤ m := by omega
        let pairs : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun p : ℕ × ℕ => p.1 < p.2
        let imgX : Finset (ℕ × ℕ) := X.attach.image fun u : {u // u ∈ X} => es[u.1.1]'(hXE u.1 u.2)
        have himg_card : imgX.card = X.card := by
          rw [Finset.card_image_of_injective, Finset.card_attach]
          intro u₁ u₂ heq
          exact Subtype.ext (Subtype.ext
            ((List.Nodup.getElem_inj_iff (nodup_canonEdges G vs)).mp heq))
        have himg_sub : imgX ⊆ pairs := fun p hp => by
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp
          have huE := hXE u.1 u.2
          obtain ⟨hi, hj, hij, _⟩ := mem_canonEdges.mp (List.getElem_mem huE)
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, u.1, u.2, huE, .inl rfl⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, u.1, u.2, huE, .inr rfl⟩⟩, hij⟩
        have hX_le_ch : X.card ≤ S.card.choose 2 := by
          rw [← himg_card, ← card_strictPairs S]
          exact Finset.card_le_card himg_sub
        have hS_eq_m : S.card = m := by
          by_contra hne
          have hlt_m : S.card < m := lt_of_le_of_ne hS_le_m hne
          have h2sc : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
            rw [Nat.choose_two_right]
            exact Nat.mul_div_cancel' (Nat.even_mul_pred_self S.card).two_dvd
          have hgap := choose_two_gap hlt_m hm4
          omega
        have himg_eq : imgX = pairs := Finset.eq_of_subset_of_card_le himg_sub (by
          rw [card_strictPairs, hS_eq_m, ← hcm2_eq, himg_card]; omega)
        refine ⟨S, hS_eq_m, fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1,
          fun i hi j hj hij => ?_⟩
        have hmem_img : (i, j) ∈ imgX :=
          himg_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩
        obtain ⟨u, -, heq⟩ := Finset.mem_image.mp hmem_img
        rw [← heq]; exact List.getElem_mem _
      · rintro ⟨K, hKc, _, hedg⟩
        let KP := (K ×ˢ K).filter fun p : ℕ × ℕ => p.1 < p.2
        let X : Finset {v // v ∈ B.vertices} :=
          KP.attach.image fun p : {p // p ∈ KP} =>
            have hp := Finset.mem_filter.mp p.2
            have hpr := Finset.mem_product.mp hp.1
            have hm : p.1 ∈ es := hedg p.1.1 hpr.1 p.1.2 hpr.2 hp.2
            have hlt : es.idxOf p.1 < E := List.idxOf_lt_length_of_mem hm
            ⟨es.idxOf p.1, by simp only [B, Graph.ofAdj, List.mem_range, hbvs_len]; omega⟩
        have hXcard : X.card = cm2 := by
          rw [Finset.card_image_of_injective, Finset.card_attach, card_strictPairs, hKc, hcm2_eq]
          intro p₁ p₂ heq
          have hp₁ := Finset.mem_filter.mp p₁.2; have hpr₁ := Finset.mem_product.mp hp₁.1
          exact Subtype.ext ((List.idxOf_inj (hedg _ hpr₁.1 _ hpr₁.2 hp₁.2)).mp
            (Subtype.mk.inj heq))
        have hXE : ∀ u ∈ X, u.1 < E := fun u hu => by
          obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hu
          have hp := Finset.mem_filter.mp p.2; have hpr := Finset.mem_product.mp hp.1
          exact List.idxOf_lt_length_of_mem (hedg _ hpr.1 _ hpr.2 hp.2)
        have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
        refine ⟨X, fun u hu => List.mem_range.mpr (hXE u hu), hXcard.le, ?_⟩
        rw [hnbr_card X hXE hXne, hXcard]
        have hSsub : ((Finset.range n).filter fun i =>
            ∃ u ∈ X, ∃ hu : u.1 < E, i = (es[u.1]'hu).1 ∨ i = (es[u.1]'hu).2) ⊆ K := by
          intro i hi
          obtain ⟨_, u, huX, huE, hor⟩ := Finset.mem_filter.mp hi
          obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp huX
          have hp := Finset.mem_filter.mp p.2; have hpr := Finset.mem_product.mp hp.1
          have hge : es[es.idxOf p.1]'huE = p.1 := List.getElem_idxOf huE
          rw [hge] at hor
          exact hor.elim (fun h => h ▸ hpr.1) (fun h => h ▸ hpr.2)
        have := (Finset.card_le_card hSsub).trans hKc.le
        omega

private theorem computableInPolyTime_canonEdges :
    ComputableInPolyTime (fun x : CliqueInstance => canonEdges x.graph x.graph.distinctVertices)
      encCliqueInstance (encList (encPair encUnary encUnary)) := by
  have hgr : ComputableInPolyTime CliqueInstance.graph encCliqueInstance encGraph := by fun_prop
  have hdv : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices)
      encCliqueInstance (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encUnary := (length_list encNat).comp hdv
  have hf1 := fst (encPair encCliqueInstance encUnary) encUnary
  have hf2 := snd (encPair encCliqueInstance encUnary) encUnary
  have hx := (fst encCliqueInstance encUnary).comp hf1
  have hi := (snd encCliqueInstance encUnary).comp hf1
  have hgi := listGetDWithInput (hdv.comp hx) hi 0
  have hgj := listGetDWithInput (hdv.comp hx) hf2 0
  have hflt := filterWithInput
    (test := fun (q : CliqueInstance × ℕ) j => decide (q.2 < j) &&
      q.1.graph.adjBool (q.1.graph.distinctVertices.getD q.2 0)
        (q.1.graph.distinctVertices.getD j 0))
    (range.comp (hn.comp (fst encCliqueInstance encUnary)))
    ((unary_lt' hi hf2).bool_and'
      (Graph.computableInPolyTime_adjBool_comp (hgr.comp hx) hgi hgj))
  exact flatMapWithInput (range.comp hn)
    (mapWithInput (f := fun (q : CliqueInstance × ℕ) (j : ℕ) => (q.2, j)) hflt (hi.prod hf2))

private theorem polyBoolIte {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {c : α → Bool} {t e : α → β} (hc : ComputableInPolyTime c eA encBool)
    (ht : ComputableInPolyTime t eA eB) (he : ComputableInPolyTime e eA eB) :
    ComputableInPolyTime (fun x => if c x = true then t x else e x) eA eB :=
  have hcd : (fun x => decide (c x = true)) = c := funext fun _ => Bool.decide_eq_true
  ComputableInPolyTime.ite (c := fun x => c x = true) (hcd.symm ▸ hc) ht he

private theorem polyRangeMap {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {n : α → ℕ} {f : α → ℕ → β} (hn : ComputableInPolyTime n eA encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encPair eA encUnary) eB) :
    ComputableInPolyTime (fun x => (List.range (n x)).map (f x)) eA (encList eB) :=
  mapWithInput (f := f) (range.comp hn) hf

private theorem computableInPolyTime_cliqueHallAdj :
    ComputableInPolyTime (fun p : CliqueInstance × ((Bool × ℕ) × (Bool × ℕ)) =>
      cliqueHallAdj (canonEdges p.1.graph p.1.graph.distinctVertices)
        p.1.graph.distinctVertices.length p.2.1 p.2.2)
      (encPair encCliqueInstance (encPair (encPair encBool encUnary) (encPair encBool encUnary)))
      encBool := by
  have heq : (fun p : CliqueInstance × ((Bool × ℕ) × (Bool × ℕ)) =>
      cliqueHallAdj (canonEdges p.1.graph p.1.graph.distinctVertices)
        p.1.graph.distinctVertices.length p.2.1 p.2.2) = fun p =>
      if (!p.2.1.1 && p.2.2.1) = true then
        (decide (p.2.2.2 = ((canonEdges p.1.graph p.1.graph.distinctVertices).getD
            p.2.1.2 (0, 0)).1) ||
          decide (p.2.2.2 = ((canonEdges p.1.graph p.1.graph.distinctVertices).getD
            p.2.1.2 (0, 0)).2)) || decide (p.1.graph.distinctVertices.length ≤ p.2.2.2)
      else if (p.2.1.1 && !p.2.2.1) = true then
        (decide (p.2.1.2 = ((canonEdges p.1.graph p.1.graph.distinctVertices).getD
            p.2.2.2 (0, 0)).1) ||
          decide (p.2.1.2 = ((canonEdges p.1.graph p.1.graph.distinctVertices).getD
            p.2.2.2 (0, 0)).2)) || decide (p.1.graph.distinctVertices.length ≤ p.2.1.2)
      else false := by
    funext ⟨_, ⟨b₁, _⟩, ⟨b₂, _⟩⟩; cases b₁ <;> cases b₂ <;> rfl
  rw [heq]
  let eV := encPair encBool encUnary
  have hp1 := fst encCliqueInstance (encPair eV eV)
  have hp2 := snd encCliqueInstance (encPair eV eV)
  have hv1 := (fst eV eV).comp hp2; have hv2 := (snd eV eV).comp hp2
  have hb1 := (fst encBool encUnary).comp hv1; have hi1 := (snd encBool encUnary).comp hv1
  have hb2 := (fst encBool encUnary).comp hv2; have hi2 := (snd encBool encUnary).comp hv2
  have hdv : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices)
      encCliqueInstance (encList encNat) := by fun_prop
  have hn := ((length_list encNat).comp hdv).comp hp1
  have hge1 := listGetDWithInput (computableInPolyTime_canonEdges.comp hp1) hi1 (0, 0)
  have hge2 := listGetDWithInput (computableInPolyTime_canonEdges.comp hp1) hi2 (0, 0)
  have hbr1 := ((decide_eq' hi2 ((fst encUnary encUnary).comp hge1)).bool_or'
    (decide_eq' hi2 ((snd encUnary encUnary).comp hge1))).bool_or' (unary_le' hn hi2)
  have hbr2 := ((decide_eq' hi1 ((fst encUnary encUnary).comp hge2)).bool_or'
    (decide_eq' hi1 ((snd encUnary encUnary).comp hge2))).bool_or' (unary_le' hn hi1)
  exact polyBoolIte ((bool_not.comp hb1).bool_and' hb2) hbr1
    (polyBoolIte (hb1.bool_and' (bool_not.comp hb2)) hbr2 (const false))

private theorem computableInPolyTime_hasSmallClique :
    ComputableInPolyTime (fun x : CliqueInstance => hasSmallClique x.graph x.m)
      encCliqueInstance encBool := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hlu : ComputableInPolyTime
      (fun x : CliqueInstance => x.graph.distinctVertices.listsUpTo 3)
      encCliqueInstance (encList (encList encNat)) :=
    ComputableInPolyTime.listsUpTo (by fun_prop) 3
  have hdd := computableInPolyTime_dedupNat (snd encCliqueInstance (encList encNat))
  have hall := allWithInput (test := fun (q : CliqueInstance × List ℕ) u =>
      (dedupNat q.2).all fun v => decide (u = v) || q.1.graph.adjBool u v) hdd
    (allWithInput (test := fun (r : (CliqueInstance × List ℕ) × ℕ) v =>
        decide (r.2 = v) || r.1.1.graph.adjBool r.2 v) (hdd.comp (fst _ _)) (by fun_prop))
  have hlen := hb.comp ((length_list encNat).comp hdd)
  exact anyWithInput (test := fun (x : CliqueInstance) S =>
    decide ((dedupNat S).length = x.m) && (dedupNat S).all fun u =>
      (dedupNat S).all fun v => decide (u = v) || x.graph.adjBool u v) hlu
    ((decide_eq' hlen (by fun_prop)).bool_and' hall)

private theorem polyOfEq {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f eA eB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g eA eB := (funext h) ▸ hf

private theorem polyCm2 :
    ComputableInPolyTime (fun x : CliqueInstance => x.m * (x.m - 1) / 2)
      encCliqueInstance encNat := by
  have hm : ComputableInPolyTime (fun x : CliqueInstance => x.m) encCliqueInstance encNat :=
    by fun_prop
  exact polyOfEq (binary_shiftRight' (binary_mul.comp (hm.prod (binary_sub' hm (const 1))))
    (const 1)) fun _ => Nat.shiftRight_eq_div_pow _ 1

private def cliqueHallGraph (x : CliqueInstance) : Graph :=
  let n := x.graph.distinctVertices.length
  let es := canonEdges x.graph x.graph.distinctVertices
  let pad := min es.length (x.m * (x.m - 1) / 2 - x.m - 1)
  Graph.ofAdj (((List.range es.length).map fun e => (false, e)) ++
      ((List.range (n + pad)).map fun w => (true, w)))
    (cliqueHallAdj es n)

private theorem computableInPolyTime_cliqueHallGraph :
    ComputableInPolyTime cliqueHallGraph encCliqueInstance encGraph := by
  have hn : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encUnary := (length_list encNat).comp (by fun_prop)
  have hesLen := (length_list (encPair encUnary encUnary)).comp computableInPolyTime_canonEdges
  have hm : ComputableInPolyTime (fun x : CliqueInstance => x.m) encCliqueInstance encNat :=
    by fun_prop
  have hpadU := binary_min_unary' hesLen (binary_sub' (binary_sub' polyCm2 hm) (const 1))
  have hnpad := unary_add.comp (hn.prod hpadU)
  have hbvs := (polyRangeMap (f := fun _ e => (false, e)) hesLen
    ((const (encOut := encBool) false).prod (snd encCliqueInstance encUnary))).listAppend'
    (polyRangeMap (f := fun _ w => (true, w)) hnpad
      ((const (encOut := encBool) true).prod (snd encCliqueInstance encUnary)))
  exact Graph.computableInPolyTime_ofAdj
    (adj := fun x : CliqueInstance =>
      cliqueHallAdj (canonEdges x.graph x.graph.distinctVertices) x.graph.distinctVertices.length)
    hbvs computableInPolyTime_cliqueHallAdj

/-- `cliqueToHallSet` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToHallSet :
    ComputableInPolyTime cliqueToHallSet encCliqueInstance encHallSet := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hn : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encUnary := (length_list encNat).comp (by fun_prop)
  have hesLen := (length_list (encPair encUnary encUnary)).comp computableInPolyTime_canonEdges
  have hesLenNat := hb.comp hesLen
  have hm : ComputableInPolyTime (fun x : CliqueInstance => x.m) encCliqueInstance encNat :=
    by fun_prop
  have hpadU := binary_min_unary' hesLen (binary_sub' (binary_sub' polyCm2 hm) (const 1))
  have hnpad := unary_add.comp (hn.prod hpadU)
  have hL : ComputableInPolyTime
      (fun x : CliqueInstance => List.range (canonEdges x.graph x.graph.distinctVertices).length)
      encCliqueInstance (encList encNat) :=
    polyOfEq (polyRangeMap (f := fun _ i => i) hesLen (hb.comp (snd encCliqueInstance encUnary)))
      fun _ => List.map_id _
  have hR := polyRangeMap
    (f := fun (x : CliqueInstance) (i : ℕ) =>
      (canonEdges x.graph x.graph.distinctVertices).length + i)
    hnpad (binary_add' (hesLenNat.comp (fst encCliqueInstance encUnary))
      (hb.comp (snd encCliqueInstance encUnary)))
  refine polyOfEq (ComputableInPolyTime.ite (c := fun x : CliqueInstance => x.m ≤ 3) (by fun_prop)
    (polyBoolIte computableInPolyTime_hasSmallClique (const hallYes) (const hallNo))
    (ComputableInPolyTime.ite
      (c := fun x : CliqueInstance =>
        (canonEdges x.graph x.graph.distinctVertices).length < x.m * (x.m - 1) / 2)
      (binary_lt' hesLenNat polyCm2) (const hallNo)
      (encHallSet_mk_polyTime computableInPolyTime_cliqueHallGraph hL hR polyCm2))) fun x => ?_
  dsimp only [cliqueToHallSet, cliqueHallGraph]
  by_cases h1 : x.m ≤ 3
  · simp only [h1, decide_true, ↓reduceIte]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (canonEdges x.graph x.graph.distinctVertices).length < x.m * (x.m - 1) / 2
    · simp only [h2, decide_true, ↓reduceIte]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
        Nat.min_eq_right (show x.m * (x.m - 1) / 2 - x.m - 1 ≤
          (canonEdges x.graph x.graph.distinctVertices).length by omega)]

/-- `Clique` reduces in polynomial time to `HallSet`. -/
theorem polyTimeReducible_Clique_hallSet :
    PolyTimeReducible encCliqueInstance encHallSet Clique hallSet :=
  ⟨cliqueToHallSet, computableInPolyTime_cliqueToHallSet, fun x => (cliqueToHallSet_mem_iff x).symm⟩

/-- `Clique` (parameterized by `m`) FPT-reduces to `HallSet` (parameterized by `k`). -/
theorem fptReducible_Clique_hallSet :
    FPTReducible encCliqueInstance encHallSet (·.m) (·.bound) Clique hallSet :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToHallSet
    (h := fun m => m * m + 1)
    (fun x => by
      unfold cliqueToHallSet
      by_cases h1 : x.m ≤ 3
      · by_cases hsc : hasSmallClique x.graph x.m = true <;> simp [h1, hsc, hallYes, hallNo]
      · simp only [h1, ↓reduceIte]
        split_ifs
        · simp [hallNo]
        · exact (Nat.div_le_self _ 2).trans
            ((Nat.mul_le_mul_left x.m (Nat.sub_le _ 1)).trans (Nat.le_succ _)))
    fun x => (cliqueToHallSet_mem_iff x).symm

/-- `HallSet` is `NP`-complete (`defensive_domination.tex:233`). -/
theorem hallSet_npComplete : NPComplete encHallSet hallSet :=
  ⟨hallSet_mem_NP, Clique_npComplete.2.trans polyTimeReducible_Clique_hallSet⟩

/-- `HallSet` is `W[1]`-hard parameterized by `k` (`defensive_domination.tex:233`, Cygan et al.
2015, Exercise 13.28), proved under standard Lean axioms via `Cslib.Complexity.Clique_wHard`. -/
theorem hallSet_wHard : WHard 1 encHallSet (·.bound) hallSet :=
  Clique_wHard.trans fptReducible_Clique_hallSet

/-! ### 2. Lemma 2: `BadDefense` and `GoodDefense` complexity -/

private def isDefenseWFBool (x : DefenseCheckInstance) : Bool :=
  decide (1 ≤ x.attackSize) && x.defense.all fun d => decide (d ∈ x.graph.vertices)

private theorem isDefenseWFBool_eq_true_iff (x : DefenseCheckInstance) :
    isDefenseWFBool x = true ↔ x.IsWellFormed := by
  simp only [isDefenseWFBool, DefenseCheckInstance.isWellFormed_iff, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]

private theorem computableInPolyTime_isDefenseWFBool :
    ComputableInPolyTime isDefenseWFBool encDefenseCheck encBool := by
  unfold isDefenseWFBool
  have hall : ComputableInPolyTime
      (fun x : DefenseCheckInstance => x.defense.all fun d => decide (d ∈ x.graph.vertices))
      encDefenseCheck encBool := allWithInput (by fun_prop) (by fun_prop)
  fun_prop

/-- `BadDefense` belongs to `NP` (`defensive_domination.tex:225`). -/
theorem badDefense_mem_NP : badDefense ∈ NP encDefenseCheck := by
  let check : DefenseCheckInstance × List ℕ → Bool := fun p =>
    isDefenseWFBool p.1 && decide (p.2.length ≤ p.1.attackSize) &&
      decide (((dedupNat p.1.defense).filter (inClosedNbrBool p.1.graph p.2)).length < p.2.length)
  have hwf := computableInPolyTime_isDefenseWFBool
  have hflt : ComputableInPolyTime
      (fun p : DefenseCheckInstance × List ℕ =>
        (dedupNat p.1.defense).filter (inClosedNbrBool p.1.graph p.2))
      (encWithEntries encDefenseCheck encNat) (encList encNat) :=
    filterWithInput (by fun_prop)
      (anyWithInput (test := fun (q : (DefenseCheckInstance × List ℕ) × ℕ) a =>
        decide (q.2 = a) || q.1.1.graph.adjBool a q.2) ((snd _ _).comp (fst _ _)) (by fun_prop))
  have hb := ComputableInPolyTime.unary_to_binary
  have hmem := mem_NP_of_subsetWitness (enc := encDefenseCheck) (encγ := encNat)
    (vs := fun x => x.graph.distinctVertices) (by fun_prop)
    (check := check) (by dsimp only [check]; fun_prop)
    (P := fun x S => x.IsWellFormed ∧ S.card ≤ x.attackSize ∧
      setCount x.defenseFinset
        (closedNbrFinset x.graph.induced (S.subtype (· ∈ x.graph.vertices))) < S.card)
    fun x A hAnd hAsub => by
      have hAV : ∀ a ∈ A, a ∈ x.graph.vertices := fun a ha =>
        Graph.mem_distinctVertices.mp (hAsub a ha)
      simp only [check, Bool.and_eq_true, isDefenseWFBool_eq_true_iff, decide_eq_true_eq,
        List.toFinset_card_of_nodup hAnd, and_assoc]
      refine and_congr_right fun hxwf => and_congr_right fun _ => ?_
      have hDV : ∀ d ∈ dedupNat x.defense, d ∈ x.graph.vertices := fun d hd =>
        hxwf.2 d (mem_dedupNat.mp hd)
      have hdeq : ((dedupNat x.defense).toFinset.subtype (· ∈ x.graph.vertices)) =
          x.defenseFinset := by
        rw [toFinset_dedupNat]; rfl
      rw [← hdeq, setCount_closedNbr_eq_filter_length (nodup_dedupNat _) hDV hAV]
  convert hmem using 1
  ext x
  simp only [mem_badDefense_iff, Graph.mem_distinctVertices]
  constructor
  · rintro ⟨hxwf, A, hcard, hlt⟩
    have hmap : (A.map (.subtype _)).subtype (· ∈ x.graph.vertices) = A := subtype_map_subtype A
    refine ⟨A.map (.subtype _), fun v hv => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2,
      hxwf, (Finset.card_map _).trans_le hcard, ?_⟩
    rwa [hmap, Finset.card_map]
  · rintro ⟨S, hSV, hxwf, hcard, hlt⟩
    have hsc : (S.subtype (· ∈ x.graph.vertices)).card = S.card := by
      rw [← Finset.card_map (.subtype _), Finset.subtype_map, Finset.filter_eq_self.mpr hSV]
    exact ⟨hxwf, S.subtype (· ∈ x.graph.vertices), hsc.trans_le hcard, hsc.symm ▸ hlt⟩

private def badDefNo : DefenseCheckInstance := ⟨⟨[0], []⟩, [0], 1⟩

private def badDefYes : DefenseCheckInstance := ⟨⟨[0], []⟩, [], 1⟩

private theorem badDefNo_not_mem : badDefNo ∉ badDefense := by
  rintro ⟨_, A, _, hlt⟩
  have hdef : badDefNo.defenseFinset = Finset.univ := by
    ext ⟨u, hu⟩
    exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_subtype.mpr (List.mem_toFinset.mpr hu)⟩
  rw [hdef, setCount_eq_card_inter, Finset.univ_inter] at hlt
  exact absurd (Finset.card_le_card (subset_closedNbrFinset _ A)) (not_le_of_gt hlt)

private theorem badDefYes_mem : badDefYes ∈ badDefense := by
  refine ⟨⟨le_rfl, by simp [badDefYes]⟩, Finset.univ, ?_, ?_⟩
  · rw [Finset.card_univ, badDefYes.graph.card_vertexSubtype]; decide
  · have hdef : badDefYes.defenseFinset = ∅ := by
      ext ⟨u, _⟩
      refine ⟨fun h => ?_, fun h => (Finset.notMem_empty _ h).elim⟩
      have hm : u ∈ ([] : List ℕ) := List.mem_toFinset.mp (Finset.mem_subtype.mp h)
      cases hm
    rw [hdef, setCount_empty_left, Finset.card_univ, badDefYes.graph.card_vertexSubtype]; decide

private theorem badDefNo_mem_goodDefense : badDefNo ∈ goodDefense :=
  (mem_goodDefense_iff_not_mem_badDefense ⟨le_rfl, by simp [badDefNo]⟩).mpr badDefNo_not_mem

/-- Adjacency test for the `HallSet → BadDefense` reduction (`defensive_domination.tex:234–236`):
`(0, i)` for `us[i] ∈ U`, `(1, j)` for `ws[j] ∈ W`, and `(2, r)` for `r < k'` in the added set `C`
joined to all of `W` and none of `U`. -/
private def hallBadAdj (G : Graph) (us ws : List ℕ) (p q : ℕ × ℕ) : Bool :=
  if p.1 = 0 && q.1 = 1 then G.adjBool (us.getD p.2 0) (ws.getD q.2 0)
  else if p.1 = 1 && q.1 = 0 then G.adjBool (ws.getD p.2 0) (us.getD q.2 0)
  else decide ((p.1 = 1 && q.1 = 2) || (p.1 = 2 && q.1 = 1))

/-- Polynomial-time FPT reduction from `HallSet` to `BadDefense`
(`defensive_domination.tex:234–245`). -/
@[nolint defsWithUnderscore]
def hallSetToBadDefense (x : HallSetInstance) : DefenseCheckInstance :=
  if !isBipartitionBool x then badDefNo
  else
    let us := dedupNat x.leftPart
    let ws := dedupNat x.rightPart
    if us.length = 0 then badDefNo
    else
      let k' := min x.bound us.length
      let gvs : List (ℕ × ℕ) :=
        ((List.range us.length).map fun i => (0, i)) ++
          ((List.range ws.length).map fun j => (1, j)) ++
          ((List.range k').map fun r => (2, r))
      ⟨Graph.ofAdj gvs (hallBadAdj x.graph us ws),
        (List.range (ws.length + k')).map (us.length + ·),
        k'⟩

private theorem hallSetToBadDefense_mem_iff (x : HallSetInstance) :
    hallSetToBadDefense x ∈ badDefense ↔ x ∈ hallSet := by
  classical
  unfold hallSetToBadDefense
  by_cases hbpB : isBipartitionBool x = true
  · have hbip : x.IsBipartition := (isBipartitionBool_eq_true_iff x).mp hbpB
    simp only [hbpB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set us := dedupNat x.leftPart
    set ws := dedupNat x.rightPart
    by_cases hu0 : us.length = 0
    · simp only [hu0, ↓reduceIte, badDefNo_not_mem, false_iff, mem_hallSet_iff]
      rintro ⟨_, X, hXL, _, hlt⟩
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      have : u.1 ∈ us := mem_dedupNat.mpr (hXL u hu)
      rw [List.eq_nil_of_length_eq_zero hu0] at this; cases this
    · simp only [hu0, ↓reduceIte]
      set nU := us.length
      set nW := ws.length
      let k' := min x.bound nU
      have hk'_pos : 1 ≤ k' := Nat.le_min.mpr ⟨hbip.1, by omega⟩
      have hk'_le : k' ≤ x.bound := Nat.min_le_left _ _
      set gvs : List (ℕ × ℕ) :=
        ((List.range nU).map fun i => (0, i)) ++
          ((List.range nW).map fun j => (1, j)) ++
          ((List.range k').map fun r => (2, r))
      have hgvs_len : gvs.length = nU + nW + k' := by simp [gvs, Nat.add_assoc]
      have hg0 : ∀ i (hi : i < nU), gvs[i]'(by omega) = (0, i) := fun i hi => by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [hi]),
          List.getElem_map, List.getElem_range]
      have hg1 : ∀ j (hj : j < nW), gvs[nU + j]'(by omega) = (1, j) := fun j hj => by
        rw [List.getElem_append_left (by simp [hj]), List.getElem_append_right (by simp),
          List.getElem_map]; simp
      have hg1' : ∀ v, nU ≤ v → (hlt : v < nU + nW) →
          gvs[v]'(by rw [hgvs_len]; exact hlt.trans_le (Nat.le_add_right _ k')) = (1, v - nU) :=
        fun v hge hlt => by
          have hs := hg1 (v - nU) (by omega)
          have heq : nU + (v - nU) = v := by omega
          simpa only [heq] using hs
      have hg2 : ∀ r (hr : r < k'),
          gvs[nU + nW + r]'(by rw [hgvs_len]; exact Nat.add_lt_add_left hr _) = (2, r) :=
        fun r hr => by rw [List.getElem_append_right (by simp), List.getElem_map]; simp
      have hg2' : ∀ v, nU + nW ≤ v → (hv : v < nU + nW + k') →
          gvs[v]'(by rw [hgvs_len]; exact hv) = (2, v - nU - nW) := fun v hge hv => by
        have hs := hg2 (v - nU - nW) (by omega)
        have heq : nU + nW + (v - nU - nW) = v := by omega
        simpa only [heq] using hs
      have hsym : ∀ p q, hallBadAdj x.graph us ws p q = hallBadAdj x.graph us ws q p := by
        rintro ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
        unfold hallBadAdj
        by_cases h01 : t₁ = 0 ∧ t₂ = 1
        · rcases h01 with ⟨rfl, rfl⟩
          exact Bool.eq_iff_iff.mpr (by simp [x.graph.toSimpleGraph.adj_comm])
        · by_cases h10 : t₁ = 1 ∧ t₂ = 0
          · rcases h10 with ⟨rfl, rfl⟩
            exact Bool.eq_iff_iff.mpr (by simp [x.graph.toSimpleGraph.adj_comm])
          · have hf1 : (decide (t₁ = 0) && decide (t₂ = 1)) = false := by
              rw [Bool.eq_false_iff]; simpa using h01
            have hf2 : (decide (t₁ = 1) && decide (t₂ = 0)) = false := by
              rw [Bool.eq_false_iff]; simpa using h10
            have hf3 : (decide (t₂ = 0) && decide (t₁ = 1)) = false := by
              rw [Bool.eq_false_iff]; simpa [and_comm] using h10
            have hf4 : (decide (t₂ = 1) && decide (t₁ = 0)) = false := by
              rw [Bool.eq_false_iff]; simpa [and_comm] using h01
            change (if (decide (t₁ = 0) && decide (t₂ = 1)) = true then _
                else if (decide (t₁ = 1) && decide (t₂ = 0)) = true then _ else _) =
              (if (decide (t₂ = 0) && decide (t₁ = 1)) = true then _
                else if (decide (t₂ = 1) && decide (t₁ = 0)) = true then _ else _)
            simp only [hf1, hf2, hf3, hf4, Bool.false_eq_true, ↓reduceIte]
            congr 1
            rw [Bool.and_comm (decide (t₂ = 1)), Bool.and_comm (decide (t₂ = 2)), Bool.or_comm]
      set G' := Graph.ofAdj gvs (hallBadAdj x.graph us ws)
      have hG'_mem : ∀ v : {v // v ∈ G'.vertices}, v.1 < nU + nW + k' := fun v => by
        have hv : v.1 ∈ List.range gvs.length := v.2
        rw [List.mem_range, hgvs_len] at hv; exact hv
      have hG'_adj : ∀ a b : ℕ, (ha : a < nU + nW + k') → (hb : b < nU + nW + k') →
          (G'.toSimpleGraph.Adj a b ↔ a ≠ b ∧ hallBadAdj x.graph us ws
            (gvs[a]'(by rw [hgvs_len]; exact ha))
            (gvs[b]'(by rw [hgvs_len]; exact hb)) = true) := by
        intro a b ha hb
        rw [Graph.ofAdj_adj]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨_, _, hor⟩
          rwa [hsym gvs[b] gvs[a], Bool.or_self] at hor
        · intro h; exact ⟨by rw [hgvs_len]; exact ha, by rw [hgvs_len]; exact hb, by simp [h]⟩
      let inst : DefenseCheckInstance :=
        ⟨G', (List.range (nW + k')).map (nU + ·), k'⟩
      have hwf : inst.IsWellFormed := ⟨hk'_pos, fun d hd => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
        simp only [inst, G', Graph.ofAdj, List.mem_range, hgvs_len]
        have := List.mem_range.mp hr; omega⟩
      have hmem_D : ∀ v : {v // v ∈ G'.vertices}, v ∈ inst.defenseFinset ↔ nU ≤ v.1 := fun v => by
        have hv := hG'_mem v
        rw [DefenseCheckInstance.mem_defenseFinset_iff]
        simp only [inst, List.mem_map, List.mem_range]
        exact ⟨fun ⟨_, _, he⟩ => by omega, fun hge => ⟨v.1 - nU, by omega, by omega⟩⟩
      change inst ∈ badDefense ↔ x ∈ hallSet
      simp only [mem_badDefense_iff, mem_hallSet_iff, hwf, hbip, true_and]
      constructor
      · rintro ⟨A, hAcard, hAlt⟩
        change A.card ≤ k' at hAcard
        rw [setCount_eq_card_inter] at hAlt
        change (inst.defenseFinset ∩ closedNbrFinset G'.induced A).card < A.card at hAlt
        have hno_W : ∀ a ∈ A, ¬ (nU ≤ a.1 ∧ a.1 < nU + nW) := fun a ha ⟨hge, hlt⟩ => by
          have ha_lt := hG'_mem a
          let Cset : Finset {v // v ∈ G'.vertices} :=
            (Finset.range k').attach.image fun r : {r // r ∈ Finset.range k'} =>
              ⟨nU + nW + r.1, by
                simp only [G', Graph.ofAdj, List.mem_range, hgvs_len]
                have := Finset.mem_range.mp r.2; omega⟩
          have hCc : Cset.card = k' := by
            rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
            intro r₁ r₂ h; have := Subtype.mk.inj h; exact Subtype.ext (by omega)
          have hCsub : Cset ⊆ inst.defenseFinset ∩ closedNbrFinset G'.induced A := fun c hc => by
            obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hc
            have hrl := Finset.mem_range.mp r.2
            refine Finset.mem_inter.mpr ⟨(hmem_D _).mpr (by dsimp only; omega),
              mem_closedNbrFinset.mpr ⟨a, ha, .inr ?_⟩⟩
            rw [Graph.induced_adj, hG'_adj a.1 (nU + nW + r.1) ha_lt (by omega)]
            simp [hg1' a.1 hge hlt, hg2 r.1 hrl, hallBadAdj, show a.1 ≠ nU + nW + r.1 by omega]
          have := (hCc ▸ Finset.card_le_card hCsub : k' ≤ _)
          omega
        let AU := A.filter fun a => a.1 < nU
        let AC := A.filter fun a => nU + nW ≤ a.1
        have hApart : A.card = AU.card + AC.card := by
          have hunion : A = AU ∪ AC := by
            ext a; simp only [AU, AC, Finset.mem_union, Finset.mem_filter]
            refine ⟨fun ha => ?_, fun h => h.elim And.left And.left⟩
            by_cases h1 : a.1 < nU
            · exact .inl ⟨ha, h1⟩
            · have := hno_W a ha; exact .inr ⟨ha, by omega⟩
          have hdisj : Disjoint AU AC := Finset.disjoint_left.mpr fun a h₁ h₂ => by
            have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega
          conv_lhs => rw [hunion]
          exact Finset.card_union_of_disjoint hdisj
        let X : Finset {v // v ∈ x.graph.vertices} :=
          AU.attach.image fun a : {a // a ∈ AU} =>
            have haU : a.1.1 < nU := (Finset.mem_filter.mp a.2).2
            ⟨us[a.1.1]'haU, hbip.2.1 _ (mem_dedupNat.mp (List.getElem_mem haU))⟩
        have hXc : X.card = AU.card := by
          rw [Finset.card_image_of_injective, Finset.card_attach]
          intro a₁ a₂ heq
          exact Subtype.ext (Subtype.ext
            ((List.Nodup.getElem_inj_iff (nodup_dedupNat x.leftPart)).mp (Subtype.mk.inj heq)))
        have hmemW : ∀ w ∈ openNeighborFinset x.graph.induced X, w.1 ∈ ws := fun w hw => by
          obtain ⟨hwN, hwX⟩ := mem_openNeighborFinset.mp hw
          obtain ⟨u, huX, rfl | hadj⟩ := mem_closedNbrFinset.mp hwN
          · exact (hwX huX).elim
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp huX
            have haU : a.1.1 < nU := (Finset.mem_filter.mp a.2).2
            have huL : us[a.1.1]'haU ∈ x.leftPart := mem_dedupNat.mp (List.getElem_mem haU)
            exact mem_dedupNat.mpr ((hbip.2.2.2.2.2 _ w hadj).elim And.right
              fun h => (hbip.2.2.2.2.1 _ ⟨huL, h.1⟩).elim)
        let NW : Finset {v // v ∈ G'.vertices} :=
          (openNeighborFinset x.graph.induced X).attach.image
            fun w : {w // w ∈ openNeighborFinset x.graph.induced X} =>
              have hj : ws.idxOf w.1.1 < nW := List.idxOf_lt_length_of_mem (hmemW w.1 w.2)
              ⟨nU + ws.idxOf w.1.1,
                by simp only [G', Graph.ofAdj, List.mem_range, hgvs_len]; omega⟩
        have hNWc : NW.card = (openNeighborFinset x.graph.induced X).card := by
          rw [Finset.card_image_of_injective, Finset.card_attach]
          intro w₁ w₂ heq
          have hj_eq : ws.idxOf w₁.1.1 = ws.idxOf w₂.1.1 := by
            have := Subtype.mk.inj heq; omega
          exact Subtype.ext (Subtype.ext ((List.idxOf_inj (hmemW w₁.1 w₁.2)).mp hj_eq))
        have hNW_disj : Disjoint NW AC := Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
          obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv₁
          have hge : nU + nW ≤ nU + ws.idxOf w.1.1 := (Finset.mem_filter.mp hv₂).2
          have := List.idxOf_lt_length_of_mem (hmemW w.1 w.2)
          omega
        have hsub : NW ∪ AC ⊆ inst.defenseFinset ∩ closedNbrFinset G'.induced A := fun v hv => by
          rcases Finset.mem_union.mp hv with hvN | hvC
          · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hvN
            obtain ⟨hwN, hwX⟩ := mem_openNeighborFinset.mp w.2
            obtain ⟨u, huX, rfl | hadj⟩ := mem_closedNbrFinset.mp hwN
            · exact (hwX huX).elim
            · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp huX
              obtain ⟨haA, haU⟩ := Finset.mem_filter.mp a.2
              have hj : ws.idxOf w.1.1 < nW := List.idxOf_lt_length_of_mem (hmemW w.1 w.2)
              have hia : a.1.1 < nU + nW + k' :=
                haU.trans_le ((Nat.le_add_right nU nW).trans (Nat.le_add_right _ k'))
              have hjb : nU + ws.idxOf w.1.1 < nU + nW + k' :=
                (Nat.add_lt_add_left hj nU).trans_le (Nat.le_add_right _ k')
              refine Finset.mem_inter.mpr ⟨(hmem_D _).mpr (Nat.le_add_right nU _),
                mem_closedNbrFinset.mpr ⟨a.1, haA, .inr ?_⟩⟩
              change G'.toSimpleGraph.Adj a.1.1 (nU + ws.idxOf w.1.1)
              refine (hG'_adj a.1.1 (nU + ws.idxOf w.1.1) hia hjb).mpr ⟨by omega, ?_⟩
              unfold hallBadAdj
              rw [hg0 a.1.1 haU, hg1 (ws.idxOf w.1.1) hj]
              simp only [decide_true, Bool.and_self, ↓reduceIte, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem haU, List.getElem?_eq_getElem hj, Option.getD_some,
                List.getElem_idxOf, Graph.adjBool_eq_true_iff]
              exact hadj
          · obtain ⟨hvA, hge⟩ := Finset.mem_filter.mp hvC
            exact Finset.mem_inter.mpr ⟨(hmem_D _).mpr (by omega),
              mem_closedNbrFinset.mpr ⟨v, hvA, .inl rfl⟩⟩
        have hle := (Finset.card_union_of_disjoint hNW_disj).symm.trans_le
          (Finset.card_le_card hsub)
        refine ⟨X, fun u hu => by
            obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu
            exact mem_dedupNat.mp (List.getElem_mem _),
          by have : k' ≤ x.bound := Nat.min_le_left _ _; omega, by omega⟩
      · rintro ⟨X, hXL, hXcard, hXlt⟩
        have hXle_U : X.card ≤ nU := by
          have hinj : Set.InjOn Subtype.val (X : Set {v // v ∈ x.graph.vertices}) :=
            fun _ _ _ _ => Subtype.ext
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card fun v hv => by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
            exact List.mem_toFinset.mpr (mem_dedupNat.mpr (hXL u hu))).trans
            (List.toFinset_card_of_nodup (nodup_dedupNat x.leftPart)).le
        let A : Finset {v // v ∈ G'.vertices} :=
          X.attach.image fun u : {u // u ∈ X} =>
            have hi : us.idxOf u.1.1 < nU :=
              List.idxOf_lt_length_of_mem (mem_dedupNat.mpr (hXL u.1 u.2))
            ⟨us.idxOf u.1.1, by simp only [G', Graph.ofAdj, List.mem_range, hgvs_len]; omega⟩
        have hAc : A.card = X.card := by
          rw [Finset.card_image_of_injective, Finset.card_attach]
          intro u₁ u₂ heq
          exact Subtype.ext (Subtype.ext
            ((List.idxOf_inj (mem_dedupNat.mpr (hXL u₁.1 u₁.2))).mp (Subtype.mk.inj heq)))
        refine ⟨A, hAc.trans_le (Nat.le_min.mpr ⟨hXcard, hXle_U⟩), ?_⟩
        rw [setCount_eq_card_inter, hAc]
        have hle_nbr : (inst.defenseFinset ∩ closedNbrFinset G'.induced A).card ≤
            (openNeighborFinset x.graph.induced X).card := by
          refine Finset.card_le_card_of_injOn
            (fun d => if hj : d.1 - nU < nW then
              ⟨ws[d.1 - nU]'hj, hbip.2.2.1 _ (mem_dedupNat.mp (List.getElem_mem hj))⟩
            else ⟨us[0]'(by omega), hbip.2.1 _ (mem_dedupNat.mp (List.getElem_mem _))⟩)
            (fun d hd => ?_) fun d₁ h₁ d₂ h₂ heq => ?_
          · obtain ⟨hdD, hdN⟩ := Finset.mem_inter.mp hd
            have hdge : nU ≤ d.1 := (hmem_D d).mp hdD
            have hdlt := hG'_mem d
            obtain ⟨a, haA, rfl | hadj⟩ := mem_closedNbrFinset.mp hdN
            · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp haA
              have hi : us.idxOf u.1.1 < nU :=
                List.idxOf_lt_length_of_mem (mem_dedupNat.mpr (hXL u.1 u.2))
              change nU ≤ us.idxOf u.1.1 at hdge; omega
            · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp haA
              have hi : us.idxOf u.1.1 < us.length :=
                List.idxOf_lt_length_of_mem (mem_dedupNat.mpr (hXL u.1 u.2))
              have hia : us.idxOf u.1.1 < nU + nW + k' :=
                hi.trans_le ((Nat.le_add_right nU nW).trans (Nat.le_add_right _ k'))
              change G'.toSimpleGraph.Adj (us.idxOf u.1.1) d.1 at hadj
              have hadj2 := ((hG'_adj (us.idxOf u.1.1) d.1 hia hdlt).mp hadj).2
              by_cases hj : d.1 - nU < nW
              · unfold hallBadAdj at hadj2
                rw [hg0 _ hi, hg1' d.1 hdge (by omega)] at hadj2
                simp only [decide_true, Bool.and_self, ↓reduceIte,
                  Graph.adjBool_eq_true_iff] at hadj2
                have hgu : us.getD (us.idxOf u.1.1) 0 = u.1.1 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
                    List.getElem_idxOf]
                have hgw : ws.getD (d.1 - nU) 0 = ws[d.1 - nU]'hj := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                rw [hgu, hgw] at hadj2
                simp only [hj, ↓reduceDIte]
                have hwR : ws[d.1 - nU] ∈ x.rightPart := mem_dedupNat.mp (List.getElem_mem hj)
                exact mem_openNeighborFinset.mpr ⟨mem_closedNbrFinset.mpr ⟨u.1, u.2, .inr hadj2⟩,
                  fun hX => hbip.2.2.2.2.1 _ ⟨hXL _ hX, hwR⟩⟩
              · unfold hallBadAdj at hadj2
                rw [hg0 _ hi, hg2' d.1 (by omega) hdlt] at hadj2
                simp at hadj2
          · have hW : ∀ d ∈ inst.defenseFinset ∩ closedNbrFinset G'.induced A,
                nU ≤ d.1 ∧ d.1 - nU < nW := fun d hd => by
              obtain ⟨hdD, hdN⟩ := Finset.mem_inter.mp hd
              have hdge : nU ≤ d.1 := (hmem_D d).mp hdD
              have hdlt := hG'_mem d
              refine ⟨hdge, ?_⟩
              by_contra hj
              obtain ⟨a, haA, rfl | hadj⟩ := mem_closedNbrFinset.mp hdN
              · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp haA
                have hi : us.idxOf u.1.1 < nU :=
                  List.idxOf_lt_length_of_mem (mem_dedupNat.mpr (hXL u.1 u.2))
                change nU ≤ us.idxOf u.1.1 at hdge; omega
              · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp haA
                have hi := List.idxOf_lt_length_of_mem (mem_dedupNat.mpr (hXL u.1 u.2))
                have hia : us.idxOf u.1.1 < nU + nW + k' :=
                  hi.trans_le ((Nat.le_add_right nU nW).trans (Nat.le_add_right _ k'))
                change G'.toSimpleGraph.Adj (us.idxOf u.1.1) d.1 at hadj
                have hadj2 := ((hG'_adj (us.idxOf u.1.1) d.1 hia hdlt).mp hadj).2
                unfold hallBadAdj at hadj2
                rw [hg0 _ hi, hg2' d.1 (by omega) hdlt] at hadj2
                simp at hadj2
            obtain ⟨hg₁, hj₁⟩ := hW d₁ h₁; obtain ⟨hg₂, hj₂⟩ := hW d₂ h₂
            simp only [hj₁, hj₂, ↓reduceDIte] at heq
            have := (List.Nodup.getElem_inj_iff (nodup_dedupNat x.rightPart)).mp
              (Subtype.mk.inj heq)
            exact Subtype.ext (by omega)
        exact hle_nbr.trans_lt hXlt
  · have hbpF : isBipartitionBool x = false := Bool.eq_false_iff.mpr hbpB
    have hnbp : ¬ x.IsBipartition := fun h => hbpB ((isBipartitionBool_eq_true_iff x).mpr h)
    simp only [hbpF, Bool.not_false, ↓reduceIte, badDefNo_not_mem, mem_hallSet_iff,
      hnbp, false_and]

private theorem computableInPolyTime_hallBadAdj :
    ComputableInPolyTime (fun p : HallSetInstance × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      hallBadAdj p.1.graph (dedupNat p.1.leftPart) (dedupNat p.1.rightPart) p.2.1 p.2.2)
      (encPair encHallSet (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
      encBool := by
  let eV := encPair encUnary encUnary
  have hus := computableInPolyTime_dedupNat (encHallSet_leftPart_polyTime id')
  have hws := computableInPolyTime_dedupNat (encHallSet_rightPart_polyTime id')
  have hp1 := fst encHallSet (encPair eV eV); have hp2 := snd encHallSet (encPair eV eV)
  have hv1 := (fst eV eV).comp hp2; have hv2 := (snd eV eV).comp hp2
  have ht1 := (fst encUnary encUnary).comp hv1; have hi1 := (snd encUnary encUnary).comp hv1
  have ht2 := (fst encUnary encUnary).comp hv2; have hi2 := (snd encUnary encUnary).comp hv2
  have hg := encHallSet_graph_polyTime hp1
  have hu1 := listGetDWithInput (hus.comp hp1) hi1 0
  have hw2 := listGetDWithInput (hws.comp hp1) hi2 0
  have hw1 := listGetDWithInput (hws.comp hp1) hi1 0
  have hu2 := listGetDWithInput (hus.comp hp1) hi2 0
  have hc01 := (decide_eq' ht1 (const 0)).bool_and' (decide_eq' ht2 (const 1))
  have hc10 := (decide_eq' ht1 (const 1)).bool_and' (decide_eq' ht2 (const 0))
  have hc12 := ((decide_eq' ht1 (const 1)).bool_and' (decide_eq' ht2 (const 2))).bool_or'
    ((decide_eq' ht1 (const 2)).bool_and' (decide_eq' ht2 (const 1)))
  have hfn : (fun p : HallSetInstance × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      hallBadAdj p.1.graph (dedupNat p.1.leftPart) (dedupNat p.1.rightPart) p.2.1 p.2.2) =
    fun p => if (decide (p.2.1.1 = 0) && decide (p.2.2.1 = 1)) = true then
        p.1.graph.adjBool ((dedupNat p.1.leftPart).getD p.2.1.2 0)
          ((dedupNat p.1.rightPart).getD p.2.2.2 0)
      else if (decide (p.2.1.1 = 1) && decide (p.2.2.1 = 0)) = true then
        p.1.graph.adjBool ((dedupNat p.1.rightPart).getD p.2.1.2 0)
          ((dedupNat p.1.leftPart).getD p.2.2.2 0)
      else (decide (p.2.1.1 = 1) && decide (p.2.2.1 = 2)) ||
        (decide (p.2.1.1 = 2) && decide (p.2.2.1 = 1)) := by
    funext p; unfold hallBadAdj; simp only [Bool.decide_eq_true]
  rw [hfn]
  exact polyBoolIte hc01 (Graph.computableInPolyTime_adjBool_comp hg hu1 hw2)
    (polyBoolIte hc10 (Graph.computableInPolyTime_adjBool_comp hg hw1 hu2) hc12)

private def hallBadGraph (x : HallSetInstance) : Graph :=
  let u := dedupNat x.leftPart
  let w := dedupNat x.rightPart
  let k' := min u.length x.bound
  Graph.ofAdj (((List.range u.length).map fun i => (0, i)) ++
      ((List.range w.length).map fun j => (1, j)) ++
      ((List.range k').map fun r => (2, r)))
    (hallBadAdj x.graph u w)

private theorem computableInPolyTime_hallBadGraph :
    ComputableInPolyTime hallBadGraph encHallSet encGraph := by
  have hnU := (length_list encNat).comp
    (computableInPolyTime_dedupNat (encHallSet_leftPart_polyTime id'))
  have hnW := (length_list encNat).comp
    (computableInPolyTime_dedupNat (encHallSet_rightPart_polyTime id'))
  have hkU := binary_min_unary' hnU (encHallSet_bound_polyTime id')
  have hgvs := ((polyRangeMap (f := fun _ i => (0, i)) hnU
      ((const (encOut := encUnary) 0).prod (snd encHallSet encUnary))).listAppend'
    (polyRangeMap (f := fun _ j => (1, j)) hnW
      ((const (encOut := encUnary) 1).prod (snd encHallSet encUnary)))).listAppend'
    (polyRangeMap (f := fun _ r => (2, r)) hkU
      ((const (encOut := encUnary) 2).prod (snd encHallSet encUnary)))
  exact Graph.computableInPolyTime_ofAdj
    (adj := fun x : HallSetInstance =>
      hallBadAdj x.graph (dedupNat x.leftPart) (dedupNat x.rightPart))
    hgvs computableInPolyTime_hallBadAdj

/-- `hallSetToBadDefense` is computable in polynomial time. -/
theorem computableInPolyTime_hallSetToBadDefense :
    ComputableInPolyTime hallSetToBadDefense encHallSet encDefenseCheck := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hnU := (length_list encNat).comp
    (computableInPolyTime_dedupNat (encHallSet_leftPart_polyTime id'))
  have hnW := (length_list encNat).comp
    (computableInPolyTime_dedupNat (encHallSet_rightPart_polyTime id'))
  have hkU := binary_min_unary' hnU (encHallSet_bound_polyTime id')
  have hD := polyRangeMap
    (f := fun (x : HallSetInstance) (i : ℕ) => (dedupNat x.leftPart).length + i)
    (unary_add.comp (hnW.prod hkU))
    (binary_add' ((hb.comp hnU).comp (fst encHallSet encUnary))
      (hb.comp (snd encHallSet encUnary)))
  exact polyOfEq (polyBoolIte (bool_not.comp computableInPolyTime_isBipartitionBool)
    (const badDefNo)
    (ComputableInPolyTime.ite (c := fun x : HallSetInstance => (dedupNat x.leftPart).length = 0)
      (decide_eq' hnU (const 0)) (const badDefNo)
      (encDefenseCheck_mk_polyTime computableInPolyTime_hallBadGraph hD (hb.comp hkU))))
    fun x => by
      dsimp only [hallSetToBadDefense, hallBadGraph, Function.comp_apply]
      by_cases h1 : (!isBipartitionBool x) = true <;> simp only [h1, ↓reduceIte]
      by_cases h2 : (dedupNat x.leftPart).length = 0 <;>
        simp only [h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_comm]

/-- `HallSet` reduces in polynomial time to `BadDefense` (`defensive_domination.tex:234–245`). -/
theorem polyTimeReducible_hallSet_badDefense :
    PolyTimeReducible encHallSet encDefenseCheck hallSet badDefense :=
  ⟨hallSetToBadDefense, computableInPolyTime_hallSetToBadDefense,
    fun x => (hallSetToBadDefense_mem_iff x).symm⟩

/-- `HallSet` (parameterized by `k`) FPT-reduces to `BadDefense` (parameterized by `k`)
(`defensive_domination.tex:234–245`). -/
theorem fptReducible_hallSet_badDefense :
    FPTReducible encHallSet encDefenseCheck (·.bound) (·.attackSize) hallSet badDefense :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_hallSetToBadDefense
    (h := fun k => k + 1)
    (fun x => by
      unfold hallSetToBadDefense
      by_cases h1 : isBipartitionBool x = true
      · by_cases h2 : (dedupNat x.leftPart).length = 0
        · simp [h1, h2, badDefNo]
        · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2]
          exact (Nat.min_le_left _ _).trans (Nat.le_succ _)
      · have hf : isBipartitionBool x = false := Bool.eq_false_iff.mpr h1
        simp [hf, badDefNo])
    fun x => (hallSetToBadDefense_mem_iff x).symm

/-- **Lemma 2 (`BadDefense` `NP`-completeness)** (`defensive_domination.tex:225`):
`BadDefense` is `NP`-complete. -/
theorem badDefense_npComplete : NPComplete encDefenseCheck badDefense :=
  ⟨badDefense_mem_NP, hallSet_npComplete.2.trans polyTimeReducible_hallSet_badDefense⟩

/-- **Lemma 2 (`BadDefense` `W[1]`-hardness)** (`defensive_domination.tex:225–245`):
`BadDefense` is `W[1]`-hard parameterized by the attack size `k`, proved under standard Lean axioms
via `Clique ≤_FPT HallSet ≤_FPT BadDefense`. -/
theorem badDefense_wHard : WHard 1 encDefenseCheck (·.attackSize) badDefense :=
  hallSet_wHard.trans fptReducible_hallSet_badDefense

/-- **Lemma 2 (`GoodDefense` `coNP`-completeness)** (`defensive_domination.tex:225–227`):
`GoodDefense` is `coNP`-complete. -/
theorem goodDefense_coNPComplete : coNPComplete encDefenseCheck goodDefense := by
  have hwf := computableInPolyTime_isDefenseWFBool
  have hmem_red : PolyTimeReducible encDefenseCheck encDefenseCheck goodDefense badDefenseᶜ :=
    ⟨fun x => if isDefenseWFBool x then x else badDefYes, by fun_prop, fun x => by
      by_cases h : isDefenseWFBool x = true
      · simp only [h, ↓reduceIte, Set.mem_compl_iff]
        exact mem_goodDefense_iff_not_mem_badDefense ((isDefenseWFBool_eq_true_iff x).mp h)
      · have hf : isDefenseWFBool x = false := Bool.eq_false_iff.mpr h
        have hnwf : ¬ x.IsWellFormed := fun hw => h ((isDefenseWFBool_eq_true_iff x).mpr hw)
        simp only [hf, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, badDefYes_mem,
          not_true_eq_false, mem_goodDefense_iff, hnwf, false_and]⟩
  have hhard_red : PolyTimeReducible encDefenseCheck encDefenseCheck badDefenseᶜ goodDefense :=
    ⟨fun x => if isDefenseWFBool x then x else badDefNo, by fun_prop, fun x => by
      by_cases h : isDefenseWFBool x = true
      · simp only [h, ↓reduceIte, Set.mem_compl_iff]
        exact (mem_goodDefense_iff_not_mem_badDefense ((isDefenseWFBool_eq_true_iff x).mp h)).symm
      · have hf : isDefenseWFBool x = false := Bool.eq_false_iff.mpr h
        have hnwf : ¬ x.IsWellFormed := fun hw => h ((isDefenseWFBool_eq_true_iff x).mpr hw)
        have hnbad : x ∉ badDefense := fun hb => hnwf hb.1
        simp only [hf, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, hnbad, not_false_eq_true,
          badDefNo_mem_goodDefense]⟩
  exact ⟨hmem_red.mem_coNP (mem_coNP.mpr (by simpa only [compl_compl] using badDefense_mem_NP)),
    (badDefense_npComplete.2.compl fun _ _ h => mem_coNP.mp h).trans hhard_red⟩

/-- Non-degenerate joint witness on the `4`-vertex star `K_{1, 3}` with `k = 2`: placing one
defender at the center `0` and one at leaf `1` forms a positive instance of `BadDefense` (attacking
leaves `{2, 3}` meets only defender `0`), while adding leaf `2` forms a positive instance of
`GoodDefense`. -/
theorem badDefense_and_goodDefense_star_witness :
    let G : Graph := ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩
    (⟨G, [0, 1], 2⟩ : DefenseCheckInstance) ∈ badDefense ∧
      (⟨G, [0, 1, 2], 2⟩ : DefenseCheckInstance) ∈ goodDefense := by
  intro G
  constructor
  · have hwf : (⟨G, [0, 1], 2⟩ : DefenseCheckInstance).IsWellFormed := ⟨by decide, by decide⟩
    have hAsub : ∀ a ∈ ([2, 3] : List ℕ), a ∈ G.vertices := by decide
    refine ⟨hwf, ([2, 3] : List ℕ).toFinset.subtype (· ∈ G.vertices), ?_, ?_⟩
    · rw [card_subtype_toFinset_eq_length (by decide) hAsub]; decide
    · rw [card_subtype_toFinset_eq_length (by decide) hAsub]
      change setCount (([0, 1] : List ℕ).toFinset.subtype (· ∈ G.vertices)) _ < 2
      rw [setCount_closedNbr_eq_filter_length (by decide) (by decide) hAsub]
      decide
  · have hwf : (⟨G, [0, 1, 2], 2⟩ : DefenseCheckInstance).IsWellFormed := ⟨by decide, by decide⟩
    refine ⟨hwf, (isDefensiveDominatingSet_iff_hall _ 2 _).mpr fun A hA => ?_⟩
    rcases A.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact Nat.zero_le _
    · have h0 : (⟨0, by decide⟩ : {v // v ∈ G.vertices}) ∈ closedNbrFinset G.induced A := by
        refine mem_closedNbrFinset.mpr ⟨v, hv, ?_⟩
        rcases v with ⟨v, hvm⟩
        have hvc : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [G] using hvm
        rcases hvc with rfl | rfl | rfl | rfl
        · exact .inl rfl
        all_goals exact .inr (by rw [Graph.induced_adj]; simp [G, Graph.toSimpleGraph_adj])
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.sub_le_sub_right hA 1) with hle1 | heq2
      · rw [setCount_eq_card_inter]
        exact (by omega : A.card ≤ 1).trans (Finset.one_le_card.mpr ⟨⟨0, by decide⟩,
          Finset.mem_inter.mpr ⟨by decide, h0⟩⟩)
      · obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp (by omega : A.card = 2)
        have h01 : G.induced.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
          rw [Graph.induced_adj]; simp [G, Graph.toSimpleGraph_adj]
        have h1in : 1 ∈ ([1, 2] : List ℕ) := by decide
        have h2in : 2 ∈ ([1, 2] : List ℕ) := by decide
        have hex : ∃ d : {v // v ∈ G.vertices}, d.1 ∈ ([1, 2] : List ℕ) ∧
            d ∈ closedNbrFinset G.induced {u, w} := by
          rcases u with ⟨u, hum⟩; rcases w with ⟨w, hwm⟩
          have hne : u ≠ w := fun e => huw (Subtype.ext e)
          have hub : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simpa [G] using hum
          have hwb : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by simpa [G] using hwm
          by_cases h0u : u = 0
          · subst h0u; exact ⟨⟨1, by decide⟩, h1in, mem_closedNbrFinset.mpr ⟨_, by simp, .inr h01⟩⟩
          · by_cases h0w : w = 0
            · subst h0w; exact ⟨⟨1, by decide⟩, h1in, mem_closedNbrFinset.mpr ⟨_, by simp,
              .inr h01⟩⟩
            · rcases (by omega : u = 1 ∨ u = 2 ∨ w = 1 ∨ w = 2) with rfl | rfl | rfl | rfl
              · exact ⟨⟨1, hum⟩, h1in, mem_closedNbrFinset.mpr ⟨⟨1, hum⟩, by simp, .inl rfl⟩⟩
              · exact ⟨⟨2, hum⟩, h2in, mem_closedNbrFinset.mpr ⟨⟨2, hum⟩, by simp, .inl rfl⟩⟩
              · exact ⟨⟨1, hwm⟩, h1in, mem_closedNbrFinset.mpr ⟨⟨1, hwm⟩, by simp, .inl rfl⟩⟩
              · exact ⟨⟨2, hwm⟩, h2in, mem_closedNbrFinset.mpr ⟨⟨2, hwm⟩, by simp, .inl rfl⟩⟩
        obtain ⟨d, hd12, hdN⟩ := hex
        have hdne : (⟨0, by decide⟩ : {v // v ∈ G.vertices}) ≠ d := fun e => by
          have he0 : 0 = d.1 := congrArg Subtype.val e
          have h12 : d.1 = 1 ∨ d.1 = 2 := by simpa using hd12
          omega
        have hdD : d ∈ (⟨G, [0, 1, 2], 2⟩ : DefenseCheckInstance).defenseFinset :=
          Finset.mem_subtype.mpr (List.mem_toFinset.mpr (List.mem_cons_of_mem 0 hd12))
        rw [setCount_eq_card_inter]
        refine (Finset.card_pair huw).trans_le ((Finset.card_pair hdne).symm.trans_le
          (Finset.card_le_card fun z hz => ?_))
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨by decide, h0⟩
        · obtain rfl := Finset.mem_singleton.mp hz'
          exact Finset.mem_inter.mpr ⟨hdD, hdN⟩

end Papers.arxiv_2504_14390
