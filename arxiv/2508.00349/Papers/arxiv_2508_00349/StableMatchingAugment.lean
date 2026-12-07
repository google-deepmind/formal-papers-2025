module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuga Kanaya, Kenjiro Takazawa, "On the
   Equivalence of the Graph-Structural and Optimization-Based Characterizations of Popular
   Matchings", arXiv:2508.00349 (v1), https://arxiv.org/abs/2508.00349. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00349.StableMatchingDual

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric-Difference Augmentations and Popularity in Incomplete-List Stable Matching

Formalizes the popularity-to-optimization equivalence and the direct combinatorial derivation of
the graph-structural characterization from maximum-weight optimality for the Stable Matching
problem with Incomplete lists (SMI) in Yuga Kanaya and Kenjiro Takazawa, *On the Equivalence of
the Graph-Structural and Optimization-Based Characterizations of Popular Matchings*
(`arXiv:2508.00349v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_00349.StableMatchingIncomplete.weightZ_of_adj`,
  `Papers.arxiv_2508_00349.StableMatchingIncomplete.weight_of_adj`,
  `Papers.arxiv_2508_00349.StableMatchingIncomplete.weightZ_of_reducedGraph_not_adj`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.symmDiffWalk`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete` augmenting-path lemmas:
  `exists_matching_gt_of_alternatingCycle_plusPlus`,
  `exists_matching_gt_of_alternatingPath_unmatched_plusPlus`,
  `exists_matching_gt_of_alternatingPath_two_plusPlus`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.optChar_imp_graphChar`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.graphChar_iff_optChar`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.voteDiff_anticomm`,
  `matchingEdgeWeight_eq_two_mul_ncard_sub_voteDiff`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.thm_opt_smi`,
  `Papers.arxiv_2508_00349.StableMatchingIncomplete.thm_graph_smi`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.smiWitness`,
  `Papers.arxiv_2508_00349.StableMatchingIncomplete.smiWitnessPopular`,
  `Papers.arxiv_2508_00349.StableMatchingIncomplete.smiWitnessUnpopular`

## Source correspondence

- `\label{THMgraphSMI}` (`main.tex:681–693`): `thm_graph_smi`
- `\label{THMoptSMI}` (`main.tex:727–732`): `matchingEdgeWeight_eq_two_mul_ncard_sub_voteDiff`,
  `thm_opt_smi`
- `\label{SECSMI}` (`main.tex:1495–1501`) and Subsection 5.2 (`main.tex:1765–1898`):
  `exists_matching_gt_of_alternatingCycle_plusPlus`,
  `exists_matching_gt_of_alternatingPath_unmatched_plusPlus`,
  `exists_matching_gt_of_alternatingPath_two_plusPlus`, `optChar_imp_graphChar`,
  `graphChar_iff_optChar`

## Formalization Notes

None.
-/

public section

open SimpleGraph Optimization

namespace Papers.arxiv_2508_00349
namespace StableMatchingIncomplete

/-! ### 1. Exact Edge-Weight Formulas on `M` and `G_M^+ \ M` -/

section EdgeWeights
variable {U V : Type*} (I : StableMatchingIncomplete U V)

/-- Every edge belonging to `M` has integer weight `w_M(e) = 2`. -/
theorem weightZ_of_adj {M : I.G.Subgraph} {e : BipartiteEdge I.G}
    (hm : M.Adj (.inl e.1.1) (.inr e.1.2)) : I.weightZ M e = 2 := by
  rw [I.weightZ_eq_add, I.phiLabel_of_adj hm, I.psiLabel_of_adj hm]; norm_num

/-- Every edge belonging to `M` has real weight `w_M(e) = 2`. -/
theorem weight_of_adj {M : I.G.Subgraph} {e : BipartiteEdge I.G}
    (hm : M.Adj (.inl e.1.1) (.inr e.1.2)) : I.weight M e = 2 := by
  rw [I.weight_eq_coe_weightZ, I.weightZ_of_adj hm]; norm_num

/-- Exact integer edge-weight decomposition on `E(G_M^+) \ M`: every non-`M` edge of `G_M^+`
has weight equal to the number of `M`-matched endpoints plus `2` if it is a `(+, +)` edge. -/
theorem weightZ_of_reducedGraph_not_adj {M : I.G.Subgraph} (hM : M.IsMatching)
    {e : BipartiteEdge I.G} [Decidable (Sum.inl e.1.1 ∈ M.verts)]
    [Decidable (Sum.inr e.1.2 ∈ M.verts)] [Decidable (I.IsPlusPlusEdge M e)]
    (hr : (I.reducedGraph M).Adj (.inl e.1.1) (.inr e.1.2))
    (hnm : ¬ M.Adj (.inl e.1.1) (.inr e.1.2)) :
    I.weightZ M e = (if Sum.inl e.1.1 ∈ M.verts then 1 else 0) +
      (if Sum.inr e.1.2 ∈ M.verts then 1 else 0) + (if I.IsPlusPlusEdge M e then 2 else 0) := by
  classical
  have ⟨hα, hφ⟩ : (I.alphaLabel M e = .pos ∨ I.alphaLabel M e = .neg) ∧
      I.phiLabel M e = (if Sum.inl e.1.1 ∈ M.verts then 1 else 0) +
        (if I.alphaLabel M e = .pos then 1 else -1) := by
    by_cases hu : Sum.inl e.1.1 ∈ M.verts
    · obtain ⟨w, hw, _⟩ := hM hu
      rcases I.prefers_total (.inl e.1.1) e.2 (M.adj_sub hw) (fun h ↦ hnm (h ▸ hw)) with hp | hp
      · simp [hu, I.alphaLabel_of_matched_prefers hM hw hp, I.phiLabel_of_matched_prefers hM hw hp]
      · simp [hu, I.alphaLabel_of_matched_prefers_partner hM hw hp,
          I.phiLabel_of_matched_prefers_partner hM hw hp]
    · simp [hu, I.alphaLabel_of_unmatched hM hu, I.phiLabel_of_unmatched hM hu]
  have ⟨hβ, hψ⟩ : (I.betaLabel M e = .pos ∨ I.betaLabel M e = .neg) ∧
      I.psiLabel M e = (if Sum.inr e.1.2 ∈ M.verts then 1 else 0) +
        (if I.betaLabel M e = .pos then 1 else -1) := by
    by_cases hv : Sum.inr e.1.2 ∈ M.verts
    · obtain ⟨w, hw, _⟩ := hM hv
      rcases I.prefers_total (.inr e.1.2) e.2.symm (M.adj_sub hw)
          (fun h ↦ hnm (h ▸ hw.symm)) with hp | hp
      · simp [hv, I.betaLabel_of_matched_prefers hM hw hp, I.psiLabel_of_matched_prefers hM hw hp]
      · simp [hv, I.betaLabel_of_matched_prefers_partner hM hw hp,
          I.psiLabel_of_matched_prefers_partner hM hw hp]
    · simp [hv, I.betaLabel_of_unmatched hM hv, I.psiLabel_of_unmatched hM hv]
  rw [I.weightZ_eq_add, hφ, hψ]
  simp only [I.isPlusPlusEdge_iff]
  rcases hα with hαp | hαn <;> rcases hβ with hβp | hβn
  · simp [hαp, hβp]; omega
  · simp [hαp, hβn]; omega
  · simp [hαn, hβp]; omega
  · exact absurd ⟨hαn, hβn⟩ (I.reducedGraph_adj_inl_inr_iff.mp hr).2

private lemma toSym2_injective :
    Function.Injective (fun e : BipartiteEdge I.G ↦ s((.inl e.1.1 : U ⊕ V), .inr e.1.2)) := by
  intro e₁ e₂ heq; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
  · cases h1

private lemma isPlusPlusSym2_toSym2_iff {M : I.G.Subgraph} (e : BipartiteEdge I.G) :
    I.IsPlusPlusSym2 M s(.inl e.1.1, .inr e.1.2) ↔ I.IsPlusPlusEdge M e := by
  rw [I.isPlusPlusSym2_iff]
  exact ⟨fun ⟨_, heq, hpp⟩ ↦ by rwa [I.toSym2_injective heq], fun hpp ↦ ⟨e, rfl, hpp⟩⟩

private lemma not_isPlusPlusSym2_of_adj {M : I.G.Subgraph} {x y : U ⊕ V} (hm : M.Adj x y) :
    ¬ I.IsPlusPlusSym2 M s(x, y) := by
  rw [I.isPlusPlusSym2_iff]; rintro ⟨e, heq, hpp⟩
  have hm' : M.Adj (.inl e.1.1) (.inr e.1.2) := M.mem_edgeSet.mp (heq ▸ M.mem_edgeSet.mpr hm)
  rw [I.isPlusPlusEdge_iff, I.alphaLabel_of_adj (e := e) hm'] at hpp; cases hpp.1

end EdgeWeights

/-! ### 2. Symmetric-Difference Augmentations Along Alternating Cycles and Paths -/

section SymmetricDifference
variable {U V : Type*} (I : StableMatchingIncomplete U V)

/-- Symmetric-difference subgraph `M Δ w` obtained by toggling the edges of `M` along a walk `w`
in `I.reducedGraph M`. -/
def symmDiffWalk (M : I.G.Subgraph) {x y : U ⊕ V} (w : (I.reducedGraph M).Walk x y) :
    I.G.Subgraph where
  verts := {z | ∃ z', (s(z, z') ∈ M.edgeSet ∧ s(z, z') ∉ w.edgeSet) ∨
    (s(z, z') ∈ w.edgeSet ∧ s(z, z') ∉ M.edgeSet)}
  Adj z z' := (s(z, z') ∈ M.edgeSet ∧ s(z, z') ∉ w.edgeSet) ∨
    (s(z, z') ∈ w.edgeSet ∧ s(z, z') ∉ M.edgeSet)
  adj_sub h := h.elim (fun h ↦ M.adj_sub h.1) (fun h ↦ I.reducedGraph_le M (w.adj_of_mem_edges h.1))
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩

@[simp] lemma symmDiffWalk_adj_iff (M : I.G.Subgraph) {x y z z' : U ⊕ V}
    (w : (I.reducedGraph M).Walk x y) :
    (I.symmDiffWalk M w).Adj z z' ↔ (s(z, z') ∈ M.edgeSet ∧ s(z, z') ∉ w.edgeSet) ∨
      (s(z, z') ∈ w.edgeSet ∧ s(z, z') ∉ M.edgeSet) := by rw [symmDiffWalk]

private noncomputable def vertInd (M : I.G.Subgraph) (z : U ⊕ V) : ℤ :=
  let _ := Classical.propDecidable
  if z ∈ M.verts then 1 else 0
private lemma neg_one_le_sign_mul_vertInd (M : I.G.Subgraph) (P : Prop) [Decidable P]
    (z : U ⊕ V) : -1 ≤ (if P then (-1 : ℤ) else 1) * I.vertInd M z := by
  classical dsimp [vertInd]; split_ifs <;> omega
private noncomputable def plusPlusWt (M : I.G.Subgraph) (s : Sym2 (U ⊕ V)) : ℤ :=
  let _ := Classical.propDecidable
  if I.IsPlusPlusSym2 M s then 2 else 0
private lemma plusPlusWt_of_pos {M : I.G.Subgraph} {s : Sym2 (U ⊕ V)}
    (h : I.IsPlusPlusSym2 M s) : I.plusPlusWt M s = 2 := by
  classical dsimp only [plusPlusWt]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma plusPlusWt_nonneg (M : I.G.Subgraph) (s : Sym2 (U ⊕ V)) :
    0 ≤ I.plusPlusWt M s := by classical dsimp [plusPlusWt]; split_ifs <;> omega

private lemma step_mem_edgeSet {V' : Type*} {H : SimpleGraph V'} {u v : V'} (w : H.Walk u v)
    {i : ℕ} (hi : i < w.length) : s(w.getVert i, w.getVert (i + 1)) ∈ w.edgeSet := by
  rw [Walk.mem_edgeSet, Walk.mk_mem_edges_iff_exists]; exact ⟨i, hi, rfl⟩
private lemma mem_edgeSet_iff_exists_step {V' : Type*} {H : SimpleGraph V'} {u v : V'}
    (w : H.Walk u v) (e : Sym2 V') :
    e ∈ w.edgeSet ↔ ∃ i, ∃ _ : i < w.length, s(w.getVert i, w.getVert (i + 1)) = e := by
  induction e using Sym2.ind with | _ a b =>
  rw [Walk.mem_edgeSet, Walk.mk_mem_edges_iff_exists]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h⟩⟩
private lemma two_le_sum_plusPlusWt {M : I.G.Subgraph} {x y : U ⊕ V}
    {w : (I.reducedGraph M).Walk x y} {s₀ : Sym2 (U ⊕ V)} (hs₀ : s₀ ∈ w.edgeSet)
    (hpp : I.IsPlusPlusSym2 M s₀) :
    (2 : ℤ) ≤ ∑ i : Fin w.length, I.plusPlusWt M s(w.getVert i.1, w.getVert (i.1 + 1)) := by
  obtain ⟨i₀, hi₀, rfl⟩ := (mem_edgeSet_iff_exists_step w s₀).mp hs₀
  exact (I.plusPlusWt_of_pos hpp).symm.trans_le (Finset.single_le_sum
    (fun _ _ ↦ I.plusPlusWt_nonneg M _) (Finset.mem_univ (⟨i₀, hi₀⟩ : Fin w.length)))
private lemma isPath_inj {V' : Type*} {H : SimpleGraph V'} {u v : V'} {p : H.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (h : p.getVert i = p.getVert j) : i = j := hp.getVert_injOn (by simp [hi]) (by simp [hj]) h
private lemma isPath_edge_incident_cases {V' : Type*} {H : SimpleGraph V'} {u v x y : V'}
    {p : H.Walk u v} (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) (hx : p.getVert i = x)
    (he : s(x, y) ∈ p.edgeSet) :
    (0 < i ∧ y = p.getVert (i - 1)) ∨ (i < p.length ∧ y = p.getVert (i + 1)) := by
  rw [Walk.mem_edgeSet, Walk.mk_mem_edges_iff_exists] at he
  obtain ⟨j, hj, heq⟩ := he; rw [← hx, Sym2.eq_iff] at heq
  rcases heq with ⟨hji, hjy⟩ | ⟨hjy, hji⟩
  · obtain rfl := isPath_inj hp hj.le hi hji; exact Or.inr ⟨hj, hjy.symm⟩
  · obtain rfl := isPath_inj hp (by omega) hi hji; exact Or.inl ⟨Nat.succ_pos j, hjy.symm⟩

private def edgeOfReducedAdj {M : I.G.Subgraph} :
    ∀ {a b : U ⊕ V}, (I.reducedGraph M).Adj a b → BipartiteEdge I.G
  | .inl u, .inr v, hab => ⟨(u, v), I.reducedGraph_le M hab⟩
  | .inr v, .inl u, hab => ⟨(u, v), (I.reducedGraph_le M hab).symm⟩
  | .inl u, .inl u', hab => absurd hab (I.reducedGraph_not_adj_inl_inl M u u')
  | .inr v, .inr v', hab => absurd hab (I.reducedGraph_not_adj_inr_inr M v v')
private lemma edgeOfReducedAdj_props {M : I.G.Subgraph} {a b : U ⊕ V}
    (hab : (I.reducedGraph M).Adj a b) :
    s((.inl (I.edgeOfReducedAdj hab).1.1 : U ⊕ V), .inr (I.edgeOfReducedAdj hab).1.2) = s(a, b) ∧
    (M.Adj (.inl (I.edgeOfReducedAdj hab).1.1) (.inr (I.edgeOfReducedAdj hab).1.2) ↔
      M.Adj a b) := by
  rcases a with u | v <;> rcases b with u' | v'
  · exact absurd hab (I.reducedGraph_not_adj_inl_inl M u u')
  · exact ⟨rfl, Iff.rfl⟩
  · exact ⟨Sym2.eq_swap, M.adj_comm _ _⟩
  · exact absurd hab (I.reducedGraph_not_adj_inr_inr M v v')
private lemma edgeOfReducedAdj_delta {M : I.G.Subgraph} [DecidableRel M.Adj] (hM : M.IsMatching)
    {a b : U ⊕ V} (hab : (I.reducedGraph M).Adj a b) :
    (if M.Adj a b then -I.weightZ M (I.edgeOfReducedAdj hab)
      else I.weightZ M (I.edgeOfReducedAdj hab)) =
      (if M.Adj a b then (-1 : ℤ) else 1) * (I.vertInd M a + I.vertInd M b) +
      I.plusPlusWt M s(a, b) := by
  suffices hlr : ∀ (u : U) (v : V) (h : (I.reducedGraph M).Adj (.inl u) (.inr v)),
      (if M.Adj (.inl u) (.inr v) then -I.weightZ M (I.edgeOfReducedAdj h)
        else I.weightZ M (I.edgeOfReducedAdj h)) =
        (if M.Adj (.inl u) (.inr v) then (-1 : ℤ) else 1) *
          (I.vertInd M (.inl u) + I.vertInd M (.inr v)) + I.plusPlusWt M s(.inl u, .inr v) by
    rcases a with u | v <;> rcases b with u' | v'
    · exact absurd hab (I.reducedGraph_not_adj_inl_inl M u u')
    · exact hlr u v' hab
    · simpa [edgeOfReducedAdj, M.adj_comm, Sym2.eq_swap, add_comm] using hlr u' v hab.symm
    · exact absurd hab (I.reducedGraph_not_adj_inr_inr M v v')
  intro u v h
  classical
  dsimp only [edgeOfReducedAdj, vertInd, plusPlusWt]
  by_cases hm : M.Adj (.inl u) (.inr v)
  · simp only [hm, ↓reduceIte, I.weightZ_of_adj (e := ⟨(u, v), _⟩) hm, M.edge_vert hm,
      M.edge_vert hm.symm, I.not_isPlusPlusSym2_of_adj hm]; norm_num
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hm, ite_eq_right_iff.mpr fun hc ↦ absurd hc hm,
      I.weightZ_of_reducedGraph_not_adj hM h hm, ← I.isPlusPlusSym2_toSym2_iff]; ring

private lemma matchingEdgeWeight_symmDiffWalk_sub [Fintype U] [Fintype V] {M : I.G.Subgraph}
    [DecidableRel M.Adj] (hM : M.IsMatching) {x y : U ⊕ V} {w : (I.reducedGraph M).Walk x y}
    (hw : w.IsTrail) :
    matchingEdgeWeight I.G (I.weight M) (I.symmDiffWalk M w) -
      matchingEdgeWeight I.G (I.weight M) M =
      Int.cast (∑ i : Fin w.length,
        ((if M.Adj (w.getVert i.1) (w.getVert (i.1 + 1)) then (-1 : ℤ) else 1) *
          (I.vertInd M (w.getVert i.1) + I.vertInd M (w.getVert (i.1 + 1))) +
          I.plusPlusWt M s(w.getVert i.1, w.getVert (i.1 + 1)))) := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge I.G)
  rw [matchingEdgeWeight_def, matchingEdgeWeight_def, matchingWeight_eq_sum,
    matchingWeight_eq_sum, ← Finset.sum_sub_distrib]
  let p : BipartiteEdge I.G → Prop := fun e ↦ s(.inl e.1.1, .inr e.1.2) ∈ w.edgeSet
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p, Finset.sum_eq_zero (s :=
    Finset.univ.filter (fun e ↦ ¬ p e)) fun e he ↦ by
      have hnot : s(.inl e.1.1, .inr e.1.2) ∉ w.edgeSet := (Finset.mem_filter.mp he).2
      have hadj : (I.symmDiffWalk M w).Adj (.inl e.1.1) (.inr e.1.2) ↔
          M.Adj (.inl e.1.1) (.inr e.1.2) := by
        simp [symmDiffWalk_adj_iff, Subgraph.mem_edgeSet, hnot]
      by_cases hm : M.Adj (.inl e.1.1) (.inr e.1.2)
      · rw [matchingIndicator_eq_one_iff.mpr (hadj.mpr hm), matchingIndicator_eq_one_iff.mpr hm,
          sub_self]
      · rw [matchingIndicator_eq_zero_iff.mpr (mt hadj.mp hm), matchingIndicator_eq_zero_iff.mpr hm,
          sub_self], add_zero]
  let stepE : Fin w.length → BipartiteEdge I.G := fun i ↦
    I.edgeOfReducedAdj (w.adj_getVert_succ i.2)
  have hsym (i : Fin w.length) : s((.inl (stepE i).1.1 : U ⊕ V), .inr (stepE i).1.2) =
      s(w.getVert i.1, w.getVert (i.1 + 1)) := (I.edgeOfReducedAdj_props _).1
  rw [(Finset.sum_bij (s := Finset.univ) (t := Finset.univ.filter p) (fun i _ ↦ stepE i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only [p]; rw [hsym i]; exact step_mem_edgeSet w i.2⟩)
    (fun i _ j _ hij ↦ by
      have hlen := Walk.length_edges w
      have hget : w.edges[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm) =
          w.edges[j.1]'(Nat.lt_of_lt_of_eq j.2 hlen.symm) := by
        rw [Walk.getElem_edges, Walk.getElem_edges, ← hsym i, ← hsym j, hij]
      exact Fin.ext (by simpa using congrArg Fin.val (List.nodup_iff_injective_getElem.mp
        hw.edges_nodup (a₁ := ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen.symm⟩)
        (a₂ := ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen.symm⟩) hget)))
    (fun e he ↦ by
      obtain ⟨i, hi, heq⟩ := (mem_edgeSet_iff_exists_step w _).mp (Finset.mem_filter.mp he).2
      exact ⟨⟨i, hi⟩, Finset.mem_univ _,
        I.toSym2_injective (by dsimp only; rw [hsym ⟨i, hi⟩, heq])⟩)
    fun _ _ ↦ rfl).symm, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem_w : s((.inl (stepE i).1.1 : U ⊕ V), .inr (stepE i).1.2) ∈ w.edgeSet :=
    hsym i ▸ step_mem_edgeSet w i.2
  have hm_iff := (I.edgeOfReducedAdj_props (w.adj_getVert_succ i.2)).2
  rw [← I.edgeOfReducedAdj_delta hM (w.adj_getVert_succ i.2), I.weight_eq_coe_weightZ]
  by_cases hm : M.Adj (w.getVert i.1) (w.getVert (i.1 + 1))
  · have hm' := hm_iff.mpr hm
    have hnsd : ¬ (I.symmDiffWalk M w).Adj (.inl (stepE i).1.1) (.inr (stepE i).1.2) := by
      rw [symmDiffWalk_adj_iff]; rintro (⟨_, hnw⟩ | ⟨_, hnm⟩) <;> [exact hnw hmem_w; exact hnm hm']
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, matchingIndicator_eq_zero_iff.mpr hnsd,
      matchingIndicator_eq_one_iff.mpr hm']; dsimp only [stepE]; push_cast; ring
  · have hnm' := mt hm_iff.mp hm
    have hsd := (symmDiffWalk_adj_iff I M w).mpr (Or.inr ⟨hmem_w, hnm'⟩)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, matchingIndicator_eq_one_iff.mpr hsd,
      matchingIndicator_eq_zero_iff.mpr hnm']; dsimp only [stepE]; ring

private lemma alternating_sum_telescope (s a : ℕ → ℤ) :
    ∀ {n : ℕ}, 1 ≤ n → (∀ i, i + 1 < n → s (i + 1) = -s i) →
      ∑ i ∈ Finset.range n, s i * (a i + a (i + 1)) = s 0 * a 0 + s (n - 1) * a n
  | 0, hn, _ => by omega
  | k + 1, _, hs => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Finset.sum_range_one]; ring
    · rw [Finset.sum_range_succ, alternating_sum_telescope s a hk fun i hi ↦ hs i (by omega),
        Nat.add_sub_cancel k 1, show s k = -s (k - 1) by
          simpa [Nat.sub_add_cancel hk] using hs (k - 1) (by omega)]; ring
private lemma matchingEdgeWeight_symmDiffWalk_alt [Fintype U] [Fintype V] {M : I.G.Subgraph}
    [DecidableRel M.Adj] (hM : M.IsMatching) {x y : U ⊕ V} {w : (I.reducedGraph M).Walk x y}
    (hw : w.IsTrail) (halt : (I.liftMatching M).IsAlternatingWalk w) (hlen : 1 ≤ w.length) :
    matchingEdgeWeight I.G (I.weight M) (I.symmDiffWalk M w) -
      matchingEdgeWeight I.G (I.weight M) M =
      Int.cast ((if M.Adj x (w.getVert 1) then (-1 : ℤ) else 1) * I.vertInd M x +
        (if M.Adj (w.getVert (w.length - 1)) y then (-1 : ℤ) else 1) * I.vertInd M y +
        ∑ i : Fin w.length, I.plusPlusWt M s(w.getVert i.1, w.getVert (i.1 + 1))) := by
  classical
  rw [I.matchingEdgeWeight_symmDiffWalk_sub hM hw]; refine congrArg Int.cast ?_
  rw [Finset.sum_add_distrib]
  let s : ℕ → ℤ := fun i ↦ if M.Adj (w.getVert i) (w.getVert (i + 1)) then -1 else 1
  let a : ℕ → ℤ := fun i ↦ I.vertInd M (w.getVert i)
  have hsum : (∑ i : Fin w.length, s i.1 * (a i.1 + a (i.1 + 1))) =
      s 0 * a 0 + s (w.length - 1) * a w.length := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ s i * (a i + a (i + 1))) w.length]
    refine alternating_sum_telescope s a hlen fun i hi ↦ ?_
    have hstep := (Subgraph.isAlternatingWalk_iff.mp halt) i hi
    simp only [I.liftMatching_adj_iff] at hstep; dsimp only [s]
    by_cases hm : M.Adj (w.getVert i) (w.getVert (i + 1))
    · simp [hm, hstep.mp hm]
    · simp [hm, not_not.mp (mt hstep.mpr hm)]
  change (∑ i : Fin w.length, s i.1 * (a i.1 + a (i.1 + 1))) + _ = _
  rw [hsum]; dsimp only [s, a]
  rw [Walk.getVert_zero, Nat.zero_add, Nat.sub_add_cancel hlen, Walk.getVert_length]

private lemma symmDiffWalk_isMatching_of_local {M : I.G.Subgraph} (hM : M.IsMatching)
    {x y : U ⊕ V} {w : (I.reducedGraph M).Walk x y} (hsupp : ∀ z ∈ w.support, ∀ z₁ z₂,
      (I.symmDiffWalk M w).Adj z z₁ → (I.symmDiffWalk M w).Adj z z₂ → z₁ = z₂) :
    (I.symmDiffWalk M w).IsMatching := by
  intro z ⟨z₀, hz₀⟩; refine ⟨z₀, hz₀, fun z' hz' ↦ ?_⟩
  by_cases hzw : z ∈ w.support
  · exact hsupp z hzw z' z₀ hz' hz₀
  · have hnot (u) : s(z, u) ∉ w.edgeSet := fun hu ↦
      hzw (w.mem_support_of_mem_edges hu (Sym2.mem_mk_left z u))
    dsimp only at hz'; rw [symmDiffWalk_adj_iff] at hz'
    exact hM.eq_of_adj_left (hz'.elim And.left fun h ↦ absurd h.1 (hnot z'))
      (hz₀.elim And.left fun h ↦ absurd h.1 (hnot z₀))
private lemma symmDiffWalk_isMatching_of_alternatingCycle {M : I.G.Subgraph} (hM : M.IsMatching)
    {x : U ⊕ V} {c : (I.reducedGraph M).Walk x x} (hc : IsAlternatingCycle (I.liftMatching M) c) :
    (I.symmDiffWalk M c).IsMatching := by
  obtain ⟨hcyc, halt, hbase⟩ := isAlternatingCycle_iff.mp hc
  cases c with
  | nil => exact absurd rfl hcyc.ne_nil
  | @cons _ u _ hadj q =>
    have hq : q.IsPath := Walk.IsPath.mk' hcyc.support_nodup
    have hlen_q : 2 ≤ q.length := by simpa using hcyc.three_le_length
    refine I.symmDiffWalk_isMatching_of_local hM fun z hz z₁ z₂ hz₁ hz₂ ↦ ?_
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp
      ((List.mem_cons.mp hz).elim (fun hzx ↦ hzx ▸ q.end_mem_support) id)
    let a₀ : U ⊕ V := if i = 0 then x else q.getVert (i - 1)
    let b₀ : U ⊕ V := if i = q.length then u else q.getVert (i + 1)
    have ha₀_mem : s(q.getVert i, a₀) ∈ (Walk.cons hadj q).edgeSet := by
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
      · simp [a₀, Sym2.eq_swap]
      · rw [Walk.edgeSet_cons]; exact Set.mem_insert_of_mem _ (by
          simpa [a₀, hipos.ne', Nat.sub_add_cancel hipos, Sym2.eq_swap] using
            step_mem_edgeSet q (i := i - 1) (by omega))
    have hb₀_mem : s(q.getVert i, b₀) ∈ (Walk.cons hadj q).edgeSet := by
      rcases lt_or_eq_of_le hi with hilt | rfl
      · rw [Walk.edgeSet_cons]; exact Set.mem_insert_of_mem _ (by
          simpa [b₀, hilt.ne] using step_mem_edgeSet q hilt)
      · simp [b₀]
    have hinc (y) (hy : s(q.getVert i, y) ∈ (Walk.cons hadj q).edgeSet) : y = a₀ ∨ y = b₀ := by
      rw [Walk.edgeSet_cons, Set.mem_insert_iff] at hy; rcases hy with heq | hyq
      · rcases Sym2.eq_iff.mp heq with ⟨hx, rfl⟩ | ⟨hu, rfl⟩
        · exact Or.inr (by
            simp [b₀, isPath_inj hq hi le_rfl (hx.trans (Walk.getVert_length q).symm)])
        · exact Or.inl (by
            simp [a₀, isPath_inj hq hi (Nat.zero_le _) (hu.trans (Walk.getVert_zero q).symm)])
      · rcases isPath_edge_incident_cases hq hi rfl hyq with ⟨hipos, rfl⟩ | ⟨hilt, rfl⟩
        · exact Or.inl (by simp [a₀, hipos.ne'])
        · exact Or.inr (by simp [b₀, hilt.ne])
    have halt_i : M.Adj a₀ (q.getVert i) ↔ ¬ M.Adj (q.getVert i) b₀ := by
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
      · simpa [a₀, b₀, show 0 ≠ q.length by omega, I.liftMatching_adj_iff] using
          (Subgraph.isAlternatingWalk_iff.mp halt) 0 (by rw [Walk.length_cons]; omega)
      · rcases lt_or_eq_of_le hi with hilt | rfl
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
          simpa [a₀, b₀, hilt.ne, I.liftMatching_adj_iff] using
            (Subgraph.isAlternatingWalk_iff.mp halt) (k + 1) (by rw [Walk.length_cons]; omega)
        · have hgv : (Walk.cons hadj q).getVert q.length = q.getVert (q.length - 1) := by
            cases hql : q.length with | zero => omega | succ k => simp [Walk.getVert_cons_succ]
          simpa [a₀, b₀, show q.length ≠ 0 by omega, I.liftMatching_adj_iff, hgv] using hbase
    obtain ⟨a, b, hma, hac, hinc'⟩ : ∃ a b, M.Adj (q.getVert i) a ∧
        s(q.getVert i, a) ∈ (Walk.cons hadj q).edgeSet ∧
        ∀ y, s(q.getVert i, y) ∈ (Walk.cons hadj q).edgeSet → y = a ∨ y = b := by
      by_cases hma₀ : M.Adj a₀ (q.getVert i)
      · exact ⟨a₀, b₀, hma₀.symm, ha₀_mem, hinc⟩
      · exact ⟨b₀, a₀, not_not.mp (mt halt_i.mpr hma₀), hb₀_mem, fun y hy ↦ (hinc y hy).symm⟩
    have huniq_sd (y) (hy : (I.symmDiffWalk M (Walk.cons hadj q)).Adj (q.getVert i) y) : y = b := by
      rcases (symmDiffWalk_adj_iff I M _).mp hy with ⟨hmy, hnc⟩ | ⟨hyc, hnmy⟩
      · have hya := hM.eq_of_adj_left hmy hma; subst hya; exact absurd hac hnc
      · exact (hinc' y hyc).resolve_left fun hya ↦ hnmy (hya ▸ hma)
    rw [huniq_sd z₁ hz₁, huniq_sd z₂ hz₂]
private lemma symmDiffWalk_isMatching_of_closed_path {M : I.G.Subgraph} (hM : M.IsMatching)
    {x y : U ⊕ V} {p : (I.reducedGraph M).Walk x y} (hp : p.IsPath)
    (halt : (I.liftMatching M).IsAlternatingWalk p) (hlen : 1 ≤ p.length)
    (hx_cl : x ∈ M.verts → M.Adj x (p.getVert 1))
    (hy_cl : y ∈ M.verts → M.Adj (p.getVert (p.length - 1)) y) :
    (I.symmDiffWalk M p).IsMatching := by
  refine I.symmDiffWalk_isMatching_of_local hM fun z hz z₁ z₂ hz₁ hz₂ ↦ ?_
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hno_M_diff (w) : ¬ (s(p.getVert i, w) ∈ M.edgeSet ∧ s(p.getVert i, w) ∉ p.edgeSet) := by
    rintro ⟨hmw, hnp⟩; have hmw' : M.Adj (p.getVert i) w := hmw
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
    · simp only [Walk.getVert_zero] at hmw' hnp
      rw [hM.eq_of_adj_left hmw' (hx_cl (M.edge_vert hmw'))] at hnp
      exact hnp (by simpa using step_mem_edgeSet p (i := 0) hlen)
    · rcases lt_or_eq_of_le hi with hilt | rfl
      · have hstep := (Subgraph.isAlternatingWalk_iff.mp halt) (i - 1) (by omega)
        simp only [I.liftMatching_adj_iff, Nat.sub_add_cancel hipos,
          show i - 1 + 2 = i + 1 by omega] at hstep
        by_cases hmp : M.Adj (p.getVert (i - 1)) (p.getVert i)
        · rw [hM.eq_of_adj_left hmw' hmp.symm] at hnp
          exact hnp (by simpa [Nat.sub_add_cancel hipos, Sym2.eq_swap] using
            step_mem_edgeSet p (i := i - 1) (by omega))
        · rw [hM.eq_of_adj_left hmw' (not_not.mp (mt hstep.mpr hmp))] at hnp
          exact hnp (step_mem_edgeSet p hilt)
      · simp only [Walk.getVert_length] at hmw' hnp
        rw [hM.eq_of_adj_left hmw' (hy_cl (M.edge_vert hmw')).symm] at hnp
        exact hnp (by simpa [Nat.sub_add_cancel hlen, Sym2.eq_swap] using
          step_mem_edgeSet p (i := p.length - 1) (by omega))
  obtain ⟨hp₁, hnm₁⟩ := (symmDiffWalk_adj_iff I M p).mp hz₁ |>.resolve_left (hno_M_diff z₁)
  obtain ⟨hp₂, hnm₂⟩ := (symmDiffWalk_adj_iff I M p).mp hz₂ |>.resolve_left (hno_M_diff z₂)
  have hnb (hp0 : 0 < i) (hpl : i < p.length) (h1 : s(p.getVert i, p.getVert (i - 1)) ∉ M.edgeSet)
      (h2 : s(p.getVert i, p.getVert (i + 1)) ∉ M.edgeSet) : False := by
    have hs := (Subgraph.isAlternatingWalk_iff.mp halt) (i - 1) (by omega)
    simp only [I.liftMatching_adj_iff, Nat.sub_add_cancel hp0,
      show i - 1 + 2 = i + 1 by omega] at hs
    exact h2 (not_not.mp (mt hs.mpr fun h ↦ h1 h.symm))
  rcases isPath_edge_incident_cases hp hi rfl hp₁ with ⟨hpos₁, rfl⟩ | ⟨hlt₁, rfl⟩ <;>
    rcases isPath_edge_incident_cases hp hi rfl hp₂ with ⟨hpos₂, rfl⟩ | ⟨hlt₂, rfl⟩
  · rfl
  · exact False.elim (hnb hpos₁ hlt₂ hnm₁ hnm₂)
  · exact False.elim (hnb hpos₂ hlt₁ hnm₂ hnm₁)
  · rfl

/-- **Case 1 of Subsection 5.2**: if an alternating cycle `c` in `G_M^+` contains a `(+, +)` edge,
then `M Δ c` is a matching in `I.G` with `w_M(M Δ c) ≥ w_M(M) + 2`. -/
theorem exists_matching_gt_of_alternatingCycle_plusPlus [Fintype U] [Fintype V]
    {M : I.G.Subgraph} (hM : M.IsMatching) {x : U ⊕ V} {c : (I.reducedGraph M).Walk x x}
    (hc : IsAlternatingCycle (I.liftMatching M) c) {s₀ : Sym2 (U ⊕ V)} (hs₀ : s₀ ∈ c.edgeSet)
    (hpp : I.IsPlusPlusSym2 M s₀) :
    ∃ M' : I.G.Subgraph, M'.IsMatching ∧
      matchingEdgeWeight I.G (I.weight M) M + 2 ≤ matchingEdgeWeight I.G (I.weight M) M' := by
  classical
  refine ⟨I.symmDiffWalk M c, I.symmDiffWalk_isMatching_of_alternatingCycle hM hc, ?_⟩
  obtain ⟨hcyc, halt, hbase⟩ := isAlternatingCycle_iff.mp hc
  have hdiff := I.matchingEdgeWeight_symmDiffWalk_alt hM hcyc.isTrail halt
    (by have := hcyc.three_le_length; omega)
  simp only [I.liftMatching_adj_iff] at hbase
  have hb : (if M.Adj x (c.getVert 1) then (-1 : ℤ) else 1) * I.vertInd M x +
      (if M.Adj (c.getVert (c.length - 1)) x then (-1 : ℤ) else 1) * I.vertInd M x = 0 := by
    by_cases hm : M.Adj x (c.getVert 1)
    · have hnm : ¬ M.Adj (c.getVert (c.length - 1)) x := fun h ↦ hbase.mp h hm
      simp [hm, hnm]
    · simp [hm, hbase.mpr hm]
  have hsum_ge := I.two_le_sum_plusPlusWt hs₀ hpp
  have hge : Int.cast (2 : ℤ) ≤ matchingEdgeWeight I.G (I.weight M) (I.symmDiffWalk M c) -
      matchingEdgeWeight I.G (I.weight M) M := by rw [hdiff]; exact Int.cast_le.mpr (by linarith)
  norm_num at hge; linarith

private lemma partner_mem_support_of_alt_path {M : I.G.Subgraph} (hM : M.IsMatching)
    {x y w : U ⊕ V} {p : (I.reducedGraph M).Walk x y} (hp : p.IsPath)
    (halt : (I.liftMatching M).IsAlternatingWalk p)
    (hnfirst : ¬ M.Adj x (p.getVert 1)) (hwx : M.Adj w x) (hw : w ∈ p.support) : w = y := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  rcases lt_or_eq_of_le hi with hilt | rfl
  · exfalso; rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
    · exact I.G.ne_of_adj (M.adj_sub hwx) (Walk.getVert_zero p)
    · by_cases hi1 : i = 1
      · subst hi1; exact hnfirst hwx.symm
      · have hstep := (Subgraph.isAlternatingWalk_iff.mp halt) (i - 1) (by omega)
        simp only [I.liftMatching_adj_iff, Nat.sub_add_cancel hipos,
          show i - 1 + 2 = i + 1 by omega] at hstep
        by_cases hmp : M.Adj (p.getVert (i - 1)) (p.getVert i)
        · have := isPath_inj hp (j := i - 1) (Nat.zero_le _) (by omega)
            (by simpa using hM.eq_of_adj_left hwx hmp.symm); omega
        · have := isPath_inj hp (j := i + 1) (Nat.zero_le _) (by omega)
            (by simpa using hM.eq_of_adj_left hwx (not_not.mp (mt hstep.mpr hmp))); omega
  · exact Walk.getVert_length p
private lemma extend_left_of_ne_end {M : I.G.Subgraph} (hM : M.IsMatching)
    {x y w : U ⊕ V} {p : (I.reducedGraph M).Walk x y} (hp : p.IsPath)
    (halt : (I.liftMatching M).IsAlternatingWalk p) (hlen : 1 ≤ p.length)
    (hnfirst : ¬ M.Adj x (p.getVert 1)) (hwx : M.Adj w x) (hwy : w ≠ y) :
    ∃ q : (I.reducedGraph M).Walk w y,
      q.IsPath ∧ (I.liftMatching M).IsAlternatingWalk q ∧ q.length = p.length + 1 ∧
      p.edgeSet ⊆ q.edgeSet ∧ M.Adj w (q.getVert 1) ∧
      q.getVert (q.length - 1) = p.getVert (p.length - 1) := by
  have hrw := (I.liftMatching M).adj_sub (I.liftMatching_adj_iff.mpr hwx)
  have hwnot : w ∉ p.support := fun hw ↦
    hwy (I.partner_mem_support_of_alt_path hM hp halt hnfirst hwx hw)
  refine ⟨Walk.cons hrw p, Walk.IsPath.cons hp hwnot, ?_, Walk.length_cons hrw p,
    fun s hs ↦ by simp [hs], by simpa using hwx, ?_⟩
  · rw [Subgraph.isAlternatingWalk_iff] at halt ⊢
    intro i hi; rw [Walk.length_cons] at hi; rcases i with _ | k
    · simp only [Walk.getVert_zero, Walk.getVert_cons_succ, I.liftMatching_adj_iff]
      exact ⟨fun _ ↦ hnfirst, fun _ ↦ hwx⟩
    · exact halt k (by omega)
  · cases hpl : p.length with | zero => omega | succ m => simp [hpl]
private lemma close_alternatingCycle_of_partner_eq_end {M : I.G.Subgraph} (hM : M.IsMatching)
    {x y : U ⊕ V} {p : (I.reducedGraph M).Walk x y} (hp : p.IsPath)
    (halt : (I.liftMatching M).IsAlternatingWalk p) (hlen : 2 ≤ p.length)
    (hnfirst : ¬ M.Adj x (p.getVert 1)) (hyx : M.Adj y x) :
    ∃ c : (I.reducedGraph M).Walk y y,
      IsAlternatingCycle (I.liftMatching M) c ∧ p.edgeSet ⊆ c.edgeSet := by
  have hrw := (I.liftMatching M).adj_sub (I.liftMatching_adj_iff.mpr hyx)
  have hnlast : ¬ M.Adj (p.getVert (p.length - 1)) y := fun hml ↦ by
    have := isPath_inj hp (i := p.length - 1) (j := 0) (by omega) (Nat.zero_le _)
      (by simpa using hM.eq_of_adj_left hml.symm hyx); omega
  have hnot_mem : s(y, x) ∉ p.edges := by
    rw [← Walk.mem_edgeSet, Sym2.eq_swap]; intro hxy
    rcases isPath_edge_incident_cases hp (Nat.zero_le _) (Walk.getVert_zero p) hxy with
      ⟨h0, _⟩ | ⟨_, hy1⟩
    · omega
    · have := isPath_inj hp (j := 1) le_rfl (by omega) (by simpa using hy1); omega
  let c : (I.reducedGraph M).Walk y y := Walk.cons hrw p
  have hcyc : c.IsCycle :=
    { edges_nodup := List.nodup_cons.mpr ⟨hnot_mem, hp.isTrail.edges_nodup⟩
      ne_nil := by simp [c]
      support_nodup := hp.support_nodup }
  have hcalt : (I.liftMatching M).IsAlternatingWalk c := by
    rw [Subgraph.isAlternatingWalk_iff] at halt ⊢
    intro i hi; rw [Walk.length_cons] at hi; rcases i with _ | k
    · simp only [c, Walk.getVert_zero, Walk.getVert_cons_succ, I.liftMatching_adj_iff]
      exact ⟨fun _ ↦ hnfirst, fun _ ↦ hyx⟩
    · exact halt k (by omega)
  have hcbase : (I.liftMatching M).Adj (c.getVert (c.length - 1)) y ↔
      ¬ (I.liftMatching M).Adj y (c.getVert 1) := by
    have hcl : c.getVert (c.length - 1) = p.getVert (p.length - 1) := by
      cases hpl : p.length with | zero => omega | succ m => simp [c, hpl]
    simp only [hcl, show c.getVert 1 = x by simp [c], I.liftMatching_adj_iff]
    exact ⟨fun h ↦ absurd h hnlast, fun h ↦ absurd hyx h⟩
  exact ⟨c, isAlternatingCycle_iff.mpr ⟨hcyc, hcalt, hcbase⟩, fun s hs ↦ by simp [c, hs]⟩
private lemma close_left_endpoint {M : I.G.Subgraph} (hM : M.IsMatching) {u v : U ⊕ V}
    {q : (I.reducedGraph M).Walk u v} (hq : q.IsPath)
    (hqalt : (I.liftMatching M).IsAlternatingWalk q) (hqlen : 1 ≤ q.length) :
    (∃ (y₀ : U ⊕ V) (c : (I.reducedGraph M).Walk y₀ y₀),
      IsAlternatingCycle (I.liftMatching M) c ∧ q.edgeSet ⊆ c.edgeSet) ∨
    ∃ (z : U ⊕ V) (r : (I.reducedGraph M).Walk z v),
      r.IsPath ∧ (I.liftMatching M).IsAlternatingWalk r ∧ q.length ≤ r.length ∧
      q.edgeSet ⊆ r.edgeSet ∧ (z ∈ M.verts → M.Adj z (r.getVert 1)) ∧
      r.getVert (r.length - 1) = q.getVert (q.length - 1) := by
  by_cases hcl : u ∈ M.verts → M.Adj u (q.getVert 1)
  · exact Or.inr ⟨u, q, hq, hqalt, le_rfl, Set.Subset.rfl, hcl, rfl⟩
  · push Not at hcl; obtain ⟨hu, hnfirst⟩ := hcl; obtain ⟨w, huw, _⟩ := hM hu
    by_cases hwv : w = v
    · subst w
      have hlen2 : 2 ≤ q.length := by
        by_contra hlt2; have h1 : q.length = 1 := by omega
        have hv1 : q.getVert 1 = v := by rw [← h1, Walk.getVert_length]
        exact hnfirst (hv1.symm ▸ huw)
      have ⟨c, hc, hsub⟩ := I.close_alternatingCycle_of_partner_eq_end hM hq hqalt hlen2 hnfirst
        huw.symm
      exact Or.inl ⟨v, c, hc, hsub⟩
    · have ⟨r, hr, hralt, hrlen, hsub, hfirst, hlast⟩ :=
        I.extend_left_of_ne_end hM hq hqalt hqlen hnfirst huw.symm hwv
      exact Or.inr ⟨w, r, hr, hralt, by omega, hsub, fun _ ↦ hfirst, hlast⟩

/-- **Case 2 of Subsection 5.2**: if an alternating path `p` in `G_M^+` has at least one unmatched
endpoint and contains a `(+, +)` edge, then there exists a matching `M'` in `I.G` with
`w_M(M') ≥ w_M(M) + 1`. -/
theorem exists_matching_gt_of_alternatingPath_unmatched_plusPlus [Fintype U] [Fintype V]
    {M : I.G.Subgraph} (hM : M.IsMatching) {x y : U ⊕ V} {p : (I.reducedGraph M).Walk x y}
    (hp : p.IsPath) (halt : (I.liftMatching M).IsAlternatingWalk p)
    (hunm : x ∉ M.verts ∨ y ∉ M.verts) {s₀ : Sym2 (U ⊕ V)} (hs₀ : s₀ ∈ p.edgeSet)
    (hpp : I.IsPlusPlusSym2 M s₀) :
    ∃ M' : I.G.Subgraph, M'.IsMatching ∧
      matchingEdgeWeight I.G (I.weight M) M + 1 ≤ matchingEdgeWeight I.G (I.weight M) M' := by
  classical
  suffices hright : ∀ {u v : U ⊕ V} (q : (I.reducedGraph M).Walk u v),
      q.IsPath → (I.liftMatching M).IsAlternatingWalk q → v ∉ M.verts → s₀ ∈ q.edgeSet →
      ∃ M' : I.G.Subgraph, M'.IsMatching ∧
        matchingEdgeWeight I.G (I.weight M) M + 1 ≤ matchingEdgeWeight I.G (I.weight M) M' by
    exact hunm.elim (fun hx ↦ hright p.reverse hp.reverse halt.reverse hx
      (by rwa [Walk.edgeSet_reverse])) (fun hy ↦ hright p hp halt hy hs₀)
  intro u v q hq hqalt hv hs₀q
  have hqlen : 1 ≤ q.length := by
    obtain ⟨_, _, _⟩ := (mem_edgeSet_iff_exists_step q s₀).mp hs₀q; omega
  rcases I.close_left_endpoint hM hq hqalt hqlen with
    ⟨_, c, hc, hsub⟩ | ⟨z, r, hr, hralt, hrlen, hsub, hzcl, _⟩
  · obtain ⟨M', hM', hge⟩ := I.exists_matching_gt_of_alternatingCycle_plusPlus hM hc (hsub hs₀q) hpp
    exact ⟨M', hM', by linarith⟩
  · refine ⟨I.symmDiffWalk M r, I.symmDiffWalk_isMatching_of_closed_path hM hr hralt (by omega)
      hzcl (fun h ↦ absurd h hv), ?_⟩
    have hdiff := I.matchingEdgeWeight_symmDiffWalk_alt hM hr.isTrail hralt (by omega)
    have hsum_ge := I.two_le_sum_plusPlusWt (hsub hs₀q) hpp
    have hb1 := I.neg_one_le_sign_mul_vertInd M (M.Adj z (r.getVert 1)) z
    have hb2 : (if M.Adj (r.getVert (r.length - 1)) v then (-1 : ℤ) else 1) * I.vertInd M v = 0 :=
      by simp [vertInd, hv]
    have hge : Int.cast (1 : ℤ) ≤ matchingEdgeWeight I.G (I.weight M) (I.symmDiffWalk M r) -
        matchingEdgeWeight I.G (I.weight M) M := by rw [hdiff]; exact Int.cast_le.mpr (by linarith)
    norm_num at hge; linarith

/-- **Case 3 of Subsection 5.2**: if an alternating path `p` in `G_M^+` contains two distinct
`(+, +)` edges, then there exists a matching `M'` in `I.G` with `w_M(M') ≥ w_M(M) + 1`. -/
theorem exists_matching_gt_of_alternatingPath_two_plusPlus [Fintype U] [Fintype V]
    {M : I.G.Subgraph} (hM : M.IsMatching) {x y : U ⊕ V} {p : (I.reducedGraph M).Walk x y}
    (hp : p.IsPath) (halt : (I.liftMatching M).IsAlternatingWalk p)
    {s₁ s₂ : Sym2 (U ⊕ V)} (hs₁ : s₁ ∈ p.edgeSet) (hs₂ : s₂ ∈ p.edgeSet) (hne : s₁ ≠ s₂)
    (hpp₁ : I.IsPlusPlusSym2 M s₁) (hpp₂ : I.IsPlusPlusSym2 M s₂) :
    ∃ M' : I.G.Subgraph, M'.IsMatching ∧
      matchingEdgeWeight I.G (I.weight M) M + 1 ≤ matchingEdgeWeight I.G (I.weight M) M' := by
  classical
  have hplen2 : 2 ≤ p.length := by
    obtain ⟨i₁, hi₁, rfl⟩ := (mem_edgeSet_iff_exists_step p s₁).mp hs₁
    obtain ⟨i₂, hi₂, heq₂⟩ := (mem_edgeSet_iff_exists_step p s₂).mp hs₂
    by_contra hlt2; obtain rfl : i₁ = 0 := by omega
    obtain rfl : i₂ = 0 := by omega
    exact hne heq₂
  rcases I.close_left_endpoint hM hp halt (by omega) with
    ⟨_, c, hc, hsubc⟩ | ⟨z, p₁, hp₁, halt₁, hlen₁, hsub₁, hzcl, _⟩
  · obtain ⟨M', hM', hge⟩ := I.exists_matching_gt_of_alternatingCycle_plusPlus hM hc
      (hsubc hs₁) hpp₁
    exact ⟨M', hM', by linarith⟩
  · rcases I.close_left_endpoint hM hp₁.reverse halt₁.reverse
        (by rw [Walk.length_reverse]; omega) with
      ⟨_, c, hc, hsubc⟩ | ⟨u₀, p₂, hp₂, halt₂, hlen₂, hsub₂, hu₀cl, hlast_eq⟩
    · obtain ⟨M', hM', hge⟩ := I.exists_matching_gt_of_alternatingCycle_plusPlus hM hc
        (hsubc (by simpa using hsub₁ hs₁)) hpp₁
      exact ⟨M', hM', by linarith⟩
    · rw [Walk.length_reverse] at hlen₂
      have hzcl₂ (hz : z ∈ M.verts) : M.Adj (p₂.getVert (p₂.length - 1)) z := by
        rw [hlast_eq, Walk.length_reverse, Walk.getVert_reverse,
          show p₁.length - (p₁.length - 1) = 1 by omega]; exact (hzcl hz).symm
      refine ⟨I.symmDiffWalk M p₂, I.symmDiffWalk_isMatching_of_closed_path hM hp₂ halt₂ (by omega)
        hu₀cl hzcl₂, ?_⟩
      have hdiff := I.matchingEdgeWeight_symmDiffWalk_alt hM hp₂.isTrail halt₂ (by omega)
      obtain ⟨i₁, hi₁, heq₁⟩ := (mem_edgeSet_iff_exists_step p₂ s₁).mp
        (hsub₂ (by simpa using hsub₁ hs₁))
      obtain ⟨i₂, hi₂, heq₂⟩ := (mem_edgeSet_iff_exists_step p₂ s₂).mp
        (hsub₂ (by simpa using hsub₁ hs₂))
      have hij_ne : (⟨i₁, hi₁⟩ : Fin p₂.length) ≠ ⟨i₂, hi₂⟩ := fun heq ↦
        hne (by cases heq; exact heq₁.symm.trans heq₂)
      have hsum_ge : (4 : ℤ) ≤ ∑ i : Fin p₂.length,
          I.plusPlusWt M s(p₂.getVert i.1, p₂.getVert (i.1 + 1)) := by
        let f : Fin p₂.length → ℤ := fun i ↦ I.plusPlusWt M s(p₂.getVert i.1, p₂.getVert (i.1 + 1))
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (s := ({⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩} : Finset (Fin p₂.length)))
          (f := f) fun _ _ _ ↦ I.plusPlusWt_nonneg M _
        rw [Finset.sum_pair hij_ne] at hle
        have hf1 : f ⟨i₁, hi₁⟩ = 2 := by dsimp only [f]; rw [heq₁, I.plusPlusWt_of_pos hpp₁]
        have hf2 : f ⟨i₂, hi₂⟩ = 2 := by dsimp only [f]; rw [heq₂, I.plusPlusWt_of_pos hpp₂]
        dsimp only [f] at hle hf1 hf2; omega
      have hb1 := I.neg_one_le_sign_mul_vertInd M (M.Adj u₀ (p₂.getVert 1)) u₀
      have hb2 := I.neg_one_le_sign_mul_vertInd M (M.Adj (p₂.getVert (p₂.length - 1)) z) z
      have hge : Int.cast (2 : ℤ) ≤ matchingEdgeWeight I.G (I.weight M) (I.symmDiffWalk M p₂) -
          matchingEdgeWeight I.G (I.weight M) M := by
        rw [hdiff]; exact Int.cast_le.mpr (by linarith)
      norm_num at hge; linarith

/-- Direct combinatorial derivation: if `M` is a maximum-weight matching in `(G, w_M)`, then `M`
satisfies `GraphChar M` (proved via alternating cycle and path augmentations without using
`IsPopular` or `voteDiff`). -/
theorem optChar_imp_graphChar [Fintype U] [Fintype V] {M : I.G.Subgraph} (hO : I.OptChar M) :
    I.GraphChar M := by
  obtain ⟨hM, hmax⟩ := isMaxWeightMatching_iff.mp (I.optChar_iff.mp hO)
  refine I.graphChar_iff.mpr ⟨hM, fun _ _ hc _ hs hpp ↦ ?_, fun _ _ _ hp halt hunm _ hs hpp ↦ ?_,
    fun _ _ _ hp halt _ hs₁ _ hs₂ hpp₁ hpp₂ ↦ ?_⟩
  · obtain ⟨M', hM', hgt⟩ := I.exists_matching_gt_of_alternatingCycle_plusPlus hM hc hs hpp
    linarith [hmax M' hM']
  · obtain ⟨M', hM', hgt⟩ :=
      I.exists_matching_gt_of_alternatingPath_unmatched_plusPlus hM hp halt hunm hs hpp
    linarith [hmax M' hM']
  · by_contra hne; obtain ⟨M', hM', hgt⟩ :=
      I.exists_matching_gt_of_alternatingPath_two_plusPlus hM hp halt hs₁ hs₂ hne hpp₁ hpp₂
    linarith [hmax M' hM']

/-- Equivalence of the graph-structural and optimization-based characterizations of popular
matchings in SMI (established directly without appealing to `IsPopular` or `voteDiff`). -/
theorem graphChar_iff_optChar [Fintype U] [Fintype V] {M : I.G.Subgraph} :
    I.GraphChar M ↔ I.OptChar M :=
  ⟨I.graphChar_imp_optChar, I.optChar_imp_graphChar⟩

end SymmetricDifference

/-! ### 3. Popularity and Maximum-Weight Equivalence -/

section Popularity
variable {U V : Type*} (I : StableMatchingIncomplete U V)

/-- Skew-symmetry of the SMI majority margin: `Δ(N, M) = -Δ(M, N)`. -/
theorem voteDiff_anticomm [Fintype U] [Fintype V] (M N : I.G.Subgraph) :
    I.voteDiff N M = -I.voteDiff M N := by
  classical rw [I.voteDiff_eq N M, I.voteDiff_eq M N]; ring

private noncomputable def agentVoteContrib (M N : I.G.Subgraph) (x : U ⊕ V) : ℝ :=
  let _ := Classical.propDecidable
  (if x ∈ M.verts then 1 else 0) +
    (if I.prefersOpt x (N.matchPartner x) (M.matchPartner x) then 1 else 0) -
    (if I.prefersOpt x (M.matchPartner x) (N.matchPartner x) then 1 else 0)
private lemma agentVoteContrib_of_not_mem {M N : I.G.Subgraph} (hM : M.IsMatching)
    (hN : N.IsMatching) {x : U ⊕ V} (hxN : x ∉ N.verts) : I.agentVoteContrib M N x = 0 := by
  classical
  dsimp only [agentVoteContrib]; rw [hN.matchPartner_eq_none_iff.mpr hxN]
  by_cases hxM : x ∈ M.verts
  · obtain ⟨w, hw, _⟩ := hM hxM; rw [hM.matchPartner_eq_some_iff.mpr hw]; simp [hxM, M.adj_sub hw]
  · rw [hM.matchPartner_eq_none_iff.mpr hxM]; simp [hxM]
private lemma agentVoteContrib_of_adj {M N : I.G.Subgraph} (hM : M.IsMatching) (hN : N.IsMatching)
    {x y : U ⊕ V} (hz : N.Adj x y) {lbl : ℤ} (hadj : M.Adj x y → lbl = 1)
    (hunm : x ∉ M.verts → lbl = 1) (hpref : ∀ w, M.Adj x w → I.prefers x y w → lbl = 2)
    (hpart : ∀ w, M.Adj x w → I.prefers x w y → lbl = 0) :
    (lbl : ℝ) = I.agentVoteContrib M N x := by
  classical
  dsimp only [agentVoteContrib]; rw [hN.matchPartner_eq_some_iff.mpr hz]
  by_cases hxM : x ∈ M.verts
  · obtain ⟨w, hw, _⟩ := hM hxM; rw [hM.matchPartner_eq_some_iff.mpr hw]
    by_cases hwy : w = y
    · subst hwy; rw [hadj hw]; simp [hxM, I.prefers_irrefl x (N.adj_sub hz)]
    · rcases I.prefers_total x (N.adj_sub hz) (M.adj_sub hw) (Ne.symm hwy) with hp | hp
      · rw [hpref w hw hp]; simp [hxM, hp, I.prefers_asymm (N.adj_sub hz) (M.adj_sub hw) hp]
        norm_num
      · rw [hpart w hw hp]; simp [hxM, hp, I.prefers_asymm (M.adj_sub hw) (N.adj_sub hz) hp]
  · rw [hM.matchPartner_eq_none_iff.mpr hxM, hunm hxM]; simp [hxM, N.adj_sub hz]
private lemma leftIncidentSum_phiLabel_mul_indicator [Fintype V] {M N : I.G.Subgraph}
    (hM : M.IsMatching) (hN : N.IsMatching) (u : U) :
    leftIncidentSum I.G (fun e ↦ (I.phiLabel M e : ℝ) * matchingIndicator I.G N e) u =
      I.agentVoteContrib M N (.inl u) := by
  classical
  by_cases huN : Sum.inl u ∈ N.verts
  · obtain ⟨z, hz, huniqN⟩ := hN huN
    rcases I.isBipartite.mem_of_adj (N.adj_sub hz) with ⟨_, ⟨v, rfl⟩⟩ | ⟨⟨v, hv⟩, _⟩
    · rw [leftIncidentSum_def, Finset.sum_eq_single v (fun v' _ hne ↦ by
        split_ifs with h <;> [rw [matchingIndicator_eq_zero_iff.mpr fun hm ↦
          hne (Sum.inr.inj (huniqN _ hm)), mul_zero]; rfl]) (by simp)]
      let e₀ : BipartiteEdge I.G := ⟨(u, v), N.adj_sub hz⟩
      simp only [N.adj_sub hz, ↓reduceDIte]; rw [matchingIndicator_eq_one_iff.mpr hz, mul_one]
      exact I.agentVoteContrib_of_adj hM hN hz (lbl := I.phiLabel M e₀)
        (I.phiLabel_of_adj (e := e₀)) (I.phiLabel_of_unmatched hM (e := e₀))
        (fun _ ↦ I.phiLabel_of_matched_prefers hM (e := e₀))
        (fun _ ↦ I.phiLabel_of_matched_prefers_partner hM (e := e₀))
    · cases hv
  · rw [leftIncidentSum_def, Finset.sum_eq_zero fun v _ ↦ by
      split_ifs with h <;> [rw [matchingIndicator_eq_zero_iff.mpr fun hm ↦
        huN (N.edge_vert hm), mul_zero]; rfl]]
    exact (I.agentVoteContrib_of_not_mem hM hN huN).symm
private lemma rightIncidentSum_psiLabel_mul_indicator [Fintype U] {M N : I.G.Subgraph}
    (hM : M.IsMatching) (hN : N.IsMatching) (v : V) :
    rightIncidentSum I.G (fun e ↦ (I.psiLabel M e : ℝ) * matchingIndicator I.G N e) v =
      I.agentVoteContrib M N (.inr v) := by
  classical
  by_cases hvN : Sum.inr v ∈ N.verts
  · obtain ⟨z, hz, huniqN⟩ := hN hvN
    rcases I.isBipartite.mem_of_adj (N.adj_sub hz) with ⟨⟨u, hu⟩, _⟩ | ⟨_, ⟨u, rfl⟩⟩
    · cases hu
    · rw [rightIncidentSum_def, Finset.sum_eq_single u (fun u' _ hne ↦ by
        split_ifs with h <;> [rw [matchingIndicator_eq_zero_iff.mpr fun hm ↦
          hne (Sum.inl.inj (huniqN _ hm.symm)), mul_zero]; rfl]) (by simp)]
      let e₀ : BipartiteEdge I.G := ⟨(u, v), (N.adj_sub hz).symm⟩
      simp only [(N.adj_sub hz).symm, ↓reduceDIte]
      rw [matchingIndicator_eq_one_iff.mpr hz.symm, mul_one]
      exact I.agentVoteContrib_of_adj hM hN hz (lbl := I.psiLabel M e₀)
        (fun hm ↦ I.psiLabel_of_adj (e := e₀) hm.symm) (I.psiLabel_of_unmatched hM (e := e₀))
        (fun _ ↦ I.psiLabel_of_matched_prefers hM (e := e₀))
        (fun _ ↦ I.psiLabel_of_matched_prefers_partner hM (e := e₀))
  · rw [rightIncidentSum_def, Finset.sum_eq_zero fun u _ ↦ by
      split_ifs with h <;> [rw [matchingIndicator_eq_zero_iff.mpr fun hm ↦
        hvN (N.edge_vert hm.symm), mul_zero]; rfl]]
    exact (I.agentVoteContrib_of_not_mem hM hN hvN).symm

/-- Exact affine identity relating `w_M(N)` and the majority margin `Δ(M, N)`: for any two
matchings `M` and `N` in `I.G`, `w_M(N) = 2 * |M| - Δ(M, N)`. -/
theorem matchingEdgeWeight_eq_two_mul_ncard_sub_voteDiff [Fintype U] [Fintype V]
    {M N : I.G.Subgraph} (hM : M.IsMatching) (hN : N.IsMatching) :
    matchingEdgeWeight I.G (I.weight M) N =
      2 * (M.edgeSet.ncard : ℝ) - (I.voteDiff M N : ℝ) := by
  classical
  have hsplit : matchingEdgeWeight I.G (I.weight M) N =
      (∑ u : U, leftIncidentSum I.G
        (fun e ↦ (I.phiLabel M e : ℝ) * matchingIndicator I.G N e) u) +
      (∑ v : V, rightIncidentSum I.G
        (fun e ↦ (I.psiLabel M e : ℝ) * matchingIndicator I.G N e) v) := by
    rw [matchingEdgeWeight_def, matchingWeight_def]
    simp_rw [leftIncidentSum_def, rightIncidentSum_def]
    rw [Finset.sum_comm (s := (Finset.univ : Finset V)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with h <;> [rw [I.weight_eq_add M ⟨(u, v), h⟩, add_mul]; ring]
  rw [hsplit]
  simp_rw [I.leftIncidentSum_phiLabel_mul_indicator hM hN,
    I.rightIncidentSum_psiLabel_mul_indicator hM hN,
    ← Fintype.sum_sum_type (I.agentVoteContrib M N)]
  dsimp only [agentVoteContrib]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hverts : (∑ x : U ⊕ V, if x ∈ M.verts then (1 : ℝ) else 0) =
      2 * (M.edgeSet.ncard : ℝ) := by
    have hL (u : U) : (if Sum.inl u ∈ M.verts then (1 : ℝ) else 0) =
        leftIncidentSum I.G (matchingIndicator I.G M) u * 1 := by
      have h := leftIncidentSum_matchingIndicator I.isBipartite hM u
      by_cases hu : Sum.inl u ∈ M.verts <;> simp [hu, h.1, h.2]
    have hR (v : V) : (if Sum.inr v ∈ M.verts then (1 : ℝ) else 0) =
        rightIncidentSum I.G (matchingIndicator I.G M) v * 1 := by
      have h := rightIncidentSum_matchingIndicator I.isBipartite hM v
      by_cases hv : Sum.inr v ∈ M.verts <;> simp [hv, h.1, h.2]
    rw [Fintype.sum_sum_type]; simp_rw [hL, hR]
    rw [← matchingWeight_add_eq (fun _ : U ↦ (1 : ℝ)) (fun _ : V ↦ (1 : ℝ)),
      ← matchingEdgeWeight_def,
      matchingEdgeWeight_eq_const_mul_ncard I.isBipartite M (c := 2) fun _ _ ↦ by norm_num]
  rw [hverts, Finset.sum_boole, Finset.sum_boole, I.voteDiff_eq M N]; push_cast; ring

/-- Optimization-based characterization of popular matchings in SMI: a matching `M` in `I.G` is
popular if and only if `M` is a maximum-weight matching with respect to `I.weight M`. -/
theorem thm_opt_smi [Fintype U] [Fintype V] {M : I.G.Subgraph} :
    I.IsPopular M ↔ I.OptChar M := by
  rw [I.isPopular_iff, I.optChar_iff, isMaxWeightMatching_iff]
  refine ⟨fun ⟨hM, hpop⟩ ↦ ⟨hM, fun N hN ↦ ?_⟩, fun ⟨hM, hmax⟩ ↦ ⟨hM, fun N hN ↦ ?_⟩⟩
  · linarith [I.matchingEdgeWeight_eq_two_mul_ncard_sub_voteDiff hM hN, I.matchingEdgeWeight_self M,
      (show (0 : ℝ) ≤ I.voteDiff M N from
        Int.cast_nonneg_iff.mpr (by linarith [hpop N hN, I.voteDiff_anticomm M N]))]
  · linarith [I.voteDiff_anticomm M N, Int.cast_nonneg_iff.mp (show (0 : ℝ) ≤ I.voteDiff M N by
      linarith [hmax N hN, I.matchingEdgeWeight_eq_two_mul_ncard_sub_voteDiff hM hN,
        I.matchingEdgeWeight_self M])]

/-- Graph-structural characterization of popular matchings in SMI: a
matching `M` in `I.G` is popular if and only if `M` satisfies `GraphChar M`. -/
theorem thm_graph_smi [Fintype U] [Fintype V] {M : I.G.Subgraph} :
    I.IsPopular M ↔ I.GraphChar M :=
  I.thm_opt_smi.trans I.graphChar_iff_optChar.symm

end Popularity

/-! ### 4. Concrete `Fin 3 × Fin 3` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def smiWitnessAdj : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → Prop
  | .inl u, .inr v | .inr v, .inl u => (u.1 < 2 ∧ v.1 < 2) ∨ (u = 2 ∧ v = 2)
  | _, _ => False
private def smiWitnessPrefers : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → Prop
  | .inl _, .inr v₁, .inr v₂ => v₂ < v₁
  | .inr _, .inl u₁, .inl u₂ => u₁ < u₂
  | _, _, _ => False

/-- Concrete `Fin 3 × Fin 3` SMI instance consisting of a complete bipartite `K_{2,2}` block on
`{0, 1} × {0, 1}` and an isolated acceptable pair `(2, 2)`. -/
def smiWitness : StableMatchingIncomplete (Fin 3) (Fin 3) where
  G := { Adj := smiWitnessAdj, symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩,
         loopless := ⟨by rintro (_ | _) h <;> exact h⟩ }
  isBipartite :=
    { disjoint := Set.disjoint_left.mpr fun _ ⟨_, hu⟩ ⟨_, hv⟩ ↦ by cases hu.trans hv.symm
      mem_of_adj := by rintro (u | v) (u' | v') h <;>
        [cases h; exact Or.inl ⟨⟨u, rfl⟩, ⟨v', rfl⟩⟩; exact Or.inr ⟨⟨v, rfl⟩, ⟨u', rfl⟩⟩; cases h] }
  exists_adj := by
    rintro (u | v) <;> [exact ⟨.inr u, by fin_cases u <;> simp [smiWitnessAdj]⟩;
      exact ⟨.inl v, by fin_cases v <;> simp [smiWitnessAdj]⟩]
  prefers := smiWitnessPrefers
  prefers_irrefl := by rintro (_ | _) (_ | _) _ <;> simp [smiWitnessPrefers]
  prefers_trans := by
    rintro (_ | _) (_ | _) (_ | _) (_ | _) _ _ _ h1 h2
    all_goals first | exact lt_trans h2 h1 | exact lt_trans h1 h2 | cases h1 | cases h2
  prefers_total := fun x {y₁ y₂} h1 h2 hne ↦ match x, y₁, y₂, h1, h2 with
    | .inl _, .inr v₁, .inr v₂, _, _ => by
      have : v₁.1 ≠ v₂.1 := fun h ↦ hne (congrArg Sum.inr (Fin.ext h))
      dsimp [smiWitnessPrefers]; rw [Fin.lt_def, Fin.lt_def]; omega
    | .inr _, .inl u₁, .inl u₂, _, _ => by
      have : u₁.1 ≠ u₂.1 := fun h ↦ hne (congrArg Sum.inl (Fin.ext h))
      dsimp [smiWitnessPrefers]; rw [Fin.lt_def, Fin.lt_def]; omega
    | .inl _, .inl _, _, h, _ | .inl _, .inr _, .inl _, _, h
    | .inr _, .inr _, _, h, _ | .inr _, .inl _, .inr _, _, h => False.elim h

/-- Popular matching `{(0, 0), (1, 1), (2, 2)}` in `smiWitness`, which admits a `(+, +)` blocking
edge `(0, 1)` along a 3-edge alternating path between matched endpoints. -/
def smiWitnessPopular : smiWitness.G.Subgraph where
  verts := Set.univ
  Adj | .inl u, .inr v | .inr v, .inl u => u = v | _, _ => False
  adj_sub := by
    rintro (u | v) (u' | v') h <;>
      [cases h; (subst h; fin_cases u <;> simp [smiWitness, smiWitnessAdj]);
       (subst h; fin_cases u' <;> simp [smiWitness, smiWitnessAdj]); cases h]
  edge_vert _ := Set.mem_univ _
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩

private lemma smiWitnessPopular_adj (u : Fin 3) : smiWitnessPopular.Adj (.inl u) (.inr u) := rfl

/-- `smiWitnessPopular` is a valid matching in `smiWitness.G`. -/
theorem smiWitnessPopular_isMatching : smiWitnessPopular.IsMatching := by
  rintro (u | v) _
  · exact ⟨.inr u, rfl, by rintro (_ | _) h <;> [cases h; exact congrArg Sum.inr (Eq.symm h)]⟩
  · exact ⟨.inl v, rfl, by rintro (_ | _) h <;> [exact congrArg Sum.inl h; cases h]⟩

/-- `smiWitnessPopular` satisfies `OptChar` (verified via LP complementary slackness with dual
potentials `yU = ![2, 0, 1]` and `yV = ![0, 2, 1]`). -/
theorem smiWitnessPopular_optChar : smiWitness.OptChar smiWitnessPopular := by
  classical
  rw [smiWitness.optChar_iff, isMaxWeightMatching_iff_primalOptimal]
  have hmP := smiWitnessPopular_isMatching; refine ⟨hmP, ?_⟩
  let yU : Fin 3 → ℝ := ![2, 0, 1]; let yV : Fin 3 → ℝ := ![0, 2, 1]
  have hy : IsBipartiteMatchingLPDualFeasible smiWitness.G
      (smiWitness.weight smiWitnessPopular) yU yV := by
    rw [isBipartiteMatchingLPDualFeasible_iff]
    refine ⟨fun u ↦ by fin_cases u <;> norm_num [yU],
      fun v ↦ by fin_cases v <;> norm_num [yV], fun ⟨⟨u, v⟩, hadj⟩ ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; rw [smiWitness.weight_of_adj (e := ⟨(u, u), hadj⟩) (smiWitnessPopular_adj u)]
      fin_cases u <;> norm_num [yU, yV]
    · fin_cases u <;> fin_cases v <;> dsimp only at hadj huv ⊢
      any_goals exact absurd rfl huv
      all_goals simp [smiWitness, smiWitnessAdj] at hadj
      · rw [smiWitness.weight_eq_add,
          smiWitness.phiLabel_of_matched_prefers hmP (smiWitnessPopular_adj 0)
            (by simp [smiWitness, smiWitnessPrefers]),
          smiWitness.psiLabel_of_matched_prefers hmP (smiWitnessPopular_adj 1).symm
            (by simp [smiWitness, smiWitnessPrefers])]; norm_num [yU, yV]
      · rw [smiWitness.weight_eq_add,
          smiWitness.phiLabel_of_matched_prefers_partner hmP (smiWitnessPopular_adj 1)
            (by simp [smiWitness, smiWitnessPrefers]),
          smiWitness.psiLabel_of_matched_prefers_partner hmP (smiWitnessPopular_adj 0).symm
            (by simp [smiWitness, smiWitnessPrefers])]; norm_num [yU, yV]
  refine isBipartiteMatchingLPPrimalOptimal_of_complementary_slackness
    (isBipartiteMatchingLPFeasible_matchingIndicator hmP) hy ?_
  have hrow (u : Fin 3) : (∑ v : Fin 3, if h : smiWitness.G.Adj (.inl u) (.inr v) then
      smiWitness.weight smiWitnessPopular ⟨(u, v), h⟩ *
        matchingIndicator smiWitness.G smiWitnessPopular ⟨(u, v), h⟩ else 0) = 2 := by
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ by
      split_ifs with h <;> [rw [matchingIndicator_eq_zero_iff.mpr hvu.symm, mul_zero]; rfl])
      (by simp)]
    have hadj : smiWitness.G.Adj (.inl u) (.inr u) := by
      fin_cases u <;> simp [smiWitness, smiWitnessAdj]
    simp only [hadj, ↓reduceDIte, smiWitness.weight_of_adj (e := ⟨(u, u), hadj⟩)
      (smiWitnessPopular_adj u)]
    rw [matchingIndicator_eq_one_iff.mpr (smiWitnessPopular_adj u), mul_one]
  rw [matchingWeight_def, dualCoverObj_def]; simp_rw [hrow]
  simp [Fin.sum_univ_three, yU, yV]; norm_num

/-- `smiWitnessPopular` satisfies `GraphChar`. -/
theorem smiWitnessPopular_graphChar : smiWitness.GraphChar smiWitnessPopular :=
  smiWitness.optChar_imp_graphChar smiWitnessPopular_optChar

/-- `smiWitnessPopular` is popular in `smiWitness`. -/
theorem smiWitnessPopular_isPopular : smiWitness.IsPopular smiWitnessPopular :=
  smiWitness.thm_opt_smi.mpr smiWitnessPopular_optChar

/-- `smiWitnessPopular` admits a `(+, +)` blocking edge `(0, 1)`, showing that popular matchings in
SMI need not be stable. -/
theorem smiWitnessPopular_exists_plusPlus :
    ∃ e : BipartiteEdge smiWitness.G, smiWitness.IsPlusPlusEdge smiWitnessPopular e :=
  ⟨⟨(0, 1), by simp [smiWitness, smiWitnessAdj]⟩, smiWitness.isPlusPlusEdge_iff.mpr
    ⟨smiWitness.alphaLabel_of_matched_prefers smiWitnessPopular_isMatching
      (smiWitnessPopular_adj 0) (by simp [smiWitness, smiWitnessPrefers]),
     smiWitness.betaLabel_of_matched_prefers smiWitnessPopular_isMatching
      (smiWitnessPopular_adj 1).symm (by simp [smiWitness, smiWitnessPrefers])⟩⟩

/-- Unpopular single-edge matching `{(1, 0)}` in `smiWitness`. -/
def smiWitnessUnpopular : smiWitness.G.Subgraph where
  verts := {x | x = .inl 1 ∨ x = .inr 0}
  Adj x y := (x = .inl 1 ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y = .inl 1)
  adj_sub := by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [smiWitness, smiWitnessAdj]
  edge_vert := by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  symm := ⟨by rintro _ _ (h | h) <;> [exact Or.inr h.symm; exact Or.inl h.symm]⟩

/-- `smiWitnessUnpopular` is a valid matching in `smiWitness.G`. -/
theorem smiWitnessUnpopular_isMatching : smiWitnessUnpopular.IsMatching := by
  rintro x (rfl | rfl)
  · exact ⟨.inr 0, Or.inl ⟨rfl, rfl⟩, fun y hy ↦ hy.elim And.right fun h ↦ by cases h.1⟩
  · exact ⟨.inl 1, Or.inr ⟨rfl, rfl⟩, fun y hy ↦ hy.elim (fun h ↦ by cases h.1) And.right⟩

/-- `smiWitnessUnpopular` violates `GraphChar` via the unmatched `(+, +)` edge `(2, 2)`. -/
theorem smiWitnessUnpopular_not_graphChar : ¬ smiWitness.GraphChar smiWitnessUnpopular := by
  have hadj : smiWitness.G.Adj (.inl 2) (.inr 2) := by simp [smiWitness, smiWitnessAdj]
  have hu : Sum.inl (2 : Fin 3) ∉ smiWitnessUnpopular.verts := by simp [smiWitnessUnpopular]
  have hv : Sum.inr (2 : Fin 3) ∉ smiWitnessUnpopular.verts := by simp [smiWitnessUnpopular]
  have hα := smiWitness.alphaLabel_of_unmatched smiWitnessUnpopular_isMatching
    (e := ⟨(2, 2), hadj⟩) hu
  have hβ := smiWitness.betaLabel_of_unmatched smiWitnessUnpopular_isMatching
    (e := ⟨(2, 2), hadj⟩) hv
  have hr : (smiWitness.reducedGraph smiWitnessUnpopular).Adj (.inl 2) (.inr 2) :=
    smiWitness.reducedGraph_adj_inl_inr_iff.mpr ⟨hadj, by rw [hα]; rintro ⟨h, _⟩; cases h⟩
  let p := Walk.cons hr Walk.nil
  exact fun hG ↦ (smiWitness.graphChar_iff.mp hG).2.2.1 _ _ p
    (Walk.IsPath.cons Walk.IsPath.nil (by simp))
    (Subgraph.isAlternatingWalk_iff.mpr fun _ hi ↦ by simp [p] at hi) (Or.inl hu) _ (by simp [p])
    (smiWitness.isPlusPlusSym2_iff.mpr ⟨⟨(2, 2), hadj⟩, rfl,
      smiWitness.isPlusPlusEdge_iff.mpr ⟨hα, hβ⟩⟩)
/-- `smiWitnessUnpopular` violates `OptChar`. -/
theorem smiWitnessUnpopular_not_optChar : ¬ smiWitness.OptChar smiWitnessUnpopular :=
  mt smiWitness.optChar_imp_graphChar smiWitnessUnpopular_not_graphChar
/-- `smiWitnessUnpopular` is not popular in `smiWitness`. -/
theorem smiWitnessUnpopular_not_isPopular : ¬ smiWitness.IsPopular smiWitnessUnpopular :=
  mt smiWitness.thm_opt_smi.mp smiWitnessUnpopular_not_optChar

private lemma mem_uEven_and_vEven_of_isPlusPlusEdge_single {U V : Type*}
    {I : StableMatchingIncomplete U V} {M : I.G.Subgraph} {e : BipartiteEdge I.G}
    (he : I.IsPlusPlusEdge M e) : e.1.1 ∈ I.uEven M ∧ e.1.2 ∈ I.vEven M := by
  have hed : (I.reducedGraph M).Adj (.inl e.1.1) (.inr e.1.2) :=
    I.reducedGraph_adj_inl_inr_iff.mpr ⟨e.2, fun ⟨hα, _⟩ ↦ by
      rw [(I.isPlusPlusEdge_iff.mp he).1] at hα; cases hα⟩
  let p : (I.reducedGraph M).Walk (.inl e.1.1) (.inr e.1.2) := Walk.cons hed Walk.nil
  have hp_path : p.IsPath := Walk.IsPath.mk' (by simp [p])
  have hp_alt : (I.liftMatching M).IsAlternatingWalk p :=
    Subgraph.isAlternatingWalk_iff.mpr fun _ hi ↦ by simp [p] at hi
  have hs : s(.inl e.1.1, .inr e.1.2) ∈ p.edgeSet := by rw [Walk.mem_edgeSet]; simp [p]
  have hp_pp : I.IsPlusPlusAltPath M p :=
    I.isPlusPlusAltPath_iff.mpr ⟨hp_path, hp_alt, _, hs, I.isPlusPlusSym2_iff.mpr ⟨e, rfl, he⟩⟩
  have hU : I.CloserToU M e p (.inl e.1.1) :=
    I.closerToU_iff.mpr ⟨.nil, isSubwalk_iff.mpr (Or.inl ⟨.nil, p, rfl⟩), by simp⟩
  have hV : I.CloserToV M e p (.inr e.1.2) := by
    refine I.closerToV_iff.mpr ⟨by simp [p], fun hU' ↦ ?_⟩
    obtain ⟨q, _, hnot⟩ := I.closerToU_iff.mp hU'
    exact hnot (Walk.start_mem_support q)
  exact ⟨I.mem_uEven_iff.mpr ⟨_, _, _, e, hp_pp, hs, he, hU⟩,
    I.mem_vEven_iff.mpr ⟨_, _, _, e, hp_pp, hs, he, hV⟩⟩

/-- Sharpness witness on `smiWitness`: for the unpopular matching `smiWitnessUnpopular`, the dual
potential pair `(dualStarU, dualStarV)` fails both the objective identity `∑ y^* = 2 |M|` of
`lem_dual_smi` and minimum `w_M`-vertex-cover optimality `cor_wcover_smi`. -/
theorem smiWitnessUnpopular_sharpness :
    dualCoverObj (smiWitness.dualStarU smiWitnessUnpopular)
        (smiWitness.dualStarV smiWitnessUnpopular) ≠
      2 * (smiWitnessUnpopular.edgeSet.ncard : ℝ) ∧
    ¬ IsMinWVertexCover smiWitness.G (smiWitness.weight smiWitnessUnpopular)
        (smiWitness.dualStarU smiWitnessUnpopular)
        (smiWitness.dualStarV smiWitnessUnpopular) := by
  classical
  have hu0 : Sum.inl (0 : Fin 3) ∉ smiWitnessUnpopular.verts := by simp [smiWitnessUnpopular]
  have hu2 : Sum.inl (2 : Fin 3) ∉ smiWitnessUnpopular.verts := by simp [smiWitnessUnpopular]
  have hv1 : Sum.inr (1 : Fin 3) ∉ smiWitnessUnpopular.verts := by simp [smiWitnessUnpopular]
  have hv2 : Sum.inr (2 : Fin 3) ∉ smiWitnessUnpopular.verts := by simp [smiWitnessUnpopular]
  have h10 : smiWitnessUnpopular.Adj (.inr 0) (.inl 1) := Or.inr ⟨rfl, rfl⟩
  have hmU := smiWitnessUnpopular_isMatching
  have he00 : smiWitness.IsPlusPlusEdge smiWitnessUnpopular
      ⟨(0, 0), by simp [smiWitness, smiWitnessAdj]⟩ :=
    smiWitness.isPlusPlusEdge_iff.mpr ⟨smiWitness.alphaLabel_of_unmatched hmU hu0,
      smiWitness.betaLabel_of_matched_prefers hmU h10
        (by simp [smiWitness, smiWitnessPrefers])⟩
  have he01 : smiWitness.IsPlusPlusEdge smiWitnessUnpopular
      ⟨(0, 1), by simp [smiWitness, smiWitnessAdj]⟩ :=
    smiWitness.isPlusPlusEdge_iff.mpr
      ⟨smiWitness.alphaLabel_of_unmatched hmU hu0, smiWitness.betaLabel_of_unmatched hmU hv1⟩
  have he22 : smiWitness.IsPlusPlusEdge smiWitnessUnpopular
      ⟨(2, 2), by simp [smiWitness, smiWitnessAdj]⟩ :=
    smiWitness.isPlusPlusEdge_iff.mpr
      ⟨smiWitness.alphaLabel_of_unmatched hmU hu2, smiWitness.betaLabel_of_unmatched hmU hv2⟩
  obtain ⟨huE0, hvE0⟩ := mem_uEven_and_vEven_of_isPlusPlusEdge_single he00
  obtain ⟨_, hvE1⟩ := mem_uEven_and_vEven_of_isPlusPlusEdge_single he01
  obtain ⟨huE2, hvE2⟩ := mem_uEven_and_vEven_of_isPlusPlusEdge_single he22
  have hobj_ge : (10 : ℝ) ≤ dualCoverObj (smiWitness.dualStarU smiWitnessUnpopular)
      (smiWitness.dualStarV smiWitnessUnpopular) := by
    rw [dualCoverObj_def, Fin.sum_univ_three, Fin.sum_univ_three,
      smiWitness.dualStarU_of_mem_uEven huE0, smiWitness.dualStarU_of_mem_uEven huE2,
      smiWitness.dualStarV_of_mem_vEven hvE0, smiWitness.dualStarV_of_mem_vEven hvE1,
      smiWitness.dualStarV_of_mem_vEven hvE2]
    linarith [smiWitness.dualStarU_nonneg smiWitnessUnpopular 1]
  have hedge : smiWitnessUnpopular.edgeSet = {s(.inl 1, .inr 0)} := by
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [Subgraph.mem_edgeSet, Set.mem_singleton_iff, smiWitnessUnpopular]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact Sym2.eq_swap
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  have hncard : smiWitnessUnpopular.edgeSet.ncard = 1 := by
    rw [hedge, Set.ncard_singleton]
  refine ⟨by rw [hncard]; norm_num; linarith, fun hmin ↦ ?_⟩
  let yU' : Fin 3 → ℝ := ![2, 2, 2]
  let yV' : Fin 3 → ℝ := ![1, 1, 0]
  have hy' : IsBipartiteMatchingLPDualFeasible smiWitness.G
      (smiWitness.weight smiWitnessUnpopular) yU' yV' := by
    rw [isBipartiteMatchingLPDualFeasible_iff]
    refine ⟨fun u ↦ by fin_cases u <;> norm_num [yU'],
      fun v ↦ by fin_cases v <;> norm_num [yV'], fun ⟨⟨u, v⟩, hadj⟩ ↦ ?_⟩
    rcases (show (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 1) ∨
        (u = 2 ∧ v = 2) by
      simp only [smiWitness, smiWitnessAdj, Fin.ext_iff] at hadj ⊢
      change (u.1 < 2 ∧ v.1 < 2) ∨ (u.1 = 2 ∧ v.1 = 2) at hadj; omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [smiWitness.weight_eq_add, smiWitness.phiLabel_of_unmatched hmU hu0,
        smiWitness.psiLabel_of_matched_prefers hmU h10
          (by simp [smiWitness, smiWitnessPrefers])]
      norm_num [yU', yV']
    · rw [smiWitness.weight_eq_add, smiWitness.phiLabel_of_unmatched hmU hu0,
        smiWitness.psiLabel_of_unmatched hmU hv1]
      norm_num [yU', yV']
    · rw [smiWitness.weight_of_adj h10.symm]
      norm_num [yU', yV']
    · rw [smiWitness.weight_eq_add,
        smiWitness.phiLabel_of_matched_prefers hmU h10.symm
          (by simp [smiWitness, smiWitnessPrefers]),
        smiWitness.psiLabel_of_unmatched hmU hv1]
      norm_num [yU', yV']
    · rw [smiWitness.weight_eq_add, smiWitness.phiLabel_of_unmatched hmU hu2,
        smiWitness.psiLabel_of_unmatched hmU hv2]
      norm_num [yU', yV']
  have hle := (isMinWVertexCover_iff.mp hmin).le_obj hy'
  have hy'_obj : dualCoverObj yU' yV' = 8 := by
    rw [dualCoverObj_def, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [yU', yV']
  linarith

end Witnesses
end StableMatchingIncomplete
end Papers.arxiv_2508_00349
