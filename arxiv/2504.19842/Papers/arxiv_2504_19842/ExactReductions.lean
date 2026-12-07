module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adil Chhabra, Christian Schulz, Bora Uçar,
   Loris Wilwert, "Near-Optimal Minimum Cuts in Hypergraphs at Scale", arXiv:2504.19842,
   https://arxiv.org/abs/2504.19842. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19842.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Hypergraph-Specific Exact Reduction Rules 1–4 (`arXiv:2504.19842`, Section 3.1)

This module formalizes the batch-contraction framework and the four hypergraph-level exact
reduction rules (Rules 1–4) from Chhabra, Schulz, Uçar, and Wilwert, *Near-Optimal Minimum Cuts
in Hypergraphs at Scale* (`arXiv:2504.19842`, `main.tex`, Section 3.1, lines 202–248).
The three graph-edge reduction rules (Rules 5–7) live in
`Papers.arxiv_2504_19842.GraphReductions`, and concrete counterexamples / sharpness witnesses live
in `Papers.arxiv_2504_19842.Counterexamples`.

## Main results

- `exists_rel_split_of_not_cutRespects`, `minCutRespects_contract_minCut`: generic simultaneous
  batch-contraction helpers.
- **Rule 1 (`Singleton`, `main.tex:224-228`)**:
  `singletonRule_cutVal_eq`, `singletonRule_minCut_eq`,
  `applySingletonRule_card_ge_two_and_ne_zero`.
- **Rule 2 (`HeavyEdge`, `main.tex:230-234`)**:
  `heavyEdge_cutVal_ge`, `heavyEdge_contract_minCut`, `heavyEdge_batch_contract_minCut`.
- **Rule 3 (`HeavyOverlap`, `main.tex:236-240`)**:
  `heavyOverlap_cutVal_ge`, `heavyOverlap_contract_minCut`, `heavyOverlap_batch_contract_minCut`.
- **Rule 4 (`NestedSubstructure`,
  `main.tex:242-248`)**:
  `nestedSubstructure_preserves_minCut` (repaired with `H.inc e ⊂ H.verts`, derived from
  `nestedSubstructure_preserves_minCut_of_reachable_ssubset`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2504_19842

/-! ### Batch-contraction helpers -/

section BatchHelper

variable {V W E : Type*}

/-- If `φ : V → W` identifies only pairs in the reflexive-transitive closure of a relation `R`
on `H.verts`, then any cut `A` that fails to respect `φ` must separate some `R`-related pair. -/
theorem exists_rel_split_of_not_cutRespects {H : MultiHypergraph V E} {φ : V → W}
    {R : V → V → Prop} {A : Finset V}
    (hgen : ∀ u ∈ H.verts, ∀ v ∈ H.verts, φ u = φ v → Relation.ReflTransGen R u v)
    (hnot : ¬ CutRespects H φ A) :
    ∃ x y : V, R x y ∧ (x ∈ A ↔ y ∉ A) := by
  classical
  rw [cutRespects_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨u, hu, v, hv, heq, hdiff⟩
  have hrt := hgen u hu v hv heq
  have haux : ∀ {a b : V}, Relation.ReflTransGen R a b → ¬ (a ∈ A ↔ b ∈ A) →
      ∃ x y : V, R x y ∧ (x ∈ A ↔ y ∉ A) := by
    intro a b hab
    induction hab with
    | refl => intro h; exact False.elim (h Iff.rfl)
    | @tail b c hab hbc ih =>
      intro hac
      by_cases hbc_same : b ∈ A ↔ c ∈ A
      · exact ih (fun hab_same ↦ hac (hab_same.trans hbc_same))
      · refine ⟨b, c, hbc, ?_⟩
        tauto
  exact haux hrt (by tauto)

/-- If every minimum cut of value `< lamHat` respects `φ`, then contracting along `φ` preserves
the bound-tight minimum-cut invariant. -/
theorem minCutRespects_contract_minCut {H : MultiHypergraph V E} {ω : E → ℝ} {φ : V → W}
    {lamHat : ℝ} (hV : 2 ≤ #H.verts) (hle : minCut H ω ≤ lamHat)
    (hresp_min : ∀ A, IsNonTrivialCut H A → H.cutVal ω A = minCut H ω →
      minCut H ω < lamHat → CutRespects H φ A) :
    (#(H.contract φ).verts = 1 → minCut H ω = lamHat) ∧
      (2 ≤ #(H.contract φ).verts → min lamHat (minCut (H.contract φ) ω) = minCut H ω) := by
  classical
  rcases eq_or_lt_of_le hle with heq | hlt
  · refine ⟨fun _ ↦ heq, fun h2 ↦ ?_⟩
    rw [heq]
    exact min_eq_left (heq ▸ minCut_le_minCut_contract ω φ h2)
  · obtain ⟨A, hA, hval⟩ := exists_minCut ω hV
    have hresp : CutRespects H φ A := hresp_min A hA hval hlt
    have hA' : IsNonTrivialCut (H.contract φ) (A.image φ) :=
      isNonTrivialCut_image_of_respects hA hresp
    have hV' : 2 ≤ #(H.contract φ).verts := by
      obtain ⟨hsub, ⟨w₁, hw₁⟩, w₂, hw₂V, hw₂A⟩ := isNonTrivialCut_iff.mp hA'
      have hne : w₁ ≠ w₂ := fun h ↦ hw₂A (h ▸ hw₁)
      calc 2 = #({w₁, w₂} : Finset W) := (Finset.card_pair hne).symm
        _ ≤ #(H.contract φ).verts := Finset.card_le_card (by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hsub hw₁
          · rw [Finset.mem_singleton.mp hx]; exact hw₂V)
    refine ⟨fun h1 ↦ False.elim (by omega), fun _ ↦ ?_⟩
    rw [exactContraction_minCut hV' ⟨A, hA, hresp, hval⟩]
    exact min_eq_right (le_of_lt hlt)

end BatchHelper

/-! ### Reduction Rule 1: `Singleton` (`main.tex:224-228`) -/

section Rule1Singleton

variable {V E : Type*}

/-- The set of trivial hyperedges (`|e| ≤ 1` or `ω(e) = 0`) removed by Reduction Rule 1
(`main.tex:225`). -/
noncomputable def singletonRuleEdges (H : MultiHypergraph V E) (ω : E → ℝ) : Finset E :=
  @Finset.filter E (fun e ↦ #(H.inc e) ≤ 1 ∨ ω e = 0) (Classical.decPred _) H.edges

/-- Hypergraph resulting from Reduction Rule 1 (`Singleton`, `main.tex:224-228`). -/
noncomputable def applySingletonRule (H : MultiHypergraph V E) (ω : E → ℝ) : MultiHypergraph V E :=
  H.deleteEdges (singletonRuleEdges H ω)

/-- Vertex set is preserved by Reduction Rule 1. -/
theorem applySingletonRule_verts (H : MultiHypergraph V E) (ω : E → ℝ) :
    (applySingletonRule H ω).verts = H.verts := by
  simp only [applySingletonRule, MultiHypergraph.deleteEdges_verts]

/-- Remaining hyperedges of `applySingletonRule H ω` are a subset of `H.edges`. -/
theorem applySingletonRule_edges_subset (H : MultiHypergraph V E) (ω : E → ℝ) :
    (applySingletonRule H ω).edges ⊆ H.edges := by
  intro e he
  exact (MultiHypergraph.mem_deleteEdges_edges_iff.mp he).1

/-- **Reduction Rule 1 (`Singleton`, `main.tex:224-228`)** — cut-value invariance: removing any
hyperedges with `|e| ≤ 1` or `ω(e) = 0` preserves `H.cutVal ω A` for every subset `A`. -/
theorem singletonRule_cutVal_eq (H : MultiHypergraph V E) (ω : E → ℝ) (A : Finset V) :
    (applySingletonRule H ω).cutVal ω A = H.cutVal ω A := by
  classical
  apply cutVal_deleteEdges_eq_of_trivial
  intro e he
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he |>.2

/-- **Reduction Rule 1 (`Singleton`, `main.tex:224-228`)** — minimum cut invariance:
`λ(applySingletonRule H ω) = λ(H)` whenever `#H.verts ≥ 2`. -/
theorem singletonRule_minCut_eq {H : MultiHypergraph V E} (ω : E → ℝ) (hV : 2 ≤ #H.verts) :
    minCut (applySingletonRule H ω) ω = minCut H ω := by
  classical
  apply minCut_deleteEdges_eq_of_trivial _ _ hV
  intro e he
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he |>.2

/-- After Reduction Rule 1, every remaining hyperedge has size `≥ 2` and nonzero weight. -/
theorem applySingletonRule_card_ge_two_and_ne_zero {H : MultiHypergraph V E} {ω : E → ℝ}
    {e : E} (he : e ∈ (applySingletonRule H ω).edges) :
    2 ≤ #((applySingletonRule H ω).inc e) ∧ ω e ≠ 0 := by
  classical
  rw [applySingletonRule, MultiHypergraph.mem_deleteEdges_edges_iff] at he
  rw [applySingletonRule, MultiHypergraph.deleteEdges_inc_of_notMem he.2]
  have hnot : ¬ (#(H.inc e) ≤ 1 ∨ ω e = 0) := fun h ↦
    he.2 ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he.1, h⟩)
  push Not at hnot
  exact ⟨by omega, hnot.2⟩

end Rule1Singleton

/-! ### Reduction Rule 2: `HeavyEdge` (`main.tex:230-234`) -/

section Rule2HeavyEdge

variable {V W E : Type*}

/-- Any cut separating a hyperedge `e` with `ω(e) ≥ lamHat` has cut value at least `lamHat`. -/
theorem heavyEdge_cutVal_ge {H : MultiHypergraph V E} {ω : E → ℝ}
    (hω : ∀ f ∈ H.edges, 0 ≤ ω f) {e : E} (he : e ∈ H.edges) {lamHat : ℝ} (hheavy : lamHat ≤ ω e)
    {A : Finset V} {u v : V} (hu : u ∈ H.inc e) (hv : v ∈ H.inc e) (hsep : u ∈ A ↔ v ∉ A) :
    lamHat ≤ H.cutVal ω A := by
  have hecut : e ∈ H.cutEdges A := by
    rw [MultiHypergraph.mem_cutEdges_iff]
    by_cases huA : u ∈ A
    · exact ⟨he, ⟨u, hu, huA⟩, ⟨v, hv, hsep.mp huA⟩⟩
    · have hvA : v ∈ A := by tauto
      exact ⟨he, ⟨v, hv, hvA⟩, ⟨u, hu, huA⟩⟩
  rw [H.cutVal_def]
  calc lamHat ≤ ω e := hheavy
    _ = ∑ f ∈ ({e} : Finset E), ω f := (Finset.sum_singleton _ _).symm
    _ ≤ ∑ f ∈ H.cutEdges A, ω f := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.singleton_subset_iff.mpr hecut) (fun f hf _ ↦ hω f (H.cutEdges_subset_edges A hf))

/-- **Reduction Rule 2 (`HeavyEdge`, `main.tex:230-234`)**: Contracting a hyperedge `e ∈ H.edges`
with `|e| ≥ 2` and `ω(e) ≥ lamHat` onto `r ∈ H.inc e` preserves the minimum-cut invariant:
if `#V' = 1`, then `λ(H) = lamHat`; if `#V' ≥ 2`, then `min lamHat (λ(H')) = λ(H)`. -/
theorem heavyEdge_contract_minCut {H : MultiHypergraph V E} {ω : E → ℝ} {lamHat : ℝ}
    (hV : 2 ≤ #H.verts) (hω : ∀ f ∈ H.edges, 0 ≤ ω f) (hle : minCut H ω ≤ lamHat)
    {e : E} (he : e ∈ H.edges) (hheavy : lamHat ≤ ω e)
    {r : V} (hr : r ∈ H.inc e) :
    (#(contractEdge H e r).verts = 1 → minCut H ω = lamHat) ∧
      (2 ≤ #(contractEdge H e r).verts →
        min lamHat (minCut (contractEdge H e r) ω) = minCut H ω) := by
  have hsafe : ∀ A, IsNonTrivialCut H A → ¬ CutRespects H (contractMap (H.inc e) r) A →
      lamHat ≤ H.cutVal ω A := by
    intro A _ hnot
    rw [cutRespects_contractMap_iff (H.inc_subset_verts he) hr] at hnot
    push Not at hnot
    rcases hnot with ⟨u, hu, v, hv, hsep⟩
    exact heavyEdge_cutVal_ge hω he hheavy hu hv (by tauto)
  have hmaster := safeContraction_minCut (φ := contractMap (H.inc e) r) hV hle hsafe
  have hverts : (contractEdge H e r).verts = (H.contract (contractMap (H.inc e) r)).verts := by
    rw [contractEdge_verts, contractSet_eq_contract]
  refine ⟨fun h1 ↦ hmaster.1 (hverts ▸ h1), fun h2 ↦ ?_⟩
  have h2' : 2 ≤ #(contractSet H (H.inc e) r).verts := by
    rw [← contractEdge_verts]; exact h2
  rw [minCut_contractEdge_eq_contractSet ω e r h2', contractSet_eq_contract]
  exact hmaster.2 (hverts ▸ h2)

/-- **Reduction Rule 2 (`HeavyEdge`) — simultaneous batch contraction**: Contracting along any
map `φ` whose fibers are generated by heavy hyperedges (`|e| ≥ 2`, `ω(e) ≥ lamHat`) preserves
the exact minimum-cut invariant. -/
theorem heavyEdge_batch_contract_minCut {H : MultiHypergraph V E} {ω : E → ℝ} {φ : V → W}
    {lamHat : ℝ} (hV : 2 ≤ #H.verts) (hω : ∀ f ∈ H.edges, 0 ≤ ω f) (hle : minCut H ω ≤ lamHat)
    (hgen : ∀ u ∈ H.verts, ∀ v ∈ H.verts, φ u = φ v →
      Relation.ReflTransGen
        (fun x y ↦ ∃ e ∈ H.edges, 2 ≤ #(H.inc e) ∧ lamHat ≤ ω e ∧ x ∈ H.inc e ∧ y ∈ H.inc e)
        u v) :
    (#(H.contract φ).verts = 1 → minCut H ω = lamHat) ∧
      (2 ≤ #(H.contract φ).verts → min lamHat (minCut (H.contract φ) ω) = minCut H ω) := by
  apply safeContraction_minCut hV hle
  intro A _ hnot
  obtain ⟨x, y, ⟨e, he, _, hheavy, hx, hy⟩, hsep⟩ :=
    exists_rel_split_of_not_cutRespects hgen hnot
  exact heavyEdge_cutVal_ge hω he hheavy hx hy hsep

end Rule2HeavyEdge

/-! ### Reduction Rule 3: `HeavyOverlap` (`main.tex:236-240`) -/

section Rule3HeavyOverlap

variable {V W E : Type*}

/-- Overlap `⋂_{e ∈ F} e` of a finite family `F` of hyperedges inside `H.verts` (`main.tex:237`). -/
noncomputable def hyperedgeOverlap (H : MultiHypergraph V E) (F : Finset E) : Finset V :=
  @Finset.filter V (fun v ↦ ∀ e ∈ F, v ∈ H.inc e) (Classical.decPred _) H.verts

/-- Membership characterization of `hyperedgeOverlap`. -/
theorem mem_hyperedgeOverlap_iff {H : MultiHypergraph V E} {F : Finset E} {v : V} :
    v ∈ hyperedgeOverlap H F ↔ v ∈ H.verts ∧ ∀ e ∈ F, v ∈ H.inc e :=
  @Finset.mem_filter _ _ (Classical.decPred _) _ _

/-- `hyperedgeOverlap H F ⊆ H.verts`. -/
theorem hyperedgeOverlap_subset_verts (H : MultiHypergraph V E) (F : Finset E) :
    hyperedgeOverlap H F ⊆ H.verts :=
  fun _ hv ↦ (mem_hyperedgeOverlap_iff.mp hv).1

/-- Any cut separating two vertices of `⋂_{e ∈ F} e` cuts every hyperedge in `F`, hence has cut
value at least `∑_{e ∈ F} ω(e)`. -/
theorem heavyOverlap_cutVal_ge {H : MultiHypergraph V E} {ω : E → ℝ}
    (hω : ∀ e ∈ H.edges, 0 ≤ ω e) {F : Finset E} (hF : F ⊆ H.edges) {lamHat : ℝ}
    (hheavy : lamHat ≤ ∑ e ∈ F, ω e) {A : Finset V} {u v : V}
    (hu : u ∈ hyperedgeOverlap H F) (hv : v ∈ hyperedgeOverlap H F) (hsep : u ∈ A ↔ v ∉ A) :
    lamHat ≤ H.cutVal ω A := by
  have hsub : F ⊆ H.cutEdges A := by
    intro e he
    rw [MultiHypergraph.mem_cutEdges_iff]
    have hue : u ∈ H.inc e := (mem_hyperedgeOverlap_iff.mp hu).2 e he
    have hve : v ∈ H.inc e := (mem_hyperedgeOverlap_iff.mp hv).2 e he
    by_cases huA : u ∈ A
    · exact ⟨hF he, ⟨u, hue, huA⟩, ⟨v, hve, hsep.mp huA⟩⟩
    · have hvA : v ∈ A := by tauto
      exact ⟨hF he, ⟨v, hve, hvA⟩, ⟨u, hue, huA⟩⟩
  rw [H.cutVal_def]
  exact le_trans hheavy (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun e he _ ↦ hω e (H.cutEdges_subset_edges A he)))

/-- **Reduction Rule 3 (`HeavyOverlap`, `main.tex:236-240`)**: Contracting the overlap
`O = ⋂_{e ∈ F} e` of `s ≥ 2` distinct hyperedges with `|O| ≥ 2` and `∑_{e ∈ F} ω(e) ≥ lamHat`
into a single vertex preserves the exact minimum-cut invariant. -/
theorem heavyOverlap_contract_minCut {H : MultiHypergraph V E} {ω : E → ℝ} {lamHat : ℝ}
    (hV : 2 ≤ #H.verts) (hω : ∀ e ∈ H.edges, 0 ≤ ω e) (hle : minCut H ω ≤ lamHat)
    {F : Finset E} (hF : F ⊆ H.edges) (hheavy : lamHat ≤ ∑ e ∈ F, ω e)
    {r : V} (hr : r ∈ hyperedgeOverlap H F) :
    (#(contractSet H (hyperedgeOverlap H F) r).verts = 1 → minCut H ω = lamHat) ∧
      (2 ≤ #(contractSet H (hyperedgeOverlap H F) r).verts →
        min lamHat (minCut (contractSet H (hyperedgeOverlap H F) r) ω) = minCut H ω) := by
  rw [contractSet_eq_contract]
  apply safeContraction_minCut (φ := contractMap (hyperedgeOverlap H F) r) hV hle
  intro A _ hnot
  rw [cutRespects_contractMap_iff (hyperedgeOverlap_subset_verts H F) hr] at hnot
  push Not at hnot
  rcases hnot with ⟨u, hu, v, hv, hsep⟩
  exact heavyOverlap_cutVal_ge hω hF hheavy hu hv (by tauto)

/-- **Reduction Rule 3 (`HeavyOverlap`) — simultaneous batch contraction**: Contracting along any
map `φ` whose fibers are generated by heavy overlaps preserves the exact minimum-cut invariant. -/
theorem heavyOverlap_batch_contract_minCut {H : MultiHypergraph V E} {ω : E → ℝ} {φ : V → W}
    {lamHat : ℝ} (hV : 2 ≤ #H.verts) (hω : ∀ e ∈ H.edges, 0 ≤ ω e) (hle : minCut H ω ≤ lamHat)
    (hgen : ∀ u ∈ H.verts, ∀ v ∈ H.verts, φ u = φ v →
      Relation.ReflTransGen
        (fun x y ↦ ∃ F : Finset E, F ⊆ H.edges ∧ 2 ≤ #F ∧ 2 ≤ #(hyperedgeOverlap H F) ∧
          lamHat ≤ ∑ e ∈ F, ω e ∧ x ∈ hyperedgeOverlap H F ∧ y ∈ hyperedgeOverlap H F)
        u v) :
    (#(H.contract φ).verts = 1 → minCut H ω = lamHat) ∧
      (2 ≤ #(H.contract φ).verts → min lamHat (minCut (H.contract φ) ω) = minCut H ω) := by
  apply safeContraction_minCut hV hle
  intro A _ hnot
  obtain ⟨x, y, ⟨F, hF, _, _, hheavy, hx, hy⟩, hsep⟩ :=
    exists_rel_split_of_not_cutRespects hgen hnot
  exact heavyOverlap_cutVal_ge hω hF hheavy hx hy hsep

end Rule3HeavyOverlap

/-! ### Reduction Rule 4: `NestedSubstructure` (`main.tex:242-248`) -/

section Rule4NestedSubstructure

variable {V E : Type*}

/-- Subhypergraph obtained from `H` by removing all hyperedges `e'` containing `H.inc e`
(`e ⊆ e'`), so every remaining hyperedge satisfies `e ⊈ e'` (`main.tex:243`). -/
noncomputable def nonSupersetSubhypergraph (H : MultiHypergraph V E) (e : E) :
    MultiHypergraph V E :=
  H.deleteEdges (@Finset.filter E (fun e' ↦ H.inc e ⊆ H.inc e') (Classical.decPred _) H.edges)

/-- Membership in `(nonSupersetSubhypergraph H e).edges`. -/
theorem mem_nonSupersetSubhypergraph_edges_iff {H : MultiHypergraph V E} {e e' : E} :
    e' ∈ (nonSupersetSubhypergraph H e).edges ↔ e' ∈ H.edges ∧ ¬ (H.inc e ⊆ H.inc e') := by
  simp only [nonSupersetSubhypergraph, MultiHypergraph.mem_deleteEdges_edges_iff,
    @Finset.mem_filter _ _ (Classical.decPred _)]
  tauto

/-- Incidence of hyperedges surviving in `nonSupersetSubhypergraph H e`. -/
theorem nonSupersetSubhypergraph_inc_of_mem_edges {H : MultiHypergraph V E} {e f : E}
    (hf : f ∈ (nonSupersetSubhypergraph H e).edges) :
    (nonSupersetSubhypergraph H e).inc f = H.inc f :=
  MultiHypergraph.deleteEdges_inc_of_mem_edges hf

/-- The path condition of Reduction Rule 4 (`main.tex:243`): there exists no connected edge path
`P` starting in `U` and reaching a vertex outside `H.inc e` using only hyperedges `e'` with
`e ⊈ e'`. -/
def NoEscapeEdgePath (H : MultiHypergraph V E) (e : E) (U : Finset V) : Prop :=
  ∀ u ∈ U, ∀ v ∈ H.verts, v ∉ H.inc e →
    ¬ ∃ P : List E, IsConnectedEdgePathBetween (nonSupersetSubhypergraph H e) u v P

/-- Characterization of `NoEscapeEdgePath`. -/
theorem noEscapeEdgePath_iff {H : MultiHypergraph V E} {e : E} {U : Finset V} :
    NoEscapeEdgePath H e U ↔
      ∀ u ∈ U, ∀ v ∈ H.verts, v ∉ H.inc e →
        ¬ ∃ P : List E, IsConnectedEdgePathBetween (nonSupersetSubhypergraph H e) u v P := by
  rfl

/-- The set of vertices reachable from `U` in `nonSupersetSubhypergraph H e`. -/
noncomputable def nestedReachableClosure (H : MultiHypergraph V E) (e : E) (U : Finset V) :
    Finset V :=
  @Finset.filter V
    (fun v ↦ ∃ u ∈ U, (nonSupersetSubhypergraph H e).VertReachable u v)
    (Classical.decPred _) H.verts

/-- Membership characterization of `nestedReachableClosure`. -/
theorem mem_nestedReachableClosure_iff {H : MultiHypergraph V E} {e : E} {U : Finset V} {v : V} :
    v ∈ nestedReachableClosure H e U ↔
      v ∈ H.verts ∧ ∃ u ∈ U, (nonSupersetSubhypergraph H e).VertReachable u v :=
  @Finset.mem_filter _ _ (Classical.decPred _) _ _

/-- `U ⊆ nestedReachableClosure H e U` whenever `U ⊆ H.verts`. -/
theorem subset_nestedReachableClosure {H : MultiHypergraph V E} {e : E} {U : Finset V}
    (hU : U ⊆ H.verts) : U ⊆ nestedReachableClosure H e U := by
  intro u hu
  rw [mem_nestedReachableClosure_iff]
  refine ⟨hU hu, u, hu, MultiHypergraph.VertReachable.refl ?_⟩
  simpa only [nonSupersetSubhypergraph, MultiHypergraph.deleteEdges_verts] using hU hu

/-- Under `NoEscapeEdgePath H e U`, the reachable closure `C` stays inside `H.inc e`. -/
theorem nestedReachableClosure_subset_inc {H : MultiHypergraph V E} {e : E} {U : Finset V}
    (hU : U ⊆ H.inc e) (hno : NoEscapeEdgePath H e U) :
    nestedReachableClosure H e U ⊆ H.inc e := by
  intro v hv
  obtain ⟨hvH, u, huU, hreach⟩ := mem_nestedReachableClosure_iff.mp hv
  by_contra hvnot
  have hne : u ≠ v := fun h ↦ hvnot (h ▸ hU huU)
  exact hno u huU v hvH hvnot
    ((exists_isConnectedEdgePath_iff_vertReachable hne).mpr hreach)

/-- Every hyperedge crossing the cut `C = nestedReachableClosure H e U` must contain `H.inc e`. -/
theorem inc_subset_of_mem_cutEdges_nestedReachableClosure {H : MultiHypergraph V E} {e : E}
    {U : Finset V} {f : E} (hf : f ∈ H.cutEdges (nestedReachableClosure H e U)) :
    H.inc e ⊆ H.inc f := by
  rw [MultiHypergraph.mem_cutEdges_iff] at hf
  obtain ⟨hfH, ⟨x, hxf, hxC⟩, ⟨y, hyf, hyC⟩⟩ := hf
  by_contra hnot
  have hf' : f ∈ (nonSupersetSubhypergraph H e).edges :=
    mem_nonSupersetSubhypergraph_edges_iff.mpr ⟨hfH, hnot⟩
  have hinc' : (nonSupersetSubhypergraph H e).inc f = H.inc f :=
    MultiHypergraph.deleteEdges_inc_of_mem_edges hf'
  obtain ⟨_, u, huU, hreach_ux⟩ := mem_nestedReachableClosure_iff.mp hxC
  have hreach_xy : (nonSupersetSubhypergraph H e).VertReachable x y :=
    MultiHypergraph.VertReachable.of_mem_inc hf' (hinc' ▸ hxf) (hinc' ▸ hyf)
  exact hyC (mem_nestedReachableClosure_iff.mpr
    ⟨H.inc_subset_verts hfH hyf, u, huU, hreach_ux.trans hreach_xy⟩)

/-- **Sharp Repaired Reduction Rule 4 (general component form)**: If `U ⊆ H.inc e` is nonempty
and its reachable closure `C` in `H \ {e' | e ⊆ e'}` is a proper subset of `H.verts`, then
contracting `U` onto `r ∈ U` preserves `λ(H') = λ(H)` unconditionally (without requiring any
upper bound `lamHat`). -/
theorem nestedSubstructure_preserves_minCut_of_reachable_ssubset {H : MultiHypergraph V E}
    {ω : E → ℝ} (hV : 2 ≤ #H.verts) (hω : ∀ f ∈ H.edges, 0 ≤ ω f)
    {e : E} (he : e ∈ H.edges) {U : Finset V} (hUne : U.Nonempty) (hUsub : U ⊆ H.inc e)
    {r : V} (hr : r ∈ U) (hC : nestedReachableClosure H e U ⊂ H.verts) :
    2 ≤ #(contractSet H U r).verts ∧ minCut (contractSet H U r) ω = minCut H ω := by
  classical
  have hUverts : U ⊆ H.verts := hUsub.trans (H.inc_subset_verts he)
  let C := nestedReachableClosure H e U
  have hUC : U ⊆ C := subset_nestedReachableClosure hUverts
  obtain ⟨z, hzV, hzC⟩ := Finset.exists_of_ssubset hC
  have hzU : z ∉ U := fun h ↦ hzC (hUC h)
  have hrz : r ≠ z := fun h ↦ hzU (h ▸ hr)
  have hV' : 2 ≤ #(contractSet H U r).verts := by
    have hrV' : r ∈ (contractSet H U r).verts :=
      mem_contractSet_verts_iff.mpr ⟨r, hUverts hr, contractMap_of_mem hr⟩
    have hzV' : z ∈ (contractSet H U r).verts :=
      mem_contractSet_verts_iff.mpr ⟨z, hzV, contractMap_of_notMem hzU⟩
    calc 2 = #({r, z} : Finset V) := (Finset.card_pair hrz).symm
      _ ≤ #(contractSet H U r).verts := Finset.card_le_card (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hrV'
        · rw [Finset.mem_singleton.mp hx]; exact hzV')
  rw [contractSet_eq_contract] at hV' ⊢
  refine ⟨hV', exactContraction_minCut hV' ?_⟩
  obtain ⟨A, hA, hvalA⟩ := exists_minCut ω hV
  by_cases hresp : CutRespects H (contractMap U r) A
  · exact ⟨A, hA, hresp, hvalA⟩
  · -- `A` splits `U`; replace `A` by the cut `C`!
    rw [cutRespects_contractMap_iff hUverts hr] at hresp
    push Not at hresp
    rcases hresp with ⟨u₁, hu₁U, u₂, hu₂U, hsep⟩
    have hCcut : IsNonTrivialCut H C :=
      isNonTrivialCut_iff_nonempty_ssubset.mpr ⟨hUne.mono hUC, hC⟩
    have hCresp : CutRespects H (contractMap U r) C :=
      (cutRespects_contractMap_iff hUverts hr).mpr fun x hx y hy ↦ by
        simp only [hUC hx, hUC hy]
    have hCedges : H.cutEdges C ⊆ H.cutEdges A := by
      intro f hf
      have hef : H.inc e ⊆ H.inc f := inc_subset_of_mem_cutEdges_nestedReachableClosure hf
      have hfH : f ∈ H.edges := H.cutEdges_subset_edges C hf
      have hu₁f : u₁ ∈ H.inc f := hef (hUsub hu₁U)
      have hu₂f : u₂ ∈ H.inc f := hef (hUsub hu₂U)
      rw [MultiHypergraph.mem_cutEdges_iff]
      by_cases h1 : u₁ ∈ A
      · exact ⟨hfH, ⟨u₁, hu₁f, h1⟩, ⟨u₂, hu₂f, by tauto⟩⟩
      · exact ⟨hfH, ⟨u₂, hu₂f, by tauto⟩, ⟨u₁, hu₁f, h1⟩⟩
    have hCleA : H.cutVal ω C ≤ H.cutVal ω A := by
      rw [MultiHypergraph.cutVal_def, MultiHypergraph.cutVal_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hCedges
        (fun f hf _ ↦ hω f (H.cutEdges_subset_edges A hf))
    have hCval : H.cutVal ω C = minCut H ω :=
      le_antisymm (hvalA ▸ hCleA) (minCut_le_cutVal ω hCcut)
    exact ⟨C, hCcut, hCresp, hCval⟩

/-- **Sharp Repaired Reduction Rule 4 (`NestedSubstructure`, `main.tex:242-248`)**: For a proper
hyperedge `e ∈ H.edges` (`H.inc e ⊂ H.verts`) and any nonempty strictly nested vertex subset
`U ⊂ H.inc e` (in particular `U = ⋃_{f ∈ F} f` for strictly nested hyperedges `F`) with no
connected edge path starting in `U` and leaving `H.inc e` via hyperedges not containing `H.inc e`,
contracting `U` into a single vertex preserves `λ(H') = λ(H)` unconditionally. -/
theorem nestedSubstructure_preserves_minCut {H : MultiHypergraph V E} {ω : E → ℝ}
    (hV : 2 ≤ #H.verts) (hω : ∀ f ∈ H.edges, 0 ≤ ω f)
    {e : E} (he : e ∈ H.edges) (he_proper : H.inc e ⊂ H.verts)
    {U : Finset V} (hUne : U.Nonempty) (hUssub : U ⊂ H.inc e) (hno : NoEscapeEdgePath H e U)
    {r : V} (hr : r ∈ U) :
    2 ≤ #(contractSet H U r).verts ∧ minCut (contractSet H U r) ω = minCut H ω := by
  have hCsub : nestedReachableClosure H e U ⊂ H.verts :=
    lt_of_le_of_lt (nestedReachableClosure_subset_inc hUssub.subset hno) he_proper
  exact nestedSubstructure_preserves_minCut_of_reachable_ssubset hV hω he hUne hUssub.subset hr
    hCsub

end Rule4NestedSubstructure

end Papers.arxiv_2504_19842
