module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehul Bafna, Shaghik Amirian, "Computation
   of Graph Polynomials via Tree Decomposition: Theory, Algorithms, and Python Implementation",
   arXiv:2509.16816 (v2), https://arxiv.org/abs/2509.16816. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2509_16816.CompositionOrder

import Mathlib.Tactic.Ring

/-!
# Domination Polynomial via Composition Order

Formalizes Section 4.3 of Bafna and Amirian (`arXiv:2509.16816v2`) under standard Lean axioms,
expressed on the canonical carriers `SimpleGraph.closedNeighborFinset` (`N_G[v]`),
`SimpleGraph.IsDominatingSet`, `SimpleGraph.dominationNumber` (`γ(G)`), and
`SimpleGraph.dominationPolynomial` (`D(G, x)`) from `PaperLib.Combinatorics.Domination.Basic`:

1. **Definition 13 and Lemma 14**: degree-indexed expansion `dominationPolynomial_eq_sum_Icc`,
   dominating-set expansion `dominationPolynomial_eq_sum_dominatingFinsets`, and complement
   domination for non-dominating sets (`isDominatingSet_compl_of_not_isDominatingSet` and
   `isDominatingSet_sdiff_of_not_isDominatingSet`).
2. **Table 7 DP system**: `domAddVertex`, `domDelVertex`, `domAddEdge`, `domAddEdge_mk`,
   `domDPSystem`, and the exactness theorem `runCompDP_domDPSystem` along any valid composition
   order.
3. **Table 8 worked verification on Figure 6**: `fig6_dominationNumber`,
   `fig6_dominationPolynomial`, and `fig6_runCompDP_domination`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_16816

open SimpleGraph Polynomial

section DefinitionsAndLemma14

/-- **Definition 13**: the domination polynomial `D(G, x) = ∑_{j = γ(G)}^{|V|} d_j(G) x^j`,
where `d_j(G)` is the number of dominating sets of `G` of cardinality `j`. -/
theorem dominationPolynomial_eq_sum_Icc {V : Type*} (G : SimpleGraph V) [Fintype V] :
    G.dominationPolynomial =
      ∑ j ∈ Finset.Icc G.dominationNumber (Fintype.card V),
        Polynomial.C (G.dominationCount j : ℤ) * Polynomial.X ^ j :=
  SimpleGraph.dominationPolynomial_def G

/-- **Definition 13 (dominating-set expansion)**: `D(G, x) = ∑_{S} x^{|S|}` over all
dominating sets `S` of `G`. -/
theorem dominationPolynomial_eq_sum_dominatingFinsets {V : Type*} (G : SimpleGraph V) [Fintype V] :
    G.dominationPolynomial = ∑ S ∈ G.dominatingFinsets, Polynomial.X ^ S.card :=
  SimpleGraph.dominationPolynomial_eq_sum_dominatingFinsets G

/-- **Lemma 14**: if `Y ⊆ V` is not dominating in `G`, then `V \ Y` is dominating in `Gᶜ`. -/
theorem isDominatingSet_compl_of_not_isDominatingSet {V : Type*} {G : SimpleGraph V} {Y : Set V}
    (hY : ¬ G.IsDominatingSet Y) : Gᶜ.IsDominatingSet Yᶜ := by
  rw [SimpleGraph.isDominatingSet_iff] at hY ⊢
  push Not at hY
  obtain ⟨u₀, hu₀_not, hu₀_nadj⟩ := hY
  intro v hv
  have hvY : v ∈ Y := Set.notMem_compl_iff.mp hv
  refine ⟨u₀, hu₀_not, ?_⟩
  rw [SimpleGraph.compl_adj]
  exact ⟨fun h ↦ hu₀_not (h ▸ hvY), fun h ↦ hu₀_nadj v hvY h.symm⟩

/-- **Lemma 14 (`Finset` form)**: if `Y : Finset V` is not dominating in `G`, then `Finset.univ \ Y`
is dominating in `Gᶜ`. -/
theorem isDominatingSet_sdiff_of_not_isDominatingSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Y : Finset V} (hY : ¬ G.IsDominatingSet (Y : Set V)) :
    Gᶜ.IsDominatingSet ((Finset.univ \ Y : Finset V) : Set V) := by
  rw [Finset.coe_sdiff, Finset.coe_univ, ← Set.compl_eq_univ_sdiff]
  exact isDominatingSet_compl_of_not_isDominatingSet hY

end DefinitionsAndLemma14

section Table7System

/-- **Table 7 (`+v`)**: vertex-addition map `δ_v` for the domination polynomial. -/
noncomputable def domAddVertex {V : Type*} [DecidableEq V] (v : V)
    (st : Finset V × Finset V × Finset V) (f : Polynomial ℤ) :
    List ((Finset V × Finset V × Finset V) × Polynomial ℤ) :=
  [((insert v st.1, st.2.1, st.2.2), f), ((st.1, st.2.1, insert v st.2.2), Polynomial.X * f)]

@[simp]
theorem domAddVertex_apply {V : Type*} [DecidableEq V] (v : V)
    (st : Finset V × Finset V × Finset V) (f : Polynomial ℤ) :
    domAddVertex v st f =
      [((insert v st.1, st.2.1, st.2.2), f),
       ((st.1, st.2.1, insert v st.2.2), Polynomial.X * f)] := by
  rfl

/-- **Table 7 (`-v`)**: vertex-deletion map `η_v` for the domination polynomial. -/
def domDelVertex {V : Type*} [DecidableEq V] (v : V)
    (st : Finset V × Finset V × Finset V) (f : Polynomial ℤ) :
    List ((Finset V × Finset V × Finset V) × Polynomial ℤ) :=
  if v ∉ st.1 then [((st.1, st.2.1.erase v, st.2.2.erase v), f)] else []

@[simp]
theorem domDelVertex_apply {V : Type*} [DecidableEq V] (v : V)
    (st : Finset V × Finset V × Finset V) (f : Polynomial ℤ) :
    domDelVertex v st f =
      if v ∉ st.1 then [((st.1, st.2.1.erase v, st.2.2.erase v), f)] else [] := by
  rfl

private def domAddEdgePair {V : Type*} [DecidableEq V] (u v : V)
    (st : Finset V × Finset V × Finset V) (f : Polynomial ℤ) :
    List ((Finset V × Finset V × Finset V) × Polynomial ℤ) :=
  if (v ∈ st.2.2 ∧ u ∈ st.1) ∧ (u ∈ st.2.2 ∧ v ∈ st.1) then
    [((st.1 \ {u, v}, st.2.1 ∪ {u, v}, st.2.2), f)]
  else if v ∈ st.2.2 ∧ u ∈ st.1 then
    [((st.1.erase u, insert u st.2.1, st.2.2), f)]
  else if u ∈ st.2.2 ∧ v ∈ st.1 then
    [((st.1.erase v, insert v st.2.1, st.2.2), f)]
  else
    [(st, f)]

private lemma domAddEdgePair_symm {V : Type*} [DecidableEq V] (u v : V)
    (st : Finset V × Finset V × Finset V) (f : Polynomial ℤ) :
    domAddEdgePair u v st f = domAddEdgePair v u st f := by
  simp only [domAddEdgePair, Finset.pair_comm u v]
  by_cases h1 : v ∈ st.2.2 ∧ u ∈ st.1 <;> by_cases h2 : u ∈ st.2.2 ∧ v ∈ st.1 <;>
    simp [h1, h2]

/-- **Table 7 (`e`)**: edge-insertion map `β_e` for the domination polynomial. -/
def domAddEdge {V : Type*} [DecidableEq V] (e : Sym2 V)
    (st : Finset V × Finset V × Finset V) (f : Polynomial ℤ) :
    List ((Finset V × Finset V × Finset V) × Polynomial ℤ) :=
  Sym2.lift ⟨fun u v ↦ domAddEdgePair u v st f, fun u v ↦ domAddEdgePair_symm u v st f⟩ e

/-- Explicit expansion of `domAddEdge s(u, v)` when the uncovered set `st.1` and the dominating
set `st.2.2` are disjoint. -/
theorem domAddEdge_mk {V : Type*} [DecidableEq V] (u v : V)
    (st : Finset V × Finset V × Finset V) (f : Polynomial ℤ) (hdisj : Disjoint st.1 st.2.2) :
    domAddEdge s(u, v) st f =
      if v ∈ st.2.2 ∧ u ∈ st.1 then [((st.1.erase u, insert u st.2.1, st.2.2), f)]
      else if u ∈ st.2.2 ∧ v ∈ st.1 then [((st.1.erase v, insert v st.2.1, st.2.2), f)]
      else [(st, f)] := by
  change domAddEdgePair u v st f = _
  simp only [domAddEdgePair]
  have hnot : ¬ ((v ∈ st.2.2 ∧ u ∈ st.1) ∧ (u ∈ st.2.2 ∧ v ∈ st.1)) := by
    rintro ⟨⟨_, huD⟩, ⟨huF, _⟩⟩
    exact Finset.disjoint_left.mp hdisj huD huF
  simp [hnot]

/-- **Table 7**: composition-order DP system computing the domination polynomial `D(G, x)`. -/
noncomputable def domDPSystem (V : Type*) [DecidableEq V] :
    CompDPSystem V (Finset V × Finset V × Finset V) (Polynomial ℤ) where
  init := Finsupp.single (∅, ∅, ∅) 1
  addVertex := domAddVertex
  delVertex := domDelVertex
  addEdge := domAddEdge

@[simp]
theorem domDPSystem_init {V : Type*} [DecidableEq V] :
    (domDPSystem V).init = Finsupp.single (∅, ∅, ∅) 1 := by
  rfl

@[simp]
theorem domDPSystem_addVertex {V : Type*} [DecidableEq V] (v : V) :
    (domDPSystem V).addVertex v = domAddVertex v := by
  rfl

@[simp]
theorem domDPSystem_delVertex {V : Type*} [DecidableEq V] (v : V) :
    (domDPSystem V).delVertex v = domDelVertex v := by
  rfl

@[simp]
theorem domDPSystem_addEdge {V : Type*} [DecidableEq V] (e : Sym2 V) :
    (domDPSystem V).addEdge e = domAddEdge e := by
  rfl

end Table7System

section DPCorrectness

private def IsAliveDom {V : Type*} [DecidableEq V]
    (st : CompTrace V) (S : Finset V) : Prop :=
  ∀ v ∈ st.seenVerts \ st.activeBag, v ∈ S ∨ ∃ w ∈ S, s(w, v) ∈ st.seenEdges

private instance decidablePredIsAliveDom {V : Type*} [DecidableEq V]
    (st : CompTrace V) : DecidablePred (IsAliveDom st) :=
  fun S ↦ inferInstanceAs
    (Decidable (∀ v ∈ st.seenVerts \ st.activeBag, v ∈ S ∨ ∃ w ∈ S, s(w, v) ∈ st.seenEdges))

private def domState {V : Type*} [Fintype V] [DecidableEq V]
    (st : CompTrace V) (S : Finset V) : Finset V × Finset V × Finset V :=
  let B := st.activeBag
  ((B \ S).filter (fun u ↦ ∀ w ∈ S, s(w, u) ∉ st.seenEdges),
   (B \ S).filter (fun u ↦ ∃ w ∈ S, s(w, u) ∈ st.seenEdges),
   B ∩ S)

private lemma domState_disjoint_DF {V : Type*} [Fintype V] [DecidableEq V]
    (st : CompTrace V) (S : Finset V) :
    Disjoint (domState st S).1 (domState st S).2.2 := by
  rw [Finset.disjoint_left]
  intro u huD huF
  simp only [domState, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter] at huD huF
  exact huD.1.2 huF.2

private noncomputable def domPrefixTable {V : Type*} [Fintype V] [DecidableEq V]
    (st : CompTrace V) : (Finset V × Finset V × Finset V) →₀ Polynomial ℤ :=
  ∑ S ∈ st.seenVerts.powerset,
    if IsAliveDom st S then Finsupp.single (domState st S) (Polynomial.X ^ S.card) else 0

private lemma domDPSystem_step_addVertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {st : CompTrace V} {v : V} {rem : List (CompToken V)}
    (hp : ValidPrefix G st (.addVertex v :: rem)) :
    stepDPTable (domDPSystem V |>.addVertex v) (domPrefixTable st) =
      domPrefixTable (stepCompTrace st (.addVertex v)) := by
  classical
  have hv_not_seen : v ∉ st.seenVerts := (hp.step).2
  have hv_not_act : v ∉ st.activeBag := fun h ↦ hv_not_seen (hp.active_sub_seen h)
  have hno_edge : ∀ w : V, s(w, v) ∉ st.seenEdges := fun w he ↦
    hv_not_seen (hp.edges_sub_seen _ he v (Sym2.mem_mk_right w v))
  have hsdiff_eq : insert v st.seenVerts \ insert v st.activeBag = st.seenVerts \ st.activeBag := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
    by_cases hzv : z = v
    · subst hzv; simp [hv_not_seen]
    · simp [hzv]
  change stepDPTable (domAddVertex v) (domPrefixTable st) = _
  rw [domPrefixTable, stepDPTable_sum (domAddVertex v) (fun _ ↦ by simp)
    (fun y f₁ f₂ ↦ by
      simp only [domAddVertex_apply, mul_add, Finsupp.single_add, mergePairs_cons, mergePairs_nil,
        add_zero]; ac_rfl),
    domPrefixTable, stepCompTrace_addVertex, sum_powerset_insert st.seenVerts v hv_not_seen]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hv_not_S : v ∉ S := fun h ↦ hv_not_seen (Finset.mem_powerset.mp hS h)
  have halive1 : IsAliveDom ⟨insert v st.seenVerts, insert v st.activeBag, st.seenEdges⟩ S ↔
      IsAliveDom st S := by simp [IsAliveDom, hsdiff_eq]
  have halive2 :
      IsAliveDom ⟨insert v st.seenVerts, insert v st.activeBag, st.seenEdges⟩ (insert v S) ↔
      IsAliveDom st S := by
    simp only [IsAliveDom, hsdiff_eq, Finset.mem_insert]
    refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
    · rcases h u hu with (rfl | huS) | ⟨w, rfl | hwS, hedge⟩
      · exact absurd (Finset.mem_sdiff.mp hu).1 hv_not_seen
      · exact Or.inl huS
      · exact absurd (Sym2.eq_swap ▸ hedge) (hno_edge u)
      · exact Or.inr ⟨w, hwS, hedge⟩
    · rcases h u hu with huS | ⟨w, hwS, hedge⟩
      · exact Or.inl (Or.inr huS)
      · exact Or.inr ⟨w, Or.inr hwS, hedge⟩
  have hst1 : domState ⟨insert v st.seenVerts, insert v st.activeBag, st.seenEdges⟩ S =
      (insert v (domState st S).1, (domState st S).2.1, (domState st S).2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext z; simp only [domState, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
      by_cases hzv : z = v <;> simp [hzv, hv_not_S, hno_edge]
    · ext z; simp only [domState, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
      by_cases hzv : z = v <;> simp [hzv, hno_edge]
    · ext z; simp only [domState, Finset.mem_inter, Finset.mem_insert]
      by_cases hzv : z = v <;> simp [hzv, hv_not_S]
  have hst2 : domState ⟨insert v st.seenVerts, insert v st.activeBag, st.seenEdges⟩ (insert v S) =
      ((domState st S).1, (domState st S).2.1, insert v (domState st S).2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext z; simp only [domState, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
      by_cases hzv : z = v
      · subst hzv; simp [hv_not_act]
      · simp only [hzv, false_or]
        refine ⟨fun ⟨h, hno⟩ ↦ ⟨h, fun w hw ↦ hno w (Or.inr hw)⟩, fun ⟨h, hno⟩ ↦ ⟨h, fun w hw ↦ ?_⟩⟩
        rcases hw with rfl | hwS
        · exact Sym2.eq_swap ▸ hno_edge z
        · exact hno w hwS
    · ext z; simp only [domState, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
      by_cases hzv : z = v
      · subst hzv; simp [hv_not_act]
      · simp only [hzv, false_or]
        refine ⟨fun ⟨h, w, hw, hedge⟩ ↦ ⟨h, w, ?_, hedge⟩,
          fun ⟨h, w, hw, hedge⟩ ↦ ⟨h, w, Or.inr hw, hedge⟩⟩
        rcases hw with rfl | hwS
        · exact absurd (Sym2.eq_swap ▸ hedge) (hno_edge z)
        · exact hwS
    · ext z; simp only [domState, Finset.mem_inter, Finset.mem_insert]
      by_cases hzv : z = v <;> simp [hzv]
  by_cases ha : IsAliveDom st S
  · have ha1 := halive1.mpr ha; have ha2 := halive2.mpr ha
    simp only [ha, ↓reduceIte, ha1, ha2]
    rw [stepDPTable_single (domAddVertex v) (fun _ ↦ by simp)]
    simp [hst1, hst2, Finset.card_insert_of_notMem hv_not_S, pow_succ']
  · have ha1 : ¬ IsAliveDom ⟨insert v st.seenVerts, insert v st.activeBag, st.seenEdges⟩ S :=
      fun h ↦ ha (halive1.mp h)
    have ha2 :
        ¬ IsAliveDom ⟨insert v st.seenVerts, insert v st.activeBag, st.seenEdges⟩ (insert v S) :=
      fun h ↦ ha (halive2.mp h)
    simp only [ha, ↓reduceIte, ha1, ha2, add_zero]
    rw [stepDPTable_eq_sum]
    exact Finsupp.sum_zero_index

private lemma domDPSystem_step_delVertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {st : CompTrace V} {v : V} {rem : List (CompToken V)}
    (hp : ValidPrefix G st (.delVertex v :: rem)) :
    stepDPTable (domDPSystem V |>.delVertex v) (domPrefixTable st) =
      domPrefixTable (stepCompTrace st (.delVertex v)) := by
  classical
  have hv_act : v ∈ st.activeBag := (hp.step).2.1
  have hv_seen : v ∈ st.seenVerts := hp.active_sub_seen hv_act
  have hsdiff_eq :
      st.seenVerts \ st.activeBag.erase v = insert v (st.seenVerts \ st.activeBag) := by
    ext u; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    by_cases huv : u = v
    · subst huv; simp [hv_seen, hv_act]
    · simp [huv]
  change stepDPTable (domDelVertex v) (domPrefixTable st) = _
  rw [domPrefixTable, stepDPTable_sum (domDelVertex v)
    (fun y ↦ by simp only [domDelVertex_apply]; split_ifs <;> simp)
    (fun y f₁ f₂ ↦ by
      by_cases hy : v ∉ y.1
      · simp [hy, Finsupp.single_add]
      · simp [hy]),
    domPrefixTable, stepCompTrace_delVertex]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hv_not_D_iff : v ∉ (domState st S).1 ↔ v ∈ S ∨ ∃ w ∈ S, s(w, v) ∈ st.seenEdges := by
    simp only [domState, Finset.mem_filter, Finset.mem_sdiff, hv_act, true_and]; push Not; tauto
  have halive_iff :
      IsAliveDom ⟨st.seenVerts, st.activeBag.erase v, st.seenEdges⟩ S ↔
      IsAliveDom st S ∧ v ∉ (domState st S).1 := by
    simp only [IsAliveDom, hsdiff_eq, Finset.mem_insert, hv_not_D_iff]
    refine ⟨fun h ↦ ⟨fun u hu ↦ h u (Or.inr hu), h v (Or.inl rfl)⟩,
      fun ⟨h1, h2⟩ u hu ↦ ?_⟩
    rcases hu with rfl | hu'
    · exact h2
    · exact h1 u hu'
  by_cases ha : IsAliveDom st S
  · simp only [ha, ↓reduceIte]
    rw [stepDPTable_single (domDelVertex v)
      (fun y ↦ by simp only [domDelVertex_apply]; split_ifs <;> simp)]
    by_cases hvD : v ∈ (domState st S).1
    · have ha' : ¬ IsAliveDom ⟨st.seenVerts, st.activeBag.erase v, st.seenEdges⟩ S :=
        fun h ↦ (halive_iff.mp h).2 hvD
      simp [hvD, ha']
    · have ha' : IsAliveDom ⟨st.seenVerts, st.activeBag.erase v, st.seenEdges⟩ S :=
        halive_iff.mpr ⟨ha, hvD⟩
      simp only [domDelVertex_apply, hvD, not_false_eq_true, ↓reduceIte, mergePairs_cons,
        mergePairs_nil, add_zero, ha']
      congr 1; refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext u; simp only [domState, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
        by_cases huv : u = v
        · subst huv
          have hLHS : ¬ ((u ∈ st.activeBag ∧ u ∉ S) ∧ ∀ w ∈ S, s(w, u) ∉ st.seenEdges) := by
            simpa [domState] using hvD
          simp [hLHS]
        · simp [huv]
      · ext u; simp only [domState, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
        by_cases huv : u = v <;> simp [huv]
      · ext u; simp only [domState, Finset.mem_inter, Finset.mem_erase]
        by_cases huv : u = v <;> simp [huv]
  · have ha' : ¬ IsAliveDom ⟨st.seenVerts, st.activeBag.erase v, st.seenEdges⟩ S :=
      fun h ↦ ha (halive_iff.mp h).1
    simp only [ha, ↓reduceIte, ha']; rw [stepDPTable_eq_sum]; exact Finsupp.sum_zero_index

private lemma domState_insert_edge_one {V : Type*} [Fintype V] [DecidableEq V]
    (st : CompTrace V) (S : Finset V) (u v : V)
    (hu_act : u ∈ st.activeBag) (hvS : v ∈ S)
    (huD : u ∉ S ∧ ∀ w ∈ S, s(w, u) ∉ st.seenEdges) :
    domState ⟨st.seenVerts, st.activeBag, insert s(u, v) st.seenEdges⟩ S =
      ((domState st S).1.erase u, insert u (domState st S).2.1, (domState st S).2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · ext z; simp only [domState, Finset.mem_erase, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_insert]
    by_cases hzu : z = u
    · rw [hzu]
      simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_and, not_forall, not_not]
      intro _; exact ⟨v, hvS, Or.inl Sym2.eq_swap⟩
    · simp only [hzu, ne_eq, not_false_eq_true, true_and]
      refine ⟨fun ⟨hz, hno⟩ ↦ ⟨hz, fun w hw h ↦
          hno w hw (Or.inr (a := s(w, z) = s(u, v)) h)⟩,
        fun ⟨hz, hno⟩ ↦ ⟨hz, fun w hw hedge ↦ ?_⟩⟩
      rcases hedge with hedge | hedge
      · rcases Sym2.eq_iff.mp hedge with ⟨_, hzv⟩ | ⟨_, hzu'⟩
        · exact absurd (hzv ▸ hvS) hz.2
        · exact absurd hzu' hzu
      · exact hno w hw hedge
  · ext z; simp only [domState, Finset.mem_insert, Finset.mem_filter, Finset.mem_sdiff]
    by_cases hzu : z = u
    · rw [hzu]; simp only [true_or, hu_act, huD.1, not_false_eq_true, and_self, true_and]
      exact iff_true_intro ⟨v, hvS, Or.inl Sym2.eq_swap⟩
    · simp only [hzu, false_or]
      refine ⟨fun ⟨hz, w, hw, hedge⟩ ↦ ?_,
        fun ⟨hz, w, hw, hedge⟩ ↦ ⟨hz, w, hw, Or.inr (a := s(w, z) = s(u, v)) hedge⟩⟩
      rcases hedge with hedge | hedge
      · rcases Sym2.eq_iff.mp hedge with ⟨_, hzv⟩ | ⟨_, hzu'⟩
        · exact absurd (hzv ▸ hvS) hz.2
        · exact absurd hzu' hzu
      · exact ⟨hz, w, hw, hedge⟩

private lemma domDPSystem_step_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {st : CompTrace V} {e : Sym2 V}
    {rem : List (CompToken V)} (hp : ValidPrefix G st (.addEdge e :: rem)) :
    stepDPTable (domDPSystem V |>.addEdge e) (domPrefixTable st) =
      domPrefixTable (stepCompTrace st (.addEdge e)) := by
  classical
  obtain ⟨_, _, _, he_act⟩ := hp.step
  induction e using Sym2.ind with
  | h u v =>
    have hu_act : u ∈ st.activeBag := he_act u (Sym2.mem_mk_left u v)
    have hv_act : v ∈ st.activeBag := he_act v (Sym2.mem_mk_right u v)
    have hstep_eq : domAddEdge s(u, v) = domAddEdgePair u v := rfl
    change stepDPTable (domAddEdge s(u, v)) (domPrefixTable st) = _
    rw [hstep_eq, domPrefixTable, stepDPTable_sum (domAddEdgePair u v)
      (fun y ↦ by simp only [domAddEdgePair]; split_ifs <;> simp)
      (fun y f₁ f₂ ↦ by simp only [domAddEdgePair]; split_ifs <;> simp [Finsupp.single_add]),
      domPrefixTable, stepCompTrace_addEdge]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have halive_iff :
        IsAliveDom ⟨st.seenVerts, st.activeBag, insert s(u, v) st.seenEdges⟩ S ↔
        IsAliveDom st S := by
      simp only [IsAliveDom, Finset.mem_insert]
      refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
      · rcases h z hz with hzS | ⟨w, hw, hedge | hedge⟩
        · exact Or.inl hzS
        · have hz_not_act : z ∉ st.activeBag := (Finset.mem_sdiff.mp hz).2
          rcases Sym2.eq_iff.mp hedge with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact absurd hv_act hz_not_act
          · exact absurd hu_act hz_not_act
        · exact Or.inr ⟨w, hw, hedge⟩
      · rcases h z hz with hzS | ⟨w, hw, hedge⟩
        · exact Or.inl hzS
        · exact Or.inr ⟨w, hw, Or.inr hedge⟩
    by_cases ha : IsAliveDom st S
    · have ha' := halive_iff.mpr ha; simp only [ha, ↓reduceIte, ha']
      rw [stepDPTable_single (domAddEdgePair u v)
        (fun y ↦ by simp only [domAddEdgePair]; split_ifs <;> simp), ← hstep_eq,
        domAddEdge_mk u v (domState st S) (Polynomial.X ^ S.card) (domState_disjoint_DF st S)]
      have hvF_iff : v ∈ (domState st S).2.2 ↔ v ∈ S := by simp [domState, hv_act]
      have huF_iff : u ∈ (domState st S).2.2 ↔ u ∈ S := by simp [domState, hu_act]
      have huD_iff : u ∈ (domState st S).1 ↔ u ∉ S ∧ ∀ w ∈ S, s(w, u) ∉ st.seenEdges := by
        simp [domState, hu_act]
      have hvD_iff : v ∈ (domState st S).1 ↔ v ∉ S ∧ ∀ w ∈ S, s(w, v) ∉ st.seenEdges := by
        simp [domState, hv_act]
      split_ifs with h1 h2
      · rw [hvF_iff, huD_iff] at h1; simp only [mergePairs_cons, mergePairs_nil, add_zero]
        exact congrArg (Finsupp.single · (Polynomial.X ^ S.card))
          (domState_insert_edge_one st S u v hu_act h1.1 h1.2).symm
      · rw [huF_iff, hvD_iff] at h2; simp only [mergePairs_cons, mergePairs_nil, add_zero]
        have hins_comm : insert s(u, v) st.seenEdges = insert s(v, u) st.seenEdges := by
          rw [Sym2.eq_swap]
        rw [hins_comm]
        exact congrArg (Finsupp.single · (Polynomial.X ^ S.card))
          (domState_insert_edge_one st S v u hv_act h2.1 h2.2).symm
      · rw [hvF_iff, huD_iff] at h1; rw [huF_iff, hvD_iff] at h2
        simp only [mergePairs_cons, mergePairs_nil, add_zero]
        congr 1; refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · ext z; simp only [domState, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
          refine ⟨fun ⟨hz, hno⟩ ↦ ⟨hz, fun w hw ↦ ?_⟩,
            fun ⟨hz, hno⟩ ↦ ⟨hz, fun w hw h ↦ hno w hw (Or.inr h)⟩⟩
          rintro (hedge | hedge)
          · rcases Sym2.eq_iff.mp hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h2 ⟨hw, hz.2, hno⟩
            · exact h1 ⟨hw, hz.2, hno⟩
          · exact hno w hw hedge
        · ext z; simp only [domState, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
          refine ⟨fun ⟨hz, w, hw, hedge⟩ ↦ ⟨hz, w, hw, Or.inr hedge⟩,
            fun ⟨hz, w, hw, hedge⟩ ↦ ?_⟩
          rcases hedge with hedge | hedge
          · rcases Sym2.eq_iff.mp hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · by_cases hall : ∀ w' ∈ S, s(w', z) ∉ st.seenEdges
              · exact False.elim (h2 ⟨hw, hz.2, hall⟩)
              · push Not at hall; obtain ⟨w', hw', hedge'⟩ := hall; exact ⟨hz, w', hw', hedge'⟩
            · by_cases hall : ∀ w' ∈ S, s(w', z) ∉ st.seenEdges
              · exact False.elim (h1 ⟨hw, hz.2, hall⟩)
              · push Not at hall; obtain ⟨w', hw', hedge'⟩ := hall; exact ⟨hz, w', hw', hedge'⟩
          · exact ⟨hz, w, hw, hedge⟩
    · have ha' : ¬ IsAliveDom ⟨st.seenVerts, st.activeBag, insert s(u, v) st.seenEdges⟩ S :=
        fun h ↦ ha (halive_iff.mp h)
      simp only [ha, ↓reduceIte, ha']; rw [stepDPTable_eq_sum]; exact Finsupp.sum_zero_index

private lemma finsupp_sum_apply {α ι R : Type*} [AddCommMonoid R]
    (s : Finset α) (g : α → ι →₀ R) (x : ι) : (∑ a ∈ s, g a) x = ∑ a ∈ s, g a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- **Table 7 DP correctness**: for any composition order `ord` of a finite simple graph `G`,
executing `domDPSystem` along `ord` yields the domination polynomial `D(G, x)` at `(∅, ∅, ∅)`. -/
theorem runCompDP_domDPSystem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ord : List (CompToken V)}
    (hord : IsCompositionOrder G ord) :
    (runCompDP (domDPSystem V) ord) (∅, ∅, ∅) = G.dominationPolynomial := by
  have hinit : domPrefixTable (⟨∅, ∅, ∅⟩ : CompTrace V) = (domDPSystem V).init := by
    have halive0 : IsAliveDom (⟨∅, ∅, ∅⟩ : CompTrace V) ∅ := by simp [IsAliveDom]
    simp [domPrefixTable, halive0, domState]
  obtain ⟨st, hfinal, hrun⟩ := runCompDP_fold (domDPSystem V) domPrefixTable hinit
    (fun {G'} _ {st'} {tok} {rem} hp ↦ by
      cases tok with
      | addVertex v => exact domDPSystem_step_addVertex hp
      | delVertex v => exact domDPSystem_step_delVertex hp
      | addEdge e => exact domDPSystem_step_addEdge hp)
    hord
  obtain ⟨hseen, hact, hedges⟩ := hfinal.final_eq
  rw [hrun, domPrefixTable, finsupp_sum_apply,
    SimpleGraph.dominationPolynomial_eq_sum_dominatingFinsets]
  have halive : ∀ S : Finset V, IsAliveDom st S ↔ G.IsDominatingSet (S : Set V) := by
    intro S
    rw [SimpleGraph.isDominatingSet_iff]
    simp only [IsAliveDom, hseen, hact, hedges, Finset.sdiff_empty, Finset.mem_univ,
      forall_true_left,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_coe]
    refine ⟨fun h u hu ↦ ?_, fun h v ↦ ?_⟩
    · rcases h u with huS | ⟨w, hwS, hadj⟩
      · exact absurd huS hu
      · exact ⟨w, hwS, hadj.symm⟩
    · by_cases hvS : v ∈ S
      · exact Or.inl hvS
      · obtain ⟨w, hwS, hadj⟩ := h v hvS
        exact Or.inr ⟨w, hwS, hadj.symm⟩
  have hfilt : st.seenVerts.powerset.filter (IsAliveDom st) = G.dominatingFinsets := by
    ext S; simp [hseen, halive, SimpleGraph.mem_dominatingFinsets]
  have hsum_eq :
      (∑ S ∈ st.seenVerts.powerset,
        (if IsAliveDom st S then Finsupp.single (domState st S) (Polynomial.X ^ S.card)
          else (0 : (Finset V × Finset V × Finset V) →₀ Polynomial ℤ)) (∅, ∅, ∅)) =
      ∑ S ∈ st.seenVerts.powerset, if IsAliveDom st S then Polynomial.X ^ S.card else 0 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hst : domState st S = (∅, ∅, ∅) := by simp [domState, hact]
    by_cases ha : IsAliveDom st S
    · simp only [ha, ↓reduceIte, hst]; exact Finsupp.single_eq_same
    · simp only [ha, ↓reduceIte]; rfl
  rw [hsum_eq, ← Finset.sum_filter, hfilt]

end DPCorrectness

section WorkedExampleFig6

private lemma fig6Graph_adj_iff (u v : Fin 6) :
    fig6Graph.Adj u v ↔ s(u, v) ∈ fig6CompOrder.filterMap CompToken.toEdge? := by
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, ← Finset.mem_toList,
    ← ((isCompositionOrder_iff fig6Graph fig6CompOrder).mp fig6_isCompositionOrder).1.mem_iff]

private def isDomFig6 (S : Finset (Fin 6)) : Bool :=
  (List.finRange 6).all fun v ↦
    v ∈ S || (List.finRange 6).any fun u ↦
      decide (u ∈ S ∧ s(u, v) ∈ fig6CompOrder.filterMap CompToken.toEdge?)

private lemma isDominatingSet_fig6_iff (S : Finset (Fin 6)) :
    fig6Graph.IsDominatingSet (S : Set (Fin 6)) ↔ isDomFig6 S = true := by
  rw [SimpleGraph.isDominatingSet_iff]
  simp only [isDomFig6, fig6Graph_adj_iff, Finset.mem_coe, List.all_eq_true, List.mem_finRange,
    Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, forall_true_left, true_and]
  refine ⟨fun h v ↦ ?_, fun h v hv ↦ ?_⟩
  · by_cases hvS : v ∈ S
    · exact Or.inl hvS
    · obtain ⟨u, huS, hadj⟩ := h v hvS
      exact Or.inr ⟨u, huS, Sym2.eq_swap ▸ hadj⟩
  · rcases h v with hvS | ⟨u, huS, hadj⟩
    · exact absurd hvS hv
    · exact ⟨u, huS, Sym2.eq_swap ▸ hadj⟩

/-- **Section 4.3 worked example (`dominationNumber`)**: the 6-vertex graph of Figure 6 has
domination number `γ(G) = 2`. -/
theorem fig6_dominationNumber : fig6Graph.dominationNumber = 2 := by
  apply le_antisymm
  · exact SimpleGraph.dominationNumber_le_of_isDominatingSet
      ((isDominatingSet_fig6_iff {0, 3}).mpr (by decide))
  · obtain ⟨S, hS_dom, hS_card⟩ :=
      SimpleGraph.exists_isDominatingSet_card_eq_dominationNumber fig6Graph
    suffices h : 2 ≤ S.card from hS_card ▸ h
    have hS' : isDomFig6 S = true := (isDominatingSet_fig6_iff S).mp hS_dom
    clear hS_dom hS_card
    revert S
    decide

/-- **Section 4.3 worked example (`dominationPolynomial`)**:
`D(fig6Graph, x) = 9x^2 + 18x^3 + 15x^4 + 6x^5 + x^6`. -/
theorem fig6_dominationPolynomial :
    fig6Graph.dominationPolynomial =
      9 * Polynomial.X ^ 2 + 18 * Polynomial.X ^ 3 + 15 * Polynomial.X ^ 4 +
        6 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  rw [SimpleGraph.dominationPolynomial_eq_sum_dominatingFinsets]
  have hfilt : fig6Graph.dominatingFinsets =
      (Finset.univ : Finset (Fin 6)).powerset.filter (fun S ↦ isDomFig6 S = true) := by
    ext S
    simp only [SimpleGraph.mem_dominatingFinsets, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and, isDominatingSet_fig6_iff]
  rw [hfilt, ← Finset.sum_fiberwise_of_maps_to
    (g := fun S : Finset (Fin 6) ↦ S.card) (t := Finset.Icc 0 6)]
  · have hIcc : Finset.Icc 0 6 = {0, 1, 2, 3, 4, 5, 6} := by decide
    have hfib : ∀ k : ℕ,
        (∑ S ∈ ((Finset.univ : Finset (Fin 6)).powerset.filter
          (fun S ↦ isDomFig6 S = true)).filter (fun S ↦ S.card = k), Polynomial.X ^ S.card) =
        (((Finset.univ : Finset (Fin 6)).powerset.filter
          (fun S ↦ isDomFig6 S = true ∧ S.card = k)).card : Polynomial ℤ) *
          Polynomial.X ^ k := by
      intro k
      have hf : ((Finset.univ : Finset (Fin 6)).powerset.filter
          (fun S ↦ isDomFig6 S = true)).filter (fun S ↦ S.card = k) =
          (Finset.univ : Finset (Fin 6)).powerset.filter
            (fun S ↦ isDomFig6 S = true ∧ S.card = k) := by ext S; simp
      rw [hf, Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2.2]),
        Finset.sum_const, nsmul_eq_mul]
    simp_rw [hfib]
    rw [hIcc]
    have hcounts :
        ((Finset.univ : Finset (Fin 6)).powerset.filter
          (fun S ↦ isDomFig6 S = true ∧ S.card = 0)).card = 0 ∧
        ((Finset.univ : Finset (Fin 6)).powerset.filter
          (fun S ↦ isDomFig6 S = true ∧ S.card = 1)).card = 0 ∧
        ((Finset.univ : Finset (Fin 6)).powerset.filter
          (fun S ↦ isDomFig6 S = true ∧ S.card = 2)).card = 9 ∧
        ((Finset.univ : Finset (Fin 6)).powerset.filter
          (fun S ↦ isDomFig6 S = true ∧ S.card = 3)).card = 18 ∧
        ((Finset.univ : Finset (Fin 6)).powerset.filter
          (fun S ↦ isDomFig6 S = true ∧ S.card = 4)).card = 15 ∧
        ((Finset.univ : Finset (Fin 6)).powerset.filter
          (fun S ↦ isDomFig6 S = true ∧ S.card = 5)).card = 6 ∧
        ((Finset.univ : Finset (Fin 6)).powerset.filter
          (fun S ↦ isDomFig6 S = true ∧ S.card = 6)).card = 1 := by decide
    obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ := hcounts
    simp only [Finset.mem_insert, OfNat.zero_ne_ofNat, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Nat.reduceEqDiff, Finset.sum_singleton,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one]
    ring
  · intro S _; rw [Finset.mem_Icc]
    exact ⟨Nat.zero_le _, by simpa using Finset.card_le_univ S⟩

/-- **Table 8 DP verification**: executing `domDPSystem` along `fig6CompOrder` produces
`9x^2 + 18x^3 + 15x^4 + 6x^5 + x^6`. -/
theorem fig6_runCompDP_domination :
    (runCompDP (domDPSystem (Fin 6)) fig6CompOrder) (∅, ∅, ∅) =
      9 * Polynomial.X ^ 2 + 18 * Polynomial.X ^ 3 + 15 * Polynomial.X ^ 4 +
        6 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  rw [runCompDP_domDPSystem fig6_isCompositionOrder, fig6_dominationPolynomial]

end WorkedExampleFig6

end Papers.arxiv_2509_16816
