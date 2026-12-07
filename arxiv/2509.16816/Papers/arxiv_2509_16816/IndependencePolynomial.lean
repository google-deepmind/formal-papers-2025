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
# Independence Polynomial via Composition Order

Formalizes Section 4.1 of Bafna and Amirian (`arXiv:2509.16816v2`) under standard Lean axioms,
expressed on the canonical carriers `SimpleGraph.merrifieldSimmonsIndex` (`nis(G)`) and
`SimpleGraph.independencePolynomial` (`I(G, x)`) from `PaperLib.Combinatorics.Domination.Basic`:

1. **Definition 8 and Lemma 9**: degree-indexed expansion `independencePolynomial_eq_sum_indepNum`,
   evaluation at `x = 1` (`eval_one_independencePolynomial`), and the bounds
   `|V| + 1 ≤ nis(G) ≤ 2 ^ |V|` (`card_add_one_le_merrifieldSimmonsIndex`,
   `merrifieldSimmonsIndex_le_two_pow`).
2. **Table 3 DP system**: `indepAddVertex`, `indepDelVertex`, `indepAddEdge`, `indepDPSystem`,
   and the exactness theorem `runCompDP_indepDPSystem_eq` along any valid composition order.
3. **Table 4 worked verification on Figure 6**: `fig6_indepNum`, `fig6_runCompDP_indep`, and
   `fig6_independencePolynomial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_16816

open SimpleGraph Polynomial

section DefinitionsAndBounds

/-- **Definition 8**: the independence polynomial `I(G, x) = ∑_{j=0}^{α(G)} m_j(G) x^j` expanded
in terms of the independence number `G.indepNum` and independent-set finsets `G.indepSetFinset`. -/
theorem independencePolynomial_eq_sum_indepNum {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    G.independencePolynomial =
      ∑ j ∈ Finset.range (G.indepNum + 1),
        ((G.indepSetFinset j).card : ℤ) • Polynomial.X ^ j := by
  rw [SimpleGraph.independencePolynomial_def]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (G.indepNum + 1))
    (fun S hS ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le
        (SimpleGraph.IsIndepSet.card_le_indepNum ((G.mem_indepFinsets S).mp hS))))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfib : G.indepFinsets.filter (fun S ↦ S.card = j) = G.indepSetFinset j := by
    ext S
    simp [SimpleGraph.mem_indepFinsets, SimpleGraph.mem_indepSetFinset_iff,
      SimpleGraph.isNIndepSet_iff]
  rw [hfib, Finset.sum_congr rfl fun S hS ↦ by
    rw [(SimpleGraph.mem_indepSetFinset_iff.mp hS).card_eq], Finset.sum_const,
    natCast_zsmul]

/-- Evaluating `I(G, x)` at `x = 1` gives `nis(G)`. -/
theorem eval_one_independencePolynomial {V : Type*} (G : SimpleGraph V) [Fintype V] :
    G.independencePolynomial.eval 1 = (G.merrifieldSimmonsIndex : ℤ) :=
  SimpleGraph.eval_one_independencePolynomial G

/-- **Lemma 9 (lower bound)**: `|V| + 1 ≤ nis(G)`. -/
theorem card_add_one_le_merrifieldSimmonsIndex {V : Type*} (G : SimpleGraph V) [Fintype V] :
    Fintype.card V + 1 ≤ G.merrifieldSimmonsIndex := by
  classical
  rw [SimpleGraph.merrifieldSimmonsIndex_def]
  let f : Option V → Finset V
    | none => ∅
    | some v => {v}
  have hinj : Function.Injective f := by
    rintro (_ | a) (_ | b) hab <;> simp_all [f]
  have hsub : Finset.univ.image f ⊆ G.indepFinsets := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨a, _, rfl⟩
    rw [SimpleGraph.mem_indepFinsets]
    cases a <;> simp [f]
  calc
    Fintype.card V + 1 = Fintype.card (Option V) := Fintype.card_option.symm
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ G.indepFinsets.card := Finset.card_le_card hsub

/-- **Lemma 9 (upper bound)**: `nis(G) ≤ 2 ^ |V|`. -/
theorem merrifieldSimmonsIndex_le_two_pow {V : Type*} (G : SimpleGraph V) [Fintype V] :
    G.merrifieldSimmonsIndex ≤ 2 ^ Fintype.card V := by
  rw [SimpleGraph.merrifieldSimmonsIndex_def]
  exact (Finset.card_le_univ _).trans_eq Fintype.card_finset

end DefinitionsAndBounds

section Table3System

/-- **Table 3 (`+v`)**: vertex addition transition `δ_v((y, f)) = [(y, f), (y ∪ {v}, x f)]`. -/
@[expose] noncomputable def indepAddVertex {V : Type*} [DecidableEq V] (v : V) (y : Finset V)
    (f : Polynomial ℤ) : List (Finset V × Polynomial ℤ) :=
  [(y, f), (insert v y, Polynomial.X * f)]

theorem indepAddVertex_def {V : Type*} [DecidableEq V] (v : V) :
    indepAddVertex v = fun y f ↦ [(y, f), (insert v y, Polynomial.X * f)] :=
  rfl

@[simp]
theorem indepAddVertex_apply {V : Type*} [DecidableEq V] (v : V) (y : Finset V)
    (f : Polynomial ℤ) :
    indepAddVertex v y f = [(y, f), (insert v y, Polynomial.X * f)] :=
  rfl

/-- **Table 3 (`-v`)**: vertex deletion transition `η_v((y, f)) = [(y \ {v}, f)]`. -/
@[expose] def indepDelVertex {V : Type*} [DecidableEq V] (v : V) (y : Finset V)
    (f : Polynomial ℤ) : List (Finset V × Polynomial ℤ) :=
  [(y.erase v, f)]

theorem indepDelVertex_def {V : Type*} [DecidableEq V] (v : V) :
    indepDelVertex v = fun y f ↦ [(y.erase v, f)] :=
  rfl

@[simp]
theorem indepDelVertex_apply {V : Type*} [DecidableEq V] (v : V) (y : Finset V)
    (f : Polynomial ℤ) :
    indepDelVertex v y f = [(y.erase v, f)] :=
  rfl

/-- **Table 3 (`e`)**: edge insertion transition `β_e((y, f))`, dropping states whose active
set `y` contains both endpoints of `e`. -/
@[expose] noncomputable def indepAddEdge {V : Type*} (e : Sym2 V) (y : Finset V)
    (f : Polynomial ℤ) : List (Finset V × Polynomial ℤ) :=
  let _ := Classical.propDecidable (∀ u ∈ e, u ∈ y)
  if ∀ u ∈ e, u ∈ y then [] else [(y, f)]

@[simp]
theorem indepAddEdge_eq_nil {V : Type*} {e : Sym2 V} {y : Finset V} {f : Polynomial ℤ}
    (h : ∀ u ∈ e, u ∈ y) :
    indepAddEdge e y f = [] := by
  dsimp only [indepAddEdge]
  split_ifs
  rfl

@[simp]
theorem indepAddEdge_eq_singleton {V : Type*} {e : Sym2 V} {y : Finset V} {f : Polynomial ℤ}
    (h : ¬∀ u ∈ e, u ∈ y) :
    indepAddEdge e y f = [(y, f)] := by
  dsimp only [indepAddEdge]
  split_ifs
  rfl

theorem indepAddEdge_eq_ite {V : Type*} (e : Sym2 V) (y : Finset V) (f : Polynomial ℤ)
    [Decidable (∀ u ∈ e, u ∈ y)] :
    indepAddEdge e y f = if ∀ u ∈ e, u ∈ y then [] else [(y, f)] := by
  split_ifs with h
  · exact indepAddEdge_eq_nil h
  · exact indepAddEdge_eq_singleton h

/-- **Table 3**: composition-order DP system for the independence polynomial. -/
@[expose] noncomputable def indepDPSystem {V : Type*} [DecidableEq V] :
    CompDPSystem V (Finset V) (Polynomial ℤ) where
  init := Finsupp.single ∅ 1
  addVertex := indepAddVertex
  delVertex := indepDelVertex
  addEdge := indepAddEdge

@[simp]
theorem indepDPSystem_init {V : Type*} [DecidableEq V] :
    (indepDPSystem (V := V)).init = Finsupp.single ∅ 1 :=
  rfl

@[simp]
theorem indepDPSystem_addVertex {V : Type*} [DecidableEq V] (v : V) :
    (indepDPSystem (V := V)).addVertex v = indepAddVertex v :=
  rfl

@[simp]
theorem indepDPSystem_delVertex {V : Type*} [DecidableEq V] (v : V) :
    (indepDPSystem (V := V)).delVertex v = indepDelVertex v :=
  rfl

@[simp]
theorem indepDPSystem_addEdge {V : Type*} [DecidableEq V] (e : Sym2 V) :
    (indepDPSystem (V := V)).addEdge e = indepAddEdge e :=
  rfl

end Table3System

section DPCorrectness

private noncomputable def indepTracePoly {V : Type*} [DecidableEq V]
    (st : CompTrace V) (y : Finset V) : Polynomial ℤ := by
  classical
  exact if y ⊆ st.activeBag then
    ∑ S ∈ st.seenVerts.powerset.filter (fun S ↦
      S ∩ st.activeBag = y ∧ ∀ e ∈ st.seenEdges, ¬∀ u ∈ e, u ∈ S), Polynomial.X ^ S.card
  else 0

private lemma indepTracePoly_eq_of_subset {V : Type*} [DecidableEq V]
    (st : CompTrace V) (y : Finset V) (hy : y ⊆ st.activeBag)
    [DecidablePred fun S : Finset V ↦
      S ∩ st.activeBag = y ∧ ∀ e ∈ st.seenEdges, ¬∀ u ∈ e, u ∈ S] :
    indepTracePoly st y =
      ∑ S ∈ st.seenVerts.powerset.filter (fun S ↦
        S ∩ st.activeBag = y ∧ ∀ e ∈ st.seenEdges, ¬∀ u ∈ e, u ∈ S), Polynomial.X ^ S.card := by
  dsimp only [indepTracePoly]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
  congr 1; ext S; simp

private lemma indepTracePoly_eq_zero_of_not_subset {V : Type*} [DecidableEq V]
    (st : CompTrace V) {y : Finset V} (hy : ¬y ⊆ st.activeBag) : indepTracePoly st y = 0 := by
  dsimp only [indepTracePoly]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hy)

private noncomputable def indepStateTable {V : Type*} [DecidableEq V]
    (st : CompTrace V) : Finset V →₀ Polynomial ℤ :=
  Finsupp.onFinset st.activeBag.powerset (indepTracePoly st) fun y hy ↦ by
    by_contra hnot
    exact hy (indepTracePoly_eq_zero_of_not_subset st fun hsub ↦
      hnot (Finset.mem_powerset.mpr hsub))

private lemma indepStateTable_apply {V : Type*} [DecidableEq V] (st : CompTrace V)
    (y : Finset V) : indepStateTable st y = indepTracePoly st y :=
  Finsupp.onFinset_apply

private lemma indepStateTable_support_subset {V : Type*} [DecidableEq V] (st : CompTrace V) :
    (indepStateTable st).support ⊆ st.activeBag.powerset :=
  Finsupp.support_onFinset_subset

private lemma indepStateTable_init {V : Type*} [DecidableEq V] :
    indepStateTable (⟨∅, ∅, ∅⟩ : CompTrace V) = indepDPSystem.init := by
  classical
  refine Finsupp.ext fun y ↦ ?_
  rw [indepStateTable_apply, indepDPSystem_init]
  by_cases hy : y = ∅
  · subst hy
    simp [indepTracePoly_eq_of_subset (⟨∅, ∅, ∅⟩ : CompTrace V) ∅ (Finset.empty_subset _)]
  · rw [indepTracePoly_eq_zero_of_not_subset _ (fun h ↦ hy (Finset.subset_empty.mp h)),
      Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hy)]

private lemma indepStateTable_step_addVertex {V : Type*} [DecidableEq V]
    {st : CompTrace V} {v : V} (hact_sub : st.activeBag ⊆ st.seenVerts) (hv : v ∉ st.seenVerts)
    (hedges : ∀ e ∈ st.seenEdges, ∀ u ∈ e, u ∈ st.seenVerts) :
    stepDPTable (indepAddVertex v) (indepStateTable st) =
      indepStateTable (stepCompTrace st (.addVertex v)) := by
  classical
  have hv_act : v ∉ st.activeBag := fun h ↦ hv (hact_sub h)
  refine Finsupp.ext fun y' ↦ ?_
  rw [stepDPTable_apply, indepStateTable_apply, Finsupp.sum_of_support_subset _
    (indepStateTable_support_subset st) _ (fun y _ ↦ by simp [indepAddVertex])]
  simp only [indepStateTable_apply, indepAddVertex, mergePairs_cons, mergePairs_nil, add_zero,
    Finsupp.add_apply, Finsupp.single_apply]
  by_cases hy' : y' ⊆ insert v st.activeBag
  · rw [indepTracePoly_eq_of_subset (stepCompTrace st (.addVertex v)) y' hy']
    by_cases hv_y' : v ∈ y'
    · let y₀ := y'.erase v
      have hy₀_sub : y₀ ⊆ st.activeBag := fun u hu ↦
        (Finset.mem_insert.mp (hy' (Finset.mem_of_mem_erase hu))).resolve_left
          (Finset.ne_of_mem_erase hu)
      have hv_y₀ : v ∉ y₀ := Finset.notMem_erase v y'
      have hins_y₀ : insert v y₀ = y' := Finset.insert_erase hv_y'
      have hsum : (∑ y ∈ st.activeBag.powerset, ((if y = y' then indepTracePoly st y else 0) +
          if insert v y = y' then Polynomial.X * indepTracePoly st y else 0)) =
          Polynomial.X * indepTracePoly st y₀ := by
        rw [Finset.sum_eq_single y₀]
        · simp [show y₀ ≠ y' from fun h ↦ hv_y₀ (h ▸ hv_y'), hins_y₀]
        · intro y hy hne
          have hy_sub := Finset.mem_powerset.mp hy
          have h1 : y ≠ y' := fun h ↦ hv_act (hy_sub (h ▸ hv_y'))
          have h2 : insert v y ≠ y' := fun h ↦ hne (by
            simpa [Finset.erase_insert (fun h' ↦ hv_act (hy_sub h'))] using congrArg (·.erase v) h)
          simp [h1, h2]
        · exact fun h ↦ absurd (Finset.mem_powerset.mpr hy₀_sub) h
      rw [hsum, indepTracePoly_eq_of_subset st y₀ hy₀_sub, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun S _ ↦ S.erase v) ?_ ?_ ?_ ?_
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hS_pow, hS_bag, hS_edg⟩
        simp only [stepCompTrace_addVertex, Finset.mem_powerset] at hS_pow hS_bag hS_edg
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun u hu ↦
          (Finset.mem_insert.mp (hS_pow (Finset.mem_of_mem_erase hu))).resolve_left
            (Finset.ne_of_mem_erase hu), ?_,
          fun e he hall ↦ hS_edg e he fun u hu ↦ Finset.mem_of_mem_erase (hall u hu)⟩
        ext u
        simp only [y₀, Finset.mem_inter, Finset.mem_erase, ← hS_bag, Finset.mem_insert]
        tauto
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : v ∈ S₁ :=
          (Finset.mem_inter.mp ((Finset.mem_filter.mp hS₁).2.1.symm ▸ hv_y')).1
        have h2 : v ∈ S₂ :=
          (Finset.mem_inter.mp ((Finset.mem_filter.mp hS₂).2.1.symm ▸ hv_y')).1
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro S₀ hS₀
        rcases Finset.mem_filter.mp hS₀ with ⟨hS₀_pow, hS₀_bag, hS₀_edg⟩
        have hS₀_sub := Finset.mem_powerset.mp hS₀_pow
        refine ⟨insert v S₀, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩,
          Finset.erase_insert (fun h ↦ hv (hS₀_sub h))⟩
        · simpa [stepCompTrace_addVertex] using Finset.insert_subset_insert v hS₀_sub
        · simp only [stepCompTrace_addVertex]
          rw [← Finset.insert_inter_distrib, hS₀_bag, hins_y₀]
        · simp only [stepCompTrace_addVertex]
          exact fun e he hall ↦ hS₀_edg e he fun u hu ↦
            (Finset.mem_insert.mp (hall u hu)).resolve_left (fun h ↦ hv (h ▸ hedges e he u hu))
      · intro S hS
        have hvS : v ∈ S :=
          (Finset.mem_inter.mp ((Finset.mem_filter.mp hS).2.1.symm ▸ hv_y')).1
        conv_lhs => rw [← Finset.insert_erase hvS]
        rw [Finset.card_insert_of_notMem (Finset.notMem_erase v S), pow_succ']
    · have hy'_sub : y' ⊆ st.activeBag := fun u hu ↦
        (Finset.mem_insert.mp (hy' hu)).resolve_left (fun h ↦ hv_y' (h ▸ hu))
      have hsum : (∑ y ∈ st.activeBag.powerset, ((if y = y' then indepTracePoly st y else 0) +
          if insert v y = y' then Polynomial.X * indepTracePoly st y else 0)) =
          indepTracePoly st y' := by
        rw [Finset.sum_eq_single y']
        · simp [show insert v y' ≠ y' from fun h ↦ hv_y' (h ▸ Finset.mem_insert_self v y')]
        · intro y _ hne
          simp [hne, show insert v y ≠ y' from fun h ↦ hv_y' (h ▸ Finset.mem_insert_self v y)]
        · exact fun h ↦ absurd (Finset.mem_powerset.mpr hy'_sub) h
      rw [hsum, indepTracePoly_eq_of_subset st y' hy'_sub]
      congr 1; ext S
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [stepCompTrace_addVertex, Finset.mem_powerset]
      refine ⟨fun ⟨hsub, hbag, hedg⟩ ↦ ?_, fun ⟨hsub, hbag, hedg⟩ ↦ ?_⟩
      · have hvS : v ∉ S := fun h ↦ hv (hsub h)
        refine ⟨hsub.trans (Finset.subset_insert v st.seenVerts), ?_, hedg⟩
        rw [← hbag]; ext u; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨huS, h⟩ ↦ ⟨huS, h.resolve_left (fun h' ↦ hvS (h' ▸ huS))⟩,
          fun ⟨huS, huA⟩ ↦ ⟨huS, Or.inr huA⟩⟩
      · have hvS : v ∉ S := fun h ↦ hv_y' (hbag ▸ Finset.mem_inter.mpr
          ⟨h, Finset.mem_insert_self v st.activeBag⟩)
        refine ⟨fun u hu ↦ (Finset.mem_insert.mp (hsub hu)).resolve_left (fun h ↦ hvS (h ▸ hu)),
          ?_, hedg⟩
        rw [← hbag]; ext u; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨huS, huA⟩ ↦ ⟨huS, Or.inr huA⟩,
          fun ⟨huS, h⟩ ↦ ⟨huS, h.resolve_left (fun h' ↦ hvS (h' ▸ huS))⟩⟩
  · rw [indepTracePoly_eq_zero_of_not_subset (stepCompTrace st (.addVertex v)) hy']
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hy_sub := Finset.mem_powerset.mp hy
    simp [show y ≠ y' from fun h ↦ hy' (h ▸ hy_sub.trans (Finset.subset_insert v _)),
      show insert v y ≠ y' from fun h ↦ hy' (h ▸ Finset.insert_subset_insert v hy_sub)]

private lemma indepStateTable_step_delVertex {V : Type*} [DecidableEq V]
    {st : CompTrace V} {v : V} (hv_act : v ∈ st.activeBag) :
    stepDPTable (indepDelVertex v) (indepStateTable st) =
      indepStateTable (stepCompTrace st (.delVertex v)) := by
  classical
  refine Finsupp.ext fun y' ↦ ?_
  rw [stepDPTable_apply, indepStateTable_apply,
    Finsupp.sum_of_support_subset _ (indepStateTable_support_subset st) _ (fun y _ ↦ by
      simp [indepDelVertex])]
  simp only [indepStateTable_apply, indepDelVertex, mergePairs_cons, mergePairs_nil, add_zero,
    Finsupp.single_apply]
  have hinter_erase : ∀ (A B : Finset V), A ∩ B.erase v = (A ∩ B).erase v := fun A B ↦ by
    ext u; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
  by_cases hy' : y' ⊆ st.activeBag.erase v
  · have hy'_sub : y' ⊆ st.activeBag := hy'.trans (Finset.erase_subset v st.activeBag)
    have hv_y' : v ∉ y' := fun h ↦ Finset.notMem_erase v st.activeBag (hy' h)
    have hy'₂_sub : insert v y' ⊆ st.activeBag := Finset.insert_subset hv_act hy'_sub
    have hdisj_y : y' ≠ insert v y' := fun h ↦ hv_y' (h ▸ Finset.mem_insert_self v y')
    have hsum : (∑ y ∈ st.activeBag.powerset, if y.erase v = y' then indepTracePoly st y else 0) =
        indepTracePoly st y' + indepTracePoly st (insert v y') := by
      rw [← Finset.sum_filter]
      have hfilt : st.activeBag.powerset.filter (fun y ↦ y.erase v = y') = {y', insert v y'} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨_, her⟩ ↦ ?_, ?_⟩
        · by_cases hv_y : v ∈ y
          · right; rw [← her, Finset.insert_erase hv_y]
          · left; rw [← her, Finset.erase_eq_of_notMem hv_y]
        · rintro (rfl | rfl)
          · exact ⟨hy'_sub, Finset.erase_eq_of_notMem hv_y'⟩
          · exact ⟨hy'₂_sub, Finset.erase_insert hv_y'⟩
      rw [hfilt, Finset.sum_pair hdisj_y]
    rw [hsum, indepTracePoly_eq_of_subset st y' hy'_sub,
      indepTracePoly_eq_of_subset st (insert v y') hy'₂_sub,
      indepTracePoly_eq_of_subset (stepCompTrace st (.delVertex v)) y' hy']
    have hdisj_S : Disjoint
        (st.seenVerts.powerset.filter (fun S ↦
          S ∩ st.activeBag = y' ∧ ∀ e ∈ st.seenEdges, ¬∀ u ∈ e, u ∈ S))
        (st.seenVerts.powerset.filter (fun S ↦
          S ∩ st.activeBag = insert v y' ∧ ∀ e ∈ st.seenEdges, ¬∀ u ∈ e, u ∈ S)) := by
      rw [Finset.disjoint_left]; intro S h₁ h₂
      exact hdisj_y ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
    rw [← Finset.sum_union hdisj_S]; congr 1; ext S
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [stepCompTrace_delVertex, Finset.mem_powerset]; refine ⟨?_, ?_⟩
    · rintro (⟨hsub, hbag, hedg⟩ | ⟨hsub, hbag, hedg⟩)
      · exact ⟨hsub, by rw [hinter_erase, hbag, Finset.erase_eq_of_notMem hv_y'], hedg⟩
      · exact ⟨hsub, by rw [hinter_erase, hbag, Finset.erase_insert hv_y'], hedg⟩
    · rintro ⟨hsub, hbag, hedg⟩; rw [hinter_erase] at hbag
      by_cases hvS : v ∈ S
      · right; refine ⟨hsub, ?_, hedg⟩
        rw [← hbag, Finset.insert_erase (Finset.mem_inter.mpr ⟨hvS, hv_act⟩)]
      · left; refine ⟨hsub, ?_, hedg⟩
        rw [← hbag, Finset.erase_eq_of_notMem (fun h ↦ hvS (Finset.mem_inter.mp h).1)]
  · rw [indepTracePoly_eq_zero_of_not_subset (stepCompTrace st (.delVertex v)) hy']
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    simp [show y.erase v ≠ y' from
      fun h ↦ hy' (h ▸ Finset.erase_subset_erase v (Finset.mem_powerset.mp hy))]

private lemma indepStateTable_step_addEdge {V : Type*} [DecidableEq V]
    {st : CompTrace V} {e : Sym2 V} (he_act : ∀ u ∈ e, u ∈ st.activeBag) :
    stepDPTable (indepAddEdge e) (indepStateTable st) =
      indepStateTable (stepCompTrace st (.addEdge e)) := by
  classical
  refine Finsupp.ext fun y' ↦ ?_
  rw [stepDPTable_apply, indepStateTable_apply,
    Finsupp.sum_of_support_subset _ (indepStateTable_support_subset st) _ (fun y _ ↦ by
      rw [indepAddEdge_eq_ite]; split_ifs <;> simp)]
  have hsum : (∑ y ∈ st.activeBag.powerset,
      (mergePairs (indepAddEdge e y (indepStateTable st y))) y') = if y' ⊆ st.activeBag then
        (mergePairs (indepAddEdge e y' (indepTracePoly st y'))) y' else 0 := by
    by_cases hy' : y' ⊆ st.activeBag
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy' h), Finset.sum_eq_single y',
        indepStateTable_apply]
      · intro y _ hne; rw [indepAddEdge_eq_ite]; split_ifs <;> simp [hne]
      · exact fun h ↦ absurd (Finset.mem_powerset.mpr hy') h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy')]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hne : y ≠ y' := fun h ↦ hy' (h ▸ Finset.mem_powerset.mp hy)
      rw [indepAddEdge_eq_ite]; split_ifs <;> simp [hne]
  rw [hsum]
  by_cases hy' : y' ⊆ st.activeBag
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy' h), indepAddEdge_eq_ite]
    split_ifs with he_y'
    · simp only [mergePairs_nil, Finsupp.coe_zero, Pi.zero_apply]; symm
      rw [indepTracePoly_eq_of_subset (stepCompTrace st (.addEdge e)) y' hy']
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rcases Finset.mem_filter.mp hS with ⟨_, hbag, hedg⟩
      simp only [stepCompTrace_addEdge] at hbag hedg
      exfalso; exact hedg e (Finset.mem_insert_self e st.seenEdges) fun u hu ↦
        (Finset.mem_inter.mp (hbag.symm ▸ he_y' u hu)).1
    · simp only [mergePairs_cons, mergePairs_nil, add_zero, Finsupp.single_eq_same]
      rw [indepTracePoly_eq_of_subset st y' hy',
        indepTracePoly_eq_of_subset (stepCompTrace st (.addEdge e)) y' hy']
      congr 1; ext S; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [stepCompTrace_addEdge, Finset.mem_insert, forall_eq_or_imp]
      refine ⟨fun ⟨hsub, hbag, hedg⟩ ↦ ⟨hsub, hbag, fun hall ↦ he_y' fun u hu ↦ ?_, hedg⟩,
        fun ⟨hsub, hbag, _, hedg⟩ ↦ ⟨hsub, hbag, hedg⟩⟩
      rw [← hbag]; exact Finset.mem_inter.mpr ⟨hall u hu, he_act u hu⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy'),
      indepTracePoly_eq_zero_of_not_subset (stepCompTrace st (.addEdge e)) hy']

/-- **Section 4.1 DP Correctness**: for every valid composition order `ord` of `G`, executing
`indepDPSystem` produces `G.independencePolynomial` at the empty final bag `∅`. -/
theorem runCompDP_indepDPSystem_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ord : List (CompToken V)}
    (hord : IsCompositionOrder G ord) :
    runCompDP indepDPSystem ord ∅ = G.independencePolynomial := by
  classical
  have hfold :
      ∃ st : CompTrace V, ValidPrefix G st [] ∧ runCompDP indepDPSystem ord = indepStateTable st :=
    runCompDP_fold indepDPSystem indepStateTable indepStateTable_init
      (fun {G} _ {st tok rem} hp ↦ by
      have ⟨_, hstep⟩ := hp.step
      cases tok with
      | addVertex v =>
        dsimp only
        rw [indepDPSystem_addVertex]
        exact indepStateTable_step_addVertex hp.active_sub_seen hstep hp.edges_sub_seen
      | delVertex v =>
        dsimp only
        rw [indepDPSystem_delVertex]
        exact indepStateTable_step_delVertex hstep.1
      | addEdge e =>
        dsimp only
        rw [indepDPSystem_addEdge]
        exact indepStateTable_step_addEdge hstep.2.2) hord
  obtain ⟨st, hp_end, hrun⟩ := hfold
  obtain ⟨hseen, hact, hedges⟩ := hp_end.final_eq
  rw [hrun, indepStateTable_apply, indepTracePoly_eq_of_subset _ ∅ (Finset.empty_subset _),
    SimpleGraph.independencePolynomial_def]
  congr 1; ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, hseen, hact, hedges, Finset.subset_univ,
    Finset.inter_empty, true_and, SimpleGraph.mem_indepFinsets]
  refine ⟨fun h u hu v hv _ hadj ↦ h s(u, v)
      (SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr hadj))
      (fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption),
    fun hind e he hall ↦ ?_⟩
  induction e using Sym2.ind with
  | h u v =>
    have hadj : G.Adj u v :=
      (SimpleGraph.mem_edgeSet G).mp (SimpleGraph.mem_edgeFinset.mp he)
    exact hind (hall u (Sym2.mem_mk_left u v)) (hall v (Sym2.mem_mk_right u v))
      (G.ne_of_adj hadj) hadj

end DPCorrectness

section WorkedExampleFig6

/-- **Table 4 (`α(fig6Graph) = 2`)**: the independence number of Figure 6 is `2`. -/
theorem fig6_indepNum : fig6Graph.indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := fig6Graph.exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    have hclq : ∀ T : Finset (Fin 6),
        (∀ a ∈ T, ∀ b ∈ T, a ≠ b → fig6Graph.Adj a b) → (S ∩ T).card ≤ 1 := by
      intro T hT
      by_contra hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ T).card)
      exact hS.isIndepSet (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hab
        (hT a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hab)
    have hsplit : S = (S ∩ {0, 1, 2}) ∪ (S ∩ {3, 4, 5}) := by
      ext v; fin_cases v <;> simp
    have hc1 := hclq {0, 1, 2} (by decide)
    have hc2 := hclq {3, 4, 5} (by decide)
    calc
      S.card = ((S ∩ {0, 1, 2}) ∪ (S ∩ {3, 4, 5})).card := congrArg Finset.card hsplit
      _ ≤ (S ∩ {0, 1, 2}).card + (S ∩ {3, 4, 5}).card := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  · have hind03 : fig6Graph.IsIndepSet (({0, 3} : Finset (Fin 6)) : Set (Fin 6)) := by
      intro u hu v hv huv hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact absurd rfl huv | exact absurd hadj (by decide)
    exact hind03.card_le_indepNum

private lemma stepDPTable_indepAddVertex_single (v : Fin 6) (y : Finset (Fin 6))
    (f : Polynomial ℤ) :
    stepDPTable (indepAddVertex v) (Finsupp.single y f) =
      Finsupp.single y f + Finsupp.single (insert v y) (Polynomial.X * f) := by
  rw [stepDPTable_single _ (fun _ ↦ by simp [indepAddVertex])]
  simp [indepAddVertex]

private lemma stepDPTable_indepAddVertex_add (v : Fin 6)
    (Z₁ Z₂ : Finset (Fin 6) →₀ Polynomial ℤ) :
    stepDPTable (indepAddVertex v) (Z₁ + Z₂) =
      stepDPTable (indepAddVertex v) Z₁ + stepDPTable (indepAddVertex v) Z₂ :=
  stepDPTable_add _ (fun _ ↦ by simp [indepAddVertex]) (fun _ _ _ ↦ by
    simp only [indepAddVertex, mergePairs_cons, mergePairs_nil, add_zero, Finsupp.single_add,
      mul_add]
    ac_rfl) Z₁ Z₂

private lemma stepDPTable_indepDelVertex_single (v : Fin 6) (y : Finset (Fin 6))
    (f : Polynomial ℤ) :
    stepDPTable (indepDelVertex v) (Finsupp.single y f) = Finsupp.single (y.erase v) f := by
  rw [stepDPTable_single _ (fun _ ↦ by simp [indepDelVertex])]
  simp [indepDelVertex]

private lemma stepDPTable_indepDelVertex_add (v : Fin 6)
    (Z₁ Z₂ : Finset (Fin 6) →₀ Polynomial ℤ) :
    stepDPTable (indepDelVertex v) (Z₁ + Z₂) =
      stepDPTable (indepDelVertex v) Z₁ + stepDPTable (indepDelVertex v) Z₂ :=
  stepDPTable_add _ (fun _ ↦ by simp [indepDelVertex]) (fun _ _ _ ↦ by
    simp only [indepDelVertex, mergePairs_cons, mergePairs_nil, add_zero, Finsupp.single_add]) Z₁ Z₂

private lemma stepDPTable_indepAddEdge_single (e : Sym2 (Fin 6)) (y : Finset (Fin 6))
    (f : Polynomial ℤ) :
    stepDPTable (indepAddEdge e) (Finsupp.single y f) =
      if ∀ u ∈ e, u ∈ y then 0 else Finsupp.single y f := by
  rw [stepDPTable_single _ (fun _ ↦ by rw [indepAddEdge_eq_ite]; split_ifs <;> simp)]
  rw [indepAddEdge_eq_ite]; split_ifs <;> simp

private lemma stepDPTable_indepAddEdge_add (e : Sym2 (Fin 6))
    (Z₁ Z₂ : Finset (Fin 6) →₀ Polynomial ℤ) :
    stepDPTable (indepAddEdge e) (Z₁ + Z₂) =
      stepDPTable (indepAddEdge e) Z₁ + stepDPTable (indepAddEdge e) Z₂ :=
  stepDPTable_add _ (fun _ ↦ by rw [indepAddEdge_eq_ite]; split_ifs <;> simp)
    (fun _ _ _ ↦ by simp_rw [indepAddEdge_eq_ite]; split_ifs <;> simp [Finsupp.single_add]) Z₁ Z₂

/-- **Table 4**: trace of `indepDPSystem` on `fig6CompOrder` produces `1 + 6x + 8x²` at `∅`. -/
theorem fig6_runCompDP_indep :
    runCompDP indepDPSystem fig6CompOrder ∅ = 1 + 6 * Polynomial.X + 8 * Polynomial.X ^ 2 := by
  have hord6 : fig6CompOrder = [.addVertex 0, .addVertex 2, .addEdge s(0, 2), .addVertex 1,
      .addEdge s(0, 1), .addEdge s(1, 2), .delVertex 0, .delVertex 2, .addVertex 3,
      .addEdge s(1, 3), .delVertex 1, .addVertex 4, .addEdge s(3, 4), .addVertex 5,
      .addEdge s(3, 5), .delVertex 3, .addEdge s(4, 5), .delVertex 4, .delVertex 5] := rfl
  rw [runCompDP_eq_foldl, hord6]
  dsimp only [List.foldl_cons, List.foldl_nil]
  simp only [indepDPSystem_init, indepDPSystem_addVertex, indepDPSystem_delVertex,
    indepDPSystem_addEdge, stepDPTable_zero, stepDPTable_indepAddVertex_add,
    stepDPTable_indepAddVertex_single, stepDPTable_indepDelVertex_add,
    stepDPTable_indepDelVertex_single, stepDPTable_indepAddEdge_add,
    stepDPTable_indepAddEdge_single, Finset.erase_insert_of_ne, Finset.erase_insert,
    Finset.erase_empty, Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert,
    Finset.notMem_empty, ne_eq, Fin.reduceEq, not_false_eq_true, or_true, or_false,
    and_true, and_false, ite_true, ite_false, Finsupp.add_apply, Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.single_apply]
  ring

/-- **Table 4 (`I(fig6Graph, x) = 1 + 6x + 8x²`)**: the independence polynomial of Figure 6. -/
theorem fig6_independencePolynomial :
    fig6Graph.independencePolynomial = 1 + 6 * Polynomial.X + 8 * Polynomial.X ^ 2 := by
  rw [← runCompDP_indepDPSystem_eq fig6_isCompositionOrder, fig6_runCompDP_indep]

end WorkedExampleFig6

end Papers.arxiv_2509_16816
