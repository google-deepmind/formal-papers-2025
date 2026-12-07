module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Yang, Sven Leyffer, and Miles
   Bakenhus, "Augmentation Algorithms for Integer Programs with Total Variation-like
   Regularization", arXiv:2508.05822 (2025-08-20), https://arxiv.org/abs/2508.05822v2.
   Copyright © 2025 Dominic Yang, Sven Leyffer, Miles Bakenhus. Retained manuscript notice:
   created by UChicago Argonne, LLC, Operator of Argonne National Laboratory, under U.S. DOE
   Contract No. DE-AC02-06CH11357, with retained U.S. Government worldwide license.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/ (legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical definitions, statements, and proofs adapted and
   formalized in Lean 4; no endorsement by the original authors, Argonne National Laboratory, the
   U.S. Department of Energy, or arXiv is implied.
-/

public import Papers.arxiv_2508_05822.ForestBasis

import PaperLib.Combinatorics.SimpleGraph.CycleSpace

/-!
# Rooted Spanning Forest Converse, Subtree Budget Changes, and Pivot Weights

Formalization of the converse rooted spanning forest construction, singleton-forest simplex
initialization, subtree budget increment/decrement identities, and pivot efficiency weighting
function from Sections 3.2–3.3 of Dominic Yang, Sven Leyffer, and Miles Bakenhus, *"Augmentation
Algorithms for Integer Programs with Total Variation-like Regularization"* (`arXiv:2508.05822`):

1. **Converse rooted spanning forest basis and singleton initialization**: `treeSubdigraph`,
   `isTvSplitBasis_of_rootedSpanningForest` (converse of Proposition 11),
   `isTvSplitBasis_singletonForest`, `existsUnique_basicSolution_of_rootedSpanningForest`, and
   `isTvSplitBasicFeasibleSolution_of_aligned_rootedSpanningForest`.
2. **Subtree budget changes**: `subtreeBudgetChangeUp`, `subtreeBudgetChangeDown`,
   `tvBudget_add_charVec_sub`, and `tvBudget_sub_charVec_sub`.
3. **Pivot efficiency weighting function**: `pivotEfficiencyWeight`,
   `pivotEfficiencyWeight_of_nonpos`, `pivotEfficiencyWeight_of_pos`,
   `pivotEfficiencyWeight_zero_right`, `pivotEfficiencyWeight_pos`, and
   `pivotEfficiencyWeight_mono_right`.
-/

namespace Papers.arxiv_2508_05822

public section

open scoped Matrix

/-! ### Converse rooted spanning forest basis and singleton initialization -/

section RootedForestConverse
variable {V : Type*}

/-- Subdigraph of `D` keeping only arcs in `E_tree`. -/
def treeSubdigraph (D : Digraph V) (E_tree : Set (Arc D)) : Digraph V where
  Adj u v := ∃ h : D.Adj u v, (⟨(u, v), h⟩ : Arc D) ∈ E_tree

lemma treeSubdigraph_def (D : Digraph V) (E_tree : Set (Arc D)) :
    treeSubdigraph D E_tree =
      ⟨fun u v ↦ ∃ h : D.Adj u v, (⟨(u, v), h⟩ : Arc D) ∈ E_tree⟩ := by rfl

@[simp, grind =] theorem treeSubdigraph_adj {D : Digraph V} {E_tree : Set (Arc D)} {u v : V} :
    (treeSubdigraph D E_tree).Adj u v ↔ ∃ h : D.Adj u v, (⟨(u, v), h⟩ : Arc D) ∈ E_tree := by
  rfl

private noncomputable def rootedForestNonbasicEquiv {D : Digraph V} (E_tree : Set (Arc D))
    (V_NB : Set V) (choosePos : Arc D → Bool) :
    ↥({j : V ⊕ Arc D ⊕ Arc D | match j with
        | .inl v => v ∉ V_NB
        | .inr (.inl e) => e ∉ E_tree ∧ choosePos e = true
        | .inr (.inr e) => e ∉ E_tree ∧ choosePos e = false}ᶜ) ≃
      (↥V_NB ⊕ ↥E_tree ⊕ Arc D) := by
  let B : Set (V ⊕ Arc D ⊕ Arc D) :=
    {j | match j with
      | .inl v => v ∉ V_NB
      | .inr (.inl e) => e ∉ E_tree ∧ choosePos e = true
      | .inr (.inr e) => e ∉ E_tree ∧ choosePos e = false}
  refine
    { toFun := fun ⟨j, hj⟩ ↦ match j with
        | .inl v => .inl ⟨v, by simpa [B] using hj⟩
        | .inr (.inl e) =>
          if hc : choosePos e = true then
            .inr (.inl ⟨e, by simpa [B, hc] using hj⟩)
          else
            .inr (.inr e)
        | .inr (.inr e) =>
          if hc : choosePos e = false then
            .inr (.inl ⟨e, by simpa [B, hc] using hj⟩)
          else
            .inr (.inr e)
      invFun := fun k ↦ match k with
        | .inl v => ⟨.inl v.1, by simp [v.2]⟩
        | .inr (.inl e) =>
          if choosePos e.1 = true then
            ⟨.inr (.inl e.1), by simp [e.2]⟩
          else
            ⟨.inr (.inr e.1), by simp [e.2]⟩
        | .inr (.inr e) =>
          if hc : choosePos e = true then
            ⟨.inr (.inr e), by simp [hc]⟩
          else
            ⟨.inr (.inl e), by simp [hc]⟩
      left_inv := by
        rintro ⟨j, hj⟩
        rcases j with v | (e | e)
        · rfl
        · by_cases hc : choosePos e = true <;> simp [hc]
        · by_cases hc : choosePos e = false <;> simp [hc]
      right_inv := by
        rintro (v | (e | e))
        · rfl
        · by_cases hc : choosePos e.1 = true
          · dsimp only; rw [ite_eq_left hc]; dsimp only; rw [dite_eq_left hc]
          · have hf : choosePos e.1 = false := Bool.eq_false_iff.mpr hc
            dsimp only; rw [ite_eq_right hc]; dsimp only; rw [dite_eq_left hf]
        · by_cases hc : choosePos e = true
          · have hnf : choosePos e ≠ false := by simp [hc]
            dsimp only; rw [dite_eq_left hc]; dsimp only; rw [dite_eq_right hnf]
          · dsimp only; rw [dite_eq_right hc]; dsimp only; rw [dite_eq_right hc] }

/-- Rooted spanning forest basis converse: given any arc subset `E_tree : Set (Arc D)` whose
subdigraph `treeSubdigraph D E_tree` is oriented (`IsOriented`) and acyclic (`IsAcyclic`), a root
set `V_NB` selecting a unique vertex in each connected component of `treeSubdigraph D E_tree`, and
a boolean choice `choosePos` selecting between `a⁺_e` and `a⁻_e` on non-tree arcs `e ∉ E_tree`,
the corresponding column set `B` forms a valid basis `IsTvSplitBasis D B` recovering `V_NB` as
`nonbasicVertices D B` and `E_tree` as `nonbasicPosArcs D B ∩ nonbasicNegArcs D B`. -/
theorem isTvSplitBasis_of_rootedSpanningForest [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) (E_tree : Set (Arc D)) (V_NB : Set V) (choosePos : Arc D → Bool)
    (horient : (treeSubdigraph D E_tree).IsOriented)
    (hacyc : (treeSubdigraph D E_tree).toSimpleGraphInclusive.IsAcyclic)
    (hroot : ∀ C : (treeSubdigraph D E_tree).toSimpleGraphInclusive.ConnectedComponent,
      ∃! v : V, v ∈ C.supp ∧ v ∈ V_NB) :
    let B : Set (V ⊕ Arc D ⊕ Arc D) :=
      {j | match j with
        | .inl v => v ∉ V_NB
        | .inr (.inl e) => e ∉ E_tree ∧ choosePos e = true
        | .inr (.inr e) => e ∉ E_tree ∧ choosePos e = false}
    IsTvSplitBasis D B ∧
      nonbasicVertices D B = V_NB ∧
      nonbasicPosArcs D B ∩ nonbasicNegArcs D B = E_tree := by
  classical
  let B : Set (V ⊕ Arc D ⊕ Arc D) :=
    {j | match j with
      | .inl v => v ∉ V_NB
      | .inr (.inl e) => e ∉ E_tree ∧ choosePos e = true
      | .inr (.inr e) => e ∉ E_tree ∧ choosePos e = false}
  have hV_eq : nonbasicVertices D B = V_NB := by
    ext v; simp [B, mem_nonbasicVertices_iff]
  have hE_eq : nonbasicPosArcs D B ∩ nonbasicNegArcs D B = E_tree := by
    ext e
    simp only [Set.mem_inter_iff, mem_nonbasicPosArcs_iff, mem_nonbasicNegArcs_iff,
      Set.mem_ofPred_eq, B, not_and]
    constructor
    · rintro ⟨hp, hn⟩
      by_contra hnot
      cases hcp : choosePos e
      · exact hn hnot hcp
      · exact hp hnot hcp
    · intro he
      exact ⟨fun hnot ↦ (hnot he).elim, fun hnot ↦ (hnot he).elim⟩
  refine ⟨?_, hV_eq, hE_eq⟩
  rw [isTvSplitBasis_iff_card_and_unique_zero]
  let G := (treeSubdigraph D E_tree).toSimpleGraphInclusive
  have hV_card : V_NB.ncard = Fintype.card G.ConnectedComponent := by
    let f : ↥V_NB → G.ConnectedComponent := fun v ↦ G.connectedComponentMk v.1
    have hf_bij : Function.Bijective f := by
      refine ⟨fun v₁ v₂ heq ↦ ?_, fun C ↦ ?_⟩
      · have hv₁ : v₁.1 ∈ (G.connectedComponentMk v₁.1).supp := rfl
        have hv₂ : v₂.1 ∈ (G.connectedComponentMk v₁.1).supp := by
          simpa [f, SimpleGraph.ConnectedComponent.mem_supp_iff] using heq.symm
        exact Subtype.ext ((hroot (G.connectedComponentMk v₁.1)).unique ⟨hv₁, v₁.2⟩ ⟨hv₂, v₂.2⟩)
      · obtain ⟨v, ⟨hvC, hvNB⟩, _⟩ := hroot C
        refine ⟨⟨v, hvNB⟩, ?_⟩
        simpa [f, SimpleGraph.ConnectedComponent.mem_supp_iff] using hvC
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hf_bij),
      Nat.card_eq_fintype_card]
  have hE_card : E_tree.ncard = Fintype.card V - Fintype.card G.ConnectedComponent := by
    let π : ↥E_tree → ↥G.edgeFinset := fun e ↦
      ⟨s(e.1.1.1, e.1.1.2), SimpleGraph.mem_edgeFinset.mpr ⟨arc_ne hD e.1, .inl ⟨e.1.2, e.2⟩⟩⟩
    have hbij : Function.Bijective π := by
      refine ⟨fun e₁ e₂ heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · have heq' : s(e₁.1.1.1, e₁.1.1.2) = s(e₂.1.1.1, e₂.1.1.2) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
        · have hadj1 : (treeSubdigraph D E_tree).Adj e₁.1.1.1 e₁.1.1.2 := ⟨e₁.1.2, e₁.2⟩
          have hadj2 : (treeSubdigraph D E_tree).Adj e₁.1.1.2 e₁.1.1.1 := by
            rw [h1, h2]; exact ⟨e₂.1.2, e₂.2⟩
          exact False.elim (horient hadj1 hadj2)
      · induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset] at he
          rcases he.2 with ⟨hadj, hmem⟩ | ⟨hadj, hmem⟩
          · exact ⟨⟨⟨(u, v), hadj⟩, hmem⟩, rfl⟩
          · exact ⟨⟨⟨(v, u), hadj⟩, hmem⟩, Subtype.ext Sym2.eq_swap⟩
    have hE_edge : E_tree.ncard = G.edgeFinset.card := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective π hbij),
        Nat.card_eq_fintype_card, Fintype.card_coe]
    have hacyc_card := hacyc.ncard_edgeSet_add_card_connectedComponent
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card (α := V),
      Nat.card_eq_fintype_card (α := G.ConnectedComponent)] at hacyc_card
    omega
  have hB_card : B.ncard = Fintype.card (Arc D) := by
    let eNB := rootedForestNonbasicEquiv E_tree V_NB choosePos
    have hbc_card : Bᶜ.ncard = V_NB.ncard + E_tree.ncard + Fintype.card (Arc D) := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr eNB, Nat.card_sum, Nat.card_sum,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, add_assoc]
    have hcomp_le : Fintype.card G.ConnectedComponent ≤ Fintype.card V := by
      rw [← hV_card, ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have htot := B.ncard_add_ncard_compl (Set.toFinite B)
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum] at htot
    omega
  refine ⟨hB_card, fun z hAz hz_out ↦ ?_⟩
  have hconst : ∀ {u w : V}, G.Reachable u w → z (.inl u) = z (.inl w) := by
    intro u w ⟨p⟩
    induction p with
    | nil => rfl
    | @cons u x w hadj _ ih =>
      have hsub : ∀ {a b : V}, (treeSubdigraph D E_tree).Adj a b → z (.inl a) = z (.inl b) := by
        intro a b ⟨hab, hmem⟩
        let e : Arc D := ⟨(a, b), hab⟩
        have heq := congrFun hAz e
        rw [tvSplitMatrix_real_mulVec hD, Pi.zero_apply] at heq
        have hp0 : z (.inr (.inl e)) = 0 := hz_out (.inr (.inl e)) (fun h ↦ h.1 hmem)
        have hn0 : z (.inr (.inr e)) = 0 := hz_out (.inr (.inr e)) (fun h ↦ h.1 hmem)
        linarith
      exact (hadj.2.elim hsub fun h ↦ (hsub h).symm).trans ih
  have hx0 : ∀ v : V, z (.inl v) = 0 := fun v ↦ by
    obtain ⟨r, ⟨hrC, hrNB⟩, _⟩ := hroot (G.connectedComponentMk v)
    have hreach : G.Reachable v r := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hrC
      exact SimpleGraph.ConnectedComponent.eq.mp hrC.symm
    rw [hconst hreach, hz_out (.inl r) (by simp [hrNB])]
  ext j
  rcases j with v | (e | e)
  · exact hx0 v
  · by_cases he : e ∈ E_tree
    · exact hz_out (.inr (.inl e)) (fun h ↦ h.1 he)
    · cases hc : choosePos e
      · exact hz_out (.inr (.inl e)) (fun h ↦ by simp [hc] at h)
      · have hn0 : z (.inr (.inr e)) = 0 := hz_out (.inr (.inr e)) (fun h ↦ by simp [hc] at h)
        have heq := congrFun hAz e
        rw [tvSplitMatrix_real_mulVec hD, hx0 e.1.1, hx0 e.1.2, hn0, Pi.zero_apply] at heq
        simp only [Pi.zero_apply]
        linarith
  · by_cases he : e ∈ E_tree
    · exact hz_out (.inr (.inr e)) (fun h ↦ h.1 he)
    · cases hc : choosePos e
      · have hp0 : z (.inr (.inl e)) = 0 := hz_out (.inr (.inl e)) (fun h ↦ by simp [hc] at h)
        have heq := congrFun hAz e
        rw [tvSplitMatrix_real_mulVec hD, hx0 e.1.1, hx0 e.1.2, hp0, Pi.zero_apply] at heq
        simp only [Pi.zero_apply]
        linarith
      · exact hz_out (.inr (.inr e)) (fun h ↦ by simp [hc] at h)

/-- Singleton-forest initialization: choosing `E_tree = ∅`, `V_NB = Set.univ`, and any boolean
orientation selector `choosePos : Arc D → Bool` gives a valid basis `B` of `tvSplitMatrix D` and
a valid basic feasible solution `(B, 0)` of `tvSplitPolyhedron D Q`. -/
theorem isTvSplitBasis_singletonForest [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) (Q : ℕ) (choosePos : Arc D → Bool) :
    let B : Set (V ⊕ Arc D ⊕ Arc D) :=
      {j | match j with
        | .inl _ => False
        | .inr (.inl e) => choosePos e = true
        | .inr (.inr e) => choosePos e = false}
    IsTvSplitBasis D B ∧
      nonbasicVertices D B = Set.univ ∧
      nonbasicPosArcs D B ∩ nonbasicNegArcs D B = ∅ ∧
      IsTvSplitBasicFeasibleSolution D Q B 0 := by
  let B : Set (V ⊕ Arc D ⊕ Arc D) :=
    {j | match j with
      | .inl _ => False
      | .inr (.inl e) => choosePos e = true
      | .inr (.inr e) => choosePos e = false}
  have htree_bot : treeSubdigraph D ∅ = ⊥ := by ext u v; simp [treeSubdigraph]
  have hG_bot : (treeSubdigraph D ∅).toSimpleGraphInclusive = ⊥ := by
    rw [htree_bot]
    ext u v
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  have horient : (treeSubdigraph D ∅).IsOriented := by
    rw [htree_bot]
    exact fun _ _ h ↦ False.elim h
  have hacyc : (treeSubdigraph D ∅).toSimpleGraphInclusive.IsAcyclic :=
    hG_bot ▸ SimpleGraph.isAcyclic_bot
  have hroot : ∀ C : (treeSubdigraph D ∅).toSimpleGraphInclusive.ConnectedComponent,
      ∃! v : V, v ∈ C.supp ∧ v ∈ (Set.univ : Set V) := by
    intro C
    obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
    refine ⟨v₀, ⟨hv₀, Set.mem_univ v₀⟩, fun v ⟨hv, _⟩ ↦ ?_⟩
    have hreach : (treeSubdigraph D ∅).toSimpleGraphInclusive.Reachable v v₀ := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv hv₀
      exact SimpleGraph.ConnectedComponent.eq.mp (hv.trans hv₀.symm)
    rw [hG_bot] at hreach
    rcases hreach with ⟨p⟩
    cases p with
    | nil => rfl
    | cons hadj _ => exact False.elim hadj
  let B₀ : Set (V ⊕ Arc D ⊕ Arc D) :=
    {j | match j with
      | .inl v => v ∉ (Set.univ : Set V)
      | .inr (.inl e) => e ∉ (∅ : Set (Arc D)) ∧ choosePos e = true
      | .inr (.inr e) => e ∉ (∅ : Set (Arc D)) ∧ choosePos e = false}
  have hB_eq : B₀ = B := by
    ext j; rcases j with v | (e | e) <;> simp [B₀, B]
  obtain ⟨hbasis, hV_eq, hE_eq⟩ :=
    isTvSplitBasis_of_rootedSpanningForest hD ∅ Set.univ choosePos horient hacyc hroot
  change IsTvSplitBasis D B₀ at hbasis
  change nonbasicVertices D B₀ = Set.univ at hV_eq
  change nonbasicPosArcs D B₀ ∩ nonbasicNegArcs D B₀ = ∅ at hE_eq
  rw [hB_eq] at hbasis hV_eq hE_eq
  refine ⟨hbasis, hV_eq, hE_eq, ?_⟩
  rw [isTvSplitBasicFeasibleSolution_iff, isTvSplitBasicSolution_iff]
  refine ⟨⟨hbasis, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · intro _ _; left; rfl
  · intro _ _; rfl
  · intro _ _; rfl
  · exact mem_tvSplitPolyhedron_iff.mpr
      ⟨fun _ ↦ by simp, fun _ ↦ ⟨le_rfl, Nat.cast_nonneg Q⟩, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Unique basic solution determined by a rooted spanning forest `E_tree` with root set `V_NB`,
root assignment `xRoot : V → ℝ` taking values in `{0, Q}` on `V_NB`, and non-tree arc orientation
selector `choosePos : Arc D → Bool`. -/
theorem existsUnique_basicSolution_of_rootedSpanningForest [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsLoopless) (Q : ℕ) (E_tree : Set (Arc D)) (V_NB : Set V)
    (choosePos : Arc D → Bool)
    (horient : (treeSubdigraph D E_tree).IsOriented)
    (hacyc : (treeSubdigraph D E_tree).toSimpleGraphInclusive.IsAcyclic)
    (hroot : ∀ C : (treeSubdigraph D E_tree).toSimpleGraphInclusive.ConnectedComponent,
      ∃! v : V, v ∈ C.supp ∧ v ∈ V_NB)
    (xRoot : V → ℝ) (hxRoot : ∀ v ∈ V_NB, xRoot v = 0 ∨ xRoot v = (Q : ℝ)) :
    let B : Set (V ⊕ Arc D ⊕ Arc D) :=
      {j | match j with
        | .inl v => v ∉ V_NB
        | .inr (.inl e) => e ∉ E_tree ∧ choosePos e = true
        | .inr (.inr e) => e ∉ E_tree ∧ choosePos e = false}
    ∃! z : (V ⊕ Arc D ⊕ Arc D) → ℝ,
      IsTvSplitBasicSolution D Q B z ∧
        (∀ v ∈ V_NB, z (.inl v) = xRoot v) ∧
        (∀ e ∈ E_tree, z (.inr (.inl e)) = 0 ∧ z (.inr (.inr e)) = 0) ∧
        (∀ e ∉ E_tree,
          (choosePos e = true → z (.inr (.inr e)) = 0) ∧
          (choosePos e = false → z (.inr (.inl e)) = 0)) := by
  classical
  let B : Set (V ⊕ Arc D ⊕ Arc D) :=
    {j | match j with
      | .inl v => v ∉ V_NB
      | .inr (.inl e) => e ∉ E_tree ∧ choosePos e = true
      | .inr (.inr e) => e ∉ E_tree ∧ choosePos e = false}
  obtain ⟨hbasis, _, _⟩ :=
    isTvSplitBasis_of_rootedSpanningForest hD E_tree V_NB choosePos horient hacyc hroot
  change IsTvSplitBasis D B at hbasis
  let zNB : (V ⊕ Arc D ⊕ Arc D) → ℝ := fun j ↦ match j with
    | .inl v => if v ∈ V_NB then xRoot v else 0
    | .inr _ => 0
  obtain ⟨z, ⟨hAz, hzNB⟩, huniq⟩ := hbasis.existsUnique_solution zNB
  have hzV : ∀ v ∈ V_NB, z (.inl v) = xRoot v := fun v hv ↦ by
    have hnotB : Sum.inl v ∉ B := by simp [B, hv]
    simpa [zNB, hv] using hzNB (.inl v) hnotB
  have hzE : ∀ e ∈ E_tree, z (.inr (.inl e)) = 0 ∧ z (.inr (.inr e)) = 0 := fun e he ↦ by
    have hp : Sum.inr (.inl e) ∉ B := by simp [B, he]
    have hn : Sum.inr (.inr e) ∉ B := by simp [B, he]
    exact ⟨by simpa [zNB] using hzNB (.inr (.inl e)) hp,
      by simpa [zNB] using hzNB (.inr (.inr e)) hn⟩
  have hzNE : ∀ e ∉ E_tree,
      (choosePos e = true → z (.inr (.inr e)) = 0) ∧
      (choosePos e = false → z (.inr (.inl e)) = 0) := fun e he ↦ by
    refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · have hn : Sum.inr (.inr e) ∉ B := by simp [B, hc]
      simpa [zNB] using hzNB (.inr (.inr e)) hn
    · have hp : Sum.inr (.inl e) ∉ B := by simp [B, hc]
      simpa [zNB] using hzNB (.inr (.inl e)) hp
  have hzBasic : IsTvSplitBasicSolution D Q B z := by
    rw [isTvSplitBasicSolution_iff]
    refine ⟨hbasis, hAz, fun v hv ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
    · have hvNB : v ∈ V_NB := by simpa [B] using hv
      rw [hzV v hvNB]
      exact hxRoot v hvNB
    · simpa [zNB] using hzNB (.inr (.inl e)) he
    · simpa [zNB] using hzNB (.inr (.inr e)) he
  refine ⟨z, ⟨hzBasic, hzV, hzE, hzNE⟩, fun z' ⟨hz'Basic, hz'V, hz'E, hz'NE⟩ ↦ ?_⟩
  rw [isTvSplitBasicSolution_iff] at hz'Basic
  refine huniq z' ⟨hz'Basic.2.1, fun j hj ↦ ?_⟩
  rcases j with v | (e | e)
  · have hvNB : v ∈ V_NB := by simpa [B] using hj
    simp [zNB, hvNB, hz'V v hvNB]
  · by_cases he : e ∈ E_tree
    · simp [zNB, (hz'E e he).1]
    · have hc : choosePos e = false := by
        have hnot : ¬ (e ∉ E_tree ∧ choosePos e = true) := by simpa [B] using hj
        exact Bool.eq_false_iff.mpr fun htrue ↦ hnot ⟨he, htrue⟩
      simp [zNB, (hz'NE e he).2 hc]
  · by_cases he : e ∈ E_tree
    · simp [zNB, (hz'E e he).2]
    · have hc : choosePos e = true := by
        have hnot : ¬ (e ∉ E_tree ∧ choosePos e = false) := by simpa [B] using hj
        exact Bool.eq_true_of_not_eq_false fun hfalse ↦ hnot ⟨he, hfalse⟩
      simp [zNB, (hz'NE e he).1 hc]

/-- Alignment criterion for basic feasibility: if `z` is the unique basic solution associated
with a rooted spanning forest `(E_tree, V_NB)` and root values `xRoot : V → ℝ` in `{0, Q}`, and
`choosePos` is aligned with `z (.inl ·)` on every non-tree arc `e ∉ E_tree`, then `(B, z)` is a
basic feasible solution of `tvSplitPolyhedron D Q`. -/
theorem isTvSplitBasicFeasibleSolution_of_aligned_rootedSpanningForest [Fintype V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsLoopless) (Q : ℕ)
    (E_tree : Set (Arc D)) (V_NB : Set V) (choosePos : Arc D → Bool)
    (horient : (treeSubdigraph D E_tree).IsOriented)
    (hacyc : (treeSubdigraph D E_tree).toSimpleGraphInclusive.IsAcyclic)
    (hroot : ∀ C : (treeSubdigraph D E_tree).toSimpleGraphInclusive.ConnectedComponent,
      ∃! v : V, v ∈ C.supp ∧ v ∈ V_NB)
    (xRoot : V → ℝ) (hxRoot : ∀ v ∈ V_NB, xRoot v = 0 ∨ xRoot v = (Q : ℝ))
    {z : (V ⊕ Arc D ⊕ Arc D) → ℝ} :
    let B : Set (V ⊕ Arc D ⊕ Arc D) :=
      {j | match j with
        | .inl v => v ∉ V_NB
        | .inr (.inl e) => e ∉ E_tree ∧ choosePos e = true
        | .inr (.inr e) => e ∉ E_tree ∧ choosePos e = false}
    (IsTvSplitBasicSolution D Q B z ∧
        (∀ v ∈ V_NB, z (.inl v) = xRoot v) ∧
        (∀ e ∈ E_tree, z (.inr (.inl e)) = 0 ∧ z (.inr (.inr e)) = 0) ∧
        (∀ e ∉ E_tree,
          (choosePos e = true → z (.inr (.inr e)) = 0) ∧
          (choosePos e = false → z (.inr (.inl e)) = 0))) →
      (∀ e ∉ E_tree,
        (choosePos e = true → z (.inl e.1.2) ≤ z (.inl e.1.1)) ∧
        (choosePos e = false → z (.inl e.1.1) ≤ z (.inl e.1.2))) →
      IsTvSplitBasicFeasibleSolution D Q B z := by
  intro B hz halign
  rcases hz with ⟨hzBasic, hzV, hzE, hzNE⟩
  rw [isTvSplitBasicSolution_iff] at hzBasic
  have hbasis :=
    (isTvSplitBasis_of_rootedSpanningForest hD E_tree V_NB choosePos horient hacyc hroot).1
  change IsTvSplitBasis D B at hbasis
  have hAz : ((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ z = 0 := hzBasic.2.1
  have harc_eq : ∀ e : Arc D,
      z (.inl e.1.1) - z (.inl e.1.2) = z (.inr (.inl e)) - z (.inr (.inr e)) := fun e ↦ by
    have heq := congrFun hAz e
    rw [tvSplitMatrix_real_mulVec hD, Pi.zero_apply] at heq
    linarith
  let G := (treeSubdigraph D E_tree).toSimpleGraphInclusive
  have hconst : ∀ {u w : V}, G.Reachable u w → z (.inl u) = z (.inl w) := by
    intro u w ⟨p⟩
    induction p with
    | nil => rfl
    | @cons u x w hadj _ ih =>
      have hsub : ∀ {a b : V}, (treeSubdigraph D E_tree).Adj a b → z (.inl a) = z (.inl b) := by
        intro a b ⟨hab, hmem⟩
        let e : Arc D := ⟨(a, b), hab⟩
        have heq := harc_eq e
        have hp0 : z (.inr (.inl e)) = 0 := (hzE e hmem).1
        have hn0 : z (.inr (.inr e)) = 0 := (hzE e hmem).2
        linarith
      exact (hadj.2.elim hsub fun h ↦ (hsub h).symm).trans ih
  have hv_box : ∀ u : V, 0 ≤ z (.inl u) ∧ z (.inl u) ≤ (Q : ℝ) := fun u ↦ by
    obtain ⟨r, ⟨hrC, hrNB⟩, _⟩ := hroot (G.connectedComponentMk u)
    have hreach : G.Reachable u r := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hrC
      exact SimpleGraph.ConnectedComponent.eq.mp hrC.symm
    have hu_eq : z (.inl u) = xRoot r := (hconst hreach).trans (hzV r hrNB)
    rcases hxRoot r hrNB with h0 | hQ
    · rw [hu_eq, h0]
      exact ⟨le_rfl, Nat.cast_nonneg Q⟩
    · rw [hu_eq, hQ]
      exact ⟨Nat.cast_nonneg Q, le_rfl⟩
  have harc_nn : ∀ e : Arc D, 0 ≤ z (.inr (.inl e)) ∧ 0 ≤ z (.inr (.inr e)) := fun e ↦ by
    by_cases he : e ∈ E_tree
    · exact ⟨le_of_eq (hzE e he).1.symm, le_of_eq (hzE e he).2.symm⟩
    · have heq := harc_eq e
      cases hc : choosePos e
      · have hp0 : z (.inr (.inl e)) = 0 := (hzNE e he).2 hc
        have hle : z (.inl e.1.1) ≤ z (.inl e.1.2) := (halign e he).2 hc
        exact ⟨le_of_eq hp0.symm, by linarith⟩
      · have hn0 : z (.inr (.inr e)) = 0 := (hzNE e he).1 hc
        have hle : z (.inl e.1.2) ≤ z (.inl e.1.1) := (halign e he).1 hc
        exact ⟨by linarith, le_of_eq hn0.symm⟩
  rw [isTvSplitBasicFeasibleSolution_iff, isTvSplitBasicSolution_iff]
  exact ⟨⟨hbasis, hzBasic.2⟩, mem_tvSplitPolyhedron_iff.mpr ⟨harc_eq, hv_box, harc_nn⟩⟩

end RootedForestConverse

/-! ### Simplex subtree budget changes and pivot efficiency weights -/

section BudgetChangesAndWeights

variable {V : Type*} [Fintype V]

/-- Predicted change $\Delta H_z$ in the separable budget $H(x) = \sum_v H_v(x_v)$ upon
incrementing `x` by `charVec T` on a subtree vertex set `T : Set V`:
$\sum_{w \in T} (H_w(x_w + 1) - H_w(x_w))$. -/
noncomputable def subtreeBudgetChangeUp (H : V → ℝ → ℝ) (x : V → ℤ) (T : Set V) : ℝ :=
  ∑ w : V, (charVec T w : ℝ) * (H w ((x w : ℝ) + 1) - H w (x w : ℝ))

lemma subtreeBudgetChangeUp_def (H : V → ℝ → ℝ) (x : V → ℤ) (T : Set V) :
    subtreeBudgetChangeUp H x T =
      ∑ w : V, (charVec T w : ℝ) * (H w ((x w : ℝ) + 1) - H w (x w : ℝ)) := by rfl

@[simp, grind =] theorem subtreeBudgetChangeUp_apply (H : V → ℝ → ℝ) (x : V → ℤ) (T : Set V) :
    subtreeBudgetChangeUp H x T =
      ∑ w : V, (charVec T w : ℝ) * (H w ((x w : ℝ) + 1) - H w (x w : ℝ)) := by rfl

/-- Predicted change $\Delta H_z$ in the separable budget $H(x) = \sum_v H_v(x_v)$ upon
decrementing `x` by `charVec T` on a subtree vertex set `T : Set V`:
$\sum_{w \in T} (H_w(x_w - 1) - H_w(x_w))$. -/
noncomputable def subtreeBudgetChangeDown (H : V → ℝ → ℝ) (x : V → ℤ) (T : Set V) : ℝ :=
  ∑ w : V, (charVec T w : ℝ) * (H w ((x w : ℝ) - 1) - H w (x w : ℝ))

lemma subtreeBudgetChangeDown_def (H : V → ℝ → ℝ) (x : V → ℤ) (T : Set V) :
    subtreeBudgetChangeDown H x T =
      ∑ w : V, (charVec T w : ℝ) * (H w ((x w : ℝ) - 1) - H w (x w : ℝ)) := by rfl

@[simp, grind =] theorem subtreeBudgetChangeDown_apply (H : V → ℝ → ℝ) (x : V → ℤ) (T : Set V) :
    subtreeBudgetChangeDown H x T =
      ∑ w : V, (charVec T w : ℝ) * (H w ((x w : ℝ) - 1) - H w (x w : ℝ)) := by rfl

/-- Exact budget increment identity:
`tvBudget H (x + charVec T) - tvBudget H x = subtreeBudgetChangeUp H x T`. -/
theorem tvBudget_add_charVec_sub (H : V → ℝ → ℝ) (x : V → ℤ) (T : Set V) :
    tvBudget H (x + charVec T) - tvBudget H x = subtreeBudgetChangeUp H x T := by
  classical
  simp only [tvBudget_apply, subtreeBudgetChangeUp_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w ∈ T
  · rw [Pi.add_apply, charVec_of_mem hw]; simp
  · rw [Pi.add_apply, charVec_of_notMem hw]; simp

/-- Exact budget decrement identity:
`tvBudget H (x - charVec T) - tvBudget H x = subtreeBudgetChangeDown H x T`. -/
theorem tvBudget_sub_charVec_sub (H : V → ℝ → ℝ) (x : V → ℤ) (T : Set V) :
    tvBudget H (x - charVec T) - tvBudget H x = subtreeBudgetChangeDown H x T := by
  classical
  simp only [tvBudget_apply, subtreeBudgetChangeDown_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w ∈ T
  · rw [Pi.sub_apply, charVec_of_mem hw]; simp
  · rw [Pi.sub_apply, charVec_of_notMem hw]; simp

end BudgetChangesAndWeights

section EfficiencyWeight

/-- Pivot efficiency weighting function $w(\Delta H, p)$ equal to `1` when `ΔH ≤ 0` and
`(1 + ΔH) ^ p` when `ΔH > 0`. -/
noncomputable def pivotEfficiencyWeight (ΔH p : ℝ) : ℝ :=
  if ΔH ≤ 0 then 1 else (1 + ΔH) ^ p

lemma pivotEfficiencyWeight_def (ΔH p : ℝ) :
    pivotEfficiencyWeight ΔH p = if ΔH ≤ 0 then 1 else (1 + ΔH) ^ p := by rfl

@[simp] theorem pivotEfficiencyWeight_of_nonpos {ΔH : ℝ} (hΔH : ΔH ≤ 0) (p : ℝ) :
    pivotEfficiencyWeight ΔH p = 1 :=
  ite_eq_left_iff.mpr fun h ↦ (h hΔH).elim

@[simp] theorem pivotEfficiencyWeight_of_pos {ΔH : ℝ} (hΔH : 0 < ΔH) (p : ℝ) :
    pivotEfficiencyWeight ΔH p = (1 + ΔH) ^ p :=
  ite_eq_right_iff.mpr fun h ↦ ((not_le_of_gt hΔH) h).elim

@[simp] theorem pivotEfficiencyWeight_zero_right (ΔH : ℝ) :
    pivotEfficiencyWeight ΔH 0 = 1 := by
  by_cases h : ΔH ≤ 0
  · simp [h]
  · simp [pivotEfficiencyWeight_of_pos (lt_of_not_ge h)]

/-- `pivotEfficiencyWeight ΔH p` is strictly positive for all `ΔH, p : ℝ`. -/
theorem pivotEfficiencyWeight_pos (ΔH p : ℝ) : 0 < pivotEfficiencyWeight ΔH p := by
  by_cases h : ΔH ≤ 0
  · simp [h]
  · have hpos : 0 < ΔH := lt_of_not_ge h
    rw [pivotEfficiencyWeight_of_pos hpos]
    exact Real.rpow_pos_of_pos (by linarith) p

/-- For fixed `ΔH : ℝ`, `pivotEfficiencyWeight ΔH` is monotone in the weighting exponent `p`. -/
theorem pivotEfficiencyWeight_mono_right (ΔH : ℝ) :
    Monotone (pivotEfficiencyWeight ΔH) := by
  intro p₁ p₂ hp
  by_cases h : ΔH ≤ 0
  · simp [h]
  · have hpos : 0 < ΔH := lt_of_not_ge h
    rw [pivotEfficiencyWeight_of_pos hpos, pivotEfficiencyWeight_of_pos hpos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hp

end EfficiencyWeight

end

end Papers.arxiv_2508_05822
