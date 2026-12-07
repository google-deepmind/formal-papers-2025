module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Buslov, "When a forest, narrowed to
   an atom of subset algebra, turns out to be a tree", arXiv:2501.19068,
   https://arxiv.org/abs/2501.19068v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19068.Defs
public import Papers.arxiv_2501_19068.OutgoingArcs
public import Papers.arxiv_2501_19068.TreePartition

/-!
# Main Atom-Tree Theorems, Detachment, Predecessor Forests, and Specializations

This module formalizes the boundary-elimination theorem preserving a forest tree, the full proof
of the atom-tree hypothesis, incoming-subtree detachment, the tree-partition reformulation, the
predecessor-forest restriction theorem, and the specializations to unweighted digraphs and
undirected graphs for Vasily Buslov, *"When a forest, narrowed to an atom of subset algebra, turns
out to be a tree"* (`arXiv:2501.19068v3`), under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2501.19068v3`):
  - Lines 1111--1230 (Section 7.3, Figure 8, Theorem 4, Remark 6):
    `incomingSubtreeUnion`, `thm4_exists_inBoundary_empty_preserving_tree`.
  - Lines 1234--1283 (Section 8.1, Theorem 5, Proposition 2, Theorem 5'):
    `thm5_induce_atom_isInTree`, `thm5_atomTreeHypothesis`,
    `prop2_detach_incoming_subtrees`, `thm5_prime_atoms_isTreePartition`.
  - Lines 1395--1417 (Section 8.2, Theorem 6): `thm6_pred_induce_atom_isInTree`.
  - Lines 1512--1524 (Section 8.3, Theorem 7): `unitWeightedDigraph`,
    `unitWeightedDigraph_minKInForests_eq`, `thm7_unweighted_induce_atom_isInTree`,
    `unweighted_forestAlgebra_eq_card_of_lt`, `unweighted_eq_singleton_of_mem_forestAtoms_of_lt`.
  - Lines 1526--1530 (Section 8.4, Undirected graphs): `undirectedWeightedDigraph`,
    `reRootDigraph`, `reRootDigraph_mem_minKInForests`, `atomsAt_eq_labeledAtomsAt_of_symmetric`,
    `unlabeledAtomsAt_eq_empty_of_symmetric`, `ncard_atomsAt_eq_of_symmetric`,
    `inSubtreeVerts_mem_atomsAt_of_symmetric`, `atomTreeHypothesis_undirectedWeightedDigraph`.
-/

public section

namespace Papers.arxiv_2501_19068

open Digraph WeightedDigraph Finset Function Relation

/-! ### Section 7.3: Incoming-Subtree Union and Tree-Preserving Boundary Elimination -/

/-- Union of maximal `F`-subtrees rooted at vertices in the incoming neighborhood of `U`. -/
def incomingSubtreeUnion {V : Type*} (F : Digraph V) (U : Set V) : Set V :=
  ⋃ β ∈ inNeighborhood F U, F.inSubtreeVerts β

/-- Definitional unfolding of `incomingSubtreeUnion`. -/
theorem incomingSubtreeUnion_def {V : Type*} (F : Digraph V) (U : Set V) :
    incomingSubtreeUnion F U = ⋃ β ∈ inNeighborhood F U, F.inSubtreeVerts β := by rfl

/-- Membership characterization for `incomingSubtreeUnion`. -/
@[simp] theorem mem_incomingSubtreeUnion_iff {V : Type*} {F : Digraph V} {U : Set V}
    {v : V} :
    v ∈ incomingSubtreeUnion F U ↔ ∃ β ∈ inNeighborhood F U, v ∈ F.inSubtreeVerts β := by
  simp [incomingSubtreeUnion_def]

private lemma incomingSubtreeUnion_subset_inSubtreeVerts {V : Type*} {F : Digraph V}
    {U : Set V} {δ : V} (hUδ : U ⊆ F.inSubtreeVerts δ) :
    incomingSubtreeUnion F U ⊆ F.inSubtreeVerts δ := fun _ hv ↦ by
  obtain ⟨β, hβ, hvβ⟩ := mem_incomingSubtreeUnion_iff.mp hv
  obtain ⟨⟨γ, hγU, hβγ⟩, -⟩ := mem_inNeighborhood_iff.mp hβ
  exact Digraph.mem_inSubtreeVerts_iff.mpr ((Digraph.mem_inSubtreeVerts_iff.mp hvβ).trans
    (Digraph.mem_inSubtreeVerts_iff.mp (Digraph.mem_inSubtreeVerts_of_adj hβγ (hUδ hγU))))

private lemma inNeighborhood_incomingSubtreeUnion_eq_empty {V : Type*} (F : Digraph V)
    (U : Set V) : inNeighborhood F (incomingSubtreeUnion F U) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
  obtain ⟨⟨b, hbD, hab⟩, haD⟩ := mem_inNeighborhood_iff.mp ha
  obtain ⟨β, hβ, hbβ⟩ := mem_incomingSubtreeUnion_iff.mp hbD
  exact haD (mem_incomingSubtreeUnion_iff.mpr ⟨β, hβ, Digraph.mem_inSubtreeVerts_of_adj hab hbβ⟩)

private lemma disjoint_inForestRoots_incomingSubtreeUnion {V : Type*} (F : Digraph V)
    (U : Set V) : Disjoint F.inForestRoots (incomingSubtreeUnion F U) :=
  Set.disjoint_left.mpr fun r hr hrD ↦ by
    obtain ⟨β, hβ, hrβ⟩ := mem_incomingSubtreeUnion_iff.mp hrD
    obtain ⟨⟨γ, -, hβγ⟩, -⟩ := mem_inNeighborhood_iff.mp hβ
    rcases (Digraph.mem_inSubtreeVerts_iff.mp hrβ).cases_head with rfl | ⟨w, hrw, -⟩
    · exact (Digraph.mem_inForestRoots_iff.mp hr) γ hβγ
    · exact (Digraph.mem_inForestRoots_iff.mp hr) w hrw

private lemma inForestRoots_subset_treePartitionRoots_atomsAt {V : Type*} [Finite V]
    (W : WeightedDigraph V) (k : ℕ) (F : Digraph V) :
    F.inForestRoots ⊆ treePartitionRoots F (atomsAt W k) := fun r hr ↦
  mem_treePartitionRoots_iff.mpr ⟨SetAlgebra.atomThrough _ r,
    mem_atomsAt_iff.mpr
      (Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms _ r),
    SetAlgebra.self_mem_atomThrough _ r,
    fun w hw ↦ (Digraph.mem_inForestRoots_iff.mp hr) w.1 (F.induce_adj.mp hw)⟩

private lemma mem_treePartitionRoots_atomsAt_of_mem_inNeighborhood {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} {F : Digraph V} (hF : F.IsInForest)
    {U : Set V} (hU : U ∈ atomsAt W k) {β : V} (hβ : β ∈ inNeighborhood F U) :
    β ∈ treePartitionRoots F (atomsAt W k) := by
  obtain ⟨⟨γ, hγU, hβγ⟩, hβU⟩ := mem_inNeighborhood_iff.mp hβ
  let W₀ := SetAlgebra.atomThrough (Digraph.forestGenerators (W.minKInForests k)) β
  have hW₀ : W₀ ∈ atomsAt W k := mem_atomsAt_iff.mpr
    (Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms _ β)
  have hβW₀ : β ∈ W₀ := SetAlgebra.self_mem_atomThrough _ β
  have hdisj := (Digraph.forestAtoms_disjoint_or_eq (mem_atomsAt_iff.mp hW₀)
    (mem_atomsAt_iff.mp hU)).resolve_right fun h ↦ hβU (h ▸ hβW₀)
  refine mem_treePartitionRoots_iff.mpr ⟨W₀, hW₀, hβW₀, fun ⟨w, hw⟩ hβw ↦ ?_⟩
  exact Set.disjoint_left.mp hdisj ((hF.eq_of_adj_left (F.induce_adj.mp hβw) hβγ) ▸ hw) hγU

private lemma treePartitionBlock_eq_inducedComponentVerts {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} {F : Digraph V} (hF : F.IsInForest)
    {W₀ : Set V} (hW₀ : W₀ ∈ atomsAt W k) {x : V} (hxW₀ : x ∈ W₀)
    (hsink : (F.induce W₀).IsSink ⟨x, hxW₀⟩) :
    treePartitionBlock F (treePartitionRoots F (atomsAt W k)) x = inducedComponentVerts F W₀ x := by
  let A := treePartitionRoots F (atomsAt W k)
  ext v; constructor
  · intro hv; rw [mem_treePartitionBlock_iff] at hv
    induction hv using ReflTransGen.head_induction_on with
    | refl => exact self_mem_inducedComponentVerts F hxW₀
    | @head a b hab _ ih =>
      have hab' := (Digraph.cutOutArcs_adj F A a b).mp hab
      obtain ⟨hbW₀, hxW₀', hbx⟩ := mem_inducedComponentVerts_iff.mp ih
      have haW₀ : a ∈ W₀ := by
        by_contra ha_not
        let W₁ := SetAlgebra.atomThrough (Digraph.forestGenerators (W.minKInForests k)) a
        have hW₁ : W₁ ∈ atomsAt W k := mem_atomsAt_iff.mpr
          (Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms _ a)
        have haW₁ : a ∈ W₁ := SetAlgebra.self_mem_atomThrough _ a
        have hdisj := (Digraph.forestAtoms_disjoint_or_eq (mem_atomsAt_iff.mp hW₁)
          (mem_atomsAt_iff.mp hW₀)).resolve_right fun h ↦ ha_not (h ▸ haW₁)
        exact hab'.1 (mem_treePartitionRoots_iff.mpr ⟨W₁, hW₁, haW₁, fun ⟨w, hw⟩ haw ↦
          Set.disjoint_left.mp hdisj ((hF.eq_of_adj_left (F.induce_adj.mp haw) hab'.2) ▸ hw)
            hbW₀⟩)
      exact mem_inducedComponentVerts_iff.mpr
        ⟨haW₀, hxW₀', ReflTransGen.head (F.induce_adj.mpr hab'.2) hbx⟩
  · intro hv; obtain ⟨hvW₀, _, hvx⟩ := mem_inducedComponentVerts_iff.mp hv
    have hstep : ∀ a : W₀, ReflTransGen (F.induce W₀).Adj a ⟨x, hxW₀⟩ →
        a.1 ∈ treePartitionBlock F A x := by
      intro a ha_path
      induction ha_path using ReflTransGen.head_induction_on with
      | refl => exact self_mem_treePartitionBlock F A x
      | @head a b hab _ ih =>
        have haA : a.1 ∉ A := by
          intro haA
          obtain ⟨W₁, hW₁, haW₁, hsink₁⟩ := mem_treePartitionRoots_iff.mp haA
          have heq := (Digraph.forestAtoms_disjoint_or_eq (mem_atomsAt_iff.mp hW₁)
            (mem_atomsAt_iff.mp hW₀)).resolve_left (Set.not_disjoint_iff.mpr ⟨a.1, haW₁, a.2⟩)
          subst heq; exact hsink₁ b hab
        exact mem_treePartitionBlock_iff.mpr (ReflTransGen.head
          ((Digraph.cutOutArcs_adj F A a.1 b.1).mpr ⟨haA, F.induce_adj.mp hab⟩)
          (mem_treePartitionBlock_iff.mp ih))
    exact hstep ⟨v, hvW₀⟩ hvx

private lemma mem_unlabeledAtomsAt_of_subset_incomingSubtreeUnion {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {F : Digraph V} (hF : F ∈ W.minKInForests k) {U W₀ : Set V}
    (hW₀ : W₀ ∈ atomsAt W k) {x : V} (hxW₀ : x ∈ W₀)
    (hsink : (F.induce W₀).IsSink ⟨x, hxW₀⟩)
    (hsub : treePartitionBlock F (treePartitionRoots F (atomsAt W k)) x ⊆
      incomingSubtreeUnion F U) :
    W₀ ∈ unlabeledAtomsAt W k := by
  rcases mem_labeledAtomsAt_or_mem_unlabeledAtomsAt hW₀ with hlab | hunlab
  · exfalso
    have hlab' := mem_labeledAtomsAt_iff_mem_labeledForestAtoms.mp hlab
    obtain ⟨r₀, hr₀⟩ :=
      Set.ncard_eq_one.mp (W.roots_inter_labeledAtom_ncard_eq_one hstrict hlab' hF)
    have hr₀_mem : r₀ ∈ F.inForestRoots ∩ W₀ := hr₀.symm.subset (Set.mem_singleton r₀)
    have huniq := ((W.isInForest_of_mem_minKInForests hF).induce_isInTree_iff_existsUnique_sink
      (Digraph.forestAtoms_nonempty (mem_atomsAt_iff.mp hW₀))).mp
      (W.induce_isInTree_of_mem_labeledForestAtoms hstrict hF hlab')
    have hsink_r₀ : (F.induce W₀).IsSink ⟨r₀, hr₀_mem.2⟩ := fun w hw ↦
      (Digraph.mem_inForestRoots_iff.mp hr₀_mem.1) w.1 (F.induce_adj.mp hw)
    have hxr₀ : x = r₀ := congrArg Subtype.val (huniq.unique hsink hsink_r₀)
    exact Set.disjoint_left.mp (disjoint_inForestRoots_incomingSubtreeUnion F U)
      (hxr₀ ▸ hr₀_mem.1) (hsub (self_mem_treePartitionBlock F _ x))
  · exact hunlab

private lemma setWeight_incomingSubtreeUnion_eq {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {F : Digraph V} (hF : F ∈ W.minKInForests k) {U : Set V} (hU : U ∈ atomsAt W k)
    {H : Digraph V} (hH : H ∈ W.minKInForests k) :
    W.setWeight H (incomingSubtreeUnion F U) = W.setWeight F (incomingSubtreeUnion F U) ∧
      Disjoint H.inForestRoots (incomingSubtreeUnion F U) := by
  have hF_in := W.isInForest_of_mem_minKInForests hF
  let A := treePartitionRoots F (atomsAt W k)
  let D := incomingSubtreeUnion F U
  have hroots := inForestRoots_subset_treePartitionRoots_atomsAt W k F
  have hS_fin := Set.toFinite {X ∈ treePartition F A | X ⊆ D}
  let s : Finset (Set V) := hS_fin.toFinset
  have hcov : (⋃ X ∈ s, id X) = D := by
    ext v; simp only [Set.mem_iUnion, hS_fin.mem_toFinset, id_eq, exists_prop, s]
    refine ⟨fun ⟨_, ⟨_, hXD⟩, hvX⟩ ↦ hXD hvX, fun hvD ↦ ?_⟩
    obtain ⟨β, hβ, hvβ⟩ := mem_incomingSubtreeUnion_iff.mp hvD
    have hv_u := (inSubtreeVerts_eq_sUnion_treePartition_of_mem hF_in hroots
      (mem_treePartitionRoots_atomsAt_of_mem_inNeighborhood hF_in hU hβ)) ▸ hvβ
    obtain ⟨X, ⟨hXA, hXβ⟩, hvX⟩ := Set.mem_sUnion.mp hv_u
    exact ⟨X, ⟨hXA, hXβ.trans (Set.subset_biUnion_of_mem hβ)⟩, hvX⟩
  have hdisj_s : (s : Set (Set V)).PairwiseDisjoint id :=
    (isTreePartition_iff.mp (isTreePartition_treePartition hF_in hroots)).2.1.subset
      fun _ hX ↦ (hS_fin.mem_toFinset.mp hX).1
  have hblock : ∀ X ∈ s, ∃ W₀ ∈ unlabeledAtomsAt W k, ∃ (x : V) (hx : x ∈ W₀),
      (F.induce W₀).IsSink ⟨x, hx⟩ ∧ X = inducedComponentVerts F W₀ x := by
    intro X hX; obtain ⟨hXA, hXD⟩ := hS_fin.mem_toFinset.mp hX
    obtain ⟨x, hxA, rfl⟩ := mem_treePartition_iff.mp hXA
    obtain ⟨W₀, hW₀, hxW₀, hsink⟩ := mem_treePartitionRoots_iff.mp hxA
    exact ⟨W₀, mem_unlabeledAtomsAt_of_subset_incomingSubtreeUnion hstrict hF hW₀ hxW₀ hsink hXD,
      x, hxW₀, hsink, treePartitionBlock_eq_inducedComponentVerts hF_in hW₀ hxW₀ hsink⟩
  refine ⟨?_, Set.disjoint_left.mpr fun r hrH hrD ↦ ?_⟩
  · change W.setWeight H D = W.setWeight F D
    rw [← hcov, W.setWeight_biUnion_finset H s hdisj_s, W.setWeight_biUnion_finset F s hdisj_s]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    obtain ⟨W₀, hW₀_unlab, x, hxW₀, hsink, hX_eq⟩ := hblock X hX
    exact (thm3_part2_setWeight_eq_and_arcReplace_mem hstrict hF hW₀_unlab
      ⟨x, hxW₀, hsink, hX_eq⟩).1 H hH
  · change r ∈ D at hrD; rw [← hcov, Set.mem_iUnion₂] at hrD
    obtain ⟨X, hX, hrX⟩ := hrD
    obtain ⟨W₀, hW₀_unlab, x, _, _, hX_eq⟩ := hblock X hX
    exact Set.disjoint_left.mp (W.disjoint_roots_of_mem_unlabeledForestAtoms
      (mem_unlabeledAtomsAt_iff_mem_unlabeledForestAtoms.mp hW₀_unlab) hH)
      hrH (inducedComponentVerts_subset F W₀ x (hX_eq ▸ hrX))

private lemma transGen_trans_reflTransGen {V : Type*} {r : V → V → Prop} {a b c : V}
    (hab : TransGen r a b) (hbc : ReflTransGen r b c) : TransGen r a c := by
  induction hbc with
  | refl => exact hab
  | tail _ hxy ih => exact ih.tail hxy

private lemma exists_inBoundary_empty_preserving_tree_of_incomingSubtreeUnion {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {F : Digraph V} (hF : F ∈ W.minKInForests k)
    {U : Set V} (hU : U ∈ atomsAt W k)
    {δ : V} (hδ : δ ∈ F.inForestRoots) (hUδ : U ⊆ F.inSubtreeVerts δ) :
    let D := incomingSubtreeUnion F U
    D ⊆ F.inSubtreeVerts δ ∧
      ∃ G ∈ W.minKInForests k,
        (∀ u ∈ Dᶜ, G.Adj u = F.Adj u) ∧ δ ∈ G.inForestRoots ∧ U ⊆ G.inSubtreeVerts δ ∧
        inNeighborhood G U = ∅ ∧
        (∀ E : Set V, Disjoint E (F.inSubtreeVerts δ) → Disjoint E (G.inSubtreeVerts δ)) := by
  let D := incomingSubtreeUnion F U
  have hDδ := incomingSubtreeUnion_subset_inSubtreeVerts hUδ
  have hF_in := W.isInForest_of_mem_minKInForests hF
  have hinD : F.reverse.extBoundary D = ∅ :=
    inNeighborhood_eq_reverse_extBoundary F D ▸ inNeighborhood_incomingSubtreeUnion_eq_empty F U
  have hdisjF := disjoint_inForestRoots_incomingSubtreeUnion F U
  obtain ⟨H, hH, -, hinH⟩ :=
    W.exists_inBoundary_eq_empty_of_mem_forestAtoms hstrict hF (mem_atomsAt_iff.mp hU)
  obtain ⟨hwt, hdisjH⟩ := setWeight_incomingSubtreeUnion_eq hstrict hF hU hH
  let G := F.arcReplace H D
  have hG_in := hF_in.arcReplace_of_inBoundary_eq_empty (W.isInForest_of_mem_minKInForests hH) hinD
  have hcnt : G.inForestRootCount = k := by
    have hrel := Digraph.inForestRootCount_arcReplace_add_inter F H D
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisjF, Set.disjoint_iff_inter_eq_empty.mp hdisjH,
      Set.ncard_empty, W.inForestRootCount_of_mem_minKInForests hF] at hrel; omega
  have htot : W.totalWeight G = W.totalWeight F := by
    rw [W.totalWeight_eq_setWeight_add_compl G D, W.totalWeight_eq_setWeight_add_compl F D,
      W.setWeight_arcReplace_of_subset F H (fun _ h ↦ h), W.setWeight_arcReplace_compl F H D, hwt]
  have hF_le : F ≤ W.graph := (Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hF).1).1
  have hH_le : H ≤ W.graph := (Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hH).1).1
  have hG : G ∈ W.minKInForests k := W.mem_minKInForests_of_le
    (Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hF_le hH_le D, hG_in, hcnt⟩) hF
    (le_of_eq htot)
  have hδG : δ ∈ G.inForestRoots := by
    rw [Digraph.arcReplace_inForestRoots]; exact .inr ⟨Set.disjoint_left.mp hdisjF hδ, hδ⟩
  have hinG : inNeighborhood G U = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
    obtain ⟨⟨v, hvU, huv⟩, huU⟩ := mem_inNeighborhood_iff.mp hu
    by_cases huD : u ∈ D
    · have hu_inH : u ∈ H.reverse.extBoundary U :=
        ⟨⟨v, hvU, (Digraph.arcReplace_adj_of_mem huD v).mp huv⟩, huU⟩
      rw [hinH] at hu_inH; exact hu_inH
    · exact huD (mem_incomingSubtreeUnion_iff.mpr ⟨u, mem_inNeighborhood_iff.mpr
        ⟨⟨v, hvU, (Digraph.arcReplace_adj_of_not_mem huD v).mp huv⟩, huU⟩,
        Digraph.self_mem_inSubtreeVerts F u⟩)
  have hdisj_pres : ∀ E : Set V, Disjoint E (F.inSubtreeVerts δ) →
      Disjoint E (G.inSubtreeVerts δ) := fun E hEF ↦ Set.disjoint_left.mpr fun x hxE hxG ↦ by
    have hstep : ∀ y, ReflTransGen G.Adj y δ → y ∉ F.inSubtreeVerts δ →
        δ ∉ F.inSubtreeVerts δ := fun y hpath ↦ by
      induction hpath using ReflTransGen.head_induction_on with
      | refl => exact id
      | @head a b hab _ ih =>
        intro haF
        exact ih fun hbF ↦ haF (Digraph.mem_inSubtreeVerts_of_adj
          ((Digraph.arcReplace_adj_of_not_mem (fun haD ↦ haF (hDδ haD)) b).mp hab) hbF)
    exact hstep x (Digraph.mem_inSubtreeVerts_iff.mp hxG)
      (Set.disjoint_left.mp hEF hxE) (Digraph.self_mem_inSubtreeVerts F δ)
  have hUG : U ⊆ G.inSubtreeVerts δ := by
    let A := treePartitionRoots F (atomsAt W k)
    let M_U : Set (Set V) := {X ∈ treePartition F A | X ⊆ U}
    have hblk_in : ∀ {γ : V} (hγ : γ ∈ U), let r := ((F.induce U).inForestRoot ⟨γ, hγ⟩).1
        r ∈ A ∧ treePartitionBlock F A r ⊆ U ∧ γ ∈ treePartitionBlock F A r := fun {γ} hγ ↦ by
      let r := (F.induce U).inForestRoot ⟨γ, hγ⟩
      have hrs := (hF_in.induce U).inForestRoot_isSink ⟨γ, hγ⟩
      have heq := treePartitionBlock_eq_inducedComponentVerts hF_in hU r.2 hrs
      exact ⟨mem_treePartitionRoots_iff.mpr ⟨U, hU, r.2, hrs⟩,
        heq ▸ inducedComponentVerts_subset F U r.1,
        heq ▸ mem_inducedComponentVerts_inForestRoot hF_in hγ⟩
    have hMU_ne : M_U.Nonempty := by
      obtain ⟨u₀, hu₀⟩ := Digraph.forestAtoms_nonempty (mem_atomsAt_iff.mp hU)
      obtain ⟨hr₀A, hsub, _⟩ := hblk_in hu₀
      exact ⟨treePartitionBlock F A _, ⟨mem_treePartition_iff.mpr ⟨_, hr₀A, rfl⟩, hsub⟩⟩
    obtain ⟨Xζ, ⟨hXζA, hXζU⟩, hXζ_unreach⟩ :=
      lemma7_exists_unreachable_block_in_treePartition hF_in (M := M_U) (fun _ h ↦ h.1) hMU_ne
    obtain ⟨ζ, _, rfl⟩ := mem_treePartition_iff.mp hXζA
    have hζU : ζ ∈ U := hXζU (self_mem_treePartitionBlock F A ζ)
    have hunreach : ∀ d ∈ D, ¬ ReflTransGen F.Adj ζ d := fun d hd hζd ↦ by
      obtain ⟨β, hβ, hdβ⟩ := mem_incomingSubtreeUnion_iff.mp hd
      obtain ⟨⟨γ, hγU, hβγ⟩, -⟩ := mem_inNeighborhood_iff.mp hβ
      have hζγ_t : TransGen F.Adj ζ γ := TransGen.tail'
        (hζd.trans (Digraph.mem_inSubtreeVerts_iff.mp hdβ)) hβγ
      obtain ⟨hrγA, hY_sub, hγY⟩ := hblk_in hγU
      by_cases heq : treePartitionBlock F A ((F.induce U).inForestRoot ⟨γ, hγU⟩).1 =
          treePartitionBlock F A ζ
      · exact hF_in.isAcyclic ζ (transGen_trans_reflTransGen hζγ_t
          (reflTransGen_of_cutOutArcs ((mem_treePartitionBlock_iff).mp (heq ▸ hγY))))
      · exact hXζ_unreach _ ⟨⟨mem_treePartition_iff.mpr ⟨_, hrγA, rfl⟩, hY_sub⟩, heq⟩
          ζ (self_mem_treePartitionBlock F A ζ) γ hγY hζγ_t.to_reflTransGen
    obtain ⟨r', hr', hUr'⟩ :=
      Digraph.forestAtom_subset_inSubtreeVerts hG hG_in (mem_atomsAt_iff.mp hU)
    have hr'_eq : r' = δ := by
      by_contra hne
      exact Set.disjoint_left.mp (hG_in.pairwiseDisjoint_inSubtreeVerts hr' hδG hne)
        (hUr' hζU) (Digraph.mem_inSubtreeVerts_iff.mpr
          ((claim4_path_invariance_of_unreachable H hunreach δ).mpr
            (Digraph.mem_inSubtreeVerts_iff.mp (hUδ hζU))))
    exact hr'_eq ▸ hUr'
  exact ⟨hDδ, G, hG, fun _ hu ↦ Digraph.adj_arcReplace_eq_of_not_mem hu,
    hδG, hUG, hinG, hdisj_pres⟩

/-- Under strict convexity at `k`, given a minimal forest `F` and an atom `U` inside the tree
rooted at `δ`, there exists a vertex subset `D ⊆ F.inSubtreeVerts δ` and a minimal forest `G`
agreeing with `F` outside `D` that eliminates all incoming arcs to `U`, keeps `U` in the
`G`-tree rooted at `δ`, and preserves disjointness from that tree. -/
theorem thm4_exists_inBoundary_empty_preserving_tree {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {F : Digraph V} (hF : F ∈ W.minKInForests k)
    {U : Set V} (hU : U ∈ atomsAt W k)
    {δ : V} (hδ : δ ∈ F.inForestRoots) (hUδ : U ⊆ F.inSubtreeVerts δ) :
    ∃ D ⊆ F.inSubtreeVerts δ, ∃ G ∈ W.minKInForests k,
      (∀ u ∈ Dᶜ, G.Adj u = F.Adj u) ∧
      δ ∈ G.inForestRoots ∧
      U ⊆ G.inSubtreeVerts δ ∧
      inNeighborhood G U = ∅ ∧
      (∀ E : Set V, Disjoint E (F.inSubtreeVerts δ) → Disjoint E (G.inSubtreeVerts δ)) := by
  obtain ⟨hDδ, G, hG, hcompl, hδG, hUG, hinG, hdisj⟩ :=
    exists_inBoundary_empty_preserving_tree_of_incomingSubtreeUnion hstrict hF hU hδ hUδ
  exact ⟨incomingSubtreeUnion F U, hDδ, G, hG, hcompl, hδG, hUG, hinG, hdisj⟩

/-! ### Section 8.1: Main Atom-Tree Theorem, Subtree Detachment, and Tree Partition of Atoms -/

private lemma induce_atom_isInTree_of_isStrictConvexAt {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k) :
    AtomTreeHypothesis W k := by
  rw [atomTreeHypothesis_iff]
  intro F hF U hU
  rcases mem_labeledAtomsAt_or_mem_unlabeledAtomsAt hU with hlab | hunlab
  · exact W.induce_isInTree_of_mem_labeledForestAtoms hstrict hF
      (mem_labeledAtomsAt_iff_mem_labeledForestAtoms.mp hlab)
  · by_contra hnot_tree
    have hF_in := W.isInForest_of_mem_minKInForests hF
    obtain ⟨u₀, hu₀⟩ := Digraph.forestAtoms_nonempty (mem_atomsAt_iff.mp hU)
    let x₀ : U := (F.induce U).inForestRoot ⟨u₀, hu₀⟩
    have hx₀ : (F.induce U).IsSink x₀ := (hF_in.induce U).inForestRoot_isSink ⟨u₀, hu₀⟩
    have hnot_uniq : ¬ ∃! r : U, (F.induce U).IsSink r := by
      rwa [← hF_in.induce_isInTree_iff_existsUnique_sink ⟨u₀, hu₀⟩]
    have hex_y₀ : ∃ y₀ : U, (F.induce U).IsSink y₀ ∧ y₀ ≠ x₀ := by
      by_contra hall; push Not at hall; exact hnot_uniq ⟨x₀, hx₀, hall⟩
    obtain ⟨y₀, hy₀, hyx₀⟩ := hex_y₀
    have hdisjF := W.disjoint_roots_of_mem_unlabeledForestAtoms
      (mem_unlabeledAtomsAt_iff_mem_unlabeledForestAtoms.mp hunlab) hF
    obtain ⟨v₁, hv₁U, hxv₁⟩ := (isSink_induce_iff_exists_adj_not_mem hF_in hdisjF x₀.2).mp hx₀
    obtain ⟨v₂, hv₂U, hyv₂⟩ := (isSink_induce_iff_exists_adj_not_mem hF_in hdisjF y₀.2).mp hy₀
    let e₁ : V × V := (x₀.1, v₁)
    let e₂ : V × V := (y₀.1, v₂)
    have he₁₂ : e₁ ≠ e₂ := fun h ↦ hyx₀ (Subtype.ext (congrArg Prod.fst h).symm)
    have he₁_from : e₁ ∈ outArcsFrom F U := mem_outArcsFrom_iff.mpr ⟨x₀.2, hv₁U, hxv₁⟩
    have he₂_from : e₂ ∈ outArcsFrom F U := mem_outArcsFrom_iff.mpr ⟨y₀.2, hv₂U, hyv₂⟩
    let B := Digraph.forestGenerators (W.minKInForests k)
    let E₁ := SetAlgebra.atomThrough B v₁
    let S := SetAlgebra.atomThrough B v₂
    have hE₁_atom : E₁ ∈ Digraph.forestAtoms (W.minKInForests k) :=
      Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms B v₁
    have hS_atom : S ∈ Digraph.forestAtoms (W.minKInForests k) :=
      Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms B v₂
    have hv₁E₁ : v₁ ∈ E₁ := SetAlgebra.self_mem_atomThrough B v₁
    have hv₂S : v₂ ∈ S := SetAlgebra.self_mem_atomThrough B v₂
    have hE₁S : E₁ ≠ S := fun heq ↦ he₁₂ <|
      cor1_atMostOne_outArc_to_atom hstrict hF hunlab (mem_atomsAt_iff.mpr hE₁_atom)
        ((mem_outArcsBetween_iff (e := e₁)).mpr ⟨x₀.2, hv₁U, hv₁E₁, hxv₁⟩)
        ((mem_outArcsBetween_iff (e := e₂)).mpr ⟨y₀.2, hv₂U, heq ▸ hv₂S, hyv₂⟩)
    have hunlab_of : ∀ {x v : V} {A : Set V} (hx : x ∈ U) (hvU : v ∉ U) (hxv : F.Adj x v)
        (hA : A ∈ Digraph.forestAtoms (W.minKInForests k)) (hvA : v ∈ A) (e : V × V),
        e ∈ outArcsFrom F U → e ≠ (x, v) → A ∈ unlabeledAtomsAt W k :=
      fun hx hvU hxv hA hvA e he hne ↦
        (mem_labeledAtomsAt_or_mem_unlabeledAtomsAt (mem_atomsAt_iff.mpr hA)).resolve_left
          fun hlab ↦ hne <| Set.mem_singleton_iff.mp <|
            (thm2_unique_outArc_of_enters_labeledAtom hstrict hF hunlab hlab
              ((mem_outArcsBetween_iff (e := (_, _))).mpr ⟨hx, hvU, hvA, hxv⟩)) ▸ he
    have hE₁_unlab := hunlab_of x₀.2 hv₁U hxv₁ hE₁_atom hv₁E₁ e₂ he₂_from he₁₂.symm
    have hS_unlab := hunlab_of y₀.2 hv₂U hyv₂ hS_atom hv₂S e₁ he₁_from he₁₂
    have hnot_both_out : ∀ {G : Digraph V}, G ∈ W.minKInForests k → ∀ {rU r₁ r₂ : V},
        rU ∈ G.inForestRoots → r₁ ∈ G.inForestRoots → r₂ ∈ G.inForestRoots →
        rU ≠ r₁ → rU ≠ r₂ → U ⊆ G.inSubtreeVerts rU →
        E₁ ⊆ G.inSubtreeVerts r₁ → S ⊆ G.inSubtreeVerts r₂ → False := by
      intro G hG rU r₁ r₂ hrU hr₁ hr₂ hne₁ hne₂ hUG hE₁G hSG
      have hG_in := W.isInForest_of_mem_minKInForests hG
      exact he₁₂ <| lemma3_atMostOne_outArc_outside_tree hstrict hF hG hunlab hrU hUG
        ⟨he₁_from, Set.disjoint_right.mp (hG_in.pairwiseDisjoint_inSubtreeVerts hrU hr₁ hne₁)
          (hE₁G hv₁E₁)⟩
        ⟨he₂_from, Set.disjoint_right.mp (hG_in.pairwiseDisjoint_inSubtreeVerts hrU hr₂ hne₂)
          (hSG hv₂S)⟩
    have hnot_triple : ¬ (atomTripleSeparateForests (W.minKInForests k) U E₁ S).Nonempty := by
      rintro ⟨G, hG⟩
      rcases mem_atomTripleSeparateForests_iff.mp hG with
        ⟨hG, rU, hrU, r₁, hr₁, r₂, hr₂, hrU₁, _, hrU₂, hUG, hE₁G, hSG⟩
      exact hnot_both_out hG hrU hr₁ hr₂ hrU₁ hrU₂ hUG hE₁G hSG
    have hnot_splitU : ¬ (atomSplitForests (W.minKInForests k) U E₁ S).Nonempty := by
      rintro ⟨G, hG⟩
      rcases mem_atomSplitForests_iff.mp hG with
        ⟨hG, rU, hrU, r₁₂, hr₁₂, hr_ne, hUG, hE₁G, hSG⟩
      exact hnot_both_out hG hrU hr₁₂ hr₁₂ hr_ne hr_ne hUG hE₁G hSG
    have hsplitE₁ : (atomSplitForests (W.minKInForests k) E₁ U S).Nonempty := by
      have harr := lemma2_three_atoms_arrangement (fun _ hH ↦ W.isInForest_of_mem_minKInForests hH)
        (mem_atomsAt_iff.mp hU) hE₁_atom hS_atom
        (fun h ↦ hv₁U (h ▸ hv₁E₁)) hE₁S (fun h ↦ hv₂U (h ▸ hv₂S))
      tauto
    obtain ⟨G₀, hG₀⟩ := hsplitE₁
    rcases mem_atomSplitForests_iff.mp hG₀ with
      ⟨hG₀, rE₁, hrE₁, rUS, hrUS, hr_ne, hE₁G₀, hUG₀, _⟩
    obtain ⟨_, _, G, hG, -, hrUS_G, hUG, hinG, hdisj_pres⟩ :=
      thm4_exists_inBoundary_empty_preserving_tree hstrict hG₀ hU hrUS hUG₀
    have hdisj_E₁G₀ : Disjoint E₁ (G₀.inSubtreeVerts rUS) :=
      ((W.isInForest_of_mem_minKInForests hG₀).pairwiseDisjoint_inSubtreeVerts
        hrE₁ hrUS hr_ne).mono_left hE₁G₀
    exact he₁₂ <| (lemma4_atMostOne_outArc_to_union_of_inBoundary_empty hstrict hunlab hE₁_unlab
      hS_unlab hG hinG hrUS_G hUG (.inl (hdisj_pres E₁ hdisj_E₁G₀)) hF)
      ((mem_outArcsBetween_iff (e := e₁)).mpr ⟨x₀.2, hv₁U, .inl hv₁E₁, hxv₁⟩)
      ((mem_outArcsBetween_iff (e := e₂)).mpr ⟨y₀.2, hv₂U, .inr hv₂S, hyv₂⟩)

/-- Unconditional validity of the atom-tree hypothesis: for every weighted digraph `W` on a
finite vertex type and every `k`, restricting any minimal `k`-component entering forest to any atom
of `algebraAt W k` produces an entering tree. -/
theorem thm5_atomTreeHypothesis {V : Type*} [Finite V] (W : WeightedDigraph V) (k : ℕ) :
    AtomTreeHypothesis W k :=
  thm1_atomTreeHypothesis_of_strictConvex (fun _ hj ↦ induce_atom_isInTree_of_isStrictConvexAt hj)
    k

/-- Every minimal `k`-component entering forest `F` of `W`, when induced on any atom `E` of
`algebraAt W k`, is an entering tree. -/
theorem thm5_induce_atom_isInTree {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} {F : Digraph V}
    (hF : F ∈ W.minKInForests k) {E : Set V} (hE : E ∈ atomsAt W k) :
    (F.induce E).IsInTree :=
  atomTreeHypothesis_iff.mp (thm5_atomTreeHypothesis W k) F hF E hE

private lemma reflTransGen_root_of_mem_of_not_mem {V : Type*} {F : Digraph V} (hF : F.IsInForest)
    {U : Set V} {ζ : U} (hT : (F.induce U).IsStrictRootedInTree ζ)
    {u β : V} (hu : u ∈ U) (hβ : β ∉ U) (huβ : ReflTransGen F.Adj u β) :
    ReflTransGen F.Adj ζ.1 β := by
  have hstep : ∀ a : U, ReflTransGen (F.induce U).Adj a ζ →
      ReflTransGen F.Adj a.1 β → ReflTransGen F.Adj ζ.1 β := fun a hpath haβ ↦ by
    induction hpath using ReflTransGen.head_induction_on with
    | refl => exact haβ
    | @head a b hab _ ih =>
      rcases haβ.cases_head with heq | ⟨w, haw, hwβ⟩
      · exact (hβ (heq ▸ a.2)).elim
      · exact ih ((hF.eq_of_adj_left haw (F.induce_adj.mp hab)) ▸ hwβ)
  obtain ⟨p, -, -⟩ := hT.2.2 ⟨u, hu⟩
  exact hstep ⟨u, hu⟩ (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩) huβ

/-- Under strict convexity at `k`, for any minimal forest `F` and atom `U`, the incoming-subtree
union `D := incomingSubtreeUnion F U` is disjoint from `U`, decomposes as a pairwise-disjoint
union of `F.inSubtreeVerts β` over `β ∈ inNeighborhood F U`, and can be detached (replacing arcs on
`D` only) to yield a minimal `k`-component forest `G` with `inNeighborhood G U = ∅`. -/
theorem prop2_detach_incoming_subtrees {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {F : Digraph V} (hF : F ∈ W.minKInForests k)
    {U : Set V} (hU : U ∈ atomsAt W k) :
    let D := incomingSubtreeUnion F U
    Disjoint D U ∧
      (inNeighborhood F U).PairwiseDisjoint F.inSubtreeVerts ∧
      ∃ G ∈ W.minKInForests k,
        (∀ u ∈ Dᶜ, G.Adj u = F.Adj u) ∧ inNeighborhood G U = ∅ := by
  have hF_in := W.isInForest_of_mem_minKInForests hF
  obtain ⟨ζ, hT⟩ := ((hF_in.induce_isInTree_tfae
    (Digraph.forestAtoms_nonempty (mem_atomsAt_iff.mp hU))).out 1 2).mp
      (thm5_induce_atom_isInTree hF hU)
  have hin_to_root : ∀ β ∈ inNeighborhood F U, TransGen F.Adj β ζ.1 := fun β hβ ↦ by
    obtain ⟨⟨γ, hγU, hβγ⟩, -⟩ := mem_inNeighborhood_iff.mp hβ
    have hstep : ∀ a : U, ReflTransGen (F.induce U).Adj a ζ →
        ReflTransGen F.Adj a.1 ζ.1 := fun a hpath ↦ by
      induction hpath using ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head a b hab _ ih => exact .head (F.induce_adj.mp hab) ih
    obtain ⟨p, -, -⟩ := hT.2.2 ⟨γ, hγU⟩
    exact TransGen.head' hβγ (hstep ⟨γ, hγU⟩ (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩))
  have hnot_sub : ∀ {β₁ β₂ : V}, β₁ ∈ inNeighborhood F U → β₂ ∈ inNeighborhood F U →
      β₁ ≠ β₂ → ¬ F.inSubtreeVerts β₁ ⊆ F.inSubtreeVerts β₂ := fun hβ₁ hβ₂ hne hsub ↦ by
    obtain ⟨⟨γ₁, hγ₁U, hβ₁γ₁⟩, -⟩ := mem_inNeighborhood_iff.mp hβ₁
    rcases (Digraph.mem_inSubtreeVerts_iff.mp
        (hsub (Digraph.self_mem_inSubtreeVerts F _))).cases_head with
      rfl | ⟨w, hβ₁w, hwβ₂⟩
    · exact hne rfl
    · exact hF_in.isAcyclic _ (transGen_trans_reflTransGen (hin_to_root _ hβ₂)
        (reflTransGen_root_of_mem_of_not_mem hF_in hT hγ₁U (mem_inNeighborhood_iff.mp hβ₂).2
          ((hF_in.eq_of_adj_left hβ₁w hβ₁γ₁) ▸ hwβ₂)))
  refine ⟨Set.disjoint_left.mpr fun v hvD hvU ↦ ?_, fun β₁ hβ₁ β₂ hβ₂ hne ↦ ?_, ?_⟩
  · obtain ⟨β, hβ, hvβ⟩ := mem_incomingSubtreeUnion_iff.mp hvD
    exact hF_in.isAcyclic β (transGen_trans_reflTransGen (hin_to_root β hβ)
      (reflTransGen_root_of_mem_of_not_mem hF_in hT hvU (mem_inNeighborhood_iff.mp hβ).2
        (Digraph.mem_inSubtreeVerts_iff.mp hvβ)))
  · rw [Function.onFun]
    rcases claim2_inSubtreeVerts_disjoint_or_subset hF_in β₁ β₂ with hdisj | hsub | hsub
    · exact hdisj
    · exact (hnot_sub hβ₁ hβ₂ hne hsub).elim
    · exact (hnot_sub hβ₂ hβ₁ hne.symm hsub).elim
  · obtain ⟨δ, hδ, hUδ⟩ := Digraph.forestAtom_subset_inSubtreeVerts hF hF_in (mem_atomsAt_iff.mp hU)
    obtain ⟨-, G, hG, hcompl, -, -, hinG, -⟩ :=
      exists_inBoundary_empty_preserving_tree_of_incomingSubtreeUnion hstrict hF hU hδ hUδ
    exact ⟨G, hG, hcompl, hinG⟩

/-- Tree-partition reformulation: for every minimal `k`-component entering forest `F` of `W`,
the family `atomsAt W k` is a tree partition of `F` and is realized as `treePartition F A` for a
root set `A` containing `F.inForestRoots` with `A.ncard = (atomsAt W k).ncard`. -/
theorem thm5_prime_atoms_isTreePartition {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} {F : Digraph V} (hF : F ∈ W.minKInForests k) :
    IsTreePartition F (atomsAt W k) ∧
      ∃ A : Set V, F.inForestRoots ⊆ A ∧ A.ncard = (atomsAt W k).ncard ∧
        atomsAt W k = treePartition F A := by
  have hcov : ⋃₀ atomsAt W k = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦ Set.mem_sUnion.mpr
    ⟨SetAlgebra.atomThrough (Digraph.forestGenerators (W.minKInForests k)) v,
      mem_atomsAt_iff.mpr
        (Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms _ v),
      SetAlgebra.self_mem_atomThrough _ v⟩
  have hTP : IsTreePartition F (atomsAt W k) := isTreePartition_iff.mpr
    ⟨fun _ hX ↦ Digraph.forestAtoms_nonempty (mem_atomsAt_iff.mp hX),
     fun _ hX _ hY hne ↦ (Digraph.forestAtoms_disjoint_or_eq (mem_atomsAt_iff.mp hX)
       (mem_atomsAt_iff.mp hY)).resolve_right hne,
     hcov, fun X hX ↦ thm5_induce_atom_isInTree hF hX⟩
  let A := treePartitionRoots F (atomsAt W k)
  have heq := eq_treePartition_treePartitionRoots (W.isInForest_of_mem_minKInForests hF) hTP
  refine ⟨hTP, A, inForestRoots_subset_treePartitionRoots hTP, ?_, heq⟩
  rw [heq, ncard_treePartition_eq]

/-! ### Section 8.2: Narrowing a Predecessor Forest to an Atom -/

/-- For `1 ≤ k ≤ Nat.card V`, restricting any minimal `(k - 1)`-component entering forest `F` to
any atom `E` of `algebraAt W k` produces an entering tree. -/
theorem thm6_pred_induce_atom_isInTree {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hk : 1 ≤ k) (hk_le : k ≤ Nat.card V)
    {F : Digraph V} (hF : F ∈ W.minKInForests (k - 1))
    {E : Set V} (hE : E ∈ atomsAt W k) :
    (F.induce E).IsInTree := by
  have hk_ne : (W.minKInForests k).Nonempty := by
    have hsucc := W.exists_mem_minKInForests_succ ⟨F, hF⟩ (by omega : k - 1 < Nat.card V)
    rwa [show k - 1 + 1 = k by omega] at hsucc
  rcases W.eqConvex_or_strictConvex_of_nonempty hk hk_ne with heq | hstrict
  · obtain ⟨G, hG, hGE⟩ := W.induce_mem_of_pred_of_isEqConvexAt heq hk_ne
      (mem_atomsAt_iff.mp hE) hF
    rw [← hGE]; exact thm5_induce_atom_isInTree hG hE
  · exact pred_induce_atom_isInTree_of_isStrictConvexAt hstrict
      (thm5_atomTreeHypothesis W k) hF hE

/-! ### Section 8.3: Unweighted Digraphs -/

/-- Equip an unweighted digraph `G` with constant arc weight `1`. -/
def unitWeightedDigraph {V : Type*} (G : Digraph V) : WeightedDigraph V where
  graph := G
  weight := fun _ _ ↦ 1

/-- Definitional unfolding of `unitWeightedDigraph`. -/
theorem unitWeightedDigraph_def {V : Type*} (G : Digraph V) :
    unitWeightedDigraph G = ⟨G, fun _ _ ↦ 1⟩ := by rfl

/-- Underlying graph of `unitWeightedDigraph G`. -/
@[simp] theorem unitWeightedDigraph_graph {V : Type*} (G : Digraph V) :
    (unitWeightedDigraph G).graph = G := by rw [unitWeightedDigraph_def]

/-- Arc weight function of `unitWeightedDigraph G`. -/
@[simp] theorem unitWeightedDigraph_weight {V : Type*} (G : Digraph V) :
    (unitWeightedDigraph G).weight = fun _ _ ↦ 1 := by rw [unitWeightedDigraph_def]

private lemma unitWeightedDigraph_totalWeight_eq_arcCount {V : Type*} [Finite V]
    (G F : Digraph V) :
    (unitWeightedDigraph G).totalWeight F = (let _ := Fintype.ofFinite V; (F.arcCount : ℝ)) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  rw [WeightedDigraph.totalWeight_def, WeightedDigraph.setWeight_def]
  simp only [Set.mem_univ, ↓reduceIte, unitWeightedDigraph_weight]
  have hinner : ∀ u : V, (∑ v : V, if F.Adj u v then (1 : ℝ) else 0) = (F.outDegree u : ℝ) :=
    fun u ↦ by rw [F.outDegree_eq_card_filter, Finset.sum_boole]
  simp_rw [hinner]
  rw [← Nat.cast_sum, F.sum_outDegree_eq_arcCount]

private lemma unitWeightedDigraph_totalWeight_eq_of_mem_kInForests {V : Type*} [Finite V]
    {G : Digraph V} {j : ℕ} {F : Digraph V} (hF : F ∈ G.kInForests j) :
    (unitWeightedDigraph G).totalWeight F = ((Nat.card V : ℝ) - (j : ℝ)) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hF' := (Digraph.mem_kInForests_iff.mp hF).2
  rw [unitWeightedDigraph_totalWeight_eq_arcCount]
  have harc := hF'.1.arcCount_add_inForestRootCount_eq_card
  rw [hF'.2, Fintype.card_eq_nat_card] at harc
  have hsub : (F.arcCount : ℝ) + (j : ℝ) = (Nat.card V : ℝ) := by exact_mod_cast harc
  linarith

/-- Under constant arc weight `1`, minimal `j`-component entering forests coincide with all
spanning `j`-component entering forests of `G`. -/
theorem unitWeightedDigraph_minKInForests_eq {V : Type*} [Finite V] (G : Digraph V) (j : ℕ) :
    (unitWeightedDigraph G).minKInForests j = G.kInForests j := by
  ext F
  simp only [WeightedDigraph.mem_minKInForests_iff, unitWeightedDigraph_graph, and_iff_left_iff_imp]
  intro hF
  obtain ⟨Fmin, hFmin⟩ := (unitWeightedDigraph G).exists_mem_minKInForests_of_nonempty ⟨F, hF⟩
  have hFmin' := WeightedDigraph.mem_minKInForests_iff.mp hFmin
  rw [← hFmin'.2, EReal.coe_eq_coe_iff,
    unitWeightedDigraph_totalWeight_eq_of_mem_kInForests hF,
    unitWeightedDigraph_totalWeight_eq_of_mem_kInForests (unitWeightedDigraph_graph G ▸ hFmin'.1)]

private lemma unitWeightedDigraph_minForestWeight_eq {V : Type*} [Finite V] (G : Digraph V)
    {j : ℕ} (hne : (G.kInForests j).Nonempty) :
    (unitWeightedDigraph G).minForestWeight j = (((Nat.card V : ℝ) - (j : ℝ) : ℝ) : EReal) := by
  obtain ⟨F, hF⟩ := hne
  have hFmin : F ∈ (unitWeightedDigraph G).minKInForests j := by
    rwa [unitWeightedDigraph_minKInForests_eq]
  rw [← (WeightedDigraph.mem_minKInForests_iff.mp hFmin).2,
    unitWeightedDigraph_totalWeight_eq_of_mem_kInForests hF]

/-- For an unweighted digraph `G` and `k > 1`, if `G.kInForests k` is nonempty while
`G.kInForests (k - 1)` is empty, then restricting any `F ∈ G.kInForests k` to any atom `E` of
`Digraph.forestAtoms (G.kInForests k)` yields an entering tree. -/
theorem thm7_unweighted_induce_atom_isInTree {V : Type*} [Finite V]
    {G : Digraph V} {k : ℕ} (hk : 1 < k)
    (hne : (G.kInForests k).Nonempty) (hemp : G.kInForests (k - 1) = ∅)
    {E : Set V} (hE : E ∈ Digraph.forestAtoms (G.kInForests k))
    {F : Digraph V} (hF : F ∈ G.kInForests k) :
    (F.induce E).IsInTree := by
  let W := unitWeightedDigraph G
  have hne_W : (W.minKInForests k).Nonempty := by rwa [unitWeightedDigraph_minKInForests_eq]
  have hstrict : W.IsStrictConvexAt k := by
    refine (W.eqConvex_or_strictConvex_of_nonempty hk.le hne_W).resolve_left fun heq ↦ ?_
    have hpred_empty : W.minKInForests (k - 1) = ∅ := by rwa [unitWeightedDigraph_minKInForests_eq]
    rw [W.isEqConvexAt_def, W.minForestWeight_eq_top_of_empty hpred_empty,
      unitWeightedDigraph_minForestWeight_eq G hne, EReal.top_sub_coe] at heq
    by_cases hsucc : (G.kInForests (k + 1)).Nonempty
    · rw [unitWeightedDigraph_minForestWeight_eq G hsucc, ← EReal.coe_sub] at heq
      exact EReal.coe_ne_top _ heq.symm
    · have hsucc_empty : W.minKInForests (k + 1) = ∅ := by
        rw [unitWeightedDigraph_minKInForests_eq]; exact Set.not_nonempty_iff_eq_empty.mp hsucc
      rw [W.minForestWeight_eq_top_of_empty hsucc_empty] at heq; simp at heq
  have hF' : F ∈ W.minKInForests k := by rwa [unitWeightedDigraph_minKInForests_eq]
  have hE' : E ∈ atomsAt W k := by
    rw [mem_atomsAt_iff, unitWeightedDigraph_minKInForests_eq]; exact hE
  exact atomTreeHypothesis_iff.mp (induce_atom_isInTree_of_isStrictConvexAt hstrict) F hF' E hE'

private lemma unweighted_eqConvex_chain {V : Type*} [Finite V]
    {G : Digraph V} {k : ℕ} (hne : (G.kInForests k).Nonempty) :
    ∀ m, k + 1 ≤ m → m < Nat.card V → (unitWeightedDigraph G).IsEqConvexAt m := by
  let W := unitWeightedDigraph G
  have hne_W : (W.minKInForests k).Nonempty := by rwa [unitWeightedDigraph_minKInForests_eq]
  have hne_of : ∀ {n}, k ≤ n → n ≤ Nat.card V → (G.kInForests n).Nonempty := fun hkn hnN ↦ by
    have hW := W.exists_mem_minKInForests_of_le hkn hne_W hnN
    rwa [unitWeightedDigraph_minKInForests_eq] at hW
  intro m hm1 hmN
  rw [W.isEqConvexAt_def, unitWeightedDigraph_minForestWeight_eq G (hne_of (by omega) (by omega)),
    unitWeightedDigraph_minForestWeight_eq G (hne_of (by omega) (by omega)),
    unitWeightedDigraph_minForestWeight_eq G (hne_of (by omega) (by omega)),
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  have h1 : 1 ≤ m := by omega
  rw [Nat.cast_succ, show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by simp [Nat.cast_sub h1]]; ring

/-- Equality-convexity tail for unweighted digraphs: whenever `G.kInForests k` is nonempty and
`k < j ≤ Nat.card V`, the subset algebra `Digraph.forestAlgebra (G.kInForests j)` coincides with
the discrete Boolean algebra `Digraph.forestAlgebra (G.kInForests (Nat.card V))`. -/
theorem unweighted_forestAlgebra_eq_card_of_lt {V : Type*} [Finite V]
    {G : Digraph V} {k j : ℕ} (hne : (G.kInForests k).Nonempty)
    (hkj : k < j) (hjN : j ≤ Nat.card V) :
    Digraph.forestAlgebra (G.kInForests j) = Digraph.forestAlgebra (G.kInForests (Nat.card V)) := by
  let W := unitWeightedDigraph G
  have hne_W : (W.minKInForests k).Nonempty := by rwa [unitWeightedDigraph_minKInForests_eq]
  have hN_ne := W.exists_mem_minKInForests_of_le (by omega) hne_W le_rfl
  simpa only [algebraAt_eq_forestAlgebra, unitWeightedDigraph_minKInForests_eq] using
    algebraAt_eq_of_eqConvex_chain (unweighted_eqConvex_chain hne) hN_ne (k := j) (by omega) hjN

/-- For any unweighted digraph `G` with `(G.kInForests k).Nonempty` and `k < j ≤ Nat.card V`,
every atom of `Digraph.forestAlgebra (G.kInForests j)` is a singleton and induces an entering
tree in every `F ∈ G.kInForests j`. -/
theorem unweighted_eq_singleton_of_mem_forestAtoms_of_lt {V : Type*} [Finite V]
    {G : Digraph V} {k j : ℕ} (hne : (G.kInForests k).Nonempty)
    (hkj : k < j) (hjN : j ≤ Nat.card V)
    {E : Set V} (hE : E ∈ Digraph.forestAtoms (G.kInForests j)) :
    (∃ v : V, E = {v}) ∧ ∀ F ∈ G.kInForests j, (F.induce E).IsInTree := by
  let W := unitWeightedDigraph G
  have hne_W : (W.minKInForests k).Nonempty := by rwa [unitWeightedDigraph_minKInForests_eq]
  have hN_ne := W.exists_mem_minKInForests_of_le (by omega) hne_W le_rfl
  have hE_j : E ∈ atomsAt W j := by
    rw [mem_atomsAt_iff, unitWeightedDigraph_minKInForests_eq]; exact hE
  have hE_card : E ∈ atomsAt W (Nat.card V) := by
    rwa [atomsAt_eq_of_eqConvex_chain (unweighted_eqConvex_chain hne) hN_ne (k := j)
      (by omega) hjN] at hE_j
  obtain ⟨v, rfl⟩ := eq_singleton_of_mem_atomsAt_card hN_ne hE_card
  exact ⟨⟨v, rfl⟩, fun F hF ↦ (Digraph.mem_kInForests_iff.mp hF).2.1.induce_singleton_isInTree v⟩

/-! ### Section 8.4: Undirected Graphs -/

/-- Weighted bidirected digraph associated to an undirected simple graph `G` and weight `w`. -/
def undirectedWeightedDigraph {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) :
    WeightedDigraph V where
  graph := G.toDigraph
  weight := w

/-- Definitional unfolding of `undirectedWeightedDigraph`. -/
theorem undirectedWeightedDigraph_def {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) :
    undirectedWeightedDigraph G w = ⟨G.toDigraph, w⟩ := by rfl

/-- Underlying digraph of `undirectedWeightedDigraph G w`. -/
@[simp] theorem undirectedWeightedDigraph_graph {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) :
    (undirectedWeightedDigraph G w).graph = G.toDigraph := by rw [undirectedWeightedDigraph_def]

/-- Arc weight function of `undirectedWeightedDigraph G w`. -/
@[simp] theorem undirectedWeightedDigraph_weight {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) :
    (undirectedWeightedDigraph G w).weight = w := by rw [undirectedWeightedDigraph_def]

/-- Re-root an entering forest `F` at a vertex `v` by reversing all arcs reachable from `v` and
leaving all other arcs unchanged. -/
def reRootDigraph {V : Type*} (F : Digraph V) (v : V) : Digraph V where
  Adj a b :=
    (ReflTransGen F.Adj v a ∧ ReflTransGen F.Adj v b ∧ F.Adj b a) ∨
      (¬ ReflTransGen F.Adj v a ∧ F.Adj a b)

/-- Definitional unfolding of `reRootDigraph`. -/
theorem reRootDigraph_def {V : Type*} (F : Digraph V) (v : V) :
    reRootDigraph F v =
      ⟨fun a b ↦
        (ReflTransGen F.Adj v a ∧ ReflTransGen F.Adj v b ∧ F.Adj b a) ∨
          (¬ ReflTransGen F.Adj v a ∧ F.Adj a b)⟩ := by rfl

/-- Adjacency characterization for `reRootDigraph F v`. -/
@[simp] theorem reRootDigraph_adj {V : Type*} (F : Digraph V) (v a b : V) :
    (reRootDigraph F v).Adj a b ↔
      (ReflTransGen F.Adj v a ∧ ReflTransGen F.Adj v b ∧ F.Adj b a) ∨
        (¬ ReflTransGen F.Adj v a ∧ F.Adj a b) := .rfl

/-- Re-rooting a subdigraph of `G.toDigraph` remains a subdigraph of `G.toDigraph`. -/
theorem reRootDigraph_le_toDigraph {V : Type*} {G : SimpleGraph V} {F : Digraph V}
    (hle : F ≤ G.toDigraph) (v : V) : reRootDigraph F v ≤ G.toDigraph := by
  rintro a b (⟨-, -, hba⟩ | ⟨-, hab⟩)
  · exact (SimpleGraph.toDigraph_adj G a b).mpr
      ((SimpleGraph.toDigraph_adj G b a).mp (hle hba)).symm
  · exact hle hab

private lemma reRootDigraph_eq_of_adj_left {V : Type*} {F : Digraph V} (hF : F.IsInForest)
    (v a b₁ b₂ : V) (h₁ : (reRootDigraph F v).Adj a b₁) (h₂ : (reRootDigraph F v).Adj a b₂) :
    b₁ = b₂ := by
  have hcyc : ∀ {x y : V}, ReflTransGen F.Adj x y → F.Adj x a → F.Adj y a → x = y := by
    intro x y hxy hxa hya
    rcases hxy.cases_head with rfl | ⟨w, hxw, hwy⟩
    · rfl
    · exact (hF.isAcyclic a (TransGen.tail' ((hF.eq_of_adj_left hxw hxa) ▸ hwy) hya)).elim
  rcases h₁ with ⟨hva, hvb₁, hb₁a⟩ | ⟨hnot, hab₁⟩ <;>
    rcases h₂ with ⟨hva', hvb₂, hb₂a⟩ | ⟨hnot', hab₂⟩
  · rcases hF.comparable_of_reflTransGen_left hvb₁ hvb₂ with h12 | h21
    · exact hcyc h12 hb₁a hb₂a
    · exact (hcyc h21 hb₂a hb₁a).symm
  · exact (hnot' hva).elim
  · exact (hnot hva').elim
  · exact hF.eq_of_adj_left hab₁ hab₂

/-- Root set of `reRootDigraph F v` when `v` lies in the `F`-tree rooted at `r`. -/
theorem reRootDigraph_inForestRoots {V : Type*} {F : Digraph V} (hF : F.IsInForest)
    {r v : V} (hr : r ∈ F.inForestRoots) (hv : v ∈ F.inSubtreeVerts r) :
    (reRootDigraph F v).inForestRoots = insert v (F.inForestRoots \ {r}) := by
  have hvr := Digraph.mem_inSubtreeVerts_iff.mp hv
  have hnot_reach : ∀ s ∈ F.inForestRoots \ {r}, ¬ ReflTransGen F.Adj v s := by
    intro s ⟨hs, hsr⟩ hvs
    rcases hF.comparable_of_reflTransGen_left hvr hvs with h | h
    · rcases h.cases_head with rfl | ⟨w, hw, -⟩
      · exact hsr rfl
      · exact (Digraph.mem_inForestRoots_iff.mp hr) w hw
    · rcases h.cases_head with rfl | ⟨w, hw, -⟩
      · exact hsr rfl
      · exact (Digraph.mem_inForestRoots_iff.mp hs) w hw
  ext u
  simp only [Digraph.mem_inForestRoots_iff, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  refine ⟨fun hsink_u ↦ ?_, ?_⟩
  · by_cases hvu : ReflTransGen F.Adj v u
    · by_cases huv : u = v
      · exact .inl huv
      · rcases Relation.ReflTransGen.cases_tail hvu with rfl | ⟨p, hvp, hpu⟩
        · exact (huv rfl).elim
        · exact (hsink_u p (.inl ⟨hvu, hvp, hpu⟩)).elim
    · exact .inr ⟨fun w huw ↦ hsink_u w (.inr ⟨hvu, huw⟩), fun hur ↦ hvu (hur ▸ hvr)⟩
  · rintro (rfl | ⟨hsink_u, hur⟩) w (⟨hvu', hvw, hwv⟩ | ⟨hnot, huw⟩)
    · exact hF.isAcyclic u (TransGen.tail' hvw hwv)
    · exact hnot .refl
    · exact hnot_reach u ⟨Digraph.mem_inForestRoots_iff.mpr hsink_u, hur⟩ hvu'
    · exact hsink_u w huw

/-- Root-count preservation under `reRootDigraph F v`. -/
theorem reRootDigraph_inForestRootCount {V : Type*} [Finite V] {F : Digraph V}
    (hF : F.IsInForest) {r v : V} (hr : r ∈ F.inForestRoots) (hv : v ∈ F.inSubtreeVerts r) :
    (reRootDigraph F v).inForestRootCount = F.inForestRootCount := by
  rw [Digraph.inForestRootCount_def, reRootDigraph_inForestRoots hF hr hv,
    Digraph.inForestRootCount_def]
  by_cases hvr : v = r
  · subst hvr; rw [Set.insert_sdiff_self_of_mem hr]
  · have hv_not_root : v ∉ F.inForestRoots := fun hv_root ↦ by
      rcases (Digraph.mem_inSubtreeVerts_iff.mp hv).cases_head with rfl | ⟨w, hvw, -⟩
      · exact hvr rfl
      · exact (Digraph.mem_inForestRoots_iff.mp hv_root) w hvw
    rw [Set.ncard_insert_of_notMem (s := F.inForestRoots \ {r})
      (fun h ↦ hv_not_root h.1) (Set.toFinite _),
      Set.ncard_sdiff_singleton_add_one hr (Set.toFinite _)]

private lemma reRootDigraph_reach_root_of_mem_path {V : Type*} (F : Digraph V) {v x : V}
    (hvx : ReflTransGen F.Adj v x) : ReflTransGen (reRootDigraph F v).Adj x v := by
  induction hvx with
  | refl => exact .refl
  | @tail p x hvp hpx ih => exact ReflTransGen.head (.inl ⟨hvp.tail hpx, hvp, hpx⟩) ih

private lemma reRootDigraph_reach_of_mem_inSubtreeVerts {V : Type*} (F : Digraph V)
    {r v u : V} (hvr : ReflTransGen F.Adj v r) (hur : ReflTransGen F.Adj u r) :
    ReflTransGen (reRootDigraph F v).Adj u v := by
  induction hur using ReflTransGen.head_induction_on with
  | refl => exact reRootDigraph_reach_root_of_mem_path F hvr
  | @head a b hab _ ih =>
    by_cases hva : ReflTransGen F.Adj v a
    · exact reRootDigraph_reach_root_of_mem_path F hva
    · exact ReflTransGen.head (.inr ⟨hva, hab⟩) ih

private lemma reRootDigraph_reach_other_of_mem {V : Type*} [Finite V] {F : Digraph V}
    (hF : F.IsInForest) {r v s u : V} (hr : r ∈ F.inForestRoots) (hv : v ∈ F.inSubtreeVerts r)
    (hs : s ∈ F.inForestRoots \ {r}) (hus : ReflTransGen F.Adj u s) :
    ReflTransGen (reRootDigraph F v).Adj u s := by
  induction hus using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hbs ih =>
    have ha_not : ¬ ReflTransGen F.Adj v a := fun hva ↦
      Set.disjoint_left.mp (hF.pairwiseDisjoint_inSubtreeVerts hr hs.1 (fun h ↦ hs.2 h.symm)) hv
        (Digraph.mem_inSubtreeVerts_iff.mpr (hva.trans (ReflTransGen.head hab hbs)))
    exact ReflTransGen.head (.inr ⟨ha_not, hab⟩) ih

private lemma not_transGen_self_of_reach_sink {V : Type*} {D : Digraph V}
    (huniq : ∀ a b₁ b₂, D.Adj a b₁ → D.Adj a b₂ → b₁ = b₂)
    {x z : V} (hz : D.IsSink z) (hxz : ReflTransGen D.Adj x z) (hxx : TransGen D.Adj x x) :
    False := by
  induction hxz using ReflTransGen.head_induction_on with
  | refl => exact hz _ (Relation.TransGen.head'_iff.mp hxx).choose_spec.1
  | @head a b hab _ ih =>
    obtain ⟨w, haw, hwa⟩ := Relation.TransGen.head'_iff.mp hxx
    exact ih (TransGen.tail' ((huniq a w b haw hab) ▸ hwa) hab)

/-- Re-rooting a finite entering forest `F` at a vertex `v ∈ F.inSubtreeVerts r` produces an
entering forest. -/
theorem reRootDigraph_isInForest {V : Type*} [Finite V] {F : Digraph V} (hF : F.IsInForest)
    {r v : V} (hr : r ∈ F.inForestRoots) (hv : v ∈ F.inSubtreeVerts r) :
    (reRootDigraph F v).IsInForest := by
  refine Digraph.isInForest_iff.mpr ⟨fun x hxx ↦ ?_, reRootDigraph_eq_of_adj_left hF v⟩
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp
    (hF.biUnion_inSubtreeVerts_eq_univ.symm ▸ Set.mem_univ x)
  have hroots := reRootDigraph_inForestRoots hF hr hv
  by_cases hsr : s = r
  · subst hsr
    exact not_transGen_self_of_reach_sink (reRootDigraph_eq_of_adj_left hF v)
      (Digraph.mem_inForestRoots_iff.mp (hroots ▸ Set.mem_insert v _))
      (reRootDigraph_reach_of_mem_inSubtreeVerts F (Digraph.mem_inSubtreeVerts_iff.mp hv)
        (Digraph.mem_inSubtreeVerts_iff.mp hxs)) hxx
  · exact not_transGen_self_of_reach_sink (reRootDigraph_eq_of_adj_left hF v)
      (Digraph.mem_inForestRoots_iff.mp (hroots ▸ .inr ⟨hs, hsr⟩))
      (reRootDigraph_reach_other_of_mem hF hr hv ⟨hs, hsr⟩
        (Digraph.mem_inSubtreeVerts_iff.mp hxs)) hxx

private lemma reRootDigraph_inSubtreeVerts_eq_of_subset {V : Type*} [Finite V] {F : Digraph V}
    (hF : F.IsInForest) {r v s' : V} (hr : r ∈ F.inForestRoots) (hv : v ∈ F.inSubtreeVerts r)
    {S₀ : Set V} (hs' : s' ∈ (reRootDigraph F v).inForestRoots)
    (hsub : S₀ ⊆ (reRootDigraph F v).inSubtreeVerts s')
    (hother : ∀ t ∈ F.inForestRoots, ∀ u ∈ F.inSubtreeVerts t, u ∉ S₀ →
      ∃ t' ∈ (reRootDigraph F v).inForestRoots,
        t' ≠ s' ∧ u ∈ (reRootDigraph F v).inSubtreeVerts t') :
    (reRootDigraph F v).inSubtreeVerts s' = S₀ := by
  have hF' := reRootDigraph_isInForest hF hr hv
  ext u
  refine ⟨fun hu ↦ of_not_not fun huS ↦ ?_, fun hu ↦ hsub hu⟩
  obtain ⟨t, ht, hut⟩ := Set.mem_iUnion₂.mp
    (hF.biUnion_inSubtreeVerts_eq_univ.symm ▸ Set.mem_univ u)
  obtain ⟨t', ht', hne, hut'⟩ := hother t ht u hut huS
  exact Set.disjoint_left.mp (hF'.pairwiseDisjoint_inSubtreeVerts hs' ht' hne.symm) hu hut'

/-- Component vertex set of `v` in `reRootDigraph F v` equals `F.inSubtreeVerts r`. -/
theorem reRootDigraph_inSubtreeVerts_root {V : Type*} [Finite V] {F : Digraph V}
    (hF : F.IsInForest) {r v : V} (hr : r ∈ F.inForestRoots) (hv : v ∈ F.inSubtreeVerts r) :
    (reRootDigraph F v).inSubtreeVerts v = F.inSubtreeVerts r := by
  have hroots := reRootDigraph_inForestRoots hF hr hv
  refine reRootDigraph_inSubtreeVerts_eq_of_subset hF hr hv (hroots ▸ Set.mem_insert v _)
    (fun _ hu ↦ Digraph.mem_inSubtreeVerts_iff.mpr (reRootDigraph_reach_of_mem_inSubtreeVerts F
      (Digraph.mem_inSubtreeVerts_iff.mp hv) (Digraph.mem_inSubtreeVerts_iff.mp hu))) ?_
  intro t ht u hut hur
  have htr : t ≠ r := fun h ↦ hur (h ▸ hut)
  exact ⟨t, hroots ▸ .inr ⟨ht, htr⟩, fun heq ↦ Set.disjoint_left.mp
    (hF.pairwiseDisjoint_inSubtreeVerts hr ht (Ne.symm htr)) hv
    (heq ▸ Digraph.self_mem_inSubtreeVerts F t), Digraph.mem_inSubtreeVerts_iff.mpr
    (reRootDigraph_reach_other_of_mem hF hr hv ⟨ht, htr⟩ (Digraph.mem_inSubtreeVerts_iff.mp hut))⟩

/-- Every other tree's vertex set is unchanged by `reRootDigraph F v`. -/
theorem reRootDigraph_inSubtreeVerts_other {V : Type*} [Finite V] {F : Digraph V}
    (hF : F.IsInForest) {r v s : V} (hr : r ∈ F.inForestRoots) (hv : v ∈ F.inSubtreeVerts r)
    (hs : s ∈ F.inForestRoots \ {r}) :
    (reRootDigraph F v).inSubtreeVerts s = F.inSubtreeVerts s := by
  have hroots := reRootDigraph_inForestRoots hF hr hv
  refine reRootDigraph_inSubtreeVerts_eq_of_subset hF hr hv (hroots ▸ .inr hs)
    (fun _ hu ↦ Digraph.mem_inSubtreeVerts_iff.mpr (reRootDigraph_reach_other_of_mem hF hr hv hs
      (Digraph.mem_inSubtreeVerts_iff.mp hu))) ?_
  intro t ht u hut hus
  have hts : t ≠ s := fun h ↦ hus (h ▸ hut)
  by_cases htr : t = r
  · exact ⟨v, hroots ▸ Set.mem_insert v _, fun hvs ↦ Set.disjoint_left.mp
      (hF.pairwiseDisjoint_inSubtreeVerts hr hs.1 (fun h ↦ hs.2 h.symm)) hv
      (hvs ▸ Digraph.self_mem_inSubtreeVerts F s), Digraph.mem_inSubtreeVerts_iff.mpr
      (reRootDigraph_reach_of_mem_inSubtreeVerts F (Digraph.mem_inSubtreeVerts_iff.mp hv)
        (Digraph.mem_inSubtreeVerts_iff.mp (htr ▸ hut)))⟩
  · exact ⟨t, hroots ▸ .inr ⟨ht, htr⟩, hts, Digraph.mem_inSubtreeVerts_iff.mpr
      (reRootDigraph_reach_other_of_mem hF hr hv ⟨ht, htr⟩ (Digraph.mem_inSubtreeVerts_iff.mp hut))⟩

/-- Total weight is preserved by `reRootDigraph F v` whenever `w` is symmetric. -/
theorem totalWeight_reRootDigraph_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) (F : Digraph V) (v : V) :
    (undirectedWeightedDigraph G w).totalWeight (reRootDigraph F v) =
      (undirectedWeightedDigraph G w).totalWeight F := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let P : Set V := {x | ReflTransGen F.Adj v x}
  let W := undirectedWeightedDigraph G w
  rw [W.totalWeight_eq_setWeight_add_compl (reRootDigraph F v) P,
    W.totalWeight_eq_setWeight_add_compl F P]
  have hcompl : W.setWeight (reRootDigraph F v) Pᶜ = W.setWeight F Pᶜ :=
    W.setWeight_eq_of_forall_adj_eq fun a ha ↦ by
      ext b; simp only [reRootDigraph_adj, Set.mem_compl_iff] at ha ⊢
      exact ⟨fun h ↦ h.elim (fun h' ↦ (ha h'.1).elim) And.right, fun h ↦ .inr ⟨ha, h⟩⟩
  have hP : W.setWeight (reRootDigraph F v) P = W.setWeight F P := by
    simp only [WeightedDigraph.setWeight_def, W, undirectedWeightedDigraph_weight]
    trans (∑ a : V, ∑ b : V, if a ∈ P ∧ b ∈ P ∧ F.Adj b a then w b a else 0)
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ P
      · simp only [ha, ↓reduceIte]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hb : b ∈ P
        · simp only [hb, true_and, reRootDigraph_adj]; split_ifs with h1 h2 h2
          · exact hw a b
          · exact (h2 (h1.elim (fun h ↦ h.2.2) (fun h ↦ (h.1 ha).elim))).elim
          · exact (h1 (.inl ⟨ha, hb, h2⟩)).elim
          · rfl
        · simp only [hb, false_and, and_false, ↓reduceIte, reRootDigraph_adj]; split_ifs with h1
          · exact (h1.elim (fun h ↦ hb h.2.1) (fun h ↦ h.1 ha)).elim
          · rfl
      · simp [ha]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : b ∈ P
      · simp only [hb, ↓reduceIte]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a ∈ P
        · simp [ha]
        · have hnot : ¬ F.Adj b a := fun hba ↦ ha (ReflTransGen.tail hb hba)
          simp [ha, hnot]
      · simp [hb]
  rw [hcompl, hP]

/-- For symmetric weights on a simple graph, re-rooting a minimal `k`-component entering forest at
any vertex `v` inside the tree of root `r` preserves minimality and component vertex sets. -/
theorem reRootDigraph_mem_minKInForests {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {k : ℕ}
    {F : Digraph V} (hF : F ∈ (undirectedWeightedDigraph G w).minKInForests k)
    {r v : V} (hr : r ∈ F.inForestRoots) (hv : v ∈ F.inSubtreeVerts r) :
    reRootDigraph F v ∈ (undirectedWeightedDigraph G w).minKInForests k := by
  let W := undirectedWeightedDigraph G w
  have hF_in := W.isInForest_of_mem_minKInForests hF
  have hF_le : F ≤ G.toDigraph :=
    (Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hF).1).1
  exact W.mem_minKInForests_of_le
    (Digraph.mem_kInForests_iff.mpr
      ⟨reRootDigraph_le_toDigraph hF_le v, reRootDigraph_isInForest hF_in hr hv,
        (reRootDigraph_inForestRootCount hF_in hr hv).trans
          (W.inForestRootCount_of_mem_minKInForests hF)⟩)
    hF (le_of_eq (totalWeight_reRootDigraph_eq hw F v))

/-- Under symmetric weights on a simple graph, whenever minimal `k`-component forests exist, every
atom of `algebraAt (undirectedWeightedDigraph G w) k` is labeled. -/
theorem atomsAt_eq_labeledAtomsAt_of_symmetric {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {k : ℕ}
    (hne : ((undirectedWeightedDigraph G w).minKInForests k).Nonempty) :
    atomsAt (undirectedWeightedDigraph G w) k =
      labeledAtomsAt (undirectedWeightedDigraph G w) k := by
  let W := undirectedWeightedDigraph G w
  refine Set.Subset.antisymm (fun E hE ↦ ?_) (labeledAtomsAt_subset_atomsAt W k)
  obtain ⟨v, hvE⟩ := Digraph.forestAtoms_nonempty (mem_atomsAt_iff.mp hE)
  obtain ⟨F, hF⟩ := hne
  have hF_in := W.isInForest_of_mem_minKInForests hF
  have hr := Digraph.mem_inForestRoots_iff.mpr (hF_in.inForestRoot_isSink v)
  have hv := Digraph.mem_inSubtreeVerts_iff.mpr (hF_in.reflTransGen_inForestRoot v)
  exact mem_labeledAtomsAt_iff.mpr ⟨mem_atomsAt_iff.mp hE, by
    rw [Digraph.isLabeledAtom_def]
    exact ⟨reRootDigraph F v, reRootDigraph_mem_minKInForests hw hF hr hv,
      v, (reRootDigraph_inForestRoots hF_in hr hv) ▸ Set.mem_insert v _, hvE⟩⟩

/-- Under symmetric weights on a simple graph, whenever minimal `k`-component forests exist, there
are no unlabeled atoms at index `k`. -/
theorem unlabeledAtomsAt_eq_empty_of_symmetric {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {k : ℕ}
    (hne : ((undirectedWeightedDigraph G w).minKInForests k).Nonempty) :
    unlabeledAtomsAt (undirectedWeightedDigraph G w) k = ∅ := by
  let W := undirectedWeightedDigraph G w
  refine Set.eq_empty_iff_forall_notMem.mpr fun E hE ↦ Set.disjoint_left.mp
    (disjoint_labeledAtomsAt_unlabeledAtomsAt W k)
    (atomsAt_eq_labeledAtomsAt_of_symmetric hw hne ▸ unlabeledAtomsAt_subset_atomsAt W k hE) hE

/-- Under symmetric weights and strict convexity at `k`,
`algebraAt (undirectedWeightedDigraph G w) k` has exactly `k` atoms. -/
theorem ncard_atomsAt_eq_of_symmetric {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {k : ℕ}
    (hstrict : (undirectedWeightedDigraph G w).IsStrictConvexAt k) :
    (atomsAt (undirectedWeightedDigraph G w) k).ncard = k := by
  let W := undirectedWeightedDigraph G w
  rw [atomsAt_eq_labeledAtomsAt_of_symmetric hw
      (W.nonempty_minKInForests_of_isStrictConvexAt hstrict),
    labeledAtomsAt_eq_labeledForestAtoms]
  exact W.ncard_labeledForestAtoms_eq hstrict

/-- Under symmetric weights and strict convexity at `k`, the vertex set `F.inSubtreeVerts r` of
every tree in any minimal `k`-component entering forest `F` is an atom of
`algebraAt (undirectedWeightedDigraph G w) k`. -/
theorem inSubtreeVerts_mem_atomsAt_of_symmetric {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {k : ℕ}
    (hstrict : (undirectedWeightedDigraph G w).IsStrictConvexAt k)
    {F : Digraph V} (hF : F ∈ (undirectedWeightedDigraph G w).minKInForests k)
    {r : V} (hr : r ∈ F.inForestRoots) :
    F.inSubtreeVerts r ∈ atomsAt (undirectedWeightedDigraph G w) k := by
  let W := undirectedWeightedDigraph G w
  have hF_in := W.isInForest_of_mem_minKInForests hF
  let B := Digraph.forestGenerators (W.minKInForests k)
  let M := SetAlgebra.atomThrough B r
  have hM_atom : M ∈ Digraph.forestAtoms (W.minKInForests k) :=
    Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms B r
  have hM_lab : M ∈ Digraph.labeledForestAtoms (W.minKInForests k) := by
    rw [Digraph.mem_labeledForestAtoms_iff, Digraph.isLabeledAtom_def]
    exact ⟨hM_atom, F, hF, r, hr, SetAlgebra.self_mem_atomThrough B r⟩
  have hM_sub : M ⊆ F.inSubtreeVerts r :=
    SetAlgebra.atomThrough_subset_of_mem
      (SetAlgebra.subset_setAlgebra B (Digraph.mem_forestGenerators_iff.mpr ⟨F, hF, r, hr, rfl⟩))
      (Digraph.self_mem_inSubtreeVerts F r)
  have hsub_M : F.inSubtreeVerts r ⊆ M := fun v hv ↦ by
    obtain ⟨s, hs⟩ := Set.ncard_eq_one.mp (W.roots_inter_labeledAtom_ncard_eq_one hstrict hM_lab
      (reRootDigraph_mem_minKInForests hw hF hr hv))
    have hs_mem : s ∈ (reRootDigraph F v).inForestRoots ∩ M := hs.symm.subset (Set.mem_singleton s)
    rw [reRootDigraph_inForestRoots hF_in hr hv] at hs_mem
    rcases hs_mem.1 with rfl | ⟨hs_F, hsr⟩
    · exact hs_mem.2
    · exact (Set.disjoint_left.mp (hF_in.pairwiseDisjoint_inSubtreeVerts hs_F hr hsr)
        (Digraph.self_mem_inSubtreeVerts F s) (hM_sub hs_mem.2)).elim
  exact mem_atomsAt_iff.mpr ((Set.Subset.antisymm hsub_M hM_sub) ▸ hM_atom)

/-- For any undirected simple graph `G` with symmetric weights `w`, `AtomTreeHypothesis` holds for
every index `k`. -/
theorem atomTreeHypothesis_undirectedWeightedDigraph {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) (k : ℕ) :
    AtomTreeHypothesis (undirectedWeightedDigraph G w) k := by
  let W := undirectedWeightedDigraph G w
  refine thm1_atomTreeHypothesis_of_strictConvex (W := W) (fun j hstrict ↦ ?_) k
  rw [atomTreeHypothesis_iff]
  exact fun F hF E hE ↦ W.induce_isInTree_of_mem_labeledForestAtoms hstrict hF
    (mem_labeledAtomsAt_iff_mem_labeledForestAtoms.mp
      (atomsAt_eq_labeledAtomsAt_of_symmetric hw ⟨F, hF⟩ ▸ hE))

end Papers.arxiv_2501_19068
