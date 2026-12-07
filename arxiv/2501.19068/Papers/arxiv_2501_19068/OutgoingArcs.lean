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

/-!
# Outgoing Arcs from Atoms and Connected Components of Restricted Minimal Forests

This module formalizes restrictions on directed arcs leaving an unlabeled atom of the minimal
`k`-component entering-forest algebra under strict convexity (`WeightedDigraph.IsStrictConvexAt`),
together with variational and arc-replacement properties of connected components of the subdigraph
induced on an unlabeled atom, under standard Lean axioms:

1. **Induced component vertex sets**: `inducedComponentVerts` and its membership, disjointness,
   sink characterization, and incoming/outgoing boundary API.
2. **Restrictions on outgoing arcs from an atom**:
   - `lemma3_atMostOne_outArc_outside_tree`: at most one outgoing arc from an unlabeled atom `U`
     in a minimal forest `F` can enter outside the `G`-tree containing `U` in another minimal
     forest `G`.
   - `cor1_atMostOne_outArc_to_atom` and `cor1_atMostOne_outArc_between_atoms`: at most one arc
     leaves an atom `A` and enters any atom `E`.
   - `thm2_unique_outArc_of_enters_labeledAtom`: if an arc leaving an unlabeled atom `U` in a
     minimal forest `F` enters a labeled atom `M`, then it is the unique outgoing arc from `U`.
   - `lemma4_atMostOne_outArc_to_union_of_inBoundary_empty`: if some minimal forest `G` has no
     arcs entering `U` and separates `U` from at least one of two unlabeled atoms `E` and `S`,
     then every minimal forest has at most one arc leaving `U` into `E ∪ S`.
3. **Connected components of an induced subdigraph on an unlabeled atom**:
   - `thm3_part1_exists_inBoundary_empty`, `thm3_part2_setWeight_eq_and_arcReplace_mem`, and
     `thm3_part3_variational_component`, extending incoming-boundary elimination, weight invariance,
     minimality under component arc replacement, and variational optimality from atoms to arbitrary
     connected components of `F.induce U`.

## Source correspondence

- `main.tex` (`arXiv:2501.19068v3`):
  - Lines 478--564 (Section 6.1, Lemma 3, Figure 3): `inducedComponentVerts`,
    `lemma3_atMostOne_outArc_outside_tree`.
  - Lines 569--574 (Section 6.1, Corollary 1): `cor1_atMostOne_outArc_to_atom`,
    `cor1_atMostOne_outArc_between_atoms`.
  - Lines 577--714 (Section 6.1, Theorem 2, Remark 3, Figures 4--5):
    `thm2_unique_outArc_of_enters_labeledAtom`.
  - Lines 716--789 (Section 6.1, Lemma 4, Figure 6):
    `lemma4_atMostOne_outArc_to_union_of_inBoundary_empty`.
  - Lines 796--837 (Section 6.2, Theorem 3): `thm3_part1_exists_inBoundary_empty`,
    `thm3_part2_setWeight_eq_and_arcReplace_mem`, `thm3_part3_variational_component`.
-/

public section

namespace Papers.arxiv_2501_19068

open Digraph WeightedDigraph Finset Function Relation

/-! ### Induced component vertex sets and boundary properties -/

/-- Vertex set in `V` of the connected component (maximal rooted subtree) of `F.induce U` with
root `x`. -/
def inducedComponentVerts {V : Type*} (F : Digraph V) (U : Set V) (x : V) : Set V :=
  {v ∈ U | ∃ (hv : v ∈ U) (hx : x ∈ U), ReflTransGen (F.induce U).Adj ⟨v, hv⟩ ⟨x, hx⟩}

/-- Definitional unfolding of `inducedComponentVerts`. -/
theorem inducedComponentVerts_def {V : Type*} (F : Digraph V) (U : Set V) (x : V) :
    inducedComponentVerts F U x =
      {v ∈ U | ∃ (hv : v ∈ U) (hx : x ∈ U),
        ReflTransGen (F.induce U).Adj ⟨v, hv⟩ ⟨x, hx⟩} := by rfl

/-- Membership characterization for `inducedComponentVerts`. -/
@[simp] theorem mem_inducedComponentVerts_iff {V : Type*} {F : Digraph V} {U : Set V}
    {x v : V} :
    v ∈ inducedComponentVerts F U x ↔
      ∃ (hv : v ∈ U) (hx : x ∈ U), ReflTransGen (F.induce U).Adj ⟨v, hv⟩ ⟨x, hx⟩ := by
  rw [inducedComponentVerts_def]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1, h⟩⟩

/-- Every induced component vertex set is contained in `U`. -/
theorem inducedComponentVerts_subset {V : Type*} (F : Digraph V) (U : Set V) (x : V) :
    inducedComponentVerts F U x ⊆ U :=
  fun _ hv ↦ (mem_inducedComponentVerts_iff.mp hv).1

/-- Any vertex `x ∈ U` belongs to its own induced component `inducedComponentVerts F U x`. -/
theorem self_mem_inducedComponentVerts {V : Type*} (F : Digraph V) {U : Set V} {x : V}
    (hx : x ∈ U) : x ∈ inducedComponentVerts F U x :=
  mem_inducedComponentVerts_iff.mpr ⟨hx, hx, .refl⟩

/-- `inducedComponentVerts F U x` depends only on outgoing adjacency of `F` on `U`. -/
theorem inducedComponentVerts_eq_of_forall_mem {V : Type*} {F₁ F₂ : Digraph V} {U : Set V}
    (h : ∀ u ∈ U, F₁.Adj u = F₂.Adj u) (x : V) :
    inducedComponentVerts F₁ U x = inducedComponentVerts F₂ U x := by
  have hind : F₁.induce U = F₂.induce U := Digraph.induce_eq_of_forall_mem h
  ext v
  simp only [mem_inducedComponentVerts_iff, hind]

private lemma reflTransGen_induce_val {V : Type*} {F : Digraph V} {U : Set V} {a b : U}
    (h : ReflTransGen (F.induce U).Adj a b) : ReflTransGen F.Adj a.1 b.1 := by
  induction h with
  | refl => exact .refl
  | @tail _ c _ hbc ih => exact ih.tail (F.induce_adj.mp hbc)

/-- Membership in `inducedComponentVerts F U x` implies directed reachability to `x` in `F`. -/
theorem reflTransGen_of_mem_inducedComponentVerts {V : Type*} {F : Digraph V} {U : Set V}
    {x v : V} (hv : v ∈ inducedComponentVerts F U x) : ReflTransGen F.Adj v x := by
  obtain ⟨hvU, hxU, h⟩ := mem_inducedComponentVerts_iff.mp hv
  exact reflTransGen_induce_val h

/-- Every vertex `u ∈ U` belongs to the induced component of its root in `F.induce U`. -/
theorem mem_inducedComponentVerts_inForestRoot {V : Type*} [Finite V] {F : Digraph V}
    (hF : F.IsInForest) {U : Set V} {u : V} (hu : u ∈ U) :
    u ∈ inducedComponentVerts F U ((F.induce U).inForestRoot ⟨u, hu⟩).1 :=
  mem_inducedComponentVerts_iff.mpr
    ⟨hu, ((F.induce U).inForestRoot ⟨u, hu⟩).2, (hF.induce U).reflTransGen_inForestRoot ⟨u, hu⟩⟩

/-- Distinct sinks of `F.induce U` generate pairwise disjoint induced components in an entering
forest `F`. -/
theorem disjoint_inducedComponentVerts_of_isSink_ne {V : Type*} {F : Digraph V}
    (hF : F.IsInForest) {U : Set V} {x y : V} (hxU : x ∈ U) (hyU : y ∈ U)
    (hx : (F.induce U).IsSink ⟨x, hxU⟩) (hy : (F.induce U).IsSink ⟨y, hyU⟩) (hne : x ≠ y) :
    Disjoint (inducedComponentVerts F U x) (inducedComponentVerts F U y) := by
  rw [Set.disjoint_left]
  intro v hvX hvY
  obtain ⟨hvU, hxU', hvx⟩ := mem_inducedComponentVerts_iff.mp hvX
  obtain ⟨_, hyU', hvy⟩ := mem_inducedComponentVerts_iff.mp hvY
  have hx' : (F.induce U).IsSink ⟨x, hxU'⟩ := hx
  have hy' : (F.induce U).IsSink ⟨y, hyU'⟩ := hy
  rcases (hF.induce U).comparable_of_reflTransGen_left hvx hvy with hxy | hyx
  · cases hxy using ReflTransGen.head_induction_on with
    | refl => exact hne rfl
    | @head a b hab _ => exact hx' b hab
  · cases hyx using ReflTransGen.head_induction_on with
    | refl => exact hne rfl
    | @head a b hab _ => exact hy' b hab

/-- In an entering forest `F` with no roots inside `U`, a vertex `x ∈ U` is a sink of `F.induce U`
if and only if `F` has an arc from `x` leaving `U`. -/
theorem isSink_induce_iff_exists_adj_not_mem {V : Type*} {F : Digraph V} (hF : F.IsInForest)
    {U : Set V} (hdisj : Disjoint F.inForestRoots U) {x : V} (hx : x ∈ U) :
    (F.induce U).IsSink ⟨x, hx⟩ ↔ ∃ v ∉ U, F.Adj x v := by
  constructor
  · intro hsink
    have hnot : ¬ F.IsSink x := by
      rw [← Digraph.mem_inForestRoots_iff]
      exact Set.disjoint_right.mp hdisj hx
    rw [Digraph.isSink_iff, not_forall] at hnot
    obtain ⟨v, hxv⟩ := hnot
    rw [not_not] at hxv
    exact ⟨v, fun hvU ↦ hsink ⟨v, hvU⟩ (F.induce_adj.mpr hxv), hxv⟩
  · rintro ⟨v, hvU, hxv⟩ ⟨w, hwU⟩ hxw
    exact hvU ((hF.eq_of_adj_left hxv (F.induce_adj.mp hxw)) ▸ hwU)

/-- If no arc of `F` enters `U`, then no arc of `F` enters any induced component of `F.induce U`. -/
theorem inNeighborhood_inducedComponentVerts_eq_empty {V : Type*} {F : Digraph V} {U : Set V}
    (hin : inNeighborhood F U = ∅) (x : V) :
    inNeighborhood F (inducedComponentVerts F U x) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
  rw [mem_inNeighborhood_iff] at ha
  obtain ⟨⟨b, hbX, hab⟩, haX⟩ := ha
  obtain ⟨hbU, hxU, hbx⟩ := mem_inducedComponentVerts_iff.mp hbX
  by_cases haU : a ∈ U
  · exact haX (mem_inducedComponentVerts_iff.mpr
      ⟨haU, hxU, ReflTransGen.head (F.induce_adj.mpr hab) hbx⟩)
  · have ha_in : a ∈ inNeighborhood F U := mem_inNeighborhood_iff.mpr ⟨⟨b, hbU, hab⟩, haU⟩
    rw [hin] at ha_in
    exact ha_in

/-- Outgoing neighbors in `F` of an induced component rooted at a sink `⟨x, hx⟩` of `F.induce U`
can only be heads outside `U` of arcs leaving `x`. -/
theorem outNeighborhood_inducedComponentVerts_subset {V : Type*} {F : Digraph V}
    (hF : F.IsInForest) {U : Set V} {x : V} (hx : x ∈ U) (hsink : (F.induce U).IsSink ⟨x, hx⟩) :
    outNeighborhood F (inducedComponentVerts F U x) ⊆ {v | v ∉ U ∧ F.Adj x v} := by
  intro w hw
  rw [mem_outNeighborhood_iff] at hw
  obtain ⟨⟨u, huX, huw⟩, hwX⟩ := hw
  obtain ⟨huU, hxU, hux⟩ := mem_inducedComponentVerts_iff.mp huX
  rcases ReflTransGen.cases_head hux with heq | ⟨z, huz, hzx⟩
  · have hux_eq : u = x := congrArg Subtype.val heq
    subst hux_eq
    exact ⟨fun hwU ↦ hsink ⟨w, hwU⟩ (F.induce_adj.mpr huw), huw⟩
  · have hwz : w = z.1 := hF.eq_of_adj_left huw (F.induce_adj.mp huz)
    subst hwz
    exact False.elim (hwX (mem_inducedComponentVerts_iff.mpr ⟨z.2, hxU, hzx⟩))

/-- If `F` has no arcs entering `U`, then `F` has no arcs entering `U \ inducedComponentVerts F U x`
either whenever `⟨x, hx⟩` is a sink of `F.induce U`. -/
theorem inNeighborhood_sdiff_inducedComponentVerts_eq_empty {V : Type*} {F : Digraph V}
    (hF : F.IsInForest) {U : Set V} (hin : inNeighborhood F U = ∅) {x : V} (hx : x ∈ U)
    (hsink : (F.induce U).IsSink ⟨x, hx⟩) :
    inNeighborhood F (U \ inducedComponentVerts F U x) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
  rw [mem_inNeighborhood_iff] at ha
  obtain ⟨⟨b, ⟨hbU, hbX⟩, hab⟩, haUX⟩ := ha
  by_cases haU : a ∈ U
  · have haX : a ∈ inducedComponentVerts F U x := of_not_not fun haX ↦ haUX ⟨haU, haX⟩
    obtain ⟨_, hxU', hax⟩ := mem_inducedComponentVerts_iff.mp haX
    rcases ReflTransGen.cases_head hax with heq | ⟨z, haz, hzx⟩
    · exact hsink ⟨b, hbU⟩ (F.induce_adj.mpr ((congrArg Subtype.val heq) ▸ hab))
    · have hbz : z = ⟨b, hbU⟩ := Subtype.ext (hF.eq_of_adj_left (F.induce_adj.mp haz) hab)
      exact hbX (mem_inducedComponentVerts_iff.mpr ⟨hbU, hxU', hbz ▸ hzx⟩)
  · have ha_in : a ∈ inNeighborhood F U := mem_inNeighborhood_iff.mpr ⟨⟨b, hbU, hab⟩, haU⟩
    rw [hin] at ha_in
    exact ha_in

/-! ### Private reachability and root-count helpers -/

private lemma reflTransGen_arcReplace_of_not_mem {V : Type*} {G F : Digraph V} {D : Set V}
    {u r : V} (hur : ReflTransGen G.Adj u r) (hout : ∀ a, ReflTransGen G.Adj a r → a ∉ D) :
    ReflTransGen (G.arcReplace F D).Adj u r := by
  induction hur using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hbr ih =>
    exact .head ((Digraph.arcReplace_adj_of_not_mem (hout a (.head hab hbr)) b).mpr hab) ih

private lemma reflTransGen_arcReplace_of_inBoundary_eq_empty {V : Type*} {G F : Digraph V}
    {U : Set V} (hin : G.reverse.extBoundary U = ∅) {u r : V}
    (huU : u ∉ U) (hur : ReflTransGen G.Adj u r) :
    ReflTransGen (G.arcReplace F U).Adj u r := by
  revert huU
  induction hur using ReflTransGen.head_induction_on with
  | refl => intro _; exact .refl
  | @head a b hab _ ih =>
    intro haU
    have hbU : b ∉ U := fun hbU ↦ by
      have ha_in : a ∈ G.reverse.extBoundary U := ⟨⟨b, hbU, hab⟩, haU⟩
      rw [hin] at ha_in
      exact ha_in
    exact .head ((Digraph.arcReplace_adj_of_not_mem haU b).mpr hab) (ih hbU)

private lemma mem_of_extBoundary_eq_empty_of_reflTransGen {V : Type*} {G : Digraph V} {M : Set V}
    (hext : G.extBoundary M = ∅) {u v : V} (huM : u ∈ M) (huv : ReflTransGen G.Adj u v) :
    v ∈ M := by
  revert huM
  induction huv using ReflTransGen.head_induction_on with
  | refl => intro huM; exact huM
  | @head a b hab _ ih =>
    intro haM
    apply ih
    by_contra hbM
    have hb_ext : b ∈ G.extBoundary M := ⟨⟨a, haM, hab⟩, hbM⟩
    rw [hext] at hb_ext
    exact hb_ext

private lemma reflTransGen_arcReplace_of_extBoundary_empty {V : Type*} {G F : Digraph V}
    {M D : Set V} (hext : G.extBoundary M = ∅) (hdisj : Disjoint D M) {u r : V}
    (huM : u ∈ M) (hur : ReflTransGen G.Adj u r) :
    ReflTransGen (G.arcReplace F D).Adj u r := by
  revert huM
  induction hur using ReflTransGen.head_induction_on with
  | refl => intro _; exact .refl
  | @head a b hab _ ih =>
    intro haM
    have haD : a ∉ D := fun ha ↦ Set.disjoint_left.mp hdisj ha haM
    have hbM : b ∈ M := mem_of_extBoundary_eq_empty_of_reflTransGen hext haM (.single hab)
    exact .head ((Digraph.arcReplace_adj_of_not_mem haD b).mpr hab) (ih hbM)

private lemma mem_inSubtreeVerts_of_root_of_reflTransGen {V : Type*} {G : Digraph V}
    (hG : G.IsInForest) {r u v : V} (hr : r ∈ G.inForestRoots)
    (hu : u ∈ G.inSubtreeVerts r) (huv : ReflTransGen G.Adj u v) :
    v ∈ G.inSubtreeVerts r := by
  revert hu
  induction huv using ReflTransGen.head_induction_on with
  | refl => exact id
  | @head _ _ h _ ih => exact fun h' ↦ ih (hG.mem_inSubtreeVerts_of_root_of_adj hr h h')

private lemma exists_mem_of_reflTransGen_arcReplace_not_mem {V : Type*} {G F : Digraph V}
    {X : Set V} {r u : V} (huG : u ∉ G.inSubtreeVerts r)
    (hru : ReflTransGen (G.arcReplace F X).Adj u r) :
    ∃ x' ∈ X, ReflTransGen G.Adj u x' := by
  revert huG
  induction hru using ReflTransGen.head_induction_on with
  | refl => intro hrG; exact False.elim (hrG (Digraph.self_mem_inSubtreeVerts G r))
  | @head a b hab _ ih =>
    intro haG
    by_cases haX : a ∈ X
    · exact ⟨a, haX, .refl⟩
    · have habG : G.Adj a b := (Digraph.arcReplace_adj_of_not_mem haX b).mp hab
      obtain ⟨x', hx'X, hbx'⟩ := ih fun hb ↦ haG (Digraph.mem_inSubtreeVerts_of_adj habG hb)
      exact ⟨x', hx'X, .head habG hbx'⟩

private lemma inForestRootCount_arcReplace_eq_of_disjoint {V : Type*} [Finite V]
    {F G : Digraph V} {D : Set V} (hF : Disjoint F.inForestRoots D)
    (hG : Disjoint G.inForestRoots D) :
    (F.arcReplace G D).inForestRootCount = F.inForestRootCount := by
  have hrel := Digraph.inForestRootCount_arcReplace_add_inter F G D
  rw [Set.disjoint_iff_inter_eq_empty.mp hF, Set.disjoint_iff_inter_eq_empty.mp hG,
    Set.ncard_empty] at hrel
  omega

private lemma arcReplace_mem_minKInForests_of_disjoint {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} {F G : Digraph V}
    (hF : F ∈ W.minKInForests k) (hG : G ∈ W.minKInForests k) {D : Set V}
    (hFG : (F.arcReplace G D).IsInForest) (hGF : (G.arcReplace F D).IsInForest)
    (hdisjF : Disjoint F.inForestRoots D) (hdisjG : Disjoint G.inForestRoots D) :
    G.arcReplace F D ∈ W.minKInForests k := by
  have hF0 : (F.inForestRoots ∩ D).ncard = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisjF, Set.ncard_empty]
  have hG0 : (G.inForestRoots ∩ D).ncard = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisjG, Set.ncard_empty]
  exact (W.arcReplace_mem_minKInForests_of_eq hF hG hFG hGF (hF0.trans hG0.symm)).2

private lemma arcReplace_mem_kInForests_of_inBoundary_eq_empty {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} {F G : Digraph V} (hF : F ∈ W.minKInForests k)
    (hleG : G ≤ W.graph) (hG : G.IsInForest) {D : Set V}
    (hin : F.reverse.extBoundary D = ∅) (hdisjF : Disjoint F.inForestRoots D)
    (hdisjG : Disjoint G.inForestRoots D) :
    F.arcReplace G D ∈ W.graph.kInForests k :=
  have hF_le : F ≤ W.graph := (Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hF).1).1
  Digraph.mem_kInForests_iff.mpr
    ⟨Digraph.arcReplace_le hF_le hleG D,
      (W.isInForest_of_mem_minKInForests hF).arcReplace_of_inBoundary_eq_empty hG hin,
      (inForestRootCount_arcReplace_eq_of_disjoint hdisjF hdisjG).trans
        (W.inForestRootCount_of_mem_minKInForests hF)⟩

private lemma setWeight_le_of_inBoundary_eq_empty {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} {F G : Digraph V} (hF : F ∈ W.minKInForests k)
    (hleG : G ≤ W.graph) (hG : G.IsInForest) {D : Set V}
    (hin : F.reverse.extBoundary D = ∅) (hdisjF : Disjoint F.inForestRoots D)
    (hdisjG : Disjoint G.inForestRoots D) :
    W.setWeight F D ≤ W.setWeight G D := by
  have hk := arcReplace_mem_kInForests_of_inBoundary_eq_empty hF hleG hG hin hdisjF hdisjG
  have hle := EReal.coe_le_coe_iff.mp
    ((W.mem_minKInForests_iff.mp hF).2.symm ▸ W.minForestWeight_le_of_mem hk)
  rw [W.totalWeight_eq_setWeight_add_compl (F.arcReplace G D) D,
    W.totalWeight_eq_setWeight_add_compl F D,
    W.setWeight_arcReplace_of_subset F G (fun _ h ↦ h),
    W.setWeight_arcReplace_compl F G D] at hle
  linarith

private lemma root_eq_of_atom_reflTransGen {V : Type*} [Finite V] {W : WeightedDigraph V} {k : ℕ}
    {Q : Digraph V} (hQ : Q ∈ W.minKInForests k) {U : Set V}
    (hU : U ∈ Digraph.forestAtoms (W.minKInForests k)) {u₁ u₂ r₁ r₂ : V}
    (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hr₁ : r₁ ∈ Q.inForestRoots) (hr₂ : r₂ ∈ Q.inForestRoots)
    (hq₁ : ReflTransGen Q.Adj u₁ r₁) (hq₂ : ReflTransGen Q.Adj u₂ r₂) : r₁ = r₂ := by
  have hQ_in := W.isInForest_of_mem_minKInForests hQ
  obtain ⟨rQ, hrQ, hUQ⟩ := Digraph.forestAtom_subset_inSubtreeVerts hQ hQ_in hU
  have h1 : Q.inForestRoot u₁ = rQ := (hQ_in.mem_inSubtreeVerts_iff_inForestRoot_eq hrQ u₁).mp
    (hUQ hu₁)
  have h2 : Q.inForestRoot u₂ = rQ := (hQ_in.mem_inSubtreeVerts_iff_inForestRoot_eq hrQ u₂).mp
    (hUQ hu₂)
  exact (hQ_in.inForestRoot_eq_of_isSink_of_reflTransGen
    (Digraph.mem_inForestRoots_iff.mp hr₁) hq₁).symm.trans
    (h1.trans (h2.symm.trans (hQ_in.inForestRoot_eq_of_isSink_of_reflTransGen
      (Digraph.mem_inForestRoots_iff.mp hr₂) hq₂)))

private lemma reach_component_of_outArc_outside_tree {V : Type*} [Finite V] {W : WeightedDigraph V}
    {k : ℕ} {F₀ G : Digraph V} (hF₀ : F₀ ∈ W.minKInForests k) (hG : G ∈ W.minKInForests k)
    {U : Set V} (hU : U ∈ unlabeledAtomsAt W k) (hinF₀ : F₀.reverse.extBoundary U = ∅)
    {rG : V} (hrG : rG ∈ G.inForestRoots) (hUG : U ⊆ G.inSubtreeVerts rG)
    {x z : V} (hxU : x ∈ U) (hzU : z ∉ U) (hxz : F₀.Adj x z) (hzG : z ∉ G.inSubtreeVerts rG)
    {u : V} (huU : u ∈ U) :
    ∃ x' ∈ inducedComponentVerts F₀ U x, ReflTransGen G.Adj u x' := by
  have hF₀_in := W.isInForest_of_mem_minKInForests hF₀
  have hG_in := W.isInForest_of_mem_minKInForests hG
  have hU_unf := mem_unlabeledAtomsAt_iff_mem_unlabeledForestAtoms.mp hU
  have hU_atom := (Digraph.mem_unlabeledForestAtoms_iff.mp hU_unf).1
  have hdisjF₀ := W.disjoint_roots_of_mem_unlabeledForestAtoms hU_unf hF₀
  have hdisjG := W.disjoint_roots_of_mem_unlabeledForestAtoms hU_unf hG
  let X := inducedComponentVerts F₀ U x
  have hXU : X ⊆ U := inducedComponentVerts_subset F₀ U x
  have hsink_x : (F₀.induce U).IsSink ⟨x, hxU⟩ :=
    (isSink_induce_iff_exists_adj_not_mem hF₀_in hdisjF₀ hxU).mpr ⟨z, hzU, hxz⟩
  obtain ⟨rF₀, _, hUF₀⟩ := Digraph.forestAtom_subset_inSubtreeVerts hF₀ hF₀_in hU_atom
  let t := G.inForestRoot z
  have ht : t ∈ G.inForestRoots := Digraph.mem_inForestRoots_iff.mpr (hG_in.inForestRoot_isSink z)
  have hzt : z ∈ G.inSubtreeVerts t :=
    Digraph.mem_inSubtreeVerts_iff.mpr (hG_in.reflTransGen_inForestRoot z)
  have ht_ne : t ≠ rG := fun h ↦ hzG (h ▸ hzt)
  have hdisj_rGt := hG_in.pairwiseDisjoint_inSubtreeVerts hrG ht ht_ne.symm
  have hdisj_Xt : Disjoint X (G.inSubtreeVerts t) := hdisj_rGt.mono_left (hXU.trans hUG)
  have hinX : F₀.reverse.extBoundary X = ∅ := by
    rw [← inNeighborhood_eq_reverse_extBoundary]
    exact inNeighborhood_inducedComponentVerts_eq_empty
      (inNeighborhood_eq_reverse_extBoundary F₀ U ▸ hinF₀) x
  have houtX : F₀.extBoundary X ⊆ G.inSubtreeVerts t := fun w hw ↦ by
    have hw_sub := outNeighborhood_inducedComponentVerts_subset hF₀_in hxU hsink_x
      (outNeighborhood_eq_extBoundary F₀ X ▸ hw)
    exact (hF₀_in.eq_of_adj_left hw_sub.2 hxz) ▸ hzt
  obtain ⟨hFR_in, hRF_in⟩ := hF₀_in.arcReplace_of_subset_sdiff_components hG_in ht
    (fun v hvX ↦ ⟨hUF₀ (hXU hvX), Set.disjoint_left.mp hdisj_Xt hvX⟩) hinX houtX
  have hR_min := arcReplace_mem_minKInForests_of_disjoint hF₀ hG hFR_in hRF_in
    (hdisjF₀.mono_right hXU) (hdisjG.mono_right hXU)
  let R := G.arcReplace F₀ X
  have htR : t ∈ R.inForestRoots := by
    rw [Digraph.arcReplace_inForestRoots]
    exact .inr ⟨Set.disjoint_right.mp hdisj_Xt (Digraph.self_mem_inSubtreeVerts G t), ht⟩
  have hxR : ReflTransGen R.Adj x t :=
    .head ((Digraph.arcReplace_adj_of_mem (self_mem_inducedComponentVerts F₀ hxU) z).mpr hxz)
      (reflTransGen_arcReplace_of_not_mem (Digraph.mem_inSubtreeVerts_iff.mp hzt)
        fun a hat ↦ Set.disjoint_right.mp hdisj_Xt (Digraph.mem_inSubtreeVerts_iff.mpr hat))
  obtain ⟨rR, hrR, hUR⟩ := Digraph.forestAtom_subset_inSubtreeVerts hR_min hRF_in hU_atom
  have hrR_eq : rR = t := ((hRF_in.mem_inSubtreeVerts_iff_inForestRoot_eq hrR x).mp
    (hUR hxU)).symm.trans
    (hRF_in.inForestRoot_eq_of_isSink_of_reflTransGen (Digraph.mem_inForestRoots_iff.mp htR) hxR)
  exact exists_mem_of_reflTransGen_arcReplace_not_mem
    (Set.disjoint_left.mp hdisj_rGt (hUG huU))
    (Digraph.mem_inSubtreeVerts_iff.mp (hrR_eq ▸ hUR huU))

/-! ### Restrictions on outgoing arcs from an atom -/

/-- Under strict convexity at `k`, in any minimal `k`-component forest `G`, at most one outgoing
arc from an unlabeled atom `U` in a minimal `k`-component forest `F` has its head outside the
`G`-tree containing `U`. -/
theorem lemma3_atMostOne_outArc_outside_tree {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {F G : Digraph V} (hF : F ∈ W.minKInForests k) (hG : G ∈ W.minKInForests k)
    {U : Set V} (hU : U ∈ unlabeledAtomsAt W k)
    {rG : V} (hrG : rG ∈ G.inForestRoots) (hUG : U ⊆ G.inSubtreeVerts rG) :
    {e ∈ outArcsFrom F U | e.2 ∉ G.inSubtreeVerts rG}.Subsingleton := by
  intro e₁ he₁ e₂ he₂
  by_contra hne
  have hU_unf := mem_unlabeledAtomsAt_iff_mem_unlabeledForestAtoms.mp hU
  obtain ⟨F₀, hF₀, hF₀U, hinF₀⟩ := W.exists_inBoundary_eq_empty_of_mem_forestAtoms hstrict hF
    (Digraph.mem_unlabeledForestAtoms_iff.mp hU_unf).1
  have hF₀_in := W.isInForest_of_mem_minKInForests hF₀
  have hG_in := W.isInForest_of_mem_minKInForests hG
  have he₁' : e₁ ∈ outArcsFrom F₀ U := (outArcsFrom_eq_of_forall_mem hF₀U).symm ▸ he₁.1
  have he₂' : e₂ ∈ outArcsFrom F₀ U := (outArcsFrom_eq_of_forall_mem hF₀U).symm ▸ he₂.1
  obtain ⟨hxU, hz₁U, hxz₁⟩ := mem_outArcsFrom_iff.mp he₁'
  obtain ⟨hyU, hz₂U, hyz₂⟩ := mem_outArcsFrom_iff.mp he₂'
  have hxy_ne : e₁.1 ≠ e₂.1 := fun h ↦ hne (Prod.ext h (hF₀_in.eq_of_adj_left (h ▸ hxz₁) hyz₂))
  have hdisjF₀ := W.disjoint_roots_of_mem_unlabeledForestAtoms hU_unf hF₀
  have hsink_x : (F₀.induce U).IsSink ⟨e₁.1, hxU⟩ :=
    (isSink_induce_iff_exists_adj_not_mem hF₀_in hdisjF₀ hxU).mpr ⟨e₁.2, hz₁U, hxz₁⟩
  have hsink_y : (F₀.induce U).IsSink ⟨e₂.1, hyU⟩ :=
    (isSink_induce_iff_exists_adj_not_mem hF₀_in hdisjF₀ hyU).mpr ⟨e₂.2, hz₂U, hyz₂⟩
  let X := inducedComponentVerts F₀ U e₁.1
  let Y := inducedComponentVerts F₀ U e₂.1
  have hXY_disj := disjoint_inducedComponentVerts_of_isSink_ne hF₀_in hxU hyU hsink_x hsink_y hxy_ne
  have hstepXY : ∀ v ∈ X, ∃ y' ∈ Y, TransGen G.Adj v y' := fun v hvX ↦ by
    obtain ⟨y', hy'Y, hvy'⟩ := reach_component_of_outArc_outside_tree hF₀ hG hU hinF₀
      hrG hUG hyU hz₂U hyz₂ he₂.2 (inducedComponentVerts_subset F₀ U e₁.1 hvX)
    exact ⟨y', hy'Y, (reflTransGen_iff_eq_or_transGen.mp hvy').resolve_left
      fun h ↦ Set.disjoint_left.mp hXY_disj hvX (h ▸ hy'Y)⟩
  have hstepYX : ∀ u ∈ Y, ∃ x' ∈ X, TransGen G.Adj u x' := fun u huY ↦ by
    obtain ⟨x', hx'X, hux'⟩ := reach_component_of_outArc_outside_tree hF₀ hG hU hinF₀
      hrG hUG hxU hz₁U hxz₁ he₁.2 (inducedComponentVerts_subset F₀ U e₂.1 huY)
    exact ⟨x', hx'X, (reflTransGen_iff_eq_or_transGen.mp hux').resolve_left
      fun h ↦ Set.disjoint_right.mp hXY_disj huY (h ▸ hx'X)⟩
  obtain ⟨l, hl⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp hG_in.isAcyclic
  have htrans_lt : ∀ {a b : V}, TransGen G.Adj a b → @LT.lt V l.toLT a b := by
    intro a b hab
    induction hab with
    | single h => exact hl h
    | tail _ h ih => exact lt_trans ih (hl h)
  have hX_fin := Set.toFinite X
  have hs_ne : hX_fin.toFinset.Nonempty :=
    ⟨e₁.1, hX_fin.mem_toFinset.mpr (self_mem_inducedComponentVerts F₀ hxU)⟩
  let m : V := @Finset.max' V l hX_fin.toFinset hs_ne
  obtain ⟨y', hy'Y, hmy'⟩ :=
    hstepXY m (hX_fin.mem_toFinset.mp (@Finset.max'_mem V l hX_fin.toFinset hs_ne))
  obtain ⟨x', hx'X, hy'x'⟩ := hstepYX y' hy'Y
  exact @not_lt_of_ge V l.toPreorder x' m
    (@Finset.le_max' V l hX_fin.toFinset x' (hX_fin.mem_toFinset.mpr hx'X))
    (htrans_lt (hmy'.trans hy'x'))

/-- Under strict convexity at `k`, in any minimal `k`-component forest `F`, at most one arc leaves
an unlabeled atom `U` and enters a given atom `E`. -/
theorem cor1_atMostOne_outArc_to_atom {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {F : Digraph V} (hF : F ∈ W.minKInForests k)
    {U E : Set V} (hU : U ∈ unlabeledAtomsAt W k) (hE : E ∈ atomsAt W k) :
    (outArcsBetween F U E).Subsingleton := by
  intro e₁ he₁ e₂ he₂
  have hne : U ≠ E := fun h ↦
    (mem_outArcsBetween_iff.mp he₁).2.1 (h ▸ (mem_outArcsBetween_iff.mp he₁).2.2.1)
  have hU_atom := (Digraph.mem_unlabeledForestAtoms_iff.mp
    (mem_unlabeledAtomsAt_iff_mem_unlabeledForestAtoms.mp hU)).1
  obtain ⟨G, hG, rU, hrU, rE, hrE, hr_ne, hUG, hEG⟩ :=
    Digraph.exists_forest_atom_not_same (fun _ hH ↦ W.isInForest_of_mem_minKInForests hH)
      hU_atom (mem_atomsAt_iff.mp hE) hne
  have hdisj := (W.isInForest_of_mem_minKInForests hG).pairwiseDisjoint_inSubtreeVerts hrU hrE hr_ne
  exact lemma3_atMostOne_outArc_outside_tree hstrict hF hG hU hrU hUG
    ⟨outArcsBetween_subset_outArcsFrom F U E he₁,
      Set.disjoint_right.mp hdisj (hEG (mem_outArcsBetween_iff.mp he₁).2.2.1)⟩
    ⟨outArcsBetween_subset_outArcsFrom F U E he₂,
      Set.disjoint_right.mp hdisj (hEG (mem_outArcsBetween_iff.mp he₂).2.2.1)⟩

/-- Under strict convexity at `k`, in any minimal `k`-component forest `F`, at most one arc leaves
any atom `A` and enters a given atom `E`. -/
theorem cor1_atMostOne_outArc_between_atoms {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {F : Digraph V} (hF : F ∈ W.minKInForests k)
    {A E : Set V} (hA : A ∈ atomsAt W k) (hE : E ∈ atomsAt W k) :
    (outArcsBetween F A E).Subsingleton := by
  rcases mem_labeledAtomsAt_or_mem_unlabeledAtomsAt hA with hlab | hunlab
  · have hext := W.extBoundary_eq_empty_of_mem_labeledForestAtoms hstrict hF
      (mem_labeledAtomsAt_iff_mem_labeledForestAtoms.mp hlab)
    intro e he
    have hmem : e.2 ∈ F.extBoundary A :=
      outNeighborhood_eq_extBoundary F A ▸
        snd_mem_outNeighborhood_of_mem_outArcsFrom (outArcsBetween_subset_outArcsFrom F A E he)
    rw [hext] at hmem
    exact hmem.elim
  · exact cor1_atMostOne_outArc_to_atom hstrict hF hunlab hE

/-- Under strict convexity at `k`, if an arc outgoing from an unlabeled atom `U` in a minimal
`k`-component forest `F` enters a labeled atom `M`, then it is the unique outgoing arc from `U`.
-/
theorem thm2_unique_outArc_of_enters_labeledAtom {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {F : Digraph V} (hF : F ∈ W.minKInForests k)
    {U M : Set V} (hU : U ∈ unlabeledAtomsAt W k) (hM : M ∈ labeledAtomsAt W k)
    {e₀ : V × V} (he₀ : e₀ ∈ outArcsBetween F U M) :
    outArcsFrom F U = {e₀} := by
  ext e₁; simp only [Set.mem_singleton_iff]
  refine ⟨fun he₁ ↦ ?_, fun h ↦ h ▸ outArcsBetween_subset_outArcsFrom F U M he₀⟩
  by_contra hne
  have hU_unf := mem_unlabeledAtomsAt_iff_mem_unlabeledForestAtoms.mp hU
  have hU_atom := (Digraph.mem_unlabeledForestAtoms_iff.mp hU_unf).1
  have hM_lab := mem_labeledAtomsAt_iff_mem_labeledForestAtoms.mp hM
  have hM_atom := (Digraph.mem_labeledForestAtoms_iff.mp hM_lab).1
  obtain ⟨F₀, hF₀, hF₀U, hinF₀⟩ :=
    W.exists_inBoundary_eq_empty_of_mem_forestAtoms hstrict hF hU_atom
  have hF₀_in := W.isInForest_of_mem_minKInForests hF₀
  have he₀' : e₀ ∈ outArcsBetween F₀ U M := (outArcsBetween_eq_of_forall_mem hF₀U).symm ▸ he₀
  have he₁' : e₁ ∈ outArcsFrom F₀ U := (outArcsFrom_eq_of_forall_mem hF₀U).symm ▸ he₁
  obtain ⟨hx₀U, hz₀U, hz₀M, hx₀z₀⟩ := mem_outArcsBetween_iff.mp he₀'
  obtain ⟨hx₁U, hz₁U, hx₁z₁⟩ := mem_outArcsFrom_iff.mp he₁'
  let E := SetAlgebra.atomThrough (Digraph.forestGenerators (W.minKInForests k)) e₁.2
  have hE_atom : E ∈ Digraph.forestAtoms (W.minKInForests k) :=
    Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms _ e₁.2
  have hz₁E : e₁.2 ∈ E := SetAlgebra.self_mem_atomThrough _ e₁.2
  have hUE : U ≠ E := fun h ↦ hz₁U (h ▸ hz₁E)
  have hz₁M : e₁.2 ∉ M := fun hmem ↦ hne <|
    cor1_atMostOne_outArc_to_atom hstrict hF₀ hU (labeledAtomsAt_subset_atomsAt W k hM)
      (mem_outArcsBetween_iff.mpr ⟨hx₁U, hz₁U, hmem, hx₁z₁⟩) he₀'
  have hEM : E ≠ M := fun h ↦ hz₁M (h ▸ hz₁E)
  have hUM : U ≠ M := fun h ↦
    Set.disjoint_left.mp (disjoint_labeledAtomsAt_unlabeledAtomsAt W k) hM (h ▸ hU)
  have hnot_out : ∀ {G : Digraph V}, G ∈ W.minKInForests k → ∀ {rU rE' rM' : V},
      rU ∈ G.inForestRoots → rE' ∈ G.inForestRoots → rM' ∈ G.inForestRoots →
      rU ≠ rE' → rU ≠ rM' → U ⊆ G.inSubtreeVerts rU →
      E ⊆ G.inSubtreeVerts rE' → M ⊆ G.inSubtreeVerts rM' → False := by
    intro G hG rU rE' rM' hrU hrE' hrM' hrUE hrUM hUG hEG hMG
    have hG_in := W.isInForest_of_mem_minKInForests hG
    exact hne <| lemma3_atMostOne_outArc_outside_tree hstrict hF₀ hG hU hrU hUG
      ⟨he₁', Set.disjoint_right.mp (hG_in.pairwiseDisjoint_inSubtreeVerts hrU hrE' hrUE)
        (hEG hz₁E)⟩
      ⟨outArcsBetween_subset_outArcsFrom F₀ U M he₀', Set.disjoint_right.mp
        (hG_in.pairwiseDisjoint_inSubtreeVerts hrU hrM' hrUM) (hMG hz₀M)⟩
  have hnot_triple : ¬ (atomTripleSeparateForests (W.minKInForests k) U E M).Nonempty := by
    rintro ⟨G, hG⟩; rw [mem_atomTripleSeparateForests_iff] at hG
    rcases hG with ⟨hG, rU, hrU, rE, hrE, rM, hrM, hrUE, _, hrUM, hUG, hEG, hMG⟩
    exact hnot_out hG hrU hrE hrM hrUE hrUM hUG hEG hMG
  have hnot_splitU : ¬ (atomSplitForests (W.minKInForests k) U E M).Nonempty := by
    rintro ⟨G, hG⟩; rw [mem_atomSplitForests_iff] at hG
    rcases hG with ⟨hG, rU, hrU, rEM, hrEM, hr_ne, hUG, hEG, hMG⟩
    exact hnot_out hG hrU hrEM hrEM hr_ne hr_ne hUG hEG hMG
  have hsplitE : (atomSplitForests (W.minKInForests k) E U M).Nonempty := by
    have harr := lemma2_three_atoms_arrangement (fun _ hH ↦ W.isInForest_of_mem_minKInForests hH)
      hU_atom hE_atom hM_atom hUE hEM hUM
    tauto
  obtain ⟨G, hG⟩ := hsplitE
  rw [mem_atomSplitForests_iff] at hG
  rcases hG with ⟨hG, rE, hrE, rUM, hrUM, hr_ne, hEG, hUG, hMG⟩
  have hG_in := W.isInForest_of_mem_minKInForests hG
  have hdisjF₀ := W.disjoint_roots_of_mem_unlabeledForestAtoms hU_unf hF₀
  have hdisjG := W.disjoint_roots_of_mem_unlabeledForestAtoms hU_unf hG
  have hsink₁ := (isSink_induce_iff_exists_adj_not_mem hF₀_in hdisjF₀ hx₁U).mpr ⟨_, hz₁U, hx₁z₁⟩
  have hsink₀ := (isSink_induce_iff_exists_adj_not_mem hF₀_in hdisjF₀ hx₀U).mpr ⟨_, hz₀U, hx₀z₀⟩
  let X := inducedComponentVerts F₀ U e₁.1
  let Y := inducedComponentVerts F₀ U e₀.1
  let D := X ∪ Y
  have hDU : D ⊆ U := Set.union_subset (inducedComponentVerts_subset F₀ U e₁.1)
    (inducedComponentVerts_subset F₀ U e₀.1)
  have hinD : F₀.reverse.extBoundary D = ∅ := by
    have hinX := inNeighborhood_inducedComponentVerts_eq_empty
      (inNeighborhood_eq_reverse_extBoundary F₀ U ▸ hinF₀) e₁.1
    have hinY := inNeighborhood_inducedComponentVerts_eq_empty
      (inNeighborhood_eq_reverse_extBoundary F₀ U ▸ hinF₀) e₀.1
    rw [inNeighborhood_eq_reverse_extBoundary] at hinX hinY
    have hsub := F₀.reverse.extBoundary_union_subset X Y
    rw [hinX, hinY, Set.union_empty] at hsub
    exact Set.eq_empty_of_subset hsub rfl
  have hdisj_EM := hG_in.pairwiseDisjoint_inSubtreeVerts hrE hrUM hr_ne
  have hdisj_UM := (Digraph.forestAtoms_disjoint_or_eq hU_atom hM_atom).resolve_right hUM
  have hextGM := W.extBoundary_eq_empty_of_mem_labeledForestAtoms hstrict hG hM_lab
  have hGF_in : (G.arcReplace F₀ D).IsInForest := by
    apply hG_in.arcReplace_of_unreachable hF₀_in
    rintro a ha b ⟨⟨d, hdD, hbd⟩, _⟩ hab
    have hb_tree : b ∈ G.inSubtreeVerts rUM := Digraph.mem_inSubtreeVerts_of_adj hbd (hUG (hDU hdD))
    rcases F₀.extBoundary_union_subset X Y ha with haX | haY
    · have ha_sub := outNeighborhood_inducedComponentVerts_subset hF₀_in hx₁U hsink₁
        (outNeighborhood_eq_extBoundary F₀ X ▸ haX)
      have ha_eq : a = e₁.2 := hF₀_in.eq_of_adj_left ha_sub.2 hx₁z₁
      exact Set.disjoint_left.mp hdisj_EM
        (mem_inSubtreeVerts_of_root_of_reflTransGen hG_in hrE (hEG (ha_eq ▸ hz₁E)) hab) hb_tree
    · have ha_sub := outNeighborhood_inducedComponentVerts_subset hF₀_in hx₀U hsink₀
        (outNeighborhood_eq_extBoundary F₀ Y ▸ haY)
      have ha_eq : a = e₀.2 := hF₀_in.eq_of_adj_left ha_sub.2 hx₀z₀
      have hbM := mem_of_extBoundary_eq_empty_of_reflTransGen hextGM (ha_eq ▸ hz₀M) hab
      exact Set.disjoint_left.mp hdisj_UM (hDU hdD)
        (mem_of_extBoundary_eq_empty_of_reflTransGen hextGM hbM (.single hbd))
  have hQ_min := arcReplace_mem_minKInForests_of_disjoint hF₀ hG
    (hF₀_in.arcReplace_of_inBoundary_eq_empty hG_in hinD) hGF_in
    (hdisjF₀.mono_right hDU) (hdisjG.mono_right hDU)
  let Q := G.arcReplace F₀ D
  have hrE_Q : rE ∈ Q.inForestRoots := by
    rw [Digraph.arcReplace_inForestRoots]
    exact .inr ⟨fun h ↦ Set.disjoint_left.mp hdisj_EM
      (Digraph.self_mem_inSubtreeVerts G rE) (hUG (hDU h)), hrE⟩
  have hrUM_Q : rUM ∈ Q.inForestRoots := by
    rw [Digraph.arcReplace_inForestRoots]
    exact .inr ⟨fun h ↦ Set.disjoint_left.mp hdisjG hrUM (hDU h), hrUM⟩
  have hx₁_Q : ReflTransGen Q.Adj e₁.1 rE := .head
    ((Digraph.arcReplace_adj_of_mem (Or.inl (self_mem_inducedComponentVerts F₀ hx₁U)) e₁.2).mpr
      hx₁z₁)
    (reflTransGen_arcReplace_of_not_mem (Digraph.mem_inSubtreeVerts_iff.mp (hEG hz₁E))
      fun a ha h ↦
        Set.disjoint_left.mp hdisj_EM (Digraph.mem_inSubtreeVerts_iff.mpr ha) (hUG (hDU h)))
  have hx₀_Q : ReflTransGen Q.Adj e₀.1 rUM := .head
    ((Digraph.arcReplace_adj_of_mem (Or.inr (self_mem_inducedComponentVerts F₀ hx₀U)) e₀.2).mpr
      hx₀z₀)
    (reflTransGen_arcReplace_of_extBoundary_empty hextGM (hdisj_UM.mono_left hDU) hz₀M
      (Digraph.mem_inSubtreeVerts_iff.mp (hMG hz₀M)))
  exact hr_ne (root_eq_of_atom_reflTransGen hQ_min hU_atom hx₁U hx₀U hrE_Q hrUM_Q hx₁_Q hx₀_Q)

private lemma lemma4_aux {V : Type*} [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {U E S : Set V}
    (hU : U ∈ unlabeledAtomsAt W k) (hE : E ∈ unlabeledAtomsAt W k)
    (hS : S ∈ unlabeledAtomsAt W k) {G : Digraph V} (hG : G ∈ W.minKInForests k)
    (hinG : inNeighborhood G U = ∅) {rG : V} (hrG : rG ∈ G.inForestRoots)
    (hUG : U ⊆ G.inSubtreeVerts rG) (hdisjE : Disjoint E (G.inSubtreeVerts rG))
    {F : Digraph V} (hF : F ∈ W.minKInForests k) :
    (outArcsBetween F U (E ∪ S)).Subsingleton := by
  have hstep : ∀ {e₁ e₂ : V × V}, e₁ ∈ outArcsBetween F U (E ∪ S) →
      e₂ ∈ outArcsBetween F U (E ∪ S) → e₁.2 ∈ E → e₂.2 ∈ S → e₁ ≠ e₂ → False := by
    intro e₁ e₂ he₁ he₂ he₁E _ hne
    have hU_unf := mem_unlabeledAtomsAt_iff_mem_unlabeledForestAtoms.mp hU
    have hU_atom := (Digraph.mem_unlabeledForestAtoms_iff.mp hU_unf).1
    have he₁_sub : e₁.2 ∉ G.inSubtreeVerts rG := Set.disjoint_left.mp hdisjE he₁E
    have he₂_sub : e₂.2 ∈ G.inSubtreeVerts rG := by
      by_contra hnot
      exact hne <| lemma3_atMostOne_outArc_outside_tree hstrict hF hG hU hrG hUG
        ⟨outArcsBetween_subset_outArcsFrom F U (E ∪ S) he₁, he₁_sub⟩
        ⟨outArcsBetween_subset_outArcsFrom F U (E ∪ S) he₂, hnot⟩
    have hinG' : G.reverse.extBoundary U = ∅ := inNeighborhood_eq_reverse_extBoundary G U ▸ hinG
    have hQ_min : G.arcReplace F U ∈ W.minKInForests k :=
      W.arcReplace_mem_minKInForests_of_inBoundary_eq_empty hstrict hG hF
        (Digraph.forestAtoms_subset_forestAlgebra hU_atom) hinG'
    let Q := G.arcReplace F U
    have hG_in := W.isInForest_of_mem_minKInForests hG
    have hdisjG := W.disjoint_roots_of_mem_unlabeledForestAtoms hU_unf hG
    let t₁ := G.inForestRoot e₁.2
    have ht₁ : t₁ ∈ G.inForestRoots :=
      Digraph.mem_inForestRoots_iff.mpr (hG_in.inForestRoot_isSink e₁.2)
    have he₁t₁ : e₁.2 ∈ G.inSubtreeVerts t₁ :=
      Digraph.mem_inSubtreeVerts_iff.mpr (hG_in.reflTransGen_inForestRoot e₁.2)
    have ht₁_ne : t₁ ≠ rG := fun h ↦ he₁_sub (h ▸ he₁t₁)
    have hdisj_t₁U := (hG_in.pairwiseDisjoint_inSubtreeVerts ht₁ hrG ht₁_ne).mono_right hUG
    have ht₁_Q : t₁ ∈ Q.inForestRoots := by
      rw [Digraph.arcReplace_inForestRoots]
      exact .inr ⟨Set.disjoint_left.mp hdisj_t₁U (Digraph.self_mem_inSubtreeVerts G t₁), ht₁⟩
    have hrG_Q : rG ∈ Q.inForestRoots := by
      rw [Digraph.arcReplace_inForestRoots]
      exact .inr ⟨Set.disjoint_left.mp hdisjG hrG, hrG⟩
    obtain ⟨hx₁U, _, _, hx₁z₁⟩ := mem_outArcsBetween_iff.mp he₁
    obtain ⟨hx₂U, hz₂U, _, hx₂z₂⟩ := mem_outArcsBetween_iff.mp he₂
    have he₁Q : ReflTransGen Q.Adj e₁.1 t₁ := .head
      ((Digraph.arcReplace_adj_of_mem hx₁U e₁.2).mpr hx₁z₁)
      (reflTransGen_arcReplace_of_not_mem (Digraph.mem_inSubtreeVerts_iff.mp he₁t₁)
        fun a ha ↦ Set.disjoint_left.mp hdisj_t₁U (Digraph.mem_inSubtreeVerts_iff.mpr ha))
    have he₂Q : ReflTransGen Q.Adj e₂.1 rG := .head
      ((Digraph.arcReplace_adj_of_mem hx₂U e₂.2).mpr hx₂z₂)
      (reflTransGen_arcReplace_of_inBoundary_eq_empty hinG' hz₂U
        (Digraph.mem_inSubtreeVerts_iff.mp he₂_sub))
    exact ht₁_ne (root_eq_of_atom_reflTransGen hQ_min hU_atom hx₁U hx₂U ht₁_Q hrG_Q he₁Q he₂Q)
  have hmem_sub : ∀ {e : V × V} {T : Set V}, e ∈ outArcsBetween F U (E ∪ S) → e.2 ∈ T →
      e ∈ outArcsBetween F U T := fun he hT ↦
    mem_outArcsBetween_iff.mpr ⟨(mem_outArcsBetween_iff.mp he).1,
      (mem_outArcsBetween_iff.mp he).2.1, hT, (mem_outArcsBetween_iff.mp he).2.2.2⟩
  intro e₁ he₁ e₂ he₂
  by_contra hne
  rcases (mem_outArcsBetween_iff.mp he₁).2.2.1 with he₁E | he₁S <;>
    rcases (mem_outArcsBetween_iff.mp he₂).2.2.1 with he₂E | he₂S
  · exact hne <| cor1_atMostOne_outArc_to_atom hstrict hF hU
      (unlabeledAtomsAt_subset_atomsAt W k hE) (hmem_sub he₁ he₁E) (hmem_sub he₂ he₂E)
  · exact hstep he₁ he₂ he₁E he₂S hne
  · exact hstep he₂ he₁ he₂E he₁S (Ne.symm hne)
  · exact hne <| cor1_atMostOne_outArc_to_atom hstrict hF hU
      (unlabeledAtomsAt_subset_atomsAt W k hS) (hmem_sub he₁ he₁S) (hmem_sub he₂ he₂S)

/-- Under strict convexity at `k`, if some minimal `k`-component forest `G` has no arcs entering
an unlabeled atom `U` and leaves at least one of two unlabeled atoms `E`, `S` outside `U`'s
`G`-tree, then every minimal `k`-component forest `F` has at most one arc leaving `U` into
`E ∪ S`. -/
theorem lemma4_atMostOne_outArc_to_union_of_inBoundary_empty {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {U E S : Set V} (hU : U ∈ unlabeledAtomsAt W k)
    (hE : E ∈ unlabeledAtomsAt W k) (hS : S ∈ unlabeledAtomsAt W k)
    {G : Digraph V} (hG : G ∈ W.minKInForests k) (hinG : inNeighborhood G U = ∅)
    {rG : V} (hrG : rG ∈ G.inForestRoots) (hUG : U ⊆ G.inSubtreeVerts rG)
    (hsep : Disjoint E (G.inSubtreeVerts rG) ∨ Disjoint S (G.inSubtreeVerts rG))
    {F : Digraph V} (hF : F ∈ W.minKInForests k) :
    (outArcsBetween F U (E ∪ S)).Subsingleton := by
  rcases hsep with hdisjE | hdisjS
  · exact lemma4_aux hstrict hU hE hS hG hinG hrG hUG hdisjE hF
  · rw [Set.union_comm]
    exact lemma4_aux hstrict hU hS hE hG hinG hrG hUG hdisjS hF

/-! ### Connected components of induced subdigraphs on an unlabeled atom -/

/-- Under strict convexity at `k`, for any connected component `X` of `F.induce U` on an unlabeled
atom `U`, there exists a minimal `k`-component forest `H` agreeing with `F` on `X` and having
no incoming arcs to `X`. -/
theorem thm3_part1_exists_inBoundary_empty {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {F : Digraph V} (hF : F ∈ W.minKInForests k)
    {U X : Set V} (hU : U ∈ unlabeledAtomsAt W k)
    (hX : ∃ (x : V) (hx : x ∈ U), (F.induce U).IsSink ⟨x, hx⟩ ∧
      X = inducedComponentVerts F U x) :
    ∃ H ∈ W.minKInForests k, (∀ u ∈ X, H.Adj u = F.Adj u) ∧ inNeighborhood H X = ∅ := by
  obtain ⟨x, _, _, rfl⟩ := hX
  have hU_unf := mem_unlabeledAtomsAt_iff_mem_unlabeledForestAtoms.mp hU
  obtain ⟨H, hH, hHU, hinHU⟩ := W.exists_inBoundary_eq_empty_of_mem_forestAtoms hstrict hF
    (Digraph.mem_unlabeledForestAtoms_iff.mp hU_unf).1
  refine ⟨H, hH, fun u hu ↦ hHU u (inducedComponentVerts_subset F U x hu), ?_⟩
  rw [← inducedComponentVerts_eq_of_forall_mem hHU x]
  exact inNeighborhood_inducedComponentVerts_eq_empty
    (inNeighborhood_eq_reverse_extBoundary H U ▸ hinHU) x

/-- Under strict convexity at `k`, all minimal `k`-component forests assign the same total outgoing
weight to any connected component `X` of `F.induce U`, and replacing outgoing arcs from `X` in `F`
with those of another minimal forest `G` yields a minimal `k`-component forest whenever it remains
an entering forest. -/
theorem thm3_part2_setWeight_eq_and_arcReplace_mem {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {F : Digraph V} (hF : F ∈ W.minKInForests k)
    {U X : Set V} (hU : U ∈ unlabeledAtomsAt W k)
    (hX : ∃ (x : V) (hx : x ∈ U), (F.induce U).IsSink ⟨x, hx⟩ ∧
      X = inducedComponentVerts F U x) :
    (∀ G ∈ W.minKInForests k, W.setWeight G X = W.setWeight F X) ∧
      (∀ G ∈ W.minKInForests k,
        (F.arcReplace G X).IsInForest → F.arcReplace G X ∈ W.minKInForests k) := by
  obtain ⟨x, hx, hsink, rfl⟩ := hX
  have hU_unf := mem_unlabeledAtomsAt_iff_mem_unlabeledForestAtoms.mp hU
  have hU_atom := (Digraph.mem_unlabeledForestAtoms_iff.mp hU_unf).1
  obtain ⟨F₀, hF₀, hF₀U, hinF₀⟩ :=
    W.exists_inBoundary_eq_empty_of_mem_forestAtoms hstrict hF hU_atom
  have hF₀_in := W.isInForest_of_mem_minKInForests hF₀
  have hX_eq := inducedComponentVerts_eq_of_forall_mem hF₀U x
  have hsink₀ : (F₀.induce U).IsSink ⟨x, hx⟩ := Digraph.induce_eq_of_forall_mem hF₀U ▸ hsink
  let X := inducedComponentVerts F U x
  let Y := U \ X
  have hXU : X ⊆ U := inducedComponentVerts_subset F U x
  have hinX : F₀.reverse.extBoundary X = ∅ := by
    change F₀.reverse.extBoundary (inducedComponentVerts F U x) = ∅
    rw [← hX_eq, ← inNeighborhood_eq_reverse_extBoundary]
    exact inNeighborhood_inducedComponentVerts_eq_empty
      (inNeighborhood_eq_reverse_extBoundary F₀ U ▸ hinF₀) x
  have hinY : F₀.reverse.extBoundary Y = ∅ := by
    change F₀.reverse.extBoundary (U \ inducedComponentVerts F U x) = ∅
    rw [← hX_eq, ← inNeighborhood_eq_reverse_extBoundary]
    exact inNeighborhood_sdiff_inducedComponentVerts_eq_empty hF₀_in
      (inNeighborhood_eq_reverse_extBoundary F₀ U ▸ hinF₀) hx hsink₀
  have hdisjF₀ := W.disjoint_roots_of_mem_unlabeledForestAtoms hU_unf hF₀
  have hdisjF := W.disjoint_roots_of_mem_unlabeledForestAtoms hU_unf hF
  have hwt_eq : ∀ G ∈ W.minKInForests k, W.setWeight G X = W.setWeight F X := fun G hG ↦ by
    have hG_in := W.isInForest_of_mem_minKInForests hG
    have hG_le : G ≤ W.graph := (Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hG).1).1
    have hdisjG := W.disjoint_roots_of_mem_unlabeledForestAtoms hU_unf hG
    have hle_X := setWeight_le_of_inBoundary_eq_empty hF₀ hG_le hG_in hinX
      (hdisjF₀.mono_right hXU) (hdisjG.mono_right hXU)
    have hle_Y := setWeight_le_of_inBoundary_eq_empty hF₀ hG_le hG_in hinY
      (hdisjF₀.mono_right Set.sdiff_subset) (hdisjG.mono_right Set.sdiff_subset)
    have hU_eq := W.setWeight_eq_of_mem_forestAlgebra hstrict
      (Digraph.forestAtoms_subset_forestAlgebra hU_atom) hG hF₀
    rw [← Set.union_sdiff_cancel hXU, W.setWeight_union_of_disjoint G disjoint_sdiff_self_right,
      W.setWeight_union_of_disjoint F₀ disjoint_sdiff_self_right] at hU_eq
    have hFX := W.setWeight_eq_of_forall_adj_eq fun u hu ↦ hF₀U u (hXU hu)
    linarith
  refine ⟨hwt_eq, fun G hG hFG_in ↦ ?_⟩
  have hF_le : F ≤ W.graph := (Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hF).1).1
  have hG_le : G ≤ W.graph := (Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hG).1).1
  have hcnt := (inForestRootCount_arcReplace_eq_of_disjoint (hdisjF.mono_right hXU)
    ((W.disjoint_roots_of_mem_unlabeledForestAtoms hU_unf hG).mono_right hXU)).trans
    (W.inForestRootCount_of_mem_minKInForests hF)
  have htot : W.totalWeight (F.arcReplace G X) = W.totalWeight F := by
    rw [W.totalWeight_eq_setWeight_add_compl (F.arcReplace G X) X,
      W.totalWeight_eq_setWeight_add_compl F X, W.setWeight_arcReplace_of_subset F G (fun _ h ↦ h),
      W.setWeight_arcReplace_compl F G X, hwt_eq G hG]
  exact W.mem_minKInForests_of_le
    (Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hF_le hG_le X, hFG_in, hcnt⟩)
    hF (le_of_eq htot)

/-- Under strict convexity at `k`, any entering subdigraph `G ≤ W.graph` that is an entering forest
with no roots in a connected component `X` of `F.induce U` has outgoing weight on `X` at least
`W.setWeight F X`, and equality gives a minimal `k`-component forest agreeing with `G` on `X`. -/
theorem thm3_part3_variational_component {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {F : Digraph V} (hF : F ∈ W.minKInForests k)
    {U X : Set V} (hU : U ∈ unlabeledAtomsAt W k)
    (hX : ∃ (x : V) (hx : x ∈ U), (F.induce U).IsSink ⟨x, hx⟩ ∧
      X = inducedComponentVerts F U x)
    {G : Digraph V} (hle : G ≤ W.graph) (hG : G.IsInForest)
    (hdisj : Disjoint G.inForestRoots X) :
    W.setWeight F X ≤ W.setWeight G X ∧
      (W.setWeight G X = W.setWeight F X →
        ∃ F' ∈ W.minKInForests k, ∀ u ∈ X, F'.Adj u = G.Adj u) := by
  obtain ⟨H, hH, hHX, hinHX⟩ := thm3_part1_exists_inBoundary_empty hstrict hF hU hX
  have hU_unf := mem_unlabeledAtomsAt_iff_mem_unlabeledForestAtoms.mp hU
  obtain ⟨x, _, _, rfl⟩ := hX
  let C := inducedComponentVerts F U x
  have hinHX' : H.reverse.extBoundary C = ∅ := inNeighborhood_eq_reverse_extBoundary H C ▸ hinHX
  have hdisjH := (W.disjoint_roots_of_mem_unlabeledForestAtoms hU_unf hH).mono_right
    (inducedComponentVerts_subset F U x)
  have hHC : W.setWeight H C = W.setWeight F C := W.setWeight_eq_of_forall_adj_eq hHX
  refine ⟨hHC ▸ setWeight_le_of_inBoundary_eq_empty hH hle hG hinHX' hdisjH hdisj, fun heq ↦ ?_⟩
  have hk := arcReplace_mem_kInForests_of_inBoundary_eq_empty hH hle hG hinHX' hdisjH hdisj
  have htot : W.totalWeight (H.arcReplace G C) = W.totalWeight H := by
    rw [W.totalWeight_eq_setWeight_add_compl (H.arcReplace G C) C,
      W.totalWeight_eq_setWeight_add_compl H C, W.setWeight_arcReplace_of_subset H G (fun _ h ↦ h),
      W.setWeight_arcReplace_compl H G C, hHC, heq]
  exact ⟨H.arcReplace G C, W.mem_minKInForests_of_le hk hH (le_of_eq htot),
    fun _ hu ↦ Digraph.adj_arcReplace_eq_of_mem hu⟩

end Papers.arxiv_2501_19068
