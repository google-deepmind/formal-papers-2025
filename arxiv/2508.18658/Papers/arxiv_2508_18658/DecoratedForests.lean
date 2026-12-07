module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Decorated Planar Rooted Forests and the Free Graded Operated Algebra

This module formalizes decorated planar rooted trees $\mathcal{T}(X, \Omega)$, decorated planar
rooted forests $\mathcal{F}(X, \Omega) = M(\mathcal{T}(X, \Omega))$, their combinatorial invariants
(breadth, depth filtration, depth, vertex weight, and $X$-leaf count), the underlying free
$R$-module and noncommutative graded algebra $\mathcal{H}_{\mathrm{RT}}(X, \Omega) = R\mathcal{F}(X,
\Omega)$ (`MoerdijkBialg R μ X Ω`), the linear grafting operators $B_\omega^+$, and the universal
operated monoid and operated algebra recursion principles in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2508.18658».DecoratedTree`: planar rooted trees with internal vertices decorated by
  `Ω` and leaves decorated by `X ⊕ Ω`, together with `DecoratedTree.ind`, `DecoratedTree.rootDecor`,
  `DecoratedTree.depth`, `DecoratedTree.weight`, `DecoratedTree.numXLeaves`, `IsInternalOmegaTree`,
  `DecoratedTree.toOrderedTree`, `DecoratedTree.equivOrderedTree`, and
  `DecoratedTree.nodeCount_toOrderedTree`.
- `Papers.«arxiv-2508.18658».DecoratedForest`: planar rooted forests with concatenation
  `CancelMonoid` structure, `DecoratedForest.equivFreeMonoid`, `DecoratedForest.ofTree`,
  `leafXForest`, `leafΩForest`, `graftForest`, invariants `DecoratedForest.breadth`,
  `DecoratedForest.depth`, `DecoratedForest.weight`, `DecoratedForest.numXLeaves`, and ascending
  filtration `depthFiltration` (`mem_depthFiltration_iff`, `depthFiltration_mono`,
  `iUnion_depthFiltration`, `mem_depthFiltration_succ_diff_iff`).
- `Papers.«arxiv-2508.18658».evalForestMonoid` and `evalForestMonoid_unique`: universal operated
  monoid evaluator making `DecoratedForest X Ω` the free `Ω`-operated monoid on `X`.
- `Papers.«arxiv-2508.18658».MoerdijkBialg`: free `R`-module and graded algebra $R\mathcal{F}(X,
  \Omega)$ (carrying deformation parameter `μ : R`), with `algEquivMonoidAlgebra`, `basisForest`,
  `jX`, `coeffForest`, `graftOp`, `evalForestAlg` (`evalForestAlg_unique`,
  `MoerdijkBialg.induction_on_operated`), and homogeneous weight grading `weightSubmodule` with
  `DirectSum.Decomposition` and `GradedAlgebra` instances (`weightSubmodule_zero_eq_range`).

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 2.1 (lines 663–791): `DecoratedTree`, `IsInternalOmegaTree`,
    `DecoratedTree.equivOrderedTree`, `DecoratedForest`, `DecoratedForest.equivFreeMonoid`,
    `leafXForest`, `leafΩForest`, `graftForest`, `DecoratedForest.breadth`, `depthFiltration`,
    `DecoratedForest.depth`, `mem_depthFiltration_iff`, `mem_depthFiltration_succ_diff_iff`,
    Example 2.3 depth identities (`depth_one`, `depth_leafXForest`, `depth_leafΩForest`,
    `depth_graftForest_graftForest_one`, `depth_leafXForest_mul_graftForest_mul_leafXForest`,
    `depth_graftForest_graftForest_one_mul_leafXForest`), `DecoratedForest.weight`, `MoerdijkBialg`,
    `graftOp`, `weightSubmodule`, `instDecompositionWeightSubmodule`,
    `instGradedAlgebraWeightSubmodule`, `weightSubmodule_zero_eq_range`.
  - Section 4.1, Lemma 4.2 (lines 1921–1945): `evalForestMonoid`,
    `evalForestMonoid_unique`, `evalForestAlg`, `evalForestAlg_unique`,
    `MoerdijkBialg.induction_on_operated`.
-/

public section

namespace Papers.arxiv_2508_18658

/-! ### 1. Decorated Planar Rooted Trees -/

/-- A decorated planar rooted tree in $\mathcal{T}(X, \Omega)$: internal vertices (and `Ω`-leaves
when `children = []`) carry decorations in `Ω`, while `X`-decorated vertices occur solely as
childless leaves `leafX x`. -/
inductive DecoratedTree (X Ω : Type*) : Type _ where
  /-- Single-vertex leaf $\bullet_x$ decorated by `x : X`. -/
  | leafX (x : X) : DecoratedTree X Ω
  /-- Root vertex decorated by `ω : Ω` with ordered child list `children` (when `children = []`,
  this represents the single-vertex leaf $\bullet_\omega$). -/
  | nodeΩ (ω : Ω) (children : List (DecoratedTree X Ω)) : DecoratedTree X Ω

/-- Predicate on `OrderedTree (X ⊕ Ω)` asserting that every node with nonempty children has label in
`Ω` (`Sum.inr _`), recursively across all descendants. -/
def IsInternalOmegaTree {X Ω : Type*} : OrderedTree (X ⊕ Ω) → Prop
  | .node (.inl _) cs => cs = []
  | .node (.inr _) cs => ∀ c ∈ cs, IsInternalOmegaTree c

/-- Unfolding characterization of `IsInternalOmegaTree` on `OrderedTree.node l cs`. -/
theorem isInternalOmegaTree_node_iff {X Ω : Type*} (l : X ⊕ Ω)
    (cs : List (OrderedTree (X ⊕ Ω))) :
    IsInternalOmegaTree (.node l cs) ↔
      (cs ≠ [] → ∃ ω : Ω, l = .inr ω) ∧ ∀ c ∈ cs, IsInternalOmegaTree c := by
  cases l with
  | inl x => cases cs <;> simp [IsInternalOmegaTree]
  | inr ω => simp [IsInternalOmegaTree]

@[simp, grind =]
theorem isInternalOmegaTree_node_inl {X Ω : Type*} (x : X) (cs : List (OrderedTree (X ⊕ Ω))) :
    IsInternalOmegaTree (.node (.inl x) cs) ↔ cs = [] := by simp [IsInternalOmegaTree]

@[simp, grind =]
theorem isInternalOmegaTree_node_inr {X Ω : Type*} (ω : Ω) (cs : List (OrderedTree (X ⊕ Ω))) :
    IsInternalOmegaTree (.node (.inr ω) cs) ↔ ∀ c ∈ cs, IsInternalOmegaTree c := by
  simp [IsInternalOmegaTree]

namespace DecoratedTree

section Trees

variable {X Ω : Type*}

private theorem indList {P : DecoratedTree X Ω → Prop}
    (hX : ∀ x : X, P (.leafX x))
    (hΩ : ∀ (ω : Ω) (cs : List (DecoratedTree X Ω)), (∀ c ∈ cs, P c) → P (.nodeΩ ω cs)) :
    ∀ (cs : List (DecoratedTree X Ω)) (c : DecoratedTree X Ω), c ∈ cs → P c
  | [], _, hc => nomatch hc
  | .leafX x :: xs, c, hc =>
    (List.mem_cons.mp hc).elim (fun h ↦ h ▸ hX x) (indList hX hΩ xs c)
  | .nodeΩ ω cs :: xs, c, hc =>
    (List.mem_cons.mp hc).elim (fun h ↦ h ▸ hΩ ω cs (indList hX hΩ cs)) (indList hX hΩ xs c)

/-- Strong structural induction principle for `DecoratedTree X Ω`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {P : DecoratedTree X Ω → Prop}
    (leafX : ∀ x : X, P (.leafX x))
    (nodeΩ : ∀ (ω : Ω) (cs : List (DecoratedTree X Ω)), (∀ c ∈ cs, P c) → P (.nodeΩ ω cs)) :
    ∀ T : DecoratedTree X Ω, P T
  | .leafX x => leafX x
  | .nodeΩ ω cs => nodeΩ ω cs (indList leafX nodeΩ cs)

/-- Decoration at the root of a decorated planar rooted tree, valued in `X ⊕ Ω`. -/
@[expose] def rootDecor : DecoratedTree X Ω → X ⊕ Ω
  | .leafX x => .inl x
  | .nodeΩ ω _ => .inr ω

/-- Definitional unfolding of `DecoratedTree.rootDecor`. -/
theorem rootDecor_def (T : DecoratedTree X Ω) :
    T.rootDecor = match T with | .leafX x => .inl x | .nodeΩ ω _ => .inr ω := rfl

@[simp, grind =] theorem rootDecor_leafX (x : X) :
    (leafX x : DecoratedTree X Ω).rootDecor = .inl x := rfl
@[simp, grind =] theorem rootDecor_nodeΩ (ω : Ω) (cs : List (DecoratedTree X Ω)) :
    (nodeΩ ω cs).rootDecor = .inr ω := rfl

mutual
  /-- Depth of a decorated planar rooted tree (`0` on `X`-leaves, `1 + max` child depth on `Ω`). -/
  @[expose] def depth : DecoratedTree X Ω → ℕ
    | .leafX _ => 0
    | .nodeΩ _ cs => depthList cs + 1

  /-- Maximum depth across a list of child decorated trees. -/
  @[expose] def depthList : List (DecoratedTree X Ω) → ℕ
    | [] => 0
    | c :: cs => max c.depth (depthList cs)
end

private theorem depthList_eq_foldr (cs : List (DecoratedTree X Ω)) :
    depthList cs = (cs.map depth).foldr max 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [depthList, List.map_cons, List.foldr_cons, ih]

@[simp, grind =] theorem depth_leafX (x : X) : (leafX x : DecoratedTree X Ω).depth = 0 := rfl
@[simp, grind =] theorem depth_nodeΩ (ω : Ω) (cs : List (DecoratedTree X Ω)) :
    (nodeΩ ω cs).depth = (cs.map depth).foldr max 0 + 1 := by rw [depth, depthList_eq_foldr]

/-- A decorated tree has depth `0` if and only if it is an `X`-decorated leaf. -/
theorem depth_eq_zero_iff {T : DecoratedTree X Ω} : T.depth = 0 ↔ ∃ x : X, T = .leafX x := by
  cases T <;> simp

mutual
  /-- Vertex weight $|V(T)|$ of a decorated planar rooted tree, counting all vertices. -/
  @[expose] def weight : DecoratedTree X Ω → ℕ
    | .leafX _ => 1
    | .nodeΩ _ cs => weightList cs + 1

  /-- Total vertex weight summed across a list of child decorated trees. -/
  @[expose] def weightList : List (DecoratedTree X Ω) → ℕ
    | [] => 0
    | c :: cs => c.weight + weightList cs
end

private theorem weightList_eq_sum (cs : List (DecoratedTree X Ω)) :
    weightList cs = (cs.map weight).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [weightList, List.map_cons, List.sum_cons, ih]

@[simp, grind =] theorem weight_leafX (x : X) : (leafX x : DecoratedTree X Ω).weight = 1 := rfl
@[simp, grind =] theorem weight_nodeΩ (ω : Ω) (cs : List (DecoratedTree X Ω)) :
    (nodeΩ ω cs).weight = (cs.map weight).sum + 1 := by rw [weight, weightList_eq_sum]

/-- Every decorated planar rooted tree has strictly positive vertex weight. -/
theorem weight_pos (T : DecoratedTree X Ω) : 0 < T.weight := by cases T <;> simp

mutual
  /-- Number $d_X(T) = |V_X(T)|$ of `X`-decorated leaves in a decorated planar rooted tree. -/
  @[expose] def numXLeaves : DecoratedTree X Ω → ℕ
    | .leafX _ => 1
    | .nodeΩ _ cs => numXLeavesList cs

  /-- Total number of `X`-decorated leaves summed across a list of child decorated trees. -/
  @[expose] def numXLeavesList : List (DecoratedTree X Ω) → ℕ
    | [] => 0
    | c :: cs => c.numXLeaves + numXLeavesList cs
end

private theorem numXLeavesList_eq_sum (cs : List (DecoratedTree X Ω)) :
    numXLeavesList cs = (cs.map numXLeaves).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [numXLeavesList, List.map_cons, List.sum_cons, ih]

@[simp, grind =] theorem numXLeaves_leafX (x : X) :
    (leafX x : DecoratedTree X Ω).numXLeaves = 1 := rfl
@[simp, grind =] theorem numXLeaves_nodeΩ (ω : Ω) (cs : List (DecoratedTree X Ω)) :
    (nodeΩ ω cs).numXLeaves = (cs.map numXLeaves).sum := by rw [numXLeaves, numXLeavesList_eq_sum]

/-- The number of `X`-leaves in any decorated tree is at most its total vertex weight. -/
theorem numXLeaves_le_weight (T : DecoratedTree X Ω) : T.numXLeaves ≤ T.weight := by
  induction T with
  | leafX _ => exact le_rfl
  | nodeΩ _ cs ih =>
    rw [numXLeaves_nodeΩ, weight_nodeΩ]
    refine Nat.le_trans ?_ (Nat.le_succ _)
    induction cs with
    | nil => exact le_rfl
    | cons c cs ihcs =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (ih c List.mem_cons_self)
        (ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd))

mutual
  /-- Canonical embedding of `DecoratedTree X Ω` into `OrderedTree (X ⊕ Ω)`. -/
  @[expose] def toOrderedTree : DecoratedTree X Ω → OrderedTree (X ⊕ Ω)
    | .leafX x => OrderedTree.node (.inl x) []
    | .nodeΩ ω cs => OrderedTree.node (.inr ω) (toOrderedTreeList cs)

  /-- Elementwise embedding of a list of decorated trees into `OrderedTree (X ⊕ Ω)`. -/
  @[expose] def toOrderedTreeList : List (DecoratedTree X Ω) → List (OrderedTree (X ⊕ Ω))
    | [] => []
    | c :: cs => c.toOrderedTree :: toOrderedTreeList cs
end

private theorem toOrderedTreeList_eq_map (cs : List (DecoratedTree X Ω)) :
    toOrderedTreeList cs = cs.map toOrderedTree := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [toOrderedTreeList, List.map_cons, ih]

@[simp, grind =] theorem toOrderedTree_leafX (x : X) :
    (leafX x : DecoratedTree X Ω).toOrderedTree = OrderedTree.node (.inl x) [] := rfl
@[simp, grind =] theorem toOrderedTree_nodeΩ (ω : Ω) (cs : List (DecoratedTree X Ω)) :
    (nodeΩ ω cs).toOrderedTree = OrderedTree.node (.inr ω) (cs.map toOrderedTree) := by
  rw [toOrderedTree, toOrderedTreeList_eq_map]

/-- Every image `T.toOrderedTree` satisfies `IsInternalOmegaTree`. -/
theorem isInternalOmegaTree_toOrderedTree (T : DecoratedTree X Ω) :
    IsInternalOmegaTree T.toOrderedTree := by
  induction T with
  | leafX _ => simp
  | nodeΩ ω cs ih =>
    rw [toOrderedTree_nodeΩ, isInternalOmegaTree_node_inr]
    intro d hd
    rcases List.mem_map.mp hd with ⟨c, hc, rfl⟩
    exact ih c hc

mutual
  /-- Reconstruction of a `DecoratedTree X Ω` from an `IsInternalOmegaTree` ordered tree. -/
  def ofOrderedTree : (t : OrderedTree (X ⊕ Ω)) → IsInternalOmegaTree t → DecoratedTree X Ω
    | .node (.inl x) [], _ => .leafX x
    | .node (.inl x) (c :: cs), h =>
      False.elim (List.cons_ne_nil c cs ((isInternalOmegaTree_node_inl x (c :: cs)).mp h))
    | .node (.inr ω) cs, h =>
      .nodeΩ ω (ofOrderedTreeList cs ((isInternalOmegaTree_node_inr ω cs).mp h))

  /-- Elementwise reconstruction of decorated trees from child ordered trees. -/
  def ofOrderedTreeList :
      (cs : List (OrderedTree (X ⊕ Ω))) →
        (∀ c ∈ cs, IsInternalOmegaTree c) → List (DecoratedTree X Ω)
    | [], _ => []
    | c :: cs, h =>
      ofOrderedTree c (h c List.mem_cons_self) ::
        ofOrderedTreeList cs (fun d hd ↦ h d (List.mem_cons_of_mem c hd))
end

private theorem ofOrderedTree_toOrderedTree (T : DecoratedTree X Ω) :
    ofOrderedTree T.toOrderedTree T.isInternalOmegaTree_toOrderedTree = T := by
  induction T with
  | leafX _ => rfl
  | nodeΩ ω cs ih =>
    have hrec : ∀ (ys : List (DecoratedTree X Ω))
        (h : ∀ c ∈ ys.map toOrderedTree, IsInternalOmegaTree c),
        (∀ y ∈ ys, ∀ hy, ofOrderedTree y.toOrderedTree hy = y) →
        ofOrderedTreeList (ys.map toOrderedTree) h = ys := by
      intro ys
      induction ys with
      | nil => intro _ _; rfl
      | cons y ys ihys =>
        intro h ih'
        simp only [List.map_cons, ofOrderedTreeList]
        rw [ih' y List.mem_cons_self, ihys _ (fun d hd ↦ ih' d (List.mem_cons_of_mem y hd))]
    change nodeΩ ω (ofOrderedTreeList (toOrderedTreeList cs) _) = nodeΩ ω cs
    generalize_proofs hcs
    revert hcs
    rw [toOrderedTreeList_eq_map]
    exact fun hcs ↦ congrArg (nodeΩ ω) (hrec cs hcs fun y hy _ ↦ ih y hy)

private theorem toOrderedTree_ofOrderedTree (t : OrderedTree (X ⊕ Ω))
    (ht : IsInternalOmegaTree t) : (ofOrderedTree t ht).toOrderedTree = t := by
  induction t with
  | node l cs ih =>
    cases l with
    | inl x =>
      cases cs with
      | nil => rfl
      | cons c cs =>
        exact False.elim (List.cons_ne_nil c cs ((isInternalOmegaTree_node_inl x _).mp ht))
    | inr ω =>
      rw [ofOrderedTree, toOrderedTree_nodeΩ]
      congr 1
      generalize_proofs hcs
      clear ht
      induction cs with
      | nil => rfl
      | cons c cs ihcs =>
        simp only [ofOrderedTreeList, List.map_cons]
        rw [ih c List.mem_cons_self, ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))
          (fun d hd ↦ hcs d (List.mem_cons_of_mem c hd))]

/-- Equivalence between `DecoratedTree X Ω` and the subtype of `IsInternalOmegaTree` ordered
trees. -/
@[expose] def equivOrderedTree :
    DecoratedTree X Ω ≃ { t : OrderedTree (X ⊕ Ω) // IsInternalOmegaTree t } where
  toFun T := ⟨T.toOrderedTree, T.isInternalOmegaTree_toOrderedTree⟩
  invFun t := ofOrderedTree t.1 t.2
  left_inv T := by exact ofOrderedTree_toOrderedTree T
  right_inv t := by exact Subtype.ext (toOrderedTree_ofOrderedTree t.1 t.2)

@[simp, grind =] theorem coe_equivOrderedTree (T : DecoratedTree X Ω) :
    (equivOrderedTree T : OrderedTree (X ⊕ Ω)) = T.toOrderedTree := rfl
@[simp, grind =] theorem toOrderedTree_equivOrderedTree_symm
    (t : { t : OrderedTree (X ⊕ Ω) // IsInternalOmegaTree t }) :
    (equivOrderedTree.symm t).toOrderedTree = t.1 :=
  congrArg Subtype.val (equivOrderedTree.apply_symm_apply t)

/-- The canonical embedding `DecoratedTree.toOrderedTree` is injective. -/
theorem toOrderedTree_injective : Function.Injective (toOrderedTree (X := X) (Ω := Ω)) :=
  fun _ _ h ↦ equivOrderedTree.injective (Subtype.ext h)

/-- Decidable equality on `DecoratedTree X Ω` transferred along `toOrderedTree_injective`. -/
instance instDecidableEq [DecidableEq X] [DecidableEq Ω] : DecidableEq (DecoratedTree X Ω) :=
  toOrderedTree_injective.decidableEq

/-- The vertex count of `T.toOrderedTree` coincides with `T.weight`. -/
@[simp, grind =]
theorem nodeCount_toOrderedTree (T : DecoratedTree X Ω) :
    T.toOrderedTree.nodeCount = T.weight := by
  induction T with
  | leafX _ => rfl
  | nodeΩ ω cs ih =>
    rw [toOrderedTree_nodeΩ, OrderedTree.nodeCount_node, weight_nodeΩ, Nat.add_comm 1]
    congr 1
    induction cs with
    | nil => rfl
    | cons c cs ihcs =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih c List.mem_cons_self, ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))]

end Trees

end DecoratedTree

export DecoratedTree (nodeCount_toOrderedTree)

/-! ### 2. Decorated Planar Rooted Forests, Invariants, and Depth Filtration -/

/-- A decorated planar rooted forest in $\mathcal{F}(X, \Omega) = M(\mathcal{T}(X, \Omega))$,
represented as a finite left-to-right list of decorated planar rooted trees. -/
@[ext]
structure DecoratedForest (X Ω : Type*) : Type _ where
  /-- Underlying ordered list of component decorated trees. -/
  toList : List (DecoratedTree X Ω)

namespace DecoratedForest

variable {X Ω : Type*}

/-- Decidable equality on `DecoratedForest X Ω` whenever `X` and `Ω` have decidable equality. -/
instance instDecidableEq [DecidableEq X] [DecidableEq Ω] : DecidableEq (DecoratedForest X Ω) :=
  fun F₁ F₂ ↦ decidable_of_iff (F₁.toList = F₂.toList) DecoratedForest.ext_iff.symm

/-- Cancellative concatenation monoid structure on `DecoratedForest X Ω`. -/
instance instCancelMonoid : CancelMonoid (DecoratedForest X Ω) where
  one := ⟨[]⟩
  mul F₁ F₂ := ⟨F₁.toList ++ F₂.toList⟩
  one_mul _ := by ext1; exact List.nil_append _
  mul_one _ := by ext1; exact List.append_nil _
  mul_assoc _ _ _ := by ext1; exact List.append_assoc _ _ _
  mul_left_cancel _ _ _ h := by ext1; exact List.append_cancel_left (congrArg toList h)
  mul_right_cancel _ _ _ h := by ext1; exact List.append_cancel_right (congrArg toList h)

/-- Canonical inhabited instance for `DecoratedForest X Ω` given by the empty forest `1`. -/
instance instInhabited : Inhabited (DecoratedForest X Ω) := ⟨1⟩

@[simp, grind =] theorem toList_one : (1 : DecoratedForest X Ω).toList = [] := rfl
@[simp, grind =] theorem toList_mul (F₁ F₂ : DecoratedForest X Ω) :
    (F₁ * F₂).toList = F₁.toList ++ F₂.toList := rfl

/-- Multiplicative isomorphism identifying `DecoratedForest X Ω` with
`FreeMonoid (DecoratedTree X Ω)`. -/
@[expose] def equivFreeMonoid : DecoratedForest X Ω ≃* FreeMonoid (DecoratedTree X Ω) where
  toFun F := FreeMonoid.ofList F.toList
  invFun x := ⟨x.toList⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem equivFreeMonoid_apply (F : DecoratedForest X Ω) :
    equivFreeMonoid F = FreeMonoid.ofList F.toList := rfl
@[simp, grind =] theorem equivFreeMonoid_symm_apply (x : FreeMonoid (DecoratedTree X Ω)) :
    equivFreeMonoid.symm x = (⟨x.toList⟩ : DecoratedForest X Ω) := rfl

/-- Single-tree forest `[T]` associated to a decorated planar rooted tree `T`. -/
@[expose] def ofTree (T : DecoratedTree X Ω) : DecoratedForest X Ω := ⟨[T]⟩

/-- Definitional unfolding of `DecoratedForest.ofTree`. -/
theorem ofTree_def (T : DecoratedTree X Ω) : ofTree T = ⟨[T]⟩ := rfl

@[simp, grind =] theorem toList_ofTree (T : DecoratedTree X Ω) : (ofTree T).toList = [T] := rfl

/-- Decomposes a nonempty tree list `T :: ts` into `ofTree T * ⟨ts⟩`. -/
theorem mk_cons (T : DecoratedTree X Ω) (ts : List (DecoratedTree X Ω)) :
    (⟨T :: ts⟩ : DecoratedForest X Ω) = ofTree T * ⟨ts⟩ := rfl

/-- Embedding a single decorated tree into `DecoratedForest X Ω` is injective. -/
theorem ofTree_injective : Function.Injective (ofTree (X := X) (Ω := Ω)) :=
  fun _ _ h ↦ by simpa using congrArg toList h

@[simp] theorem ofTree_inj {T₁ T₂ : DecoratedTree X Ω} : ofTree T₁ = ofTree T₂ ↔ T₁ = T₂ :=
  ofTree_injective.eq_iff

@[simp] theorem ofTree_ne_one (T : DecoratedTree X Ω) : ofTree T ≠ 1 :=
  fun h ↦ List.cons_ne_nil T [] (congrArg toList h)

/-- A product of two decorated forests equals `1` if and only if both factors equal `1`. -/
@[simp] theorem mul_eq_one_iff {F₁ F₂ : DecoratedForest X Ω} : F₁ * F₂ = 1 ↔ F₁ = 1 ∧ F₂ = 1 := by
  simp [DecoratedForest.ext_iff]

end DecoratedForest

/-- Single-vertex `X`-leaf forest $\bullet_x \in \mathcal{F}(X, \Omega)$. -/
@[expose] def leafXForest {X Ω : Type*} (x : X) : DecoratedForest X Ω := .ofTree (.leafX x)

/-- Definitional unfolding of `leafXForest`. -/
theorem leafXForest_def {X Ω : Type*} (x : X) :
    leafXForest (Ω := Ω) x = .ofTree (.leafX x) := rfl

/-- Single-vertex `Ω`-leaf forest $\bullet_\omega = B_\omega^+(1) \in \mathcal{F}(X, \Omega)$. -/
@[expose] def leafΩForest {X Ω : Type*} (ω : Ω) : DecoratedForest X Ω := .ofTree (.nodeΩ ω [])

/-- Definitional unfolding of `leafΩForest`. -/
theorem leafΩForest_def {X Ω : Type*} (ω : Ω) :
    leafΩForest (X := X) ω = .ofTree (.nodeΩ ω []) := rfl

/-- Combinatorial grafting operation $B_\omega^+(F)$ attaching all trees of `F` under a new root
decorated by `ω : Ω`. -/
@[expose] def graftForest {X Ω : Type*} (ω : Ω) (F : DecoratedForest X Ω) :
    DecoratedForest X Ω :=
  .ofTree (.nodeΩ ω F.toList)

/-- Definitional unfolding of `graftForest`. -/
theorem graftForest_def {X Ω : Type*} (ω : Ω) (F : DecoratedForest X Ω) :
    graftForest ω F = .ofTree (.nodeΩ ω F.toList) := rfl

/-- Grafting the empty forest `1` at `ω` produces `leafΩForest ω`. -/
theorem graftForest_one {X Ω : Type*} (ω : Ω) :
    graftForest ω (1 : DecoratedForest X Ω) = leafΩForest ω := rfl

/-- The `X`-leaf embedding `leafXForest` into `DecoratedForest X Ω` is injective. -/
theorem leafXForest_injective {X Ω : Type*} :
    Function.Injective (leafXForest (X := X) (Ω := Ω)) := by
  intro x₁ x₂ h
  cases DecoratedForest.ofTree_injective h
  rfl

@[simp] theorem leafXForest_inj {X Ω : Type*} {x₁ x₂ : X} :
    leafXForest (Ω := Ω) x₁ = leafXForest x₂ ↔ x₁ = x₂ :=
  leafXForest_injective.eq_iff

/-- For each decoration `ω : Ω`, the grafting map `graftForest ω` is injective. -/
theorem graftForest_injective {X Ω : Type*} (ω : Ω) :
    Function.Injective (graftForest (X := X) ω) := by
  intro F₁ F₂ h
  injection DecoratedForest.ofTree_injective h with _ hlist
  exact DecoratedForest.ext hlist

@[simp] theorem graftForest_inj {X Ω : Type*} {ω₁ ω₂ : Ω} {F₁ F₂ : DecoratedForest X Ω} :
    graftForest ω₁ F₁ = graftForest ω₂ F₂ ↔ ω₁ = ω₂ ∧ F₁ = F₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hω, hF⟩ ↦ hω ▸ hF ▸ rfl⟩
  injection DecoratedForest.ofTree_injective h with hω hlist
  exact ⟨hω, DecoratedForest.ext hlist⟩

@[simp] theorem graftForest_ne_one {X Ω : Type*} (ω : Ω) (F : DecoratedForest X Ω) :
    graftForest ω F ≠ 1 := DecoratedForest.ofTree_ne_one _
@[simp] theorem leafXForest_ne_one {X Ω : Type*} (x : X) : leafXForest (Ω := Ω) x ≠ 1 :=
  DecoratedForest.ofTree_ne_one _
@[simp] theorem leafΩForest_ne_one {X Ω : Type*} (ω : Ω) : leafΩForest (X := X) ω ≠ 1 :=
  DecoratedForest.ofTree_ne_one _

namespace DecoratedForest

section ForestInvariants

variable {X Ω : Type*}

/-- Induction principle on `DecoratedForest X Ω` generated by `1`, `leafXForest`, `graftForest`,
and forest concatenation `*`. -/
@[elab_as_elim]
theorem operated_induction {P : DecoratedForest X Ω → Prop}
    (one : P 1) (leafX : ∀ x : X, P (leafXForest x))
    (graft : ∀ (ω : Ω) (F : DecoratedForest X Ω), P F → P (graftForest ω F))
    (mul : ∀ F₁ F₂ : DecoratedForest X Ω, P F₁ → P F₂ → P (F₁ * F₂)) :
    ∀ F : DecoratedForest X Ω, P F := by
  have hList : ∀ ts : List (DecoratedTree X Ω), (∀ T ∈ ts, P (.ofTree T)) → P ⟨ts⟩ := by
    intro ts
    induction ts with
    | nil => exact fun _ ↦ one
    | cons T ts ih =>
      exact fun h ↦ mk_cons T ts ▸ mul (.ofTree T) ⟨ts⟩ (h T List.mem_cons_self)
        (ih fun S hS ↦ h S (List.mem_cons_of_mem T hS))
  have hTree : ∀ T : DecoratedTree X Ω, P (.ofTree T) := by
    intro T
    induction T with
    | leafX x => exact leafX x
    | nodeΩ ω cs ih => exact graft ω ⟨cs⟩ (hList cs ih)
  exact fun ⟨ts⟩ ↦ hList ts fun T _ ↦ hTree T

/-- Breadth $\mathrm{bre}(F)$ of a decorated forest `F`, equal to the number of component trees. -/
@[expose] def breadth (F : DecoratedForest X Ω) : ℕ := F.toList.length

/-- Definitional unfolding of `DecoratedForest.breadth`. -/
theorem breadth_def (F : DecoratedForest X Ω) : F.breadth = F.toList.length := rfl

@[simp, grind =] theorem breadth_one : (1 : DecoratedForest X Ω).breadth = 0 := rfl
@[simp, grind =] theorem breadth_mul (F₁ F₂ : DecoratedForest X Ω) :
    (F₁ * F₂).breadth = F₁.breadth + F₂.breadth := List.length_append
@[simp, grind =] theorem breadth_ofTree (T : DecoratedTree X Ω) : (ofTree T).breadth = 1 := rfl
@[simp, grind =] theorem breadth_leafXForest (x : X) :
    (leafXForest (Ω := Ω) x).breadth = 1 := rfl
@[simp, grind =] theorem breadth_leafΩForest (ω : Ω) :
    (leafΩForest (X := X) ω).breadth = 1 := rfl
@[simp, grind =] theorem breadth_graftForest (ω : Ω) (F : DecoratedForest X Ω) :
    (graftForest ω F).breadth = 1 := rfl
@[simp] theorem breadth_eq_zero_iff {F : DecoratedForest X Ω} : F.breadth = 0 ↔ F = 1 := by
  simp [breadth, DecoratedForest.ext_iff]

/-- Depth $\mathrm{dep}(F)$ of a decorated forest `F`. -/
@[expose] def depth (F : DecoratedForest X Ω) : ℕ :=
  (F.toList.map DecoratedTree.depth).foldr max 0

/-- Definitional unfolding of `DecoratedForest.depth`. -/
theorem depth_def (F : DecoratedForest X Ω) :
    F.depth = (F.toList.map DecoratedTree.depth).foldr max 0 := rfl

private theorem foldr_max_append (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr max 0 = max (l₁.foldr max 0) (l₂.foldr max 0) := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih => rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih, Nat.max_assoc]

@[simp, grind =] theorem depth_one : (1 : DecoratedForest X Ω).depth = 0 := rfl
@[simp, grind =] theorem depth_mul (F₁ F₂ : DecoratedForest X Ω) :
    (F₁ * F₂).depth = max F₁.depth F₂.depth := by
  rw [depth_def, toList_mul, List.map_append, foldr_max_append, ← depth_def, ← depth_def]
@[simp, grind =] theorem depth_ofTree (T : DecoratedTree X Ω) : (ofTree T).depth = T.depth := by
  simp [depth]
@[simp, grind =] theorem depth_leafXForest (x : X) : (leafXForest (Ω := Ω) x).depth = 0 := by
  simp [leafXForest]
@[simp, grind =] theorem depth_leafΩForest (ω : Ω) : (leafΩForest (X := X) ω).depth = 1 := by
  simp [leafΩForest]
@[simp, grind =] theorem depth_graftForest (ω : Ω) (F : DecoratedForest X Ω) :
    (graftForest ω F).depth = F.depth + 1 := by simp [graftForest, depth]

/-- Total vertex weight $|V(F)|$ of a decorated forest `F`. -/
@[expose] def weight (F : DecoratedForest X Ω) : ℕ := (F.toList.map DecoratedTree.weight).sum

/-- Definitional unfolding of `DecoratedForest.weight`. -/
theorem weight_def (F : DecoratedForest X Ω) :
    F.weight = (F.toList.map DecoratedTree.weight).sum := rfl

@[simp, grind =] theorem weight_one : (1 : DecoratedForest X Ω).weight = 0 := rfl
@[simp, grind =] theorem weight_mul (F₁ F₂ : DecoratedForest X Ω) :
    (F₁ * F₂).weight = F₁.weight + F₂.weight := by simp [weight]
@[simp, grind =] theorem weight_ofTree (T : DecoratedTree X Ω) : (ofTree T).weight = T.weight := by
  simp [weight]
@[simp, grind =] theorem weight_leafXForest (x : X) : (leafXForest (Ω := Ω) x).weight = 1 := by
  simp [leafXForest]
@[simp, grind =] theorem weight_leafΩForest (ω : Ω) : (leafΩForest (X := X) ω).weight = 1 := by
  simp [leafΩForest]
@[simp, grind =] theorem weight_graftForest (ω : Ω) (F : DecoratedForest X Ω) :
    (graftForest ω F).weight = F.weight + 1 := by simp [graftForest, weight]

/-- A decorated forest has vertex weight `0` if and only if it is the empty forest `1`. -/
@[simp]
theorem weight_eq_zero_iff {F : DecoratedForest X Ω} : F.weight = 0 ↔ F = 1 := by
  rcases F with ⟨ts⟩
  cases ts with
  | nil => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | cons T ts =>
    have hT := T.weight_pos
    simp only [weight, List.map_cons, List.sum_cons, DecoratedForest.ext_iff, toList_one,
      reduceCtorEq, iff_false]
    omega

/-- Total number $d_X(F) = |V_X(F)|$ of `X`-decorated leaves across all trees of `F`. -/
@[expose] def numXLeaves (F : DecoratedForest X Ω) : ℕ :=
  (F.toList.map DecoratedTree.numXLeaves).sum

/-- Definitional unfolding of `DecoratedForest.numXLeaves`. -/
theorem numXLeaves_def (F : DecoratedForest X Ω) :
    F.numXLeaves = (F.toList.map DecoratedTree.numXLeaves).sum := rfl

@[simp, grind =] theorem numXLeaves_one : (1 : DecoratedForest X Ω).numXLeaves = 0 := rfl
@[simp, grind =] theorem numXLeaves_mul (F₁ F₂ : DecoratedForest X Ω) :
    (F₁ * F₂).numXLeaves = F₁.numXLeaves + F₂.numXLeaves := by simp [numXLeaves]
@[simp, grind =] theorem numXLeaves_ofTree (T : DecoratedTree X Ω) :
    (ofTree T).numXLeaves = T.numXLeaves := by simp [numXLeaves]
@[simp, grind =] theorem numXLeaves_leafXForest (x : X) :
    (leafXForest (Ω := Ω) x).numXLeaves = 1 := by simp [leafXForest]
@[simp, grind =] theorem numXLeaves_leafΩForest (ω : Ω) :
    (leafΩForest (X := X) ω).numXLeaves = 0 := by simp [leafΩForest]
@[simp, grind =] theorem numXLeaves_graftForest (ω : Ω) (F : DecoratedForest X Ω) :
    (graftForest ω F).numXLeaves = F.numXLeaves := by simp [graftForest, numXLeaves]

/-- The number of `X`-leaves in any decorated forest is bounded above by its vertex weight. -/
theorem numXLeaves_le_weight (F : DecoratedForest X Ω) : F.numXLeaves ≤ F.weight := by
  rw [numXLeaves_def, weight_def]
  induction F.toList with
  | nil => exact le_rfl
  | cons T ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add T.numXLeaves_le_weight ih

end ForestInvariants

end DecoratedForest

export DecoratedForest
  (ofTree_injective mul_eq_one_iff weight_eq_zero_iff depth_one depth_leafXForest depth_leafΩForest)

/-- Ascending depth filtration $\mathcal{F}_n$ on `DecoratedForest X Ω`. -/
@[expose] def depthFiltration (X Ω : Type*) : ℕ → Submonoid (DecoratedForest X Ω)
  | 0 => Submonoid.closure (Set.range (leafXForest (Ω := Ω)))
  | n + 1 =>
    Submonoid.closure
      (Set.range (leafXForest (Ω := Ω)) ∪
        ⋃ ω : Ω, graftForest ω '' (depthFiltration X Ω n : Set (DecoratedForest X Ω)))

@[simp] theorem depthFiltration_zero (X Ω : Type*) :
    depthFiltration X Ω 0 = Submonoid.closure (Set.range (leafXForest (Ω := Ω))) := rfl

/-- Recursive unfolding of `depthFiltration X Ω (n + 1)`. -/
theorem depthFiltration_succ (X Ω : Type*) (n : ℕ) :
    depthFiltration X Ω (n + 1) =
      Submonoid.closure
        (Set.range (leafXForest (Ω := Ω)) ∪
          ⋃ ω : Ω, graftForest ω '' (depthFiltration X Ω n : Set (DecoratedForest X Ω))) := rfl

/-- A decorated forest `F` belongs to `depthFiltration X Ω n` if and only if `F.depth ≤ n`. -/
theorem mem_depthFiltration_iff {X Ω : Type*} {F : DecoratedForest X Ω} {n : ℕ} :
    F ∈ depthFiltration X Ω n ↔ F.depth ≤ n := by
  induction n generalizing F with
  | zero =>
    constructor
    · intro hF
      refine Submonoid.closure_induction ?_ (by simp)
        (fun F₁ F₂ _ _ h₁ h₂ ↦ by simp only [DecoratedForest.depth_mul, Nat.max_le]; exact ⟨h₁, h₂⟩)
        hF
      rintro _ ⟨x, rfl⟩; simp
    · rcases F with ⟨ts⟩
      induction ts with
      | nil => exact fun _ ↦ Submonoid.one_mem _
      | cons T ts ih =>
        rw [DecoratedForest.mk_cons, DecoratedForest.depth_mul, DecoratedForest.depth_ofTree,
          Nat.max_le]
        rintro ⟨hT, hts⟩
        obtain ⟨x, rfl⟩ := DecoratedTree.depth_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hT)
        exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨x, rfl⟩) (ih hts)
  | succ n ihn =>
    constructor
    · intro hF
      rw [depthFiltration_succ] at hF
      refine Submonoid.closure_induction ?_ (by simp)
        (fun F₁ F₂ _ _ h₁ h₂ ↦ by simp only [DecoratedForest.depth_mul, Nat.max_le]; exact ⟨h₁, h₂⟩)
        hF
      rintro G (⟨x, rfl⟩ | hG)
      · simp
      · rcases Set.mem_iUnion.mp hG with ⟨ω, G₀, hG₀, rfl⟩
        rw [DecoratedForest.depth_graftForest]
        exact Nat.succ_le_succ (ihn.mp hG₀)
    · rcases F with ⟨ts⟩
      induction ts with
      | nil => exact fun _ ↦ Submonoid.one_mem _
      | cons T ts ihts =>
        rw [DecoratedForest.mk_cons, DecoratedForest.depth_mul, DecoratedForest.depth_ofTree,
          Nat.max_le]
        rintro ⟨hT, hts⟩
        refine Submonoid.mul_mem _ ?_ (ihts hts)
        rw [depthFiltration_succ]
        apply Submonoid.subset_closure
        cases T with
        | leafX x => exact Or.inl ⟨x, rfl⟩
        | nodeΩ ω cs =>
          refine Or.inr (Set.mem_iUnion.mpr ⟨ω, ⟨cs⟩, ihn.mpr ?_, rfl⟩)
          rw [DecoratedTree.depth_nodeΩ] at hT
          exact Nat.le_of_succ_le_succ hT

/-- The ascending depth filtration `depthFiltration X Ω` is monotone. -/
theorem depthFiltration_mono (X Ω : Type*) : Monotone (depthFiltration X Ω) :=
  fun _ _ hmn _ hF ↦ mem_depthFiltration_iff.mpr (le_trans (mem_depthFiltration_iff.mp hF) hmn)

/-- The union of `depthFiltration X Ω n` over all `n : ℕ` exhausts `DecoratedForest X Ω`. -/
theorem iUnion_depthFiltration (X Ω : Type*) :
    (⋃ n : ℕ, (depthFiltration X Ω n : Set (DecoratedForest X Ω))) = Set.univ := by
  ext F
  simp only [Set.mem_iUnion, SetLike.mem_coe, mem_depthFiltration_iff, Set.mem_univ, iff_true]
  exact ⟨F.depth, le_rfl⟩

/-- Membership in `depthFiltration X Ω (n + 1) \ depthFiltration X Ω n` is `F.depth = n + 1`. -/
theorem mem_depthFiltration_succ_diff_iff {X Ω : Type*} {F : DecoratedForest X Ω} {n : ℕ} :
    F ∈ (depthFiltration X Ω (n + 1) : Set (DecoratedForest X Ω)) \
      (depthFiltration X Ω n : Set (DecoratedForest X Ω)) ↔ F.depth = n + 1 := by
  simp only [Set.mem_sdiff, SetLike.mem_coe, mem_depthFiltration_iff]
  omega

/-- Iterated grafting $B_\omega^+(B_\alpha^+(1))$ produces a two-vertex chain of depth `2`. -/
theorem depth_graftForest_graftForest_one {X Ω : Type*} (ω α : Ω) :
    (graftForest ω (graftForest α (1 : DecoratedForest X Ω))).depth = 2 := by simp

/-- Concatenating `X`-leaves around a grafted `X`-leaf $B_\omega^+(\bullet_y)$ has depth `1`. -/
theorem depth_leafXForest_mul_graftForest_mul_leafXForest {X Ω : Type*} (x y : X) (ω : Ω) :
    (leafXForest x * graftForest ω (leafXForest y) * leafXForest y).depth = 1 := by simp

/-- Grafting the product $B_\alpha^+(1)\bullet_x$ under `ω` yields a tree of depth `2`. -/
theorem depth_graftForest_graftForest_one_mul_leafXForest {X Ω : Type*} (ω α : Ω) (x : X) :
    (graftForest ω (graftForest α 1 * leafXForest x)).depth = 2 := by simp

/-! ### 3. Universal Operated Monoid Evaluator on Forests -/

section EvalMonoid

variable {X Ω M : Type*} [Monoid M]

mutual
  /-- Recursive evaluation of a decorated tree in an `Ω`-operated monoid `(M, P)`. -/
  @[expose] def evalTreeMonoid (f : X → M) (P : Ω → M → M) : DecoratedTree X Ω → M
    | .leafX x => f x
    | .nodeΩ ω cs => P ω (evalListMonoid f P cs)

  /-- Multiplicative evaluation of an ordered list of decorated trees in `M`. -/
  @[expose] def evalListMonoid (f : X → M) (P : Ω → M → M) : List (DecoratedTree X Ω) → M
    | [] => 1
    | T :: ts => evalTreeMonoid f P T * evalListMonoid f P ts
end

private theorem evalListMonoid_append (f : X → M) (P : Ω → M → M)
    (l₁ l₂ : List (DecoratedTree X Ω)) :
    evalListMonoid f P (l₁ ++ l₂) = evalListMonoid f P l₁ * evalListMonoid f P l₂ := by
  induction l₁ with
  | nil => simp [evalListMonoid]
  | cons T ts ih => simp [evalListMonoid, ih, mul_assoc]

/-- Universal monoid homomorphism `DecoratedForest X Ω →* M` extending `f : X → M` on `X`-leaves
and intertwining `graftForest ω` with `P ω` for every `ω : Ω`. -/
@[expose] def evalForestMonoid (f : X → M) (P : Ω → M → M) : DecoratedForest X Ω →* M where
  toFun F := evalListMonoid f P F.toList
  map_one' := rfl
  map_mul' F₁ F₂ := by exact evalListMonoid_append f P F₁.toList F₂.toList

@[simp, grind =] theorem evalTreeMonoid_leafX (f : X → M) (P : Ω → M → M) (x : X) :
    evalTreeMonoid f P (.leafX x) = f x := rfl
@[simp, grind =] theorem evalTreeMonoid_nodeΩ (f : X → M) (P : Ω → M → M) (ω : Ω)
    (cs : List (DecoratedTree X Ω)) :
    evalTreeMonoid f P (.nodeΩ ω cs) = P ω (evalForestMonoid f P ⟨cs⟩) := rfl
@[simp, grind =] theorem evalForestMonoid_ofTree (f : X → M) (P : Ω → M → M)
    (T : DecoratedTree X Ω) : evalForestMonoid f P (.ofTree T) = evalTreeMonoid f P T := mul_one _
@[simp, grind =] theorem evalForestMonoid_leafXForest (f : X → M) (P : Ω → M → M) (x : X) :
    evalForestMonoid f P (leafXForest x) = f x := mul_one _
@[simp, grind =] theorem evalForestMonoid_graftForest (f : X → M) (P : Ω → M → M) (ω : Ω)
    (F : DecoratedForest X Ω) :
    evalForestMonoid f P (graftForest ω F) = P ω (evalForestMonoid f P F) := mul_one _
@[simp, grind =] theorem evalForestMonoid_leafΩForest (f : X → M) (P : Ω → M → M) (ω : Ω) :
    evalForestMonoid f P (leafΩForest ω) = P ω 1 := mul_one _

/-- Uniqueness of the universal operated monoid evaluator `evalForestMonoid f P`. -/
theorem evalForestMonoid_unique {f : X → M} {P : Ω → M → M} (φ : DecoratedForest X Ω →* M)
    (hf : ∀ x : X, φ (leafXForest x) = f x)
    (hP : ∀ (ω : Ω) (F : DecoratedForest X Ω), φ (graftForest ω F) = P ω (φ F)) :
    φ = evalForestMonoid f P := by
  ext F
  induction F using DecoratedForest.operated_induction with
  | one => simp
  | leafX x => simp [hf]
  | graft ω F ih => simp [hP, ih]
  | mul F₁ F₂ ih₁ ih₂ => simp [ih₁, ih₂]

end EvalMonoid

/-! ### 4. Free Graded Operated Algebra `MoerdijkBialg` -/

/-- Underlying free `R`-module and concatenation algebra $\mathcal{H}_{\mathrm{RT}}(X, \Omega) =
R\mathcal{F}(X, \Omega)$ of decorated planar rooted forests, indexed by deformation parameter
`μ : R`. -/
@[ext]
structure MoerdijkBialg (R : Type*) (μ : R) (X Ω : Type*) [Semiring R] : Type _ where
  /-- Wrap an element of `MonoidAlgebra R (DecoratedForest X Ω)` in `MoerdijkBialg R μ X Ω`. -/
  ofMonoidAlgebra ::
  /-- Underlying element of `MonoidAlgebra R (DecoratedForest X Ω)`. -/
  toMonoidAlgebra : MonoidAlgebra R (DecoratedForest X Ω)

noncomputable section MoerdijkBialgAlgebra

namespace MoerdijkBialg

section Semiring

variable {R : Type*} {μ : R} {X Ω : Type*} [Semiring R]

@[simp] theorem toMonoidAlgebra_ofMonoidAlgebra (x : MonoidAlgebra R (DecoratedForest X Ω)) :
    (ofMonoidAlgebra x : MoerdijkBialg R μ X Ω).toMonoidAlgebra = x := rfl
@[simp] theorem ofMonoidAlgebra_toMonoidAlgebra (x : MoerdijkBialg R μ X Ω) :
    ofMonoidAlgebra x.toMonoidAlgebra = x := rfl

/-- Canonical equivalence with `MonoidAlgebra R (DecoratedForest X Ω)`. -/
@[expose] def equivMonoidAlgebra :
    MoerdijkBialg R μ X Ω ≃ MonoidAlgebra R (DecoratedForest X Ω) where
  toFun := toMonoidAlgebra
  invFun := ofMonoidAlgebra
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `MoerdijkBialg R μ X Ω` transferred from `MonoidAlgebra`. -/
instance instDecidableEq [DecidableEq R] [DecidableEq X] [DecidableEq Ω] :
    DecidableEq (MoerdijkBialg R μ X Ω) := equivMonoidAlgebra.decidableEq

/-- Nontriviality of `MoerdijkBialg R μ X Ω` whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (MoerdijkBialg R μ X Ω) :=
  equivMonoidAlgebra.nontrivial

/-- Additive commutative monoid structure on `MoerdijkBialg R μ X Ω`. -/
instance instAddCommMonoid : AddCommMonoid (MoerdijkBialg R μ X Ω) where
  zero := ⟨0⟩
  add x y := ⟨x.toMonoidAlgebra + y.toMonoidAlgebra⟩
  nsmul n x := ⟨n • x.toMonoidAlgebra⟩
  add_assoc _ _ _ := by ext : 1; exact add_assoc _ _ _
  zero_add _ := by ext : 1; exact zero_add _
  add_zero _ := by ext : 1; exact add_zero _
  nsmul_zero _ := by ext : 1; exact zero_smul _ _
  nsmul_succ _ _ := by ext : 1; exact succ_nsmul _ _
  add_comm _ _ := by ext : 1; exact add_comm _ _

/-- Canonical inhabited instance on `MoerdijkBialg R μ X Ω` given by `0`. -/
instance instInhabited : Inhabited (MoerdijkBialg R μ X Ω) := ⟨0⟩

/-- Semiring structure on `MoerdijkBialg R μ X Ω` induced by forest concatenation. -/
instance instSemiring : Semiring (MoerdijkBialg R μ X Ω) where
  __ := instAddCommMonoid
  one := ⟨1⟩
  mul x y := ⟨x.toMonoidAlgebra * y.toMonoidAlgebra⟩
  natCast n := ofMonoidAlgebra n
  npow n x := ⟨x.toMonoidAlgebra ^ n⟩
  zero_mul _ := by ext : 1; exact zero_mul _
  mul_zero _ := by ext : 1; exact mul_zero _
  left_distrib _ _ _ := by ext : 1; exact left_distrib _ _ _
  right_distrib _ _ _ := by ext : 1; exact right_distrib _ _ _
  mul_assoc _ _ _ := by ext : 1; exact mul_assoc _ _ _
  one_mul _ := by ext : 1; exact one_mul _
  mul_one _ := by ext : 1; exact mul_one _
  natCast_zero := by ext : 1; exact Nat.cast_zero
  natCast_succ _ := by ext : 1; exact Nat.cast_succ _
  npow_zero _ := by ext : 1; exact pow_zero _
  npow_succ _ _ := by ext : 1; exact pow_succ _ _

/-- Scalar action on `MoerdijkBialg R μ X Ω` induced from `SMulZeroClass S R`. -/
instance instSMulZeroClass {S : Type*} [SMulZeroClass S R] :
    SMulZeroClass S (MoerdijkBialg R μ X Ω) where
  smul s x := ⟨s • x.toMonoidAlgebra⟩
  smul_zero _ := by ext : 1; exact smul_zero _

/-- Distributive scalar action on `MoerdijkBialg R μ X Ω`. -/
instance instDistribSMul {S : Type*} [DistribSMul S R] :
    DistribSMul S (MoerdijkBialg R μ X Ω) where
  __ := instSMulZeroClass
  smul_add _ _ _ := by ext : 1; exact smul_add _ _ _

/-- Multiplicative distributive action on `MoerdijkBialg R μ X Ω`. -/
instance instDistribMulAction {S : Type*} [Monoid S] [DistribMulAction S R] :
    DistribMulAction S (MoerdijkBialg R μ X Ω) where
  __ := instDistribSMul
  one_smul _ := by ext : 1; exact one_smul _ _
  mul_smul _ _ _ := by ext : 1; exact mul_smul _ _ _

/-- Left `S`-module structure on `MoerdijkBialg R μ X Ω` for any `[Module S R]`. -/
instance instModule {S : Type*} [Semiring S] [Module S R] :
    Module S (MoerdijkBialg R μ X Ω) where
  __ := instDistribMulAction
  add_smul _ _ _ := by ext : 1; exact add_smul _ _ _
  zero_smul _ := by ext : 1; exact zero_smul _ _

/-- Scalar tower compatibility on `MoerdijkBialg R μ X Ω` inherited from `R`. -/
instance instIsScalarTower {S T : Type*} [SMulZeroClass S R] [SMulZeroClass T R]
    [SMul S T] [IsScalarTower S T R] : IsScalarTower S T (MoerdijkBialg R μ X Ω) where
  smul_assoc _ _ _ := by ext : 1; exact smul_assoc _ _ _

/-- Commuting scalar actions on `MoerdijkBialg R μ X Ω` inherited from `R`. -/
instance instSMulCommClass {S T : Type*} [SMulZeroClass S R] [SMulZeroClass T R]
    [SMulCommClass S T R] : SMulCommClass S T (MoerdijkBialg R μ X Ω) where
  smul_comm _ _ _ := by ext : 1; exact smul_comm _ _ _

/-- Symmetric left-right scalar compatibility on `MoerdijkBialg R μ X Ω`. -/
instance instIsCentralScalar {S : Type*} [SMulZeroClass S R] [SMulZeroClass Sᵐᵒᵖ R]
    [IsCentralScalar S R] : IsCentralScalar S (MoerdijkBialg R μ X Ω) where
  op_smul_eq_smul _ _ := by ext : 1; exact op_smul_eq_smul _ _

/-- Associativity `(r • x) * y = r • (x * y)` of left `R`-scaling with forest multiplication. -/
instance instIsScalarTowerSelf :
    IsScalarTower R (MoerdijkBialg R μ X Ω) (MoerdijkBialg R μ X Ω) where
  smul_assoc _ _ _ := by ext : 1; exact smul_mul_assoc _ _ _

/-- Commutativity `r • (x * y) = x * (r • y)` when scalars commute in `R`. -/
instance instSMulCommClassSelf [SMulCommClass R R R] :
    SMulCommClass R (MoerdijkBialg R μ X Ω) (MoerdijkBialg R μ X Ω) where
  smul_comm _ _ _ := by ext : 1; exact (mul_smul_comm _ _ _).symm

/-- Symmetric scalar-multiplication commutativity `SMulCommClass A R A`. -/
instance instSMulCommClassSymmSelf [SMulCommClass R R R] :
    SMulCommClass (MoerdijkBialg R μ X Ω) R (MoerdijkBialg R μ X Ω) :=
  SMulCommClass.symm _ _ _

@[simp, grind =] theorem toMonoidAlgebra_zero : (0 : MoerdijkBialg R μ X Ω).toMonoidAlgebra = 0 :=
  rfl
@[simp, grind =] theorem toMonoidAlgebra_one : (1 : MoerdijkBialg R μ X Ω).toMonoidAlgebra = 1 :=
  rfl
@[simp, grind =] theorem toMonoidAlgebra_add (x y : MoerdijkBialg R μ X Ω) :
    (x + y).toMonoidAlgebra = x.toMonoidAlgebra + y.toMonoidAlgebra := rfl
@[simp, grind =] theorem toMonoidAlgebra_mul (x y : MoerdijkBialg R μ X Ω) :
    (x * y).toMonoidAlgebra = x.toMonoidAlgebra * y.toMonoidAlgebra := rfl
@[simp, grind =] theorem toMonoidAlgebra_smul {S : Type*} [SMulZeroClass S R] (s : S)
    (x : MoerdijkBialg R μ X Ω) : (s • x).toMonoidAlgebra = s • x.toMonoidAlgebra := rfl

/-- Ring isomorphism with `MonoidAlgebra R (DecoratedForest X Ω)`. -/
@[expose] def ringEquivMonoidAlgebra :
    MoerdijkBialg R μ X Ω ≃+* MonoidAlgebra R (DecoratedForest X Ω) where
  __ := equivMonoidAlgebra
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- `R`-linear isomorphism with `MonoidAlgebra R (DecoratedForest X Ω)`. -/
@[expose] def linearEquivMonoidAlgebra :
    MoerdijkBialg R μ X Ω ≃ₗ[R] MonoidAlgebra R (DecoratedForest X Ω) where
  __ := equivMonoidAlgebra
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Semiring

section Ring

variable {R : Type*} {μ : R} {X Ω : Type*} [Ring R]

/-- Additive commutative group structure on `MoerdijkBialg R μ X Ω` over a ring `R`. -/
instance instAddCommGroup : AddCommGroup (MoerdijkBialg R μ X Ω) where
  __ := instAddCommMonoid
  neg x := ⟨-x.toMonoidAlgebra⟩
  sub x y := ⟨x.toMonoidAlgebra - y.toMonoidAlgebra⟩
  zsmul z x := ⟨z • x.toMonoidAlgebra⟩
  sub_eq_add_neg _ _ := by ext : 1; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext : 1; exact zero_smul _ _
  zsmul_succ' _ _ := by ext : 1; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext : 1; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext : 1; exact neg_add_cancel _

/-- Ring structure on `MoerdijkBialg R μ X Ω` over a ring `R`. -/
instance instRing : Ring (MoerdijkBialg R μ X Ω) where
  __ := instSemiring
  __ := instAddCommGroup
  intCast z := ofMonoidAlgebra z
  intCast_ofNat _ := by ext : 1; exact Int.cast_natCast _
  intCast_negSucc _ := by ext : 1; exact Ring.intCast_negSucc _

@[simp, grind =] theorem toMonoidAlgebra_neg (x : MoerdijkBialg R μ X Ω) :
    (-x).toMonoidAlgebra = -x.toMonoidAlgebra := rfl
@[simp, grind =] theorem toMonoidAlgebra_sub (x y : MoerdijkBialg R μ X Ω) :
    (x - y).toMonoidAlgebra = x.toMonoidAlgebra - y.toMonoidAlgebra := rfl

end Ring

section CommSemiring

variable {R : Type*} {μ : R} {X Ω : Type*} [CommSemiring R]

/-- `R`-algebra structure on `MoerdijkBialg R μ X Ω` over a commutative semiring `R`. -/
instance instAlgebra : Algebra R (MoerdijkBialg R μ X Ω) where
  algebraMap := ringEquivMonoidAlgebra.symm.toRingHom.comp
    (algebraMap R (MonoidAlgebra R (DecoratedForest X Ω)))
  commutes' r x := by ext : 1; exact Algebra.commutes r x.toMonoidAlgebra
  smul_def' r x := by ext : 1; exact Algebra.smul_def r x.toMonoidAlgebra

@[simp, grind =] theorem toMonoidAlgebra_algebraMap (r : R) :
    (algebraMap R (MoerdijkBialg R μ X Ω) r).toMonoidAlgebra =
      algebraMap R (MonoidAlgebra R (DecoratedForest X Ω)) r := rfl

/-- Canonical `R`-algebra isomorphism with `MonoidAlgebra R (DecoratedForest X Ω)`. -/
@[expose] def algEquivMonoidAlgebra :
    MoerdijkBialg R μ X Ω ≃ₐ[R] MonoidAlgebra R (DecoratedForest X Ω) where
  __ := ringEquivMonoidAlgebra
  commutes' _ := rfl

@[simp, grind =] theorem algEquivMonoidAlgebra_apply (x : MoerdijkBialg R μ X Ω) :
    algEquivMonoidAlgebra x = x.toMonoidAlgebra := rfl
@[simp, grind =] theorem algEquivMonoidAlgebra_symm_apply
    (x : MonoidAlgebra R (DecoratedForest X Ω)) :
    (algEquivMonoidAlgebra : MoerdijkBialg R μ X Ω ≃ₐ[R] _).symm x = ofMonoidAlgebra x := rfl

end CommSemiring

end MoerdijkBialg

export MoerdijkBialg (algEquivMonoidAlgebra)

/-! ### 5. Forest Basis, Coordinate Functionals, and Linear Grafting Operators -/

section BasisAndGraft

variable {X Ω : Type*}

/-- Standard basis element $F \in R\mathcal{F}(X, \Omega)$ associated to a decorated forest `F`. -/
@[expose] def basisForest (R : Type*) (μ : R) [Semiring R] (F : DecoratedForest X Ω) :
    MoerdijkBialg R μ X Ω := ⟨MonoidAlgebra.single F 1⟩

/-- Definitional unfolding of `basisForest`. -/
theorem basisForest_def (R : Type*) (μ : R) [Semiring R] (F : DecoratedForest X Ω) :
    basisForest R μ F = ⟨MonoidAlgebra.single F 1⟩ := rfl

@[simp, grind =] theorem toMonoidAlgebra_basisForest (R : Type*) (μ : R) [Semiring R]
    (F : DecoratedForest X Ω) :
    (basisForest R μ F).toMonoidAlgebra = MonoidAlgebra.single F 1 := rfl
@[simp, grind =] theorem basisForest_one (R : Type*) (μ : R) [Semiring R] :
    basisForest R μ (1 : DecoratedForest X Ω) = 1 := rfl
@[simp, grind =] theorem basisForest_mul (R : Type*) (μ : R) [Semiring R]
    (F₁ F₂ : DecoratedForest X Ω) :
    basisForest R μ (F₁ * F₂) = basisForest R μ F₁ * basisForest R μ F₂ := by ext : 1; simp

/-- Over any nontrivial semiring `R`, the basis map `basisForest R μ` is injective. -/
theorem basisForest_injective (R : Type*) (μ : R) [Semiring R] [Nontrivial R] :
    Function.Injective (basisForest R μ (X := X) (Ω := Ω)) :=
  fun _ _ h ↦
    MonoidAlgebra.single_left_injective one_ne_zero (congrArg MoerdijkBialg.toMonoidAlgebra h)

@[simp] theorem basisForest_inj (R : Type*) (μ : R) [Semiring R] [Nontrivial R]
    {F₁ F₂ : DecoratedForest X Ω} :
    basisForest R μ F₁ = basisForest R μ F₂ ↔ F₁ = F₂ := (basisForest_injective R μ).eq_iff

/-- Natural generator embedding $j_X(x) = \bullet_x \in \mathcal{H}_{\mathrm{RT}}(X, \Omega)$. -/
@[expose] def jX (R : Type*) (μ : R) [Semiring R] (x : X) : MoerdijkBialg R μ X Ω :=
  basisForest R μ (leafXForest x)

/-- Definitional unfolding of `jX`. -/
theorem jX_def (R : Type*) (μ : R) [Semiring R] (x : X) :
    (jX R μ x : MoerdijkBialg R μ X Ω) = basisForest R μ (leafXForest x) := rfl

/-- Over any nontrivial semiring `R`, the generator embedding `jX R μ` is injective. -/
theorem jX_injective (R : Type*) (μ : R) [Semiring R] [Nontrivial R] :
    Function.Injective (jX R μ (X := X) (Ω := Ω)) :=
  (basisForest_injective R μ).comp leafXForest_injective

/-- `R`-linear coordinate functional extracting the coefficient of `F` in `MoerdijkBialg`. -/
@[expose] def coeffForest (R : Type*) (μ : R) [Semiring R] (F : DecoratedForest X Ω) :
    MoerdijkBialg R μ X Ω →ₗ[R] R where
  toFun x := x.toMonoidAlgebra.coeff F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `coeffForest`. -/
theorem coeffForest_apply (R : Type*) (μ : R) [Semiring R] (F : DecoratedForest X Ω)
    (x : MoerdijkBialg R μ X Ω) : coeffForest R μ F x = x.toMonoidAlgebra.coeff F := rfl

@[simp, grind =] theorem coeffForest_basisForest_self (R : Type*) (μ : R) [Semiring R]
    (F : DecoratedForest X Ω) : coeffForest R μ F (basisForest R μ F) = 1 :=
  Finsupp.single_eq_same
@[simp] theorem coeffForest_basisForest_of_ne (R : Type*) (μ : R) [Semiring R]
    {F G : DecoratedForest X Ω} (h : F ≠ G) : coeffForest R μ F (basisForest R μ G) = 0 :=
  Finsupp.single_eq_of_ne h
@[simp] theorem coeffForest_basisForest_of_ne' (R : Type*) (μ : R) [Semiring R]
    {F G : DecoratedForest X Ω} (h : G ≠ F) : coeffForest R μ F (basisForest R μ G) = 0 :=
  Finsupp.single_eq_of_ne' h

/-- Linear grafting operator $B_\omega^+$ sending each basis forest `F` to `graftForest ω F`. -/
@[expose] def graftOp (R : Type*) (μ : R) [Semiring R] (ω : Ω) :
    MoerdijkBialg R μ X Ω →ₗ[R] MoerdijkBialg R μ X Ω where
  toFun x := ⟨MonoidAlgebra.mapDomain (graftForest ω) x.toMonoidAlgebra⟩
  map_add' _ _ := by ext : 1; exact MonoidAlgebra.mapDomain_add _ _ _
  map_smul' _ _ := by ext : 1; exact MonoidAlgebra.mapDomain_smul _ _ _

@[simp, grind =] theorem graftOp_basisForest (R : Type*) (μ : R) [Semiring R] (ω : Ω)
    (F : DecoratedForest X Ω) :
    graftOp R μ ω (basisForest R μ F) = basisForest R μ (graftForest ω F) := by
  ext : 1; exact MonoidAlgebra.mapDomain_single

@[simp, grind =] theorem graftOp_one (R : Type*) (μ : R) [Semiring R] (ω : Ω) :
    graftOp R μ ω (1 : MoerdijkBialg R μ X Ω) = basisForest R μ (leafΩForest ω) := by
  rw [← basisForest_one, graftOp_basisForest, graftForest_one]

/-- The linear grafting operator `graftOp R μ ω` is injective for every `ω : Ω`. -/
theorem graftOp_injective (R : Type*) (μ : R) [Semiring R] (ω : Ω) :
    Function.Injective (graftOp R μ (X := X) ω) :=
  fun _ _ h ↦ MoerdijkBialg.ext <|
    MonoidAlgebra.mapDomain_injective (graftForest_injective ω)
      (congrArg MoerdijkBialg.toMonoidAlgebra h)

end BasisAndGraft

namespace MoerdijkBialg

section ExtAndInduction

variable {R : Type*} {μ : R} {X Ω : Type*}

/-- Canonical `R`-module basis of `MoerdijkBialg R μ X Ω` indexed by `DecoratedForest X Ω`. -/
@[expose] def basis (R : Type*) (μ : R) (X Ω : Type*) [Semiring R] :
    Module.Basis (DecoratedForest X Ω) R (MoerdijkBialg R μ X Ω) where
  repr := (linearEquivMonoidAlgebra (R := R) (μ := μ) (X := X) (Ω := Ω)).trans
    (MonoidAlgebra.coeffLinearEquiv R)

@[simp, grind =] theorem basis_apply [Semiring R] (F : DecoratedForest X Ω) :
    MoerdijkBialg.basis R μ X Ω F = basisForest R μ F := rfl
@[simp, grind =] theorem basis_repr_apply [Semiring R] (x : MoerdijkBialg R μ X Ω)
    (F : DecoratedForest X Ω) :
    (MoerdijkBialg.basis R μ X Ω).repr x F = coeffForest R μ F x := rfl

/-- Coordinate extensionality on `MoerdijkBialg R μ X Ω` via `coeffForest`. -/
theorem ext_coeffForest [Semiring R] {x y : MoerdijkBialg R μ X Ω}
    (h : ∀ F : DecoratedForest X Ω, coeffForest R μ F x = coeffForest R μ F y) : x = y := by
  ext : 1; ext F; exact h F

/-- Linear induction principle on `MoerdijkBialg R μ X Ω` from forest basis elements. -/
@[elab_as_elim]
theorem induction_on [Semiring R] {P : MoerdijkBialg R μ X Ω → Prop}
    (x : MoerdijkBialg R μ X Ω)
    (basis : ∀ F : DecoratedForest X Ω, P (basisForest R μ F))
    (add : ∀ a b : MoerdijkBialg R μ X Ω, P a → P b → P (a + b))
    (smul : ∀ (r : R) (a : MoerdijkBialg R μ X Ω), P a → P (r • a)) : P x :=
  MonoidAlgebra.induction_on x.toMonoidAlgebra (fun F ↦ basis F)
    (fun a b ha hb ↦ add ⟨a⟩ ⟨b⟩ ha hb) (fun r a ha ↦ smul r ⟨a⟩ ha)

/-- Two `R`-linear maps out of `MoerdijkBialg R μ X Ω` agree iff they agree on `basisForest`. -/
theorem linearMap_ext [Semiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    {φ₁ φ₂ : MoerdijkBialg R μ X Ω →ₗ[R] M}
    (h : ∀ F : DecoratedForest X Ω, φ₁ (basisForest R μ F) = φ₂ (basisForest R μ F)) :
    φ₁ = φ₂ := by
  ext x
  induction x using MoerdijkBialg.induction_on with
  | basis F => exact h F
  | add a b iha ihb => simp [iha, ihb]
  | smul r a ih => simp [ih]

/-- Two `R`-algebra homomorphisms out of `MoerdijkBialg R μ X Ω` agree iff they agree on every
single-tree basis element `basisForest R μ (.ofTree T)`. -/
theorem algHom_ext [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    {φ₁ φ₂ : MoerdijkBialg R μ X Ω →ₐ[R] A}
    (h : ∀ T : DecoratedTree X Ω,
      φ₁ (basisForest R μ (.ofTree T)) = φ₂ (basisForest R μ (.ofTree T))) :
    φ₁ = φ₂ := by
  refine AlgHom.toLinearMap_injective (linearMap_ext fun ⟨ts⟩ ↦ ?_)
  change φ₁ (basisForest R μ ⟨ts⟩) = φ₂ (basisForest R μ ⟨ts⟩)
  induction ts with
  | nil => change φ₁ (basisForest R μ 1) = φ₂ (basisForest R μ 1); simp
  | cons T ts ih => rw [DecoratedForest.mk_cons, basisForest_mul, map_mul, map_mul, h T, ih]

/-- Two `R`-algebra homomorphisms out of `MoerdijkBialg R μ X Ω` agree iff they agree on every
forest basis element `basisForest R μ F`. -/
theorem algHom_ext_basisForest [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    {φ₁ φ₂ : MoerdijkBialg R μ X Ω →ₐ[R] A}
    (h : ∀ F : DecoratedForest X Ω, φ₁ (basisForest R μ F) = φ₂ (basisForest R μ F)) :
    φ₁ = φ₂ := algHom_ext fun T ↦ h (.ofTree T)

/-- Operated-algebra generation principle: any `R`-subalgebra of `MoerdijkBialg R μ X Ω`
containing `jX R μ x` for all `x : X` and closed under `graftOp R μ ω` for all `ω : Ω` equals
`⊤`. -/
theorem induction_on_operated [CommSemiring R]
    (S : Subalgebra R (MoerdijkBialg R μ X Ω))
    (hjX : ∀ x : X, jX R μ x ∈ S)
    (hgraft : ∀ (ω : Ω) (a : MoerdijkBialg R μ X Ω), a ∈ S → graftOp R μ ω a ∈ S) :
    S = ⊤ := by
  have hbasis : ∀ F : DecoratedForest X Ω, basisForest R μ F ∈ S := fun F ↦ by
    induction F using DecoratedForest.operated_induction with
    | one => rw [basisForest_one]; exact S.one_mem
    | leafX x => exact hjX x
    | graft ω F ih => rw [← graftOp_basisForest]; exact hgraft ω _ ih
    | mul F₁ F₂ ih₁ ih₂ => rw [basisForest_mul]; exact S.mul_mem ih₁ ih₂
  have hall : ∀ a : MoerdijkBialg R μ X Ω, a ∈ S := fun a ↦ by
    induction a using MoerdijkBialg.induction_on with
    | basis F => exact hbasis F
    | add x y hx hy => exact S.add_mem hx hy
    | smul r x hx => exact S.smul_mem hx r
  exact eq_top_iff.mpr fun a _ ↦ hall a

end ExtAndInduction

end MoerdijkBialg

/-! ### 6. Universal Operated Algebra Evaluator -/

section EvalAlg

variable {X Ω A : Type*}

/-- Universal `R`-algebra homomorphism `MoerdijkBialg R μ X Ω →ₐ[R] A` into an `Ω`-operated
unital `R`-algebra `(A, P)`. -/
@[expose] def evalForestAlg (R : Type*) (μ : R) [CommSemiring R] [Semiring A] [Algebra R A]
    (f : X → A) (P : Ω → A →ₗ[R] A) : MoerdijkBialg R μ X Ω →ₐ[R] A :=
  (MonoidAlgebra.lift R A (DecoratedForest X Ω)
    (evalForestMonoid f (fun ω a ↦ P ω a))).comp algEquivMonoidAlgebra.toAlgHom

@[simp, grind =] theorem evalForestAlg_basisForest (R : Type*) (μ : R) [CommSemiring R]
    [Semiring A] [Algebra R A] (f : X → A) (P : Ω → A →ₗ[R] A) (F : DecoratedForest X Ω) :
    evalForestAlg R μ f P (basisForest R μ F) = evalForestMonoid f (fun ω a ↦ P ω a) F := by
  simp [evalForestAlg, basisForest]

@[simp, grind =] theorem evalForestAlg_jX (R : Type*) (μ : R) [CommSemiring R] [Semiring A]
    [Algebra R A] (f : X → A) (P : Ω → A →ₗ[R] A) (x : X) :
    evalForestAlg R μ f P (jX R μ x) = f x := by
  rw [jX_def, evalForestAlg_basisForest, evalForestMonoid_leafXForest]

@[simp, grind =] theorem evalForestAlg_graftOp (R : Type*) (μ : R) [CommSemiring R] [Semiring A]
    [Algebra R A] (f : X → A) (P : Ω → A →ₗ[R] A) (ω : Ω) (x : MoerdijkBialg R μ X Ω) :
    evalForestAlg R μ f P (graftOp R μ ω x) = P ω (evalForestAlg R μ f P x) := by
  have hlin : (evalForestAlg R μ f P).toLinearMap ∘ₗ graftOp R μ (X := X) ω =
      P ω ∘ₗ (evalForestAlg R μ f P).toLinearMap :=
    MoerdijkBialg.linearMap_ext fun F ↦ by simp
  exact DFunLike.congr_fun hlin x

/-- Uniqueness of the universal operated algebra evaluator `evalForestAlg R μ f P`. -/
theorem evalForestAlg_unique {R : Type*} {μ : R} [CommSemiring R] [Semiring A] [Algebra R A]
    {f : X → A} {P : Ω → A →ₗ[R] A} (φ : MoerdijkBialg R μ X Ω →ₐ[R] A)
    (hf : ∀ x : X, φ (jX R μ x) = f x)
    (hP : ∀ (ω : Ω) (a : MoerdijkBialg R μ X Ω), φ (graftOp R μ ω a) = P ω (φ a)) :
    φ = evalForestAlg R μ f P := by
  refine AlgHom.equalizer_eq_top.mp
    (MoerdijkBialg.induction_on_operated _ (fun x ↦ ?_) (fun ω a ha ↦ ?_))
  · change φ (jX R μ x) = evalForestAlg R μ f P (jX R μ x)
    rw [hf, evalForestAlg_jX]
  · change φ (graftOp R μ ω a) = evalForestAlg R μ f P (graftOp R μ ω a)
    have ha' : φ a = evalForestAlg R μ f P a := ha
    rw [hP, ha', evalForestAlg_graftOp]

end EvalAlg

/-! ### 7. Homogeneous Vertex-Weight Grading -/

section WeightGrading

/-- Homogeneous submodule $\mathcal{H}_{\mathrm{RT}}(X, \Omega)_n$ of elements supported on
decorated planar rooted forests of vertex weight `n`. -/
@[expose] def weightSubmodule (R : Type*) (μ : R) (X Ω : Type*) [Semiring R] (n : ℕ) :
    Submodule R (MoerdijkBialg R μ X Ω) where
  carrier := { x | ∀ F ∈ x.toMonoidAlgebra.coeff.support, F.weight = n }
  zero_mem' _ hF := nomatch hF
  add_mem' hx hy F hF := by
    classical exact (Finset.mem_union.mp (Finsupp.support_add hF)).elim (hx F) (hy F)
  smul_mem' _ _ hx F hF := hx F (Finsupp.support_smul hF)

/-- Membership in `weightSubmodule R μ X Ω n` in terms of `toMonoidAlgebra.coeff.support`. -/
theorem mem_weightSubmodule_iff {R : Type*} {μ : R} {X Ω : Type*} [Semiring R]
    {n : ℕ} {x : MoerdijkBialg R μ X Ω} :
    x ∈ weightSubmodule R μ X Ω n ↔ ∀ F ∈ x.toMonoidAlgebra.coeff.support, F.weight = n :=
  Iff.rfl

/-- Membership in `weightSubmodule R μ X Ω n` characterized via `coeffForest`. -/
theorem mem_weightSubmodule_iff_coeffForest {R : Type*} {μ : R} {X Ω : Type*} [Semiring R]
    {n : ℕ} {x : MoerdijkBialg R μ X Ω} :
    x ∈ weightSubmodule R μ X Ω n ↔
      ∀ F : DecoratedForest X Ω, coeffForest R μ F x ≠ 0 → F.weight = n := by
  simp [mem_weightSubmodule_iff, coeffForest_apply]

/-- Every basis forest `basisForest R μ F` lies in `weightSubmodule R μ X Ω F.weight`. -/
theorem basisForest_mem_weightSubmodule (R : Type*) (μ : R) [Semiring R] {X Ω : Type*}
    (F : DecoratedForest X Ω) : basisForest R μ F ∈ weightSubmodule R μ X Ω F.weight := by
  intro G hG
  rw [toMonoidAlgebra_basisForest, MonoidAlgebra.coeff_single] at hG
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hG)]

/-- `weightSubmodule R μ X Ω n` coincides with the `R`-linear span of all forest basis elements
of vertex weight `n`. -/
theorem weightSubmodule_eq_span (R : Type*) (μ : R) (X Ω : Type*) [Semiring R] (n : ℕ) :
    weightSubmodule R μ X Ω n =
      Submodule.span R { basisForest R μ F | (F : DecoratedForest X Ω) (_ : F.weight = n) } := by
  let e := (MoerdijkBialg.linearEquivMonoidAlgebra (R := R) (μ := μ) (X := X) (Ω := Ω)).symm
  have hset : { basisForest R μ F | (F : DecoratedForest X Ω) (_ : F.weight = n) } =
      e.toLinearMap '' ((fun F : DecoratedForest X Ω ↦ MonoidAlgebra.single F (1 : R)) ''
        { F : DecoratedForest X Ω | F.weight = n }) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨F, hF, hx⟩ ↦ ⟨F, hF, hx⟩, fun ⟨F, hF, hx⟩ ↦ ⟨F, hF, hx⟩⟩
  rw [hset, ← Submodule.map_span, ← MonoidAlgebra.supported_eq_span_single]
  ext x
  simp only [mem_weightSubmodule_iff, Submodule.mem_map, MonoidAlgebra.mem_supported,
    Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]
  exact ⟨fun hx ↦ ⟨x.toMonoidAlgebra, hx, rfl⟩,
    fun ⟨y, hy, hxy⟩ ↦ (congrArg MoerdijkBialg.toMonoidAlgebra hxy) ▸ hy⟩

/-- Linear grafting `graftOp R μ ω` shifts homogeneous weight degree by `+ 1`. -/
theorem graftOp_mem_weightSubmodule {R : Type*} {μ : R} {X Ω : Type*} [Semiring R]
    (ω : Ω) {n : ℕ} {x : MoerdijkBialg R μ X Ω} (hx : x ∈ weightSubmodule R μ X Ω n) :
    graftOp R μ ω x ∈ weightSubmodule R μ X Ω (n + 1) := by
  rw [weightSubmodule_eq_span] at hx
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
  rintro _ ⟨F, rfl, rfl⟩
  rw [graftOp_basisForest, ← DecoratedForest.weight_graftForest ω F]
  exact basisForest_mem_weightSubmodule R μ (graftForest ω F)

/-- Multiplicative grading compatibility of `weightSubmodule R μ X Ω`. -/
instance instSetLikeGradedMonoidWeightSubmodule (R : Type*) (μ : R) (X Ω : Type*)
    [Semiring R] : SetLike.GradedMonoid (weightSubmodule R μ X Ω) where
  one_mem F hF := by
    obtain rfl : F = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hF)
    exact DecoratedForest.weight_one
  mul_mem _ _ x y hx hy F hF := by
    classical
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Finset.mem_mul.mp
      (MonoidAlgebra.support_coeff_mul_subset x.toMonoidAlgebra y.toMonoidAlgebra hF)
    rw [DecoratedForest.weight_mul, hx F₁ hF₁, hy F₂ hF₂]

/-- Homogeneous weight-`n` projection of `x : MoerdijkBialg R μ X Ω` constructed directly via
`Finsupp.filter (fun F ↦ F.weight = n)`. -/
def weightFilterComponent (R : Type*) (μ : R) [Semiring R] {X Ω : Type*} (n : ℕ)
    (x : MoerdijkBialg R μ X Ω) : weightSubmodule R μ X Ω n :=
  ⟨⟨MonoidAlgebra.ofCoeff
      (x.toMonoidAlgebra.coeff.filter (fun F : DecoratedForest X Ω ↦ F.weight = n))⟩,
    fun _ hF ↦ (Finset.mem_filter.mp hF).2⟩

private theorem weightFilterComponent_eq_zero_of_notMem {R : Type*} {μ : R} {X Ω : Type*}
    [Semiring R] {n : ℕ} {x : MoerdijkBialg R μ X Ω}
    (hn : n ∉ x.toMonoidAlgebra.coeff.support.image DecoratedForest.weight) :
    weightFilterComponent R μ n x = 0 := by
  refine Subtype.ext (MoerdijkBialg.ext_coeffForest fun F ↦ ?_)
  change (x.toMonoidAlgebra.coeff.filter (fun G : DecoratedForest X Ω ↦ G.weight = n)) F = 0
  rw [Finsupp.filter_apply]
  split_ifs with hF
  · by_contra hne
    exact hn (Finset.mem_image.mpr ⟨F, Finsupp.mem_support_iff.mpr hne, hF⟩)
  · rfl

/-- Internal direct-sum decomposition of `MoerdijkBialg R μ X Ω` into `weightSubmodule R μ X Ω n`
constructed via `Finsupp.filter (fun F ↦ F.weight = n)`. -/
instance instDecompositionWeightSubmodule (R : Type*) (μ : R) (X Ω : Type*) [Semiring R] :
    DirectSum.Decomposition (weightSubmodule R μ X Ω) where
  decompose' x :=
    ∑ n ∈ x.toMonoidAlgebra.coeff.support.image DecoratedForest.weight,
      DirectSum.of (fun i ↦ ↥(weightSubmodule R μ X Ω i)) n (weightFilterComponent R μ n x)
  left_inv x := by
    rw [map_sum]
    refine MoerdijkBialg.ext_coeffForest fun F ↦ ?_
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of, weightFilterComponent, coeffForest_apply,
      Finsupp.filter_apply]
    by_cases hF : F ∈ x.toMonoidAlgebra.coeff.support
    · have hmem : F.weight ∈ x.toMonoidAlgebra.coeff.support.image DecoratedForest.weight :=
        Finset.mem_image_of_mem _ hF
      rw [Finset.sum_eq_single F.weight
        (fun n _ hn ↦ ite_eq_right hn.symm) (fun hnot ↦ absurd hmem hnot)]
      exact ite_eq_left rfl
    · simp [Finsupp.notMem_support_iff.mp hF]
  right_inv d := by
    classical
    refine DFinsupp.ext fun m ↦ ?_
    let x : MoerdijkBialg R μ X Ω := DirectSum.coeAddMonoidHom (weightSubmodule R μ X Ω) d
    have hcomp :
        (∑ n ∈ x.toMonoidAlgebra.coeff.support.image DecoratedForest.weight,
          DirectSum.of (fun i ↦ ↥(weightSubmodule R μ X Ω i)) n
            (weightFilterComponent R μ n x)) m =
          weightFilterComponent R μ m x := by
      rw [DirectSum.sum_apply]
      by_cases hm : m ∈ x.toMonoidAlgebra.coeff.support.image DecoratedForest.weight
      · rw [Finset.sum_eq_single m
          (fun n _ hnm ↦ DirectSum.of_eq_of_ne _ _ _ hnm.symm)
          (fun hnot ↦ absurd hm hnot)]
        exact DirectSum.of_eq_same _ _
      · rw [Finset.sum_eq_zero
            (fun n hn ↦ DirectSum.of_eq_of_ne _ _ _ (by rintro rfl; exact hm hn)),
          weightFilterComponent_eq_zero_of_notMem hm]
    change (∑ n ∈ x.toMonoidAlgebra.coeff.support.image DecoratedForest.weight,
      DirectSum.of (fun i ↦ ↥(weightSubmodule R μ X Ω i)) n
        (weightFilterComponent R μ n x)) m = d m
    rw [hcomp]
    refine Subtype.ext (MoerdijkBialg.ext_coeffForest fun F ↦ ?_)
    have hx : x = ∑ i ∈ d.support, (d i : MoerdijkBialg R μ X Ω) := by
      change DirectSum.coeAddMonoidHom (weightSubmodule R μ X Ω) d = _
      conv_lhs => rw [← DirectSum.sum_support_of d]
      rw [map_sum]
      simp only [DirectSum.coeAddMonoidHom_of]
    have hdi_zero :
        ∀ i : ℕ, F.weight ≠ i → coeffForest R μ F (d i : MoerdijkBialg R μ X Ω) = 0 := by
      intro i hne
      by_contra hcoeff
      exact hne ((d i).2 F (Finsupp.mem_support_iff.mpr hcoeff))
    change (if F.weight = m then coeffForest R μ F x else 0) =
      coeffForest R μ F (d m : MoerdijkBialg R μ X Ω)
    by_cases hFm : F.weight = m
    · rw [ite_eq_left hFm, hx, map_sum]
      by_cases hms : m ∈ d.support
      · exact Finset.sum_eq_single m
          (fun i _ him ↦ hdi_zero i (hFm ▸ him.symm)) (fun hnot ↦ absurd hms hnot)
      · rw [Finset.sum_eq_zero
          (fun i hi ↦ hdi_zero i (fun hFi ↦ hms (hFm ▸ hFi ▸ hi)))]
        have hdm : d m = 0 := DFinsupp.notMem_support_iff.mp hms
        simp [hdm]
    · rw [ite_eq_right hFm, hdi_zero m hFm]

/-- Internally `ℕ`-graded `R`-algebra structure on `MoerdijkBialg R μ X Ω` by vertex weight. -/
instance instGradedAlgebraWeightSubmodule (R : Type*) (μ : R) (X Ω : Type*)
    [CommSemiring R] : GradedAlgebra (weightSubmodule R μ X Ω) := {}

/-- Connectedness in degree zero: `weightSubmodule R μ X Ω 0` coincides with the range of
`Algebra.linearMap R (MoerdijkBialg R μ X Ω)`. -/
theorem weightSubmodule_zero_eq_range (R : Type*) (μ : R) (X Ω : Type*) [CommSemiring R] :
    weightSubmodule R μ X Ω 0 =
      LinearMap.range (Algebra.linearMap R (MoerdijkBialg R μ X Ω)) := by
  ext x
  constructor
  · intro hx
    refine ⟨coeffForest R μ 1 x, MoerdijkBialg.ext_coeffForest fun F ↦ ?_⟩
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul, ← basisForest_one,
      smul_eq_mul]
    by_cases hF : F = 1
    · subst hF
      rw [coeffForest_basisForest_self, mul_one]
    · rw [coeffForest_basisForest_of_ne R μ hF, mul_zero]
      by_contra hne
      exact hF (DecoratedForest.weight_eq_zero_iff.mp
        (hx F (Finsupp.mem_support_iff.mpr (Ne.symm hne))))
  · rintro ⟨r, rfl⟩ F hF
    rw [Algebra.linearMap_apply, MoerdijkBialg.toMonoidAlgebra_algebraMap,
      MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.coeff_single] at hF
    obtain rfl : F = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hF)
    exact DecoratedForest.weight_one

end WeightGrading

end MoerdijkBialgAlgebra

end Papers.arxiv_2508_18658
