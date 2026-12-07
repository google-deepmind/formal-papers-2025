module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Nicolau Almeida, Guram
   Bezhanishvili, Nick Bezhanishvili, "Esakia order-compactifications and locally Esakia
   spaces", arXiv:2512.22042, https://arxiv.org/abs/2512.22042. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.EsakiaCategory
public import Mathlib.Order.Category.BddDistLat
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Priestley Preliminaries and Categorical Priestley Duality

Lattice-theoretic and order-topological preliminaries of Rodrigo Nicolau Almeida, Guram
Bezhanishvili, and Nick Bezhanishvili, *Esakia order-compactifications and locally Esakia spaces*
(`arXiv:2512.22042v1`), formalized in Lean under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.22042».Upset`, `Papers.«arxiv-2512.22042».Upset.orderIsoUpperSetDual`,
  `Papers.«arxiv-2512.22042».Upset.ofClopenUpperSet`: inclusion-ordered upsets $\mathsf{Up}(X)$ as
  a completely distributive Heyting algebra with Kripke implication.
- `Papers.«arxiv-2512.22042».IsNachbinSpace`, `Papers.«arxiv-2512.22042».IsOrderHausdorff`,
  `Papers.«arxiv-2512.22042».orderClosedTopology_iff_isOrderHausdorff`,
  `Papers.«arxiv-2512.22042».IsOrderHausdorff.t2Space`,
  `Papers.«arxiv-2512.22042».PriestleySpace.isOrderHausdorff`: Nachbin spaces and order-Hausdorff
  equivalence.
- `Papers.«arxiv-2512.22042».IsOrderZeroDimensional`,
  `Papers.«arxiv-2512.22042».IsOrderZeroDimensional.of_isEmbedding`,
  `Papers.«arxiv-2512.22042».ClopenUpperSet.ordConnected_sdiff`,
  `Papers.«arxiv-2512.22042».IsOrderZeroDimensional.isTopologicalBasis_isClopen_ordConnected`,
  `Papers.«arxiv-2512.22042».IsOrderZeroDimensional.zeroDimensionalSpace`,
  `Papers.«arxiv-2512.22042».IsPriestleySpace`: order-zero-dimensional spaces, topological
  order-embedding pullback, clopen convex bases, zero-dimensionality, and compact Priestley spaces.
- `Papers.«arxiv-2512.22042».PriestleySpace.isNachbinSpace`,
  `Papers.«arxiv-2512.22042».PriestleySpace.isClosed_upperClosure_of_isClosed`,
  `Papers.«arxiv-2512.22042».PriestleySpace.isClosed_lowerClosure_of_isClosed`,
  `Papers.«arxiv-2512.22042».PriestleySpace.exists_clopenUpperSet_of_disjoint_closed`,
  `Papers.«arxiv-2512.22042».PriestleySpace.instIsOrderZeroDimensional`,
  `Papers.«arxiv-2512.22042».PriestleySpace.exists_finset_clopenUpperSet_sdiff_of_isClopen`:
  separation and clopen-difference basis facts for compact Priestley spaces.
- `Papers.«arxiv-2512.22042».PriestleySpectrum`,
  `Papers.«arxiv-2512.22042».PriestleySpectrum.clopenUpperSetOrderIso`,
  `Papers.«arxiv-2512.22042».PriestleySpectrum.comap`,
  `Papers.«arxiv-2512.22042».evalPriestleySpectrum`,
  `Papers.«arxiv-2512.22042».denseRange_evalPriestleySpectrum`,
  `Papers.«arxiv-2512.22042».evalPriestleyIso`,
  `Papers.«arxiv-2512.22042».ClopenUpperSet.priestleyComapEquiv`,
  `Papers.«arxiv-2512.22042».PriestleyCat`, `Papers.«arxiv-2512.22042».priestleyDuality`:
  Priestley spectrum, dense-range evaluation (reusing `EsakiaIso` (`≃ₑ`) for order-homeomorphisms),
  and categorical Priestley duality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2512.22042v1`):
- Section 2 (lines 160–295): `Upset`, Definition 2.1 (`IsNachbinSpace`, `IsOrderHausdorff`,
  `orderClosedTopology_iff_isOrderHausdorff`), Definition 2.2 & Remark 2.3
  (`IsOrderZeroDimensional`, `ClopenUpperSet.ordConnected_sdiff`,
  `IsOrderZeroDimensional.isTopologicalBasis_isClopen_ordConnected`,
  `IsOrderZeroDimensional.zeroDimensionalSpace`, `IsOrderZeroDimensional.of_isEmbedding`),
  Definition 2.4 & Theorem 2.5 (`IsPriestleySpace`, `PriestleySpectrum`, `evalPriestleyIso`,
  `PriestleyCat`, `priestleyDuality`), Fact 2.6 (`PriestleySpace.instIsOrderZeroDimensional`,
  `PriestleySpace.exists_clopenUpperSet_of_disjoint_closed`,
  `PriestleySpace.exists_finset_clopenUpperSet_sdiff_of_isClopen`).
-/

public section

namespace Papers.arxiv_2512_22042

open CategoryTheory OrderDual Set TopologicalSpace Topology

universe u

private lemma isOpen_preimage_bool_of_eq {α : Type*} [TopologicalSpace α] {φ : α → Bool}
    (ht : IsOpen {x | φ x = true}) (hf : IsOpen {x | φ x = false}) (u : Set Bool) :
    IsOpen (φ ⁻¹' u) := by
  classical
  have hu : φ ⁻¹' u = (if true ∈ u then {x | φ x = true} else ∅) ∪
      (if false ∈ u then {x | φ x = false} else ∅) := by ext x; cases h : φ x <;> simp [h]
  exact hu ▸ IsOpen.union (by split_ifs; exacts [ht, isOpen_empty])
    (by split_ifs; exacts [hf, isOpen_empty])

/-! ### 1. Inclusion-ordered upsets `Upset X` ($\mathsf{Up}(X)$) -/

/-- An upward-closed subset of a preordered type `X`, ordered by set-theoretic inclusion
(`U ≤ V ↔ (U : Set X) ⊆ V`), modeling $\mathsf{Up}(X)$ with union as join and intersection as meet.
-/
structure Upset (X : Type*) [Preorder X] where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Upward closure of `carrier`. -/
  upper' : IsUpperSet carrier

namespace Upset

section Lattice
variable {X : Type*} [Preorder X]

instance instSetLike : SetLike (Upset X) X where
  coe := Upset.carrier
  coe_injective U V h := by cases U; cases V; congr

instance instPartialOrder : PartialOrder (Upset X) :=
  PartialOrder.lift (fun U : Upset X ↦ (U : Set X)) SetLike.coe_injective

@[ext] theorem ext {U V : Upset X} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h
@[simp, grind =] lemma carrier_eq_coe (U : Upset X) : U.carrier = (U : Set X) := rfl
@[simp, grind =] lemma coe_mk (s : Set X) (hs : IsUpperSet s) :
    ((⟨s, hs⟩ : Upset X) : Set X) = s := rfl
@[simp, grind =] lemma mem_mk_iff {s : Set X} {hs : IsUpperSet s} {x : X} :
    x ∈ (⟨s, hs⟩ : Upset X) ↔ x ∈ s := Iff.rfl

protected theorem upper (U : Upset X) : IsUpperSet (U : Set X) := U.upper'
@[simp, grind =] lemma coe_subset_coe {U V : Upset X} : (U : Set X) ⊆ V ↔ U ≤ V := Iff.rfl
lemma le_def {U V : Upset X} : U ≤ V ↔ ∀ ⦃x : X⦄, x ∈ U → x ∈ V := Iff.rfl

instance instBot : Bot (Upset X) := ⟨⟨∅, isUpperSet_empty⟩⟩
instance instTop : Top (Upset X) := ⟨⟨Set.univ, isUpperSet_univ⟩⟩
instance instMax : Max (Upset X) := ⟨fun U V ↦ ⟨(U : Set X) ∪ V, U.upper.union V.upper⟩⟩
instance instMin : Min (Upset X) := ⟨fun U V ↦ ⟨(U : Set X) ∩ V, U.upper.inter V.upper⟩⟩
instance instSupSet : SupSet (Upset X) :=
  ⟨fun S ↦ ⟨⋃ U ∈ S, (U : Set X), isUpperSet_iUnion₂ fun U _ ↦ U.upper⟩⟩
instance instInfSet : InfSet (Upset X) :=
  ⟨fun S ↦ ⟨⋂ U ∈ S, (U : Set X), isUpperSet_iInter₂ fun U _ ↦ U.upper⟩⟩

/-- Kripke Heyting implication $U \Rightarrow V = X \setminus {\downarrow}(U \setminus V)$ on
`Upset X`. -/
instance instHImp : HImp (Upset X) :=
  ⟨fun U V ↦ ⟨(lowerClosure ((U : Set X) \ V) : Set X)ᶜ,
    (lowerClosure ((U : Set X) \ V)).lower.compl⟩⟩

instance instHasCompl : Compl (Upset X) := ⟨fun U ↦ U ⇨ ⊥⟩

@[simp, grind =] lemma coe_bot : ((⊥ : Upset X) : Set X) = ∅ := rfl
@[simp, grind =] lemma coe_top : ((⊤ : Upset X) : Set X) = Set.univ := rfl
@[simp, grind =] lemma coe_sup (U V : Upset X) :
    ((U ⊔ V : Upset X) : Set X) = (U : Set X) ∪ V := rfl
@[simp, grind =] lemma coe_inf (U V : Upset X) :
    ((U ⊓ V : Upset X) : Set X) = (U : Set X) ∩ V := rfl
@[simp, grind =] lemma coe_sSup (S : Set (Upset X)) :
    ((sSup S : Upset X) : Set X) = ⋃ U ∈ S, (U : Set X) := rfl
@[simp, grind =] lemma coe_sInf (S : Set (Upset X)) :
    ((sInf S : Upset X) : Set X) = ⋂ U ∈ S, (U : Set X) := rfl

/-- Complete lattice structure on `Upset X` with union as join and intersection as meet. -/
instance instCompleteLattice : CompleteLattice (Upset X) :=
  SetLike.coe_injective.completeLattice _
    .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl

@[simp, grind =] lemma coe_iSup {ι : Sort*} (f : ι → Upset X) :
    ((⨆ i, f i : Upset X) : Set X) = ⋃ i, (f i : Set X) := by simp [iSup]
@[simp, grind =] lemma coe_iInf {ι : Sort*} (f : ι → Upset X) :
    ((⨅ i, f i : Upset X) : Set X) = ⋂ i, (f i : Set X) := by simp [iInf]
@[simp] lemma notMem_bot (x : X) : x ∉ (⊥ : Upset X) := id
@[simp] lemma mem_top (x : X) : x ∈ (⊤ : Upset X) := trivial
@[simp, grind =] lemma mem_sup_iff {U V : Upset X} {x : X} : x ∈ U ⊔ V ↔ x ∈ U ∨ x ∈ V := Iff.rfl
@[simp, grind =] lemma mem_inf_iff {U V : Upset X} {x : X} : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
@[simp, grind =] lemma mem_sSup_iff {S : Set (Upset X)} {x : X} :
    x ∈ sSup S ↔ ∃ U ∈ S, x ∈ U := by change x ∈ ⋃ U ∈ S, (U : Set X) ↔ _; simp
@[simp, grind =] lemma mem_sInf_iff {S : Set (Upset X)} {x : X} :
    x ∈ sInf S ↔ ∀ U ∈ S, x ∈ U := by change x ∈ ⋂ U ∈ S, (U : Set X) ↔ _; simp
@[simp, grind =] lemma mem_iSup_iff {ι : Sort*} {f : ι → Upset X} {x : X} :
    x ∈ ⨆ i, f i ↔ ∃ i, x ∈ f i := by rw [← SetLike.mem_coe, coe_iSup, Set.mem_iUnion]; rfl
@[simp, grind =] lemma mem_iInf_iff {ι : Sort*} {f : ι → Upset X} {x : X} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl
@[simp, grind =] lemma coe_himp (U V : Upset X) :
    ((U ⇨ V : Upset X) : Set X) = (lowerClosure ((U : Set X) \ V) : Set X)ᶜ := rfl

/-- Kripke membership characterization for Heyting implication in `Upset X`. -/
@[simp, grind =] lemma mem_himp_iff {U V : Upset X} {x : X} :
    x ∈ U ⇨ V ↔ ∀ y, x ≤ y → y ∈ U → y ∈ V := by
  change x ∈ (lowerClosure ((U : Set X) \ V) : Set X)ᶜ ↔ _
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_lowerClosure, Set.mem_sdiff, not_exists,
    not_and]
  exact ⟨fun h y hxy hyU ↦ Classical.not_not.mp fun hyV ↦ h y ⟨hyU, hyV⟩ hxy,
    fun h y hy hxy ↦ hy.2 (h y hxy hy.1)⟩

@[simp, grind =] lemma coe_compl (U : Upset X) :
    ((Uᶜ : Upset X) : Set X) = (lowerClosure (U : Set X) : Set X)ᶜ := by
  change ((U ⇨ ⊥ : Upset X) : Set X) = _; rw [coe_himp, coe_bot, Set.sdiff_empty]
@[simp, grind =] lemma mem_compl_iff {U : Upset X} {x : X} :
    x ∈ Uᶜ ↔ ∀ y, x ≤ y → y ∉ U := by change x ∈ U ⇨ ⊥ ↔ _; rw [mem_himp_iff]; rfl

instance instDistribLattice : DistribLattice (Upset X) :=
  { instCompleteLattice.toLattice with
    le_sup_inf _ _ _ _ hx :=
      hx.1.elim Or.inl fun hV ↦ hx.2.elim Or.inl fun hW ↦ Or.inr ⟨hV, hW⟩ }

/-- Heyting algebra structure on `Upset X` with explicit Kripke implication `U ⇨ V`. -/
instance instHeytingAlgebra : HeytingAlgebra (Upset X) :=
  HeytingAlgebra.ofHImp (· ⇨ ·) fun W _ _ ↦
    ⟨fun h x hx ↦ mem_himp_iff.mp (le_def.mp h (mem_inf_iff.mp hx).1) x le_rfl
        (mem_inf_iff.mp hx).2,
      fun h _ hxW ↦ mem_himp_iff.mpr fun _ hxy hyU ↦
        le_def.mp h (mem_inf_iff.mpr ⟨W.upper hxy hxW, hyU⟩)⟩

/-- Complete distributivity of `Upset X`, preserving the explicit Kripke Heyting implication. -/
noncomputable instance instCompletelyDistribLattice : CompletelyDistribLattice (Upset X) :=
  let cdl : CompletelyDistribLattice (Upset X) := CompletelyDistribLattice.ofMinimalAxioms <|
    SetLike.coe_injective.completelyDistribLatticeMinimalAxioms .of (fun U : Upset X ↦ (U : Set X))
      (fun _ ↦ Set.ext fun _ ↦ by simp) (fun _ ↦ Set.ext fun _ ↦ by simp)
  { toCompleteLattice := instCompleteLattice, toHImp := instHImp, toCompl := instHasCompl
    le_himp_iff := instHeytingAlgebra.le_himp_iff, himp_bot := instHeytingAlgebra.himp_bot
    toSDiff := cdl.toSDiff, toHNot := cdl.toHNot, sdiff_le_iff := cdl.sdiff_le_iff
    top_sdiff := cdl.top_sdiff, iInf_iSup_eq := cdl.iInf_iSup_eq }

instance instInhabited : Inhabited (Upset X) := ⟨⊥⟩

/-- Canonical order isomorphism between `Upset X` (ordered by inclusion) and `(UpperSet X)ᵒᵈ`. -/
@[expose] def orderIsoUpperSetDual : Upset X ≃o (UpperSet X)ᵒᵈ where
  toFun U := toDual ⟨U.carrier, U.upper'⟩
  invFun U := ⟨(ofDual U).carrier, (ofDual U).upper'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] lemma coe_ofDual_orderIsoUpperSetDual (U : Upset X) :
    ((ofDual (orderIsoUpperSetDual U) : UpperSet X) : Set X) = U := rfl
@[simp, grind =] lemma coe_orderIsoUpperSetDual_symm (U : (UpperSet X)ᵒᵈ) :
    ((orderIsoUpperSetDual.symm U : Upset X) : Set X) = (ofDual U : UpperSet X) := rfl
end Lattice

section ClopenBridge
variable {X : Type*} [Preorder X] [TopologicalSpace X]

/-- Canonical bounded lattice homomorphism embedding `ClopenUpperSet X` into `Upset X`. -/
@[expose] def ofClopenUpperSet : BoundedLatticeHom (ClopenUpperSet X) (Upset X) where
  toFun U := ⟨U, U.upper⟩
  map_sup' _ _ := rfl; map_inf' _ _ := rfl; map_top' := rfl; map_bot' := rfl

@[simp, grind =] lemma coe_ofClopenUpperSet (U : ClopenUpperSet X) :
    ((ofClopenUpperSet U : Upset X) : Set X) = U := rfl
@[simp, grind =] lemma mem_ofClopenUpperSet_iff {U : ClopenUpperSet X} {x : X} :
    x ∈ ofClopenUpperSet U ↔ x ∈ U := Iff.rfl
@[simp, grind =] lemma ofClopenUpperSet_le_iff {U V : ClopenUpperSet X} :
    ofClopenUpperSet U ≤ ofClopenUpperSet V ↔ U ≤ V := Iff.rfl

theorem ofClopenUpperSet_injective : Function.Injective (ofClopenUpperSet (X := X)) :=
  fun _ _ h ↦ SetLike.ext fun x ↦ SetLike.ext_iff.mp h x
end ClopenBridge

end Upset

/-! ### 2. Nachbin spaces, order-Hausdorffness, order-zero-dimensionality, and Priestley facts -/

/-- A preordered topological space `X` is a *Nachbin space* if `X` is compact and its order
relation is closed in `X × X`. -/
class IsNachbinSpace (X : Type*) [Preorder X] [TopologicalSpace X] : Prop where
  /-- Compactness of a Nachbin space. -/
  compactSpace : CompactSpace X
  /-- Closedness of the order relation in `X × X`. -/
  orderClosed : OrderClosedTopology X

section NachbinAndOrderHausdorff
variable {X : Type*} [Preorder X] [TopologicalSpace X]

@[simp, grind =] theorem isNachbinSpace_iff :
    IsNachbinSpace X ↔ CompactSpace X ∧ OrderClosedTopology X :=
  ⟨fun h ↦ ⟨h.compactSpace, h.orderClosed⟩, fun ⟨hc, ho⟩ ↦ ⟨hc, ho⟩⟩

instance instIsNachbinSpace [CompactSpace X] [OrderClosedTopology X] : IsNachbinSpace X :=
  ⟨inferInstance, inferInstance⟩

theorem IsNachbinSpace.toCompactSpace [h : IsNachbinSpace X] : CompactSpace X := h.compactSpace
theorem IsNachbinSpace.toOrderClosedTopology [h : IsNachbinSpace X] : OrderClosedTopology X :=
  h.orderClosed

variable (X) in
/-- A preordered topological space `X` is *order-Hausdorff* if whenever `¬ x ≤ y`, there exist an
upset neighborhood `U ∈ nhds x` and a disjoint downset neighborhood `V ∈ nhds y`. -/
@[expose] def IsOrderHausdorff : Prop :=
  ∀ ⦃x y : X⦄, ¬ x ≤ y →
    ∃ U ∈ nhds x, ∃ V ∈ nhds y, IsUpperSet U ∧ IsLowerSet V ∧ Disjoint U V

lemma isOrderHausdorff_def :
    IsOrderHausdorff X =
      ∀ ⦃x y : X⦄, ¬ x ≤ y →
        ∃ U ∈ nhds x, ∃ V ∈ nhds y, IsUpperSet U ∧ IsLowerSet V ∧ Disjoint U V := rfl

@[simp, grind =] theorem isOrderHausdorff_iff :
    IsOrderHausdorff X ↔
      ∀ ⦃x y : X⦄, ¬ x ≤ y →
        ∃ U ∈ nhds x, ∃ V ∈ nhds y, IsUpperSet U ∧ IsLowerSet V ∧ Disjoint U V := Iff.rfl

private lemma orderClosedTopology_iff_nhds_disjoint_local :
    OrderClosedTopology X ↔
      ∀ ⦃x y : X⦄, ¬ x ≤ y →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ ∀ u ∈ U, ∀ v ∈ V, ¬ u ≤ v := by
  refine ⟨fun _ x y hxy ↦ ?_, fun h ↦ ⟨isOpen_compl_iff.mp (isOpen_prod_iff.mpr fun x y hxy ↦ ?_)⟩⟩
  · obtain ⟨U, V, hU, hV, hxU, hyV, hsub⟩ :=
      isOpen_prod_iff.mp isClosed_le_prod.isOpen_compl x y hxy
    exact ⟨U, V, hU, hV, hxU, hyV, fun u hu v hv ↦ hsub (Set.mk_mem_prod hu hv)⟩
  · obtain ⟨U, V, hU, hV, hxU, hyV, huv⟩ := h hxy
    exact ⟨U, V, hU, hV, hxU, hyV, fun p hp ↦ huv p.1 hp.1 p.2 hp.2⟩

private lemma orderClosedTopology_iff_disjoint_hulls :
    OrderClosedTopology X ↔
      ∀ ⦃x y : X⦄, ¬ x ≤ y →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
          Disjoint (upperClosure U : Set X) (lowerClosure V : Set X) := by
  rw [orderClosedTopology_iff_nhds_disjoint_local]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨U, V, hU, hV, hxU, hyV, huv⟩ := h hxy
    refine ⟨U, V, hU, hV, hxU, hyV, Set.disjoint_left.mpr fun z hzU hzV ↦ ?_⟩
    obtain ⟨u, hu, huz⟩ := mem_upperClosure.mp hzU
    obtain ⟨v, hv, hzv⟩ := mem_lowerClosure.mp hzV
    exact huv u hu v hv (huz.trans hzv)
  · obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := h hxy
    refine ⟨U, V, hU, hV, hxU, hyV, fun u hu v hv huv ↦ ?_⟩
    exact Set.disjoint_left.mp hdisj (subset_upperClosure hu) (mem_lowerClosure.mpr ⟨v, hv, huv⟩)

/-- Every space satisfying the Priestley separation axiom has an order-closed topology. -/
scoped instance (priority := 100) instOrderClosedTopologyOfPriestleySpace [PriestleySpace X] :
    OrderClosedTopology X :=
  orderClosedTopology_iff_nhds_disjoint_local.mpr fun _ _ hxy ↦
    let ⟨U, hcl, hup, hx, hy⟩ := exists_isClopen_upper_of_not_le hxy
    ⟨U, Uᶜ, hcl.isOpen, hcl.compl.isOpen, hx, hy, fun _ hu _ hv huv ↦ hv (hup huv hu)⟩

/-- Closedness of the order relation in `X × X` is equivalent to order-Hausdorffness. -/
theorem orderClosedTopology_iff_isOrderHausdorff :
    OrderClosedTopology X ↔ IsOrderHausdorff X := by
  rw [orderClosedTopology_iff_disjoint_hulls, isOrderHausdorff_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := h hxy
    exact ⟨upperClosure U, Filter.mem_of_superset (hUo.mem_nhds hxU) subset_upperClosure,
      lowerClosure V, Filter.mem_of_superset (hVo.mem_nhds hyV) subset_lowerClosure,
      (upperClosure U).upper, (lowerClosure V).lower, hdisj⟩
  · obtain ⟨U, hU, V, hV, hUup, hVlow, hdisj⟩ := h hxy
    obtain ⟨U₀, hU₀U, hU₀o, hxU₀⟩ := mem_nhds_iff.mp hU
    obtain ⟨V₀, hV₀V, hV₀o, hyV₀⟩ := mem_nhds_iff.mp hV
    refine ⟨U₀, V₀, hU₀o, hV₀o, hxU₀, hyV₀, Disjoint.mono ?_ ?_ hdisj⟩
    · exact fun z hz ↦ let ⟨u, hu, huz⟩ := mem_upperClosure.mp hz; hUup huz (hU₀U hu)
    · exact fun z hz ↦ let ⟨v, hv, hzv⟩ := mem_lowerClosure.mp hz; hVlow hzv (hV₀V hv)

/-- Every Priestley space is order-Hausdorff. -/
theorem PriestleySpace.isOrderHausdorff [PriestleySpace X] : IsOrderHausdorff X :=
  orderClosedTopology_iff_isOrderHausdorff.mp inferInstance
end NachbinAndOrderHausdorff

/-- Pullback of `OrderClosedTopology` along a topological embedding that preserves and reflects
order. -/
theorem isEmbedding_orderClosedTopology {X Y : Type*} [Preorder X] [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] [OrderClosedTopology Y] {e : X → Y} (he : IsEmbedding e)
    (hle : ∀ x y : X, e x ≤ e y ↔ x ≤ y) : OrderClosedTopology X where
  isClosed_le' := by
    have heq : {p : X × X | p.1 ≤ p.2} = {p : X × X | e p.1 ≤ e p.2} := by
      ext ⟨x, y⟩; exact (hle x y).symm
    rw [heq]
    exact isClosed_le (he.continuous.comp continuous_fst) (he.continuous.comp continuous_snd)

/-- Pullback of `PriestleySpace` along a topological embedding that preserves and reflects order.
-/
theorem isEmbedding_priestleySpace {X Y : Type*} [Preorder X] [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] [PriestleySpace Y] {e : X → Y} (he : IsEmbedding e)
    (hle : ∀ x y : X, e x ≤ e y ↔ x ≤ y) : PriestleySpace X where
  priestley {x y} hxy := by
    obtain ⟨U, hcl, hup, hx, hy⟩ := exists_isClopen_upper_of_not_le (mt (hle x y).mp hxy)
    exact ⟨e ⁻¹' U, hcl.preimage he.continuous,
      fun a b hab ha ↦ hup ((hle a b).mpr hab) ha, hx, hy⟩

/-- In an order-closed preordered space, the upper closure of any compact subset is closed. -/
theorem isCompact_isClosed_upperClosure {X : Type*} [Preorder X] [TopologicalSpace X]
    [OrderClosedTopology X] {K : Set X} (hK : IsCompact K) :
    IsClosed (upperClosure K : Set X) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_upperClosure, not_exists, not_and] at hy
  have hsub : K ×ˢ ({y} : Set X) ⊆ {p : X × X | ¬ p.1 ≤ p.2} := by
    rintro ⟨k, _⟩ ⟨hk, rfl : _ = y⟩; exact hy k hk
  obtain ⟨U, V, _, hV, hKU, hyV, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton isClosed_le_prod.isOpen_compl hsub
  exact ⟨V, fun z hz hmem ↦ let ⟨k, hk, hkz⟩ := mem_upperClosure.mp hmem
    hUV (Set.mk_mem_prod (hKU hk) hz) hkz, hV, hyV rfl⟩

/-- In an order-closed preordered space, the lower closure of any compact subset is closed. -/
theorem isCompact_isClosed_lowerClosure {X : Type*} [Preorder X] [TopologicalSpace X]
    [OrderClosedTopology X] {K : Set X} (hK : IsCompact K) :
    IsClosed (lowerClosure K : Set X) :=
  isCompact_isClosed_upperClosure (X := Xᵒᵈ) hK

/-- Every partially ordered order-Hausdorff space is Hausdorff (`T2Space`). -/
theorem IsOrderHausdorff.t2Space {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (h : IsOrderHausdorff X) : T2Space X := by
  have : OrderClosedTopology X := orderClosedTopology_iff_isOrderHausdorff.mpr h
  infer_instance

/-- A preordered topological space `X` is *order-zero-dimensional* if it satisfies the Priestley
separation axiom and `{U \ V | U, V ∈ ClopenUpperSet X}` forms a basis for the topology on `X`. -/
class IsOrderZeroDimensional (X : Type*) [Preorder X] [TopologicalSpace X] : Prop
    extends PriestleySpace X where
  /-- Clopen upset differences `(U : Set X) \ V` form a basis for the topology on `X`. -/
  isTopologicalBasis_clopenUpperSet_sdiff :
    IsTopologicalBasis {W : Set X | ∃ U V : ClopenUpperSet X, W = (U : Set X) \ V}

section OrderZeroDimensionalAPI
variable {X Y : Type*} [Preorder X] [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]

@[grind =] theorem isOrderZeroDimensional_iff :
    IsOrderZeroDimensional X ↔
      PriestleySpace X ∧
        IsTopologicalBasis {W : Set X | ∃ U V : ClopenUpperSet X, W = (U : Set X) \ V} :=
  ⟨fun h ↦ ⟨h.toPriestleySpace, h.isTopologicalBasis_clopenUpperSet_sdiff⟩,
    fun ⟨hp, hb⟩ ↦ @IsOrderZeroDimensional.mk X _ _ hp hb⟩

theorem IsOrderZeroDimensional.exists_clopenUpperSet_sdiff_of_isOpen [IsOrderZeroDimensional X]
    {W : Set X} (hW : IsOpen W) {x : X} (hx : x ∈ W) :
    ∃ U V : ClopenUpperSet X, x ∈ (U : Set X) \ V ∧ (U : Set X) \ V ⊆ W := by
  obtain ⟨B, ⟨U, V, rfl⟩, hxB, hBW⟩ :=
    IsOrderZeroDimensional.isTopologicalBasis_clopenUpperSet_sdiff.exists_subset_of_mem_open hx hW
  exact ⟨U, V, hxB, hBW⟩

/-- Order-zero-dimensionality pulls back along any topological embedding that preserves and
reflects the order. -/
theorem IsOrderZeroDimensional.of_isEmbedding [IsOrderZeroDimensional Y] {e : X → Y}
    (he : IsEmbedding e) (hle : ∀ x y : X, x ≤ y ↔ e x ≤ e y) :
    IsOrderZeroDimensional X := by
  have hp : PriestleySpace X := isEmbedding_priestleySpace he fun x y ↦ (hle x y).symm
  refine @IsOrderZeroDimensional.mk X _ _ hp
    (isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨U, V, rfl⟩; exact (U.isClopen.diff V.isClopen).isOpen) fun x W hxW hW ↦ ?_)
  obtain ⟨W', hW'o, rfl⟩ := he.isInducing.isOpen_iff.mp hW
  obtain ⟨U', V', hex, hsub⟩ :=
    IsOrderZeroDimensional.exists_clopenUpperSet_sdiff_of_isOpen hW'o hxW
  have hm : Monotone e := fun a b hab ↦ (hle a b).mp hab
  exact ⟨_, ⟨ClopenUpperSet.comapOfContinuousMonotone e he.continuous hm U',
    ClopenUpperSet.comapOfContinuousMonotone e he.continuous hm V', rfl⟩, hex, fun _ hz ↦ hsub hz⟩

instance IsOrderZeroDimensional.instSubtype [IsOrderZeroDimensional X] (p : X → Prop) :
    IsOrderZeroDimensional (Subtype p) :=
  IsOrderZeroDimensional.of_isEmbedding IsEmbedding.subtypeVal fun _ _ ↦ Iff.rfl

/-- For any two clopen upper sets `U` and `V`, `(U : Set X) \ V` is order-convex. -/
theorem ClopenUpperSet.ordConnected_sdiff (U V : ClopenUpperSet X) :
    Set.OrdConnected ((U : Set X) \ V) :=
  ⟨fun _ hx _ hy _ ⟨hxz, hzy⟩ ↦ ⟨U.upper hxz hx.1, fun hzV ↦ hy.2 (V.upper hzy hzV)⟩⟩

/-- Every order-zero-dimensional space has a topological basis of clopen order-convex subsets. -/
theorem IsOrderZeroDimensional.isTopologicalBasis_isClopen_ordConnected
    [IsOrderZeroDimensional X] :
    IsTopologicalBasis {W : Set X | IsClopen W ∧ Set.OrdConnected W} :=
  IsOrderZeroDimensional.isTopologicalBasis_clopenUpperSet_sdiff.of_isOpen_of_subset
    (fun _ hW ↦ hW.1.isOpen)
    (by rintro _ ⟨U, V, rfl⟩
        exact ⟨U.isClopen.diff V.isClopen, ClopenUpperSet.ordConnected_sdiff U V⟩)

/-- Every order-zero-dimensional space is zero-dimensional (`ZeroDimensionalSpace`). -/
instance (priority := 100) IsOrderZeroDimensional.zeroDimensionalSpace
    [IsOrderZeroDimensional X] : ZeroDimensionalSpace X :=
  ZeroDimensionalSpace.of_isTopologicalBasis
    (by rintro _ ⟨U, V, rfl⟩; exact U.isClopen.diff V.isClopen)
    IsOrderZeroDimensional.isTopologicalBasis_clopenUpperSet_sdiff
end OrderZeroDimensionalAPI

/-- A preordered topological space `X` is a *compact Priestley space* (termed simply a *Priestley
space* in the source paper) if it is compact and satisfies the Priestley separation axiom. -/
class IsPriestleySpace (X : Type*) [Preorder X] [TopologicalSpace X] : Prop where
  /-- Compactness of the space. -/
  compactSpace : CompactSpace X
  /-- Priestley separation axiom. -/
  priestleySpace : PriestleySpace X

section PriestleyFacts
variable {X : Type*} [Preorder X] [TopologicalSpace X]

@[simp, grind =] theorem isPriestleySpace_iff :
    IsPriestleySpace X ↔ CompactSpace X ∧ PriestleySpace X :=
  ⟨fun h ↦ ⟨h.compactSpace, h.priestleySpace⟩, fun ⟨hc, hp⟩ ↦ ⟨hc, hp⟩⟩

instance instIsPriestleySpace [CompactSpace X] [PriestleySpace X] : IsPriestleySpace X :=
  ⟨inferInstance, inferInstance⟩

theorem IsPriestleySpace.toCompactSpace [h : IsPriestleySpace X] : CompactSpace X := h.compactSpace
theorem IsPriestleySpace.toPriestleySpace [h : IsPriestleySpace X] : PriestleySpace X :=
  h.priestleySpace

/-- Every compact Priestley space is a Nachbin space. -/
theorem PriestleySpace.isNachbinSpace [CompactSpace X] [PriestleySpace X] : IsNachbinSpace X :=
  inferInstance

/-- In a compact Priestley space, the upper closure of any closed subset is closed. -/
theorem PriestleySpace.isClosed_upperClosure_of_isClosed [CompactSpace X] [PriestleySpace X]
    {F : Set X} (hF : IsClosed F) : IsClosed (upperClosure F : Set X) :=
  isCompact_isClosed_upperClosure hF.isCompact

/-- In a compact Priestley space, the lower closure of any closed subset is closed. -/
theorem PriestleySpace.isClosed_lowerClosure_of_isClosed [CompactSpace X] [PriestleySpace X]
    {F : Set X} (hF : IsClosed F) : IsClosed (lowerClosure F : Set X) :=
  isCompact_isClosed_lowerClosure hF.isCompact

/-- In a compact Priestley space, if `F` and `G` are closed subsets whose upper and lower closures
are disjoint, then there exists a clopen upper set `U` containing `F` and disjoint from `G`. -/
theorem PriestleySpace.exists_clopenUpperSet_of_disjoint_closed
    [CompactSpace X] [PriestleySpace X] {F G : Set X} (hF : IsClosed F) (hG : IsClosed G)
    (hdisj : Disjoint (upperClosure F : Set X) (lowerClosure G : Set X)) :
    ∃ U : ClopenUpperSet X, F ⊆ (U : Set X) ∧ G ⊆ (U : Set X)ᶜ := by
  have hnotle : ∀ x ∈ F, ∀ y ∈ G, ¬ x ≤ y := fun x hx y hy hxy ↦
    Set.disjoint_left.mp hdisj (subset_upperClosure hx) (mem_lowerClosure.mpr ⟨y, hy, hxy⟩)
  have hpt : ∀ x : F, ∃ C : ClopenUpperSet X, x.1 ∈ C ∧ G ⊆ (C : Set X)ᶜ := fun x ↦ by
    have hsep : ∀ y : G, ∃ D : ClopenUpperSet X, x.1 ∈ D ∧ y.1 ∉ D := fun y ↦ by
      obtain ⟨D, hDcl, hDup, hxD, hyD⟩ := exists_isClopen_upper_of_not_le (hnotle x.1 x.2 y.1 y.2)
      exact ⟨ClopenUpperSet.ofIsClopen D hDcl hDup, hxD, hyD⟩
    choose D hxD hyD using hsep
    obtain ⟨s, hs⟩ := hG.isCompact.elim_finite_subcover (fun y : G ↦ (D y : Set X)ᶜ)
      (fun y ↦ (D y).isClopen.compl.isOpen)
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyD ⟨y, hy⟩⟩)
    refine ⟨s.inf D, ClopenUpperSet.mem_finsetInf_iff.mpr fun y _ ↦ hxD y, fun y hy hyC ↦ ?_⟩
    obtain ⟨z, hzs, hyz⟩ := Set.mem_iUnion₂.mp (hs hy)
    exact hyz (ClopenUpperSet.mem_finsetInf_iff.mp hyC z hzs)
  choose C hxC hGC using hpt
  obtain ⟨t, ht⟩ := hF.isCompact.elim_finite_subcover (fun x : F ↦ (C x : Set X))
    (fun x ↦ (C x).isClopen.isOpen)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxC ⟨x, hx⟩⟩)
  refine ⟨t.sup C, fun x hx ↦ ?_, fun y hy hyU ↦ ?_⟩
  · obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact ClopenUpperSet.mem_finsetSup_iff.mpr ⟨z, hzt, hxz⟩
  · obtain ⟨z, -, hyz⟩ := ClopenUpperSet.mem_finsetSup_iff.mp hyU; exact hGC z hy hyz
end PriestleyFacts

section CompactPriestleyBasis
variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X]

/-- Every compact partially ordered Priestley space is order-zero-dimensional. -/
instance PriestleySpace.instIsOrderZeroDimensional : IsOrderZeroDimensional X where
  isTopologicalBasis_clopenUpperSet_sdiff := by
    refine isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨U, V, rfl⟩; exact (U.isClopen.diff V.isClopen).isOpen) fun x W hxW hW ↦ ?_
    let K : Set X := Wᶜ
    have hsep : ∀ y : K, ∃ P : ClopenUpperSet X × ClopenUpperSet X,
        x ∈ (P.1 : Set X) \ P.2 ∧ y.1 ∉ (P.1 : Set X) \ P.2 := fun y ↦ by
      have hne : x ≠ y.1 := fun h ↦ y.2 (h ▸ hxW)
      rcases hne.not_le_or_not_ge with hxy | hyx
      · obtain ⟨U, hUcl, hUup, hxU, hyU⟩ := exists_isClopen_upper_of_not_le hxy
        exact ⟨(ClopenUpperSet.ofIsClopen U hUcl hUup, ⊥), ⟨hxU, id⟩, fun h ↦ hyU h.1⟩
      · obtain ⟨V, hVcl, hVup, hyV, hxV⟩ := exists_isClopen_upper_of_not_le hyx
        exact ⟨(⊤, ClopenUpperSet.ofIsClopen V hVcl hVup), ⟨trivial, hxV⟩, fun h ↦ h.2 hyV⟩
    choose P hxP hyP using hsep
    obtain ⟨t, ht⟩ := hW.isClosed_compl.isCompact.elim_finite_subcover
      (fun y : K ↦ ((P y).1 : Set X)ᶜ ∪ (P y).2)
      (fun y ↦ (P y).1.isClopen.compl.isOpen.union (P y).2.isClopen.isOpen)
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by
        have h := hyP ⟨y, hy⟩; simp only [Set.mem_sdiff, not_and_or, Classical.not_not] at h
        exact h⟩)
    let U : ClopenUpperSet X := t.inf fun y ↦ (P y).1
    let V : ClopenUpperSet X := t.sup fun y ↦ (P y).2
    refine ⟨(U : Set X) \ V, ⟨U, V, rfl⟩, ?_, fun z hz ↦ ?_⟩
    · refine ⟨ClopenUpperSet.mem_finsetInf_iff.mpr fun y _ ↦ (hxP y).1, fun hxV ↦ ?_⟩
      obtain ⟨y, -, hxy⟩ := ClopenUpperSet.mem_finsetSup_iff.mp hxV; exact (hxP y).2 hxy
    · by_contra hzW
      obtain ⟨y, hyt, hz1 | hz2⟩ := Set.mem_iUnion₂.mp (ht hzW)
      · exact hz1 (ClopenUpperSet.mem_finsetInf_iff.mp hz.1 y hyt)
      · exact hz.2 (ClopenUpperSet.mem_finsetSup_iff.mpr ⟨y, hyt, hz2⟩)

/-- Every clopen subset of a compact partially ordered Priestley space is a finite union of
differences `(U_i : Set X) \ V_i` of clopen upper sets. -/
theorem PriestleySpace.exists_finset_clopenUpperSet_sdiff_of_isClopen {W : Set X}
    (hW : IsClopen W) :
    ∃ t : Finset (ClopenUpperSet X × ClopenUpperSet X),
      W = ⋃ p ∈ t, (p.1 : Set X) \ p.2 := by
  have hcov : ∀ x : W, ∃ p : ClopenUpperSet X × ClopenUpperSet X,
      x.1 ∈ (p.1 : Set X) \ p.2 ∧ (p.1 : Set X) \ p.2 ⊆ W := fun x ↦ by
    obtain ⟨U, V, hxUV, hUVW⟩ :=
      IsOrderZeroDimensional.exists_clopenUpperSet_sdiff_of_isOpen hW.isOpen x.2
    exact ⟨(U, V), hxUV, hUVW⟩
  choose p hxp hpW using hcov
  obtain ⟨s, hs⟩ := hW.isClosed.isCompact.elim_finite_subcover
    (fun x : W ↦ ((p x).1 : Set X) \ (p x).2)
    (fun x ↦ ((p x).1.isClopen.diff (p x).2.isClopen).isOpen)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxp ⟨x, hx⟩⟩)
  classical
  refine ⟨s.image p, Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset ?_)⟩
  · obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion₂.mpr ⟨p y, Finset.mem_image_of_mem p hys, hxy⟩
  · rintro _ hp; obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hp; exact hpW y
end CompactPriestleyBasis

/-! ### 3. Priestley spectrum and categorical Priestley duality -/

open scoped EsakiaIso

/-- The Priestley spectrum $\mathsf{Spec}(D)$ of a bounded distributive lattice `D`, whose points
are prime order filters of `D` ordered by inclusion and equipped with the Priestley topology. -/
structure PriestleySpectrum (D : Type*) [DistribLattice D] [BoundedOrder D] where
  /-- The underlying order filter on `D`. -/
  toPFilter : Order.PFilter D
  /-- Primality of `toPFilter`. -/
  isPrime' : toPFilter.IsPrime

namespace PriestleySpectrum

section Spectrum
variable {D : Type*} [DistribLattice D] [BoundedOrder D]

instance instIsPrimeToPFilter (P : PriestleySpectrum D) : P.toPFilter.IsPrime := P.isPrime'

instance instSetLike : SetLike (PriestleySpectrum D) D where
  coe P := P.toPFilter
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (PriestleySpectrum D) :=
  PartialOrder.ofSetLike (PriestleySpectrum D)

@[ext] theorem ext {P Q : PriestleySpectrum D} (h : ∀ a, a ∈ P ↔ a ∈ Q) : P = Q := SetLike.ext h
@[simp, grind =] lemma mem_mk_iff {F : Order.PFilter D} {hF : F.IsPrime} {a : D} :
    a ∈ (⟨F, hF⟩ : PriestleySpectrum D) ↔ a ∈ F := Iff.rfl
@[simp, grind =] lemma mem_toPFilter_iff {P : PriestleySpectrum D} {a : D} :
    a ∈ P.toPFilter ↔ a ∈ P := Iff.rfl
@[simp, grind =] lemma toPFilter_le_iff {P Q : PriestleySpectrum D} :
    P.toPFilter ≤ Q.toPFilter ↔ P ≤ Q := Iff.rfl
@[simp] lemma top_mem (P : PriestleySpectrum D) : (⊤ : D) ∈ P := P.toPFilter.top_mem
@[simp] lemma bot_notMem (P : PriestleySpectrum D) : (⊥ : D) ∉ P := P.toPFilter.bot_notMem
@[simp, grind =] lemma inf_mem_iff {P : PriestleySpectrum D} {a b : D} :
    a ⊓ b ∈ P ↔ a ∈ P ∧ b ∈ P := P.toPFilter.inf_mem_iff
@[simp, grind =] lemma sup_mem_iff {P : PriestleySpectrum D} {a b : D} :
    a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P := Order.PFilter.sup_mem_iff
lemma mem_of_le {P : PriestleySpectrum D} {a b : D} (hab : a ≤ b) (ha : a ∈ P) : b ∈ P :=
  P.toPFilter.mem_of_le hab ha

@[simp, grind =] lemma finsetInf_mem_iff {ι : Type*} {s : Finset ι} {f : ι → D}
    {P : PriestleySpectrum D} : s.inf f ∈ P ↔ ∀ i ∈ s, f i ∈ P := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ _ h => simp [h]
@[simp, grind =] lemma finsetSup_mem_iff {ι : Type*} {s : Finset ι} {f : ι → D}
    {P : PriestleySpectrum D} : s.sup f ∈ P ↔ ∃ i ∈ s, f i ∈ P := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ _ h => simp [h]

/-- Characteristic indicator map embedding `PriestleySpectrum D` into the Cantor cube `D → Bool`. -/
@[expose] noncomputable def indicator (P : PriestleySpectrum D) (a : D) : Bool := by
  classical exact decide (a ∈ P)

lemma indicator_def (P : PriestleySpectrum D) (a : D) :
    P.indicator a = @decide (a ∈ P) (Classical.propDecidable (a ∈ P)) := by
  let _ := P.toPFilter
  classical rfl
@[simp, grind =] lemma indicator_eq_true_iff {P : PriestleySpectrum D} {a : D} :
    P.indicator a = true ↔ a ∈ P := by classical simp [indicator]
@[simp, grind =] lemma indicator_eq_false_iff {P : PriestleySpectrum D} {a : D} :
    P.indicator a = false ↔ a ∉ P := by classical simp [indicator]

theorem indicator_injective : Function.Injective (indicator (D := D)) := fun _ _ h ↦
  ext fun a ↦ by rw [← indicator_eq_true_iff, ← indicator_eq_true_iff, h]

/-- The Priestley topology on `PriestleySpectrum D`, induced from `D → Bool` along `indicator`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (PriestleySpectrum D) :=
  TopologicalSpace.induced indicator Pi.topologicalSpace

/-- Basic clopen upper set $\varphi(a) = \{P \in \mathsf{Spec}(D) \mid a \in P\}$. -/
@[expose] def basicOpen (a : D) : Set (PriestleySpectrum D) := {P | a ∈ P}

lemma basicOpen_def (a : D) : basicOpen a = {P : PriestleySpectrum D | a ∈ P} := rfl
@[simp, grind =] lemma mem_basicOpen_iff {a : D} {P : PriestleySpectrum D} :
    P ∈ basicOpen a ↔ a ∈ P := Iff.rfl
@[simp, grind =] lemma basicOpen_top : basicOpen (⊤ : D) = Set.univ := by ext P; simp
@[simp, grind =] lemma basicOpen_bot : basicOpen (⊥ : D) = ∅ := by ext P; simp
@[simp, grind =] lemma basicOpen_inf (a b : D) :
    basicOpen (a ⊓ b) = basicOpen a ∩ basicOpen b := by ext P; simp
@[simp, grind =] lemma basicOpen_sup (a b : D) :
    basicOpen (a ⊔ b) = basicOpen a ∪ basicOpen b := by ext P; simp

theorem continuous_indicator : Continuous (indicator (D := D)) := continuous_induced_dom

theorem isClopen_basicOpen (a : D) : IsClopen (basicOpen a) := by
  have heq : basicOpen a = indicator ⁻¹' ((fun g : D → Bool ↦ g a) ⁻¹' {true}) := by ext P; simp
  exact heq ▸ (isClopen_discrete {true}).preimage ((continuous_apply a).comp continuous_indicator)

theorem isUpperSet_basicOpen (a : D) : IsUpperSet (basicOpen a) := fun _ _ hPQ haP ↦ hPQ haP

/-- The induced Priestley topology on `PriestleySpectrum D` coincides with the topology generated
by $\{\varphi(a), \mathsf{Spec}(D) \setminus \varphi(a) \mid a \in D\}$. -/
theorem priestleyTopology_eq_generateFrom :
    (instTopologicalSpace : TopologicalSpace (PriestleySpectrum D)) =
      TopologicalSpace.generateFrom
        ({s | ∃ a : D, s = basicOpen a} ∪ {s | ∃ a : D, s = (basicOpen a)ᶜ}) := by
  let sub : Set (Set (PriestleySpectrum D)) :=
    {s | ∃ a : D, s = basicOpen a} ∪ {s | ∃ a : D, s = (basicOpen a)ᶜ}
  refine le_antisymm (TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_) ?_
  · rintro s (⟨a, rfl⟩ | ⟨a, rfl⟩)
    exacts [(isClopen_basicOpen a).isOpen, (isClopen_basicOpen a).compl.isOpen]
  · change TopologicalSpace.generateFrom sub ≤ TopologicalSpace.induced indicator
      (⨅ a : D, TopologicalSpace.induced (fun g : D → Bool ↦ g a) instTopologicalSpaceBool)
    rw [induced_iInf, le_iInf_iff]; intro a; rw [induced_compose, TopologicalSpace.le_def]
    intro s hs; obtain ⟨u, -, rfl⟩ := isOpen_induced_iff.mp hs
    have ht : @IsOpen _ (TopologicalSpace.generateFrom sub)
        {P : PriestleySpectrum D | ((fun g : D → Bool ↦ g a) ∘ indicator) P = true} := by
      have heq : {P : PriestleySpectrum D | ((fun g : D → Bool ↦ g a) ∘ indicator) P = true} =
          basicOpen a := by ext P; simp
      exact heq.symm ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)
    have hf : @IsOpen _ (TopologicalSpace.generateFrom sub)
        {P : PriestleySpectrum D | ((fun g : D → Bool ↦ g a) ∘ indicator) P = false} := by
      have heq : {P : PriestleySpectrum D | ((fun g : D → Bool ↦ g a) ∘ indicator) P = false} =
          (basicOpen a)ᶜ := by ext P; simp
      exact heq.symm ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)
    exact @isOpen_preimage_bool_of_eq _ (TopologicalSpace.generateFrom sub) _ ht hf u

/-- Basic differences `basicOpen a \ basicOpen b` form a clopen topological basis for
`PriestleySpectrum D`. -/
theorem isTopologicalBasis_basicOpen_sdiff :
    IsTopologicalBasis
      {s : Set (PriestleySpectrum D) | ∃ a b : D, s = basicOpen a \ basicOpen b} where
  exists_subset_inter := by
    rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩ P hP
    refine ⟨basicOpen (a₁ ⊓ a₂) \ basicOpen (b₁ ⊔ b₂), ⟨a₁ ⊓ a₂, b₁ ⊔ b₂, rfl⟩, ?_, ?_⟩
    · simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_basicOpen_iff] at hP
      simp [hP.1.1, hP.2.1, hP.1.2, hP.2.2]
    · intro Q hQ
      simp only [Set.mem_sdiff, basicOpen_inf, basicOpen_sup, Set.mem_inter_iff,
        Set.mem_union, not_or] at hQ
      exact ⟨⟨hQ.1.1, hQ.2.1⟩, ⟨hQ.1.2, hQ.2.2⟩⟩
  sUnion_eq := Set.sUnion_eq_univ_iff.mpr fun _ ↦ ⟨Set.univ, ⟨⊤, ⊥, by simp⟩, trivial⟩
  eq_generateFrom := by
    refine le_antisymm (TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_) ?_
    · rintro _ ⟨a, b, rfl⟩; exact ((isClopen_basicOpen a).diff (isClopen_basicOpen b)).isOpen
    · rw [priestleyTopology_eq_generateFrom]; refine TopologicalSpace.generateFrom_anti ?_
      rintro s (⟨a, rfl⟩ | ⟨a, rfl⟩); exacts [⟨a, ⊥, by simp⟩, ⟨⊤, a, by ext P; simp⟩]

private def indicatorConstraintSet : Set (D → Bool) :=
  {g | g ⊤ = true} ∩ {g | g ⊥ = false} ∩
    (⋂ (a : D) (b : D), {g | g (a ⊓ b) = (g a && g b)}) ∩
    (⋂ (a : D) (b : D), {g | g (a ⊔ b) = (g a || g b)})

private lemma isClosed_indicatorConstraintSet :
    IsClosed (indicatorConstraintSet (D := D)) := by
  have hand : Continuous (fun p : Bool × Bool ↦ p.1 && p.2) := continuous_of_discreteTopology
  have hor : Continuous (fun p : Bool × Bool ↦ p.1 || p.2) := continuous_of_discreteTopology
  refine (((isClosed_eq (continuous_apply (⊤ : D)) continuous_const).inter
    (isClosed_eq (continuous_apply (⊥ : D)) continuous_const)).inter ?_).inter ?_
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : D → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊓ b)) (hand.comp hpair)
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : D → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊔ b)) (hor.comp hpair)

private lemma range_indicator_eq :
    Set.range (indicator (D := D)) = indicatorConstraintSet (D := D) := by
  ext g; refine ⟨?_, ?_⟩
  · rintro ⟨P, rfl⟩
    exact ⟨⟨⟨by simp, by simp⟩, Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩,
      Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩
  · rintro ⟨⟨⟨htop, hbot⟩, hinf⟩, hsup⟩
    have hinf' : ∀ a b : D, g (a ⊓ b) = (g a && g b) := fun a b ↦ Set.mem_iInter₂.mp hinf a b
    have hsup' : ∀ a b : D, g (a ⊔ b) = (g a || g b) := fun a b ↦ Set.mem_iInter₂.mp hsup a b
    let F : Order.PFilter D := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {a : D | g a = true}) ⟨⊤, htop⟩
        (fun a ha b hb ↦ ⟨a ⊓ b, show g (a ⊓ b) = true by rw [hinf', ha, hb]; rfl,
          inf_le_left, inf_le_right⟩)
        (fun {a b} hab ha ↦ show g b = true by
          rw [← congrArg g (sup_eq_right.mpr hab), hsup', ha, Bool.true_or])
    have hPrime : F.IsPrime := ⟨{
      IsLowerSet := fun a b hba ha hb ↦ ha (show g a = true by
        rw [← congrArg g (sup_eq_right.mpr hba), hsup', show g b = true from hb, Bool.true_or])
      Nonempty := ⟨⊥, fun h ↦ Bool.false_ne_true (hbot.symm.trans h)⟩
      Directed := fun a ha b hb ↦ ⟨a ⊔ b, fun hab ↦
        ((Bool.or_eq_true (g a) (g b)).mp ((hsup' a b).symm.trans hab)).elim ha hb,
        le_sup_left, le_sup_right⟩ }⟩
    exact ⟨⟨F, hPrime⟩, funext fun a ↦
      Bool.eq_iff_iff.mpr (indicator_eq_true_iff (P := ⟨F, hPrime⟩) (a := a))⟩

/-- `PriestleySpectrum.indicator` is a closed topological embedding into `D → Bool`. -/
theorem isClosedEmbedding_indicator : Topology.IsClosedEmbedding (indicator (D := D)) where
  eq_induced := rfl
  injective := indicator_injective
  isClosed_range := (range_indicator_eq (D := D)) ▸ isClosed_indicatorConstraintSet (D := D)

instance instCompactSpace : CompactSpace (PriestleySpectrum D) :=
  isClosedEmbedding_indicator.compactSpace
instance instT2Space : T2Space (PriestleySpectrum D) := isClosedEmbedding_indicator.t2Space

instance instPriestleySpace : PriestleySpace (PriestleySpectrum D) where
  priestley {P Q} hnot := by
    have hex : ∃ a ∈ P, a ∉ Q := by by_contra hall; push Not at hall; exact hnot hall
    obtain ⟨a, haP, haQ⟩ := hex
    exact ⟨basicOpen a, isClopen_basicOpen a, isUpperSet_basicOpen a, haP, haQ⟩

/-- Spectral clopen upper set $\varphi(a) \in \mathsf{ClopUp}(\mathsf{Spec}(D))$. -/
@[expose] noncomputable def toClopenUpperSet (a : D) : ClopenUpperSet (PriestleySpectrum D) :=
  ClopenUpperSet.ofIsClopen (basicOpen a) (isClopen_basicOpen a) (isUpperSet_basicOpen a)

lemma toClopenUpperSet_def (a : D) :
    toClopenUpperSet a =
      ClopenUpperSet.ofIsClopen (basicOpen a) (isClopen_basicOpen a) (isUpperSet_basicOpen a) :=
  rfl
@[simp, grind =] lemma coe_toClopenUpperSet (a : D) :
    (toClopenUpperSet a : Set (PriestleySpectrum D)) = basicOpen a := rfl
@[simp, grind =] lemma mem_toClopenUpperSet_iff {a : D} {P : PriestleySpectrum D} :
    P ∈ toClopenUpperSet a ↔ a ∈ P := Iff.rfl

@[simp, grind =] theorem toClopenUpperSet_le_iff {a b : D} :
    toClopenUpperSet a ≤ toClopenUpperSet b ↔ a ≤ b :=
  ⟨fun h ↦ Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P hP ha ↦ @h ⟨P, hP⟩ ha,
    fun hab _ ha ↦ mem_of_le hab ha⟩

theorem toClopenUpperSet_injective : Function.Injective (toClopenUpperSet (D := D)) :=
  fun _ _ h ↦ le_antisymm (toClopenUpperSet_le_iff.mp h.le) (toClopenUpperSet_le_iff.mp h.ge)

theorem toClopenUpperSet_surjective : Function.Surjective (toClopenUpperSet (D := D)) := by
  intro U
  let Uc : Set (PriestleySpectrum D) := (U : Set (PriestleySpectrum D))ᶜ
  have hpoint : ∀ p : U, ∃ c : D, p.1 ∈ basicOpen c ∧ basicOpen c ⊆ U := fun p ↦ by
    have hsep : ∀ q : Uc, ∃ a : D, a ∈ p.1 ∧ a ∉ q.1 := fun q ↦ by
      have hnotle : ¬ p.1 ≤ q.1 := fun hpq ↦ q.2 (U.upper hpq p.2)
      by_contra hall; push Not at hall; exact hnotle hall
    choose a ha_mem ha_notMem using hsep
    obtain ⟨s, hs⟩ := U.isClopen.compl.isClosed.isCompact.elim_finite_subcover
      (fun q : Uc ↦ (basicOpen (a q))ᶜ) (fun q ↦ (isClopen_basicOpen (a q)).compl.isOpen)
      (fun Q hQ ↦ Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, ha_notMem ⟨Q, hQ⟩⟩)
    refine ⟨s.inf a, finsetInf_mem_iff.mpr fun q _ ↦ ha_mem q, fun Q hQ ↦ ?_⟩
    by_contra hQU
    obtain ⟨q, hqs, hQa⟩ := Set.mem_iUnion₂.mp (hs hQU)
    exact hQa (finsetInf_mem_iff.mp hQ q hqs)
  choose c hc_mem hc_sub using hpoint
  obtain ⟨t, ht⟩ := U.isClopen.isClosed.isCompact.elim_finite_subcover
    (fun p : U ↦ basicOpen (c p)) (fun p ↦ (isClopen_basicOpen (c p)).isOpen)
    (fun P hP ↦ Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hc_mem ⟨P, hP⟩⟩)
  refine ⟨t.sup c, ?_⟩; ext P
  simp only [coe_toClopenUpperSet, mem_basicOpen_iff, finsetSup_mem_iff, SetLike.mem_coe]
  exact ⟨fun ⟨p, _, hPc⟩ ↦ hc_sub p hPc, fun hPU ↦ by
    obtain ⟨p, hpt, hPc⟩ := Set.mem_iUnion₂.mp (ht hPU); exact ⟨p, hpt, hPc⟩⟩

variable (D) in
/-- Algebraic Priestley representation: `D ≃o ClopenUpperSet (PriestleySpectrum D)`. -/
@[expose] noncomputable def clopenUpperSetOrderIso : D ≃o ClopenUpperSet (PriestleySpectrum D) where
  toEquiv := Equiv.ofBijective toClopenUpperSet
    ⟨toClopenUpperSet_injective, toClopenUpperSet_surjective⟩
  map_rel_iff' := toClopenUpperSet_le_iff

@[simp, grind =] lemma clopenUpperSetOrderIso_apply (a : D) :
    clopenUpperSetOrderIso D a = toClopenUpperSet a := rfl
@[simp, grind =] lemma coe_clopenUpperSetOrderIso_apply (a : D) :
    (clopenUpperSetOrderIso D a : Set (PriestleySpectrum D)) = basicOpen a := rfl
@[grind =] lemma mem_clopenUpperSetOrderIso_iff {a : D} {P : PriestleySpectrum D} :
    P ∈ clopenUpperSetOrderIso D a ↔ a ∈ P := Iff.rfl

@[simp, grind =] lemma basicOpen_clopenUpperSetOrderIso_symm
    (U : ClopenUpperSet (PriestleySpectrum D)) :
    basicOpen ((clopenUpperSetOrderIso D).symm U) = U := by
  change (clopenUpperSetOrderIso D ((clopenUpperSetOrderIso D).symm U) :
    Set (PriestleySpectrum D)) = U
  rw [OrderIso.apply_symm_apply]
end Spectrum

section Comap
variable {D₁ D₂ D₃ : Type*} [DistribLattice D₁] [BoundedOrder D₁]
  [DistribLattice D₂] [BoundedOrder D₂] [DistribLattice D₃] [BoundedOrder D₃]

/-- Contravariant spectral pullback `f⁻¹ : PriestleySpectrum D₂ →Co PriestleySpectrum D₁` along a
bounded lattice homomorphism `f : BoundedLatticeHom D₁ D₂`. -/
@[expose] def comap (f : BoundedLatticeHom D₁ D₂) :
    PriestleySpectrum D₂ →Co PriestleySpectrum D₁ where
  toFun P :=
    { toPFilter := Order.IsPFilter.toPFilter <|
        Order.IsPFilter.of_def (F := {a : D₁ | f a ∈ P})
          ⟨⊤, show f ⊤ ∈ P by rw [TopHomClass.map_top f]; exact P.top_mem⟩
          (fun a ha b hb ↦ ⟨a ⊓ b, show f (a ⊓ b) ∈ P by
            rw [InfHomClass.map_inf f]; exact P.toPFilter.inf_mem ha hb, inf_le_left, inf_le_right⟩)
          (fun {a b} hab ha ↦ P.mem_of_le (OrderHomClass.mono f hab) ha)
      isPrime' := by
        rw [Order.PFilter.isPrime_iff]
        refine ⟨fun _ _ hba hb ha ↦ hb (P.mem_of_le (OrderHomClass.mono f hba) ha),
          ⟨⊥, fun h : f ⊥ ∈ P ↦ P.bot_notMem (by rwa [BotHomClass.map_bot f] at h)⟩,
          fun a ha b hb ↦ ⟨a ⊔ b, fun hab : f (a ⊔ b) ∈ P ↦ ?_, le_sup_left, le_sup_right⟩⟩
        rw [SupHomClass.map_sup f, sup_mem_iff] at hab; exact hab.elim ha hb }
  monotone' _ _ hPQ _ ha := hPQ ha
  continuous_toFun := by
    refine continuous_induced_rng.mpr (continuous_pi fun a : D₁ ↦ ?_)
    have hfn : (fun P : PriestleySpectrum D₂ ↦
        @decide (f a ∈ P) (Classical.propDecidable (f a ∈ P))) =
        (fun g : D₂ → Bool ↦ g (f a)) ∘ indicator := by
      funext P; classical rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (indicator_eq_true_iff (P := P) (a := f a)).symm
    change Continuous (fun P : PriestleySpectrum D₂ ↦
      @decide (f a ∈ P) (Classical.propDecidable (f a ∈ P)))
    exact hfn ▸ (continuous_apply (f a)).comp continuous_indicator

lemma comap_def (f : BoundedLatticeHom D₁ D₂) (P : PriestleySpectrum D₂) :
    ((comap f P : PriestleySpectrum D₁) : Set D₁) = f ⁻¹' (P : Set D₂) := rfl
@[simp, grind =] lemma mem_comap_iff {f : BoundedLatticeHom D₁ D₂} {P : PriestleySpectrum D₂}
    {a : D₁} : a ∈ comap f P ↔ f a ∈ P := Iff.rfl
@[simp, grind =] lemma comap_id :
    comap (BoundedLatticeHom.id D₁) = ContinuousOrderHom.id (PriestleySpectrum D₁) :=
  ContinuousOrderHom.ext fun _ ↦ ext fun _ ↦ Iff.rfl
@[simp, grind =] lemma comap_comp (g : BoundedLatticeHom D₂ D₃) (f : BoundedLatticeHom D₁ D₂) :
    comap (g.comp f) = (comap f).comp (comap g) :=
  ContinuousOrderHom.ext fun _ ↦ ext fun _ ↦ Iff.rfl
@[simp, grind =] lemma preimage_basicOpen_comap (f : BoundedLatticeHom D₁ D₂) (a : D₁) :
    comap f ⁻¹' basicOpen a = basicOpen (f a) := rfl
@[simp, grind =] lemma comap_toClopenUpperSet (f : BoundedLatticeHom D₁ D₂) (a : D₁) :
    ClopenUpperSet.comap (comap f) (toClopenUpperSet a) = toClopenUpperSet (f a) :=
  SetLike.ext fun _ ↦ Iff.rfl
@[grind =] lemma comap_clopenUpperSetOrderIso (f : BoundedLatticeHom D₁ D₂) (a : D₁) :
    ClopenUpperSet.comap (comap f) (clopenUpperSetOrderIso D₁ a) =
      clopenUpperSetOrderIso D₂ (f a) :=
  SetLike.ext fun _ ↦ Iff.rfl
end Comap

end PriestleySpectrum

section SpatialPriestleyEvaluation
section PreorderEval
variable {X Y : Type*} [Preorder X] [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]

/-- Spatial evaluation map $x \mapsto \{U \in \mathsf{ClopUp}(X) \mid x \in U\}$. -/
@[expose] def evalPriestleySpectrum (x : X) : PriestleySpectrum (ClopenUpperSet X) where
  toPFilter := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {U : ClopenUpperSet X | x ∈ U}) ⟨⊤, trivial⟩
      (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩) (fun hUV hU ↦ hUV hU)
  isPrime' := ⟨⟨fun _ _ hUV hV hU ↦ hV (hUV hU), ⟨⊥, id⟩,
    fun U hU V hV ↦ ⟨U ⊔ V, fun hUV ↦ hUV.elim hU hV, le_sup_left, le_sup_right⟩⟩⟩

@[simp, grind =] lemma mem_evalPriestleySpectrum_iff {x : X} {U : ClopenUpperSet X} :
    U ∈ evalPriestleySpectrum x ↔ x ∈ U := Iff.rfl
@[simp, grind =] lemma preimage_evalPriestleySpectrum_basicOpen (U : ClopenUpperSet X) :
    evalPriestleySpectrum ⁻¹' PriestleySpectrum.basicOpen U = (U : Set X) := rfl
theorem monotone_evalPriestleySpectrum : Monotone (evalPriestleySpectrum (X := X)) :=
  fun _ _ hxy _ hxU ↦ ClopenUpperSet.upper _ hxy hxU

@[continuity, fun_prop]
theorem continuous_evalPriestleySpectrum : Continuous (evalPriestleySpectrum (X := X)) := by
  refine continuous_induced_rng.mpr (continuous_pi fun U : ClopenUpperSet X ↦ ?_)
  have ht : IsOpen {x : X | (PriestleySpectrum.indicator ∘ evalPriestleySpectrum) x U = true} := by
    convert U.isClopen.isOpen using 1; ext x; simp
  have hf : IsOpen {x : X | (PriestleySpectrum.indicator ∘ evalPriestleySpectrum) x U = false} := by
    convert U.isClopen.compl.isOpen using 1; ext x; simp
  exact continuous_def.mpr fun u _ ↦ isOpen_preimage_bool_of_eq ht hf u

/-- The spatial Priestley evaluation map bundled as a continuous monotone map. -/
@[expose] def evalPriestleyContinuousOrderHom : X →Co PriestleySpectrum (ClopenUpperSet X) :=
  ⟨⟨evalPriestleySpectrum, monotone_evalPriestleySpectrum⟩, continuous_evalPriestleySpectrum⟩
@[simp, grind =] lemma evalPriestleyContinuousOrderHom_apply (x : X) :
    evalPriestleyContinuousOrderHom x = evalPriestleySpectrum x := rfl

/-- Unconditionally on any preordered topological space `X`, `evalPriestleySpectrum` has dense
range in `PriestleySpectrum (ClopenUpperSet X)`. -/
theorem denseRange_evalPriestleySpectrum : DenseRange (evalPriestleySpectrum (X := X)) := by
  rw [DenseRange, PriestleySpectrum.isTopologicalBasis_basicOpen_sdiff.dense_iff]
  rintro _ ⟨U, V, rfl⟩ ⟨P, hP⟩
  have hnotle : ¬ U ≤ V := fun hUV ↦ hP.2 (P.mem_of_le hUV hP.1)
  have hex : ∃ x : X, x ∈ (U : Set X) \ V := by
    by_contra hno
    exact hnotle fun x hxU ↦ Classical.not_not.mp fun hxV ↦ hno ⟨x, hxU, hxV⟩
  obtain ⟨x, hxU, hxV⟩ := hex; exact ⟨evalPriestleySpectrum x, ⟨hxU, hxV⟩, x, rfl⟩

@[simp, grind =] theorem comap_comap_evalPriestleySpectrum (f : X →Co Y) (x : X) :
    PriestleySpectrum.comap (ClopenUpperSet.comap f) (evalPriestleySpectrum x) =
      evalPriestleySpectrum (f x) := PriestleySpectrum.ext fun _ ↦ Iff.rfl

@[simp, grind =] theorem evalPriestleySpectrum_le_iff [PriestleySpace X] {x y : X} :
    evalPriestleySpectrum x ≤ evalPriestleySpectrum y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun hxy ↦ monotone_evalPriestleySpectrum hxy⟩
  by_contra hnot
  obtain ⟨U, hUcl, hUup, hxU, hyU⟩ := exists_isClopen_upper_of_not_le hnot
  exact hyU (@h (ClopenUpperSet.ofIsClopen U hUcl hUup) hxU)

/-- On any compact preordered topological space `X`, `evalPriestleySpectrum` is surjective. -/
theorem evalPriestleySpectrum_surjective [CompactSpace X] :
    Function.Surjective (evalPriestleySpectrum (X := X)) := by
  intro P
  have hclosed : IsClosed (Set.range (evalPriestleySpectrum (X := X))) :=
    (isCompact_range continuous_evalPriestleySpectrum).isClosed
  have huniv : Set.range (evalPriestleySpectrum (X := X)) = Set.univ := by
    rw [← hclosed.closure_eq, denseRange_evalPriestleySpectrum.closure_eq]
  change P ∈ Set.range (evalPriestleySpectrum (X := X)); rw [huniv]; exact Set.mem_univ P
end PreorderEval

section PartialOrderEval
variable {X Y : Type*} [PartialOrder X] [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y]

theorem evalPriestleySpectrum_injective [PriestleySpace X] :
    Function.Injective (evalPriestleySpectrum (X := X)) :=
  fun _ _ h ↦ le_antisymm (evalPriestleySpectrum_le_iff.mp h.le)
    (evalPriestleySpectrum_le_iff.mp h.ge)
theorem evalPriestleySpectrum_bijective [CompactSpace X] [PriestleySpace X] :
    Function.Bijective (evalPriestleySpectrum (X := X)) :=
  ⟨evalPriestleySpectrum_injective, evalPriestleySpectrum_surjective⟩

variable (X) in
/-- Spatial Priestley representation (order component). -/
@[expose] noncomputable def evalPriestleyOrderIso [CompactSpace X] [PriestleySpace X] :
    X ≃o PriestleySpectrum (ClopenUpperSet X) where
  toEquiv := Equiv.ofBijective evalPriestleySpectrum evalPriestleySpectrum_bijective
  map_rel_iff' := evalPriestleySpectrum_le_iff

variable (X) in
/-- Spatial Priestley representation (topological component). -/
@[expose] noncomputable def evalPriestleyHomeomorph [CompactSpace X] [PriestleySpace X] :
    X ≃ₜ PriestleySpectrum (ClopenUpperSet X) where
  toEquiv := (evalPriestleyOrderIso X).toEquiv
  continuous_toFun := continuous_evalPriestleySpectrum
  continuous_invFun :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (evalPriestleyOrderIso X).toEquiv)
      continuous_evalPriestleySpectrum

variable (X) in
/-- Spatial Priestley representation: `X ≃ₑ PriestleySpectrum (ClopenUpperSet X)`. -/
@[expose] noncomputable def evalPriestleyIso [CompactSpace X] [PriestleySpace X] :
    X ≃ₑ PriestleySpectrum (ClopenUpperSet X) :=
  ⟨evalPriestleyOrderIso X, continuous_evalPriestleySpectrum,
    (evalPriestleyHomeomorph X).symm.continuous⟩

@[simp, grind =] lemma evalPriestleyOrderIso_apply [CompactSpace X] [PriestleySpace X] (x : X) :
    evalPriestleyOrderIso X x = evalPriestleySpectrum x := rfl
@[simp, grind =] lemma evalPriestleyHomeomorph_apply [CompactSpace X] [PriestleySpace X] (x : X) :
    evalPriestleyHomeomorph X x = evalPriestleySpectrum x := rfl
@[simp, grind =] lemma evalPriestleyIso_apply [CompactSpace X] [PriestleySpace X] (x : X) :
    evalPriestleyIso X x = evalPriestleySpectrum x := rfl
@[simp, grind =] lemma evalPriestleyIso_symm_apply [CompactSpace X] [PriestleySpace X]
    (P : PriestleySpectrum (ClopenUpperSet X)) :
    (evalPriestleyIso X).symm P = (evalPriestleyOrderIso X).symm P := rfl
@[simp, grind =] lemma mem_evalPriestleyOrderIso_symm_iff [CompactSpace X] [PriestleySpace X]
    {P : PriestleySpectrum (ClopenUpperSet X)} {U : ClopenUpperSet X} :
    (evalPriestleyOrderIso X).symm P ∈ U ↔ U ∈ P := by
  rw [← mem_evalPriestleySpectrum_iff, ← evalPriestleyOrderIso_apply, OrderIso.apply_symm_apply]
lemma mem_evalPriestleyIso_symm_iff [CompactSpace X] [PriestleySpace X]
    {P : PriestleySpectrum (ClopenUpperSet X)} {U : ClopenUpperSet X} :
    (evalPriestleyIso X).symm P ∈ U ↔ U ∈ P :=
  mem_evalPriestleyOrderIso_symm_iff
end PartialOrderEval

section ComapEquiv
variable (X : Type*) [Preorder X] [TopologicalSpace X]
  (Y : Type*) [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [PriestleySpace Y]

/-- Contravariant arrow bijection between `X →Co Y` and
`BoundedLatticeHom (ClopenUpperSet Y) (ClopenUpperSet X)` for any preordered topological space `X`
and compact Priestley space `Y`. -/
@[expose] noncomputable def ClopenUpperSet.priestleyComapEquiv :
    (X →Co Y) ≃ BoundedLatticeHom (ClopenUpperSet Y) (ClopenUpperSet X) where
  toFun f := ClopenUpperSet.comap f
  invFun ψ := (evalPriestleyIso Y).symm.toEsakiaHom.toContinuousOrderHom.comp
    ((PriestleySpectrum.comap ψ).comp evalPriestleyContinuousOrderHom)
  left_inv f := ContinuousOrderHom.ext fun x ↦ by
    apply evalPriestleySpectrum_injective
    change evalPriestleySpectrum ((evalPriestleyIso Y).symm
      (PriestleySpectrum.comap (ClopenUpperSet.comap f) (evalPriestleySpectrum x))) = _
    rw [comap_comap_evalPriestleySpectrum, ← evalPriestleyIso_apply, EsakiaIso.apply_symm_apply]
  right_inv ψ := BoundedLatticeHom.ext fun U ↦ SetLike.ext fun x ↦ by
    change (evalPriestleyIso Y).symm (PriestleySpectrum.comap ψ (evalPriestleySpectrum x)) ∈ U ↔
      x ∈ ψ U
    rw [mem_evalPriestleyIso_symm_iff, PriestleySpectrum.mem_comap_iff,
      mem_evalPriestleySpectrum_iff]

@[simp, grind =] lemma ClopenUpperSet.priestleyComapEquiv_apply (f : X →Co Y) :
    ClopenUpperSet.priestleyComapEquiv X Y f = ClopenUpperSet.comap f := rfl
@[simp, grind =] lemma ClopenUpperSet.priestleyComapEquiv_symm_apply
    (ψ : BoundedLatticeHom (ClopenUpperSet Y) (ClopenUpperSet X)) (x : X) :
    (ClopenUpperSet.priestleyComapEquiv X Y).symm ψ x =
      (evalPriestleyIso Y).symm (PriestleySpectrum.comap ψ (evalPriestleySpectrum x)) := rfl
end ComapEquiv
end SpatialPriestleyEvaluation

section PriestleyCategory
/-- The concrete category $\mathsf{Pries}$ of compact partially ordered Priestley spaces. -/
structure PriestleyCat where
  /-- The underlying compact partially ordered Priestley space. -/
  carrier : Type u
  /-- Partial order on `carrier`. -/
  [partialOrder : PartialOrder carrier]
  /-- Topology on `carrier`. -/
  [topSpace : TopologicalSpace carrier]
  [compactSpace : CompactSpace carrier]
  [priestleySpace : PriestleySpace carrier]

namespace PriestleyCat
/-- Coercion of an object of `PriestleyCat.{u}` to its underlying carrier type. -/
instance instCoeSort : CoeSort PriestleyCat.{u} (Type u) := ⟨PriestleyCat.carrier⟩
attribute [coe] PriestleyCat.carrier

/-- Partial order on the underlying space of an object of `PriestleyCat.{u}`. -/
instance instPartialOrder (X : PriestleyCat.{u}) : PartialOrder X.carrier := X.partialOrder
/-- Topology on the underlying space of an object of `PriestleyCat.{u}`. -/
instance instTopologicalSpace (X : PriestleyCat.{u}) : TopologicalSpace X.carrier := X.topSpace
/-- Compactness of the underlying space of an object of `PriestleyCat.{u}`. -/
instance instCompactSpace (X : PriestleyCat.{u}) : CompactSpace X.carrier := X.compactSpace
/-- Priestley separation on the underlying space of an object of `PriestleyCat.{u}`. -/
instance instPriestleySpace (X : PriestleyCat.{u}) : PriestleySpace X.carrier := X.priestleySpace

/-- Bundle a compact partially ordered Priestley space as an object of `PriestleyCat.{u}`. -/
abbrev of (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] : PriestleyCat.{u} := ⟨X⟩
theorem coe_of (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] : (of X : Type u) = X := rfl

/-- Bundled morphisms in `PriestleyCat.{u}` wrapping `X →Co Y`. -/
@[ext] structure Hom (X Y : PriestleyCat.{u}) where
  /-- The underlying continuous monotone map `X →Co Y`. -/
  hom' : X →Co Y

/-- Category structure on `PriestleyCat.{u}`. -/
instance instCategory : Category PriestleyCat.{u} where
  Hom X Y := Hom X Y; id X := ⟨ContinuousOrderHom.id X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- Concrete category structure on `PriestleyCat.{u}` via `· →Co ·`. -/
instance instConcreteCategory : ConcreteCategory PriestleyCat.{u} (· →Co ·) where
  hom := Hom.hom'; ofHom := Hom.mk
/-- Underlying continuous monotone map `X →Co Y` of a morphism in `PriestleyCat.{u}`. -/
abbrev Hom.hom {X Y : PriestleyCat.{u}} (f : Hom X Y) : X →Co Y :=
  ConcreteCategory.hom (C := PriestleyCat.{u}) f

section Morphisms
variable {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X]
  [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [PriestleySpace Y]
/-- Bundle a continuous monotone map `X →Co Y` as a morphism in `PriestleyCat.{u}`. -/
abbrev ofHom (f : X →Co Y) : of X ⟶ of Y := ConcreteCategory.ofHom (C := PriestleyCat.{u}) f
lemma hom_ofHom (f : X →Co Y) : (ofHom f).hom = f := rfl
lemma ofHom_apply (f : X →Co Y) (x : X) : (ofHom f) x = f x := rfl
end Morphisms

@[ext] lemma ext {X Y : PriestleyCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w
@[ext] lemma hom_ext {X Y : PriestleyCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf
lemma hom_id {X : PriestleyCat.{u}} : (𝟙 X : X ⟶ X).hom = ContinuousOrderHom.id X := rfl
lemma hom_comp {X Y Z : PriestleyCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
/-- Default inhabitant of `PriestleyCat.{u}` given by `PUnit`. -/
instance instInhabited : Inhabited PriestleyCat.{u} := ⟨of PUnit⟩

/-- Categorical isomorphism in `PriestleyCat.{u}` induced by an order-homeomorphism `X ≃ₑ Y`. -/
@[expose] def Iso.mk {X Y : PriestleyCat.{u}} (e : X ≃ₑ Y) : X ≅ Y where
  hom := ofHom e.toEsakiaHom.toContinuousOrderHom
  inv := ofHom e.symm.toEsakiaHom.toContinuousOrderHom
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x; inv_hom_id := ext fun y ↦ e.apply_symm_apply y
@[simp] lemma Iso.mk_hom {X Y : PriestleyCat.{u}} (e : X ≃ₑ Y) :
    (Iso.mk e).hom = ofHom e.toEsakiaHom.toContinuousOrderHom := rfl
@[simp] lemma Iso.mk_inv {X Y : PriestleyCat.{u}} (e : X ≃ₑ Y) :
    (Iso.mk e).inv = ofHom e.symm.toEsakiaHom.toContinuousOrderHom := rfl

/-- Contravariant clopen-upset functor `PriestleyCat.{u} ⥤ BddDistLat.{u}ᵒᵖ`. -/
@[expose] def toBddDistLatOp : PriestleyCat.{u} ⥤ BddDistLat.{u}ᵒᵖ where
  obj X := Opposite.op (BddDistLat.of (ClopenUpperSet X))
  map f := (BddDistLat.ofHom (ClopenUpperSet.comap f.hom)).op
  map_id _ := Quiver.Hom.unop_inj (BddDistLat.hom_ext ClopenUpperSet.comap_id)
  map_comp _ _ := Quiver.Hom.unop_inj (BddDistLat.hom_ext (ClopenUpperSet.comap_comp _ _))
@[simp] lemma toBddDistLatOp_obj (X : PriestleyCat.{u}) :
    toBddDistLatOp.obj X = Opposite.op (BddDistLat.of (ClopenUpperSet X)) := rfl
@[simp] lemma toBddDistLatOp_map {X Y : PriestleyCat.{u}} (f : X ⟶ Y) :
    toBddDistLatOp.map f = (BddDistLat.ofHom (ClopenUpperSet.comap f.hom)).op := rfl
end PriestleyCat

/-- Contravariant Priestley-spectrum functor `BddDistLat.{u}ᵒᵖ ⥤ PriestleyCat.{u}`. -/
@[expose] noncomputable def BddDistLat.toPriestleyCat : BddDistLat.{u}ᵒᵖ ⥤ PriestleyCat.{u} where
  obj D := PriestleyCat.of (PriestleySpectrum D.unop)
  map f := PriestleyCat.ofHom (PriestleySpectrum.comap f.unop.hom)
  map_id _ := PriestleyCat.hom_ext PriestleySpectrum.comap_id
  map_comp _ _ := PriestleyCat.hom_ext (PriestleySpectrum.comap_comp _ _)
@[simp] lemma BddDistLat.toPriestleyCat_obj (D : BddDistLat.{u}ᵒᵖ) :
    BddDistLat.toPriestleyCat.obj D = PriestleyCat.of (PriestleySpectrum D.unop) := rfl
@[simp] lemma BddDistLat.toPriestleyCat_map {D₁ D₂ : BddDistLat.{u}ᵒᵖ} (f : D₁ ⟶ D₂) :
    BddDistLat.toPriestleyCat.map f = PriestleyCat.ofHom (PriestleySpectrum.comap f.unop.hom) :=
  rfl

/-- Categorical Priestley duality: `PriestleyCat.{u} ≌ BddDistLat.{u}ᵒᵖ`. -/
noncomputable def priestleyDuality : PriestleyCat.{u} ≌ BddDistLat.{u}ᵒᵖ where
  functor := PriestleyCat.toBddDistLatOp
  inverse := BddDistLat.toPriestleyCat
  unitIso := NatIso.ofComponents
    (fun X ↦ PriestleyCat.Iso.mk (evalPriestleyIso X))
    (fun {X Y} f ↦ PriestleyCat.ext fun x ↦ (comap_comap_evalPriestleySpectrum f.hom x).symm)
  counitIso := NatIso.ofComponents
    (fun D ↦ (BddDistLat.Iso.mk (PriestleySpectrum.clopenUpperSetOrderIso D.unop)).op)
    (fun {D₁ D₂} f ↦ Quiver.Hom.unop_inj <| BddDistLat.ext fun a ↦ by
      let a' : D₂.unop := a
      change ClopenUpperSet.comap (PriestleySpectrum.comap f.unop.hom)
          (PriestleySpectrum.clopenUpperSetOrderIso D₂.unop a') =
        PriestleySpectrum.clopenUpperSetOrderIso D₁.unop (f.unop.hom a')
      exact PriestleySpectrum.comap_clopenUpperSetOrderIso f.unop.hom a')
  functor_unitIso_comp X := Quiver.Hom.unop_inj <| BddDistLat.ext fun U ↦ by
    let U' : ClopenUpperSet X := U
    change ClopenUpperSet.comap (evalPriestleyIso X).toEsakiaHom.toContinuousOrderHom
      (PriestleySpectrum.clopenUpperSetOrderIso (ClopenUpperSet X) U') = U'
    apply SetLike.ext; intro _; rfl
end PriestleyCategory

end Papers.arxiv_2512_22042
