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

public import Mathlib.Order.BooleanSubalgebra
public import Papers.arxiv_2512_22042.OrderCompactifications

/-!
# Priestley Order-Compactifications, Priestley Bases, and N-Bases

Formalization of Priestley order-compactifications, the subposet $\mathcal{K}_0(X)$, rings of
upsets, Priestley rings, Priestley bases $\mathfrak{PB}(X)$, the order-isomorphism between
$\mathcal{K}_0(X)$ and $\mathfrak{PB}(X)$, the Boolean basis $\mathcal{B}_Y$, N-bases, and the
characterization of Priestley N-order-compactifications from Section 3 of Rodrigo Nicolau Almeida,
Guram Bezhanishvili, and Nick Bezhanishvili, *Esakia order-compactifications and locally Esakia
spaces* (`arXiv:2512.22042v1`), formalized in Lean under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.22042».IsPriestleyOrderCompactification`,
  `Papers.«arxiv-2512.22042».isPriestleyOrderCompactification_iff_isOrderZeroDimensional`,
  `Papers.«arxiv-2512.22042».exists_isPriestleyOrderCompactification_iff_isOrderZeroDimensional`,
  `Papers.«arxiv-2512.22042».PriestleyOrderCompactification`,
  `Papers.«arxiv-2512.22042».PriestleyOrderCompactification.etaZero`,
  `Papers.«arxiv-2512.22042».PriestleyOrderCompactification.le_etaZero`,
  `Papers.«arxiv-2512.22042».PriestleyCompactificationClass`,
  `Papers.«arxiv-2512.22042».PriestleyCompactificationClass.toOrderCompactificationClass`:
  Priestley order-compactifications, existence equivalence with order-zero-dimensionality,
  largest Priestley order-compactification $\eta_0 X$, and the poset $\mathcal{K}_0(X)$.
- `Papers.«arxiv-2512.22042».IsRingOfUpsets`,
  `Papers.«arxiv-2512.22042».IsPriestleyRing`,
  `Papers.«arxiv-2512.22042».IsPriestleyBasis`,
  `Papers.«arxiv-2512.22042».PriestleyBasis`,
  `Papers.«arxiv-2512.22042».PriestleyBasis.isClopen_mem`,
  `Papers.«arxiv-2512.22042».PriestleyBasis.clopenUpperSetPriestleyBasis`:
  rings of upsets, Priestley rings, Priestley bases $\mathfrak{PB}(X)$, and the largest Priestley
  basis $\mathsf{ClopUp}(X)$.
- `Papers.«arxiv-2512.22042».PriestleyOrderCompactification.priestleyBasis`,
  `Papers.«arxiv-2512.22042».PriestleyOrderCompactification.clopenUpperSetOrderIsoBasis`,
  `Papers.«arxiv-2512.22042».PriestleyBasis.eval`,
  `Papers.«arxiv-2512.22042».PriestleyBasis.compactification`,
  `Papers.«arxiv-2512.22042».priestleyCompactificationClassOrderIsoPriestleyBasis`:
  duality between Priestley order-compactifications and Priestley bases establishing
  $\mathcal{K}_0(X) \cong \mathfrak{PB}(X)$.
- `Papers.«arxiv-2512.22042».PriestleyOrderCompactification.booleanBasis`,
  `Papers.«arxiv-2512.22042».PriestleyOrderCompactification.booleanBasisSet`,
  `Papers.«arxiv-2512.22042».PriestleyBasis.booleanBasisSet`,
  `Papers.«arxiv-2512.22042».PriestleyOrderCompactification.booleanBasisSet_priestleyBasis`,
  `Papers.«arxiv-2512.22042».PriestleyBasis.IsNBasis`,
  `Papers.«arxiv-2512.22042».PriestleyOrderCompactification.isNOrderCompactification_iff_isNBasis`:
  the Boolean basis $\mathcal{B}_Y$, N-bases, and equivalence between N-order-compactifications
  and N-bases.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2512.22042v1`), Section 3
(lines 406–491):
- Definition 3.8 and $\mathcal{K}_0(X), \eta_0 X$ prose (lines 406–416, 489–491):
  `IsPriestleyOrderCompactification`,
  `isPriestleyOrderCompactification_iff_isOrderZeroDimensional`,
  `exists_isPriestleyOrderCompactification_iff_isOrderZeroDimensional`,
  `PriestleyOrderCompactification`, `PriestleyCompactificationClass`,
  `PriestleyCompactificationClass.toOrderCompactificationClass`,
  `PriestleyOrderCompactification.etaZero`, `PriestleyOrderCompactification.le_etaZero`,
  `PriestleyCompactificationClass.instOrderTop`.
- Definition 3.9 (lines 418–424, 489): `IsRingOfUpsets`, `IsPriestleyRing`,
  `IsPriestleyBasis`, `PriestleyBasis`, `PriestleyBasis.isClopen_mem`,
  `PriestleyBasis.clopenUpperSetPriestleyBasis`, `PriestleyBasis.instOrderTop`.
- Theorem 3.10 and Remark 3.11 (lines 428–436):
  `PriestleyOrderCompactification.priestleyBasis`,
  `PriestleyOrderCompactification.clopenUpperSetOrderIsoBasis`, `PriestleyBasis.eval`,
  `PriestleyBasis.compactification`, `PriestleyBasis.priestleyBasis_compactification`,
  `PriestleyOrderCompactification.nonempty_compactification_priestleyBasis_equiv`,
  `priestleyCompactificationClassOrderIsoPriestleyBasis`,
  `PriestleyOrderCompactification.priestleyBasis_etaZero`.
- Boolean basis $\mathcal{B}_Y$, Definition 3.12, Theorem 3.13, and Remark 3.14
  (lines 438–485): `PriestleyOrderCompactification.booleanBasis`,
  `PriestleyOrderCompactification.booleanBasisSet`, `PriestleyBasis.booleanBasisSet`,
  `PriestleyOrderCompactification.booleanBasisSet_priestleyBasis`, `PriestleyBasis.IsNBasis`,
  `PriestleyOrderCompactification.priestleyBasis_isNBasis_iff`,
  `PriestleyOrderCompactification.isNOrderCompactification_iff_isNBasis`.
-/

public section

namespace Papers.arxiv_2512_22042

open Set TopologicalSpace Topology
open scoped EsakiaIso

universe u

private lemma isOpen_preimage_bool_of_eq {α : Type*} [TopologicalSpace α] {φ : α → Bool}
    (ht : IsOpen {x | φ x = true}) (hf : IsOpen {x | φ x = false}) (u : Set Bool) :
    IsOpen (φ ⁻¹' u) := by
  classical
  have hu : φ ⁻¹' u = (if true ∈ u then {x | φ x = true} else ∅) ∪
      (if false ∈ u then {x | φ x = false} else ∅) := by ext x; cases h : φ x <;> simp [h]
  exact hu ▸ IsOpen.union (by split_ifs; exacts [ht, isOpen_empty])
    (by split_ifs; exacts [hf, isOpen_empty])

/-- Order-homeomorphism between Priestley spectra induced contravariantly by an order isomorphism
of bounded distributive lattices. -/
@[expose] noncomputable def PriestleySpectrum.equivOfOrderIso {D₁ D₂ : Type*}
    [DistribLattice D₁] [BoundedOrder D₁] [DistribLattice D₂] [BoundedOrder D₂]
    (e : D₁ ≃o D₂) :
    PriestleySpectrum D₂ ≃ₑ PriestleySpectrum D₁ where
  toFun := PriestleySpectrum.comap (e : BoundedLatticeHom D₁ D₂)
  invFun := PriestleySpectrum.comap (e.symm : BoundedLatticeHom D₂ D₁)
  left_inv P := PriestleySpectrum.ext fun a ↦ by simp
  right_inv P := PriestleySpectrum.ext fun a ↦ by simp
  map_rel_iff' {P Q} := by
    refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ h ha⟩
    have ha' : e.symm a ∈ PriestleySpectrum.comap (e : BoundedLatticeHom D₁ D₂) P := by
      change e (e.symm a) ∈ P
      simpa using ha
    have hq : e (e.symm a) ∈ Q := h ha'
    simpa using hq
  continuous_toFun := map_continuous (PriestleySpectrum.comap (e : BoundedLatticeHom D₁ D₂))
  continuous_invFun :=
    map_continuous (PriestleySpectrum.comap (e.symm : BoundedLatticeHom D₂ D₁))

/-! ### 1. Priestley order-compactifications, $\mathcal{K}_0(X)$, and $\eta_0 X$ -/

section PriestleyCompactifications

/-- A map `e : X → Y` between partially ordered topological spaces is a *Priestley
order-compactification* of `X` if it is an order-compactification and `Y` satisfies the Priestley
separation axiom (equivalently, `Y` is order-zero-dimensional). -/
@[expose] def IsPriestleyOrderCompactification {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (e : X → Y) : Prop :=
  IsOrderCompactification e ∧ PriestleySpace Y

/-- Definitional unfolding of `IsPriestleyOrderCompactification`. -/
lemma isPriestleyOrderCompactification_def {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (e : X → Y) :
    IsPriestleyOrderCompactification e = (IsOrderCompactification e ∧ PriestleySpace Y) := rfl

/-- Membership characterization of `IsPriestleyOrderCompactification`. -/
@[simp, grind =] theorem isPriestleyOrderCompactification_iff {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y} :
    IsPriestleyOrderCompactification e ↔ IsOrderCompactification e ∧ PriestleySpace Y :=
  Iff.rfl

/-- An order-compactification `e : X → Y` is a Priestley order-compactification if and only if
`Y` is order-zero-dimensional. -/
theorem isPriestleyOrderCompactification_iff_isOrderZeroDimensional {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y} :
    IsPriestleyOrderCompactification e ↔ IsOrderCompactification e ∧ IsOrderZeroDimensional Y :=
  ⟨fun ⟨he, hp⟩ ↦
    ⟨he, @PriestleySpace.instIsOrderZeroDimensional Y _ _ he.compactSpace hp⟩,
   fun ⟨he, ho⟩ ↦ ⟨he, ho.toPriestleySpace⟩⟩

namespace IsPriestleyOrderCompactification

variable {X Y : Type*} [PartialOrder X] [TopologicalSpace X] [PartialOrder Y]
  [TopologicalSpace Y] {e : X → Y}

/-- Underlying order-compactification property of a Priestley order-compactification. -/
protected theorem isOrderCompactification (he : IsPriestleyOrderCompactification e) :
    IsOrderCompactification e := he.1

/-- The codomain of a Priestley order-compactification satisfies the Priestley separation axiom. -/
protected theorem priestleySpace (he : IsPriestleyOrderCompactification e) :
    PriestleySpace Y := he.2

/-- The codomain of a Priestley order-compactification is compact. -/
protected theorem compactSpace (he : IsPriestleyOrderCompactification e) : CompactSpace Y :=
  he.1.compactSpace

/-- The codomain of a Priestley order-compactification has order-closed topology. -/
protected theorem orderClosedTopology (he : IsPriestleyOrderCompactification e) :
    OrderClosedTopology Y := he.1.orderClosedTopology

/-- A Priestley order-compactification map is a topological order-embedding. -/
protected theorem isTopOrderEmbedding (he : IsPriestleyOrderCompactification e) :
    IsTopOrderEmbedding e := he.1.isTopOrderEmbedding

/-- A Priestley order-compactification map has dense range. -/
protected theorem denseRange (he : IsPriestleyOrderCompactification e) : DenseRange e :=
  he.1.denseRange

/-- The codomain of a Priestley order-compactification is a compact Priestley space. -/
protected theorem isPriestleySpace (he : IsPriestleyOrderCompactification e) :
    IsPriestleySpace Y := ⟨he.compactSpace, he.priestleySpace⟩

/-- The codomain of a Priestley order-compactification is order-zero-dimensional. -/
protected theorem isOrderZeroDimensional (he : IsPriestleyOrderCompactification e) :
    IsOrderZeroDimensional Y :=
  (isPriestleyOrderCompactification_iff_isOrderZeroDimensional.mp he).2

/-- Any space admitting a Priestley order-compactification is order-zero-dimensional. -/
theorem isOrderZeroDimensional_domain (he : IsPriestleyOrderCompactification e) :
    IsOrderZeroDimensional X :=
  have : IsOrderZeroDimensional Y := he.isOrderZeroDimensional
  he.isTopOrderEmbedding.isOrderZeroDimensional

end IsPriestleyOrderCompactification

/-- A partially ordered topological space `X` admits a Priestley order-compactification if and
only if `X` is order-zero-dimensional. -/
theorem exists_isPriestleyOrderCompactification_iff_isOrderZeroDimensional {X : Type u}
    [PartialOrder X] [TopologicalSpace X] :
    (∃ (Y : Type u) (_ : PartialOrder Y) (_ : TopologicalSpace Y) (e : X → Y),
      IsPriestleyOrderCompactification e) ↔ IsOrderZeroDimensional X := by
  refine ⟨fun ⟨_, _, _, _, he⟩ ↦ he.isOrderZeroDimensional_domain, fun hX ↦ ?_⟩
  refine ⟨PriestleySpectrum (ClopenUpperSet X), inferInstance, inferInstance,
    evalPriestleySpectrum, ?_⟩
  exact ⟨(OrderCompactification.banaschewskiPriestley X).isOrderCompactification_emb,
    inferInstance⟩

/-- Bundled same-universe Priestley order-compactification $(Y, e)$ of `X : Type u`. -/
structure PriestleyOrderCompactification (X : Type u) [PartialOrder X] [TopologicalSpace X]
    extends OrderCompactification X where
  /-- Priestley separation property of the compactification space `carrier`. -/
  [priestleySpace : PriestleySpace carrier]

namespace PriestleyOrderCompactification

section Core

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

/-- Coercion of a bundled Priestley order-compactification to its carrier space. -/
instance instCoeSort : CoeSort (PriestleyOrderCompactification X) (Type u) :=
  ⟨fun C ↦ C.toOrderCompactification.carrier⟩

/-- `PriestleySpace` structure on the carrier of a `PriestleyOrderCompactification X`. -/
instance instPriestleySpaceCarrier (C : PriestleyOrderCompactification X) :
    PriestleySpace C.toOrderCompactification.carrier :=
  C.priestleySpace

/-- Every bundled Priestley order-compactification carrier is order-zero-dimensional. -/
instance instIsOrderZeroDimensional (C : PriestleyOrderCompactification X) :
    IsOrderZeroDimensional C :=
  PriestleySpace.instIsOrderZeroDimensional

/-- Injectivity of forgetting `priestleySpace` on `PriestleyOrderCompactification X`. -/
theorem toOrderCompactification_injective :
    Function.Injective (toOrderCompactification (X := X)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

/-- Bundle an `OrderCompactification X` whose carrier satisfies `PriestleySpace` as a
`PriestleyOrderCompactification X`. -/
@[expose] def ofOrderCompactification (C : OrderCompactification X) [PriestleySpace C] :
    PriestleyOrderCompactification X :=
  ⟨C⟩

@[simp, grind =] lemma toOrderCompactification_ofOrderCompactification
    (C : OrderCompactification X) [PriestleySpace C] :
    (ofOrderCompactification C).toOrderCompactification = C := rfl

/-- Every bundled `PriestleyOrderCompactification X` satisfies
`IsPriestleyOrderCompactification` on its embedding. -/
theorem isPriestleyOrderCompactification_emb (C : PriestleyOrderCompactification X) :
    IsPriestleyOrderCompactification C.emb :=
  ⟨C.toOrderCompactification.isOrderCompactification_emb, C.priestleySpace⟩

/-- The base space `X` of any `PriestleyOrderCompactification X` is order-zero-dimensional. -/
theorem isOrderZeroDimensional_domain (C : PriestleyOrderCompactification X) :
    IsOrderZeroDimensional X :=
  C.isPriestleyOrderCompactification_emb.isOrderZeroDimensional_domain

/-- The induced dominance preorder on Priestley order-compactifications of `X`. -/
instance instPreorder : Preorder (PriestleyOrderCompactification X) :=
  Preorder.lift toOrderCompactification

/-- Dominance between Priestley order-compactifications reduces to dominance of their underlying
order-compactifications. -/
@[grind =] theorem le_iff {C₁ C₂ : PriestleyOrderCompactification X} :
    C₁ ≤ C₂ ↔ C₁.toOrderCompactification ≤ C₂.toOrderCompactification := Iff.rfl

/-- Dominance `C₁ ≤ C₂` holds if and only if there exists a compactification morphism
`C₂ → C₁`. -/
theorem le_iff_nonempty_hom {C₁ C₂ : PriestleyOrderCompactification X} :
    C₁ ≤ C₂ ↔ Nonempty (C₂.toOrderCompactification.Hom C₁.toOrderCompactification) := Iff.rfl

end Core

/-- The largest Priestley order-compactification
$\eta_0 X = \mathsf{Spec}(\mathsf{ClopUp}(X))$ of an order-zero-dimensional space `X`. -/
@[expose] noncomputable def etaZero (X : Type u) [PartialOrder X] [TopologicalSpace X]
    [IsOrderZeroDimensional X] : PriestleyOrderCompactification X where
  toOrderCompactification := OrderCompactification.banaschewskiPriestley X
  priestleySpace :=
    show PriestleySpace (PriestleySpectrum (ClopenUpperSet X)) from inferInstance

@[simp, grind =] lemma toOrderCompactification_etaZero (X : Type u) [PartialOrder X]
    [TopologicalSpace X] [IsOrderZeroDimensional X] :
    (etaZero X).toOrderCompactification = OrderCompactification.banaschewskiPriestley X := rfl

@[simp, grind =] lemma carrier_etaZero (X : Type u) [PartialOrder X] [TopologicalSpace X]
    [IsOrderZeroDimensional X] :
    (etaZero X : Type u) = PriestleySpectrum (ClopenUpperSet X) := rfl

@[simp, grind =] lemma etaZero_emb_apply (X : Type u) [PartialOrder X] [TopologicalSpace X]
    [IsOrderZeroDimensional X] (x : X) :
    (etaZero X).emb x = evalPriestleySpectrum x := rfl

/-- Universal maximality of $\eta_0 X$: every Priestley order-compactification `C` of an
order-zero-dimensional space `X` satisfies `C ≤ etaZero X`. -/
theorem le_etaZero {X : Type u} [PartialOrder X] [TopologicalSpace X]
    [IsOrderZeroDimensional X] (C : PriestleyOrderCompactification X) :
    C ≤ etaZero X := by
  let ψ : BoundedLatticeHom (ClopenUpperSet C) (ClopenUpperSet X) :=
    ClopenUpperSet.comap C.embContinuousOrderHom
  let f : PriestleySpectrum (ClopenUpperSet X) →Co C :=
    (evalPriestleyIso C).symm.toEsakiaHom.toContinuousOrderHom.comp (PriestleySpectrum.comap ψ)
  refine ⟨OrderCompactification.Hom.mkOfMapEmb f fun x ↦ ?_⟩
  change (evalPriestleyIso C).symm (PriestleySpectrum.comap ψ (evalPriestleySpectrum x)) =
    C.emb x
  have hinv := DFunLike.congr_fun
    ((ClopenUpperSet.priestleyComapEquiv X C).left_inv C.embContinuousOrderHom) x
  simpa [ψ, ClopenUpperSet.priestleyComapEquiv_apply,
    ClopenUpperSet.priestleyComapEquiv_symm_apply] using hinv

end PriestleyOrderCompactification

/-- The poset $\mathcal{K}_0(X)$ of equivalence classes of Priestley order-compactifications of
`X`. -/
@[expose] def PriestleyCompactificationClass (X : Type u) [PartialOrder X] [TopologicalSpace X] :
    Type (u + 1) :=
  Antisymmetrization (PriestleyOrderCompactification X) (· ≤ ·)

namespace PriestleyCompactificationClass

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

/-- Induced partial order on equivalence classes of Priestley order-compactifications of `X`. -/
instance instPartialOrder : PartialOrder (PriestleyCompactificationClass X) :=
  instPartialOrderAntisymmetrization

/-- Equivalence class in $\mathcal{K}_0(X)$ represented by a Priestley order-compactification
`C`. -/
@[expose] def mk (C : PriestleyOrderCompactification X) : PriestleyCompactificationClass X :=
  toAntisymmetrization (· ≤ ·) C

/-- Chosen representative Priestley order-compactification of a class in $\mathcal{K}_0(X)$. -/
@[expose] noncomputable def out (c : PriestleyCompactificationClass X) :
    PriestleyOrderCompactification X :=
  ofAntisymmetrization (· ≤ ·) c

/-- Induction principle on `PriestleyCompactificationClass X`. -/
theorem ind {motive : PriestleyCompactificationClass X → Prop}
    (mk : ∀ C : PriestleyOrderCompactification X, motive (mk C))
    (c : PriestleyCompactificationClass X) :
    motive c := Quotient.inductionOn' c mk

@[simp, grind =] theorem mk_out (c : PriestleyCompactificationClass X) : mk c.out = c :=
  toAntisymmetrization_ofAntisymmetrization (· ≤ ·) c

@[simp, grind =] theorem mk_le_mk_iff {C₁ C₂ : PriestleyOrderCompactification X} :
    mk C₁ ≤ mk C₂ ↔ C₁ ≤ C₂ := Iff.rfl

@[simp, grind =] theorem out_le_out_iff {c₁ c₂ : PriestleyCompactificationClass X} :
    c₁.out ≤ c₂.out ↔ c₁ ≤ c₂ := ofAntisymmetrization_le_ofAntisymmetrization_iff

@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : PriestleyOrderCompactification X} :
    mk C₁ = mk C₂ ↔ Nonempty (C₁.toOrderCompactification.Equiv C₂.toOrderCompactification) :=
  (toAntisymmetrization_eq (· ≤ ·) C₁ C₂).trans
    OrderCompactification.le_antisymm_iff_nonempty_equiv

/-- Canonical order-embedding of $\mathcal{K}_0(X)$ into $\mathcal{K}(X)$. -/
@[expose] def toOrderCompactificationClass :
    PriestleyCompactificationClass X ↪o OrderCompactificationClass X where
  toFun c := Quotient.liftOn' c
    (fun C : PriestleyOrderCompactification X ↦
      OrderCompactificationClass.mk C.toOrderCompactification)
    fun _ _ h ↦ Quotient.sound' h
  inj' := by
    intro c₁ c₂ h
    induction c₁ using ind with | mk C₁ =>
    induction c₂ using ind with | mk C₂ =>
    change OrderCompactificationClass.mk C₁.toOrderCompactification =
      OrderCompactificationClass.mk C₂.toOrderCompactification at h
    exact mk_eq_mk_iff.mpr (OrderCompactificationClass.mk_eq_mk_iff.mp h)
  map_rel_iff' {c₁ c₂} := by
    induction c₁ using ind with | mk C₁ =>
    induction c₂ using ind with | mk C₂ =>
    rfl

@[simp, grind =] theorem toOrderCompactificationClass_mk
    (C : PriestleyOrderCompactification X) :
    toOrderCompactificationClass (mk C) =
      OrderCompactificationClass.mk C.toOrderCompactification := rfl

/-- The image of $\mathcal{K}_0(X)$ in $\mathcal{K}(X)$ consists precisely of those equivalence
classes whose representative compactification is a Priestley space. -/
theorem range_toOrderCompactificationClass :
    Set.range (toOrderCompactificationClass (X := X)) =
      {c : OrderCompactificationClass X | PriestleySpace c.out} := by
  ext c
  refine ⟨?_, ?_⟩
  · rintro ⟨c₀, rfl⟩
    induction c₀ using ind with | mk C =>
    rw [toOrderCompactificationClass_mk]
    have heq : OrderCompactificationClass.mk
        (OrderCompactificationClass.mk C.toOrderCompactification).out =
        OrderCompactificationClass.mk C.toOrderCompactification :=
      OrderCompactificationClass.mk_out _
    obtain ⟨e⟩ := OrderCompactificationClass.mk_eq_mk_iff.mp heq
    exact (isTopOrderEmbedding_esakiaIso e.toEsakiaIso).priestleySpace
  · intro hc
    refine ⟨mk (@PriestleyOrderCompactification.ofOrderCompactification X _ _ c.out hc), ?_⟩
    exact OrderCompactificationClass.mk_out c

/-- Top element of $\mathcal{K}_0(X)$ induced by $\eta_0 X$ when `X` is
order-zero-dimensional. -/
noncomputable instance instOrderTop [IsOrderZeroDimensional X] :
    OrderTop (PriestleyCompactificationClass X) where
  top := mk (PriestleyOrderCompactification.etaZero X)
  le_top c := by
    induction c using ind with | mk C =>
    exact PriestleyOrderCompactification.le_etaZero C

/-- Explicit identification of `⊤` in $\mathcal{K}_0(X)$ as the class of $\eta_0 X$. -/
theorem top_eq_mk_etaZero [IsOrderZeroDimensional X] :
    (⊤ : PriestleyCompactificationClass X) = mk (PriestleyOrderCompactification.etaZero X) :=
  rfl

end PriestleyCompactificationClass

end PriestleyCompactifications

/-! ### 2. Rings of upsets, Priestley rings, and Priestley bases $\mathfrak{PB}(X)$ -/

section PriestleyBasesDef

/-- A collection `R : Set (Upset X)` is a *ring of upsets* of `X` if it contains `⊥` and `⊤` and
is closed under finite joins (`⊔`) and meets (`⊓`). -/
@[expose] def IsRingOfUpsets {X : Type*} [Preorder X] (R : Set (Upset X)) : Prop :=
  ⊥ ∈ R ∧ ⊤ ∈ R ∧ (∀ ⦃U V : Upset X⦄, U ∈ R → V ∈ R → U ⊔ V ∈ R) ∧
    (∀ ⦃U V : Upset X⦄, U ∈ R → V ∈ R → U ⊓ V ∈ R)

/-- Definitional unfolding of `IsRingOfUpsets`. -/
lemma isRingOfUpsets_def {X : Type*} [Preorder X] (R : Set (Upset X)) :
    IsRingOfUpsets R =
      (⊥ ∈ R ∧ ⊤ ∈ R ∧ (∀ ⦃U V : Upset X⦄, U ∈ R → V ∈ R → U ⊔ V ∈ R) ∧
        (∀ ⦃U V : Upset X⦄, U ∈ R → V ∈ R → U ⊓ V ∈ R)) := rfl

/-- Equivalence characterizing `IsRingOfUpsets`. -/
@[simp, grind =] theorem isRingOfUpsets_iff {X : Type*} [Preorder X] {R : Set (Upset X)} :
    IsRingOfUpsets R ↔
      ⊥ ∈ R ∧ ⊤ ∈ R ∧ (∀ ⦃U V : Upset X⦄, U ∈ R → V ∈ R → U ⊔ V ∈ R) ∧
        (∀ ⦃U V : Upset X⦄, U ∈ R → V ∈ R → U ⊓ V ∈ R) := Iff.rfl

namespace IsRingOfUpsets

variable {X : Type*} [Preorder X] {R : Set (Upset X)}

/-- The empty upset `⊥` belongs to any ring of upsets. -/
theorem bot_mem (hR : IsRingOfUpsets R) : (⊥ : Upset X) ∈ R := hR.1

/-- The full upset `⊤` belongs to any ring of upsets. -/
theorem top_mem (hR : IsRingOfUpsets R) : (⊤ : Upset X) ∈ R := hR.2.1

/-- Rings of upsets are closed under binary joins. -/
theorem sup_mem (hR : IsRingOfUpsets R) {U V : Upset X} (hU : U ∈ R) (hV : V ∈ R) :
    U ⊔ V ∈ R := hR.2.2.1 hU hV

/-- Rings of upsets are closed under binary meets. -/
theorem inf_mem (hR : IsRingOfUpsets R) {U V : Upset X} (hU : U ∈ R) (hV : V ∈ R) :
    U ⊓ V ∈ R := hR.2.2.2 hU hV

/-- Rings of upsets are closed under finite joins indexed by any `Finset`. -/
theorem finsetSup_mem (hR : IsRingOfUpsets R) {ι : Type*} (s : Finset ι) (f : ι → Upset X)
    (hf : ∀ i ∈ s, f i ∈ R) : s.sup f ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hR.bot_mem
  | insert i s hi ih =>
    rw [Finset.sup_insert]
    exact hR.sup_mem (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Rings of upsets are closed under finite meets indexed by any `Finset`. -/
theorem finsetInf_mem (hR : IsRingOfUpsets R) {ι : Type*} (s : Finset ι) (f : ι → Upset X)
    (hf : ∀ i ∈ s, f i ∈ R) : s.inf f ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hR.top_mem
  | insert i s hi ih =>
    rw [Finset.inf_insert]
    exact hR.inf_mem (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- View a ring of upsets as a `Sublattice (Upset X)`. -/
def toSublattice (hR : IsRingOfUpsets R) : Sublattice (Upset X) where
  carrier := R
  supClosed' _ hU _ hV := hR.sup_mem hU hV
  infClosed' _ hU _ hV := hR.inf_mem hU hV

/-- Induced `DistribLattice` structure on the subtype `{U : Upset X // U ∈ R}` of a ring of
upsets. -/
@[expose, instance_reducible]
def distribLattice (hR : IsRingOfUpsets R) : DistribLattice R :=
  let _ : Max R := ⟨fun U V ↦ ⟨U.1 ⊔ V.1, hR.sup_mem U.2 V.2⟩⟩
  let _ : Min R := ⟨fun U V ↦ ⟨U.1 ⊓ V.1, hR.inf_mem U.2 V.2⟩⟩
  let dl := Subtype.coe_injective.distribLattice ((↑) : R → Upset X) .rfl .rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  { dl with
    toPartialOrder := inferInstance
    le_sup_left := dl.le_sup_left
    le_sup_right := dl.le_sup_right
    sup_le := dl.sup_le
    inf_le_left := dl.inf_le_left
    inf_le_right := dl.inf_le_right
    le_inf := dl.le_inf }

/-- Induced `BoundedOrder` structure on the subtype `{U : Upset X // U ∈ R}` of a ring of
upsets. -/
@[expose, instance_reducible]
def boundedOrder (hR : IsRingOfUpsets R) : BoundedOrder R :=
  let _ : Top R := ⟨⟨⊤, hR.top_mem⟩⟩
  let _ : Bot R := ⟨⟨⊥, hR.bot_mem⟩⟩
  BoundedOrder.lift ((↑) : R → Upset X) (fun _ _ ↦ id) rfl rfl

end IsRingOfUpsets

/-- A ring of upsets `R : Set (Upset X)` is a *Priestley ring* if whenever `¬ x ≤ y`, there is
`U ∈ R` with `x ∈ U` and `y ∉ U`. -/
@[expose] def IsPriestleyRing {X : Type*} [Preorder X] (R : Set (Upset X)) : Prop :=
  IsRingOfUpsets R ∧ ∀ ⦃x y : X⦄, ¬ x ≤ y → ∃ U ∈ R, x ∈ U ∧ y ∉ U

/-- Definitional unfolding of `IsPriestleyRing`. -/
lemma isPriestleyRing_def {X : Type*} [Preorder X] (R : Set (Upset X)) :
    IsPriestleyRing R =
      (IsRingOfUpsets R ∧ ∀ ⦃x y : X⦄, ¬ x ≤ y → ∃ U ∈ R, x ∈ U ∧ y ∉ U) := rfl

/-- Equivalence characterizing `IsPriestleyRing`. -/
@[simp, grind =] theorem isPriestleyRing_iff {X : Type*} [Preorder X] {R : Set (Upset X)} :
    IsPriestleyRing R ↔ IsRingOfUpsets R ∧ ∀ ⦃x y : X⦄, ¬ x ≤ y → ∃ U ∈ R, x ∈ U ∧ y ∉ U :=
  Iff.rfl

namespace IsPriestleyRing

variable {X : Type*} [Preorder X] {R : Set (Upset X)}

/-- Underlying ring-of-upsets property of a Priestley ring. -/
theorem toIsRingOfUpsets (hR : IsPriestleyRing R) : IsRingOfUpsets R := hR.1

/-- Point separation for a Priestley ring. -/
theorem exists_mem_notMem_of_not_le (hR : IsPriestleyRing R) {x y : X} (hxy : ¬ x ≤ y) :
    ∃ U ∈ R, x ∈ U ∧ y ∉ U := hR.2 hxy

end IsPriestleyRing

/-- A Priestley ring `R : Set (Upset X)` is a *Priestley basis* for a preordered topological space
`X` if `{W : Set X | ∃ U ∈ R, ∃ V ∈ R, W = (U : Set X) \ V}` is a basis for the topology on `X`.
-/
@[expose] def IsPriestleyBasis {X : Type*} [Preorder X] [TopologicalSpace X] (R : Set (Upset X)) :
    Prop :=
  IsPriestleyRing R ∧ IsTopologicalBasis {W : Set X | ∃ U ∈ R, ∃ V ∈ R, W = (U : Set X) \ V}

/-- Definitional unfolding of `IsPriestleyBasis`. -/
lemma isPriestleyBasis_def {X : Type*} [Preorder X] [TopologicalSpace X] (R : Set (Upset X)) :
    IsPriestleyBasis R =
      (IsPriestleyRing R ∧
        IsTopologicalBasis {W : Set X | ∃ U ∈ R, ∃ V ∈ R, W = (U : Set X) \ V}) := rfl

/-- Equivalence characterizing `IsPriestleyBasis`. -/
@[simp, grind =] theorem isPriestleyBasis_iff {X : Type*} [Preorder X] [TopologicalSpace X]
    {R : Set (Upset X)} :
    IsPriestleyBasis R ↔
      IsPriestleyRing R ∧
        IsTopologicalBasis {W : Set X | ∃ U ∈ R, ∃ V ∈ R, W = (U : Set X) \ V} := Iff.rfl

namespace IsPriestleyBasis

variable {X : Type*} [Preorder X] [TopologicalSpace X] {R : Set (Upset X)}

/-- Underlying Priestley-ring property of a Priestley basis. -/
theorem toIsPriestleyRing (hR : IsPriestleyBasis R) : IsPriestleyRing R := hR.1

/-- Underlying ring-of-upsets property of a Priestley basis. -/
theorem isRingOfUpsets (hR : IsPriestleyBasis R) : IsRingOfUpsets R := hR.1.1

/-- The differences `(U : Set X) \ V` with `U, V ∈ R` form a topological basis for `X`. -/
theorem isTopologicalBasis (hR : IsPriestleyBasis R) :
    IsTopologicalBasis {W : Set X | ∃ U ∈ R, ∃ V ∈ R, W = (U : Set X) \ V} := hR.2

/-- Every upset belonging to a Priestley basis `R` of `X` is clopen in `X`. -/
theorem isClopen_mem (hR : IsPriestleyBasis R) {U : Upset X} (hU : U ∈ R) :
    IsClopen (U : Set X) := by
  have hopen : IsOpen (U : Set X) := by
    refine hR.isTopologicalBasis.isOpen ⟨U, hU, ⊥, hR.isRingOfUpsets.bot_mem, ?_⟩
    simp
  have hcompl : IsOpen (U : Set X)ᶜ := by
    refine hR.isTopologicalBasis.isOpen ⟨⊤, hR.isRingOfUpsets.top_mem, U, hU, ?_⟩
    simp [Set.compl_eq_univ_sdiff]
  exact ⟨isOpen_compl_iff.mp hcompl, hopen⟩

/-- Any space admitting a Priestley basis satisfies the Priestley separation axiom. -/
theorem priestleySpace (hR : IsPriestleyBasis R) : PriestleySpace X where
  priestley {_ _} hxy := by
    obtain ⟨U, hUR, hxU, hyU⟩ := hR.toIsPriestleyRing.exists_mem_notMem_of_not_le hxy
    exact ⟨U, hR.isClopen_mem hUR, U.upper, hxU, hyU⟩

/-- Any space admitting a Priestley basis is order-zero-dimensional. -/
theorem isOrderZeroDimensional (hR : IsPriestleyBasis R) : IsOrderZeroDimensional X where
  toPriestleySpace := hR.priestleySpace
  isTopologicalBasis_clopenUpperSet_sdiff := by
    refine hR.isTopologicalBasis.of_isOpen_of_subset ?_ ?_
    · rintro _ ⟨U, V, rfl⟩; exact (U.isClopen.diff V.isClopen).isOpen
    · rintro _ ⟨U, hUR, V, hVR, rfl⟩
      exact ⟨ClopenUpperSet.ofIsClopen U (hR.isClopen_mem hUR) U.upper,
        ClopenUpperSet.ofIsClopen V (hR.isClopen_mem hVR) V.upper, rfl⟩

end IsPriestleyBasis

/-- The type $\mathfrak{PB}(X)$ of Priestley bases for a partially ordered topological space
`X`, ordered by inclusion. -/
structure PriestleyBasis (X : Type u) [PartialOrder X] [TopologicalSpace X] where
  /-- The underlying set of upsets of `X`. -/
  carrier : Set (Upset X)
  /-- Proof that `carrier` is a Priestley basis for `X`. -/
  isPriestleyBasis' : IsPriestleyBasis carrier

namespace PriestleyBasis

section Core

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

instance instSetLike : SetLike (PriestleyBasis X) (Upset X) where
  coe R := R.carrier
  coe_injective R₁ R₂ h := by cases R₁; cases R₂; congr

/-- Inclusion partial order on Priestley bases of `X`. -/
instance instPartialOrder : PartialOrder (PriestleyBasis X) :=
  PartialOrder.ofSetLike (PriestleyBasis X)

@[ext] theorem ext {R₁ R₂ : PriestleyBasis X} (h : ∀ U, U ∈ R₁ ↔ U ∈ R₂) : R₁ = R₂ :=
  SetLike.ext h

lemma le_def {R₁ R₂ : PriestleyBasis X} : R₁ ≤ R₂ ↔ (R₁ : Set (Upset X)) ⊆ R₂ := Iff.rfl

lemma le_iff {R₁ R₂ : PriestleyBasis X} : R₁ ≤ R₂ ↔ ∀ ⦃U : Upset X⦄, U ∈ R₁ → U ∈ R₂ := Iff.rfl

@[simp, grind =] lemma coe_mk (s : Set (Upset X)) (hs : IsPriestleyBasis s) :
    ((⟨s, hs⟩ : PriestleyBasis X) : Set (Upset X)) = s := rfl

@[simp, grind =] lemma mem_mk_iff {s : Set (Upset X)} {hs : IsPriestleyBasis s} {U : Upset X} :
    U ∈ (⟨s, hs⟩ : PriestleyBasis X) ↔ U ∈ s := Iff.rfl

/-- Every bundled `PriestleyBasis X` satisfies `IsPriestleyBasis`. -/
theorem isPriestleyBasis (R : PriestleyBasis X) : IsPriestleyBasis (R : Set (Upset X)) :=
  R.isPriestleyBasis'

/-- Every bundled `PriestleyBasis X` is a Priestley ring. -/
theorem isPriestleyRing (R : PriestleyBasis X) : IsPriestleyRing (R : Set (Upset X)) :=
  R.isPriestleyBasis.toIsPriestleyRing

/-- Every bundled `PriestleyBasis X` is a ring of upsets. -/
theorem isRingOfUpsets (R : PriestleyBasis X) : IsRingOfUpsets (R : Set (Upset X)) :=
  R.isPriestleyBasis.isRingOfUpsets

/-- The set differences `(U : Set X) \ V` with `U, V ∈ R` form a topological basis for `X`. -/
theorem isTopologicalBasis (R : PriestleyBasis X) :
    IsTopologicalBasis
      {W : Set X | ∃ U ∈ R, ∃ V ∈ R, W = (U : Set X) \ V} :=
  R.isPriestleyBasis.isTopologicalBasis

/-- The empty upset `⊥` belongs to `R`. -/
@[simp] theorem bot_mem (R : PriestleyBasis X) : (⊥ : Upset X) ∈ R := R.isRingOfUpsets.bot_mem

/-- The full upset `⊤` belongs to `R`. -/
@[simp] theorem top_mem (R : PriestleyBasis X) : (⊤ : Upset X) ∈ R := R.isRingOfUpsets.top_mem

/-- Closure of `R` under binary joins. -/
theorem sup_mem (R : PriestleyBasis X) {U V : Upset X} (hU : U ∈ R) (hV : V ∈ R) :
    U ⊔ V ∈ R := R.isRingOfUpsets.sup_mem hU hV

/-- Closure of `R` under binary meets. -/
theorem inf_mem (R : PriestleyBasis X) {U V : Upset X} (hU : U ∈ R) (hV : V ∈ R) :
    U ⊓ V ∈ R := R.isRingOfUpsets.inf_mem hU hV

/-- Every upset in a Priestley basis `R` is clopen in `X`. -/
theorem isClopen_mem (R : PriestleyBasis X) {U : Upset X} (hU : U ∈ R) :
    IsClopen (U : Set X) := R.isPriestleyBasis.isClopen_mem hU

/-- Any space admitting a bundled Priestley basis satisfies the Priestley separation axiom. -/
theorem priestleySpace (R : PriestleyBasis X) : PriestleySpace X :=
  R.isPriestleyBasis.priestleySpace

/-- Any space admitting a bundled Priestley basis is order-zero-dimensional. -/
theorem isOrderZeroDimensional (R : PriestleyBasis X) : IsOrderZeroDimensional X :=
  R.isPriestleyBasis.isOrderZeroDimensional

/-- Binary join on the lattice subtype `↥R` of a Priestley basis. -/
instance instMaxCoe (R : PriestleyBasis X) : Max R :=
  ⟨fun U V ↦ ⟨U.1 ⊔ V.1, R.sup_mem U.2 V.2⟩⟩

/-- Binary meet on the lattice subtype `↥R` of a Priestley basis. -/
instance instMinCoe (R : PriestleyBasis X) : Min R :=
  ⟨fun U V ↦ ⟨U.1 ⊓ V.1, R.inf_mem U.2 V.2⟩⟩

/-- Top element of the lattice subtype `↥R` of a Priestley basis. -/
instance instTopCoe (R : PriestleyBasis X) : Top R := ⟨⟨⊤, R.top_mem⟩⟩

/-- Bottom element of the lattice subtype `↥R` of a Priestley basis. -/
instance instBotCoe (R : PriestleyBasis X) : Bot R := ⟨⟨⊥, R.bot_mem⟩⟩

/-- Distributive lattice structure on the subtype `↥R` inherited from `Upset X`. -/
instance instDistribLatticeCoe (R : PriestleyBasis X) : DistribLattice R :=
  let dl := Subtype.coe_injective.distribLattice ((↑) : R → Upset X) .rfl .rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  { dl with
    toPartialOrder := inferInstance
    le_sup_left := dl.le_sup_left
    le_sup_right := dl.le_sup_right
    sup_le := dl.sup_le
    inf_le_left := dl.inf_le_left
    inf_le_right := dl.inf_le_right
    le_inf := dl.le_inf }

/-- Bounded order structure on the subtype `↥R` inherited from `Upset X`. -/
instance instBoundedOrderCoe (R : PriestleyBasis X) : BoundedOrder R :=
  BoundedOrder.lift ((↑) : R → Upset X) (fun _ _ ↦ id) rfl rfl

@[simp, norm_cast] lemma val_bot (R : PriestleyBasis X) : ((⊥ : R) : Upset X) = ⊥ := rfl
@[simp, norm_cast] lemma val_top (R : PriestleyBasis X) : ((⊤ : R) : Upset X) = ⊤ := rfl
@[simp, norm_cast] lemma val_sup (R : PriestleyBasis X) (U V : R) :
    ((U ⊔ V : R) : Upset X) = U.1 ⊔ V.1 := rfl
@[simp, norm_cast] lemma val_inf (R : PriestleyBasis X) (U V : R) :
    ((U ⊓ V : R) : Upset X) = U.1 ⊓ V.1 := rfl

@[simp] lemma mk_bot (R : PriestleyBasis X) : (⟨⊥, R.bot_mem⟩ : R) = ⊥ := rfl
@[simp] lemma mk_top (R : PriestleyBasis X) : (⟨⊤, R.top_mem⟩ : R) = ⊤ := rfl
@[simp] lemma mk_sup_mk (R : PriestleyBasis X) {U V : Upset X} (hU : U ∈ R) (hV : V ∈ R) :
    (⟨U, hU⟩ ⊔ ⟨V, hV⟩ : R) = ⟨U ⊔ V, R.sup_mem hU hV⟩ := rfl
@[simp] lemma mk_inf_mk (R : PriestleyBasis X) {U V : Upset X} (hU : U ∈ R) (hV : V ∈ R) :
    (⟨U, hU⟩ ⊓ ⟨V, hV⟩ : R) = ⟨U ⊓ V, R.inf_mem hU hV⟩ := rfl

/-- Canonical embedding of an element of a Priestley basis `R` into `ClopenUpperSet X`. -/
@[expose] def toClopenUpperSet (R : PriestleyBasis X) (U : R) : ClopenUpperSet X :=
  ClopenUpperSet.ofIsClopen U.1 (R.isClopen_mem U.2) U.1.upper

@[simp, grind =] lemma coe_toClopenUpperSet (R : PriestleyBasis X) (U : R) :
    (R.toClopenUpperSet U : Set X) = U.1 := rfl

@[simp, grind =] lemma toClopenUpperSet_le_iff {R : PriestleyBasis X} {U V : R} :
    R.toClopenUpperSet U ≤ R.toClopenUpperSet V ↔ U ≤ V := Iff.rfl

/-- Canonical bounded lattice homomorphism embedding `R` into `ClopenUpperSet X`. -/
@[expose] def toClopenUpperSetHom (R : PriestleyBasis X) :
    BoundedLatticeHom R (ClopenUpperSet X) where
  toFun := R.toClopenUpperSet
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp, grind =] lemma toClopenUpperSetHom_apply (R : PriestleyBasis X) (U : R) :
    R.toClopenUpperSetHom U = R.toClopenUpperSet U := rfl

end Core

section LargestBasis

variable (X : Type u) [PartialOrder X] [TopologicalSpace X] [IsOrderZeroDimensional X]

/-- The largest Priestley basis of an order-zero-dimensional space `X`, consisting of all clopen
upper sets $\mathsf{ClopUp}(X)$. -/
@[expose] def clopenUpperSetPriestleyBasis : PriestleyBasis X where
  carrier := {U : Upset X | IsClopen (U : Set X)}
  isPriestleyBasis' := by
    refine ⟨⟨⟨isClopen_empty, isClopen_univ, fun _ _ hU hV ↦ hU.union hV,
      fun _ _ hU hV ↦ hU.inter hV⟩, fun x y hxy ↦ ?_⟩, ?_⟩
    · obtain ⟨U, hUcl, hUup, hxU, hyU⟩ := exists_isClopen_upper_of_not_le hxy
      exact ⟨⟨U, hUup⟩, hUcl, hxU, hyU⟩
    · convert IsOrderZeroDimensional.isTopologicalBasis_clopenUpperSet_sdiff (X := X) using 1
      ext W
      refine ⟨?_, ?_⟩
      · rintro ⟨U, hU, V, hV, rfl⟩
        exact ⟨ClopenUpperSet.ofIsClopen U hU U.upper,
          ClopenUpperSet.ofIsClopen V hV V.upper, rfl⟩
      · rintro ⟨U, V, rfl⟩
        exact ⟨Upset.ofClopenUpperSet U, U.isClopen, Upset.ofClopenUpperSet V, V.isClopen, rfl⟩

/-- Top element of $\mathfrak{PB}(X)$ given by $\mathsf{ClopUp}(X)$ when `X` is
order-zero-dimensional. -/
instance instOrderTop : OrderTop (PriestleyBasis X) where
  top := clopenUpperSetPriestleyBasis X
  le_top R _ hU := R.isClopen_mem hU

/-- Explicit identification of `⊤` in $\mathfrak{PB}(X)$ as $\mathsf{ClopUp}(X)$. -/
theorem top_eq_clopenUpperSetPriestleyBasis :
    (⊤ : PriestleyBasis X) = clopenUpperSetPriestleyBasis X := rfl

end LargestBasis

@[simp, grind =] theorem mem_clopenUpperSetPriestleyBasis_iff {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [IsOrderZeroDimensional X] {U : Upset X} :
    U ∈ clopenUpperSetPriestleyBasis X ↔ IsClopen (U : Set X) := Iff.rfl

/-- `clopenUpperSetPriestleyBasis X` coincides with the image of `Upset.ofClopenUpperSet`. -/
theorem coe_clopenUpperSetPriestleyBasis_eq_range (X : Type u) [PartialOrder X]
    [TopologicalSpace X] [IsOrderZeroDimensional X] :
    (clopenUpperSetPriestleyBasis X : Set (Upset X)) =
      Set.range (Upset.ofClopenUpperSet (X := X)) := by
  ext U
  refine ⟨fun hU ↦ ⟨ClopenUpperSet.ofIsClopen U hU U.upper, rfl⟩, ?_⟩
  rintro ⟨V, rfl⟩
  exact V.isClopen

end PriestleyBasis

end PriestleyBasesDef

/-! ### 3. Order-isomorphism between $\mathcal{K}_0(X)$ and $\mathfrak{PB}(X)$ -/

section BasisCompactificationIso

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

namespace PriestleyOrderCompactification

/-- The Priestley basis $\mathcal{R}_Y = \{e^{-1}(U) \mid U \in \mathsf{ClopUp}(Y)\}$ associated
with a Priestley order-compactification `(Y, e)` of `X`. -/
@[expose] def priestleyBasis (C : PriestleyOrderCompactification X) : PriestleyBasis X where
  carrier := {U : Upset X | ∃ V : ClopenUpperSet C, (U : Set X) = C.emb ⁻¹' V}
  isPriestleyBasis' := by
    refine ⟨⟨⟨⟨⊥, rfl⟩, ⟨⊤, rfl⟩, ?_, ?_⟩, fun x y hxy ↦ ?_⟩, ?_⟩
    · rintro _ _ ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩
      refine ⟨V₁ ⊔ V₂, ?_⟩
      simp only [Upset.coe_sup, ClopenUpperSet.coe_sup, Set.preimage_union, hV₁, hV₂]
    · rintro _ _ ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩
      refine ⟨V₁ ⊓ V₂, ?_⟩
      simp only [Upset.coe_inf, ClopenUpperSet.coe_inf, Set.preimage_inter, hV₁, hV₂]
    · have hnot : ¬ C.emb x ≤ C.emb y := fun h ↦ hxy (C.isTopOrderEmbedding_emb.map_le_iff.mp h)
      obtain ⟨V, hVcl, hVup, hxV, hyV⟩ := exists_isClopen_upper_of_not_le hnot
      refine ⟨⟨C.emb ⁻¹' V, hVup.preimage C.isTopOrderEmbedding_emb.monotone⟩,
        ⟨ClopenUpperSet.ofIsClopen V hVcl hVup, rfl⟩, hxV, hyV⟩
    · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ ⟨_, ⟨V₁, hV₁⟩, _, ⟨V₂, hV₂⟩, rfl⟩
        rw [hV₁, hV₂]
        exact (V₁.isClopen.diff V₂.isClopen).isOpen.preimage C.isTopOrderEmbedding_emb.continuous
      · intro x O hxO hO
        obtain ⟨O', hO'o, rfl⟩ := C.isTopOrderEmbedding_emb.isInducing.isOpen_iff.mp hO
        obtain ⟨V₁, V₂, hxV, hVO⟩ :=
          IsOrderZeroDimensional.exists_clopenUpperSet_sdiff_of_isOpen hO'o hxO
        let U₁ : Upset X := ⟨C.emb ⁻¹' V₁, V₁.upper.preimage C.isTopOrderEmbedding_emb.monotone⟩
        let U₂ : Upset X := ⟨C.emb ⁻¹' V₂, V₂.upper.preimage C.isTopOrderEmbedding_emb.monotone⟩
        refine ⟨(U₁ : Set X) \ U₂, ⟨U₁, ⟨V₁, rfl⟩, U₂, ⟨V₂, rfl⟩, rfl⟩, hxV, fun z hz ↦ hVO hz⟩

@[simp, grind =] theorem mem_priestleyBasis_iff {C : PriestleyOrderCompactification X}
    {U : Upset X} :
    U ∈ C.priestleyBasis ↔ ∃ V : ClopenUpperSet C, (U : Set X) = C.emb ⁻¹' V := Iff.rfl

/-- Preimages along the dense embedding `C.emb` reflect inclusion of clopen upper sets. -/
theorem preimage_clopenUpperSet_subset_iff_le {C : PriestleyOrderCompactification X}
    {V₁ V₂ : ClopenUpperSet C} :
    C.emb ⁻¹' (V₁ : Set C) ⊆ C.emb ⁻¹' V₂ ↔ V₁ ≤ V₂ := by
  refine ⟨fun h ↦ ?_, fun h _ hx ↦ h hx⟩
  by_contra hnot
  obtain ⟨y, hy₁, hy₂⟩ := Set.not_subset.mp hnot
  obtain ⟨x, hx₁, hx₂⟩ := C.denseRange_emb.exists_mem_open
    (V₁.isClopen.diff V₂.isClopen).isOpen ⟨y, hy₁, hy₂⟩
  exact hx₂ (h hx₁)

/-- Order isomorphism between `ClopenUpperSet C` and `C.priestleyBasis` induced by preimage along
the dense embedding `C.emb`. -/
@[expose] noncomputable def clopenUpperSetOrderIsoBasis (C : PriestleyOrderCompactification X) :
    ClopenUpperSet C ≃o C.priestleyBasis where
  toEquiv := Equiv.ofBijective
    (fun V ↦ ⟨⟨C.emb ⁻¹' V, V.upper.preimage C.isTopOrderEmbedding_emb.monotone⟩, ⟨V, rfl⟩⟩)
    ⟨fun V₁ V₂ h ↦ by
      have heq : C.emb ⁻¹' (V₁ : Set C) = C.emb ⁻¹' V₂ :=
        congrArg (fun U : C.priestleyBasis ↦ (U.1 : Set X)) h
      exact le_antisymm (preimage_clopenUpperSet_subset_iff_le.mp heq.le)
        (preimage_clopenUpperSet_subset_iff_le.mp heq.symm.le),
     fun ⟨_, V, hUV⟩ ↦ ⟨V, Subtype.ext (Upset.ext_iff.mpr (Set.ext_iff.mp hUV.symm))⟩⟩
  map_rel_iff' := preimage_clopenUpperSet_subset_iff_le

@[simp, grind =] lemma coe_clopenUpperSetOrderIsoBasis_apply
    (C : PriestleyOrderCompactification X) (V : ClopenUpperSet C) :
    ((C.clopenUpperSetOrderIsoBasis V).1 : Set X) = C.emb ⁻¹' V := rfl

@[simp, grind =] lemma preimage_clopenUpperSetOrderIsoBasis_symm
    (C : PriestleyOrderCompactification X) (U : C.priestleyBasis) :
    C.emb ⁻¹' (C.clopenUpperSetOrderIsoBasis.symm U : Set C) = (U.1 : Set X) := by
  have h := C.coe_clopenUpperSetOrderIsoBasis_apply (C.clopenUpperSetOrderIsoBasis.symm U)
  rw [OrderIso.apply_symm_apply] at h
  exact h.symm

@[simp, grind =] lemma emb_mem_clopenUpperSetOrderIsoBasis_symm_iff
    (C : PriestleyOrderCompactification X) {U : C.priestleyBasis} {x : X} :
    C.emb x ∈ C.clopenUpperSetOrderIsoBasis.symm U ↔ x ∈ U.1 :=
  Set.ext_iff.mp (C.preimage_clopenUpperSetOrderIsoBasis_symm U) x

end PriestleyOrderCompactification

namespace PriestleyBasis

/-- Canonical evaluation map $x \mapsto \{U \in \mathcal{R} \mid x \in U\}$ into the Priestley
spectrum of a Priestley basis `R`. -/
@[expose] def eval (R : PriestleyBasis X) (x : X) : PriestleySpectrum R where
  toPFilter := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {U : R | x ∈ U.1}) ⟨⊤, trivial⟩
      (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩) (fun hUV hU ↦ hUV hU)
  isPrime' := ⟨⟨fun _ _ hUV hV hU ↦ hV (hUV hU), ⟨⊥, id⟩,
    fun U hU V hV ↦ ⟨U ⊔ V, fun hUV ↦ hUV.elim hU hV, le_sup_left, le_sup_right⟩⟩⟩

@[simp, grind =] lemma mem_eval_iff {R : PriestleyBasis X} {x : X} {U : R} :
    U ∈ R.eval x ↔ x ∈ U.1 := Iff.rfl

@[simp, grind =] lemma preimage_eval_basicOpen (R : PriestleyBasis X) (U : R) :
    R.eval ⁻¹' PriestleySpectrum.basicOpen U = (U.1 : Set X) := rfl

/-- `R.eval` preserves and reflects the partial order on `X`. -/
@[simp, grind =] theorem eval_le_iff (R : PriestleyBasis X) {x y : X} :
    R.eval x ≤ R.eval y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun hxy U hxU ↦ U.1.upper hxy hxU⟩
  by_contra hnot
  obtain ⟨U, hUR, hxU, hyU⟩ := R.isPriestleyRing.exists_mem_notMem_of_not_le hnot
  exact hyU (@h ⟨U, hUR⟩ hxU)

/-- `R.eval` is monotone. -/
theorem monotone_eval (R : PriestleyBasis X) : Monotone R.eval :=
  fun _ _ hxy ↦ R.eval_le_iff.mpr hxy

/-- `R.eval` is continuous into `PriestleySpectrum R`. -/
@[continuity, fun_prop]
theorem continuous_eval (R : PriestleyBasis X) : Continuous R.eval := by
  refine continuous_induced_rng.mpr (continuous_pi fun U : R ↦ ?_)
  have ht : IsOpen {x : X | (PriestleySpectrum.indicator ∘ R.eval) x U = true} := by
    convert (R.isClopen_mem U.2).isOpen using 1; ext x; simp
  have hf : IsOpen {x : X | (PriestleySpectrum.indicator ∘ R.eval) x U = false} := by
    convert (R.isClopen_mem U.2).compl.isOpen using 1; ext x; simp
  exact continuous_def.mpr fun u _ ↦ isOpen_preimage_bool_of_eq ht hf u

/-- `R.eval : X → PriestleySpectrum R` is a topological order-embedding. -/
theorem isTopOrderEmbedding_eval (R : PriestleyBasis X) : IsTopOrderEmbedding R.eval := by
  refine ⟨⟨⟨le_antisymm R.continuous_eval.le_induced
    (TopologicalSpace.le_def.mpr fun W hW ↦ ?_)⟩,
    fun _ _ h ↦ le_antisymm (R.eval_le_iff.mp h.le) (R.eval_le_iff.mp h.ge)⟩,
    fun _ _ ↦ R.eval_le_iff.symm⟩
  rw [isOpen_induced_iff]
  have hcov : ∀ x ∈ W, ∃ U V : R, x ∈ (U.1 : Set X) \ V.1 ∧ (U.1 : Set X) \ V.1 ⊆ W := by
    intro x hx
    obtain ⟨B, ⟨U, hU, V, hV, rfl⟩, hxB, hBW⟩ :=
      R.isTopologicalBasis.exists_subset_of_mem_open hx hW
    exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hxB, hBW⟩
  choose U V hxUV hUVW using fun p : W ↦ hcov p.1 p.2
  refine ⟨⋃ p : W, PriestleySpectrum.basicOpen (U p) \ PriestleySpectrum.basicOpen (V p),
    isOpen_iUnion fun p ↦ ((PriestleySpectrum.isClopen_basicOpen (U p)).diff
      (PriestleySpectrum.isClopen_basicOpen (V p))).isOpen, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_sdiff,
    PriestleySpectrum.mem_basicOpen_iff, mem_eval_iff]
  exact ⟨fun ⟨p, hx⟩ ↦ hUVW p hx, fun hxW ↦ ⟨⟨x, hxW⟩, hxUV ⟨x, hxW⟩⟩⟩

/-- `R.eval` has dense range in `PriestleySpectrum R`. -/
theorem denseRange_eval (R : PriestleyBasis X) : DenseRange R.eval := by
  rw [DenseRange, PriestleySpectrum.isTopologicalBasis_basicOpen_sdiff.dense_iff]
  rintro _ ⟨U, V, rfl⟩ ⟨P, hP⟩
  have hnotle : ¬ U ≤ V := fun hUV ↦ hP.2 (P.mem_of_le hUV hP.1)
  have hex : ∃ x : X, x ∈ (U.1 : Set X) \ V.1 := by
    by_contra hno
    exact hnotle fun x hxU ↦ Classical.not_not.mp fun hxV ↦ hno ⟨x, hxU, hxV⟩
  obtain ⟨x, hxU, hxV⟩ := hex
  exact ⟨R.eval x, ⟨hxU, hxV⟩, x, rfl⟩

/-- The Priestley order-compactification $(\mathsf{Spec}(\mathcal{R}), e)$ associated with a
Priestley basis `R`. -/
@[expose] noncomputable def compactification (R : PriestleyBasis X) :
    PriestleyOrderCompactification X where
  carrier := PriestleySpectrum R
  emb := R.eval
  isTopOrderEmbedding_emb := R.isTopOrderEmbedding_eval
  denseRange_emb := R.denseRange_eval

@[simp, grind =] lemma carrier_compactification (R : PriestleyBasis X) :
    (R.compactification : Type u) = PriestleySpectrum R := rfl

@[simp, grind =] lemma compactification_emb (R : PriestleyBasis X) :
    R.compactification.emb = R.eval := rfl

/-- Recovering a Priestley basis from its spectral compactification returns the original basis. -/
theorem priestleyBasis_compactification (R : PriestleyBasis X) :
    R.compactification.priestleyBasis = R := by
  ext U
  refine ⟨?_, fun hU ↦ ?_⟩
  · rintro ⟨V, hUV⟩
    let A : R := (PriestleySpectrum.clopenUpperSetOrderIso R).symm V
    have hV : V = PriestleySpectrum.toClopenUpperSet A :=
      ((PriestleySpectrum.clopenUpperSetOrderIso R).apply_symm_apply V).symm
    have heq : U = A.1 := by
      ext x
      have hx := Set.ext_iff.mp hUV x
      rw [hV] at hx
      exact hx
    exact heq ▸ A.2
  · refine ⟨PriestleySpectrum.toClopenUpperSet ⟨U, hU⟩, ?_⟩
    ext x
    rfl

end PriestleyBasis

namespace PriestleyOrderCompactification

/-- Explicit compactification equivalence between `C.priestleyBasis.compactification` and `C`. -/
@[expose] noncomputable def compactificationPriestleyBasisEquiv
    (C : PriestleyOrderCompactification X) :
    C.priestleyBasis.compactification.toOrderCompactification.Equiv C.toOrderCompactification :=
  OrderCompactification.Equiv.mkOfMapEmb
    ((PriestleySpectrum.equivOfOrderIso C.clopenUpperSetOrderIsoBasis).trans
      (evalPriestleyIso C).symm)
    fun x ↦ by
      apply evalPriestleySpectrum_injective
      change evalPriestleySpectrum ((evalPriestleyIso C).symm
        ((PriestleySpectrum.equivOfOrderIso C.clopenUpperSetOrderIsoBasis)
          (C.priestleyBasis.eval x))) = evalPriestleySpectrum (C.emb x)
      rw [← evalPriestleyIso_apply (X := C), EsakiaIso.apply_symm_apply]
      refine PriestleySpectrum.ext fun V ↦ ?_
      change C.clopenUpperSetOrderIsoBasis V ∈ C.priestleyBasis.eval x ↔ C.emb x ∈ V
      rfl

/-- The spectral compactification of `C.priestleyBasis` is equivalent to `C`. -/
theorem nonempty_compactification_priestleyBasis_equiv (C : PriestleyOrderCompactification X) :
    Nonempty
      (C.priestleyBasis.compactification.toOrderCompactification.Equiv C.toOrderCompactification) :=
  ⟨C.compactificationPriestleyBasisEquiv⟩

/-- Passing from Priestley order-compactifications to their Priestley bases is monotone. -/
theorem priestleyBasis_mono {C₁ C₂ : PriestleyOrderCompactification X} (h : C₁ ≤ C₂) :
    C₁.priestleyBasis ≤ C₂.priestleyBasis := by
  obtain ⟨f⟩ := h
  rintro U ⟨V, hV⟩
  refine ⟨ClopenUpperSet.comap f.toContinuousOrderHom V, ?_⟩
  ext x
  simpa [Set.preimage, f.map_emb x] using Set.ext_iff.mp hV x

end PriestleyOrderCompactification

/-- Passing from Priestley bases to their spectral compactifications is monotone. -/
theorem PriestleyBasis.compactification_mono {R₁ R₂ : PriestleyBasis X} (h : R₁ ≤ R₂) :
    R₁.compactification ≤ R₂.compactification := by
  let ι : BoundedLatticeHom R₁ R₂ :=
    { toFun := Set.inclusion h
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_bot' := rfl }
  refine ⟨OrderCompactification.Hom.mkOfMapEmb (PriestleySpectrum.comap ι) fun x ↦ ?_⟩
  exact PriestleySpectrum.ext fun _ ↦ Iff.rfl

/-- Equivalence of dominance on Priestley order-compactifications with inclusion of their
associated Priestley bases. -/
theorem PriestleyOrderCompactification.le_iff_priestleyBasis_le
    {C₁ C₂ : PriestleyOrderCompactification X} :
    C₁ ≤ C₂ ↔ C₁.priestleyBasis ≤ C₂.priestleyBasis := by
  refine ⟨priestleyBasis_mono, fun h ↦ ?_⟩
  have h₁ : C₁ ≤ C₁.priestleyBasis.compactification :=
    (OrderCompactification.le_antisymm_iff_nonempty_equiv.mpr
      ⟨C₁.compactificationPriestleyBasisEquiv.symm⟩).1
  have h₂ : C₂.priestleyBasis.compactification ≤ C₂ :=
    (OrderCompactification.le_antisymm_iff_nonempty_equiv.mpr
      ⟨C₂.compactificationPriestleyBasisEquiv⟩).1
  exact h₁.trans ((PriestleyBasis.compactification_mono h).trans h₂)

end BasisCompactificationIso

section TopIso

/-- Order isomorphism between the poset $\mathcal{K}_0(X)$ of equivalence classes of Priestley
order-compactifications of `X` and the poset $\mathfrak{PB}(X)$ of Priestley bases of `X`. -/
@[expose] noncomputable def priestleyCompactificationClassOrderIsoPriestleyBasis (X : Type u)
    [PartialOrder X] [TopologicalSpace X] :
    PriestleyCompactificationClass X ≃o PriestleyBasis X where
  toFun c := Quotient.liftOn' c (fun C : PriestleyOrderCompactification X ↦ C.priestleyBasis)
    fun _ _ h ↦ le_antisymm (PriestleyOrderCompactification.priestleyBasis_mono h.1)
      (PriestleyOrderCompactification.priestleyBasis_mono h.2)
  invFun R := PriestleyCompactificationClass.mk R.compactification
  left_inv c := by
    induction c using PriestleyCompactificationClass.ind with | mk C =>
    exact PriestleyCompactificationClass.mk_eq_mk_iff.mpr
      C.nonempty_compactification_priestleyBasis_equiv
  right_inv R := R.priestleyBasis_compactification
  map_rel_iff' {c₁ c₂} := by
    induction c₁ using PriestleyCompactificationClass.ind with | mk C₁ =>
    induction c₂ using PriestleyCompactificationClass.ind with | mk C₂ =>
    exact PriestleyOrderCompactification.le_iff_priestleyBasis_le.symm

@[simp, grind =] theorem priestleyCompactificationClassOrderIsoPriestleyBasis_mk
    {X : Type u} [PartialOrder X] [TopologicalSpace X]
    (C : PriestleyOrderCompactification X) :
    priestleyCompactificationClassOrderIsoPriestleyBasis X (PriestleyCompactificationClass.mk C) =
      C.priestleyBasis := rfl

@[simp, grind =] theorem priestleyCompactificationClassOrderIsoPriestleyBasis_symm_apply
    {X : Type u} [PartialOrder X] [TopologicalSpace X] (R : PriestleyBasis X) :
    (priestleyCompactificationClassOrderIsoPriestleyBasis X).symm R =
      PriestleyCompactificationClass.mk R.compactification := rfl

/-- The Priestley basis associated with $\eta_0 X$ is $\mathsf{ClopUp}(X)$. -/
theorem PriestleyOrderCompactification.priestleyBasis_etaZero {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [IsOrderZeroDimensional X] :
    (etaZero X).priestleyBasis = PriestleyBasis.clopenUpperSetPriestleyBasis X := by
  ext U
  refine ⟨?_, fun hU ↦ ?_⟩
  · rintro ⟨V, hV⟩
    rw [PriestleyBasis.mem_clopenUpperSetPriestleyBasis_iff, hV]
    exact V.isClopen.preimage (etaZero X).isTopOrderEmbedding_emb.continuous
  · refine ⟨PriestleySpectrum.toClopenUpperSet
      (ClopenUpperSet.ofIsClopen U (PriestleyBasis.mem_clopenUpperSetPriestleyBasis_iff.mp hU)
        U.upper), ?_⟩
    ext x
    rfl

end TopIso

/-! ### 4. Boolean basis $\mathcal{B}_Y$, N-bases, and N-order-compactifications -/

section BooleanBasisAndNBases

/-- Pullback of clopen sets along a continuous map `f : A → B` as a bounded lattice homomorphism
`BoundedLatticeHom (Clopens B) (Clopens A)`. -/
@[expose] def clopensComap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : Continuous f) : BoundedLatticeHom (Clopens B) (Clopens A) where
  toFun K := ⟨f ⁻¹' K, K.isClopen.preimage hf⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp, grind =] lemma coe_clopensComap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : Continuous f) (K : Clopens B) :
    (clopensComap f hf K : Set A) = f ⁻¹' K := rfl

@[simp, grind =] lemma mem_clopensComap_iff {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} {hf : Continuous f} {K : Clopens B} {a : A} :
    a ∈ clopensComap f hf K ↔ f a ∈ K := Iff.rfl

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

namespace PriestleyOrderCompactification

/-- The Boolean basis $\mathcal{B}_Y = \{e^{-1}(W) \mid W \in \mathsf{Clop}(Y)\}$ of `X`
associated with a Priestley order-compactification `(Y, e)`, as a Boolean subalgebra of
`Clopens X`. -/
@[expose] def booleanBasis (C : PriestleyOrderCompactification X) :
    BooleanSubalgebra (Clopens X) :=
  BooleanSubalgebra.map (clopensComap C.emb C.isTopOrderEmbedding_emb.continuous) ⊤

/-- The underlying family of subsets `Set (Set X)` of the Boolean basis $\mathcal{B}_Y$. -/
@[expose] def booleanBasisSet (C : PriestleyOrderCompactification X) : Set (Set X) :=
  {W : Set X | ∃ K : Set C, IsClopen K ∧ W = C.emb ⁻¹' K}

lemma booleanBasisSet_def (C : PriestleyOrderCompactification X) :
    C.booleanBasisSet = {W : Set X | ∃ K : Set C, IsClopen K ∧ W = C.emb ⁻¹' K} := rfl

@[simp, grind =] theorem mem_booleanBasisSet_iff {C : PriestleyOrderCompactification X}
    {W : Set X} :
    W ∈ C.booleanBasisSet ↔ ∃ K : Set C, IsClopen K ∧ W = C.emb ⁻¹' K := Iff.rfl

@[simp, grind =] theorem mem_booleanBasis_iff {C : PriestleyOrderCompactification X}
    {K : Clopens X} :
    K ∈ C.booleanBasis ↔ (K : Set X) ∈ C.booleanBasisSet := by
  refine ⟨?_, ?_⟩
  · rintro ⟨L, -, rfl⟩
    exact ⟨L, L.isClopen, rfl⟩
  · rintro ⟨L, hL, hKL⟩
    refine ⟨⟨L, hL⟩, BooleanSubalgebra.mem_top, SetLike.ext fun x ↦ ?_⟩
    exact (Set.ext_iff.mp hKL x).symm

/-- For any Priestley order-compactification `C`, `C.booleanBasisSet` is a topological basis for
`X`. -/
theorem isTopologicalBasis_booleanBasisSet (C : PriestleyOrderCompactification X) :
    IsTopologicalBasis C.booleanBasisSet := by
  refine C.priestleyBasis.isTopologicalBasis.of_isOpen_of_subset ?_ ?_
  · rintro _ ⟨K, hK, rfl⟩
    exact hK.isOpen.preimage C.isTopOrderEmbedding_emb.continuous
  · rintro _ ⟨_, ⟨V₁, hU⟩, _, ⟨V₂, hV⟩, rfl⟩
    refine ⟨(V₁ : Set C) \ V₂, V₁.isClopen.diff V₂.isClopen, ?_⟩
    rw [hU, hV, Set.preimage_sdiff]

end PriestleyOrderCompactification

namespace PriestleyBasis

/-- The Boolean subalgebra of `Set X` generated by the upsets in a Priestley basis `R`. -/
@[expose] def booleanAlgebra (R : PriestleyBasis X) : BooleanSubalgebra (Set X) :=
  BooleanSubalgebra.closure {W : Set X | ∃ U ∈ R, W = (U : Set X)}

/-- The underlying set `Set (Set X)` of the Boolean subalgebra generated by a Priestley basis
`R`. -/
@[expose] def booleanBasisSet (R : PriestleyBasis X) : Set (Set X) := R.booleanAlgebra

@[simp, grind =] theorem mem_booleanBasisSet_iff {R : PriestleyBasis X} {W : Set X} :
    W ∈ R.booleanBasisSet ↔ W ∈ R.booleanAlgebra := Iff.rfl

/-- Every set in `R.booleanBasisSet` is clopen in `X`. -/
theorem isClopen_mem_booleanBasisSet (R : PriestleyBasis X) {W : Set X}
    (hW : W ∈ R.booleanBasisSet) : IsClopen W := by
  let L : BooleanSubalgebra (Set X) :=
    { carrier := {S : Set X | IsClopen S}
      bot_mem' := isClopen_empty
      compl_mem' := fun h ↦ h.compl
      supClosed' := fun _ h₁ _ h₂ ↦ h₁.union h₂
      infClosed' := fun _ h₁ _ h₂ ↦ h₁.inter h₂ }
  have hsub : R.booleanAlgebra ≤ L := by
    rw [booleanAlgebra, BooleanSubalgebra.closure_le]
    rintro _ ⟨U, hU, rfl⟩
    exact R.isClopen_mem hU
  exact hsub hW

/-- For any Priestley basis `R`, `R.booleanBasisSet` is a topological basis for `X`. -/
theorem isTopologicalBasis_booleanBasisSet (R : PriestleyBasis X) :
    IsTopologicalBasis R.booleanBasisSet := by
  refine R.isTopologicalBasis.of_isOpen_of_subset ?_ ?_
  · intro _ hW; exact (R.isClopen_mem_booleanBasisSet hW).isOpen
  · rintro _ ⟨U, hU, V, hV, rfl⟩
    exact R.booleanAlgebra.sdiff_mem
      (BooleanSubalgebra.mem_closure_of_mem ⟨U, hU, rfl⟩)
      (BooleanSubalgebra.mem_closure_of_mem ⟨V, hV, rfl⟩)

end PriestleyBasis

/-- The Boolean subalgebra generated by `C.priestleyBasis` coincides with `C.booleanBasisSet`. -/
theorem PriestleyOrderCompactification.booleanBasisSet_priestleyBasis
    (C : PriestleyOrderCompactification X) :
    C.priestleyBasis.booleanBasisSet = C.booleanBasisSet := by
  apply Set.Subset.antisymm
  · let L : BooleanSubalgebra (Set X) :=
      { carrier := C.booleanBasisSet
        bot_mem' := ⟨∅, isClopen_empty, rfl⟩
        compl_mem' := by rintro _ ⟨K, hK, rfl⟩; exact ⟨Kᶜ, hK.compl, rfl⟩
        supClosed' := by
          rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
          exact ⟨K₁ ∪ K₂, hK₁.union hK₂, rfl⟩
        infClosed' := by
          rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
          exact ⟨K₁ ∩ K₂, hK₁.inter hK₂, rfl⟩ }
    have hsub : C.priestleyBasis.booleanAlgebra ≤ L := by
      rw [PriestleyBasis.booleanAlgebra, BooleanSubalgebra.closure_le]
      rintro _ ⟨U, ⟨V, hUV⟩, rfl⟩
      exact ⟨V, V.isClopen, hUV⟩
    exact hsub
  · rintro _ ⟨K, hK, rfl⟩
    obtain ⟨t, ht⟩ := PriestleySpace.exists_finset_clopenUpperSet_sdiff_of_isClopen hK
    have hpre : C.emb ⁻¹' K = ⋃ p ∈ t, ((C.emb ⁻¹' (p.1 : Set C)) \ (C.emb ⁻¹' p.2)) := by
      rw [ht]
      ext x
      simp
    rw [hpre]
    have hmem : ∀ s : Finset (ClopenUpperSet C × ClopenUpperSet C),
        (⋃ p ∈ s, ((C.emb ⁻¹' (p.1 : Set C)) \ (C.emb ⁻¹' p.2))) ∈
          C.priestleyBasis.booleanAlgebra := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty]
        exact C.priestleyBasis.booleanAlgebra.bot_mem
      | insert p s _ ih =>
        rw [Finset.set_biUnion_insert]
        refine C.priestleyBasis.booleanAlgebra.sup_mem ?_ ih
        have h₁ : C.emb ⁻¹' (p.1 : Set C) ∈ C.priestleyBasis.booleanAlgebra :=
          BooleanSubalgebra.mem_closure_of_mem
            ⟨⟨C.emb ⁻¹' p.1, p.1.upper.preimage C.isTopOrderEmbedding_emb.monotone⟩,
              ⟨p.1, rfl⟩, rfl⟩
        have h₂ : C.emb ⁻¹' (p.2 : Set C) ∈ C.priestleyBasis.booleanAlgebra :=
          BooleanSubalgebra.mem_closure_of_mem
            ⟨⟨C.emb ⁻¹' p.2, p.2.upper.preimage C.isTopOrderEmbedding_emb.monotone⟩,
              ⟨p.2, rfl⟩, rfl⟩
        exact C.priestleyBasis.booleanAlgebra.sdiff_mem h₁ h₂
    exact hmem t

/-- A Priestley basis `R` of `X` is an *N-basis* if any two sets `W, V ∈ R.booleanBasisSet`
with disjoint upper and lower closures can be separated by an upset `K ∈ R`. -/
@[expose] def PriestleyBasis.IsNBasis (R : PriestleyBasis X) : Prop :=
  ∀ ⦃W V : Set X⦄, W ∈ R.booleanBasisSet → V ∈ R.booleanBasisSet →
    Disjoint (upperClosure W : Set X) (lowerClosure V : Set X) →
    ∃ K ∈ R, W ⊆ K ∧ V ⊆ (K : Set X)ᶜ

/-- Definitional unfolding of `PriestleyBasis.IsNBasis`. -/
lemma PriestleyBasis.isNBasis_def (R : PriestleyBasis X) :
    R.IsNBasis =
      (∀ ⦃W V : Set X⦄, W ∈ R.booleanBasisSet → V ∈ R.booleanBasisSet →
        Disjoint (upperClosure W : Set X) (lowerClosure V : Set X) →
        ∃ K ∈ R, W ⊆ K ∧ V ⊆ (K : Set X)ᶜ) := rfl

/-- Membership characterization of `PriestleyBasis.IsNBasis`. -/
@[simp, grind =] theorem PriestleyBasis.isNBasis_iff {R : PriestleyBasis X} :
    R.IsNBasis ↔
      ∀ ⦃W V : Set X⦄, W ∈ R.booleanBasisSet → V ∈ R.booleanBasisSet →
        Disjoint (upperClosure W : Set X) (lowerClosure V : Set X) →
        ∃ K ∈ R, W ⊆ K ∧ V ⊆ (K : Set X)ᶜ := Iff.rfl

/-- Characterization of `C.priestleyBasis.IsNBasis` directly in terms of `C.booleanBasisSet`. -/
theorem PriestleyOrderCompactification.priestleyBasis_isNBasis_iff
    (C : PriestleyOrderCompactification X) :
    C.priestleyBasis.IsNBasis ↔
      ∀ ⦃W V : Set X⦄, W ∈ C.booleanBasisSet → V ∈ C.booleanBasisSet →
        Disjoint (upperClosure W : Set X) (lowerClosure V : Set X) →
        ∃ K ∈ C.priestleyBasis, W ⊆ K ∧ V ⊆ (K : Set X)ᶜ := by
  rw [PriestleyBasis.isNBasis_iff, C.booleanBasisSet_priestleyBasis]

/-- A Priestley order-compactification `C` of `X` is an N-order-compactification if and only if
its associated Priestley basis `C.priestleyBasis` is an N-basis. -/
theorem PriestleyOrderCompactification.isNOrderCompactification_iff_isNBasis
    (C : PriestleyOrderCompactification X) :
    IsNOrderCompactification C.emb ↔ C.priestleyBasis.IsNBasis := by
  rw [isNOrderCompactification_iff_subset_closure, C.priestleyBasis_isNBasis_iff]
  refine ⟨fun ⟨_, hsub⟩ ↦ ?_, fun hNB ↦ ⟨C.toOrderCompactification.isOrderCompactification_emb, ?_⟩⟩
  · rintro W V ⟨W', hW'cl, rfl⟩ ⟨V', hV'cl, rfl⟩ hdisjX
    have hdisjC : Disjoint (upperClosure W' : Set C) (lowerClosure V' : Set C) := by
      rw [Set.disjoint_left]
      rintro y ⟨w, hwW', hwy⟩ ⟨v, hvV', hyv⟩
      have hwv : (w, v) ∈ closure (Prod.map C.emb C.emb '' {p : X × X | p.1 ≤ p.2}) :=
        hsub (hwy.trans hyv)
      obtain ⟨_, ⟨hw'W', hv'V'⟩, ⟨x₁, x₂⟩, hx₁₂, rfl⟩ :=
        mem_closure_iff.mp hwv (W' ×ˢ V') (hW'cl.isOpen.prod hV'cl.isOpen) ⟨hwW', hvV'⟩
      exact Set.disjoint_left.mp hdisjX
        (mem_upperClosure.mpr ⟨x₁, hw'W', hx₁₂⟩) (subset_lowerClosure hv'V')
    obtain ⟨U, hWU, hVU⟩ := PriestleySpace.exists_clopenUpperSet_of_disjoint_closed
      hW'cl.isClosed hV'cl.isClosed hdisjC
    refine ⟨⟨C.emb ⁻¹' U, U.upper.preimage C.isTopOrderEmbedding_emb.monotone⟩, ⟨U, rfl⟩,
      Set.preimage_mono hWU, Set.preimage_mono hVU⟩
  · rintro ⟨x, y⟩ hxy
    by_contra hnot
    obtain ⟨O₁, O₂, hO₁o, hO₂o, hxO₁, hyO₂, hOprod⟩ :=
      isOpen_prod_iff.mp isClosed_closure.isOpen_compl x y hnot
    obtain ⟨U₁, V₁, hxUV₁, hUV₁⟩ :=
      IsOrderZeroDimensional.exists_clopenUpperSet_sdiff_of_isOpen hO₁o hxO₁
    obtain ⟨U₂, V₂, hyUV₂, hUV₂⟩ :=
      IsOrderZeroDimensional.exists_clopenUpperSet_sdiff_of_isOpen hO₂o hyO₂
    let W' : Set C := (U₁ : Set C) \ V₁
    let V' : Set C := (U₂ : Set C) \ V₂
    have hW'cl : IsClopen W' := U₁.isClopen.diff V₁.isClopen
    have hV'cl : IsClopen V' := U₂.isClopen.diff V₂.isClopen
    have hprod_disj :
        Disjoint (W' ×ˢ V') (Prod.map C.emb C.emb '' {p : X × X | p.1 ≤ p.2}) := by
      rw [Set.disjoint_left]
      rintro _ hp ⟨⟨x₁, x₂⟩, hx₁₂, rfl⟩
      exact hOprod ⟨hUV₁ hp.1, hUV₂ hp.2⟩ (subset_closure ⟨(x₁, x₂), hx₁₂, rfl⟩)
    have hdisjX :
        Disjoint (upperClosure (C.emb ⁻¹' W') : Set X) (lowerClosure (C.emb ⁻¹' V') : Set X) := by
      rw [Set.disjoint_left]
      rintro z ⟨x₁, hx₁, hx₁z⟩ ⟨x₂, hx₂, hzx₂⟩
      exact Set.disjoint_left.mp hprod_disj (Set.mk_mem_prod hx₁ hx₂)
        ⟨(x₁, x₂), hx₁z.trans hzx₂, rfl⟩
    obtain ⟨K, ⟨U, hKU⟩, hWK, hVK⟩ :=
      hNB ⟨W', hW'cl, rfl⟩ ⟨V', hV'cl, rfl⟩ hdisjX
    have hW'U : W' ⊆ (U : Set C) := by
      by_contra hnotSub
      obtain ⟨w, hwW', hwU⟩ := Set.not_subset.mp hnotSub
      obtain ⟨a, haW', haU⟩ := C.denseRange_emb.exists_mem_open
        (hW'cl.isOpen.sdiff U.isClopen.isClosed) ⟨w, hwW', hwU⟩
      have haK : a ∈ (K : Set X) := hWK haW'
      rw [hKU] at haK
      exact haU haK
    have hV'U : V' ⊆ (U : Set C)ᶜ := by
      by_contra hnotSub
      obtain ⟨v, hvV', hvU⟩ := Set.not_subset.mp hnotSub
      have hvU' : v ∈ (U : Set C) := Classical.not_not.mp hvU
      obtain ⟨b, hbV', hbU⟩ := C.denseRange_emb.exists_mem_open
        (hV'cl.isOpen.inter U.isClopen.isOpen) ⟨v, hvV', hvU'⟩
      have hbK : b ∉ (K : Set X) := hVK hbV'
      rw [hKU] at hbK
      exact hbK hbU
    exact hV'U hyUV₂ (U.upper hxy (hW'U hxUV₁))

end BooleanBasisAndNBases

end Papers.arxiv_2512_22042
