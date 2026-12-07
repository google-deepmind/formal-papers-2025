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

public import PaperLib.Order.Heyting.RegularSubalgebra
public import Papers.arxiv_2512_22042.ContinuousOrders
public import Papers.arxiv_2512_22042.PriestleyBases

/-!
# Heyting and Esakia Bases and Order-Compactifications

Formalization of Heyting rings, Esakia rings, Heyting bases $\mathfrak{EB}_H(X)$, Esakia bases
$\mathfrak{EB}_E(X)$, Heyting and Esakia order-compactifications, Claim 4.12, and Theorem 4.11
from Section 4 of Rodrigo Nicolau Almeida, Guram Bezhanishvili, and Nick Bezhanishvili, *Esakia
order-compactifications and locally Esakia spaces* (`arXiv:2512.22042v1`), formalized in Lean under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.22042».IsHeytingRing`,
  `Papers.«arxiv-2512.22042».isHeytingRing_iff_exists_heytingAlgebra`,
  `Papers.«arxiv-2512.22042».IsEsakiaRing`,
  `Papers.«arxiv-2512.22042».IsEsakiaRing.isHeytingRing`:
  Heyting rings and Esakia rings of upsets of a preordered space.
- `Papers.«arxiv-2512.22042».IsHeytingBasis`,
  `Papers.«arxiv-2512.22042».IsEsakiaBasis`,
  `Papers.«arxiv-2512.22042».HeytingBasis`,
  `Papers.«arxiv-2512.22042».EsakiaBasis`:
  Heyting bases $\mathfrak{EB}_H(X)$ and Esakia bases $\mathfrak{EB}_E(X)$ ordered by inclusion.
- `Papers.«arxiv-2512.22042».IsHeytingOrderCompactification`,
  `Papers.«arxiv-2512.22042».IsEsakiaOrderCompactification`,
  `Papers.«arxiv-2512.22042».HeytingOrderCompactification`,
  `Papers.«arxiv-2512.22042».EsakiaOrderCompactification`:
  unbundled and bundled Heyting and Esakia order-compactifications.
- `Papers.«arxiv-2512.22042».PriestleyBasis.lowerClosure_basicOpen_sdiff_eq_compl_of_himp_mem`,
  `Papers.«arxiv-2512.22042».EsakiaBasis.toClopenUpperSet_himp`,
  `Papers.«arxiv-2512.22042».PriestleyOrderCompactification`:
  Claim 4.12 (both elementwise on any Priestley basis and globally on Esakia bases) and Theorem
  4.11 (`isHeytingOrderCompactification_iff_isHeytingBasis` and
  `isEsakiaOrderCompactification_iff_isEsakiaBasis`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2512.22042v1`), Section 4
(lines 725–847):
- Definition 4.8 (lines 725–731): `IsHeytingRing`, `isHeytingRing_iff_exists_heytingAlgebra`,
  `IsEsakiaRing`, `IsEsakiaRing.isHeytingRing`.
- Definition 4.9 (lines 735–744): `IsHeytingBasis`, `IsEsakiaBasis`, `HeytingBasis`,
  `EsakiaBasis`, `HeytingBasis.toPriestleyBasis`, `EsakiaBasis.toHeytingBasis`,
  `EsakiaBasis.toPriestleyBasis`.
- Definition 4.10 (lines 748–754): `IsHeytingOrderCompactification`,
  `IsEsakiaOrderCompactification`, `isEsakiaOrderCompactification_iff_closure_eq`,
  `isEsakiaOrderCompactification_iff_dense_subtype`, `HeytingOrderCompactification`,
  `EsakiaOrderCompactification`.
- Theorem 4.11 (lines 756–847) and Claim 4.12 (lines 797–821):
  `PriestleyBasis.lowerClosure_basicOpen_sdiff_eq_compl_of_himp_mem`,
  `EsakiaBasis.toClopenUpperSet_himp`,
  `PriestleyOrderCompactification.isHeytingOrderCompactification_iff_isHeytingBasis`,
  `PriestleyOrderCompactification.isEsakiaOrderCompactification_iff_isEsakiaBasis`,
  `HeytingBasis.compactification`, `EsakiaBasis.compactification`.
-/

public section

namespace Papers.arxiv_2512_22042

open Set TopologicalSpace Topology
open scoped EsakiaIso

universe u

/-! ### 1. Heyting rings and Esakia rings (Definition 4.8) -/

section HeytingAndEsakiaRings

/-- A Priestley ring `R : Set (Upset X)` is a *Heyting ring* if `↥R` (ordered by inclusion) admits
relative pseudocomplements: for all `U, V ∈ R`, there exists `W ∈ R` such that for every `Z ∈ R`,
`Z ≤ W ↔ Z ⊓ U ≤ V`. -/
@[expose] def IsHeytingRing {X : Type*} [Preorder X] (R : Set (Upset X)) : Prop :=
  IsPriestleyRing R ∧ ∀ ⦃U V : Upset X⦄, U ∈ R → V ∈ R →
    ∃ W ∈ R, ∀ ⦃Z : Upset X⦄, Z ∈ R → (Z ≤ W ↔ Z ⊓ U ≤ V)

lemma isHeytingRing_def {X : Type*} [Preorder X] (R : Set (Upset X)) :
    IsHeytingRing R =
      (IsPriestleyRing R ∧ ∀ ⦃U V : Upset X⦄, U ∈ R → V ∈ R →
        ∃ W ∈ R, ∀ ⦃Z : Upset X⦄, Z ∈ R → (Z ≤ W ↔ Z ⊓ U ≤ V)) := rfl

@[simp, grind =] theorem isHeytingRing_iff {X : Type*} [Preorder X] {R : Set (Upset X)} :
    IsHeytingRing R ↔
      IsPriestleyRing R ∧ ∀ ⦃U V : Upset X⦄, U ∈ R → V ∈ R →
        ∃ W ∈ R, ∀ ⦃Z : Upset X⦄, Z ∈ R → (Z ≤ W ↔ Z ⊓ U ≤ V) := Iff.rfl

/-- Construct a `HeytingAlgebra` structure on `↥R` extending the inclusion partial order from
`IsHeytingRing R`. -/
@[expose, instance_reducible]
noncomputable def IsHeytingRing.heytingAlgebra {X : Type*} [Preorder X] {R : Set (Upset X)}
    (hR : IsHeytingRing R) : HeytingAlgebra R := by
  classical
  let dl : DistribLattice R := hR.1.toIsRingOfUpsets.distribLattice
  let bo : BoundedOrder R := hR.1.toIsRingOfUpsets.boundedOrder
  refine @HeytingAlgebra.ofHImp R dl bo
    (fun U V ↦ ⟨(hR.2 U.2 V.2).choose, (hR.2 U.2 V.2).choose_spec.1⟩)
    fun Z U V ↦ ?_
  exact (hR.2 U.2 V.2).choose_spec.2 Z.2

/-- A Priestley ring `R` is a Heyting ring if and only if the subtype `↥R` admits a
`HeytingAlgebra` structure whose underlying partial order is the inclusion order on `↥R`. -/
theorem isHeytingRing_iff_exists_heytingAlgebra {X : Type*} [Preorder X] {R : Set (Upset X)} :
    IsHeytingRing R ↔
      IsPriestleyRing R ∧
        ∃ inst : HeytingAlgebra R, inst.toPartialOrder = (inferInstance : PartialOrder R) := by
  refine ⟨fun hR ↦ ⟨hR.1, hR.heytingAlgebra, rfl⟩,
    fun ⟨hp, inst, hpo⟩ ↦ ⟨hp, fun ⦃U V⦄ hU hV ↦ ?_⟩⟩
  let u : R := ⟨U, hU⟩
  let v : R := ⟨V, hV⟩
  let w : R := @HImp.himp R inst.toHImp u v
  have hle : ∀ a b : R, @LE.le R inst.toLE a b ↔ a ≤ b := fun a b ↦ by
    have h := congrArg (fun p : PartialOrder R ↦ @LE.le R p.toLE a b) hpo
    exact of_eq h
  have hinf : ∀ a b : R, (@Min.min R inst.toMin a b).1 = a.1 ⊓ b.1 := fun a b ↦ by
    apply le_antisymm
    · exact le_inf ((hle _ _).mp (@inf_le_left R inst.toSemilatticeInf a b))
        ((hle _ _).mp (@inf_le_right R inst.toSemilatticeInf a b))
    · have hab : (⟨a.1 ⊓ b.1, hp.1.inf_mem a.2 b.2⟩ : R) ≤ @Min.min R inst.toMin a b :=
        (hle _ _).mp (@le_inf R inst.toSemilatticeInf _ a b
          ((hle _ _).mpr (Subtype.mk_le_mk.mpr inf_le_left))
          ((hle _ _).mpr (Subtype.mk_le_mk.mpr inf_le_right)))
      exact hab
  refine ⟨w.1, w.2, fun ⦃Z⦄ hZ ↦ ?_⟩
  let z : R := ⟨Z, hZ⟩
  change z ≤ w ↔ Z ⊓ U ≤ V
  rw [← hle z w, @le_himp_iff R inst.toGeneralizedHeytingAlgebra z u v, hle]
  change (@Min.min R inst.toMin z u).1 ≤ V ↔ Z ⊓ U ≤ V
  rw [hinf]

/-- A Priestley ring `R : Set (Upset X)` is an *Esakia ring* if `R` is a Heyting subalgebra of
`Upset X` (with Kripke implication `U ⇨ V = (lowerClosure (U \ V))ᶜ`). -/
@[expose] def IsEsakiaRing {X : Type*} [Preorder X] (R : Set (Upset X)) : Prop :=
  IsPriestleyRing R ∧ IsHeytingSubalgebra R

lemma isEsakiaRing_def {X : Type*} [Preorder X] (R : Set (Upset X)) :
    IsEsakiaRing R = (IsPriestleyRing R ∧ IsHeytingSubalgebra R) := rfl

@[simp, grind =] theorem isEsakiaRing_iff {X : Type*} [Preorder X] {R : Set (Upset X)} :
    IsEsakiaRing R ↔ IsPriestleyRing R ∧ IsHeytingSubalgebra R := Iff.rfl

/-- An Esakia ring is equivalently a Priestley ring closed under Kripke Heyting implication `⇨`
in `Upset X`. -/
theorem isEsakiaRing_iff_isPriestleyRing_and_himp_mem {X : Type*} [Preorder X]
    {R : Set (Upset X)} :
    IsEsakiaRing R ↔ IsPriestleyRing R ∧ ∀ ⦃U V : Upset X⦄, U ∈ R → V ∈ R → U ⇨ V ∈ R :=
  ⟨fun ⟨hp, hh⟩ ↦ ⟨hp, fun ⦃_ _⦄ hU hV ↦ hh.himp_mem hU hV⟩,
   fun ⟨hp, hh⟩ ↦ ⟨hp, hp.1.top_mem, hp.1.bot_mem,
     fun ⦃_ _⦄ hU hV ↦ hp.1.sup_mem hU hV, fun ⦃_ _⦄ hU hV ↦ hp.1.inf_mem hU hV, hh⟩⟩

/-- Every Esakia ring is a Heyting ring. -/
theorem IsEsakiaRing.isHeytingRing {X : Type*} [Preorder X] {R : Set (Upset X)}
    (hR : IsEsakiaRing R) : IsHeytingRing R :=
  ⟨hR.1, fun ⦃U V⦄ hU hV ↦ ⟨U ⇨ V, hR.2.himp_mem hU hV, fun ⦃_⦄ _ ↦ le_himp_iff⟩⟩

end HeytingAndEsakiaRings

/-! ### 2. Heyting bases $\mathfrak{EB}_H(X)$ and Esakia bases $\mathfrak{EB}_E(X)$ (Def 4.9) -/

section HeytingAndEsakiaBases

/-- A Priestley basis `R : Set (Upset X)` is a *Heyting basis* if `R` is a Heyting ring. -/
@[expose] def IsHeytingBasis {X : Type*} [Preorder X] [TopologicalSpace X] (R : Set (Upset X)) :
    Prop :=
  IsPriestleyBasis R ∧ IsHeytingRing R

lemma isHeytingBasis_def {X : Type*} [Preorder X] [TopologicalSpace X] (R : Set (Upset X)) :
    IsHeytingBasis R = (IsPriestleyBasis R ∧ IsHeytingRing R) := rfl

@[simp, grind =] theorem isHeytingBasis_iff {X : Type*} [Preorder X] [TopologicalSpace X]
    {R : Set (Upset X)} :
    IsHeytingBasis R ↔ IsPriestleyBasis R ∧ IsHeytingRing R := Iff.rfl

/-- A Priestley basis `R : Set (Upset X)` is an *Esakia basis* if `R` is an Esakia ring. -/
@[expose] def IsEsakiaBasis {X : Type*} [Preorder X] [TopologicalSpace X] (R : Set (Upset X)) :
    Prop :=
  IsPriestleyBasis R ∧ IsEsakiaRing R

lemma isEsakiaBasis_def {X : Type*} [Preorder X] [TopologicalSpace X] (R : Set (Upset X)) :
    IsEsakiaBasis R = (IsPriestleyBasis R ∧ IsEsakiaRing R) := rfl

@[simp, grind =] theorem isEsakiaBasis_iff {X : Type*} [Preorder X] [TopologicalSpace X]
    {R : Set (Upset X)} :
    IsEsakiaBasis R ↔ IsPriestleyBasis R ∧ IsEsakiaRing R := Iff.rfl

/-- An Esakia basis is equivalently a Priestley basis closed under Kripke Heyting implication `⇨`
in `Upset X`. -/
theorem isEsakiaBasis_iff_isPriestleyBasis_and_himp_mem {X : Type*} [Preorder X]
    [TopologicalSpace X] {R : Set (Upset X)} :
    IsEsakiaBasis R ↔
      IsPriestleyBasis R ∧ ∀ ⦃U V : Upset X⦄, U ∈ R → V ∈ R → U ⇨ V ∈ R :=
  ⟨fun ⟨hb, hr⟩ ↦ ⟨hb, fun ⦃_ _⦄ hU hV ↦ hr.2.himp_mem hU hV⟩,
   fun ⟨hb, hh⟩ ↦ ⟨hb, (isEsakiaRing_iff_isPriestleyRing_and_himp_mem).mpr ⟨hb.1, hh⟩⟩⟩

/-- Every Esakia basis is a Heyting basis. -/
theorem IsEsakiaBasis.isHeytingBasis {X : Type*} [Preorder X] [TopologicalSpace X]
    {R : Set (Upset X)} (hR : IsEsakiaBasis R) : IsHeytingBasis R :=
  ⟨hR.1, hR.2.isHeytingRing⟩

/-- The poset $\mathfrak{EB}_H(X)$ of Heyting bases of `X`, ordered by set inclusion. -/
structure HeytingBasis (X : Type u) [PartialOrder X] [TopologicalSpace X] where
  /-- Underlying family of upsets of `X`. -/
  carrier : Set (Upset X)
  /-- Proof that `carrier` is a Heyting basis of `X`. -/
  isHeytingBasis' : IsHeytingBasis carrier

namespace HeytingBasis

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

instance instSetLike : SetLike (HeytingBasis X) (Upset X) where
  coe R := R.carrier
  coe_injective R₁ R₂ h := by cases R₁; cases R₂; congr

instance instPartialOrder : PartialOrder (HeytingBasis X) :=
  PartialOrder.ofSetLike (HeytingBasis X)

@[ext] theorem ext {R₁ R₂ : HeytingBasis X} (h : ∀ U, U ∈ R₁ ↔ U ∈ R₂) : R₁ = R₂ :=
  SetLike.ext h

@[simp, grind =] lemma coe_mk (s : Set (Upset X)) (hs : IsHeytingBasis s) :
    ((⟨s, hs⟩ : HeytingBasis X) : Set (Upset X)) = s := rfl

@[simp, grind =] lemma mem_mk_iff {s : Set (Upset X)} {hs : IsHeytingBasis s} {U : Upset X} :
    U ∈ (⟨s, hs⟩ : HeytingBasis X) ↔ U ∈ s := Iff.rfl

theorem isHeytingBasis (R : HeytingBasis X) : IsHeytingBasis (R : Set (Upset X)) :=
  R.isHeytingBasis'

theorem isPriestleyBasis (R : HeytingBasis X) : IsPriestleyBasis (R : Set (Upset X)) :=
  R.isHeytingBasis.1

theorem isHeytingRing (R : HeytingBasis X) : IsHeytingRing (R : Set (Upset X)) :=
  R.isHeytingBasis.2

/-- Canonical order-embedding $\mathfrak{EB}_H(X) \hookrightarrow_o \mathfrak{PB}(X)$. -/
@[expose] def toPriestleyBasis : HeytingBasis X ↪o PriestleyBasis X where
  toFun R := ⟨R, R.isPriestleyBasis⟩
  inj' _ _ h := ext fun U ↦ Set.ext_iff.mp (congrArg SetLike.coe h) U
  map_rel_iff' := Iff.rfl

@[simp, grind =] lemma coe_toPriestleyBasis (R : HeytingBasis X) :
    ((R.toPriestleyBasis : PriestleyBasis X) : Set (Upset X)) = R := rfl

@[simp, grind =] lemma mem_toPriestleyBasis_iff {R : HeytingBasis X} {U : Upset X} :
    U ∈ R.toPriestleyBasis ↔ U ∈ R := Iff.rfl

/-- Induced `HeytingAlgebra` structure on the subtype `↥R` of a Heyting basis `R`. -/
noncomputable instance instHeytingAlgebraCoe (R : HeytingBasis X) : HeytingAlgebra R :=
  R.isHeytingRing.heytingAlgebra

end HeytingBasis

/-- The poset $\mathfrak{EB}_E(X)$ of Esakia bases of `X`, ordered by set inclusion. -/
structure EsakiaBasis (X : Type u) [PartialOrder X] [TopologicalSpace X] where
  /-- Underlying family of upsets of `X`. -/
  carrier : Set (Upset X)
  /-- Proof that `carrier` is an Esakia basis of `X`. -/
  isEsakiaBasis' : IsEsakiaBasis carrier

namespace EsakiaBasis

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

instance instSetLike : SetLike (EsakiaBasis X) (Upset X) where
  coe R := R.carrier
  coe_injective R₁ R₂ h := by cases R₁; cases R₂; congr

instance instPartialOrder : PartialOrder (EsakiaBasis X) :=
  PartialOrder.ofSetLike (EsakiaBasis X)

@[ext] theorem ext {R₁ R₂ : EsakiaBasis X} (h : ∀ U, U ∈ R₁ ↔ U ∈ R₂) : R₁ = R₂ :=
  SetLike.ext h

@[simp, grind =] lemma coe_mk (s : Set (Upset X)) (hs : IsEsakiaBasis s) :
    ((⟨s, hs⟩ : EsakiaBasis X) : Set (Upset X)) = s := rfl

@[simp, grind =] lemma mem_mk_iff {s : Set (Upset X)} {hs : IsEsakiaBasis s} {U : Upset X} :
    U ∈ (⟨s, hs⟩ : EsakiaBasis X) ↔ U ∈ s := Iff.rfl

theorem isEsakiaBasis (R : EsakiaBasis X) : IsEsakiaBasis (R : Set (Upset X)) :=
  R.isEsakiaBasis'

theorem isEsakiaRing (R : EsakiaBasis X) : IsEsakiaRing (R : Set (Upset X)) :=
  R.isEsakiaBasis.2

theorem isHeytingSubalgebra (R : EsakiaBasis X) : IsHeytingSubalgebra (R : Set (Upset X)) :=
  R.isEsakiaRing.2

/-- View an Esakia basis as a bundled `HeytingSubalgebra (Upset X)`. -/
@[expose] def toHeytingSubalgebra (R : EsakiaBasis X) : HeytingSubalgebra (Upset X) :=
  HeytingSubalgebra.ofSet R R.isHeytingSubalgebra

@[simp, grind =] lemma coe_toHeytingSubalgebra (R : EsakiaBasis X) :
    (R.toHeytingSubalgebra : Set (Upset X)) = R := rfl

/-- Closure of an Esakia basis under Kripke Heyting implication `⇨` in `Upset X`. -/
theorem himp_mem (R : EsakiaBasis X) {U V : Upset X} (hU : U ∈ R) (hV : V ∈ R) :
    U ⇨ V ∈ R := R.isHeytingSubalgebra.himp_mem hU hV

/-- Canonical order-embedding $\mathfrak{EB}_E(X) \hookrightarrow_o \mathfrak{EB}_H(X)$. -/
@[expose] def toHeytingBasis : EsakiaBasis X ↪o HeytingBasis X where
  toFun R := ⟨R, R.isEsakiaBasis.isHeytingBasis⟩
  inj' _ _ h := ext fun U ↦ Set.ext_iff.mp (congrArg SetLike.coe h) U
  map_rel_iff' := Iff.rfl

@[simp, grind =] lemma coe_toHeytingBasis (R : EsakiaBasis X) :
    ((R.toHeytingBasis : HeytingBasis X) : Set (Upset X)) = R := rfl

/-- Canonical order-embedding $\mathfrak{EB}_E(X) \hookrightarrow_o \mathfrak{PB}(X)$. -/
@[expose] def toPriestleyBasis : EsakiaBasis X ↪o PriestleyBasis X :=
  toHeytingBasis.trans HeytingBasis.toPriestleyBasis

@[simp, grind =] lemma coe_toPriestleyBasis (R : EsakiaBasis X) :
    ((R.toPriestleyBasis : PriestleyBasis X) : Set (Upset X)) = R := rfl

instance instTopCoe (R : EsakiaBasis X) : Top R := ⟨⟨⊤, R.isHeytingSubalgebra.top_mem⟩⟩
instance instBotCoe (R : EsakiaBasis X) : Bot R := ⟨⟨⊥, R.isHeytingSubalgebra.bot_mem⟩⟩
instance instMaxCoe (R : EsakiaBasis X) : Max R :=
  ⟨fun U V ↦ ⟨U.1 ⊔ V.1, R.isHeytingSubalgebra.sup_mem U.2 V.2⟩⟩
instance instMinCoe (R : EsakiaBasis X) : Min R :=
  ⟨fun U V ↦ ⟨U.1 ⊓ V.1, R.isHeytingSubalgebra.inf_mem U.2 V.2⟩⟩
instance instHImpCoe (R : EsakiaBasis X) : HImp R :=
  ⟨fun U V ↦ ⟨U.1 ⇨ V.1, R.himp_mem U.2 V.2⟩⟩
instance instComplCoe (R : EsakiaBasis X) : Compl R :=
  ⟨fun U ↦ ⟨U.1ᶜ, R.isHeytingSubalgebra.compl_mem U.2⟩⟩

/-- Computable `HeytingAlgebra` structure on `↥R` inherited from `Upset X`. -/
instance instHeytingAlgebraCoe (R : EsakiaBasis X) : HeytingAlgebra R :=
  let ha := Subtype.coe_injective.heytingAlgebra ((↑) : R → Upset X) .rfl .rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  { ha with toPartialOrder := inferInstance }

@[simp, norm_cast] lemma val_bot (R : EsakiaBasis X) : ((⊥ : R) : Upset X) = ⊥ := rfl
@[simp, norm_cast] lemma val_top (R : EsakiaBasis X) : ((⊤ : R) : Upset X) = ⊤ := rfl
@[simp, norm_cast] lemma val_sup (R : EsakiaBasis X) (U V : R) :
    ((U ⊔ V : R) : Upset X) = U.1 ⊔ V.1 := rfl
@[simp, norm_cast] lemma val_inf (R : EsakiaBasis X) (U V : R) :
    ((U ⊓ V : R) : Upset X) = U.1 ⊓ V.1 := rfl
@[simp, norm_cast] lemma val_himp (R : EsakiaBasis X) (U V : R) :
    ((U ⇨ V : R) : Upset X) = U.1 ⇨ V.1 := rfl

/-- Inclusion of Esakia bases induces an injective Heyting algebra homomorphism `↥R₁ → ↥R₂`. -/
@[expose] def inclusionHeytingHom {R₁ R₂ : EsakiaBasis X} (h : R₁ ≤ R₂) : HeytingHom R₁ R₂ where
  toFun U := ⟨U.1, h U.2⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_himp' _ _ := rfl

@[simp, grind =] lemma coe_inclusionHeytingHom {R₁ R₂ : EsakiaBasis X} (h : R₁ ≤ R₂) (U : R₁) :
    (inclusionHeytingHom h U : Upset X) = U.1 := rfl

theorem inclusionHeytingHom_injective {R₁ R₂ : EsakiaBasis X} (h : R₁ ≤ R₂) :
    Function.Injective (inclusionHeytingHom h) :=
  fun _ _ heq ↦ Subtype.ext (congrArg (fun V : R₂ ↦ V.1) heq)

/-- Order isomorphism identifying `↥R` and `↥R.toPriestleyBasis`. -/
@[expose] def coeOrderIsoToPriestleyBasis (R : EsakiaBasis X) : R ≃o R.toPriestleyBasis where
  toFun U := ⟨U.1, U.2⟩
  invFun U := ⟨U.1, U.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end EsakiaBasis

end HeytingAndEsakiaBases

/-! ### 3. Claim 4.12: spectral preservation of Kripke Heyting implication -/

section Claim412

/-- For any Priestley basis `R` of `X` and elements `E, F, W : R` satisfying `W.1 = E.1 ⇨ F.1` in
`Upset X`, the downward closure in `PriestleySpectrum R` of `basicOpen E \ basicOpen F` equals
`(basicOpen W)ᶜ` (without requiring `R` to be an Esakia basis). -/
theorem PriestleyBasis.lowerClosure_basicOpen_sdiff_eq_compl_of_himp_mem {X : Type u}
    [PartialOrder X] [TopologicalSpace X] (R : PriestleyBasis X) {E F W : R}
    (hW : W.1 = E.1 ⇨ F.1) :
    (lowerClosure (PriestleySpectrum.basicOpen E \ PriestleySpectrum.basicOpen F) :
      Set (PriestleySpectrum R)) = (PriestleySpectrum.basicOpen W)ᶜ := by
  ext y
  simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_compl_iff,
    PriestleySpectrum.mem_basicOpen_iff]
  refine ⟨?_, fun hyW ↦ ?_⟩
  · rintro ⟨z, ⟨hzE, hzF⟩, hyz⟩ hyW
    have hzW : W ∈ z := hyz hyW
    have hWE : W ⊓ E ≤ F := by
      change W.1 ⊓ E.1 ≤ F.1
      rw [hW]
      exact @himp_inf_le (Upset X) _ E.1 F.1
    exact hzF (z.mem_of_le hWE (z.inf_mem_iff.mpr ⟨hzW, hzE⟩))
  · let D : Set (PriestleySpectrum R) :=
      PriestleySpectrum.basicOpen E \ PriestleySpectrum.basicOpen F
    have hD_closed : IsClosed D :=
      ((PriestleySpectrum.isClopen_basicOpen E).diff
        (PriestleySpectrum.isClopen_basicOpen F)).isClosed
    by_contra hno
    have hcov : D ⊆ ⋃ A : {A : R // A ∈ y}, (PriestleySpectrum.basicOpen A.1)ᶜ := by
      intro z hzD
      rw [Set.mem_iUnion]
      by_contra hall
      push Not at hall
      exact hno ⟨z, hzD, fun A hAy ↦ Classical.not_not.mp (hall ⟨A, hAy⟩)⟩
    obtain ⟨t, ht⟩ := hD_closed.isCompact.elim_finite_subcover
      (fun A : {A : R // A ∈ y} ↦ (PriestleySpectrum.basicOpen A.1)ᶜ)
      (fun A ↦ (PriestleySpectrum.isClopen_basicOpen A.1).compl.isOpen) hcov
    classical
    let A₀ : R := t.inf fun a ↦ a.1
    have hA₀y : A₀ ∈ y := PriestleySpectrum.finsetInf_mem_iff.mpr fun a _ ↦ a.2
    have hA₀E_le_F : A₀.1 ⊓ E.1 ≤ F.1 := by
      intro x ⟨hxA₀, hxE⟩
      by_contra hxF
      have hxD : R.eval x ∈ D := ⟨hxE, hxF⟩
      obtain ⟨a, hat, hxa⟩ := Set.mem_iUnion₂.mp (ht hxD)
      have hle : A₀ ≤ a.1 := Finset.inf_le hat
      exact hxa (hle hxA₀)
    have hA₀_le_W : A₀ ≤ W := by
      change A₀.1 ≤ W.1
      rw [hW]
      exact le_himp_iff.mpr hA₀E_le_F
    exact hyW (y.mem_of_le hA₀_le_W hA₀y)

/-- For any Esakia basis `R` of `X` and `E, F : R`, the spectral isomorphism
`PriestleySpectrum.toClopenUpperSet` preserves Heyting implication:
$\phi(E \to_{\mathcal{R}} F) = \phi(E) \to_{\mathsf{ClopUp}(\mathsf{Spec}(\mathcal{R}))} \phi(F)$.
-/
theorem EsakiaBasis.toClopenUpperSet_himp {X : Type u} [PartialOrder X] [TopologicalSpace X]
    (R : EsakiaBasis X) (E F : R) :
    PriestleySpectrum.toClopenUpperSet (E ⇨ F) =
      PriestleySpectrum.toClopenUpperSet E ⇨ PriestleySpectrum.toClopenUpperSet F := by
  let _ := R.carrier
  exact PriestleySpectrum.toClopenUpperSet_himp (A := R) E F

end Claim412

/-! ### 4. Heyting and Esakia order-compactifications and Theorem 4.11 -/

section CompactificationsAndTheorem411

/-- An order-compactification `e : X → Y` is a *Heyting order-compactification* if `Y` is an
Esakia space (`EsakiaSpace Y`). -/
@[expose] def IsHeytingOrderCompactification {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (e : X → Y) : Prop :=
  IsOrderCompactification e ∧ EsakiaSpace Y

lemma isHeytingOrderCompactification_def {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (e : X → Y) :
    IsHeytingOrderCompactification e = (IsOrderCompactification e ∧ EsakiaSpace Y) := rfl

@[simp, grind =] theorem isHeytingOrderCompactification_iff {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y} :
    IsHeytingOrderCompactification e ↔ IsOrderCompactification e ∧ EsakiaSpace Y := Iff.rfl

/-- Equivalently, `e` is a Heyting order-compactification iff `e` is a Priestley
order-compactification and `Y` is an Esakia space. -/
theorem isHeytingOrderCompactification_iff_priestley {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y} :
    IsHeytingOrderCompactification e ↔ IsPriestleyOrderCompactification e ∧ EsakiaSpace Y :=
  ⟨fun ⟨ho, he⟩ ↦ ⟨⟨ho, he.toPriestleySpace⟩, he⟩, fun ⟨hp, he⟩ ↦ ⟨hp.1, he⟩⟩

namespace IsHeytingOrderCompactification

variable {X Y : Type*} [PartialOrder X] [TopologicalSpace X] [PartialOrder Y]
  [TopologicalSpace Y] {e : X → Y}

protected theorem isOrderCompactification (he : IsHeytingOrderCompactification e) :
    IsOrderCompactification e := he.1

protected theorem esakiaSpace (he : IsHeytingOrderCompactification e) : EsakiaSpace Y := he.2

protected theorem isPriestleyOrderCompactification (he : IsHeytingOrderCompactification e) :
    IsPriestleyOrderCompactification e := ⟨he.1, he.2.toPriestleySpace⟩

protected theorem compactSpace (he : IsHeytingOrderCompactification e) : CompactSpace Y :=
  he.1.compactSpace

protected theorem isEsakiaSpace (he : IsHeytingOrderCompactification e) : IsEsakiaSpace Y :=
  ⟨he.compactSpace, he.esakiaSpace⟩

protected theorem isTopOrderEmbedding (he : IsHeytingOrderCompactification e) :
    IsTopOrderEmbedding e := he.1.isTopOrderEmbedding

protected theorem denseRange (he : IsHeytingOrderCompactification e) : DenseRange e :=
  he.1.denseRange

theorem isOrderZeroDimensional_domain (he : IsHeytingOrderCompactification e) :
    IsOrderZeroDimensional X :=
  he.isPriestleyOrderCompactification.isOrderZeroDimensional_domain

end IsHeytingOrderCompactification

/-- A Heyting order-compactification `e : X → Y` is an *Esakia order-compactification* if for each
`x : X`, `e '' Set.Ici x` is dense in `Set.Ici (e x)` (equivalently
`Set.Ici (e x) ⊆ closure (e '' Set.Ici x)`). -/
@[expose] def IsEsakiaOrderCompactification {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (e : X → Y) : Prop :=
  IsHeytingOrderCompactification e ∧ ∀ x : X, Set.Ici (e x) ⊆ closure (e '' Set.Ici x)

lemma isEsakiaOrderCompactification_def {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (e : X → Y) :
    IsEsakiaOrderCompactification e =
      (IsHeytingOrderCompactification e ∧ ∀ x : X, Set.Ici (e x) ⊆ closure (e '' Set.Ici x)) := rfl

@[simp, grind =] theorem isEsakiaOrderCompactification_iff {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y} :
    IsEsakiaOrderCompactification e ↔
      IsHeytingOrderCompactification e ∧ ∀ x : X, Set.Ici (e x) ⊆ closure (e '' Set.Ici x) :=
  Iff.rfl

/-- Equivalently, `e : X → Y` is an Esakia order-compactification iff `e` is a Heyting
order-compactification and `closure (e '' Set.Ici x) = Set.Ici (e x)` for every `x : X`. -/
theorem isEsakiaOrderCompactification_iff_closure_eq {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y} :
    IsEsakiaOrderCompactification e ↔
      IsHeytingOrderCompactification e ∧ ∀ x : X, closure (e '' Set.Ici x) = Set.Ici (e x) := by
  refine ⟨fun ⟨he, hsub⟩ ↦ ⟨he, fun x ↦ Set.Subset.antisymm ?_ (hsub x)⟩,
    fun ⟨he, heq⟩ ↦ ⟨he, fun x ↦ (heq x).ge⟩⟩
  have : OrderClosedTopology Y := he.1.orderClosedTopology
  exact isClosed_Ici.closure_subset_iff.mpr (Set.image_subset_iff.mpr fun _ hy ↦
    he.isTopOrderEmbedding.monotone hy)

/-- Equivalently, `e : X → Y` is an Esakia order-compactification iff `e` is a Heyting
order-compactification and `{y : Set.Ici (e x) | y.1 ∈ Set.range e}` is dense in the subspace
`Set.Ici (e x)` for each `x : X`. -/
theorem isEsakiaOrderCompactification_iff_dense_subtype {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y} :
    IsEsakiaOrderCompactification e ↔
      IsHeytingOrderCompactification e ∧
        ∀ x : X, Dense {y : Set.Ici (e x) | y.1 ∈ Set.range e} := by
  refine ⟨fun ⟨he, hsub⟩ ↦ ⟨he, fun x ⟨y, hxy⟩ ↦ ?_⟩, fun ⟨he, hdense⟩ ↦ ⟨he, fun x y hxy ↦ ?_⟩⟩
  · rw [mem_closure_iff]
    intro O hOo hyO
    obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hOo
    obtain ⟨_, ⟨hwU, z, hxz, rfl⟩⟩ := mem_closure_iff.mp (hsub x hxy) U hUo hyO
    exact ⟨⟨e z, he.isTopOrderEmbedding.monotone hxz⟩, hwU, z, rfl⟩
  · rw [mem_closure_iff]
    intro U hUo hyU
    obtain ⟨⟨_, hwy⟩, hwU, z, hze⟩ := mem_closure_iff.mp (hdense x ⟨y, hxy⟩)
      (Subtype.val ⁻¹' U) (hUo.preimage continuous_subtype_val) hyU
    subst hze
    exact ⟨e z, hwU, z, he.isTopOrderEmbedding.map_le_iff.mp hwy, rfl⟩

namespace IsEsakiaOrderCompactification

variable {X Y : Type*} [PartialOrder X] [TopologicalSpace X] [PartialOrder Y]
  [TopologicalSpace Y] {e : X → Y}

protected theorem isHeytingOrderCompactification (he : IsEsakiaOrderCompactification e) :
    IsHeytingOrderCompactification e := he.1

protected theorem isPriestleyOrderCompactification (he : IsEsakiaOrderCompactification e) :
    IsPriestleyOrderCompactification e := he.1.isPriestleyOrderCompactification

protected theorem subset_closure_image_Ici (he : IsEsakiaOrderCompactification e) (x : X) :
    Set.Ici (e x) ⊆ closure (e '' Set.Ici x) := he.2 x

protected theorem closure_image_Ici_eq (he : IsEsakiaOrderCompactification e) (x : X) :
    closure (e '' Set.Ici x) = Set.Ici (e x) :=
  (isEsakiaOrderCompactification_iff_closure_eq.mp he).2 x

end IsEsakiaOrderCompactification

/-- Bundled same-universe Heyting order-compactification $(Y, e)$ of `X : Type u`. -/
structure HeytingOrderCompactification (X : Type u) [PartialOrder X] [TopologicalSpace X]
    extends OrderCompactification X where
  /-- `EsakiaSpace` structure on the compactification carrier. -/
  [esakiaSpace : EsakiaSpace carrier]

namespace HeytingOrderCompactification

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

instance instCoeSort : CoeSort (HeytingOrderCompactification X) (Type u) :=
  ⟨fun C ↦ C.toOrderCompactification.carrier⟩

/-- `EsakiaSpace` structure on the carrier of a `HeytingOrderCompactification X`. -/
instance instEsakiaSpaceCarrier (C : HeytingOrderCompactification X) :
    EsakiaSpace C.toOrderCompactification.carrier :=
  C.esakiaSpace

instance instIsOrderZeroDimensional (C : HeytingOrderCompactification X) :
    IsOrderZeroDimensional C :=
  PriestleySpace.instIsOrderZeroDimensional

instance instIsEsakiaSpace (C : HeytingOrderCompactification X) : IsEsakiaSpace C :=
  ⟨inferInstance, C.esakiaSpace⟩

/-- Forget the `EsakiaSpace` condition to obtain a `PriestleyOrderCompactification X`. -/
@[expose] def toPriestleyOrderCompactification (C : HeytingOrderCompactification X) :
    PriestleyOrderCompactification X where
  toOrderCompactification := C.toOrderCompactification
  priestleySpace := C.esakiaSpace.toPriestleySpace

@[simp, grind =] lemma coe_toPriestleyOrderCompactification
    (C : HeytingOrderCompactification X) :
    (C.toPriestleyOrderCompactification : Type u) = C := rfl

@[simp, grind =] theorem toPriestleyOrderCompactification_emb
    (C : HeytingOrderCompactification X) :
    C.toPriestleyOrderCompactification.emb = C.emb := rfl

theorem toOrderCompactification_injective :
    Function.Injective (toOrderCompactification (X := X)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl

theorem toPriestleyOrderCompactification_injective :
    Function.Injective (toPriestleyOrderCompactification (X := X)) :=
  fun _ _ h ↦ toOrderCompactification_injective (congrArg
    PriestleyOrderCompactification.toOrderCompactification h)

/-- Bundle a `PriestleyOrderCompactification X` whose carrier satisfies `EsakiaSpace` as a
`HeytingOrderCompactification X`. -/
@[expose] def ofPriestleyOrderCompactification (C : PriestleyOrderCompactification X)
    [EsakiaSpace C] : HeytingOrderCompactification X where
  toOrderCompactification := C.toOrderCompactification
  esakiaSpace := ‹EsakiaSpace C›

theorem isHeytingOrderCompactification_emb (C : HeytingOrderCompactification X) :
    IsHeytingOrderCompactification C.emb :=
  ⟨C.isOrderCompactification_emb, C.esakiaSpace⟩

/-- Induced dominance preorder $\preceq_H$ on Heyting order-compactifications of `X`. -/
instance instPreorder : Preorder (HeytingOrderCompactification X) :=
  Preorder.lift toOrderCompactification

@[grind =] theorem le_iff {C₁ C₂ : HeytingOrderCompactification X} :
    C₁ ≤ C₂ ↔ C₁.toOrderCompactification ≤ C₂.toOrderCompactification := Iff.rfl

@[simp, grind =] theorem toPriestleyOrderCompactification_le_iff
    {C₁ C₂ : HeytingOrderCompactification X} :
    C₁.toPriestleyOrderCompactification ≤ C₂.toPriestleyOrderCompactification ↔ C₁ ≤ C₂ := Iff.rfl

end HeytingOrderCompactification

/-- Bundled same-universe Esakia order-compactification $(Y, e)$ of `X : Type u`. -/
structure EsakiaOrderCompactification (X : Type u) [PartialOrder X] [TopologicalSpace X]
    extends HeytingOrderCompactification X where
  /-- Density of `emb '' Set.Ici x` in `Set.Ici (emb x)` for every `x : X`. -/
  subset_closure_image_Ici' : ∀ x : X, Set.Ici (emb x) ⊆ closure (emb '' Set.Ici x)

namespace EsakiaOrderCompactification

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

instance instCoeSort : CoeSort (EsakiaOrderCompactification X) (Type u) :=
  ⟨fun C ↦ (C.toHeytingOrderCompactification : Type u)⟩

theorem toHeytingOrderCompactification_injective :
    Function.Injective (toHeytingOrderCompactification (X := X)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl

/-- Underlying `PriestleyOrderCompactification X` of an Esakia order-compactification. -/
@[expose] def toPriestleyOrderCompactification (C : EsakiaOrderCompactification X) :
    PriestleyOrderCompactification X :=
  C.toHeytingOrderCompactification.toPriestleyOrderCompactification

theorem isEsakiaOrderCompactification_emb (C : EsakiaOrderCompactification X) :
    IsEsakiaOrderCompactification C.emb :=
  ⟨C.isHeytingOrderCompactification_emb, C.subset_closure_image_Ici'⟩

theorem subset_closure_image_Ici (C : EsakiaOrderCompactification X) (x : X) :
    Set.Ici (C.emb x) ⊆ closure (C.emb '' Set.Ici x) :=
  C.subset_closure_image_Ici' x

theorem closure_image_Ici_eq (C : EsakiaOrderCompactification X) (x : X) :
    closure (C.emb '' Set.Ici x) = Set.Ici (C.emb x) :=
  C.isEsakiaOrderCompactification_emb.closure_image_Ici_eq x

/-- Bundle a `PriestleyOrderCompactification X` whose embedding satisfies
`IsEsakiaOrderCompactification` as an `EsakiaOrderCompactification X`. -/
@[expose] def ofPriestleyOrderCompactification (C : PriestleyOrderCompactification X)
    (hC : IsEsakiaOrderCompactification C.emb) : EsakiaOrderCompactification X where
  toHeytingOrderCompactification :=
    @HeytingOrderCompactification.ofPriestleyOrderCompactification X _ _ C hC.1.esakiaSpace
  subset_closure_image_Ici' := hC.2

/-- Induced dominance preorder $\preceq_E$ (restriction of $\preceq_H$) on Esakia
order-compactifications of `X`. -/
instance instPreorder : Preorder (EsakiaOrderCompactification X) :=
  Preorder.lift toHeytingOrderCompactification

@[grind =] theorem le_iff {C₁ C₂ : EsakiaOrderCompactification X} :
    C₁ ≤ C₂ ↔ C₁.toHeytingOrderCompactification ≤ C₂.toHeytingOrderCompactification := Iff.rfl

@[simp, grind =] theorem toHeytingOrderCompactification_le_iff
    {C₁ C₂ : EsakiaOrderCompactification X} :
    C₁.toHeytingOrderCompactification ≤ C₂.toHeytingOrderCompactification ↔ C₁ ≤ C₂ := Iff.rfl

@[simp, grind =] theorem toPriestleyOrderCompactification_le_iff
    {C₁ C₂ : EsakiaOrderCompactification X} :
    C₁.toPriestleyOrderCompactification ≤ C₂.toPriestleyOrderCompactification ↔ C₁ ≤ C₂ := Iff.rfl

end EsakiaOrderCompactification

/-- A Priestley order-compactification `C` of `X` is a Heyting order-compactification if and only
if its Priestley basis $\mathcal{R}_C$ is a Heyting basis. -/
theorem PriestleyOrderCompactification.isHeytingOrderCompactification_iff_isHeytingBasis
    {X : Type u} [PartialOrder X] [TopologicalSpace X] (C : PriestleyOrderCompactification X) :
    IsHeytingOrderCompactification C.emb ↔
      IsHeytingBasis (C.priestleyBasis : Set (Upset X)) := by
  rw [isHeytingOrderCompactification_iff_priestley,
    and_iff_right C.isPriestleyOrderCompactification_emb, isHeytingBasis_iff,
    and_iff_right C.priestleyBasis.isPriestleyBasis]
  refine ⟨fun hEsa ↦ ⟨C.priestleyBasis.isPriestleyRing, fun ⦃U V⦄ hU hV ↦ ?_⟩, fun hHeyt ↦ ?_⟩
  · have : EsakiaSpace C := hEsa
    let iso := C.clopenUpperSetOrderIsoBasis
    let u : ClopenUpperSet C := iso.symm ⟨U, hU⟩
    let v : ClopenUpperSet C := iso.symm ⟨V, hV⟩
    refine ⟨(iso (u ⇨ v)).1, (iso (u ⇨ v)).2, fun ⦃Z⦄ hZ ↦ ?_⟩
    let z : C.priestleyBasis := ⟨Z, hZ⟩
    change z ≤ iso (u ⇨ v) ↔ z ⊓ ⟨U, hU⟩ ≤ ⟨V, hV⟩
    rw [← iso.symm.le_iff_le, OrderIso.symm_apply_apply, le_himp_iff, ← map_inf,
      iso.symm.le_iff_le]
  · have hEsaSpec : EsakiaSpace (PriestleySpectrum C.priestleyBasis) :=
      @PriestleySpectrum.instEsakiaSpaceOfHeytingAlgebra C.priestleyBasis hHeyt.heytingAlgebra
    exact @esakiaSpace_of_esakiaIso C (PriestleySpectrum C.priestleyBasis) _ _ _ _ hEsaSpec
      C.compactificationPriestleyBasisEquiv.toEsakiaIso.symm

/-- A Priestley order-compactification `C` of `X` is an Esakia order-compactification if and only
if its Priestley basis $\mathcal{R}_C$ is an Esakia basis. -/
theorem PriestleyOrderCompactification.isEsakiaOrderCompactification_iff_isEsakiaBasis
    {X : Type u} [PartialOrder X] [TopologicalSpace X] (C : PriestleyOrderCompactification X) :
    IsEsakiaOrderCompactification C.emb ↔
      IsEsakiaBasis (C.priestleyBasis : Set (Upset X)) := by
  refine ⟨fun ⟨hHeyt, hDense⟩ ↦ ?_, fun hEsaB ↦ ?_⟩
  · have : EsakiaSpace C := hHeyt.esakiaSpace
    refine isEsakiaBasis_iff_isPriestleyBasis_and_himp_mem.mpr
      ⟨C.priestleyBasis.isPriestleyBasis, fun ⦃E F⦄ ⟨U, hEU⟩ ⟨V, hFV⟩ ↦ ⟨U ⇨ V, ?_⟩⟩
    ext x
    simp only [SetLike.mem_coe, Upset.mem_himp_iff, Set.mem_preimage, ClopenUpperSet.mem_himp_iff]
    refine ⟨fun hx y hxy hyU ↦ ?_, fun hx x' hxx' hx'E ↦ ?_⟩
    · by_contra hyV
      have hy_inter : y ∈ Set.Ici (C.emb x) ∩ ((U : Set C) \ V) := ⟨hxy, hyU, hyV⟩
      have hopen : IsOpen ((U : Set C) \ V) := (U.isClopen.diff V.isClopen).isOpen
      obtain ⟨_, ⟨hx'UV, z, hxz, rfl⟩⟩ :=
        mem_closure_iff.mp (hDense x hy_inter.1) ((U : Set C) \ V) hopen hy_inter.2
      have hzE : z ∈ E := by rw [← SetLike.mem_coe, hEU]; exact hx'UV.1
      have hzF : z ∈ F := hx z hxz hzE
      rw [← SetLike.mem_coe, hFV] at hzF
      exact hx'UV.2 hzF
    · rw [← SetLike.mem_coe, hEU] at hx'E
      have h := hx (C.emb x') (C.isTopOrderEmbedding_emb.monotone hxx') hx'E
      rwa [← SetLike.mem_coe, hFV]
  · have hHeyt : IsHeytingOrderCompactification C.emb :=
      (C.isHeytingOrderCompactification_iff_isHeytingBasis).mpr hEsaB.isHeytingBasis
    refine ⟨hHeyt, ?_⟩
    let RB : EsakiaBasis X := ⟨C.priestleyBasis, hEsaB⟩
    let isoRB : C.priestleyBasis ≃o RB :=
      { toFun := fun U ↦ ⟨U.1, U.2⟩
        invFun := fun U ↦ ⟨U.1, U.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let φ : PriestleySpectrum RB ≃ₑ C :=
      (PriestleySpectrum.equivOfOrderIso isoRB).trans
        C.compactificationPriestleyBasisEquiv.toEsakiaIso
    have hφ_eval : ∀ x : X, φ (RB.toPriestleyBasis.eval x) = C.emb x := fun x ↦ by
      change C.compactificationPriestleyBasisEquiv.toEsakiaIso
        (PriestleySpectrum.equivOfOrderIso isoRB (RB.toPriestleyBasis.eval x)) = C.emb x
      have heq : PriestleySpectrum.equivOfOrderIso isoRB (RB.toPriestleyBasis.eval x) =
          C.priestleyBasis.eval x :=
        PriestleySpectrum.ext fun _ ↦ Iff.rfl
      rw [heq]
      exact C.compactificationPriestleyBasisEquiv.map_emb x
    intro x y hxy
    rw [mem_closure_iff]
    intro O hOo hyO
    let p₀ : PriestleySpectrum RB := RB.toPriestleyBasis.eval x
    let q : PriestleySpectrum RB := φ.symm y
    have hpq : p₀ ≤ q := by
      have : φ p₀ ≤ φ q := by simpa [p₀, q, hφ_eval x] using hxy
      exact φ.map_rel_iff.mp this
    have hqO : q ∈ φ ⁻¹' O := by simpa [q] using hyO
    obtain ⟨U₀, V₀, hqUV, hUVO⟩ :=
      IsOrderZeroDimensional.exists_clopenUpperSet_sdiff_of_isOpen
        (hOo.preimage φ.continuous_toFun) hqO
    let E : RB := (PriestleySpectrum.clopenUpperSetOrderIso RB).symm U₀
    let F : RB := (PriestleySpectrum.clopenUpperSetOrderIso RB).symm V₀
    have hU₀ : U₀ = PriestleySpectrum.toClopenUpperSet E :=
      ((PriestleySpectrum.clopenUpperSetOrderIso RB).apply_symm_apply U₀).symm
    have hV₀ : V₀ = PriestleySpectrum.toClopenUpperSet F :=
      ((PriestleySpectrum.clopenUpperSetOrderIso RB).apply_symm_apply V₀).symm
    have hp_not_himp : p₀ ∉ PriestleySpectrum.toClopenUpperSet (E ⇨ F) := by
      rw [RB.toClopenUpperSet_himp E F, ClopenUpperSet.mem_himp_iff]
      intro hall
      have hqE : q ∈ PriestleySpectrum.toClopenUpperSet E := by rw [← hU₀]; exact hqUV.1
      have hqF : q ∈ PriestleySpectrum.toClopenUpperSet F := hall q hpq hqE
      rw [← hV₀] at hqF
      exact hqUV.2 hqF
    have hx_not_himp : x ∉ (E ⇨ F : RB).1 := hp_not_himp
    rw [RB.val_himp, Upset.mem_himp_iff] at hx_not_himp
    push Not at hx_not_himp
    obtain ⟨z, hxz, hzE, hzF⟩ := hx_not_himp
    let pz : PriestleySpectrum RB := RB.toPriestleyBasis.eval z
    have hpz_UV : pz ∈ (U₀ : Set (PriestleySpectrum RB)) \ V₀ := by
      rw [hU₀, hV₀]
      exact ⟨hzE, hzF⟩
    have hO : φ pz ∈ O := hUVO hpz_UV
    rw [hφ_eval z] at hO
    exact ⟨C.emb z, hO, z, hxz, rfl⟩

/-- The Heyting basis $\mathcal{R}_C$ associated with a bundled `HeytingOrderCompactification X`.
-/
@[expose] def HeytingOrderCompactification.heytingBasis {X : Type u} [PartialOrder X]
    [TopologicalSpace X] (C : HeytingOrderCompactification X) : HeytingBasis X where
  carrier := C.toPriestleyOrderCompactification.priestleyBasis
  isHeytingBasis' :=
    (C.toPriestleyOrderCompactification.isHeytingOrderCompactification_iff_isHeytingBasis).mp
      C.isHeytingOrderCompactification_emb

/-- Spectral Heyting order-compactification associated with a `HeytingBasis X`. -/
@[expose] noncomputable def HeytingBasis.compactification {X : Type u} [PartialOrder X]
    [TopologicalSpace X] (R : HeytingBasis X) : HeytingOrderCompactification X :=
  have h : IsHeytingOrderCompactification R.toPriestleyBasis.compactification.emb := by
    rw [PriestleyOrderCompactification.isHeytingOrderCompactification_iff_isHeytingBasis,
      R.toPriestleyBasis.priestleyBasis_compactification]
    exact R.isHeytingBasis
  @HeytingOrderCompactification.ofPriestleyOrderCompactification X _ _
    R.toPriestleyBasis.compactification h.esakiaSpace

/-- The Esakia basis $\mathcal{R}_C$ associated with a bundled `EsakiaOrderCompactification X`. -/
@[expose] def EsakiaOrderCompactification.esakiaBasis {X : Type u} [PartialOrder X]
    [TopologicalSpace X] (C : EsakiaOrderCompactification X) : EsakiaBasis X where
  carrier := C.toPriestleyOrderCompactification.priestleyBasis
  isEsakiaBasis' :=
    (C.toPriestleyOrderCompactification.isEsakiaOrderCompactification_iff_isEsakiaBasis).mp
      C.isEsakiaOrderCompactification_emb

/-- Spectral Esakia order-compactification associated with an `EsakiaBasis X`. -/
@[expose] noncomputable def EsakiaBasis.compactification {X : Type u} [PartialOrder X]
    [TopologicalSpace X] (R : EsakiaBasis X) : EsakiaOrderCompactification X :=
  EsakiaOrderCompactification.ofPriestleyOrderCompactification
    R.toPriestleyBasis.compactification <| by
      rw [PriestleyOrderCompactification.isEsakiaOrderCompactification_iff_isEsakiaBasis,
        R.toPriestleyBasis.priestleyBasis_compactification]
      exact R.isEsakiaBasis

end CompactificationsAndTheorem411

end Papers.arxiv_2512_22042
