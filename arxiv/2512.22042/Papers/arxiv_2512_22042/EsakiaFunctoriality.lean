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

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Papers.arxiv_2512_22042.LocallyEsakia

/-!
# Explicit Spectral Lifts, Esakia's Lemma, and Reflective Functoriality of $\eta_0$

Formalization of the category $\mathsf{OZD}$ of order-zero-dimensional spaces and the left adjoint
$\eta_0 : \mathsf{OZD} \to \mathsf{Pries}$, the explicit intersection and preimage formulas for the
unique spectral lift $\eta_0 f$ (Proposition 5.6), Esakia's lemma for down-directed families of
closed or compact subsets (Proposition 5.7 and Remark 5.8), preservation of p-morphisms under
$\eta_0 f$ (Proposition 5.9), and the reflective adjunction $\eta_0 \dashv \iota$ between
$\mathsf{LocEsa}$ and $\mathsf{Esa}$ (Theorem 5.10) from the second half of Section 5 of Rodrigo
Nicolau Almeida, Guram Bezhanishvili, and Nick Bezhanishvili, *Esakia order-compactifications and
locally Esakia spaces* (`arXiv:2512.22042v1`), formalized in Lean under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.22042».OZDCat`,
  `Papers.«arxiv-2512.22042».priestleyToOZD`,
  `Papers.«arxiv-2512.22042».etaZeroLift`,
  `Papers.«arxiv-2512.22042».etaZeroLift_evalPriestleySpectrum`,
  `Papers.«arxiv-2512.22042».existsUnique_etaZeroLift`,
  `Papers.«arxiv-2512.22042».etaZeroOZDFunctor`,
  `Papers.«arxiv-2512.22042».etaZeroOZDHomEquiv`,
  `Papers.«arxiv-2512.22042».etaZeroOZDAdjunction`,
  `Papers.«arxiv-2512.22042».instReflectivePriestleyToOZD`:
  the concrete category $\mathsf{OZD}$, unique lift $\eta_0 f : \eta_0 X \to Z$, and reflective
  adjunction $\eta_0 \dashv (\mathsf{Pries} \hookrightarrow \mathsf{OZD})$.
- `Papers.«arxiv-2512.22042».etaZeroLift_mem_sdiff_iff`,
  `Papers.«arxiv-2512.22042».singleton_etaZeroLift_eq_inter`:
  Proposition 5.6 giving the clopen-difference preimage characterization and singleton intersection
  formula $(\eta_0 f)(x) = \bigcap \mathcal{F}_x^f \cap \bigcap \mathcal{I}_x^f$.
- `Papers.«arxiv-2512.22042».esakia_lemma_of_isCompact`,
  `Papers.«arxiv-2512.22042».esakia_lemma_of_isClosed`,
  `Papers.«arxiv-2512.22042».esakia_lemma`:
  Esakia's lemma for down-directed compact families in order-closed posets (Remark 5.8) and closed
  families in compact Esakia spaces (Proposition 5.7).
- `Papers.«arxiv-2512.22042».isPMorphism_etaZeroLift_of_isOrderZeroDimensional`,
  `Papers.«arxiv-2512.22042».isPMorphism_etaZeroLift`:
  Proposition 5.9 showing that $\eta_0 f : \eta_0 X \to Z$ is a p-morphism whenever $f : X \to Z$
  is a continuous p-morphism into a compact Esakia space $Z$.
- `Papers.«arxiv-2512.22042».etaZeroLiftEsakiaHom`,
  `Papers.«arxiv-2512.22042».existsUnique_etaZeroLiftEsakiaHom`,
  `Papers.«arxiv-2512.22042».etaZeroLocEsaFunctor`,
  `Papers.«arxiv-2512.22042».etaZeroLocEsaHomEquiv`,
  `Papers.«arxiv-2512.22042».etaZeroLocEsaAdjunction`,
  `Papers.«arxiv-2512.22042».instReflectiveLocEsaInclusion`:
  Theorem 5.10 establishing $\eta_0 : \mathsf{LocEsa} \to \mathsf{Esa}$ as left adjoint to the full
  subcategory inclusion $\mathsf{Esa} \hookrightarrow \mathsf{LocEsa}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2512.22042v1`), Section 5 (lines 1193–1399):
- Category $\mathsf{OZD}$ and adjunction $\eta_0 \dashv (\mathsf{Pries} \hookrightarrow
  \mathsf{OZD})$ (line 1193): `OZDCat`, `priestleyToOZD`, `etaZeroLift`, `existsUnique_etaZeroLift`,
  `etaZeroOZDFunctor`, `etaZeroOZDHomEquiv`, `etaZeroOZDAdjunction`, `instReflectivePriestleyToOZD`.
- Proposition 5.6 (lines 1197–1283): `singleton_etaZeroLift_eq_inter` and
  `etaZeroLift_mem_sdiff_iff`.
- Proposition 5.7 (lines 1308–1317) and Remark 5.8 (lines 1319–1325): `esakia_lemma`,
  `esakia_lemma_of_isClosed`, `esakia_lemma_of_isCompact`.
- Proposition 5.9 (lines 1329–1369): `isPMorphism_etaZeroLift`,
  `isPMorphism_etaZeroLift_of_isOrderZeroDimensional`.
- Theorem 5.10 (lines 1393–1399): `etaZeroLiftEsakiaHom`, `existsUnique_etaZeroLiftEsakiaHom`,
  `etaZeroLocEsaFunctor`, `etaZeroLocEsaHomEquiv`, `etaZeroLocEsaAdjunction`,
  `instReflectiveLocEsaInclusion`.
-/

public section

namespace Papers.arxiv_2512_22042

open CategoryTheory Set TopologicalSpace Topology
open scoped EsakiaIso

universe u

/-! ### 1. Category $\mathsf{OZD}$, lift $\eta_0 f$, and Priestley reflection -/

section OZDCategoryAndAdjunction

/-- The concrete category $\mathsf{OZD}$ of partially ordered order-zero-dimensional spaces and
continuous order-preserving maps. -/
structure OZDCat where
  /-- The underlying partially ordered order-zero-dimensional space. -/
  carrier : Type u
  /-- Partial order on `carrier`. -/
  [partialOrder : PartialOrder carrier]
  /-- Topology on `carrier`. -/
  [topSpace : TopologicalSpace carrier]
  [isOrderZeroDimensional : IsOrderZeroDimensional carrier]

namespace OZDCat

/-- Coercion of an object of `OZDCat.{u}` to its underlying carrier type. -/
instance instCoeSort : CoeSort OZDCat.{u} (Type u) := ⟨OZDCat.carrier⟩

attribute [coe] OZDCat.carrier

/-- Partial order on the underlying space of an object of `OZDCat.{u}`. -/
instance instPartialOrder (X : OZDCat.{u}) : PartialOrder X.carrier := X.partialOrder

/-- Topology on the underlying space of an object of `OZDCat.{u}`. -/
instance instTopologicalSpace (X : OZDCat.{u}) : TopologicalSpace X.carrier := X.topSpace

/-- Order-zero-dimensionality of the underlying space of an object of `OZDCat.{u}`. -/
instance instIsOrderZeroDimensional (X : OZDCat.{u}) : IsOrderZeroDimensional X.carrier :=
  X.isOrderZeroDimensional

/-- Bundle a partially ordered order-zero-dimensional space as an object of `OZDCat.{u}`. -/
abbrev of (X : Type u) [PartialOrder X] [TopologicalSpace X] [IsOrderZeroDimensional X] :
    OZDCat.{u} := ⟨X⟩

theorem coe_of (X : Type u) [PartialOrder X] [TopologicalSpace X] [IsOrderZeroDimensional X] :
    (of X : Type u) = X := rfl

/-- Bundled morphisms in `OZDCat.{u}` wrapping continuous monotone maps `X →Co Y`. -/
@[ext] structure Hom (X Y : OZDCat.{u}) where
  /-- The underlying continuous monotone map `X →Co Y`. -/
  hom' : X →Co Y

/-- Category structure on `OZDCat.{u}`. -/
instance instCategory : Category OZDCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨ContinuousOrderHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `OZDCat.{u}` via `· →Co ·`. -/
instance instConcreteCategory : ConcreteCategory OZDCat.{u} (· →Co ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Underlying continuous monotone map `X →Co Y` of a morphism in `OZDCat.{u}`. -/
abbrev Hom.hom {X Y : OZDCat.{u}} (f : Hom X Y) : X →Co Y :=
  ConcreteCategory.hom (C := OZDCat.{u}) f

section Morphisms
variable {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [IsOrderZeroDimensional X]
  [PartialOrder Y] [TopologicalSpace Y] [IsOrderZeroDimensional Y]

/-- Bundle a continuous monotone map `X →Co Y` as a morphism in `OZDCat.{u}`. -/
abbrev ofHom (f : X →Co Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := OZDCat.{u}) f

@[simp, grind =] lemma hom_ofHom (f : X →Co Y) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_apply (f : X →Co Y) (x : X) : (ofHom f) x = f x := rfl
end Morphisms

@[ext] lemma ext {X Y : OZDCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[ext] lemma hom_ext {X Y : OZDCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

@[simp] lemma hom_id {X : OZDCat.{u}} : (𝟙 X : X ⟶ X).hom = ContinuousOrderHom.id X := rfl

@[simp] lemma hom_comp {X Y Z : OZDCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp] lemma ofHom_hom {X Y : OZDCat.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

/-- Default inhabitant of `OZDCat.{u}` given by `PUnit`. -/
instance instInhabited : Inhabited OZDCat.{u} := ⟨of PUnit⟩

/-- Categorical isomorphism in `OZDCat.{u}` induced by an order-homeomorphism `X ≃ₑ Y`. -/
@[expose] def Iso.mk {X Y : OZDCat.{u}} (e : X ≃ₑ Y) : X ≅ Y where
  hom := ofHom e.toEsakiaHom.toContinuousOrderHom
  inv := ofHom e.symm.toEsakiaHom.toContinuousOrderHom
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := ext fun y ↦ e.apply_symm_apply y

@[simp] lemma Iso.mk_hom {X Y : OZDCat.{u}} (e : X ≃ₑ Y) :
    (Iso.mk e).hom = ofHom e.toEsakiaHom.toContinuousOrderHom := rfl

@[simp] lemma Iso.mk_inv {X Y : OZDCat.{u}} (e : X ≃ₑ Y) :
    (Iso.mk e).inv = ofHom e.symm.toEsakiaHom.toContinuousOrderHom := rfl

end OZDCat

/-- Canonical full subcategory inclusion functor $\mathsf{Pries} \hookrightarrow \mathsf{OZD}$. -/
@[expose] def priestleyToOZD : PriestleyCat.{u} ⥤ OZDCat.{u} where
  obj X := OZDCat.of X
  map f := OZDCat.ofHom f.hom

@[simp, grind =] lemma priestleyToOZD_obj (X : PriestleyCat.{u}) :
    priestleyToOZD.obj X = OZDCat.of X := rfl

@[simp, grind =] lemma priestleyToOZD_map {X Y : PriestleyCat.{u}} (f : X ⟶ Y) :
    priestleyToOZD.map f = OZDCat.ofHom f.hom := rfl

/-- Fullness of $\mathsf{Pries} \hookrightarrow \mathsf{OZD}$. -/
instance instFullPriestleyToOZD : priestleyToOZD.{u}.Full where
  map_surjective f := ⟨PriestleyCat.ofHom f.hom, rfl⟩

/-- Faithfulness of $\mathsf{Pries} \hookrightarrow \mathsf{OZD}$. -/
instance instFaithfulPriestleyToOZD : priestleyToOZD.{u}.Faithful where
  map_injective h := PriestleyCat.hom_ext (congrArg OZDCat.Hom.hom h)

/-- Canonical continuous order-preserving lift $\eta_0 f : \eta_0 X \to Z$ of `f : X →Co Z` into a
compact Priestley space `Z`. -/
@[expose] noncomputable def etaZeroLift {X Z : Type*} [Preorder X] [TopologicalSpace X]
    [PartialOrder Z] [TopologicalSpace Z] [CompactSpace Z] [PriestleySpace Z] (f : X →Co Z) :
    PriestleySpectrum (ClopenUpperSet X) →Co Z :=
  (evalPriestleyIso Z).symm.toEsakiaHom.toContinuousOrderHom.comp
    (PriestleySpectrum.comap (ClopenUpperSet.comap f))

lemma etaZeroLift_def {X Z : Type*} [Preorder X] [TopologicalSpace X]
    [PartialOrder Z] [TopologicalSpace Z] [CompactSpace Z] [PriestleySpace Z] (f : X →Co Z) :
    etaZeroLift f =
      (evalPriestleyIso Z).symm.toEsakiaHom.toContinuousOrderHom.comp
        (PriestleySpectrum.comap (ClopenUpperSet.comap f)) := rfl

@[simp, grind =] theorem evalPriestleySpectrum_etaZeroLift {X Z : Type*} [Preorder X]
    [TopologicalSpace X] [PartialOrder Z] [TopologicalSpace Z] [CompactSpace Z]
    [PriestleySpace Z] (f : X →Co Z) (P : PriestleySpectrum (ClopenUpperSet X)) :
    evalPriestleySpectrum (etaZeroLift f P) =
      PriestleySpectrum.comap (ClopenUpperSet.comap f) P := by
  change evalPriestleyIso Z ((evalPriestleyIso Z).symm
    (PriestleySpectrum.comap (ClopenUpperSet.comap f) P)) = _
  exact (evalPriestleyIso Z).apply_symm_apply _

/-- The spectral lift `etaZeroLift f` extends `f` along `evalPriestleySpectrum`. -/
@[simp, grind =] theorem etaZeroLift_evalPriestleySpectrum {X Z : Type*} [Preorder X]
    [TopologicalSpace X] [PartialOrder Z] [TopologicalSpace Z] [CompactSpace Z]
    [PriestleySpace Z] (f : X →Co Z) (x : X) :
    etaZeroLift f (evalPriestleySpectrum x) = f x := by
  apply evalPriestleySpectrum_injective
  rw [evalPriestleySpectrum_etaZeroLift, comap_comap_evalPriestleySpectrum]

/-- Two continuous maps out of `PriestleySpectrum (ClopenUpperSet X)` into a Hausdorff space `Z`
coincide whenever they agree on `evalPriestleySpectrum x` for all `x : X`. -/
theorem eq_of_comp_evalPriestleySpectrum_eq {X Z : Type*} [Preorder X] [TopologicalSpace X]
    [TopologicalSpace Z] [T2Space Z] {g₁ g₂ : PriestleySpectrum (ClopenUpperSet X) → Z}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h : ∀ x : X, g₁ (evalPriestleySpectrum x) = g₂ (evalPriestleySpectrum x)) :
    g₁ = g₂ :=
  Continuous.ext_on denseRange_evalPriestleySpectrum hg₁ hg₂
    (by rintro _ ⟨x, rfl⟩; exact h x)

/-- Universal property of $\eta_0 X$: every continuous order-preserving map `f : X →Co Z` from a
preordered topological space `X` (in particular any order-zero-dimensional space `X`) into a compact
Priestley space `Z` has `etaZeroLift f` as its unique continuous order-preserving extension along
`evalPriestleySpectrum`. -/
theorem existsUnique_etaZeroLift {X Z : Type*} [Preorder X] [TopologicalSpace X]
    [PartialOrder Z] [TopologicalSpace Z] [CompactSpace Z] [PriestleySpace Z] (f : X →Co Z) :
    ∃! g : PriestleySpectrum (ClopenUpperSet X) →Co Z,
      ∀ x : X, g (evalPriestleySpectrum x) = f x := by
  have : T2Space Z := PriestleySpace.isOrderHausdorff.t2Space
  refine ⟨etaZeroLift f, etaZeroLift_evalPriestleySpectrum f, fun g hg ↦ ?_⟩
  ext P
  exact congrFun (eq_of_comp_evalPriestleySpectrum_eq g.continuous_toFun
    (etaZeroLift f).continuous_toFun fun x ↦
      (hg x).trans (etaZeroLift_evalPriestleySpectrum f x).symm) P

/-- Banaschewski–Priestley compactification functor $\eta_0 : \mathsf{OZD} \to \mathsf{Pries}$. -/
@[expose] noncomputable def etaZeroOZDFunctor : OZDCat.{u} ⥤ PriestleyCat.{u} where
  obj X := PriestleyCat.of (PriestleySpectrum (ClopenUpperSet X))
  map {X Y} f := PriestleyCat.ofHom
    (etaZeroLift (evalPriestleyContinuousOrderHom.comp f.hom))
  map_id X := PriestleyCat.ext fun P ↦ congrFun
    (eq_of_comp_evalPriestleySpectrum_eq (etaZeroLift _).continuous_toFun continuous_id fun x ↦ by
      change etaZeroLift (evalPriestleyContinuousOrderHom.comp (𝟙 X : X ⟶ X).hom)
        (evalPriestleySpectrum x) = evalPriestleySpectrum x
      rw [etaZeroLift_evalPriestleySpectrum]
      rfl) P
  map_comp {X Y Z} f g := PriestleyCat.ext fun P ↦ congrFun
    (eq_of_comp_evalPriestleySpectrum_eq (etaZeroLift _).continuous_toFun
      ((etaZeroLift (evalPriestleyContinuousOrderHom.comp g.hom)).continuous_toFun.comp
        (etaZeroLift (evalPriestleyContinuousOrderHom.comp f.hom)).continuous_toFun) fun x ↦ by
        change etaZeroLift (evalPriestleyContinuousOrderHom.comp (f ≫ g).hom)
            (evalPriestleySpectrum x) =
          etaZeroLift (evalPriestleyContinuousOrderHom.comp g.hom)
            (etaZeroLift (evalPriestleyContinuousOrderHom.comp f.hom) (evalPriestleySpectrum x))
        rw [etaZeroLift_evalPriestleySpectrum, etaZeroLift_evalPriestleySpectrum]
        change evalPriestleySpectrum ((f ≫ g).hom x) =
          etaZeroLift (evalPriestleyContinuousOrderHom.comp g.hom)
            (evalPriestleySpectrum (f.hom x))
        rw [etaZeroLift_evalPriestleySpectrum]
        rfl) P

@[simp, grind =] lemma etaZeroOZDFunctor_obj (X : OZDCat.{u}) :
    etaZeroOZDFunctor.obj X = PriestleyCat.of (PriestleySpectrum (ClopenUpperSet X)) := rfl

@[simp] lemma etaZeroOZDFunctor_map {X Y : OZDCat.{u}} (f : X ⟶ Y) :
    etaZeroOZDFunctor.map f =
      PriestleyCat.ofHom (etaZeroLift (evalPriestleyContinuousOrderHom.comp f.hom)) := rfl

@[grind =] theorem etaZeroOZDFunctor_map_evalPriestleySpectrum {X Y : OZDCat.{u}}
    (f : X ⟶ Y) (x : X) :
    etaZeroOZDFunctor.map f (evalPriestleySpectrum x) = evalPriestleySpectrum (f x) :=
  etaZeroLift_evalPriestleySpectrum (evalPriestleyContinuousOrderHom.comp f.hom) x

/-- Hom-set bijection $(\eta_0 X \longrightarrow Z) \simeq (X \longrightarrow Z)$ between
`PriestleyCat.{u}` and `OZDCat.{u}`. -/
noncomputable def etaZeroOZDHomEquiv (X : OZDCat.{u}) (Z : PriestleyCat.{u}) :
    (etaZeroOZDFunctor.obj X ⟶ Z) ≃ (X ⟶ priestleyToOZD.obj Z) where
  toFun g := OZDCat.ofHom ((g.hom : PriestleySpectrum (ClopenUpperSet X) →Co Z.carrier).comp
    evalPriestleyContinuousOrderHom)
  invFun f := PriestleyCat.ofHom (etaZeroLift (f.hom : X →Co Z.carrier))
  left_inv g := by
    have : T2Space Z := PriestleySpace.isOrderHausdorff.t2Space
    exact PriestleyCat.ext fun P ↦ congrFun
      (eq_of_comp_evalPriestleySpectrum_eq
        (etaZeroLift ((g.hom : PriestleySpectrum (ClopenUpperSet X) →Co Z.carrier).comp
          evalPriestleyContinuousOrderHom)).continuous_toFun
        g.hom.continuous_toFun fun x ↦
          etaZeroLift_evalPriestleySpectrum
            ((g.hom : PriestleySpectrum (ClopenUpperSet X) →Co Z.carrier).comp
              evalPriestleyContinuousOrderHom) x) P
  right_inv f := by
    let fh : X →Co Z.carrier := f.hom
    exact OZDCat.ext fun x ↦ etaZeroLift_evalPriestleySpectrum fh x

/-- Left-adjointness of $\eta_0 : \mathsf{OZD} \to \mathsf{Pries}$ to the inclusion
$\mathsf{Pries} \hookrightarrow \mathsf{OZD}$. -/
noncomputable def etaZeroOZDAdjunction : etaZeroOZDFunctor.{u} ⊣ priestleyToOZD.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := etaZeroOZDHomEquiv
      homEquiv_naturality_left_symm := fun {X' X Z} f g ↦ by
        have : T2Space Z := PriestleySpace.isOrderHausdorff.t2Space
        let fg : X' →Co Z := (f ≫ g).hom
        let gh : X →Co Z := g.hom
        exact PriestleyCat.ext fun P ↦ congrFun
          (eq_of_comp_evalPriestleySpectrum_eq
            (etaZeroLift fg).continuous_toFun
            ((etaZeroLift gh).continuous_toFun.comp
              (etaZeroOZDFunctor.map f).hom.continuous_toFun)
            fun x ↦ by
              change etaZeroLift fg (evalPriestleySpectrum x) =
                etaZeroLift gh (etaZeroOZDFunctor.map f (evalPriestleySpectrum x))
              rw [etaZeroLift_evalPriestleySpectrum, etaZeroOZDFunctor_map_evalPriestleySpectrum,
                etaZeroLift_evalPriestleySpectrum]
              rfl) P
      homEquiv_naturality_right := fun _ _ ↦ OZDCat.ext fun _ ↦ rfl }

/-- Reflectivity of the subcategory $\mathsf{Pries}$ inside $\mathsf{OZD}$. -/
noncomputable instance instReflectivePriestleyToOZD : Reflective priestleyToOZD.{u} where
  L := etaZeroOZDFunctor.{u}
  adj := etaZeroOZDAdjunction.{u}

end OZDCategoryAndAdjunction

/-! ### 2. Explicit construction and preimage characterization of $\eta_0 f$ -/

section ExplicitConstructionOfLifts

variable {X Z : Type*} [Preorder X] [TopologicalSpace X]
  [PartialOrder Z] [TopologicalSpace Z] [CompactSpace Z] [PriestleySpace Z]

/-- Membership of `etaZeroLift f P` in a clopen upper set `U` of `Z` reduces to membership of
`ClopenUpperSet.comap f U` in the prime filter `P`. -/
@[simp, grind =] theorem etaZeroLift_mem_clopenUpperSet_iff (f : X →Co Z)
    (P : PriestleySpectrum (ClopenUpperSet X)) (U : ClopenUpperSet Z) :
    etaZeroLift f P ∈ U ↔ ClopenUpperSet.comap f U ∈ P := by
  change (evalPriestleyIso Z).symm (PriestleySpectrum.comap (ClopenUpperSet.comap f) P) ∈ U ↔ _
  rw [mem_evalPriestleyIso_symm_iff, PriestleySpectrum.mem_comap_iff]

/-- Preimage characterization of `etaZeroLift f` on clopen upset differences: for every
`P : PriestleySpectrum (ClopenUpperSet X)` and `U, V : ClopenUpperSet Z`, `etaZeroLift f P ∈ U \ V`
holds if and only if `ClopenUpperSet.comap f U ∈ P` and `ClopenUpperSet.comap f V ∉ P`. -/
theorem etaZeroLift_mem_sdiff_iff (f : X →Co Z) (P : PriestleySpectrum (ClopenUpperSet X))
    (U V : ClopenUpperSet Z) :
    etaZeroLift f P ∈ (U : Set Z) \ V ↔
      ClopenUpperSet.comap f U ∈ P ∧ ClopenUpperSet.comap f V ∉ P := by
  simp only [Set.mem_sdiff, SetLike.mem_coe, etaZeroLift_mem_clopenUpperSet_iff f P]

/-- Explicit singleton intersection formula for `etaZeroLift f`: for each prime filter `P` in
`PriestleySpectrum (ClopenUpperSet X)`, `{etaZeroLift f P}` equals the intersection of
`upperClosure (closure (f '' U))` over `U ∈ P` with `lowerClosure (closure (f '' Vᶜ))` over
`V ∉ P`. -/
theorem singleton_etaZeroLift_eq_inter (f : X →Co Z)
    (P : PriestleySpectrum (ClopenUpperSet X)) :
    ({etaZeroLift f P} : Set Z) =
      (⋂ U ∈ {U : ClopenUpperSet X | U ∈ P},
        (upperClosure (closure (f '' (U : Set X))) : Set Z)) ∩
      (⋂ V ∈ {V : ClopenUpperSet X | V ∉ P},
        (lowerClosure (closure (f '' (V : Set X)ᶜ)) : Set Z)) := by
  let z₀ : Z := etaZeroLift f P
  apply Set.Subset.antisymm
  · rw [Set.singleton_subset_iff]
    refine ⟨Set.mem_iInter₂.mpr fun U (hU : U ∈ P) ↦ ?_,
      Set.mem_iInter₂.mpr fun V (hV : V ∉ P) ↦ ?_⟩
    · by_contra hz₀_not
      let K : Set Z := closure (f '' (U : Set X))
      have hdisj : Disjoint (upperClosure K : Set Z) (lowerClosure ({z₀} : Set Z)) := by
        rw [Set.disjoint_left]
        intro w hwK hwz₀
        obtain ⟨_, rfl : _ = z₀, hwle⟩ := mem_lowerClosure.mp hwz₀
        exact hz₀_not ((upperClosure K).upper hwle hwK)
      obtain ⟨W, hKW, hz₀W⟩ := PriestleySpace.exists_clopenUpperSet_of_disjoint_closed
        isClosed_closure isClosed_singleton hdisj
      have hUW : U ≤ ClopenUpperSet.comap f W := fun x hxU ↦
        hKW (subset_closure ⟨x, hxU, rfl⟩)
      have hWP : ClopenUpperSet.comap f W ∈ P := P.mem_of_le hUW hU
      exact hz₀W rfl ((etaZeroLift_mem_clopenUpperSet_iff f P W).mpr hWP)
    · by_contra hz₀_not
      let L : Set Z := closure (f '' (V : Set X)ᶜ)
      have hdisj : Disjoint (upperClosure ({z₀} : Set Z) : Set Z) (lowerClosure L : Set Z) := by
        rw [Set.disjoint_left]
        intro w hwz₀ hwL
        obtain ⟨_, rfl : _ = z₀, hlew⟩ := mem_upperClosure.mp hwz₀
        exact hz₀_not ((lowerClosure L).lower hlew hwL)
      obtain ⟨W, hz₀W, hLW⟩ := PriestleySpace.exists_clopenUpperSet_of_disjoint_closed
        isClosed_singleton isClosed_closure hdisj
      have hWV : ClopenUpperSet.comap f W ≤ V := fun x hxW ↦ by
        by_contra hxV
        exact hLW (subset_closure ⟨x, hxV, rfl⟩) hxW
      have hWP : ClopenUpperSet.comap f W ∈ P :=
        (etaZeroLift_mem_clopenUpperSet_iff f P W).mp (hz₀W rfl)
      exact hV (P.mem_of_le hWV hWP)
  · rintro z ⟨hzF, hzI⟩
    rw [Set.mem_singleton_iff]
    by_contra hne
    rcases (show z ≠ z₀ from hne).not_le_or_not_ge with hnotle | hnotge
    · obtain ⟨W₀, hW₀cl, hW₀up, hzW₀, hz₀W₀⟩ := exists_isClopen_upper_of_not_le hnotle
      let W : ClopenUpperSet Z := ClopenUpperSet.ofIsClopen W₀ hW₀cl hW₀up
      have hWP : ClopenUpperSet.comap f W ∉ P := fun h ↦
        hz₀W₀ ((etaZeroLift_mem_clopenUpperSet_iff f P W).mpr h)
      have hz_mem : z ∈ (lowerClosure (closure
          (f '' (ClopenUpperSet.comap f W : Set X)ᶜ)) : Set Z) :=
        Set.mem_iInter₂.mp hzI (ClopenUpperSet.comap f W) hWP
      have hcl_sub : closure (f '' (ClopenUpperSet.comap f W : Set X)ᶜ) ⊆ (W : Set Z)ᶜ := by
        refine W.isClopen.compl.isClosed.closure_subset_iff.mpr ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      obtain ⟨w, hwcl, hzw⟩ := mem_lowerClosure.mp hz_mem
      exact hcl_sub hwcl (W.upper hzw hzW₀)
    · obtain ⟨W₀, hW₀cl, hW₀up, hz₀W₀, hzW₀⟩ := exists_isClopen_upper_of_not_le hnotge
      let W : ClopenUpperSet Z := ClopenUpperSet.ofIsClopen W₀ hW₀cl hW₀up
      have hWP : ClopenUpperSet.comap f W ∈ P :=
        (etaZeroLift_mem_clopenUpperSet_iff f P W).mp hz₀W₀
      have hz_mem : z ∈ (upperClosure (closure
          (f '' (ClopenUpperSet.comap f W : Set X))) : Set Z) :=
        Set.mem_iInter₂.mp hzF (ClopenUpperSet.comap f W) hWP
      have hcl_sub : closure (f '' (ClopenUpperSet.comap f W : Set X)) ⊆ (W : Set Z) := by
        refine W.isClopen.isClosed.closure_subset_iff.mpr ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      obtain ⟨w, hwcl, hwz⟩ := mem_upperClosure.mp hz_mem
      exact hzW₀ (W.upper hwz (hcl_sub hwcl))

end ExplicitConstructionOfLifts

/-! ### 3. Esakia's lemma and its compact-subset generalization (Proposition 5.7 & Remark 5.8) -/

section EsakiaLemma

/-- Generalized Esakia's lemma for compact subsets of a partially ordered space with an
order-closed topology: if `ℱ` is a nonempty down-directed family of compact subsets of `Y`, then
`lowerClosure (⋂ F ∈ ℱ, F) = ⋂ F ∈ ℱ, lowerClosure F`. -/
theorem esakia_lemma_of_isCompact {Y : Type*} [PartialOrder Y] [TopologicalSpace Y]
    [OrderClosedTopology Y] {ℱ : Set (Set Y)} (hℱ : ℱ.Nonempty)
    (hdir : DirectedOn (· ⊇ ·) ℱ) (hcomp : ∀ F ∈ ℱ, IsCompact F) :
    (lowerClosure (⋂ F ∈ ℱ, F) : Set Y) = ⋂ F ∈ ℱ, (lowerClosure F : Set Y) := by
  apply Set.Subset.antisymm
  · exact Set.subset_iInter₂ fun F hF ↦ lowerClosure_mono (Set.biInter_subset_of_mem hF)
  · intro y hy
    have : Nonempty ℱ := hℱ.to_subtype
    let t : ℱ → Set Y := fun F ↦ F.1 ∩ Set.Ici y
    have htd : Directed (· ⊇ ·) t := fun F₁ F₂ ↦ by
      obtain ⟨G, hG, hGF₁, hGF₂⟩ := hdir F₁.1 F₁.2 F₂.1 F₂.2
      exact ⟨⟨G, hG⟩, Set.inter_subset_inter_left _ hGF₁, Set.inter_subset_inter_left _ hGF₂⟩
    have htn : ∀ F : ℱ, (t F).Nonempty := fun F ↦ by
      obtain ⟨z, hzF, hyz⟩ := mem_lowerClosure.mp (Set.mem_iInter₂.mp hy F.1 F.2)
      exact ⟨z, hzF, hyz⟩
    have htc : ∀ F : ℱ, IsCompact (t F) := fun F ↦
      (hcomp F.1 F.2).inter_right (isClosed_Ici (a := y))
    have htcl : ∀ F : ℱ, IsClosed (t F) := fun F ↦ (htc F).isClosed
    obtain ⟨z, hz⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
    obtain ⟨F₀⟩ := ‹Nonempty ℱ›
    refine mem_lowerClosure.mpr ⟨z, Set.mem_iInter₂.mpr fun F hF ↦ ?_,
      (Set.mem_iInter.mp hz F₀).2⟩
    exact (Set.mem_iInter.mp hz ⟨F, hF⟩).1

/-- Esakia's lemma for any nonempty down-directed family of closed subsets of a compact Esakia
space `X` (without requiring individual subsets to be nonempty). -/
theorem esakia_lemma_of_isClosed {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [CompactSpace X] [EsakiaSpace X] {ℱ : Set (Set X)} (hℱ : ℱ.Nonempty)
    (hdir : DirectedOn (· ⊇ ·) ℱ) (hclosed : ∀ F ∈ ℱ, IsClosed F) :
    (lowerClosure (⋂ F ∈ ℱ, F) : Set X) = ⋂ F ∈ ℱ, (lowerClosure F : Set X) :=
  esakia_lemma_of_isCompact hℱ hdir fun F hF ↦ (hclosed F hF).isCompact

/-- Esakia's lemma: for any compact Esakia space `X` and any nonempty down-directed family `ℱ` of
nonempty closed subsets of `X`, `lowerClosure (⋂ F ∈ ℱ, F) = ⋂ F ∈ ℱ, lowerClosure F`. -/
theorem esakia_lemma {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] {ℱ : Set (Set X)} (hℱ : ℱ.Nonempty)
    (hdir : DirectedOn (· ⊇ ·) ℱ) (hclosed : ∀ F ∈ ℱ, F.Nonempty ∧ IsClosed F) :
    (lowerClosure (⋂ F ∈ ℱ, F) : Set X) = ⋂ F ∈ ℱ, (lowerClosure F : Set X) :=
  esakia_lemma_of_isClosed hℱ hdir fun F hF ↦ (hclosed F hF).2

end EsakiaLemma

/-! ### 4. Preservation of p-morphisms under $\eta_0$ (Proposition 5.9) -/

section LiftingsArePMorphisms

private lemma IsPMorphism.preimage_lowerClosure {X Z : Type*} [Preorder X] [Preorder Z]
    {f : X → Z} (hf : IsPMorphism f) (S : Set Z) :
    f ⁻¹' (lowerClosure S : Set Z) = (lowerClosure (f ⁻¹' S) : Set X) := by
  ext x
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_lowerClosure]
  refine ⟨fun ⟨z, hzS, hfxz⟩ ↦ ?_, fun ⟨x', hx'S, hxx'⟩ ↦ ⟨f x', hx'S, hf.monotone hxx'⟩⟩
  obtain ⟨x', hxx', rfl⟩ := hf.exists_map_eq_of_map_le hfxz
  exact ⟨x', hzS, hxx'⟩

private lemma lowerClosure_preimage_etaZeroLift_sdiff_eq {X Z : Type*} [PartialOrder X]
    [TopologicalSpace X] [IsOrderZeroDimensional X] [PartialOrder Z] [TopologicalSpace Z]
    [CompactSpace Z] [EsakiaSpace Z] {f : X →Co Z} (hf : IsPMorphism f)
    (U V : ClopenUpperSet Z) :
    (lowerClosure (etaZeroLift f ⁻¹' ((U : Set Z) \ V)) :
        Set (PriestleySpectrum (ClopenUpperSet X))) =
      etaZeroLift f ⁻¹' (lowerClosure ((U : Set Z) \ V) : Set Z) := by
  let R : PriestleyBasis X := PriestleyBasis.clopenUpperSetPriestleyBasis X
  let isoR : R ≃o ClopenUpperSet X :=
    { toFun := R.toClopenUpperSet
      invFun := fun B ↦ ⟨Upset.ofClopenUpperSet B, B.isClopen⟩
      left_inv := fun A ↦ Subtype.ext (Upset.ext fun _ ↦ Iff.rfl)
      right_inv := fun B ↦ SetLike.ext fun _ ↦ Iff.rfl
      map_rel_iff' := Iff.rfl }
  let φ : PriestleySpectrum (ClopenUpperSet X) ≃ₑ PriestleySpectrum R :=
    PriestleySpectrum.equivOfOrderIso isoR
  have hmem_φ : ∀ (A : R) (P : PriestleySpectrum (ClopenUpperSet X)),
      A ∈ φ P ↔ isoR A ∈ P := fun _ _ ↦ Iff.rfl
  let E : R := isoR.symm (ClopenUpperSet.comap f U)
  let F : R := isoR.symm (ClopenUpperSet.comap f V)
  let W : R := isoR.symm (ClopenUpperSet.comap f (U ⇨ V))
  have hW : W.1 = E.1 ⇨ F.1 := by
    ext x
    change x ∈ f ⁻¹' ((U ⇨ V : ClopenUpperSet Z) : Set Z) ↔
      x ∈ ((E.1 ⇨ F.1 : Upset X) : Set X)
    rw [ClopenUpperSet.coe_himp, Set.preimage_compl, hf.preimage_lowerClosure, Set.preimage_sdiff,
      Upset.coe_himp]
    rfl
  have hclaim := R.lowerClosure_basicOpen_sdiff_eq_compl_of_himp_mem hW
  have hsdiff : etaZeroLift f ⁻¹' ((U : Set Z) \ V) =
      φ ⁻¹' (PriestleySpectrum.basicOpen E \ PriestleySpectrum.basicOpen F) := by
    ext Q
    simp only [Set.mem_preimage, Set.mem_sdiff, SetLike.mem_coe,
      etaZeroLift_mem_clopenUpperSet_iff, PriestleySpectrum.mem_basicOpen_iff, hmem_φ]
    rw [isoR.apply_symm_apply, isoR.apply_symm_apply]
  have hlow_φ : ∀ T : Set (PriestleySpectrum R),
      (lowerClosure (φ ⁻¹' T) : Set (PriestleySpectrum (ClopenUpperSet X))) =
        φ ⁻¹' (lowerClosure T : Set (PriestleySpectrum R)) := fun T ↦ by
    ext P
    simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_preimage]
    refine ⟨fun ⟨Q, hQT, hPQ⟩ ↦ ⟨φ Q, hQT, φ.map_le_map_iff.mpr hPQ⟩, ?_⟩
    rintro ⟨Q', hQ'T, hPQ'⟩
    refine ⟨φ.symm Q', ?_, ?_⟩
    · simpa using hQ'T
    · exact φ.map_le_map_iff.mp (by simpa using hPQ')
  rw [hsdiff, hlow_φ, hclaim]
  ext P
  have hUV_compl : (lowerClosure ((U : Set Z) \ V) : Set Z) =
      ((U ⇨ V : ClopenUpperSet Z) : Set Z)ᶜ := by
    rw [ClopenUpperSet.coe_himp, compl_compl]
  rw [hUV_compl]
  simp only [Set.mem_preimage, Set.mem_compl_iff, PriestleySpectrum.mem_basicOpen_iff, hmem_φ,
    SetLike.mem_coe, etaZeroLift_mem_clopenUpperSet_iff]
  rw [isoR.apply_symm_apply]

/-- For any order-zero-dimensional space `X`, compact Esakia space `Z`, and continuous p-morphism
`f : X →Co Z`, the spectral lift `etaZeroLift f : PriestleySpectrum (ClopenUpperSet X) →Co Z` is a
p-morphism. -/
theorem isPMorphism_etaZeroLift_of_isOrderZeroDimensional {X Z : Type*} [PartialOrder X]
    [TopologicalSpace X] [IsOrderZeroDimensional X] [PartialOrder Z] [TopologicalSpace Z]
    [CompactSpace Z] [EsakiaSpace Z] {f : X →Co Z} (hf : IsPMorphism f) :
    IsPMorphism (etaZeroLift f) := by
  have : IsOrderZeroDimensional Z := PriestleySpace.instIsOrderZeroDimensional
  refine ((isPMorphism_tfae (etaZeroLift f).monotone').out 4 1).mp fun y ↦ ?_
  let ℐ : Set (ClopenUpperSet Z × ClopenUpperSet Z) := {p | y ∈ (p.1 : Set Z) \ p.2}
  have hℐ_ne : ℐ.Nonempty := ⟨(⊤, ⊥), trivial, id⟩
  have hℐ_inter : (⋂ p ∈ ℐ, ((p.1 : Set Z) \ p.2)) = ({y} : Set Z) := by
    apply Set.Subset.antisymm
    · intro z hz
      rw [Set.mem_singleton_iff]
      by_contra hne
      rcases (show z ≠ y from hne).not_le_or_not_ge with hnotle | hnotge
      · obtain ⟨V₀, hV₀cl, hV₀up, hzV₀, hyV₀⟩ := exists_isClopen_upper_of_not_le hnotle
        let V : ClopenUpperSet Z := ClopenUpperSet.ofIsClopen V₀ hV₀cl hV₀up
        exact (Set.mem_iInter₂.mp hz (⊤, V) ⟨trivial, hyV₀⟩).2 hzV₀
      · obtain ⟨U₀, hU₀cl, hU₀up, hyU₀, hzU₀⟩ := exists_isClopen_upper_of_not_le hnotge
        let U : ClopenUpperSet Z := ClopenUpperSet.ofIsClopen U₀ hU₀cl hU₀up
        exact hzU₀ (Set.mem_iInter₂.mp hz (U, ⊥) ⟨hyU₀, id⟩).1
    · rw [Set.singleton_subset_iff]
      exact Set.mem_iInter₂.mpr fun _ hp ↦ hp
  let sliceZ : ClopenUpperSet Z × ClopenUpperSet Z → Set Z := fun p ↦ (p.1 : Set Z) \ p.2
  let sliceX : ClopenUpperSet Z × ClopenUpperSet Z → Set (PriestleySpectrum (ClopenUpperSet X)) :=
    fun p ↦ etaZeroLift f ⁻¹' sliceZ p
  have hdirZ : DirectedOn (· ⊇ ·) (sliceZ '' ℐ) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
    let q : ClopenUpperSet Z × ClopenUpperSet Z := (p₁.1 ⊓ p₂.1, p₁.2 ⊔ p₂.2)
    have hq : q ∈ ℐ := ⟨⟨hp₁.1, hp₂.1⟩, fun h ↦ h.elim hp₁.2 hp₂.2⟩
    refine ⟨sliceZ q, ⟨q, hq, rfl⟩, ?_, ?_⟩
    · exact fun _ hz ↦ ⟨hz.1.1, fun h ↦ hz.2 (Or.inl h)⟩
    · exact fun _ hz ↦ ⟨hz.1.2, fun h ↦ hz.2 (Or.inr h)⟩
  have hdirX : DirectedOn (· ⊇ ·) (sliceX '' ℐ) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, hq₁, hq₂⟩ :=
      hdirZ (sliceZ p₁) ⟨p₁, hp₁, rfl⟩ (sliceZ p₂) ⟨p₂, hp₂, rfl⟩
    exact ⟨sliceX q, ⟨q, hq, rfl⟩, Set.preimage_mono hq₁, Set.preimage_mono hq₂⟩
  have hcompZ : ∀ F ∈ sliceZ '' ℐ, IsCompact F := by
    rintro _ ⟨p, -, rfl⟩
    exact (p.1.isClopen.diff p.2.isClopen).isClosed.isCompact
  have hcompX : ∀ F ∈ sliceX '' ℐ, IsCompact F := by
    rintro _ ⟨p, -, rfl⟩
    exact ((p.1.isClopen.diff p.2.isClopen).isClosed.preimage
      (etaZeroLift f).continuous_toFun).isCompact
  have hesaZ := esakia_lemma_of_isCompact (hℐ_ne.image sliceZ) hdirZ hcompZ
  have hesaX := esakia_lemma_of_isCompact (hℐ_ne.image sliceX) hdirX hcompX
  simp only [Set.biInter_image] at hesaZ hesaX
  have hpre_inter : (⋂ x ∈ ℐ, sliceX x) = etaZeroLift f ⁻¹' ({y} : Set Z) := by
    rw [← hℐ_inter]
    ext P
    simp [sliceX, sliceZ]
  have hIic : (lowerClosure ({y} : Set Z) : Set Z) = Set.Iic y := by
    ext z
    simp
  rw [hℐ_inter, hIic] at hesaZ
  rw [hpre_inter] at hesaX
  have heq : etaZeroLift f ⁻¹' Set.Iic y =
      (lowerClosure (etaZeroLift f ⁻¹' ({y} : Set Z)) :
        Set (PriestleySpectrum (ClopenUpperSet X))) := by
    rw [hesaZ, hesaX]
    ext P
    simp only [Set.mem_preimage, Set.mem_iInter, sliceX, sliceZ]
    refine forall₂_congr fun p _ ↦ ?_
    exact (Set.ext_iff.mp (lowerClosure_preimage_etaZeroLift_sdiff_eq hf p.1 p.2) P).symm
  exact heq.le

/-- For any E-order-zero-dimensional space `X`, compact Esakia space `Z`, and continuous p-morphism
`f : X →Co Z`, the unique spectral lift `etaZeroLift f : PriestleySpectrum (ClopenUpperSet X) →Co Z`
is a p-morphism. -/
theorem isPMorphism_etaZeroLift {X Z : Type*} [PartialOrder X] [TopologicalSpace X]
    [IsEOrderZeroDimensional X] [PartialOrder Z] [TopologicalSpace Z] [CompactSpace Z]
    [EsakiaSpace Z] {f : X →Co Z} (hf : IsPMorphism f) :
    IsPMorphism (etaZeroLift f) :=
  isPMorphism_etaZeroLift_of_isOrderZeroDimensional hf

end LiftingsArePMorphisms

/-! ### 5. Reflective adjunction $\eta_0 : \mathsf{LocEsa} \to \mathsf{Esa}$ (Theorem 5.10) -/

section LocEsaReflectiveAdjunction

/-- Bundled continuous p-morphism lift `EsakiaHom (PriestleySpectrum (ClopenUpperSet X)) Z` of a
continuous p-morphism `f : EsakiaHom X Z` from an E-order-zero-dimensional space `X` into a compact
Esakia space `Z`. -/
noncomputable def etaZeroLiftEsakiaHom {X Z : Type*} [PartialOrder X] [TopologicalSpace X]
    [IsEOrderZeroDimensional X] [PartialOrder Z] [TopologicalSpace Z] [CompactSpace Z]
    [EsakiaSpace Z] (f : EsakiaHom X Z) :
    EsakiaHom (PriestleySpectrum (ClopenUpperSet X)) Z :=
  (isPMorphism_etaZeroLift (f := f.toContinuousOrderHom) (isPMorphism_esakiaHom f)).toEsakiaHom
    (etaZeroLift f.toContinuousOrderHom).continuous_toFun

@[simp, grind =] theorem etaZeroLiftEsakiaHom_apply {X Z : Type*} [PartialOrder X]
    [TopologicalSpace X] [IsEOrderZeroDimensional X] [PartialOrder Z] [TopologicalSpace Z]
    [CompactSpace Z] [EsakiaSpace Z] (f : EsakiaHom X Z)
    (P : PriestleySpectrum (ClopenUpperSet X)) :
    etaZeroLiftEsakiaHom f P = etaZeroLift f.toContinuousOrderHom P :=
  IsPMorphism.toEsakiaHom_apply _ _ P

@[grind =] theorem etaZeroLiftEsakiaHom_evalPriestleySpectrum {X Z : Type*} [PartialOrder X]
    [TopologicalSpace X] [IsEOrderZeroDimensional X] [PartialOrder Z] [TopologicalSpace Z]
    [CompactSpace Z] [EsakiaSpace Z] (f : EsakiaHom X Z) (x : X) :
    etaZeroLiftEsakiaHom f (evalPriestleySpectrum x) = f x := by
  rw [etaZeroLiftEsakiaHom_apply, etaZeroLift_evalPriestleySpectrum]
  rfl

/-- Unique extension property in $\mathsf{Esa}$: every continuous p-morphism `f : EsakiaHom X Z`
from an E-order-zero-dimensional space `X` into a compact Esakia space `Z` has
`etaZeroLiftEsakiaHom f` as its unique `EsakiaHom` extension along `evalPriestleySpectrum`. -/
theorem existsUnique_etaZeroLiftEsakiaHom {X Z : Type*} [PartialOrder X] [TopologicalSpace X]
    [IsEOrderZeroDimensional X] [PartialOrder Z] [TopologicalSpace Z] [CompactSpace Z]
    [EsakiaSpace Z] (f : EsakiaHom X Z) :
    ∃! g : EsakiaHom (PriestleySpectrum (ClopenUpperSet X)) Z,
      ∀ x : X, g (evalPriestleySpectrum x) = f x := by
  have : T2Space Z := PriestleySpace.isOrderHausdorff.t2Space
  refine ⟨etaZeroLiftEsakiaHom f, etaZeroLiftEsakiaHom_evalPriestleySpectrum f, fun g hg ↦ ?_⟩
  ext P
  exact congrFun (eq_of_comp_evalPriestleySpectrum_eq g.continuous_toFun
    (etaZeroLiftEsakiaHom f).continuous_toFun fun x ↦
      (hg x).trans (etaZeroLiftEsakiaHom_evalPriestleySpectrum f x).symm) P

/-- Esakia reflection functor $\eta_0 : \mathsf{LocEsa} \to \mathsf{Esa}$ sending a locally Esakia
space `X` to `PriestleySpectrum (ClopenUpperSet X)` and morphisms `f` to their unique p-morphism
lifts. -/
@[expose] noncomputable def etaZeroLocEsaFunctor : LocEsaCat.{u} ⥤ EsakiaCat.{u} where
  obj X := EsakiaCat.of (PriestleySpectrum (ClopenUpperSet X))
  map {X Y} f := EsakiaCat.ofHom (etaZeroLiftEsakiaHom ((etaZeroEmbEsakiaHom Y).comp f.hom))
  map_id X := EsakiaCat.ext fun P ↦ congrFun
    (eq_of_comp_evalPriestleySpectrum_eq
      (etaZeroLiftEsakiaHom ((etaZeroEmbEsakiaHom X).comp (𝟙 X : X ⟶ X).hom)).continuous_toFun
      continuous_id fun x ↦ by
        change etaZeroLiftEsakiaHom ((etaZeroEmbEsakiaHom X).comp (𝟙 X : X ⟶ X).hom)
          (evalPriestleySpectrum x) = evalPriestleySpectrum x
        rw [etaZeroLiftEsakiaHom_evalPriestleySpectrum]
        simp) P
  map_comp {X Y Z} f g := EsakiaCat.ext fun P ↦ congrFun
    (eq_of_comp_evalPriestleySpectrum_eq
      (etaZeroLiftEsakiaHom ((etaZeroEmbEsakiaHom Z).comp (f ≫ g).hom)).continuous_toFun
      ((etaZeroLiftEsakiaHom ((etaZeroEmbEsakiaHom Z).comp g.hom)).continuous_toFun.comp
        (etaZeroLiftEsakiaHom ((etaZeroEmbEsakiaHom Y).comp f.hom)).continuous_toFun) fun x ↦ by
        change etaZeroLiftEsakiaHom ((etaZeroEmbEsakiaHom Z).comp (f ≫ g).hom)
            (evalPriestleySpectrum x) =
          etaZeroLiftEsakiaHom ((etaZeroEmbEsakiaHom Z).comp g.hom)
            (etaZeroLiftEsakiaHom ((etaZeroEmbEsakiaHom Y).comp f.hom) (evalPriestleySpectrum x))
        rw [etaZeroLiftEsakiaHom_evalPriestleySpectrum,
          etaZeroLiftEsakiaHom_evalPriestleySpectrum]
        simp only [EsakiaHom.comp_apply, etaZeroEmbEsakiaHom_apply, LocEsaCat.hom_comp,
          etaZeroLiftEsakiaHom_evalPriestleySpectrum]) P

@[simp, grind =] lemma etaZeroLocEsaFunctor_obj (X : LocEsaCat.{u}) :
    etaZeroLocEsaFunctor.obj X = EsakiaCat.of (PriestleySpectrum (ClopenUpperSet X)) := rfl

@[simp] lemma etaZeroLocEsaFunctor_map {X Y : LocEsaCat.{u}} (f : X ⟶ Y) :
    etaZeroLocEsaFunctor.map f =
      EsakiaCat.ofHom (etaZeroLiftEsakiaHom ((etaZeroEmbEsakiaHom Y).comp f.hom)) := rfl

@[grind =] theorem etaZeroLocEsaFunctor_map_evalPriestleySpectrum {X Y : LocEsaCat.{u}}
    (f : X ⟶ Y) (x : X) :
    etaZeroLocEsaFunctor.map f (evalPriestleySpectrum x) = evalPriestleySpectrum (f x) := by
  change etaZeroLiftEsakiaHom ((etaZeroEmbEsakiaHom Y).comp f.hom) (evalPriestleySpectrum x) =
    evalPriestleySpectrum (f x)
  rw [etaZeroLiftEsakiaHom_evalPriestleySpectrum, EsakiaHom.comp_apply, etaZeroEmbEsakiaHom_apply]

/-- Hom-set bijection $(\eta_0 X \longrightarrow Z) \simeq (X \longrightarrow Z)$ between
`EsakiaCat.{u}` and `LocEsaCat.{u}`. -/
noncomputable def etaZeroLocEsaHomEquiv (X : LocEsaCat.{u}) (Z : EsakiaCat.{u}) :
    (etaZeroLocEsaFunctor.obj X ⟶ Z) ≃ (X ⟶ locEsaInclusion.obj Z) where
  toFun g := LocEsaCat.ofHom
    ((g.hom : EsakiaHom (PriestleySpectrum (ClopenUpperSet X)) Z.carrier).comp
      (etaZeroEmbEsakiaHom X))
  invFun f := EsakiaCat.ofHom (etaZeroLiftEsakiaHom (f.hom : EsakiaHom X Z.carrier))
  left_inv g := by
    have : T2Space Z := PriestleySpace.isOrderHausdorff.t2Space
    let g0 : EsakiaHom (PriestleySpectrum (ClopenUpperSet X)) Z.carrier := g.hom
    let ge : EsakiaHom X Z.carrier := g0.comp (etaZeroEmbEsakiaHom X)
    exact EsakiaCat.ext fun P ↦ congrFun
      (eq_of_comp_evalPriestleySpectrum_eq
        (etaZeroLiftEsakiaHom ge).continuous_toFun
        g0.continuous_toFun fun x ↦ by
          change etaZeroLiftEsakiaHom ge (evalPriestleySpectrum x) =
            g0 (evalPriestleySpectrum x)
          rw [etaZeroLiftEsakiaHom_evalPriestleySpectrum]
          change g0 (etaZeroEmbEsakiaHom X x) = g0 (evalPriestleySpectrum x)
          rw [etaZeroEmbEsakiaHom_apply]) P
  right_inv f := LocEsaCat.ext fun x ↦ by
    let fh : EsakiaHom X Z.carrier := f.hom
    change etaZeroLiftEsakiaHom fh (etaZeroEmbEsakiaHom X x) = fh x
    rw [etaZeroEmbEsakiaHom_apply, etaZeroLiftEsakiaHom_evalPriestleySpectrum]

/-- Left-adjointness of $\eta_0 : \mathsf{LocEsa} \to \mathsf{Esa}$ to the full subcategory
inclusion $\mathsf{Esa} \hookrightarrow \mathsf{LocEsa}$. -/
noncomputable def etaZeroLocEsaAdjunction : etaZeroLocEsaFunctor.{u} ⊣ locEsaInclusion.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := etaZeroLocEsaHomEquiv
      homEquiv_naturality_left_symm := fun {X' X Z} f g ↦ by
        have : T2Space Z := PriestleySpace.isOrderHausdorff.t2Space
        let fg : EsakiaHom X' Z := (f ≫ g).hom
        let gh : EsakiaHom X Z := g.hom
        exact EsakiaCat.ext fun P ↦ congrFun
          (eq_of_comp_evalPriestleySpectrum_eq
            (etaZeroLiftEsakiaHom fg).continuous_toFun
            ((etaZeroLiftEsakiaHom gh).continuous_toFun.comp
              (etaZeroLocEsaFunctor.map f).hom.continuous_toFun) fun x ↦ by
              change etaZeroLiftEsakiaHom fg (evalPriestleySpectrum x) =
                etaZeroLiftEsakiaHom gh (etaZeroLocEsaFunctor.map f (evalPriestleySpectrum x))
              rw [etaZeroLiftEsakiaHom_evalPriestleySpectrum,
                etaZeroLocEsaFunctor_map_evalPriestleySpectrum,
                etaZeroLiftEsakiaHom_evalPriestleySpectrum]
              rfl) P
      homEquiv_naturality_right := fun _ _ ↦ LocEsaCat.ext fun _ ↦ rfl }

/-- Reflectivity of the subcategory $\mathsf{Esa}$ of compact Esakia spaces inside
$\mathsf{LocEsa}$. -/
noncomputable instance instReflectiveLocEsaInclusion : Reflective locEsaInclusion.{u} where
  L := etaZeroLocEsaFunctor.{u}
  adj := etaZeroLocEsaAdjunction.{u}

end LocEsaReflectiveAdjunction

end Papers.arxiv_2512_22042
