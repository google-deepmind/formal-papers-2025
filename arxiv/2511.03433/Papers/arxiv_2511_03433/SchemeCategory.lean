module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arvid Siqveland, "Categorical construction
   of Schemes", arXiv:2511.03433, https://arxiv.org/abs/2511.03433v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Mathlib.Geometry.RingedSpace.SheafedSpace
public import Mathlib.Geometry.RingedSpace.Stalks
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Papers.arxiv_2511_03433.AffineMorphism
public import Papers.arxiv_2511_03433.RegularFunctionsSheaf
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Categorical Schemes, Morphisms, and Equivalence with Classical Schemes

This module formalizes Definitions 5 and 6 and the categorical equivalence claim from the
Abstract and Section 3 of Arvid Siqveland, *Categorical construction of Schemes*
(`arXiv:2511.03433v1`), on canonical `Mathlib` carriers.

First, we define `CategoricalScheme` (Definition 5) as a `SheafedSpace CommRingCat.{u}`
locally isomorphic to `categoricalSpecObj A`, prove its equivalence with possessing an affine
open cover, verify that all stalks are local rings, and construct the forgetful maps to
`LocallyRingedSpace` and `AlgebraicGeometry.Scheme`.

Second, we define restriction `restrictSheafedSpaceHom` of `SheafedSpace` morphisms to open
subsets and formalize the discrepancy counterexample for the literal text of Definition 6: requiring
only a continuous map whose affine restrictions match `specComapTop φ` (`BareSchemeHom`)
collapses morphisms `Spec ℂ → Spec ℂ` to a subsingleton, whereas `AlgebraicGeometry.Scheme`
has distinct automorphisms (`id` and complex conjugation) with the same underlying map.

Third, we formalize the repaired morphism condition `IsAffineLocalRingedHom`, prove its
equivalence with stalk locality (`isAffineLocalRingedHom_iff_isLocalHom_stalkMap`), equip
`CategoricalScheme` with its `Category` instance, and construct the equivalence of categories
`categoricalSchemeEquivalence : CategoricalScheme.{u} ≌ AlgebraicGeometry.Scheme.{u}`.

Finally, we verify non-vacuity and exhibit a genuine non-affine scheme witness: the punctured
affine plane `puncturedAffinePlane` over `ℚ` is nonempty and is not isomorphic to any
`categoricalSpec A`.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_03433.CategoricalScheme`: locally affine sheafed spaces (`Definition 5`).
* `Papers.arxiv_2511_03433.categoricalSpec`: affine categorical scheme constructor.
* `Papers.arxiv_2511_03433.CategoricalScheme.toScheme`: conversion to
  `AlgebraicGeometry.Scheme`.
* `Papers.arxiv_2511_03433.restrictSheafedSpaceHom`: restriction of `SheafedSpace` morphisms.
* `Papers.arxiv_2511_03433.IsBareAffineLocalMap`, `Papers.arxiv_2511_03433.BareSchemeHom`,
  and `Papers.arxiv_2511_03433.not_equiv_bareSchemeHom_schemeHom`: counterexample showing
  that literal Definition 6 omits the sheaf comorphism.
* `Papers.arxiv_2511_03433.IsAffineLocalRingedHom`,
  `Papers.arxiv_2511_03433.isAffineLocalRingedHom_iff_isLocalHom_stalkMap`, and
  `Papers.arxiv_2511_03433.CategoricalScheme.Hom`: repaired morphisms of categorical schemes.
* `Papers.arxiv_2511_03433.categoricalSchemeEquivalence`: equivalence of categories
  `CategoricalScheme.{u} ≌ AlgebraicGeometry.Scheme.{u}`.
* `Papers.arxiv_2511_03433.puncturedAffinePlane`,
  `Papers.arxiv_2511_03433.puncturedAffinePlane_not_isAffine`, and
  `Papers.arxiv_2511_03433.puncturedAffinePlane_not_iso_categoricalSpec`: nonempty non-affine
  scheme witness.

## Source correspondence

* `S250.tex` (`arXiv:2511.03433v1`), Abstract (lines 29–30) and
  Section 3, Definitions 5–6 (lines 130–131, 142–143).

## Formalization Notes

* In `S250.tex` (`arXiv:2511.03433v1`, Section 3, lines
  142–143), Definition 6 literally defines a morphism of schemes as merely a continuous map
  $f : X \to Y$ whose restrictions to affine opens match a map induced by a ring homomorphism
  $\phi : A \to B$, omitting the sheaf comorphism $f^\sharp : \mathcal{O}_Y \to f_* \mathcal{O}_X$.
  Over $\mathbb{C}$, `PrimeSpectrum ℂ` is a singleton, so `BareSchemeHom` has at most one
  morphism `Spec ℂ → Spec ℂ` (`bareSchemeHom_specComplex_subsingleton`), whereas
  `AlgebraicGeometry.Spec (CommRingCat.of ℂ)` has distinct endomorphisms `𝟙` and complex
  conjugation sharing the same underlying map
  (`exists_two_distinct_scheme_hom_specComplex_same_base`). Requiring the full `SheafedSpace`
  restriction compatibility `IsAffineLocalRingedHom` repairs Definition 6 and yields the
  equivalence `categoricalSchemeEquivalence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_03433

open CategoryTheory Opposite TopologicalSpace TopologicalSpace.Opens AlgebraicGeometry

universe w v u

/-! ### Local helper lemmas -/

private theorem isLocalHom_of_isIso_commRingCat {R S : CommRingCat.{u}} (f : R ⟶ S) [IsIso f] :
    IsLocalHom f.hom :=
  isLocalHom_of_leftInverse (inv f).hom fun a ↦ by
    rw [← ConcreteCategory.comp_apply, IsIso.hom_inv_id, ConcreteCategory.id_apply]

private theorem isLocalHom_eqToHom_commRingCat {R S : CommRingCat.{u}} (h : R = S) :
    IsLocalHom (eqToHom h).hom :=
  isLocalHom_of_isIso_commRingCat (eqToHom h)

private theorem isLocalHom_sheafedSpace_iso_stalkMap {X Y : SheafedSpace CommRingCat.{u}}
    (f : X ⟶ Y) [IsIso f] (x : X.carrier) :
    IsLocalHom (f.hom.stalkMap x).hom := by
  have : IsIso f.hom := SheafedSpace.is_presheafedSpace_iso f
  have : IsIso (f.hom.stalkMap x) := PresheafedSpace.stalkMap.isIso f.hom x
  exact isLocalHom_of_isIso_commRingCat (f.hom.stalkMap x)

private theorem isLocalHom_ofRestrict_stalkMap {X : SheafedSpace CommRingCat.{u}}
    (U : Opens X.carrier) (x : U) :
    IsLocalHom ((X.ofRestrict U.isOpenEmbedding).hom.stalkMap x).hom := by
  have : IsIso ((X.ofRestrict U.isOpenEmbedding).hom.stalkMap x) :=
    PresheafedSpace.ofRestrict_stalkMap_isIso X.toPresheafedSpace U.isOpenEmbedding x
  exact isLocalHom_of_isIso_commRingCat ((X.ofRestrict U.isOpenEmbedding).hom.stalkMap x)

private theorem isLocalHom_commRing_comp {R S T : CommRingCat.{u}} {f : R ⟶ S} {g : S ⟶ T}
    (hf : IsLocalHom f.hom) (hg : IsLocalHom g.hom) : IsLocalHom (f ≫ g).hom := by
  rw [CommRingCat.hom_comp]
  exact @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ hg hf

/-! ### Definition 5: Categorical schemes and forgetful functors -/

/-- A categorical scheme (Definition 5) is a `SheafedSpace CommRingCat.{u}` covered by open
subsets whose restrictions are isomorphic to `categoricalSpecObj A` for commutative rings `A`. -/
structure CategoricalScheme extends SheafedSpace CommRingCat.{u} where
  /-- Every point admits an open neighborhood whose restriction is isomorphic to an affine
  spectrum `categoricalSpecObj A`. -/
  locally_affine :
    ∀ x : carrier, ∃ (U : Opens carrier) (_ : x ∈ U) (A : CommRingCat.{u}),
      Nonempty (toSheafedSpace.restrict U.isOpenEmbedding ≅ categoricalSpecObj A)

namespace CategoricalScheme

instance coeCarrier : CoeOut CategoricalScheme.{u} TopCat.{u} where
  coe X := X.carrier

instance coeSort : CoeSort CategoricalScheme.{u} (Type u) where
  coe X := X.carrier

instance instTopologicalSpace (X : CategoricalScheme.{u}) : TopologicalSpace X :=
  X.carrier.str

/-- A categorical scheme admits an affine open cover by spectra `categoricalSpecObj (A i)`. -/
theorem exists_affine_openCover (X : CategoricalScheme.{u}) :
    ∃ (ι : Type u) (U : ι → Opens X.carrier) (A : ι → CommRingCat.{u}),
      ⨆ i, U i = ⊤ ∧
        ∀ i, Nonempty
          (X.toSheafedSpace.restrict (U i).isOpenEmbedding ≅ categoricalSpecObj (A i)) := by
  choose U hU A hiso using X.locally_affine
  refine ⟨X.carrier, U, A, ?_, hiso⟩
  refine le_antisymm le_top fun x _ ↦ ?_
  exact Opens.mem_iSup.mpr ⟨x, hU x⟩

/-- Construct a `CategoricalScheme` from a `SheafedSpace CommRingCat.{u}` and an affine open
cover. -/
@[expose]
def ofAffineOpenCover {ι : Type*} (X : SheafedSpace CommRingCat.{u})
    (U : ι → Opens X.carrier) (hU : ⨆ i, U i = ⊤) (A : ι → CommRingCat.{u})
    (haff : ∀ i, Nonempty (X.restrict (U i).isOpenEmbedding ≅ categoricalSpecObj (A i))) :
    CategoricalScheme.{u} where
  toSheafedSpace := X
  locally_affine x := by
    have hx : x ∈ (⨆ i, U i) := hU ▸ trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨U i, hi, A i, haff i⟩

@[simp]
theorem ofAffineOpenCover_toSheafedSpace {ι : Type*} (X : SheafedSpace CommRingCat.{u})
    (U : ι → Opens X.carrier) (hU : ⨆ i, U i = ⊤) (A : ι → CommRingCat.{u})
    (haff : ∀ i, Nonempty (X.restrict (U i).isOpenEmbedding ≅ categoricalSpecObj (A i))) :
    (ofAffineOpenCover X U hU A haff).toSheafedSpace = X :=
  rfl

/-- Every stalk of a categorical scheme is a local ring. -/
theorem isLocalRing_stalk (X : CategoricalScheme.{u}) (x : X.carrier) :
    IsLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, hxU, A, ⟨e⟩⟩ := X.locally_affine x
  let xU : U := ⟨x, hxU⟩
  let 𝔭 : PrimeSpectrum.Top A := e.hom.hom.base xU
  have h1 : (X.toSheafedSpace.restrict U.isOpenEmbedding).presheaf.stalk xU ≅
      X.presheaf.stalk x :=
    X.toSheafedSpace.toPresheafedSpace.restrictStalkIso U.isOpenEmbedding xU
  have h2 : (categoricalSpecObj A).presheaf.stalk 𝔭 ≅
      (X.toSheafedSpace.restrict U.isOpenEmbedding).presheaf.stalk xU :=
    PresheafedSpace.stalkMap.stalkIso (SheafedSpace.forgetToPresheafedSpace.mapIso e) xU
  have h3 : (categoricalSpecObj A).presheaf.stalk 𝔭 ≅
      CommRingCat.of (Localization.AtPrime 𝔭.asIdeal) :=
    regularFunctionsStalkIso A 𝔭
  have hIso : CommRingCat.of (Localization.AtPrime 𝔭.asIdeal) ≅ X.presheaf.stalk x :=
    h3.symm ≪≫ h2 ≪≫ h1
  exact hIso.commRingCatIsoToRingEquiv.isLocalRing

/-- Underlying `LocallyRingedSpace` of a categorical scheme. -/
@[expose]
def toLocallyRingedSpace (X : CategoricalScheme.{u}) : LocallyRingedSpace.{u} where
  toSheafedSpace := X.toSheafedSpace
  isLocalRing := X.isLocalRing_stalk

theorem toLocallyRingedSpace_def (X : CategoricalScheme.{u}) :
    X.toLocallyRingedSpace = ⟨X.toSheafedSpace, X.isLocalRing_stalk⟩ :=
  rfl

@[simp]
theorem toLocallyRingedSpace_toSheafedSpace (X : CategoricalScheme.{u}) :
    X.toLocallyRingedSpace.toSheafedSpace = X.toSheafedSpace :=
  rfl

/-- Underlying `AlgebraicGeometry.Scheme` of a categorical scheme, lifting the `SheafedSpace`
affine charts via `categoricalSpecObjIsoSpec` to `LocallyRingedSpace` charts. -/
@[expose]
def toScheme (X : CategoricalScheme.{u}) : AlgebraicGeometry.Scheme.{u} where
  toLocallyRingedSpace := X.toLocallyRingedSpace
  local_affine x := by
    obtain ⟨U, hxU, A, ⟨e⟩⟩ := X.locally_affine x
    refine ⟨⟨U, hxU⟩, A, ⟨?_⟩⟩
    refine LocallyRingedSpace.isoOfSheafedSpaceIso ?_
    exact e ≪≫ categoricalSpecObjIsoSpec A

theorem toScheme_def (X : CategoricalScheme.{u}) :
    X.toScheme.toLocallyRingedSpace = X.toLocallyRingedSpace :=
  rfl

@[simp]
theorem toScheme_toLocallyRingedSpace (X : CategoricalScheme.{u}) :
    X.toScheme.toLocallyRingedSpace = X.toLocallyRingedSpace :=
  rfl

end CategoricalScheme

/-- Affine categorical scheme associated to a commutative ring `A : CommRingCat.{u}`. -/
@[expose]
def categoricalSpec (A : CommRingCat.{u}) : CategoricalScheme.{u} where
  toSheafedSpace := categoricalSpecObj A
  locally_affine _ := ⟨⊤, trivial, A, ⟨SheafedSpace.restrictTopIso (categoricalSpecObj A)⟩⟩

@[simp]
theorem categoricalSpec_toSheafedSpace (A : CommRingCat.{u}) :
    (categoricalSpec A).toSheafedSpace = categoricalSpecObj A :=
  rfl

/-! ### Restriction of `SheafedSpace` morphisms to open subsets -/

/-- Restriction of a `SheafedSpace` morphism `f : X ⟶ Y` to open subsets `U ⊆ X` and `V ⊆ Y`
satisfying `U ≤ f⁻¹(V)`. -/
def restrictSheafedSpaceHom {C : Type v} [Category.{w} C] {X Y : SheafedSpace C} (f : X ⟶ Y)
    {U : Opens X.carrier} {V : Opens Y.carrier} (hUV : U ≤ (Opens.map f.hom.base).obj V) :
    X.restrict U.isOpenEmbedding ⟶ Y.restrict V.isOpenEmbedding :=
  have hrange :
      Set.range ((X.toPresheafedSpace.ofRestrict U.isOpenEmbedding ≫ f.hom).base) ⊆
        Set.range ((Y.toPresheafedSpace.ofRestrict V.isOpenEmbedding).base) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨f.hom.base x.1, hUV x.2⟩, rfl⟩
  InducedCategory.homMk
    (@PresheafedSpace.IsOpenImmersion.lift _ _ _ _ _
      (Y.toPresheafedSpace.ofRestrict V.isOpenEmbedding)
      (PresheafedSpace.IsOpenImmersion.ofRestrict Y.toPresheafedSpace V.isOpenEmbedding)
      (X.toPresheafedSpace.ofRestrict U.isOpenEmbedding ≫ f.hom) hrange)

/-- The restricted morphism commutes with the canonical open-embedding inclusions `ofRestrict`. -/
@[reassoc (attr := simp)]
theorem restrictSheafedSpaceHom_comp_ofRestrict {C : Type v} [Category.{w} C]
    {X Y : SheafedSpace C} (f : X ⟶ Y) {U : Opens X.carrier} {V : Opens Y.carrier}
    (hUV : U ≤ (Opens.map f.hom.base).obj V) :
    restrictSheafedSpaceHom f hUV ≫ Y.ofRestrict V.isOpenEmbedding =
      X.ofRestrict U.isOpenEmbedding ≫ f := by
  have hrange :
      Set.range ((X.toPresheafedSpace.ofRestrict U.isOpenEmbedding ≫ f.hom).base) ⊆
        Set.range ((Y.toPresheafedSpace.ofRestrict V.isOpenEmbedding).base) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨f.hom.base x.1, hUV x.2⟩, rfl⟩
  exact InducedCategory.hom_ext
    (@PresheafedSpace.IsOpenImmersion.lift_fac _ _ _ _ _
      (Y.toPresheafedSpace.ofRestrict V.isOpenEmbedding)
      (PresheafedSpace.IsOpenImmersion.ofRestrict Y.toPresheafedSpace V.isOpenEmbedding)
      (X.toPresheafedSpace.ofRestrict U.isOpenEmbedding ≫ f.hom) hrange)

/-- Action of `restrictSheafedSpaceHom` on underlying points. -/
@[simp]
theorem restrictSheafedSpaceHom_base_apply {C : Type v} [Category.{w} C]
    {X Y : SheafedSpace C} (f : X ⟶ Y) {U : Opens X.carrier} {V : Opens Y.carrier}
    (hUV : U ≤ (Opens.map f.hom.base).obj V) (x : U) :
    (restrictSheafedSpaceHom f hUV).hom.base x = ⟨f.hom.base x.1, hUV x.2⟩ := by
  apply Subtype.ext
  have hcomp := congr_arg (fun α : X.restrict U.isOpenEmbedding ⟶ Y ↦ α.hom.base x)
    (restrictSheafedSpaceHom_comp_ofRestrict f hUV)
  exact hcomp

/-- Uniqueness of the restricted morphism via compatibility with `ofRestrict`. -/
theorem restrictSheafedSpaceHom_unique {C : Type v} [Category.{w} C]
    {X Y : SheafedSpace C} (f : X ⟶ Y) {U : Opens X.carrier} {V : Opens Y.carrier}
    (hUV : U ≤ (Opens.map f.hom.base).obj V)
    (g : X.restrict U.isOpenEmbedding ⟶ Y.restrict V.isOpenEmbedding)
    (hg : g ≫ Y.ofRestrict V.isOpenEmbedding = X.ofRestrict U.isOpenEmbedding ≫ f) :
    g = restrictSheafedSpaceHom f hUV := by
  rw [← cancel_mono (Y.ofRestrict V.isOpenEmbedding), hg,
    restrictSheafedSpaceHom_comp_ofRestrict]

@[simp]
theorem restrictSheafedSpaceHom_id {C : Type v} [Category.{w} C] (X : SheafedSpace C)
    (U : Opens X.carrier) :
    restrictSheafedSpaceHom (𝟙 X) (le_refl U) = 𝟙 (X.restrict U.isOpenEmbedding) := by
  symm
  refine restrictSheafedSpaceHom_unique (𝟙 X) (le_refl U) _ ?_
  rw [Category.id_comp, Category.comp_id]

theorem restrictSheafedSpaceHom_comp {C : Type v} [Category.{w} C]
    {X Y Z : SheafedSpace C} (f : X ⟶ Y) (g : Y ⟶ Z) {U : Opens X.carrier}
    {V : Opens Y.carrier} {W : Opens Z.carrier}
    (hUV : U ≤ (Opens.map f.hom.base).obj V) (hVW : V ≤ (Opens.map g.hom.base).obj W) :
    restrictSheafedSpaceHom f hUV ≫ restrictSheafedSpaceHom g hVW =
      restrictSheafedSpaceHom (f ≫ g) (hUV.trans ((Opens.map f.hom.base).monotone hVW)) := by
  refine restrictSheafedSpaceHom_unique (f ≫ g) _ _ ?_
  rw [Category.assoc, restrictSheafedSpaceHom_comp_ofRestrict,
    ← Category.assoc, restrictSheafedSpaceHom_comp_ofRestrict, Category.assoc]

private theorem isLocalHom_restrictSheafedSpaceHom_stalkMap {X Y : SheafedSpace CommRingCat.{u}}
    (f : X ⟶ Y) {U : Opens X.carrier} {V : Opens Y.carrier}
    (hUV : U ≤ (Opens.map f.hom.base).obj V) (x : U)
    (hx : IsLocalHom (f.hom.stalkMap x.1).hom) :
    IsLocalHom ((restrictSheafedSpaceHom f hUV).hom.stalkMap x).hom := by
  let g := restrictSheafedSpaceHom f hUV
  have hnat : g.hom ≫ (Y.ofRestrict V.isOpenEmbedding).hom =
      (X.ofRestrict U.isOpenEmbedding).hom ≫ f.hom :=
    congr_arg (fun α ↦ α.hom) (restrictSheafedSpaceHom_comp_ofRestrict f hUV)
  have hbase :
      (Y.ofRestrict V.isOpenEmbedding).hom.base (g.hom.base x) =
        f.hom.base ((X.ofRestrict U.isOpenEmbedding).hom.base x) :=
    congr_arg (fun α : (X.restrict U.isOpenEmbedding).toPresheafedSpace ⟶
      Y.toPresheafedSpace ↦ α.base x) hnat
  have hstalk := PresheafedSpace.stalkMap.congr_hom _ _ hnat x
  have hc1 := PresheafedSpace.stalkMap.comp g.hom (Y.ofRestrict V.isOpenEmbedding).hom x
  have hc2 := PresheafedSpace.stalkMap.comp (X.ofRestrict U.isOpenEmbedding).hom f.hom x
  rw [hc1, hc2] at hstalk
  have : IsIso ((Y.ofRestrict V.isOpenEmbedding).hom.stalkMap (g.hom.base x)) :=
    PresheafedSpace.ofRestrict_stalkMap_isIso Y.toPresheafedSpace V.isOpenEmbedding (g.hom.base x)
  have heq :
      g.hom.stalkMap x =
        inv ((Y.ofRestrict V.isOpenEmbedding).hom.stalkMap (g.hom.base x)) ≫
          eqToHom (congr_arg Y.presheaf.stalk hbase) ≫
          f.hom.stalkMap ((X.ofRestrict U.isOpenEmbedding).hom.base x) ≫
          (X.ofRestrict U.isOpenEmbedding).hom.stalkMap x := by
    rw [IsIso.eq_inv_comp]
    exact hstalk
  rw [heq]
  have h1 : IsLocalHom (inv ((Y.ofRestrict V.isOpenEmbedding).hom.stalkMap (g.hom.base x))).hom :=
    isLocalHom_of_isIso_commRingCat _
  have h2 : IsLocalHom (eqToHom (congr_arg Y.presheaf.stalk hbase)).hom :=
    isLocalHom_eqToHom_commRingCat _
  have h3 : IsLocalHom (f.hom.stalkMap ((X.ofRestrict U.isOpenEmbedding).hom.base x)).hom := hx
  have h4 : IsLocalHom ((X.ofRestrict U.isOpenEmbedding).hom.stalkMap x).hom :=
    isLocalHom_ofRestrict_stalkMap U x
  exact isLocalHom_commRing_comp h1 (isLocalHom_commRing_comp h2 (isLocalHom_commRing_comp h3 h4))

/-! ### Discrepancy counterexample for literal Definition 6 (bare continuous maps) -/

/-- Restricted continuous map `U ⟶ V` induced by `f : X ⟶ Y` when `U ≤ f⁻¹(V)`. -/
@[expose]
def restrictTopHom {X Y : TopCat.{u}} (f : X ⟶ Y) {U : Opens X} {V : Opens Y}
    (hUV : U ≤ (Opens.map f).obj V) : TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom
    ⟨fun x ↦ ⟨f x.1, hUV x.2⟩,
      (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp]
theorem restrictTopHom_apply {X Y : TopCat.{u}} (f : X ⟶ Y) {U : Opens X} {V : Opens Y}
    (hUV : U ≤ (Opens.map f).obj V) (x : U) :
    restrictTopHom f hUV x = ⟨f x.1, hUV x.2⟩ :=
  rfl

/-- Literal reading of Definition 6 (`S250.tex:142-143`): a continuous map `f : X → Y` whose
restrictions to affine charts agree topologically with `specComapTop φ` for some ring
homomorphism `φ : A →+* B`, omitting the sheaf comorphism. -/
def IsBareAffineLocalMap (X Y : CategoricalScheme.{u})
    (f : (X.carrier : TopCat.{u}) ⟶ (Y.carrier : TopCat.{u})) : Prop :=
  ∀ (U : Opens X.carrier) (V : Opens Y.carrier) (hUV : U ≤ (Opens.map f).obj V)
    (A B : CommRingCat.{u})
    (eU : X.toSheafedSpace.restrict U.isOpenEmbedding ≅ categoricalSpecObj B)
    (eV : Y.toSheafedSpace.restrict V.isOpenEmbedding ≅ categoricalSpecObj A),
    ∃ φ : A →+* B,
      eU.inv.hom.base ≫ restrictTopHom f hUV ≫ eV.hom.hom.base = specComapTop φ

/-- Bare continuous maps satisfying literal Definition 6 (`IsBareAffineLocalMap`). -/
abbrev BareSchemeHom (X Y : CategoricalScheme.{u}) :=
  {f : (X.carrier : TopCat.{u}) ⟶ (Y.carrier : TopCat.{u}) // IsBareAffineLocalMap X Y f}

/-- Since `PrimeSpectrum ℂ` is a singleton, there is at most one `BareSchemeHom` from
`Spec ℂ` to `Spec ℂ`. -/
theorem bareSchemeHom_specComplex_subsingleton :
    Subsingleton
      (BareSchemeHom (categoricalSpec (CommRingCat.of ℂ))
        (categoricalSpec (CommRingCat.of ℂ))) := by
  refine ⟨fun ⟨f, _⟩ ⟨g, _⟩ ↦ Subtype.ext ?_⟩
  ext x
  exact @Subsingleton.elim (PrimeSpectrum ℂ) _ (f x) (g x)

/-- In `AlgebraicGeometry.Scheme`, `Spec ℂ` admits two distinct endomorphisms (`𝟙` and complex
conjugation) having the exact same underlying continuous map. -/
theorem exists_two_distinct_scheme_hom_specComplex_same_base :
    ∃ f g : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ),
      f ≠ g ∧ f.base = g.base := by
  let f : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ) := 𝟙 _
  let g : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (starRingEnd ℂ))
  refine ⟨f, g, ?_, ?_⟩
  · intro hfg
    have hspec : Spec.map (𝟙 (CommRingCat.of ℂ)) =
        Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) := by
      simpa [f, g, Spec.map_id] using hfg
    have hring := Spec.map_injective hspec
    have hI := congr_arg (fun φ : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ ↦ φ Complex.I) hring
    change Complex.I = starRingEnd ℂ Complex.I at hI
    rw [Complex.conj_I] at hI
    have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination hI
    have hI0 : Complex.I = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    exact Complex.I_ne_zero hI0
  · ext x
    exact Subsingleton.elim _ _

/-- No equivalence can exist between `Spec ℂ ⟶ Spec ℂ` in `AlgebraicGeometry.Scheme` and
`BareSchemeHom (categoricalSpec (CommRingCat.of ℂ)) (categoricalSpec (CommRingCat.of ℂ))`. -/
theorem not_equiv_bareSchemeHom_schemeHom :
    IsEmpty
      ((Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ)) ≃
        BareSchemeHom (categoricalSpec (CommRingCat.of ℂ))
          (categoricalSpec (CommRingCat.of ℂ))) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨f, g, hne, _⟩ := exists_two_distinct_scheme_hom_specComplex_same_base
  have := bareSchemeHom_specComplex_subsingleton
  exact hne (e.injective (Subsingleton.elim (e f) (e g)))

/-! ### Repaired Definition 6: Affine-local ringed morphisms and equivalence with `Scheme` -/

/-- Repaired Definition 6: a morphism `f : X.toSheafedSpace ⟶ Y.toSheafedSpace` of sheafed
spaces is affine-local (`IsAffineLocalRingedHom`) if whenever `f` maps an affine open `U ≅ Spec B`
into an affine open `V ≅ Spec A`, the restricted `SheafedSpace` morphism `f|_U : U ⟶ V` agrees
under the chart isomorphisms with `categoricalSpecMap φ` for some ring homomorphism
`φ : A →+* B`. -/
def IsAffineLocalRingedHom {X Y : CategoricalScheme.{u}}
    (f : X.toSheafedSpace ⟶ Y.toSheafedSpace) : Prop :=
  ∀ (U : Opens X.carrier) (V : Opens Y.carrier) (hUV : U ≤ (Opens.map f.hom.base).obj V)
    (A B : CommRingCat.{u})
    (eU : X.toSheafedSpace.restrict U.isOpenEmbedding ≅ categoricalSpecObj B)
    (eV : Y.toSheafedSpace.restrict V.isOpenEmbedding ≅ categoricalSpecObj A),
    ∃ φ : A →+* B, eU.inv ≫ restrictSheafedSpaceHom f hUV ≫ eV.hom = categoricalSpecMap φ

theorem isBareAffineLocalMap_of_isAffineLocalRingedHom {X Y : CategoricalScheme.{u}}
    {f : X.toSheafedSpace ⟶ Y.toSheafedSpace} (hf : IsAffineLocalRingedHom f) :
    IsBareAffineLocalMap X Y f.hom.base := by
  intro U V hUV A B eU eV
  obtain ⟨φ, hφ⟩ := hf U V hUV A B eU eV
  refine ⟨φ, ?_⟩
  have hbase := congr_arg (fun α : categoricalSpecObj B ⟶ categoricalSpecObj A ↦ α.hom.base) hφ
  apply ConcreteCategory.hom_ext
  intro x
  let xB : (categoricalSpecObj B).carrier := x
  have hpt :
      eV.hom.hom.base ((restrictSheafedSpaceHom f hUV).hom.base (eU.inv.hom.base xB)) =
        (categoricalSpecMap φ).hom.base xB :=
    congr_arg
      (fun β : (categoricalSpecObj B).carrier ⟶ (categoricalSpecObj A).carrier ↦ β xB) hbase
  have hy :
      (restrictSheafedSpaceHom f hUV).hom.base (eU.inv.hom.base xB) =
        ⟨f.hom.base (eU.inv.hom.base xB).1, hUV (eU.inv.hom.base xB).2⟩ :=
    restrictSheafedSpaceHom_base_apply f hUV (eU.inv.hom.base xB)
  exact (congr_arg eV.hom.hom.base hy).symm.trans hpt

private def schemeRestrictToSheafedSpaceIso (X : CategoricalScheme.{u})
    (U : X.toScheme.Opens) :
    U.toScheme.toSheafedSpace ≅ X.toSheafedSpace.restrict U.isOpenEmbedding :=
  SheafedSpace.isoMk (Iso.refl _)

/-- Fundamental equivalence between affine-local `SheafedSpace` morphisms (repaired Definition 6)
and stalkwise local ring homomorphisms (`LocallyRingedSpace` morphisms). -/
theorem isAffineLocalRingedHom_iff_isLocalHom_stalkMap {X Y : CategoricalScheme.{u}}
    (f : X.toSheafedSpace ⟶ Y.toSheafedSpace) :
    IsAffineLocalRingedHom f ↔ ∀ x : X.carrier, IsLocalHom (f.hom.stalkMap x).hom := by
  constructor
  · intro hf x
    obtain ⟨V, hxV, A, ⟨eV⟩⟩ := Y.locally_affine (f.hom.base x)
    obtain ⟨U₀, hxU₀, _, ⟨_⟩⟩ := X.locally_affine x
    let W₀ : X.toScheme.Opens := U₀ ⊓ (Opens.map f.hom.base).obj V
    have hxW₀ : x ∈ W₀ := ⟨hxU₀, hxV⟩
    obtain ⟨U, hUaff, hxU, hUW₀⟩ := exists_isAffineOpen_mem_and_subset hxW₀
    let Uopen : Opens X.carrier := ⟨U.1, U.2⟩
    have hUV : Uopen ≤ (Opens.map f.hom.base).obj V := fun y hy ↦ (hUW₀ hy).2
    let B : CommRingCat.{u} := Γ(X.toScheme, U)
    let eU₁ : X.toSheafedSpace.restrict Uopen.isOpenEmbedding ≅ U.toScheme.toSheafedSpace :=
      (schemeRestrictToSheafedSpaceIso X U).symm
    let eU₂ : U.toScheme.toSheafedSpace ≅ Spec.sheafedSpaceObj B :=
      (Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace).mapIso
        hUaff.isoSpec
    let eU : X.toSheafedSpace.restrict Uopen.isOpenEmbedding ≅ categoricalSpecObj B :=
      eU₁ ≪≫ eU₂ ≪≫ (categoricalSpecObjIsoSpec B).symm
    obtain ⟨φ, hφ⟩ := hf Uopen V hUV A B eU eV
    let g : X.toSheafedSpace.restrict Uopen.isOpenEmbedding ⟶
        Y.toSheafedSpace.restrict V.isOpenEmbedding :=
      restrictSheafedSpaceHom f hUV
    let xU : (X.toSheafedSpace.restrict Uopen.isOpenEmbedding).carrier := ⟨x, hxU⟩
    have hg_eq : g = eU.hom ≫ (categoricalSpecMap φ ≫ eV.inv) := by
      calc
        g = (eU.hom ≫ eU.inv) ≫ g ≫ (eV.hom ≫ eV.inv) := by
          rw [Iso.hom_inv_id, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
        _ = eU.hom ≫ (eU.inv ≫ g ≫ eV.hom) ≫ eV.inv := by
          simp only [Category.assoc]
        _ = eU.hom ≫ (categoricalSpecMap φ ≫ eV.inv) := by
          rw [hφ]
    have hloc_g : IsLocalHom (g.hom.stalkMap xU).hom := by
      have hg_hom :
          g.hom = eU.hom.hom ≫ (categoricalSpecMap φ).hom ≫ eV.inv.hom :=
        congr_arg (fun α ↦ α.hom) hg_eq
      have hbase_g :
          g.hom.base xU =
            (eU.hom.hom ≫ (categoricalSpecMap φ).hom ≫ eV.inv.hom).base xU :=
        congr_arg (fun α : (X.toSheafedSpace.restrict Uopen.isOpenEmbedding).toPresheafedSpace ⟶
          (Y.toSheafedSpace.restrict V.isOpenEmbedding).toPresheafedSpace ↦ α.base xU) hg_hom
      have hstalk := PresheafedSpace.stalkMap.congr_hom _ _ hg_hom xU
      have h12 :
          (eU.hom.hom ≫ (categoricalSpecMap φ).hom ≫ eV.inv.hom).stalkMap xU =
            (eV.inv.hom.stalkMap ((categoricalSpecMap φ).hom.base (eU.hom.hom.base xU)) ≫
              (categoricalSpecMap φ).hom.stalkMap (eU.hom.hom.base xU)) ≫
              eU.hom.hom.stalkMap xU := by
        rw [PresheafedSpace.stalkMap.comp eU.hom.hom ((categoricalSpecMap φ).hom ≫ eV.inv.hom) xU,
          PresheafedSpace.stalkMap.comp (categoricalSpecMap φ).hom eV.inv.hom
            (eU.hom.hom.base xU)]
        rfl
      have heq :
          g.hom.stalkMap xU =
            eqToHom
                (congr_arg (Y.toSheafedSpace.restrict V.isOpenEmbedding).presheaf.stalk hbase_g) ≫
              ((eV.inv.hom.stalkMap ((categoricalSpecMap φ).hom.base (eU.hom.hom.base xU)) ≫
                (categoricalSpecMap φ).hom.stalkMap (eU.hom.hom.base xU)) ≫
                eU.hom.hom.stalkMap xU) :=
        hstalk.trans
          (congr_arg
            (eqToHom
                (congr_arg (Y.toSheafedSpace.restrict V.isOpenEmbedding).presheaf.stalk hbase_g) ≫
              ·)
            h12)
      rw [heq]
      have h1 : IsLocalHom (eU.hom.hom.stalkMap xU).hom :=
        isLocalHom_sheafedSpace_iso_stalkMap eU.hom xU
      have h2 : IsLocalHom ((categoricalSpecMap φ).hom.stalkMap (eU.hom.hom.base xU)).hom :=
        isLocalHom_categoricalSpecMap_stalkMap φ (eU.hom.hom.base xU)
      have h3 : IsLocalHom
          (eV.inv.hom.stalkMap ((categoricalSpecMap φ).hom.base (eU.hom.hom.base xU))).hom :=
        isLocalHom_sheafedSpace_iso_stalkMap eV.inv _
      have h4 : IsLocalHom
          (eqToHom
              (congr_arg (Y.toSheafedSpace.restrict V.isOpenEmbedding).presheaf.stalk
                hbase_g)).hom :=
        isLocalHom_eqToHom_commRingCat _
      exact isLocalHom_commRing_comp h4 (isLocalHom_commRing_comp
        (isLocalHom_commRing_comp h3 h2) h1)
    have hnat : g.hom ≫ (Y.toSheafedSpace.ofRestrict V.isOpenEmbedding).hom =
        (X.toSheafedSpace.ofRestrict Uopen.isOpenEmbedding).hom ≫ f.hom :=
      congr_arg (fun α ↦ α.hom) (restrictSheafedSpaceHom_comp_ofRestrict f hUV)
    have hbase_f :
        (g.hom ≫ (Y.toSheafedSpace.ofRestrict V.isOpenEmbedding).hom).base xU =
          ((X.toSheafedSpace.ofRestrict Uopen.isOpenEmbedding).hom ≫ f.hom).base xU :=
      congr_arg (fun α : (X.toSheafedSpace.restrict Uopen.isOpenEmbedding).toPresheafedSpace ⟶
        Y.toPresheafedSpace ↦ α.base xU) hnat
    have hstalk := PresheafedSpace.stalkMap.congr_hom _ _ hnat xU
    have hc1 := PresheafedSpace.stalkMap.comp g.hom
      (Y.toSheafedSpace.ofRestrict V.isOpenEmbedding).hom xU
    have hc2 := PresheafedSpace.stalkMap.comp
      (X.toSheafedSpace.ofRestrict Uopen.isOpenEmbedding).hom f.hom xU
    have h1 :
        (Y.toSheafedSpace.ofRestrict V.isOpenEmbedding).hom.stalkMap (g.hom.base xU) ≫
            g.hom.stalkMap xU =
          eqToHom (congr_arg Y.presheaf.stalk hbase_f) ≫
            (f.hom.stalkMap ((X.toSheafedSpace.ofRestrict Uopen.isOpenEmbedding).hom.base xU) ≫
              (X.toSheafedSpace.ofRestrict Uopen.isOpenEmbedding).hom.stalkMap xU) :=
      hc1.symm.trans
        (hstalk.trans (congr_arg (eqToHom (congr_arg Y.presheaf.stalk hbase_f) ≫ ·) hc2))
    have h2 :
        f.hom.stalkMap ((X.toSheafedSpace.ofRestrict Uopen.isOpenEmbedding).hom.base xU) ≫
            (X.toSheafedSpace.ofRestrict Uopen.isOpenEmbedding).hom.stalkMap xU =
          eqToHom (congr_arg Y.presheaf.stalk hbase_f.symm) ≫
            ((Y.toSheafedSpace.ofRestrict V.isOpenEmbedding).hom.stalkMap (g.hom.base xU) ≫
              g.hom.stalkMap xU) := by
      have htmp := congr_arg (eqToHom (congr_arg Y.presheaf.stalk hbase_f.symm) ≫ ·) h1
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at htmp
      exact htmp.symm
    have : IsIso ((X.toSheafedSpace.ofRestrict Uopen.isOpenEmbedding).hom.stalkMap xU) :=
      PresheafedSpace.ofRestrict_stalkMap_isIso X.toSheafedSpace.toPresheafedSpace
        Uopen.isOpenEmbedding xU
    have hf_eq :
        f.hom.stalkMap ((X.toSheafedSpace.ofRestrict Uopen.isOpenEmbedding).hom.base xU) =
          (eqToHom (congr_arg Y.presheaf.stalk hbase_f.symm) ≫
            ((Y.toSheafedSpace.ofRestrict V.isOpenEmbedding).hom.stalkMap (g.hom.base xU) ≫
              g.hom.stalkMap xU)) ≫
            inv ((X.toSheafedSpace.ofRestrict Uopen.isOpenEmbedding).hom.stalkMap xU) :=
      (IsIso.eq_comp_inv _).mpr h2
    change IsLocalHom
      (f.hom.stalkMap ((X.toSheafedSpace.ofRestrict Uopen.isOpenEmbedding).hom.base xU)).hom
    rw [hf_eq]
    have hk1 : IsLocalHom
        (inv ((X.toSheafedSpace.ofRestrict Uopen.isOpenEmbedding).hom.stalkMap xU)).hom :=
      isLocalHom_of_isIso_commRingCat _
    have hk2 : IsLocalHom (g.hom.stalkMap xU).hom := hloc_g
    have hk3 : IsLocalHom
        ((Y.toSheafedSpace.ofRestrict V.isOpenEmbedding).hom.stalkMap (g.hom.base xU)).hom :=
      isLocalHom_ofRestrict_stalkMap V (g.hom.base xU)
    have hk4 : IsLocalHom (eqToHom (congr_arg Y.presheaf.stalk hbase_f.symm)).hom :=
      isLocalHom_eqToHom_commRingCat _
    exact isLocalHom_commRing_comp (isLocalHom_commRing_comp hk4 (isLocalHom_commRing_comp hk3 hk2))
      hk1
  · intro hf U V hUV A B eU eV
    let g := restrictSheafedSpaceHom f hUV
    let h_sh : categoricalSpecObj B ⟶ categoricalSpecObj A := eU.inv ≫ g ≫ eV.hom
    let k_sh : Spec.sheafedSpaceObj B ⟶ Spec.sheafedSpaceObj A :=
      (categoricalSpecObjIsoSpec B).inv ≫ h_sh ≫ (categoricalSpecObjIsoSpec A).hom
    have hk_loc : ∀ p : (Spec.sheafedSpaceObj B).carrier, IsLocalHom (k_sh.hom.stalkMap p).hom := by
      intro p
      have hk_eq : k_sh.hom =
          (categoricalSpecObjIsoSpec B).inv.hom ≫
            (eU.inv.hom ≫ (g.hom ≫ (eV.hom.hom ≫ (categoricalSpecObjIsoSpec A).hom.hom))) :=
        rfl
      have hs1 := PresheafedSpace.stalkMap.comp (categoricalSpecObjIsoSpec B).inv.hom
        (eU.inv.hom ≫ (g.hom ≫ (eV.hom.hom ≫ (categoricalSpecObjIsoSpec A).hom.hom))) p
      have hs2 := PresheafedSpace.stalkMap.comp eU.inv.hom
        (g.hom ≫ (eV.hom.hom ≫ (categoricalSpecObjIsoSpec A).hom.hom))
        ((categoricalSpecObjIsoSpec B).inv.hom.base p)
      have hs3 := PresheafedSpace.stalkMap.comp g.hom
        (eV.hom.hom ≫ (categoricalSpecObjIsoSpec A).hom.hom)
        (eU.inv.hom.base ((categoricalSpecObjIsoSpec B).inv.hom.base p))
      have hs4 := PresheafedSpace.stalkMap.comp eV.hom.hom
        (categoricalSpecObjIsoSpec A).hom.hom
        (g.hom.base (eU.inv.hom.base ((categoricalSpecObjIsoSpec B).inv.hom.base p)))
      change IsLocalHom (k_sh.hom.stalkMap p).hom
      rw [hk_eq, hs1, hs2, hs3, hs4]
      let pB : (categoricalSpecObj B).carrier := (categoricalSpecObjIsoSpec B).inv.hom.base p
      let pU : U := eU.inv.hom.base pB
      let pV : V := g.hom.base pU
      let pA : (categoricalSpecObj A).carrier := eV.hom.hom.base pV
      have h1 : IsLocalHom ((categoricalSpecObjIsoSpec B).inv.hom.stalkMap p).hom :=
        isLocalHom_sheafedSpace_iso_stalkMap (categoricalSpecObjIsoSpec B).inv p
      have h2 : IsLocalHom (eU.inv.hom.stalkMap pB).hom :=
        isLocalHom_sheafedSpace_iso_stalkMap eU.inv pB
      have h3 : IsLocalHom (g.hom.stalkMap pU).hom :=
        isLocalHom_restrictSheafedSpaceHom_stalkMap f hUV pU (hf pU.1)
      have h4 : IsLocalHom (eV.hom.hom.stalkMap pV).hom :=
        isLocalHom_sheafedSpace_iso_stalkMap eV.hom pV
      have h5 : IsLocalHom ((categoricalSpecObjIsoSpec A).hom.hom.stalkMap pA).hom :=
        isLocalHom_sheafedSpace_iso_stalkMap (categoricalSpecObjIsoSpec A).hom pA
      exact isLocalHom_commRing_comp
        (isLocalHom_commRing_comp
          (isLocalHom_commRing_comp (isLocalHom_commRing_comp h5 h4) h3) h2)
        h1
    let k_sch : Spec B ⟶ Spec A := ⟨LocallyRingedSpace.homMk k_sh hk_loc⟩
    obtain ⟨φ_cat, hφ_cat⟩ := Spec.map_surjective k_sch
    refine ⟨φ_cat.hom, ?_⟩
    have h_sh_eq : Spec.sheafedSpaceMap (CommRingCat.ofHom φ_cat.hom) = k_sh := by
      have h1 := congr_arg (fun α : Spec B ⟶ Spec A ↦ α.toShHom) hφ_cat
      exact h1
    have hnat := categoricalSpecMap_naturality φ_cat.hom
    rw [h_sh_eq] at hnat
    have hstep : categoricalSpecMap φ_cat.hom ≫ (categoricalSpecObjIsoSpec A).hom =
        h_sh ≫ (categoricalSpecObjIsoSpec A).hom := by
      simpa [k_sh, Category.assoc] using hnat
    exact ((cancel_mono (categoricalSpecObjIsoSpec A).hom).mp hstep).symm

/-- Morphisms of categorical schemes (repaired Definition 6): `SheafedSpace` morphisms whose
restrictions to affine charts are induced by ring homomorphisms (equivalently, stalkwise local
ring homomorphisms). -/
@[ext]
structure CategoricalScheme.Hom (X Y : CategoricalScheme.{u}) where
  /-- Underlying morphism of sheafed spaces. -/
  toSheafedSpaceHom : X.toSheafedSpace ⟶ Y.toSheafedSpace
  /-- Compatibility with affine charts (`IsAffineLocalRingedHom`). -/
  isAffineLocal : IsAffineLocalRingedHom toSheafedSpaceHom

private theorem isLocalHom_id_sheafedSpace_stalkMap (X : SheafedSpace CommRingCat.{u})
    (x : X.carrier) : IsLocalHom ((𝟙 X : X ⟶ X).hom.stalkMap x).hom :=
  isLocalHom_sheafedSpace_iso_stalkMap (𝟙 X) x

instance instCategoryCategoricalScheme : Category CategoricalScheme.{u} where
  Hom := CategoricalScheme.Hom
  id X :=
    ⟨𝟙 X.toSheafedSpace,
      (isAffineLocalRingedHom_iff_isLocalHom_stalkMap (𝟙 X.toSheafedSpace)).mpr fun x ↦ by
        exact isLocalHom_id_sheafedSpace_stalkMap X.toSheafedSpace x⟩
  comp f g :=
    ⟨f.toSheafedSpaceHom ≫ g.toSheafedSpaceHom,
      (isAffineLocalRingedHom_iff_isLocalHom_stalkMap _).mpr fun x ↦ by
        have hc :
            (f.toSheafedSpaceHom ≫ g.toSheafedSpaceHom).hom.stalkMap x =
              g.toSheafedSpaceHom.hom.stalkMap (f.toSheafedSpaceHom.hom.base x) ≫
                f.toSheafedSpaceHom.hom.stalkMap x :=
          PresheafedSpace.stalkMap.comp f.toSheafedSpaceHom.hom g.toSheafedSpaceHom.hom x
        rw [hc]
        have hf : IsLocalHom (f.toSheafedSpaceHom.hom.stalkMap x).hom :=
          (isAffineLocalRingedHom_iff_isLocalHom_stalkMap _).mp f.isAffineLocal x
        have hg : IsLocalHom
            (g.toSheafedSpaceHom.hom.stalkMap (f.toSheafedSpaceHom.hom.base x)).hom :=
          (isAffineLocalRingedHom_iff_isLocalHom_stalkMap _).mp g.isAffineLocal _
        exact isLocalHom_commRing_comp hg hf⟩

@[simp]
theorem CategoricalScheme.id_toSheafedSpaceHom (X : CategoricalScheme.{u}) :
    (𝟙 X : X ⟶ X).toSheafedSpaceHom = 𝟙 X.toSheafedSpace :=
  rfl

@[simp]
theorem CategoricalScheme.comp_toSheafedSpaceHom {X Y Z : CategoricalScheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toSheafedSpaceHom = f.toSheafedSpaceHom ≫ g.toSheafedSpaceHom :=
  rfl

@[ext]
theorem CategoricalScheme.Hom.ext' {X Y : CategoricalScheme.{u}} {f g : X ⟶ Y}
    (h : f.toSheafedSpaceHom = g.toSheafedSpaceHom) : f = g := by
  cases f; cases g; congr

/-- Functor `CategoricalScheme.{u} ⥤ AlgebraicGeometry.Scheme.{u}` realizing categorical
schemes as classical schemes. -/
@[expose]
def categoricalSchemeToScheme : CategoricalScheme.{u} ⥤ AlgebraicGeometry.Scheme.{u} where
  obj X := X.toScheme
  map f :=
    ⟨LocallyRingedSpace.homMk f.toSheafedSpaceHom
      ((isAffineLocalRingedHom_iff_isLocalHom_stalkMap _).mp f.isAffineLocal)⟩
  map_id _ := by
    apply Scheme.Hom.ext'
    apply LocallyRingedSpace.Hom.ext'
    rfl
  map_comp _ _ := by
    apply Scheme.Hom.ext'
    apply LocallyRingedSpace.Hom.ext'
    rfl

@[simp]
theorem categoricalSchemeToScheme_obj (X : CategoricalScheme.{u}) :
    categoricalSchemeToScheme.obj X = X.toScheme :=
  rfl

@[simp]
theorem categoricalSchemeToScheme_map_toShHom {X Y : CategoricalScheme.{u}} (f : X ⟶ Y) :
    (categoricalSchemeToScheme.map f).toShHom = f.toSheafedSpaceHom :=
  rfl

/-- Functor `AlgebraicGeometry.Scheme.{u} ⥤ CategoricalScheme.{u}` viewing classical schemes as
categorical schemes. -/
@[expose]
def schemeToCategoricalScheme : AlgebraicGeometry.Scheme.{u} ⥤ CategoricalScheme.{u} where
  obj X :=
    { toSheafedSpace := X.toSheafedSpace
      locally_affine := fun x ↦ by
        obtain ⟨U, R, ⟨e⟩⟩ := X.local_affine x
        refine ⟨U.1, U.2, R, ⟨?_⟩⟩
        exact (LocallyRingedSpace.forgetToSheafedSpace.mapIso e) ≪≫
          (categoricalSpecObjIsoSpec R).symm }
  map f :=
    ⟨f.toShHom, (isAffineLocalRingedHom_iff_isLocalHom_stalkMap _).mpr f.prop⟩
  map_id _ := by
    apply CategoricalScheme.Hom.ext'
    rfl
  map_comp _ _ := by
    apply CategoricalScheme.Hom.ext'
    rfl

@[simp]
theorem schemeToCategoricalScheme_obj_toSheafedSpace (X : AlgebraicGeometry.Scheme.{u}) :
    (schemeToCategoricalScheme.obj X).toSheafedSpace = X.toSheafedSpace :=
  rfl

@[simp]
theorem schemeToCategoricalScheme_map_toSheafedSpaceHom
    {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) :
    (schemeToCategoricalScheme.map f).toSheafedSpaceHom = f.toShHom :=
  rfl

private theorem isAffineLocal_id_sheafedSpace (X : CategoricalScheme.{u}) :
    IsAffineLocalRingedHom (𝟙 X.toSheafedSpace) :=
  (isAffineLocalRingedHom_iff_isLocalHom_stalkMap (𝟙 X.toSheafedSpace)).mpr
    (isLocalHom_id_sheafedSpace_stalkMap X.toSheafedSpace)

/-- Equivalence of categories `CategoricalScheme.{u} ≌ AlgebraicGeometry.Scheme.{u}`
formalizing the abstract's equivalence claim (`S250.tex:29-30`). -/
def categoricalSchemeEquivalence : CategoricalScheme.{u} ≌ AlgebraicGeometry.Scheme.{u} where
  functor := categoricalSchemeToScheme
  inverse := schemeToCategoricalScheme
  unitIso :=
    NatIso.ofComponents
      (fun X ↦
        { hom := ⟨𝟙 X.toSheafedSpace, isAffineLocal_id_sheafedSpace X⟩
          inv := ⟨𝟙 X.toSheafedSpace, isAffineLocal_id_sheafedSpace X⟩
          hom_inv_id := by
            apply CategoricalScheme.Hom.ext'
            rfl
          inv_hom_id := by
            apply CategoricalScheme.Hom.ext'
            rfl })
      (fun _ ↦ by
        apply CategoricalScheme.Hom.ext'
        rfl)
  counitIso :=
    NatIso.ofComponents
      (fun Y ↦
        { hom :=
            ⟨LocallyRingedSpace.homMk (𝟙 Y.toSheafedSpace)
              (isLocalHom_id_sheafedSpace_stalkMap Y.toSheafedSpace)⟩
          inv :=
            ⟨LocallyRingedSpace.homMk (𝟙 Y.toSheafedSpace)
              (isLocalHom_id_sheafedSpace_stalkMap Y.toSheafedSpace)⟩
          hom_inv_id := by
            apply Scheme.Hom.ext'
            apply LocallyRingedSpace.Hom.ext'
            rfl
          inv_hom_id := by
            apply Scheme.Hom.ext'
            apply LocallyRingedSpace.Hom.ext'
            rfl })
      (fun _ ↦ by
        apply Scheme.Hom.ext'
        apply LocallyRingedSpace.Hom.ext'
        rfl)
  functor_unitIso_comp X := by
    apply Scheme.Hom.ext'
    apply LocallyRingedSpace.Hom.ext'
    rfl

/-- Canonical isomorphism `categoricalSchemeToScheme.obj (categoricalSpec A) ≅ Spec A`. -/
def categoricalSchemeToSchemeCategoricalSpecIso (A : CommRingCat.{u}) :
    categoricalSchemeToScheme.obj (categoricalSpec A) ≅ AlgebraicGeometry.Spec A :=
  let e : (categoricalSchemeToScheme.obj (categoricalSpec A)).toLocallyRingedSpace ≅
      (AlgebraicGeometry.Spec A).toLocallyRingedSpace :=
    LocallyRingedSpace.isoOfSheafedSpaceIso (categoricalSpecObjIsoSpec A)
  { hom := ⟨e.hom⟩
    inv := ⟨e.inv⟩
    hom_inv_id := Scheme.Hom.ext' e.hom_inv_id
    inv_hom_id := Scheme.Hom.ext' e.inv_hom_id }

/-! ### Non-vacuity and non-affine scheme witness: the punctured affine plane -/

/-- The punctured affine plane open `D(X₀) ∪ D(X₁) ⊆ Spec ℚ[X₀, X₁]`. -/
@[expose]
def puncturedPlaneOpen : Opens (PrimeSpectrum.Top (MvPolynomial (Fin 2) ℚ)) :=
  PrimeSpectrum.basicOpen (MvPolynomial.X 0) ⊔ PrimeSpectrum.basicOpen (MvPolynomial.X 1)

theorem puncturedPlaneOpen_def :
    puncturedPlaneOpen =
      PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ⊔
        PrimeSpectrum.basicOpen (MvPolynomial.X 1) :=
  rfl

/-- The punctured affine plane open viewed as an open subset of `Spec ℚ[X₀, X₁]`. -/
@[expose]
def puncturedPlaneSchemeOpen :
    (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℚ))).Opens :=
  puncturedPlaneOpen

/-- The punctured affine plane `𝔸²_ℚ \ {0}` viewed as a `CategoricalScheme.{0}`. -/
@[expose]
def puncturedAffinePlane : CategoricalScheme.{0} :=
  schemeToCategoricalScheme.obj puncturedPlaneSchemeOpen.toScheme

/-- The punctured affine plane is nonempty. -/
theorem nonempty_puncturedAffinePlane : Nonempty puncturedAffinePlane.carrier := by
  let p0 : PrimeSpectrum (MvPolynomial (Fin 2) ℚ) := ⟨⊥, Ideal.isPrime_bot⟩
  have hp0 : p0 ∈ puncturedPlaneOpen := by
    left
    change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∉ (⊥ : Ideal (MvPolynomial (Fin 2) ℚ))
    rw [Ideal.mem_bot]
    exact MvPolynomial.X_ne_zero 0
  have hp0' : p0 ∈ puncturedPlaneSchemeOpen := hp0
  exact ⟨(⟨p0, hp0'⟩ : puncturedPlaneSchemeOpen)⟩

private theorem mvPolynomial_coeff_X_pow_mul {σ R : Type*} [CommRing R]
    (i : σ) (k : ℕ) (p : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (MvPolynomial.X i ^ k * p).coeff d =
      if Finsupp.single i k ≤ d then p.coeff (d - Finsupp.single i k) else 0 := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
  split_ifs <;> simp

private theorem mvPolynomial_X_pow_dvd_of_mul_eq_X_pow_mul {m n : ℕ}
    (a b : MvPolynomial (Fin 2) ℚ)
    (heq : MvPolynomial.X 1 ^ n * a = MvPolynomial.X 0 ^ m * b) :
    ∃ a' : MvPolynomial (Fin 2) ℚ, a = MvPolynomial.X 0 ^ m * a' := by
  let a' : MvPolynomial (Fin 2) ℚ :=
    ∑ d ∈ a.support, MvPolynomial.monomial (d - Finsupp.single 0 m) (a.coeff d)
  refine ⟨a', ?_⟩
  have hd_ge : ∀ d ∈ a.support, Finsupp.single 0 m ≤ d := by
    intro d hd
    have hcoeff_ne : (MvPolynomial.X 1 ^ n * a).coeff (d + Finsupp.single 1 n) ≠ 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, add_comm d, MvPolynomial.coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.mp hd
    rw [heq, mvPolynomial_coeff_X_pow_mul] at hcoeff_ne
    have hle : Finsupp.single 0 m ≤ d + Finsupp.single 1 n := by
      by_contra hnot
      simp [hnot] at hcoeff_ne
    intro i
    fin_cases i
    · have h0 := hle 0
      simpa using h0
    · simp
  calc
    a = ∑ d ∈ a.support, MvPolynomial.monomial d (a.coeff d) := a.as_sum
    _ = ∑ d ∈ a.support,
          MvPolynomial.X 0 ^ m * MvPolynomial.monomial (d - Finsupp.single 0 m) (a.coeff d) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
        add_tsub_cancel_of_le (hd_ge d hd)]
    _ = MvPolynomial.X 0 ^ m * a' := by
      rw [Finset.mul_sum]

private theorem injective_algebraMap_away {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] (f : R) (hf : f ≠ 0) [IsLocalization.Away f S] :
    Function.Injective (algebraMap R S) := by
  refine IsLocalization.injective S (M := Submonoid.powers f) ?_
  rintro x ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hf)

private theorem isIso_puncturedPlaneOpen_ι_appTop :
    IsIso puncturedPlaneSchemeOpen.ι.appTop := by
  let R := MvPolynomial (Fin 2) ℚ
  let X := Spec (CommRingCat.of R)
  let U : X.Opens := puncturedPlaneSchemeOpen
  let D₀open : Opens (PrimeSpectrum.Top R) := PrimeSpectrum.basicOpen (MvPolynomial.X 0 : R)
  let D₁open : Opens (PrimeSpectrum.Top R) := PrimeSpectrum.basicOpen (MvPolynomial.X 1 : R)
  let D₀₁open : Opens (PrimeSpectrum.Top R) :=
    PrimeSpectrum.basicOpen ((MvPolynomial.X 0 : R) * MvPolynomial.X 1)
  let D₀ : X.Opens := D₀open
  let D₁ : X.Opens := D₁open
  let D₀₁ : X.Opens := D₀₁open
  have hD₀U : D₀ ≤ U := le_sup_left
  have hD₁U : D₁ ≤ U := le_sup_right
  have hD₀₁_eq : D₀ ⊓ D₁ = D₀₁ := (PrimeSpectrum.basicOpen_mul _ _).symm
  let res : CommRingCat.of R ⟶ Γ(X, U) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ X.presheaf.map (homOfLE le_top).op
  have hres₀ : res ≫ X.presheaf.map (homOfLE hD₀U).op =
      CommRingCat.ofHom (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀open))) := by
    dsimp [res]
    rw [Category.assoc, ← Functor.map_comp]
    exact (Scheme.toOpen_eq (CommRingCat.of R) D₀open).symm
  have hres₁ : res ≫ X.presheaf.map (homOfLE hD₁U).op =
      CommRingCat.ofHom (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₁open))) := by
    dsimp [res]
    rw [Category.assoc, ← Functor.map_comp]
    exact (Scheme.toOpen_eq (CommRingCat.of R) D₁open).symm
  have hX0_ne : (MvPolynomial.X 0 : R) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX1_ne : (MvPolynomial.X 1 : R) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hX01_ne : (MvPolynomial.X 0 : R) * MvPolynomial.X 1 ≠ 0 := mul_ne_zero hX0_ne hX1_ne
  have hinj₀ : Function.Injective
      (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀open))) :=
    injective_algebraMap_away (MvPolynomial.X 0) hX0_ne
  have hinj₁ : Function.Injective
      (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₁open))) :=
    injective_algebraMap_away (MvPolynomial.X 1) hX1_ne
  have hinj₀₁ : Function.Injective
      (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))) :=
    injective_algebraMap_away ((MvPolynomial.X 0 : R) * MvPolynomial.X 1) hX01_ne
  have hinj_res : Function.Injective res.hom := by
    intro a b hab
    apply hinj₀
    have hab₀ := congr_arg (fun s ↦ (X.presheaf.map (homOfLE hD₀U).op) s) hab
    have ha₀ := congr_arg
      (fun φ : CommRingCat.of R ⟶
        CommRingCat.of ((Spec.structureSheaf R).presheaf.obj (op D₀open)) ↦ φ a) hres₀
    have hb₀ := congr_arg
      (fun φ : CommRingCat.of R ⟶
        CommRingCat.of ((Spec.structureSheaf R).presheaf.obj (op D₀open)) ↦ φ b) hres₀
    dsimp at hab₀ ha₀ hb₀
    rw [← ha₀, ← hb₀]
    exact hab₀
  have hsurj_res : Function.Surjective res.hom := by
    intro s
    let s₀ : (Spec.structureSheaf R).presheaf.obj (op D₀open) :=
      X.presheaf.map (homOfLE hD₀U).op s
    let s₁ : (Spec.structureSheaf R).presheaf.obj (op D₁open) :=
      X.presheaf.map (homOfLE hD₁U).op s
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (MvPolynomial.X 0 : R) s₀
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (MvPolynomial.X 1 : R) s₁
    have hD₀₁_le₀ : D₀₁ ≤ D₀ := hD₀₁_eq ▸ inf_le_left
    have hD₀₁_le₁ : D₀₁ ≤ D₁ := hD₀₁_eq ▸ inf_le_right
    let res₀ : CommRingCat.of ((Spec.structureSheaf R).presheaf.obj (op D₀open)) ⟶
        CommRingCat.of ((Spec.structureSheaf R).presheaf.obj (op D₀₁open)) :=
      X.presheaf.map (homOfLE hD₀₁_le₀).op
    let res₁ : CommRingCat.of ((Spec.structureSheaf R).presheaf.obj (op D₁open)) ⟶
        CommRingCat.of ((Spec.structureSheaf R).presheaf.obj (op D₀₁open)) :=
      X.presheaf.map (homOfLE hD₀₁_le₁).op
    have hcomp₀ : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        X.presheaf.map (homOfLE (le_top : D₀₁ ≤ ⊤)).op =
        CommRingCat.ofHom
          (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))) :=
      (Scheme.toOpen_eq (CommRingCat.of R) D₀₁open).symm
    have hres₀_map : ∀ r : R,
        res₀ (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀open)) r) =
          algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open)) r := by
      intro r
      have hcomp_d0 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
          (X.presheaf.map (homOfLE (le_top : D₀ ≤ ⊤)).op ≫
            X.presheaf.map (homOfLE hD₀₁_le₀).op) =
          CommRingCat.ofHom
            (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))) := by
        rw [← X.presheaf.map_comp]
        exact hcomp₀
      have hr0 := congr_arg
        (fun φ : CommRingCat.of R ⟶
          CommRingCat.of ((Spec.structureSheaf R).presheaf.obj (op D₀open)) ↦ res₀ (φ r))
        (Scheme.toOpen_eq (CommRingCat.of R) D₀open).symm
      have hr01 :
          res₀ ((X.presheaf.map (homOfLE (le_top : D₀ ≤ ⊤)).op)
              ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) =
            algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open)) r :=
        congr_arg
          (fun φ : CommRingCat.of R ⟶
            CommRingCat.of ((Spec.structureSheaf R).presheaf.obj (op D₀₁open)) ↦ φ r) hcomp_d0
      exact hr0.symm.trans hr01
    have hres₁_map : ∀ r : R,
        res₁ (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₁open)) r) =
          algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open)) r := by
      intro r
      have hcomp_d1 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
          (X.presheaf.map (homOfLE (le_top : D₁ ≤ ⊤)).op ≫
            X.presheaf.map (homOfLE hD₀₁_le₁).op) =
          CommRingCat.ofHom
            (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))) := by
        rw [← X.presheaf.map_comp]
        exact hcomp₀
      have hr1 := congr_arg
        (fun φ : CommRingCat.of R ⟶
          CommRingCat.of ((Spec.structureSheaf R).presheaf.obj (op D₁open)) ↦ res₁ (φ r))
        (Scheme.toOpen_eq (CommRingCat.of R) D₁open).symm
      have hr01 :
          res₁ ((X.presheaf.map (homOfLE (le_top : D₁ ≤ ⊤)).op)
              ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) =
            algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open)) r :=
        congr_arg
          (fun φ : CommRingCat.of R ⟶
            CommRingCat.of ((Spec.structureSheaf R).presheaf.obj (op D₀₁open)) ↦ φ r) hcomp_d1
      exact hr1.symm.trans hr01
    have hs_eq : res₀ s₀ = res₁ s₁ := by
      have h1 :
          res₀ s₀ = X.presheaf.map (homOfLE (hD₀₁_le₀.trans hD₀U)).op s :=
        (congr_arg (fun φ : Γ(X, U) ⟶ Γ(X, D₀₁) ↦ φ s)
          (X.presheaf.map_comp (homOfLE hD₀U).op (homOfLE hD₀₁_le₀).op)).symm
      have h2 :
          res₁ s₁ = X.presheaf.map (homOfLE (hD₀₁_le₁.trans hD₁U)).op s :=
        (congr_arg (fun φ : Γ(X, U) ⟶ Γ(X, D₀₁) ↦ φ s)
          (X.presheaf.map_comp (homOfLE hD₁U).op (homOfLE hD₀₁_le₁).op)).symm
      exact h1.trans h2.symm
    have ha01 :
        res₀ s₀ *
            algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))
              (MvPolynomial.X 0 ^ m) =
          algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open)) a := by
      have h := congr_arg res₀ ha
      rw [map_mul, map_pow, hres₀_map, hres₀_map, ← map_pow] at h
      exact h
    have hb01 :
        res₁ s₁ *
            algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))
              (MvPolynomial.X 1 ^ n) =
          algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open)) b := by
      have h := congr_arg res₁ hb
      rw [map_mul, map_pow, hres₁_map, hres₁_map, ← map_pow] at h
      exact h
    have hab_alg :
        algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))
            (MvPolynomial.X 1 ^ n * a) =
          algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))
            (MvPolynomial.X 0 ^ m * b) := by
      calc
        algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))
              (MvPolynomial.X 1 ^ n * a) =
            algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))
                (MvPolynomial.X 1 ^ n) *
              algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open)) a :=
          map_mul _ _ _
        _ = algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))
                (MvPolynomial.X 1 ^ n) *
              (res₀ s₀ * algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))
                (MvPolynomial.X 0 ^ m)) := by
          rw [ha01]
        _ = (res₁ s₁ * algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))
                (MvPolynomial.X 1 ^ n)) *
              algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))
                (MvPolynomial.X 0 ^ m) := by
          rw [hs_eq]
          ring
        _ = algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open)) b *
              algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))
                (MvPolynomial.X 0 ^ m) := by
          rw [hb01]
        _ = algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀₁open))
              (MvPolynomial.X 0 ^ m * b) := by
          rw [mul_comm, map_mul]
    have hab_poly : MvPolynomial.X 1 ^ n * a = MvPolynomial.X 0 ^ m * b := hinj₀₁ hab_alg
    obtain ⟨a', ha'⟩ := mvPolynomial_X_pow_dvd_of_mul_eq_X_pow_mul a b hab_poly
    have hb' : MvPolynomial.X 1 ^ n * a' = b := by
      have h0m : (MvPolynomial.X 0 : R) ^ m ≠ 0 := pow_ne_zero m hX0_ne
      apply mul_left_cancel₀ h0m
      calc
        MvPolynomial.X 0 ^ m * (MvPolynomial.X 1 ^ n * a') =
            MvPolynomial.X 1 ^ n * (MvPolynomial.X 0 ^ m * a') := by ring
        _ = MvPolynomial.X 1 ^ n * a := by rw [← ha']
        _ = MvPolynomial.X 0 ^ m * b := hab_poly
    have hs₀_eq :
        s₀ = algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀open)) a' := by
      have hunit : IsUnit
          (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₀open))
            (MvPolynomial.X 0 ^ m)) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 0)).pow m
      apply hunit.mul_right_cancel
      rw [map_pow]
      rw [ha, ha', map_mul, map_pow, mul_comm]
    have hs₁_eq :
        s₁ = algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₁open)) a' := by
      have hunit : IsUnit
          (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op D₁open))
            (MvPolynomial.X 1 ^ n)) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 1)).pow n
      apply hunit.mul_right_cancel
      rw [map_pow]
      rw [hb, ← hb', map_mul, map_pow, mul_comm]
    refine ⟨a', ?_⟩
    have hsheaf : X.presheaf.IsSheafUniqueGluing :=
      (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing X.presheaf).mp X.sheaf.property
    let Vcov : Fin 2 → X.Opens := ![D₀, D₁]
    have hsup : (⨆ i : Fin 2, Vcov i) = U := by
      apply le_antisymm
      · refine iSup_le fun i ↦ ?_
        fin_cases i <;> [exact hD₀U; exact hD₁U]
      · refine sup_le ?_ ?_
        · exact le_iSup Vcov 0
        · exact le_iSup Vcov 1
    let sf : ∀ i : Fin 2, Γ(X, Vcov i) := fun i ↦ X.presheaf.map (homOfLE (by
      fin_cases i <;> [exact hD₀U; exact hD₁U])).op s
    have hcomp : X.presheaf.IsCompatible Vcov sf := by
      intro i j
      dsimp only [sf]
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl
    have hs_glue : X.presheaf.IsGluing Vcov sf (X.presheaf.map (eqToHom hsup).op s) := by
      intro i
      dsimp only [sf]
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    have hres_glue :
        X.presheaf.IsGluing Vcov sf (X.presheaf.map (eqToHom hsup).op (res a')) := by
      intro i
      fin_cases i
      · change (X.presheaf.map (eqToHom hsup).op ≫
            X.presheaf.map (Opens.leSupr Vcov 0).op) (res a') = s₀
        rw [← Functor.map_comp]
        have hcomp0 := congr_arg
          (fun φ : CommRingCat.of R ⟶
            CommRingCat.of ((Spec.structureSheaf R).presheaf.obj (op D₀open)) ↦ φ a') hres₀
        dsimp at hcomp0
        rw [hs₀_eq, ← hcomp0]
        rfl
      · change (X.presheaf.map (eqToHom hsup).op ≫
            X.presheaf.map (Opens.leSupr Vcov 1).op) (res a') = s₁
        rw [← Functor.map_comp]
        have hcomp1 := congr_arg
          (fun φ : CommRingCat.of R ⟶
            CommRingCat.of ((Spec.structureSheaf R).presheaf.obj (op D₁open)) ↦ φ a') hres₁
        dsimp at hcomp1
        rw [hs₁_eq, ← hcomp1]
        rfl
    have huniq := (hsheaf Vcov sf hcomp).unique hres_glue hs_glue
    have hgu := congr_arg (X.presheaf.map (eqToHom hsup.symm).op) huniq
    have hL :
        X.presheaf.map (eqToHom hsup.symm).op (X.presheaf.map (eqToHom hsup).op (res a')) =
          res a' := by
      have hid : (X.presheaf.map (eqToHom hsup).op ≫ X.presheaf.map (eqToHom hsup.symm).op) =
          𝟙 Γ(X, U) := by
        rw [← X.presheaf.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
          X.presheaf.map_id]
      exact (congr_arg (fun φ : Γ(X, U) ⟶ Γ(X, U) ↦ φ (res a')) hid)
    have hR :
        X.presheaf.map (eqToHom hsup.symm).op (X.presheaf.map (eqToHom hsup).op s) = s := by
      have hid : (X.presheaf.map (eqToHom hsup).op ≫ X.presheaf.map (eqToHom hsup.symm).op) =
          𝟙 Γ(X, U) := by
        rw [← X.presheaf.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
          X.presheaf.map_id]
      exact (congr_arg (fun φ : Γ(X, U) ⟶ Γ(X, U) ↦ φ s) hid)
    exact hL.symm.trans (hgu.trans hR)
  have hiso_res : IsIso res :=
    (ConcreteCategory.isIso_iff_bijective res).mpr ⟨hinj_res, hsurj_res⟩
  have hiso_map : IsIso (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) :=
    IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (CommRingCat.of R)).inv _
  have hcomp_appTop : U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE le_top).op := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
    exact (X.presheaf.map_comp (homOfLE (x := U.ι ''ᵁ ⊤) le_top).op
      (eqToIso U.ι_image_top.symm).hom.op).symm
  have hiso_comp : IsIso (U.ι.appTop ≫ U.topIso.hom) := hcomp_appTop.symm ▸ hiso_map
  exact IsIso.of_isIso_comp_right U.ι.appTop U.topIso.hom

/-- The punctured affine plane `𝔸²_ℚ \ {0}` is not affine. -/
theorem puncturedAffinePlane_not_isAffine :
    ¬ AlgebraicGeometry.IsAffine (categoricalSchemeToScheme.obj puncturedAffinePlane) := by
  intro haff
  let R := MvPolynomial (Fin 2) ℚ
  let X := Spec (CommRingCat.of R)
  let U : X.Opens := puncturedPlaneSchemeOpen
  have hiso_eq :
      categoricalSchemeToScheme.obj puncturedAffinePlane ≅ U.toScheme :=
    categoricalSchemeEquivalence.counitIso.app U.toScheme
  have : AlgebraicGeometry.IsAffine U.toScheme :=
    AlgebraicGeometry.IsAffine.of_isIso hiso_eq.inv
  have : IsIso (U.ι.appTop) := isIso_puncturedPlaneOpen_ι_appTop
  have hnat : U.ι ≫ X.toSpecΓ = U.toScheme.toSpecΓ ≫ Spec.map U.ι.appTop :=
    Scheme.toSpecΓ_naturality U.ι
  have hiso_rhs : IsIso (U.toScheme.toSpecΓ ≫ Spec.map U.ι.appTop) := inferInstance
  have hiso_lhs : IsIso (U.ι ≫ X.toSpecΓ) := hnat.symm ▸ hiso_rhs
  have hiso_ι : IsIso U.ι := IsIso.of_isIso_comp_right U.ι X.toSpecΓ
  let originHom : MvPolynomial (Fin 2) ℚ →+* ℚ :=
    (MvPolynomial.aeval (fun _ : Fin 2 ↦ (0 : ℚ))).toRingHom
  let 𝔪 : PrimeSpectrum R := ⟨RingHom.ker originHom, RingHom.ker_isPrime originHom⟩
  have hmem_range : 𝔪 ∈ Set.range U.ι :=
    (Scheme.Hom.homeomorph U.ι).surjective 𝔪
  rw [Scheme.Opens.range_ι] at hmem_range
  rcases hmem_range with h0 | h1
  · apply h0
    change (MvPolynomial.X 0 : R) ∈ RingHom.ker originHom
    simp [originHom]
  · apply h1
    change (MvPolynomial.X 1 : R) ∈ RingHom.ker originHom
    simp [originHom]

/-- The punctured affine plane is not isomorphic in `CategoricalScheme` to any affine scheme
`categoricalSpec A`. -/
theorem puncturedAffinePlane_not_iso_categoricalSpec :
    ∀ A : CommRingCat.{0}, IsEmpty (puncturedAffinePlane ≅ categoricalSpec A) := by
  intro A
  refine ⟨fun e ↦ ?_⟩
  have e' : categoricalSchemeToScheme.obj puncturedAffinePlane ≅ AlgebraicGeometry.Spec A :=
    categoricalSchemeToScheme.mapIso e ≪≫ categoricalSchemeToSchemeCategoricalSpecIso A
  have : AlgebraicGeometry.IsAffine (categoricalSchemeToScheme.obj puncturedAffinePlane) :=
    AlgebraicGeometry.IsAffine.of_isIso e'.hom
  exact puncturedAffinePlane_not_isAffine inferInstance

end Papers.arxiv_2511_03433
