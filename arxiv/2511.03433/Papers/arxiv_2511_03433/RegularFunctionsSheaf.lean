module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arvid Siqveland, "Categorical construction
   of Schemes", arXiv:2511.03433, https://arxiv.org/abs/2511.03433v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Mathlib.Order.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Sheaves.Stalks
public import Papers.arxiv_2511_03433.GlobalFractionPresheaf
public import Papers.arxiv_2511_03433.PresheafSheafification
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sheaf of Regular Functions on Affine Spectra

This module formalizes the sheaf of regular functions $\mathcal{O}_X$ on an affine spectrum
$X = \mathrm{Spec}\,A$ from Section 3 of Arvid Siqveland, *Categorical construction of
Schemes* (`arXiv:2511.03433v1`), on canonical `Mathlib` carriers.

Starting from the global fraction presheaf $O_X$ (`globalFractionPresheaf A`) and
sheafification (`associatedSheaf`), we define $\mathcal{O}_X$ (`regularFunctionsSheaf A`),
construct its canonical morphisms to the ambient product sheaf $\tilde{\mathcal{O}}_X$ and to
the standard structure sheaf `AlgebraicGeometry.Spec.structureSheaf A`, and prove that
$\mathcal{O}_X \cong \mathcal{O}_{\mathrm{Spec}\,A}^{\mathrm{std}}$ for every commutative ring
$A$ by verifying stalkwise isomorphism.

We then derive the two fundamental local characterizations of $\mathcal{O}_X$ — stalks
$\mathcal{O}_{X,\mathfrak{p}} \cong A_{\mathfrak{p}}$ and basic open sections
$\mathcal{O}_X(D(f)) \cong A_f$ — together with naturality under basic open inclusions, the
global section isomorphism $\mathcal{O}_X(\mathrm{Spec}\,A) \cong A$, the inverse limit
formula $\mathcal{O}_X(U) \cong \varprojlim_{D(f) \subseteq U} A_f$, and the isomorphism
$\mathcal{O}_X \cong O_X$ when $A$ is a principal ideal ring.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_03433.regularFunctionsSheaf`,
  `Papers.arxiv_2511_03433.toRegularFunctions`,
  `Papers.arxiv_2511_03433.regularFunctionsToAmbient`, and
  `Papers.arxiv_2511_03433.regularFunctionsToStructureSheaf`: the sheaf of regular functions
  $\mathcal{O}_X$ and its canonical morphisms.
* `Papers.arxiv_2511_03433.regularFunctionsSheafIsoStructureSheaf`: canonical sheaf
  isomorphism $\mathcal{O}_X \cong \mathcal{O}_{\mathrm{Spec}\,A}^{\mathrm{std}}$.
* `Papers.arxiv_2511_03433.regularFunctionsStalkIso`,
  `Papers.arxiv_2511_03433.regularFunctionsBasicOpenIso`,
  `Papers.arxiv_2511_03433.regularFunctionsTopIso`, and
  `Papers.arxiv_2511_03433.proposition_one_regularFunctions`: stalk and basic-open
  identifications for $\mathcal{O}_X$.
* `Papers.arxiv_2511_03433.BasicOpenSub`,
  `Papers.arxiv_2511_03433.basicOpenAwayTransitionMap`,
  `Papers.arxiv_2511_03433.basicOpenAwayDiagram`, and
  `Papers.arxiv_2511_03433.regularFunctionsSectionsIsoLimitAway`: presentation of
  $\mathcal{O}_X(U)$ as the inverse limit $\varprojlim_{D(f) \subseteq U} A_f$.
* `Papers.arxiv_2511_03433.isIso_toRegularFunctions_iff_isSheaf`,
  `Papers.arxiv_2511_03433.regularFunctionsSheafIsoGlobalFractionOfIsSheaf`,
  `Papers.arxiv_2511_03433.isIso_toRegularFunctions_of_isPrincipalIdealRing`, and
  `Papers.arxiv_2511_03433.regularFunctionsSheafIsoGlobalFractionOfIsPrincipalIdealRing`:
  sheafification isomorphism $\mathcal{O}_X \cong O_X$ whenever $O_X$ is a sheaf (in particular
  for principal ideal rings).

## Source correspondence

* `S250.tex` (`arXiv:2511.03433v1`), Section 3, lines 94–128:
  Definition 4, Proposition 1, Corollary 1, and Lemma 3 sheafification
  analysis.

## Formalization Notes

* See `Papers/arxiv_2511_03433/GlobalFractionPresheaf.lean` for the counterexample on
  `EventuallyConstZMod2`, exact sheafness characterizations, and sufficient conditions
  (including principal ideal rings) for Lemma 3 (`S250.tex:94-98`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_03433

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopologicalSpace.Opens
open AlgebraicGeometry

universe u

/-! ### Sheaf of regular functions and canonical morphisms -/

/-- The sheaf of regular functions $\mathcal{O}_X$ on $X = \mathrm{Spec}\,A$, defined as the
sheafification of the global fraction presheaf $O_X$. -/
@[expose]
def regularFunctionsSheaf (A : Type u) [CommRing A] :
    TopCat.Sheaf CommRingCat.{u} (PrimeSpectrum.Top A) :=
  associatedSheaf (globalFractionPresheaf A)

theorem regularFunctionsSheaf_def (A : Type u) [CommRing A] :
    regularFunctionsSheaf A = associatedSheaf (globalFractionPresheaf A) :=
  rfl

theorem regularFunctionsSheaf_presheaf (A : Type u) [CommRing A] :
    (regularFunctionsSheaf A).presheaf = (associatedSheaf (globalFractionPresheaf A)).presheaf :=
  rfl

/-- Canonical presheaf morphism $O_X \to \mathcal{O}_X$ from the global fraction presheaf to its
sheafification. -/
@[expose]
def toRegularFunctions (A : Type u) [CommRing A] :
    globalFractionPresheaf A ⟶ (regularFunctionsSheaf A).presheaf :=
  toAssociatedSheaf (globalFractionPresheaf A)

theorem toRegularFunctions_def (A : Type u) [CommRing A] :
    toRegularFunctions A = toAssociatedSheaf (globalFractionPresheaf A) :=
  rfl

/-- Canonical morphism $\mathcal{O}_X \to \tilde{\mathcal{O}}_X$ from the sheaf of regular
functions to the ambient product sheaf, induced by the universal property of sheafification. -/
def regularFunctionsToAmbient (A : Type u) [CommRing A] :
    regularFunctionsSheaf A ⟶ ambientProductSheaf A :=
  associatedSheafLift (globalFractionPresheaf A) (globalFractionToAmbient A)

theorem regularFunctionsToAmbient_def (A : Type u) [CommRing A] :
    regularFunctionsToAmbient A =
      associatedSheafLift (globalFractionPresheaf A) (globalFractionToAmbient A) := by
  rfl

@[reassoc (attr := simp)]
theorem toRegularFunctions_comp_regularFunctionsToAmbient (A : Type u) [CommRing A] :
    toRegularFunctions A ≫ (regularFunctionsToAmbient A).1 = globalFractionToAmbient A := by
  rw [regularFunctionsToAmbient_def]
  exact toAssociatedSheaf_comp_associatedSheafLift (globalFractionPresheaf A)
    (G := ambientProductSheaf A) (globalFractionToAmbient A)

/-- Uniqueness of the factorization $\mathcal{O}_X \to \tilde{\mathcal{O}}_X$ extending
$O_X \to \tilde{O}_X$. -/
theorem regularFunctionsToAmbient_unique (A : Type u) [CommRing A]
    (ψ : regularFunctionsSheaf A ⟶ ambientProductSheaf A)
    (hψ : toRegularFunctions A ≫ ψ.1 = globalFractionToAmbient A) :
    ψ = regularFunctionsToAmbient A := by
  rw [regularFunctionsToAmbient_def]
  exact associatedSheafLift_unique (globalFractionPresheaf A) (G := ambientProductSheaf A)
    (globalFractionToAmbient A) ψ hψ

/-- Canonical morphism $\mathcal{O}_X \to \mathcal{O}_{\mathrm{Spec}\,A}^{\mathrm{std}}$ from
the sheaf of regular functions to `AlgebraicGeometry.Spec.structureSheaf A`. -/
def regularFunctionsToStructureSheaf (A : Type u) [CommRing A] :
    regularFunctionsSheaf A ⟶ Spec.structureSheaf A :=
  associatedSheafLift (globalFractionPresheaf A) (globalFractionToStructurePresheaf A)

theorem regularFunctionsToStructureSheaf_def (A : Type u) [CommRing A] :
    regularFunctionsToStructureSheaf A =
      associatedSheafLift (globalFractionPresheaf A) (globalFractionToStructurePresheaf A) := by
  rfl

@[reassoc (attr := simp)]
theorem toRegularFunctions_comp_regularFunctionsToStructureSheaf (A : Type u) [CommRing A] :
    toRegularFunctions A ≫ (regularFunctionsToStructureSheaf A).1 =
      globalFractionToStructurePresheaf A := by
  rw [regularFunctionsToStructureSheaf_def]
  exact toAssociatedSheaf_comp_associatedSheafLift (globalFractionPresheaf A)
    (globalFractionToStructurePresheaf A)

/-- Uniqueness of the factorization
$\mathcal{O}_X \to \mathcal{O}_{\mathrm{Spec}\,A}^{\mathrm{std}}$ extending
$O_X \to \mathcal{O}_{\mathrm{Spec}\,A}^{\mathrm{std}}$. -/
theorem regularFunctionsToStructureSheaf_unique (A : Type u) [CommRing A]
    (ψ : regularFunctionsSheaf A ⟶ Spec.structureSheaf A)
    (hψ : toRegularFunctions A ≫ ψ.1 = globalFractionToStructurePresheaf A) :
    ψ = regularFunctionsToStructureSheaf A := by
  rw [regularFunctionsToStructureSheaf_def]
  exact associatedSheafLift_unique (globalFractionPresheaf A)
    (globalFractionToStructurePresheaf A) ψ hψ

/-! ### Canonical isomorphism with the standard structure sheaf -/

/-- The morphism $\mathcal{O}_X \to \mathcal{O}_{\mathrm{Spec}\,A}^{\mathrm{std}}$ induces an
isomorphism on stalks at every prime ideal $\mathfrak{p} \in \mathrm{Spec}\,A$. -/
theorem isIso_stalkFunctor_regularFunctionsToStructureSheaf (A : Type u) [CommRing A]
    (𝔭 : PrimeSpectrum.Top A) :
    IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} 𝔭).map
      (regularFunctionsToStructureSheaf A).1) := by
  have hcomp :
      (TopCat.Presheaf.stalkFunctor CommRingCat.{u} 𝔭).map (toRegularFunctions A) ≫
          (TopCat.Presheaf.stalkFunctor CommRingCat.{u} 𝔭).map
            (regularFunctionsToStructureSheaf A).1 =
        (TopCat.Presheaf.stalkFunctor CommRingCat.{u} 𝔭).map
          (globalFractionToStructurePresheaf A) := by
    rw [← Functor.map_comp, toRegularFunctions_comp_regularFunctionsToStructureSheaf]
  have h1 :
      IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} 𝔭).map (toRegularFunctions A)) :=
    toAssociatedSheaf_stalk_isIso (globalFractionPresheaf A) 𝔭
  have h2 :
      IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} 𝔭).map
        (globalFractionToStructurePresheaf A)) :=
    isIso_stalkFunctor_globalFractionToStructurePresheaf A 𝔭
  have h12 :
      IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} 𝔭).map (toRegularFunctions A) ≫
        (TopCat.Presheaf.stalkFunctor CommRingCat.{u} 𝔭).map
          (regularFunctionsToStructureSheaf A).1) :=
    hcomp.symm ▸ h2
  exact IsIso.of_isIso_comp_left
    ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} 𝔭).map (toRegularFunctions A))
    ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} 𝔭).map
      (regularFunctionsToStructureSheaf A).1)

/-- The canonical morphism $\mathcal{O}_X \to \mathcal{O}_{\mathrm{Spec}\,A}^{\mathrm{std}}$ is
an isomorphism of sheaves. -/
theorem isIso_regularFunctionsToStructureSheaf (A : Type u) [CommRing A] :
    IsIso (regularFunctionsToStructureSheaf A) := by
  have hstalk :
      ∀ 𝔭 : PrimeSpectrum.Top A,
        IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} 𝔭).map
          (regularFunctionsToStructureSheaf A).1) :=
    isIso_stalkFunctor_regularFunctionsToStructureSheaf A
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (regularFunctionsToStructureSheaf A)

/-- Canonical isomorphism of sheaves
$\mathcal{O}_X \cong \mathcal{O}_{\mathrm{Spec}\,A}^{\mathrm{std}}$. -/
def regularFunctionsSheafIsoStructureSheaf (A : Type u) [CommRing A] :
    regularFunctionsSheaf A ≅ Spec.structureSheaf A :=
  have := isIso_regularFunctionsToStructureSheaf A
  asIso (regularFunctionsToStructureSheaf A)

@[simp]
theorem regularFunctionsSheafIsoStructureSheaf_hom (A : Type u) [CommRing A] :
    (regularFunctionsSheafIsoStructureSheaf A).hom = regularFunctionsToStructureSheaf A := by
  rfl

/-! ### Localization transition maps on basic open subsets -/

private theorem isUnit_algebraMap_away_of_basicOpen_le {A : Type u} [CommRing A] {f g : A}
    (h : PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen g) :
    IsUnit (algebraMap A (Localization.Away f) g) := by
  have hrad : f ∈ (Ideal.span ({g} : Set A)).radical :=
    (PrimeSpectrum.basicOpen_le_basicOpen_iff f g).mp h
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
  obtain ⟨c, hfn⟩ := Ideal.mem_span_singleton.mp hn
  have hpow : IsUnit (algebraMap A (Localization.Away f) (f ^ n)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit f).pow n
  rw [hfn, map_mul] at hpow
  exact isUnit_of_mul_isUnit_left hpow

/-- Unique localization ring homomorphism $A_g \to A_f$ induced by an inclusion
$D(f) \subseteq D(g)$ of basic open subsets of $\mathrm{Spec}\,A$. -/
def basicOpenAwayTransitionMap {A : Type u} [CommRing A] {f g : A}
    (h : PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen g) :
    Localization.Away g →+* Localization.Away f :=
  IsLocalization.Away.lift g (isUnit_algebraMap_away_of_basicOpen_le h)

@[simp]
theorem basicOpenAwayTransitionMap_algebraMap {A : Type u} [CommRing A] {f g : A}
    (h : PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen g) (a : A) :
    basicOpenAwayTransitionMap h (algebraMap A (Localization.Away g) a) =
      algebraMap A (Localization.Away f) a :=
  IsLocalization.Away.lift_eq g (isUnit_algebraMap_away_of_basicOpen_le h) a

@[simp]
theorem basicOpenAwayTransitionMap_id {A : Type u} [CommRing A] (f : A) :
    basicOpenAwayTransitionMap (le_refl (PrimeSpectrum.basicOpen f)) =
      RingHom.id (Localization.Away f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  ext a
  simp

@[simp]
theorem basicOpenAwayTransitionMap_comp {A : Type u} [CommRing A] {f g k : A}
    (h₁ : PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen g)
    (h₂ : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen k) :
    (basicOpenAwayTransitionMap h₁).comp (basicOpenAwayTransitionMap h₂) =
      basicOpenAwayTransitionMap (h₁.trans h₂) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers k)
  ext a
  simp

/-! ### Stalks and basic-open sections of $\mathcal{O}_X$ -/

/-- Canonical stalk isomorphism $\mathcal{O}_{X,\mathfrak{p}} \cong A_{\mathfrak{p}}$ at a
prime ideal $\mathfrak{p} \in \mathrm{Spec}\,A$. -/
def regularFunctionsStalkIso (A : Type u) [CommRing A] (𝔭 : PrimeSpectrum.Top A) :
    (regularFunctionsSheaf A).presheaf.stalk 𝔭 ≅
      CommRingCat.of (Localization.AtPrime 𝔭.asIdeal) :=
  associatedSheafStalkIso (globalFractionPresheaf A) 𝔭 ≪≫ globalFractionStalkIso A 𝔭

theorem regularFunctionsStalkIso_hom (A : Type u) [CommRing A] (𝔭 : PrimeSpectrum.Top A) :
    (regularFunctionsStalkIso A 𝔭).hom =
      (associatedSheafStalkIso (globalFractionPresheaf A) 𝔭).hom ≫
        (globalFractionStalkIso A 𝔭).hom := by
  rfl

theorem regularFunctionsStalkIso_inv (A : Type u) [CommRing A] (𝔭 : PrimeSpectrum.Top A) :
    (regularFunctionsStalkIso A 𝔭).inv =
      (globalFractionStalkIso A 𝔭).inv ≫
        (associatedSheafStalkIso (globalFractionPresheaf A) 𝔭).inv := by
  rfl

/-- Compatibility of `regularFunctionsStalkIso` with germs of sections coming from $O_X(U)$. -/
theorem regularFunctionsStalkIso_hom_germ_toRegularFunctions (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (𝔭 : PrimeSpectrum.Top A) (h𝔭 : 𝔭 ∈ U)
    (s : globalFractionSubring A U) :
    (regularFunctionsStalkIso A 𝔭).hom
        ((regularFunctionsSheaf A).presheaf.germ U 𝔭 h𝔭
          ((toRegularFunctions A).app (op U) s)) =
      s.1 ⟨𝔭, h𝔭⟩ := by
  rw [regularFunctionsStalkIso_hom]
  change (globalFractionStalkIso A 𝔭).hom
      ((associatedSheafStalkIso (globalFractionPresheaf A) 𝔭).hom
        ((regularFunctionsSheaf A).presheaf.germ U 𝔭 h𝔭
          ((toRegularFunctions A).app (op U) s))) =
    s.1 ⟨𝔭, h𝔭⟩
  have hgerm :
      (associatedSheafStalkIso (globalFractionPresheaf A) 𝔭).hom
          ((regularFunctionsSheaf A).presheaf.germ U 𝔭 h𝔭
            ((toRegularFunctions A).app (op U) s)) =
        (globalFractionPresheaf A).germ U 𝔭 h𝔭 s := by
    have hcomp :=
      toAssociatedSheaf_germ_comp_associatedSheafStalkIso_hom (globalFractionPresheaf A) 𝔭 U h𝔭
    exact congr_arg (fun φ ↦ φ s) hcomp
  rw [hgerm]
  exact globalFractionStalkIso_hom_germ A U 𝔭 h𝔭 s

@[simp]
theorem regularFunctionsStalkIso_hom_germ_toRegularFunctions_diag (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (𝔭 : PrimeSpectrum.Top A) (h𝔭 : 𝔭 ∈ U) (a : A) :
    (regularFunctionsStalkIso A 𝔭).hom
        ((regularFunctionsSheaf A).presheaf.germ U 𝔭 h𝔭
          ((toRegularFunctions A).app (op U) (diagToGlobalFraction A U a))) =
      primeLocalizationMap A 𝔭 a :=
  regularFunctionsStalkIso_hom_germ_toRegularFunctions A U 𝔭 h𝔭 (diagToGlobalFraction A U a)

/-- On every basic open $D(f)$, the sheafification map $O_X(D(f)) \to \mathcal{O}_X(D(f))$ is
an isomorphism. -/
theorem isIso_toRegularFunctions_basicOpen (A : Type u) [CommRing A] (f : A) :
    IsIso ((toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f))) := by
  have hcomp :
      (toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f)) ≫
          (regularFunctionsToStructureSheaf A).1.app (op (PrimeSpectrum.basicOpen f)) =
        (globalFractionToStructurePresheaf A).app (op (PrimeSpectrum.basicOpen f)) :=
    NatTrans.congr_app (toRegularFunctions_comp_regularFunctionsToStructureSheaf A)
      (op (PrimeSpectrum.basicOpen f))
  have h1 :
      IsIso ((globalFractionToStructurePresheaf A).app (op (PrimeSpectrum.basicOpen f))) :=
    isIso_globalFractionToStructurePresheaf_basicOpen A f
  have h2 :
      IsIso ((regularFunctionsToStructureSheaf A).1.app (op (PrimeSpectrum.basicOpen f))) := by
    have hsheaf : IsIso (regularFunctionsToStructureSheaf A) :=
      isIso_regularFunctionsToStructureSheaf A
    have hpresheaf : IsIso (regularFunctionsToStructureSheaf A).1 :=
      (TopCat.Sheaf.forget CommRingCat.{u} (PrimeSpectrum.Top A)).map_isIso
        (regularFunctionsToStructureSheaf A)
    rw [NatTrans.isIso_iff_isIso_app] at hpresheaf
    exact hpresheaf (op (PrimeSpectrum.basicOpen f))
  have h12 :
      IsIso ((toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f)) ≫
        (regularFunctionsToStructureSheaf A).1.app (op (PrimeSpectrum.basicOpen f))) :=
    hcomp.symm ▸ h1
  exact IsIso.of_isIso_comp_right
    ((toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f)))
    ((regularFunctionsToStructureSheaf A).1.app (op (PrimeSpectrum.basicOpen f)))

/-- Canonical isomorphism $\mathcal{O}_X(D(f)) \cong A_f$ on every basic open subset $D(f)$ of
$\mathrm{Spec}\,A$. -/
def regularFunctionsBasicOpenIso (A : Type u) [CommRing A] (f : A) :
    (regularFunctionsSheaf A).presheaf.obj (op (PrimeSpectrum.basicOpen f)) ≅
      CommRingCat.of (Localization.Away f) :=
  have := isIso_toRegularFunctions_basicOpen A f
  (asIso ((toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f)))).symm ≪≫
    (globalFractionBasicOpenEquiv A f).toCommRingCatIso.symm

theorem regularFunctionsBasicOpenIso_def (A : Type u) [CommRing A] (f : A) :
    regularFunctionsBasicOpenIso A f =
      have := isIso_toRegularFunctions_basicOpen A f
      (asIso ((toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f)))).symm ≪≫
        (globalFractionBasicOpenEquiv A f).toCommRingCatIso.symm := by
  rfl

@[simp]
theorem regularFunctionsBasicOpenIso_inv_algebraMap (A : Type u) [CommRing A] (f a : A) :
    (regularFunctionsBasicOpenIso A f).inv (algebraMap A (Localization.Away f) a) =
      (toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f))
        (diagToGlobalFraction A (PrimeSpectrum.basicOpen f) a) := by
  have hinv :
      (regularFunctionsBasicOpenIso A f).inv =
        (globalFractionBasicOpenEquiv A f).toCommRingCatIso.hom ≫
          (toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f)) := by
    rfl
  rw [hinv]
  change ((toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f)))
      ((globalFractionBasicOpenEquiv A f).toCommRingCatIso.hom
        (algebraMap A (Localization.Away f) a)) =
    ((toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f)))
      (diagToGlobalFraction A (PrimeSpectrum.basicOpen f) a)
  congr 1
  exact globalFractionBasicOpenEquiv_algebraMap A f a

/-- Compatibility of `regularFunctionsBasicOpenIso` with the diagonal map
`diagToGlobalFraction` and `toRegularFunctions`. -/
@[reassoc]
theorem toRegularFunctions_diag_comp_regularFunctionsBasicOpenIso (A : Type u) [CommRing A]
    (f : A) :
    CommRingCat.ofHom (diagToGlobalFraction A (PrimeSpectrum.basicOpen f)) ≫
        (toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f)) ≫
          (regularFunctionsBasicOpenIso A f).hom =
      CommRingCat.ofHom (algebraMap A (Localization.Away f)) := by
  ext a
  change (regularFunctionsBasicOpenIso A f).hom
      ((toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f))
        (diagToGlobalFraction A (PrimeSpectrum.basicOpen f) a)) =
    algebraMap A (Localization.Away f) a
  rw [← regularFunctionsBasicOpenIso_inv_algebraMap A f a]
  rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]

@[simp]
theorem regularFunctionsBasicOpenIso_hom_toRegularFunctions_diag (A : Type u) [CommRing A]
    (f a : A) :
    (regularFunctionsBasicOpenIso A f).hom
        ((toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f))
          (diagToGlobalFraction A (PrimeSpectrum.basicOpen f) a)) =
      algebraMap A (Localization.Away f) a := by
  have h := toRegularFunctions_diag_comp_regularFunctionsBasicOpenIso A f
  exact congr_arg (fun φ ↦ φ a) h

/-- Naturality of `regularFunctionsBasicOpenIso` with respect to inclusions $D(f) \subseteq D(g)$:
restriction on $\mathcal{O}_X$ corresponds to the localization transition homomorphism
`basicOpenAwayTransitionMap`. -/
theorem regularFunctionsBasicOpenIso_natural (A : Type u) [CommRing A] {f g : A}
    (h : PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen g) :
    (regularFunctionsSheaf A).presheaf.map (homOfLE h).op ≫
        (regularFunctionsBasicOpenIso A f).hom =
      (regularFunctionsBasicOpenIso A g).hom ≫
        CommRingCat.ofHom (basicOpenAwayTransitionMap h) := by
  have hinv :
      CommRingCat.ofHom (basicOpenAwayTransitionMap h) ≫
          (regularFunctionsBasicOpenIso A f).inv =
        (regularFunctionsBasicOpenIso A g).inv ≫
          (regularFunctionsSheaf A).presheaf.map (homOfLE h).op := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext a
    change (regularFunctionsBasicOpenIso A f).inv
        (basicOpenAwayTransitionMap h (algebraMap A (Localization.Away g) a)) =
      (regularFunctionsSheaf A).presheaf.map (homOfLE h).op
        ((regularFunctionsBasicOpenIso A g).inv (algebraMap A (Localization.Away g) a))
    rw [basicOpenAwayTransitionMap_algebraMap, regularFunctionsBasicOpenIso_inv_algebraMap,
      regularFunctionsBasicOpenIso_inv_algebraMap]
    have hnat := NatTrans.naturality (toRegularFunctions A) (homOfLE h).op
    have hpt :
        (regularFunctionsSheaf A).presheaf.map (homOfLE h).op
            ((toRegularFunctions A).app (op (PrimeSpectrum.basicOpen g))
              (diagToGlobalFraction A (PrimeSpectrum.basicOpen g) a)) =
          (toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f))
            ((globalFractionPresheaf A).map (homOfLE h).op
              (diagToGlobalFraction A (PrimeSpectrum.basicOpen g) a)) :=
      (congr_arg
        (fun φ ↦ φ (diagToGlobalFraction A (PrimeSpectrum.basicOpen g) a)) hnat).symm
    rw [hpt]
    change ((toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f)))
        (diagToGlobalFraction A (PrimeSpectrum.basicOpen f) a) =
      ((toRegularFunctions A).app (op (PrimeSpectrum.basicOpen f)))
        (globalFractionRestrict A (homOfLE h)
          (diagToGlobalFraction A (PrimeSpectrum.basicOpen g) a))
    rw [globalFractionRestrict_diag]
  rw [Iso.comp_inv_eq] at hinv
  have hinv' := hinv.symm
  rw [Category.assoc, Iso.inv_comp_eq] at hinv'
  exact hinv'

/-- Global sections isomorphism $\mathcal{O}_X(\mathrm{Spec}\,A) \cong A$. -/
def regularFunctionsTopIso (A : Type u) [CommRing A] :
    (regularFunctionsSheaf A).presheaf.obj (op ⊤) ≅ CommRingCat.of A :=
  let htop : PrimeSpectrum.basicOpen (1 : A) = ⊤ := PrimeSpectrum.basicOpen_one
  let e1 :
      (regularFunctionsSheaf A).presheaf.obj (op ⊤) ≅
        (regularFunctionsSheaf A).presheaf.obj (op (PrimeSpectrum.basicOpen (1 : A))) :=
    (regularFunctionsSheaf A).presheaf.mapIso (eqToIso htop).op
  let e2 : Localization.Away (1 : A) ≃+* A :=
    (IsLocalization.atOne A (Localization.Away (1 : A))).symm.toRingEquiv
  e1 ≪≫ regularFunctionsBasicOpenIso A 1 ≪≫ e2.toCommRingCatIso

@[simp]
theorem regularFunctionsTopIso_inv_apply (A : Type u) [CommRing A] (a : A) :
    (regularFunctionsTopIso A).inv a =
      (toRegularFunctions A).app (op ⊤) (diagToGlobalFraction A ⊤ a) := by
  let htop : PrimeSpectrum.basicOpen (1 : A) = ⊤ := PrimeSpectrum.basicOpen_one
  have halg :
      ((IsLocalization.atOne A (Localization.Away (1 : A))).symm.toRingEquiv.symm a) =
        algebraMap A (Localization.Away (1 : A)) a :=
    (IsLocalization.atOne A (Localization.Away (1 : A))).commutes a
  change (regularFunctionsSheaf A).presheaf.map (eqToIso htop).op.inv
      ((regularFunctionsBasicOpenIso A 1).inv
        ((IsLocalization.atOne A (Localization.Away (1 : A))).symm.toRingEquiv.symm a)) = _
  rw [halg, regularFunctionsBasicOpenIso_inv_algebraMap]
  have hnat := NatTrans.naturality (toRegularFunctions A) (eqToIso htop).op.inv
  have hpt :
      (regularFunctionsSheaf A).presheaf.map (eqToIso htop).op.inv
          ((toRegularFunctions A).app (op (PrimeSpectrum.basicOpen (1 : A)))
            (diagToGlobalFraction A (PrimeSpectrum.basicOpen (1 : A)) a)) =
        (toRegularFunctions A).app (op ⊤)
          ((globalFractionPresheaf A).map (eqToIso htop).op.inv
            (diagToGlobalFraction A (PrimeSpectrum.basicOpen (1 : A)) a)) :=
    (congr_arg
      (fun φ ↦ φ (diagToGlobalFraction A (PrimeSpectrum.basicOpen (1 : A)) a)) hnat).symm
  rw [hpt]
  change ((toRegularFunctions A).app (op ⊤))
      (globalFractionRestrict A (eqToHom htop.symm)
        (diagToGlobalFraction A (PrimeSpectrum.basicOpen (1 : A)) a)) =
    ((toRegularFunctions A).app (op ⊤)) (diagToGlobalFraction A ⊤ a)
  rw [globalFractionRestrict_diag]

@[simp]
theorem regularFunctionsTopIso_hom_toRegularFunctions_diag (A : Type u) [CommRing A] (a : A) :
    (regularFunctionsTopIso A).hom
        ((toRegularFunctions A).app (op ⊤) (diagToGlobalFraction A ⊤ a)) = a := by
  rw [← regularFunctionsTopIso_inv_apply A a, ← ConcreteCategory.comp_apply, Iso.inv_hom_id,
    ConcreteCategory.id_apply]

/-- Stalk and basic-open identifications for the sheaf of regular functions $\mathcal{O}_X$ on
$X = \mathrm{Spec}\,A$. -/
theorem proposition_one_regularFunctions (A : Type u) [CommRing A] :
    (∀ 𝔭 : PrimeSpectrum.Top A,
      Nonempty ((regularFunctionsSheaf A).presheaf.stalk 𝔭 ≅
        CommRingCat.of (Localization.AtPrime 𝔭.asIdeal))) ∧
    (∀ f : A,
      Nonempty ((regularFunctionsSheaf A).presheaf.obj (op (PrimeSpectrum.basicOpen f)) ≅
        CommRingCat.of (Localization.Away f))) :=
  ⟨fun 𝔭 ↦ ⟨regularFunctionsStalkIso A 𝔭⟩, fun f ↦ ⟨regularFunctionsBasicOpenIso A f⟩⟩

/-! ### Inverse limit over basic open subsets $D(f) \subseteq U$ -/

/-- Basic open subsets $D(f) \subseteq U$ indexed by elements $f \in A$ with $D(f) \le U$. -/
@[ext]
structure BasicOpenSub {A : Type u} [CommRing A] (U : Opens (PrimeSpectrum.Top A)) where
  /-- Ring element defining the basic open subset $D(\mathrm{elem}) \subseteq U$. -/
  elem : A
  /-- Inclusion witness $D(\mathrm{elem}) \le U$. -/
  basicOpen_le : PrimeSpectrum.basicOpen elem ≤ U

/-- Preorder on `BasicOpenSub U` induced by inclusion of the associated basic open subsets
$D(f) \le D(g)$. -/
instance instPreorderBasicOpenSub {A : Type u} [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) : Preorder (BasicOpenSub U) :=
  Preorder.lift fun x : BasicOpenSub U ↦ PrimeSpectrum.basicOpen x.elem

@[simp]
theorem BasicOpenSub.le_iff {A : Type u} [CommRing A] {U : Opens (PrimeSpectrum.Top A)}
    (x y : BasicOpenSub U) :
    x ≤ y ↔ PrimeSpectrum.basicOpen x.elem ≤ PrimeSpectrum.basicOpen y.elem :=
  Iff.rfl

/-- Inclusion functor from `BasicOpenSub U` into `Opens (PrimeSpectrum.Top A)` sending
$x \mapsto D(x.\mathrm{elem})$. -/
@[expose]
def basicOpenSubInclusion {A : Type u} [CommRing A] (U : Opens (PrimeSpectrum.Top A)) :
    BasicOpenSub U ⥤ Opens (PrimeSpectrum.Top A) where
  obj x := PrimeSpectrum.basicOpen x.elem
  map f := homOfLE f.le

@[simp]
theorem basicOpenSubInclusion_obj {A : Type u} [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (x : BasicOpenSub U) :
    (basicOpenSubInclusion U).obj x = PrimeSpectrum.basicOpen x.elem :=
  rfl

@[simp]
theorem basicOpenSubInclusion_map {A : Type u} [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) {x y : BasicOpenSub U} (f : x ⟶ y) :
    (basicOpenSubInclusion U).map f = homOfLE f.le :=
  rfl

/-- Diagram $(D(f) \subseteq U)^{\mathrm{op}} \to \mathbf{CommRing}$ sending $D(f)$ to the
localization $A_f$ and inclusions $D(f) \le D(g)$ to `basicOpenAwayTransitionMap`. -/
@[expose]
def basicOpenAwayDiagram (A : Type u) [CommRing A] (U : Opens (PrimeSpectrum.Top A)) :
    (BasicOpenSub U)ᵒᵖ ⥤ CommRingCat.{u} where
  obj x := CommRingCat.of (Localization.Away x.unop.elem)
  map f := CommRingCat.ofHom (basicOpenAwayTransitionMap f.unop.le)
  map_id x := by
    change CommRingCat.ofHom (basicOpenAwayTransitionMap (le_refl _)) =
      𝟙 (CommRingCat.of (Localization.Away x.unop.elem))
    rw [basicOpenAwayTransitionMap_id]
    rfl
  map_comp {x y z} f g := by
    change CommRingCat.ofHom (basicOpenAwayTransitionMap (g.unop.le.trans f.unop.le)) =
      CommRingCat.ofHom (basicOpenAwayTransitionMap f.unop.le) ≫
        CommRingCat.ofHom (basicOpenAwayTransitionMap g.unop.le)
    rw [← CommRingCat.ofHom_comp, basicOpenAwayTransitionMap_comp g.unop.le f.unop.le]

@[simp]
theorem basicOpenAwayDiagram_obj (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (x : (BasicOpenSub U)ᵒᵖ) :
    (basicOpenAwayDiagram A U).obj x = CommRingCat.of (Localization.Away x.unop.elem) :=
  rfl

@[simp]
theorem basicOpenAwayDiagram_map (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) {x y : (BasicOpenSub U)ᵒᵖ} (f : x ⟶ y) :
    (basicOpenAwayDiagram A U).map f = CommRingCat.ofHom (basicOpenAwayTransitionMap f.unop.le) :=
  rfl

/-- Natural isomorphism between $\mathcal{O}_X$ restricted to `BasicOpenSub U` and the
localization diagram `basicOpenAwayDiagram A U`. -/
def regularFunctionsRestrictBasicOpenIsoAwayDiagram (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    (basicOpenSubInclusion U).op ⋙ (regularFunctionsSheaf A).presheaf ≅
      basicOpenAwayDiagram A U :=
  NatIso.ofComponents
    (fun x ↦ regularFunctionsBasicOpenIso A x.unop.elem)
    (fun {x y} f ↦ by
      dsimp
      exact regularFunctionsBasicOpenIso_natural A f.unop.le)

@[simp]
theorem regularFunctionsRestrictBasicOpenIsoAwayDiagram_hom_app (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (x : (BasicOpenSub U)ᵒᵖ) :
    (regularFunctionsRestrictBasicOpenIsoAwayDiagram A U).hom.app x =
      (regularFunctionsBasicOpenIso A x.unop.elem).hom := by
  rfl

@[simp]
theorem regularFunctionsRestrictBasicOpenIsoAwayDiagram_inv_app (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (x : (BasicOpenSub U)ᵒᵖ) :
    (regularFunctionsRestrictBasicOpenIsoAwayDiagram A U).inv.app x =
      (regularFunctionsBasicOpenIso A x.unop.elem).inv := by
  rfl

/-- Canonical restriction cone over
`(basicOpenSubInclusion U).op ⋙ (regularFunctionsSheaf A).presheaf` with vertex
$\mathcal{O}_X(U)$. -/
@[expose]
def regularFunctionsBasicOpenCone (A : Type u) [CommRing A] (U : Opens (PrimeSpectrum.Top A)) :
    Limits.Cone ((basicOpenSubInclusion U).op ⋙ (regularFunctionsSheaf A).presheaf) where
  pt := (regularFunctionsSheaf A).presheaf.obj (op U)
  π :=
    { app := fun x ↦ (regularFunctionsSheaf A).presheaf.map (homOfLE x.unop.basicOpen_le).op
      naturality := fun x y f ↦ by
        dsimp
        rw [Category.id_comp, ← Functor.map_comp]
        rfl }

@[simp]
theorem regularFunctionsBasicOpenCone_pt (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    (regularFunctionsBasicOpenCone A U).pt = (regularFunctionsSheaf A).presheaf.obj (op U) :=
  rfl

@[simp]
theorem regularFunctionsBasicOpenCone_π_app (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (x : (BasicOpenSub U)ᵒᵖ) :
    (regularFunctionsBasicOpenCone A U).π.app x =
      (regularFunctionsSheaf A).presheaf.map (homOfLE x.unop.basicOpen_le).op :=
  rfl

private theorem iSup_basicOpenSub_eq {A : Type u} [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    (⨆ x : BasicOpenSub U, PrimeSpectrum.basicOpen x.elem) = U := by
  apply le_antisymm
  · exact iSup_le fun x ↦ x.basicOpen_le
  · intro 𝔭 h𝔭
    obtain ⟨V, ⟨f, rfl⟩, h𝔭V, hVU⟩ :=
      (Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := A))) h𝔭
    exact Opens.mem_iSup.mpr ⟨⟨f, hVU⟩, h𝔭V⟩

private theorem cone_isCompatible_basicOpenSub {A : Type u} [CommRing A]
    {U : Opens (PrimeSpectrum.Top A)}
    (c : Limits.Cone ((basicOpenSubInclusion U).op ⋙ (regularFunctionsSheaf A).presheaf))
    (r : c.pt) :
    (regularFunctionsSheaf A).presheaf.IsCompatible
      (fun x : BasicOpenSub U ↦ PrimeSpectrum.basicOpen x.elem)
      (fun x : BasicOpenSub U ↦ c.π.app (op x) r) := by
  intro x y
  let F := (regularFunctionsSheaf A).presheaf
  let V : BasicOpenSub U → Opens (PrimeSpectrum.Top A) := fun z ↦ PrimeSpectrum.basicOpen z.elem
  let xy : BasicOpenSub U :=
    ⟨x.elem * y.elem, le_trans (PrimeSpectrum.basicOpen_mul x.elem y.elem).le
      (inf_le_left.trans x.basicOpen_le)⟩
  have h_le_xy : V x ⊓ V y ≤ V xy := (PrimeSpectrum.basicOpen_mul x.elem y.elem).symm.le
  have h_xy_x : xy ≤ x := by
    rw [BasicOpenSub.le_iff]
    exact (PrimeSpectrum.basicOpen_mul x.elem y.elem).le.trans inf_le_left
  have h_xy_y : xy ≤ y := by
    rw [BasicOpenSub.le_iff]
    exact (PrimeSpectrum.basicOpen_mul x.elem y.elem).le.trans inf_le_right
  have hx : F.map (homOfLE h_xy_x).op (c.π.app (op x) r) = c.π.app (op xy) r := by
    have hpt := congr_arg (fun φ ↦ φ r) (c.π.naturality (homOfLE h_xy_x).op)
    change c.π.app (op xy) r = F.map (homOfLE h_xy_x).op (c.π.app (op x) r) at hpt
    exact hpt.symm
  have hy : F.map (homOfLE h_xy_y).op (c.π.app (op y) r) = c.π.app (op xy) r := by
    have hpt := congr_arg (fun φ ↦ φ r) (c.π.naturality (homOfLE h_xy_y).op)
    change c.π.app (op xy) r = F.map (homOfLE h_xy_y).op (c.π.app (op y) r) at hpt
    exact hpt.symm
  have h1 :
      F.map (Opens.infLELeft (V x) (V y)).op (c.π.app (op x) r) =
        F.map (homOfLE h_le_xy).op (c.π.app (op xy) r) := by
    have hcomp : Opens.infLELeft (V x) (V y) = homOfLE h_le_xy ≫ homOfLE h_xy_x := rfl
    rw [hcomp, op_comp, F.map_comp]
    change F.map (homOfLE h_le_xy).op (F.map (homOfLE h_xy_x).op (c.π.app (op x) r)) = _
    rw [hx]
  have h2 :
      F.map (Opens.infLERight (V x) (V y)).op (c.π.app (op y) r) =
        F.map (homOfLE h_le_xy).op (c.π.app (op xy) r) := by
    have hcomp : Opens.infLERight (V x) (V y) = homOfLE h_le_xy ≫ homOfLE h_xy_y := rfl
    rw [hcomp, op_comp, F.map_comp]
    change F.map (homOfLE h_le_xy).op (F.map (homOfLE h_xy_y).op (c.π.app (op y) r)) = _
    rw [hy]
  exact h1.trans h2.symm

/-- The restriction cone `regularFunctionsBasicOpenCone A U` is a limit cone, by applying the
unique gluing sheaf condition to the basic open cover $\{D(f) \subseteq U\}$. -/
def regularFunctionsBasicOpenConeIsLimit (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    Limits.IsLimit (regularFunctionsBasicOpenCone A U) := by
  let F := (regularFunctionsSheaf A).presheaf
  have hsheaf : F.IsSheafUniqueGluing :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F).mp (regularFunctionsSheaf A).property
  let V : BasicOpenSub U → Opens (PrimeSpectrum.Top A) :=
    fun x ↦ PrimeSpectrum.basicOpen x.elem
  have hsup : (⨆ x : BasicOpenSub U, V x) = U := iSup_basicOpenSub_eq U
  let liftElt : ∀ (c : Limits.Cone ((basicOpenSubInclusion U).op ⋙ F)),
      c.pt → F.obj (op U) := by
    intro c r
    let sf : ∀ x : BasicOpenSub U, F.obj (op (V x)) := fun x ↦ c.π.app (op x) r
    have hcpt : F.IsCompatible V sf := cone_isCompatible_basicOpenSub c r
    exact F.map (eqToHom hsup.symm).op (hsheaf V sf hcpt).choose
  have hlift_spec :
      ∀ (c : Limits.Cone ((basicOpenSubInclusion U).op ⋙ F)) (r : c.pt)
        (x : BasicOpenSub U),
        F.map (homOfLE x.basicOpen_le).op (liftElt c r) = c.π.app (op x) r := by
    intro c r x
    let sf : ∀ y : BasicOpenSub U, F.obj (op (V y)) := fun y ↦ c.π.app (op y) r
    have hcpt : F.IsCompatible V sf := cone_isCompatible_basicOpenSub c r
    dsimp [liftElt]
    rw [← ConcreteCategory.comp_apply, ← F.map_comp]
    have hcomp :
        (eqToHom hsup.symm).op ≫ (homOfLE x.basicOpen_le).op = (Opens.leSupr V x).op := rfl
    rw [hcomp]
    exact (hsheaf V sf hcpt).choose_spec.1 x
  have huniq_elt :
      ∀ (c : Limits.Cone ((basicOpenSubInclusion U).op ⋙ F)) (r : c.pt)
        (u : F.obj (op U)),
        (∀ x : BasicOpenSub U, F.map (homOfLE x.basicOpen_le).op u = c.π.app (op x) r) →
        u = liftElt c r := by
    intro c r u hu
    let sf : ∀ x : BasicOpenSub U, F.obj (op (V x)) := fun x ↦ c.π.app (op x) r
    have hcpt : F.IsCompatible V sf := cone_isCompatible_basicOpenSub c r
    have h1 : F.map (eqToHom hsup).op u = (hsheaf V sf hcpt).choose := by
      refine (hsheaf V sf hcpt).choose_spec.2 (F.map (eqToHom hsup).op u) fun x ↦ ?_
      rw [← ConcreteCategory.comp_apply, ← F.map_comp]
      have hcomp :
          (eqToHom hsup).op ≫ (Opens.leSupr V x).op = (homOfLE x.basicOpen_le).op := rfl
      rw [hcomp]
      exact hu x
    have h2 : F.map (eqToHom hsup).op (liftElt c r) = (hsheaf V sf hcpt).choose := by
      refine (hsheaf V sf hcpt).choose_spec.2 (F.map (eqToHom hsup).op (liftElt c r)) fun x ↦ ?_
      rw [← ConcreteCategory.comp_apply, ← F.map_comp]
      have hcomp :
          (eqToHom hsup).op ≫ (Opens.leSupr V x).op = (homOfLE x.basicOpen_le).op := rfl
      rw [hcomp]
      exact hlift_spec c r x
    have hgu := congr_arg (F.map (eqToHom hsup.symm).op) (h1.trans h2.symm)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp] at hgu
    have hid : (eqToHom hsup).op ≫ (eqToHom hsup.symm).op = 𝟙 (op U) := by
      rw [← op_comp, eqToHom_trans, eqToHom_refl, op_id]
    rw [hid, F.map_id, ConcreteCategory.id_apply] at hgu
    exact hgu
  refine
    { lift := fun c ↦
        CommRingCat.ofHom
          { toFun := liftElt c
            map_one' := by
              refine (huniq_elt c 1 1 fun x ↦ ?_).symm
              simp only [map_one]
              rfl
            map_mul' := fun r₁ r₂ ↦ by
              refine (huniq_elt c (r₁ * r₂) (liftElt c r₁ * liftElt c r₂) fun x ↦ ?_).symm
              rw [map_mul, hlift_spec c r₁ x, hlift_spec c r₂ x, map_mul]
              rfl
            map_zero' := by
              refine (huniq_elt c 0 0 fun x ↦ ?_).symm
              simp only [map_zero]
              rfl
            map_add' := fun r₁ r₂ ↦ by
              refine (huniq_elt c (r₁ + r₂) (liftElt c r₁ + liftElt c r₂) fun x ↦ ?_).symm
              rw [map_add, hlift_spec c r₁ x, hlift_spec c r₂ x, map_add]
              rfl }
      fac := fun c x ↦ by
        ext r
        exact hlift_spec c r x.unop
      uniq := fun c m hm ↦ by
        ext r
        refine huniq_elt c r (m r) fun x ↦ ?_
        exact congr_arg (fun φ ↦ φ r) (hm (op x)) }

/-- Canonical cone over `basicOpenAwayDiagram A U` with vertex $\mathcal{O}_X(U)$, obtained by
transporting `regularFunctionsBasicOpenCone A U` along
`regularFunctionsRestrictBasicOpenIsoAwayDiagram A U`. -/
@[expose]
def regularFunctionsBasicOpenAwayCone (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    Limits.Cone (basicOpenAwayDiagram A U) :=
  (Limits.Cone.postcompose (regularFunctionsRestrictBasicOpenIsoAwayDiagram A U).hom).obj
    (regularFunctionsBasicOpenCone A U)

@[simp]
theorem regularFunctionsBasicOpenAwayCone_pt (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    (regularFunctionsBasicOpenAwayCone A U).pt = (regularFunctionsSheaf A).presheaf.obj (op U) :=
  rfl

@[simp]
theorem regularFunctionsBasicOpenAwayCone_π_app (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (x : (BasicOpenSub U)ᵒᵖ) :
    (regularFunctionsBasicOpenAwayCone A U).π.app x =
      (regularFunctionsSheaf A).presheaf.map (homOfLE x.unop.basicOpen_le).op ≫
        (regularFunctionsBasicOpenIso A x.unop.elem).hom := by
  change (regularFunctionsBasicOpenCone A U).π.app x ≫
      (regularFunctionsRestrictBasicOpenIsoAwayDiagram A U).hom.app x = _
  rw [regularFunctionsBasicOpenCone_π_app,
    regularFunctionsRestrictBasicOpenIsoAwayDiagram_hom_app]
  rfl

/-- The cone `regularFunctionsBasicOpenAwayCone A U` is a limit cone over
`basicOpenAwayDiagram A U`. -/
def regularFunctionsBasicOpenAwayConeIsLimit (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    Limits.IsLimit (regularFunctionsBasicOpenAwayCone A U) :=
  (Limits.IsLimit.postcomposeHomEquiv (regularFunctionsRestrictBasicOpenIsoAwayDiagram A U)
    (regularFunctionsBasicOpenCone A U)).symm (regularFunctionsBasicOpenConeIsLimit A U)

/-- Canonical isomorphism
$\mathcal{O}_X(U) \cong \varprojlim_{D(f) \subseteq U} A_f$ for every Zariski open subset
$U \subseteq \mathrm{Spec}\,A$. -/
def regularFunctionsSectionsIsoLimitAway (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    (regularFunctionsSheaf A).presheaf.obj (op U) ≅ Limits.limit (basicOpenAwayDiagram A U) :=
  Limits.IsLimit.conePointUniqueUpToIso
    (regularFunctionsBasicOpenAwayConeIsLimit A U)
    (Limits.limit.isLimit (basicOpenAwayDiagram A U))

@[reassoc (attr := simp)]
theorem regularFunctionsSectionsIsoLimitAway_hom_comp_π (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (x : (BasicOpenSub U)ᵒᵖ) :
    (regularFunctionsSectionsIsoLimitAway A U).hom ≫
        Limits.limit.π (basicOpenAwayDiagram A U) x =
      (regularFunctionsSheaf A).presheaf.map (homOfLE x.unop.basicOpen_le).op ≫
        (regularFunctionsBasicOpenIso A x.unop.elem).hom := by
  rw [← regularFunctionsBasicOpenAwayCone_π_app A U x]
  exact Limits.IsLimit.conePointUniqueUpToIso_hom_comp
    (regularFunctionsBasicOpenAwayConeIsLimit A U)
    (Limits.limit.isLimit (basicOpenAwayDiagram A U)) x

/-! ### Sheafification isomorphism when $O_X$ is a sheaf (and for principal ideal rings) -/

/-- The sheafification morphism $O_X \to \mathcal{O}_X$ is an isomorphism of presheaves if and
only if $O_X$ is already a sheaf. -/
theorem isIso_toRegularFunctions_iff_isSheaf (A : Type u) [CommRing A] :
    IsIso (toRegularFunctions A) ↔ (globalFractionPresheaf A).IsSheaf := by
  constructor
  · intro _
    exact TopCat.Presheaf.isSheaf_of_iso
      (asIso (toRegularFunctions A)).symm (regularFunctionsSheaf A).2
  · intro hsheaf
    have hcomp :
        toRegularFunctions A ≫ (regularFunctionsToStructureSheaf A).1 =
          globalFractionToStructurePresheaf A :=
      toRegularFunctions_comp_regularFunctionsToStructureSheaf A
    have h1 : IsIso (globalFractionToStructurePresheaf A) :=
      (isSheaf_globalFractionPresheaf_iff_isIso A).mp hsheaf
    have h2 : IsIso (regularFunctionsToStructureSheaf A).1 :=
      have := isIso_regularFunctionsToStructureSheaf A
      (TopCat.Sheaf.forget CommRingCat.{u} (PrimeSpectrum.Top A)).map_isIso
        (regularFunctionsToStructureSheaf A)
    have h12 : IsIso (toRegularFunctions A ≫ (regularFunctionsToStructureSheaf A).1) :=
      hcomp.symm ▸ h1
    exact IsIso.of_isIso_comp_right (toRegularFunctions A) (regularFunctionsToStructureSheaf A).1

/-- Whenever $O_X$ is a sheaf, the sheaf of regular functions $\mathcal{O}_X$ is canonically
isomorphic to the global fraction sheaf $O_X$. -/
def regularFunctionsSheafIsoGlobalFractionOfIsSheaf (A : Type u) [CommRing A]
    (hsheaf : (globalFractionPresheaf A).IsSheaf) :
    regularFunctionsSheaf A ≅ ⟨globalFractionPresheaf A, hsheaf⟩ :=
  have := (isIso_toRegularFunctions_iff_isSheaf A).mpr hsheaf
  { hom := ⟨inv (toRegularFunctions A)⟩
    inv := ⟨toRegularFunctions A⟩
    hom_inv_id := by
      apply CategoryTheory.Sheaf.hom_ext
      exact IsIso.inv_hom_id (toRegularFunctions A)
    inv_hom_id := by
      apply CategoryTheory.Sheaf.hom_ext
      exact IsIso.hom_inv_id (toRegularFunctions A) }

@[simp]
theorem regularFunctionsSheafIsoGlobalFractionOfIsSheaf_inv (A : Type u) [CommRing A]
    (hsheaf : (globalFractionPresheaf A).IsSheaf) :
    (regularFunctionsSheafIsoGlobalFractionOfIsSheaf A hsheaf).inv = ⟨toRegularFunctions A⟩ := by
  rfl

/-- When $A$ is a principal ideal ring, the sheafification morphism $O_X \to \mathcal{O}_X$ is
an isomorphism of presheaves. -/
theorem isIso_toRegularFunctions_of_isPrincipalIdealRing (A : Type u) [CommRing A]
    [IsPrincipalIdealRing A] :
    IsIso (toRegularFunctions A) :=
  (isIso_toRegularFunctions_iff_isSheaf A).mpr
    (isSheaf_globalFractionPresheaf_of_isPrincipalIdealRing A)

/-- When $A$ is a principal ideal ring, the sheaf of regular functions $\mathcal{O}_X$ is
canonically isomorphic to the global fraction sheaf $O_X$. -/
def regularFunctionsSheafIsoGlobalFractionOfIsPrincipalIdealRing (A : Type u) [CommRing A]
    [IsPrincipalIdealRing A] :
    regularFunctionsSheaf A ≅
      ⟨globalFractionPresheaf A, isSheaf_globalFractionPresheaf_of_isPrincipalIdealRing A⟩ :=
  regularFunctionsSheafIsoGlobalFractionOfIsSheaf A
    (isSheaf_globalFractionPresheaf_of_isPrincipalIdealRing A)

@[simp]
theorem regularFunctionsSheafIsoGlobalFraction_of_isPrincipalIdealRing_inv (A : Type u)
    [CommRing A] [IsPrincipalIdealRing A] :
    (regularFunctionsSheafIsoGlobalFractionOfIsPrincipalIdealRing A).inv =
      ⟨toRegularFunctions A⟩ := by
  rfl

end Papers.arxiv_2511_03433
