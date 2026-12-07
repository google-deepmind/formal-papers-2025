module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.CategoryTheory.Monoidal.MatAnomalousAction
public import Papers.arxiv_2505_01826.ActionHelpers

/-!
# Associator Modifications and Main Theorem (Theorem 1.1)

Formalizes Definition 3.6, Lemma 3.7, and Theorem 1.1 of Noah Lanier, "Anomalous Actions of Groups
on Tensor Categories" (`arXiv:2505.01826v2`). For the monoidal autoequivalences
`anomalousAutoequiv` (`q_*`) and pseudonatural composition 2-cells `anomalousComp` (`(U_{q, r},
χ̃_{q, r})`) on the homogeneous crossed product `anomalousHomogCrossedProduct A π ρ ω hω`, we
construct the associator modification 3-cells `anomalousAssoc` (`Ω_{q, r, s}`) twisted by
`omegaScalar`, prove the Stasheff pentagonator equation twisted by `π`, assemble the homogeneous
`π`-anomalous `Q`-action (`anomalousHomogAction`), and lift it functorially via
`AnomalousAction.mapMat` to the full direct-sum twisted crossed product
`anomalousCrossedProduct A π ρ ω hω = Mat_ (anomalousHomogCrossedProduct A π ρ ω hω)`.

## Main declarations

* `anomalousCrossedProduct`: abbreviation for the direct-sum twisted crossed product
  `TwistedCrossedProduct (A.restrict ρ.ker.subtype) (ω.restrictKerThreeCocycle ...)`.
* `anomalousAssocIso`: the associator isomorphism
  `(q_* U_{r, s}) ⊗ U_{q, r * s} ≅ U_{q, r} ⊗ U_{q * r, s}` twisted by `omegaScalar`
  (Definition 3.6).
* `anomalousAssoc`: bundled `InvertibleModification` 3-cell `Ω_{q, r, s}` (Lemma 3.7).
* `anomalousHomogActionOfSection`, `anomalousHomogAction`: the homogeneous `π`-anomalous
  `Q`-action on `anomalousHomogCrossedProduct A π ρ ω hω`.
* `anomalousActionOfSection`: explicit `AnomalousAction k Q (anomalousCrossedProduct A π ρ ω hω) π`
  for a chosen unital section `sec : Q → G` (Theorem 1.1).
* `anomalousAction`, `exists_anomalousAction`: Theorem 1.1 on the direct-sum twisted crossed
  product assuming only surjectivity of `ρ : G →* Q`.

## Source correspondence

* `Anomalous_Actions_of_Groups_on_Tensor_Categories.tex`
  (`arXiv:2505.01826v2`): Section 3, Definition 3.6, Lemma 3.7, and
  Theorem 1.1.

## Formalization Notes

See `Papers/arxiv_2505_01826/Errata.lean` for the exact modification scalar `omegaScalar` replacing
`ω (sec q) (sec r) (sec s)` in Definition 3.6 on non-split extensions.
-/

public section

noncomputable section

universe w uQ uG u v

namespace Papers.arxiv_2505_01826

open CategoryTheory CategoryTheory.MonoidalCategory

/-! ### Associator Modifications `Ω_{q, r, s}` and Main Theorem (Theorem 1.1) -/

section Stage3Public

variable {k : Type w} [CommRing k] {Q : Type uQ} [Group Q] {G : Type uG} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (A : MonoidalGroupAction k G C) (π : NormalizedFourCocycle Q k)
  (ρ : G →* Q) (ω : NormalizedCochain₃ G kˣ)
  (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w))
  (sec : Q → G)

/-- The direct-sum twisted crossed product category
$\mathcal{C} \rtimes_{\omega|_K} K = \bigoplus_{\sigma \in K} \mathcal{C}_\sigma$ attached to a
monoidal `G`-action `A`, a group homomorphism `ρ : G →* Q`, and a normalized 3-cochain `ω`
trivializing `ρ^* π`. -/
abbrev anomalousCrossedProduct :=
  TwistedCrossedProduct (A.restrict ρ.ker.subtype)
    (ω.restrictKerThreeCocycle ρ π.π π.one_fst π.one_snd π.one_thd π.one_fth hω)

local notation "CrossedCat" => anomalousHomogCrossedProduct A π ρ ω hω

/-- Associator isomorphism `(q_* U_{r, s}) ⊗ U_{q, r * s} ≅ U_{q, r} ⊗ U_{q * r, s}` in
`anomalousHomogCrossedProduct A π ρ ω hω`, twisted by `omegaScalar` (Definition 3.6). -/
def anomalousAssocIso (hsec : ∀ q : Q, ρ (sec q) = q) (q r s : Q) :
    ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj
        (anomalousUnitObj A π ρ ω hω sec hsec r s) ⊗
      anomalousUnitObj A π ρ ω hω sec hsec q (r * s)) ≅
    (anomalousUnitObj A π ρ ω hω sec hsec q r ⊗
      anomalousUnitObj A π ρ ω hω sec hsec (q * r) s) where
  hom := ⟨fun _ ↦ ((omegaScalar (⇑ω) sec q r s : kˣ) : k) • omegaC A sec q r s⟩
  inv := ⟨fun _ ↦ (((omegaScalar (⇑ω) sec q r s)⁻¹ : kˣ) : k) • omegaInvC A sec q r s⟩
  hom_inv_id := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hd :
        ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj
            (anomalousUnitObj A π ρ ω hω sec hsec r s) ⊗
          anomalousUnitObj A π ρ ω hω sec hsec q (r * s)).deg =
        (anomalousUnitObj A π ρ ω hω sec hsec q r ⊗
          anomalousUnitObj A π ρ ω hω sec hsec (q * r) s).deg :=
      Subtype.ext (factorSet_cocycle sec q r s)
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hd h).trans ?_
    change (((omegaScalar (⇑ω) sec q r s : kˣ) : k) • omegaC A sec q r s) ≫
        ((((omegaScalar (⇑ω) sec q r s)⁻¹ : kˣ) : k) • omegaInvC A sec q r s) = 𝟙 _
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul]
    exact omegaC_inv_comp A sec q r s
  inv_hom_id := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hd :
        (anomalousUnitObj A π ρ ω hω sec hsec q r ⊗
          anomalousUnitObj A π ρ ω hω sec hsec (q * r) s).deg =
        ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj
            (anomalousUnitObj A π ρ ω hω sec hsec r s) ⊗
          anomalousUnitObj A π ρ ω hω sec hsec q (r * s)).deg :=
      Subtype.ext (factorSet_cocycle sec q r s).symm
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hd h).trans ?_
    change ((((omegaScalar (⇑ω) sec q r s)⁻¹ : kˣ) : k) • omegaInvC A sec q r s) ≫
        (((omegaScalar (⇑ω) sec q r s : kˣ) : k) • omegaC A sec q r s) = 𝟙 _
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]
    exact omegaInvC_comp A sec q r s

/-- Underlying morphism in `C` of `(anomalousAssocIso ... q r s).hom`. -/
@[simp]
theorem anomalousAssocIso_hom_toFun (hsec : ∀ q : Q, ρ (sec q) = q) (q r s : Q)
    (h : ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj
            (anomalousUnitObj A π ρ ω hω sec hsec r s) ⊗
          anomalousUnitObj A π ρ ω hω sec hsec q (r * s)).deg =
      (anomalousUnitObj A π ρ ω hω sec hsec q r ⊗
        anomalousUnitObj A π ρ ω hω sec hsec (q * r) s).deg) :
    (anomalousAssocIso A π ρ ω hω sec hsec q r s).hom.toFun h =
      ((omegaScalar (⇑ω) sec q r s : kˣ) : k) • omegaC A sec q r s := by rfl

/-- Underlying morphism in `C` of `(anomalousAssocIso ... q r s).inv`. -/
@[simp]
theorem anomalousAssocIso_inv_toFun (hsec : ∀ q : Q, ρ (sec q) = q) (q r s : Q)
    (h : (anomalousUnitObj A π ρ ω hω sec hsec q r ⊗
        anomalousUnitObj A π ρ ω hω sec hsec (q * r) s).deg =
      ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj
          (anomalousUnitObj A π ρ ω hω sec hsec r s) ⊗
        anomalousUnitObj A π ρ ω hω sec hsec q (r * s)).deg) :
    (anomalousAssocIso A π ρ ω hω sec hsec q r s).inv.toFun h =
      (((omegaScalar (⇑ω) sec q r s)⁻¹ : kˣ) : k) • omegaInvC A sec q r s := by rfl

private lemma eqToHom_act_obj_toFun {q₁ q₂ : Q} (hq : q₁ = q₂) (X : CrossedCat)
    (h : ((anomalousAutoequiv A π ρ ω hω sec q₁).equiv.functor.obj X).deg =
      ((anomalousAutoequiv A π ρ ω hω sec q₂).equiv.functor.obj X).deg) :
    (eqToHom (congrArg (fun E : LinearMonoidalAutoequiv k CrossedCat ↦ E.equiv.functor.obj X)
        (congrArg (anomalousAutoequiv A π ρ ω hω sec) hq))).toFun h =
      eqToHom (congrArg (fun t ↦ (A.act t).obj X.obj) (congrArg sec hq)) := by
  subst hq; rfl

private lemma eqToHom_unitObj_toFun (hsec : ∀ q : Q, ρ (sec q) = q)
    {q₁ q₂ r₁ r₂ : Q} (hq : q₁ = q₂) (hr : r₁ = r₂)
    (h : (anomalousUnitObj A π ρ ω hω sec hsec q₁ r₁).deg =
      (anomalousUnitObj A π ρ ω hω sec hsec q₂ r₂).deg) :
    (eqToHom (congrArg₂ (anomalousUnitObj A π ρ ω hω sec hsec) hq hr)).toFun h = 𝟙 (𝟙_ C) := by
  subst hq; subst hr; rfl

private lemma crossed_associator_hom_toFun (X Y Z : CrossedCat)
    (h : ((X ⊗ Y) ⊗ Z).deg = (X ⊗ (Y ⊗ Z)).deg) :
    (α_ X Y Z).hom.toFun h =
      (((ω X.deg.1 Y.deg.1 Z.deg.1)⁻¹ : kˣ) : k) •
        assocHomC A X.deg.1 Y.deg.1 X.obj Y.obj Z.obj := by
  rw [HomogeneousCrossedProduct.associator_hom_toFun X Y Z h,
    NormalizedCochain₃.restrictKerThreeCocycle_ω]
  rfl

private lemma crossed_associator_inv_toFun (X Y Z : CrossedCat)
    (h : (X ⊗ (Y ⊗ Z)).deg = ((X ⊗ Y) ⊗ Z).deg) :
    (α_ X Y Z).inv.toFun h =
      ((ω X.deg.1 Y.deg.1 Z.deg.1 : kˣ) : k) •
        assocInvC A X.deg.1 Y.deg.1 X.obj Y.obj Z.obj := by
  rw [HomogeneousCrossedProduct.associator_inv_toFun X Y Z h,
    NormalizedCochain₃.restrictKerThreeCocycle_ω, assocInvC_def]
  have hm : ((A.restrict ρ.ker.subtype).mulIso X.deg Y.deg).hom.app Z.obj =
      (A.mulIso X.deg.1 Y.deg.1).hom.app Z.obj := by
    change (A.mulIso X.deg.1 Y.deg.1).hom.app Z.obj ≫ 𝟙 _ = _
    exact Category.comp_id _
  rw [hm]
  simp only [eqToHom_refl, Category.id_comp]
  rfl

private lemma anomalousAssoc_comm (hsec : ∀ q : Q, ρ (sec q) = q) (q r s : Q) (X : CrossedCat) :
    ((LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerLeft (anomalousAutoequiv A π ρ ω hω sec q)
          (anomalousComp A π ρ ω hω sec hsec r s))
        (anomalousComp A π ρ ω hω sec hsec q (r * s))).reassocSource.castTarget
        (congrArg (anomalousAutoequiv A π ρ ω hω sec) (mul_assoc q r s).symm)).iso.hom.app X ≫
      ((anomalousAssocIso A π ρ ω hω sec hsec q r s).hom ▷
        (anomalousAutoequiv A π ρ ω hω sec ((q * r) * s)).equiv.functor.obj X) =
    ((((anomalousAutoequiv A π ρ ω hω sec q).comp
        (anomalousAutoequiv A π ρ ω hω sec r)).comp
        (anomalousAutoequiv A π ρ ω hω sec s)).equiv.functor.obj X ◁
      (anomalousAssocIso A π ρ ω hω sec hsec q r s).hom) ≫
      (LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerRight
          (anomalousComp A π ρ ω hω sec hsec q r)
          (anomalousAutoequiv A π ρ ω hω sec s))
        (anomalousComp A π ρ ω hω sec hsec (q * r) s)).iso.hom.app X := by
  let F := anomalousAutoequiv A π ρ ω hω sec
  let Cmp := anomalousComp A π ρ ω hω sec hsec
  let U := anomalousUnitObj A π ρ ω hω sec hsec
  let Ω := anomalousAssocIso A π ρ ω hω sec hsec q r s
  rcases X with ⟨V, x⟩
  refine HomogeneousCrossedProduct.hom_ext fun h ↦ ?_
  have hLHS_eq :
      ((LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerLeft (F q) (Cmp r s))
          (Cmp q (r * s))).reassocSource.castTarget
          (congrArg F (mul_assoc q r s).symm)).iso.hom.app ⟨V, x⟩ ≫
        (Ω.hom ▷ (F ((q * r) * s)).equiv.functor.obj ⟨V, x⟩) =
      (α_ (((F q).comp ((F r).comp (F s))).equiv.functor.obj ⟨V, x⟩)
          ((F q).equiv.functor.obj (Cmp r s).obj) (Cmp q (r * s)).obj).inv ≫
        ((Functor.LaxMonoidal.μ (F q).equiv.functor
              (((F r).comp (F s)).equiv.functor.obj ⟨V, x⟩) (Cmp r s).obj ≫
            (F q).equiv.functor.map ((Cmp r s).iso.hom.app ⟨V, x⟩) ≫
            Functor.OplaxMonoidal.δ (F q).equiv.functor
              (Cmp r s).obj ((F (r * s)).equiv.functor.obj ⟨V, x⟩)) ▷ (Cmp q (r * s)).obj) ≫
        (α_ ((F q).equiv.functor.obj (Cmp r s).obj)
            (((F q).comp (F (r * s))).equiv.functor.obj ⟨V, x⟩) (Cmp q (r * s)).obj).hom ≫
        ((F q).equiv.functor.obj (Cmp r s).obj ◁ (Cmp q (r * s)).iso.hom.app ⟨V, x⟩) ≫
        (α_ ((F q).equiv.functor.obj (Cmp r s).obj) (Cmp q (r * s)).obj
            ((F (q * (r * s))).equiv.functor.obj ⟨V, x⟩)).inv ≫
        (((F q).equiv.functor.obj (Cmp r s).obj ⊗ (Cmp q (r * s)).obj) ◁
          eqToHom (congrArg (fun E : LinearMonoidalAutoequiv k CrossedCat ↦
            E.equiv.functor.obj ⟨V, x⟩) (congrArg F (mul_assoc q r s).symm))) ≫
        (Ω.hom ▷ (F ((q * r) * s)).equiv.functor.obj ⟨V, x⟩) := by
    simp only [LinearPseudonaturalIso.castTarget_iso_hom_app,
      LinearPseudonaturalIso.reassocSource_iso_hom_app,
      LinearPseudonaturalIso.vcomp_iso_hom_app, LinearPseudonaturalIso.whiskerLeft_iso_hom_app,
      LinearPseudonaturalIso.reassocSource_obj, LinearPseudonaturalIso.vcomp_obj,
      LinearPseudonaturalIso.whiskerLeft_obj]
    exact (Category.assoc _ _ _).trans <| (Category.assoc _ _ _).trans <|
      congrArg (_ ≫ ·) <| (Category.assoc _ _ _).trans <|
        congrArg (_ ≫ ·) <| (Category.assoc _ _ _).trans <|
          congrArg (_ ≫ ·) (Category.assoc _ _ _)
  have hRHS_eq :
      ((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩ ◁ Ω.hom) ≫
        (LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerRight (Cmp q r) (F s))
          (Cmp (q * r) s)).iso.hom.app ⟨V, x⟩ =
      ((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩ ◁ Ω.hom) ≫
        (α_ ((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩)
            (Cmp q r).obj (Cmp (q * r) s).obj).inv ≫
        ((Cmp q r).iso.hom.app ((F s).equiv.functor.obj ⟨V, x⟩) ▷ (Cmp (q * r) s).obj) ≫
        (α_ (Cmp q r).obj (((F (q * r)).comp (F s)).equiv.functor.obj ⟨V, x⟩)
            (Cmp (q * r) s).obj).hom ≫
        ((Cmp q r).obj ◁ (Cmp (q * r) s).iso.hom.app ⟨V, x⟩) ≫
        (α_ (Cmp q r).obj (Cmp (q * r) s).obj
            ((F ((q * r) * s)).equiv.functor.obj ⟨V, x⟩)).inv := by
    simp only [LinearPseudonaturalIso.vcomp_iso_hom_app,
      LinearPseudonaturalIso.whiskerRight_iso_hom_app, LinearPseudonaturalIso.whiskerRight_obj]
    rfl
  -- Extract LHS and RHS `.toFun h` cleanly without changing intermediate object types:
  have hL1 : ((((F q).comp ((F r).comp (F s))).equiv.functor.obj ⟨V, x⟩) ⊗
        ((F q).equiv.functor.obj (Cmp r s).obj ⊗ (Cmp q (r * s)).obj)).deg =
      (((((F q).comp ((F r).comp (F s))).equiv.functor.obj ⟨V, x⟩) ⊗
        (F q).equiv.functor.obj (Cmp r s).obj) ⊗ (Cmp q (r * s)).obj).deg := (mul_assoc _ _ _).symm
  have hL2a : ((((F q).comp ((F r).comp (F s))).equiv.functor.obj ⟨V, x⟩) ⊗
        (F q).equiv.functor.obj (Cmp r s).obj).deg =
      ((F q).equiv.functor.obj ((((F r).comp (F s)).equiv.functor.obj ⟨V, x⟩) ⊗
        (Cmp r s).obj)).deg := (conj_sub_mul ρ (sec q) _ _).symm
  have hL2b : ((F q).equiv.functor.obj ((((F r).comp (F s)).equiv.functor.obj ⟨V, x⟩) ⊗
        (Cmp r s).obj)).deg =
      ((F q).equiv.functor.obj ((Cmp r s).obj ⊗ (F (r * s)).equiv.functor.obj ⟨V, x⟩)).deg :=
    congrArg (fun d : ρ.ker ↦ (⟨conj (sec q) d.1, conj_mem_ker ρ (sec q) d.2⟩ : ρ.ker))
      (Subtype.ext (conj_sec_mul_factorSet sec r s x.1))
  have hL2c : ((F q).equiv.functor.obj ((Cmp r s).obj ⊗
        (F (r * s)).equiv.functor.obj ⟨V, x⟩)).deg =
      ((F q).equiv.functor.obj (Cmp r s).obj ⊗
        ((F q).comp (F (r * s))).equiv.functor.obj ⟨V, x⟩).deg := conj_sub_mul ρ (sec q) _ _
  have hL2 : (((((F q).comp ((F r).comp (F s))).equiv.functor.obj ⟨V, x⟩) ⊗
        (F q).equiv.functor.obj (Cmp r s).obj) ⊗ (Cmp q (r * s)).obj).deg =
      (((F q).equiv.functor.obj (Cmp r s).obj ⊗
        ((F q).comp (F (r * s))).equiv.functor.obj ⟨V, x⟩) ⊗ (Cmp q (r * s)).obj).deg :=
    congrArg (· * (Cmp q (r * s)).obj.deg) (hL2a.trans (hL2b.trans hL2c))
  have hL3 : (((F q).equiv.functor.obj (Cmp r s).obj ⊗
        ((F q).comp (F (r * s))).equiv.functor.obj ⟨V, x⟩) ⊗ (Cmp q (r * s)).obj).deg =
      ((F q).equiv.functor.obj (Cmp r s).obj ⊗
        (((F q).comp (F (r * s))).equiv.functor.obj ⟨V, x⟩ ⊗ (Cmp q (r * s)).obj)).deg :=
    mul_assoc _ _ _
  have hL4 : ((F q).equiv.functor.obj (Cmp r s).obj ⊗
        (((F q).comp (F (r * s))).equiv.functor.obj ⟨V, x⟩ ⊗ (Cmp q (r * s)).obj)).deg =
      ((F q).equiv.functor.obj (Cmp r s).obj ⊗
        ((Cmp q (r * s)).obj ⊗ (F (q * (r * s))).equiv.functor.obj ⟨V, x⟩)).deg :=
    congrArg (((F q).equiv.functor.obj (Cmp r s).obj).deg * ·)
      (Subtype.ext (conj_sec_mul_factorSet sec q (r * s) x.1))
  have hL5 : ((F q).equiv.functor.obj (Cmp r s).obj ⊗
        ((Cmp q (r * s)).obj ⊗ (F (q * (r * s))).equiv.functor.obj ⟨V, x⟩)).deg =
      (((F q).equiv.functor.obj (Cmp r s).obj ⊗ (Cmp q (r * s)).obj) ⊗
        (F (q * (r * s))).equiv.functor.obj ⟨V, x⟩).deg := (mul_assoc _ _ _).symm
  have hL6 : (((F q).equiv.functor.obj (Cmp r s).obj ⊗ (Cmp q (r * s)).obj) ⊗
        (F (q * (r * s))).equiv.functor.obj ⟨V, x⟩).deg =
      (((F q).equiv.functor.obj (Cmp r s).obj ⊗ (Cmp q (r * s)).obj) ⊗
        (F ((q * r) * s)).equiv.functor.obj ⟨V, x⟩).deg :=
    congrArg (((F q).equiv.functor.obj (Cmp r s).obj ⊗ (Cmp q (r * s)).obj).deg * ·)
      (Subtype.ext (congrArg (fun g ↦ conj g x.1) (congrArg sec (mul_assoc q r s).symm)))
  have hΩdeg : ((F q).equiv.functor.obj (Cmp r s).obj ⊗ (Cmp q (r * s)).obj).deg =
      (U q r ⊗ U (q * r) s).deg := Subtype.ext (factorSet_cocycle sec q r s)
  have hR1 : (((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩) ⊗
        ((F q).equiv.functor.obj (U r s) ⊗ U q (r * s))).deg =
      (((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩) ⊗
        ((Cmp q r).obj ⊗ (Cmp (q * r) s).obj)).deg :=
    congrArg (_ * ·) (Subtype.ext (factorSet_cocycle sec q r s))
  have hR2 : (((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩) ⊗
        ((Cmp q r).obj ⊗ (Cmp (q * r) s).obj)).deg =
      ((((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩) ⊗ (Cmp q r).obj) ⊗
        (Cmp (q * r) s).obj).deg := (mul_assoc _ _ _).symm
  have hR3deg : ((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩ ⊗ (Cmp q r).obj).deg =
      ((Cmp q r).obj ⊗ ((F (q * r)).comp (F s)).equiv.functor.obj ⟨V, x⟩).deg :=
    Subtype.ext (conj_sec_mul_factorSet sec q r (conj (sec s) x.1))
  have hR3 : ((((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩) ⊗ (Cmp q r).obj) ⊗
        (Cmp (q * r) s).obj).deg =
      (((Cmp q r).obj ⊗ ((F (q * r)).comp (F s)).equiv.functor.obj ⟨V, x⟩) ⊗
        (Cmp (q * r) s).obj).deg :=
    congrArg (· * (Cmp (q * r) s).obj.deg) hR3deg
  have hR4 : (((Cmp q r).obj ⊗ ((F (q * r)).comp (F s)).equiv.functor.obj ⟨V, x⟩) ⊗
        (Cmp (q * r) s).obj).deg =
      ((Cmp q r).obj ⊗ (((F (q * r)).comp (F s)).equiv.functor.obj ⟨V, x⟩ ⊗
        (Cmp (q * r) s).obj)).deg := mul_assoc _ _ _
  have hR5 : ((Cmp q r).obj ⊗ (((F (q * r)).comp (F s)).equiv.functor.obj ⟨V, x⟩ ⊗
        (Cmp (q * r) s).obj)).deg =
      ((Cmp q r).obj ⊗ ((Cmp (q * r) s).obj ⊗
        (F ((q * r) * s)).equiv.functor.obj ⟨V, x⟩)).deg :=
    congrArg ((Cmp q r).obj.deg * ·) (Subtype.ext (conj_sec_mul_factorSet sec (q * r) s x.1))
  have hL :
      (((LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerLeft (F q) (Cmp r s))
          (Cmp q (r * s))).reassocSource.castTarget
          (congrArg F (mul_assoc q r s).symm)).iso.hom.app ⟨V, x⟩ ≫
        (Ω.hom ▷ (F ((q * r) * s)).equiv.functor.obj ⟨V, x⟩)).toFun h =
      (α_ (((F q).comp ((F r).comp (F s))).equiv.functor.obj ⟨V, x⟩)
            ((F q).equiv.functor.obj (Cmp r s).obj) (Cmp q (r * s)).obj).inv.toFun hL1 ≫
          ((((Functor.LaxMonoidal.μ (F q).equiv.functor
                  (((F r).comp (F s)).equiv.functor.obj ⟨V, x⟩) (Cmp r s).obj).toFun hL2a ≫
                ((F q).equiv.functor.map ((Cmp r s).iso.hom.app ⟨V, x⟩)).toFun hL2b ≫
                (Functor.OplaxMonoidal.δ (F q).equiv.functor
                  (Cmp r s).obj ((F (r * s)).equiv.functor.obj ⟨V, x⟩)).toFun hL2c) ▷
              (A.act _).obj (Cmp q (r * s)).obj.obj ≫
            _ ◁ eqToHom (congrArg (fun t ↦ (A.act t.1).obj (Cmp q (r * s)).obj.obj)
              (hL2a.trans (hL2b.trans hL2c)))) ≫
          (α_ ((F q).equiv.functor.obj (Cmp r s).obj)
            (((F q).comp (F (r * s))).equiv.functor.obj ⟨V, x⟩) (Cmp q (r * s)).obj).hom.toFun hL3 ≫
          ((F q).equiv.functor.obj (Cmp r s).obj).obj ◁
            (A.act ((F q).equiv.functor.obj (Cmp r s).obj).deg.1).map
              (((Cmp q (r * s)).iso.hom.app ⟨V, x⟩).toFun
                (Subtype.ext (conj_sec_mul_factorSet sec q (r * s) x.1))) ≫
          (α_ ((F q).equiv.functor.obj (Cmp r s).obj) (Cmp q (r * s)).obj
            ((F (q * (r * s))).equiv.functor.obj ⟨V, x⟩)).inv.toFun hL5 ≫
          (((F q).equiv.functor.obj (Cmp r s).obj ⊗ (Cmp q (r * s)).obj).obj ◁
            (A.act ((F q).equiv.functor.obj (Cmp r s).obj ⊗ (Cmp q (r * s)).obj).deg.1).map
              ((eqToHom (congrArg (fun E : LinearMonoidalAutoequiv k CrossedCat ↦
                E.equiv.functor.obj ⟨V, x⟩) (congrArg F (mul_assoc q r s).symm))).toFun
                (Subtype.ext (congrArg (fun g ↦ conj g x.1)
                  (congrArg sec (mul_assoc q r s).symm))))) ≫
          (Ω.hom.toFun hΩdeg ▷
              (A.act _).obj ((F ((q * r) * s)).equiv.functor.obj ⟨V, x⟩).obj ≫
            _ ◁ eqToHom (congrArg (fun t : ρ.ker ↦
              (A.act t.1).obj ((F ((q * r) * s)).equiv.functor.obj ⟨V, x⟩).obj) hΩdeg))) := by
    refine (congrArg (fun m ↦ m.toFun h) hLHS_eq).trans ?_
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL1 h).trans (congrArg₂ (· ≫ ·) rfl ?_)
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL2 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (HomogeneousCrossedProduct.whiskerRight_toFun _ _ hL2).trans ?_
      refine congrArg (· ≫ _) (congrArg (· ▷ _) ?_)
      refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL2a _).trans (congrArg₂ (· ≫ ·) rfl ?_)
      exact HomogeneousCrossedProduct.comp_toFun_eq _ _ hL2b _
    · refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL3 _).trans (congrArg₂ (· ≫ ·) rfl ?_)
      refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL4 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
      · exact HomogeneousCrossedProduct.whiskerLeft_toFun _ _ hL4
      · refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL5 _).trans (congrArg₂ (· ≫ ·) rfl ?_)
        refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL6 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
        · exact HomogeneousCrossedProduct.whiskerLeft_toFun _ _ hL6
        · exact HomogeneousCrossedProduct.whiskerRight_toFun _ _ _
  have hR :
      (((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩ ◁ Ω.hom) ≫
        (LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerRight (Cmp q r) (F s))
          (Cmp (q * r) s)).iso.hom.app ⟨V, x⟩).toFun h =
      (((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩).obj ◁
          (A.act ((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩).deg.1).map
            (Ω.hom.toFun (Subtype.ext (factorSet_cocycle sec q r s)))) ≫
        (α_ ((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩)
          (Cmp q r).obj (Cmp (q * r) s).obj).inv.toFun hR2 ≫
        ((((Cmp q r).iso.hom.app ((F s).equiv.functor.obj ⟨V, x⟩)).toFun hR3deg ▷
            (A.act _).obj (Cmp (q * r) s).obj.obj ≫
          _ ◁ eqToHom (congrArg (fun t : ρ.ker ↦ (A.act t.1).obj (Cmp (q * r) s).obj.obj)
            hR3deg)) ≫
        (α_ (Cmp q r).obj (((F (q * r)).comp (F s)).equiv.functor.obj ⟨V, x⟩)
          (Cmp (q * r) s).obj).hom.toFun hR4 ≫
        ((Cmp q r).obj.obj ◁
          (A.act (Cmp q r).obj.deg.1).map
            (((Cmp (q * r) s).iso.hom.app ⟨V, x⟩).toFun
              (Subtype.ext (conj_sec_mul_factorSet sec (q * r) s x.1)))) ≫
        (α_ (Cmp q r).obj (Cmp (q * r) s).obj
          ((F ((q * r) * s)).equiv.functor.obj ⟨V, x⟩)).inv.toFun (mul_assoc _ _ _).symm) := by
    refine (congrArg (fun m ↦ m.toFun h) hRHS_eq).trans ?_
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR1 h).trans (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact HomogeneousCrossedProduct.whiskerLeft_toFun _ _ hR1
    · refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR2 _).trans (congrArg₂ (· ≫ ·) rfl ?_)
      refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR3 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
      · exact HomogeneousCrossedProduct.whiskerRight_toFun _ _ hR3
      · refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR4 _).trans (congrArg₂ (· ≫ ·) rfl ?_)
        refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR5 _).trans (congrArg₂ (· ≫ ·) ?_ rfl)
        exact HomogeneousCrossedProduct.whiskerLeft_toFun _ _ hR5
  refine hL.trans (Eq.trans ?_ hR.symm)
  have hLF :
      (α_ (((F q).comp ((F r).comp (F s))).equiv.functor.obj ⟨V, x⟩)
            ((F q).equiv.functor.obj (Cmp r s).obj) (Cmp q (r * s)).obj).inv.toFun hL1 ≫
          ((((Functor.LaxMonoidal.μ (F q).equiv.functor
                  (((F r).comp (F s)).equiv.functor.obj ⟨V, x⟩) (Cmp r s).obj).toFun hL2a ≫
                ((F q).equiv.functor.map ((Cmp r s).iso.hom.app ⟨V, x⟩)).toFun hL2b ≫
                (Functor.OplaxMonoidal.δ (F q).equiv.functor
                  (Cmp r s).obj ((F (r * s)).equiv.functor.obj ⟨V, x⟩)).toFun hL2c) ▷
              (A.act _).obj (Cmp q (r * s)).obj.obj ≫
            _ ◁ eqToHom (congrArg (fun t ↦ (A.act t.1).obj (Cmp q (r * s)).obj.obj)
              (hL2a.trans (hL2b.trans hL2c)))) ≫
          (α_ ((F q).equiv.functor.obj (Cmp r s).obj)
            (((F q).comp (F (r * s))).equiv.functor.obj ⟨V, x⟩) (Cmp q (r * s)).obj).hom.toFun hL3 ≫
          ((F q).equiv.functor.obj (Cmp r s).obj).obj ◁
            (A.act ((F q).equiv.functor.obj (Cmp r s).obj).deg.1).map
              (((Cmp q (r * s)).iso.hom.app ⟨V, x⟩).toFun
                (Subtype.ext (conj_sec_mul_factorSet sec q (r * s) x.1))) ≫
          (α_ ((F q).equiv.functor.obj (Cmp r s).obj) (Cmp q (r * s)).obj
            ((F (q * (r * s))).equiv.functor.obj ⟨V, x⟩)).inv.toFun hL5 ≫
          (((F q).equiv.functor.obj (Cmp r s).obj ⊗ (Cmp q (r * s)).obj).obj ◁
            (A.act ((F q).equiv.functor.obj (Cmp r s).obj ⊗ (Cmp q (r * s)).obj).deg.1).map
              ((eqToHom (congrArg (fun E : LinearMonoidalAutoequiv k CrossedCat ↦
                E.equiv.functor.obj ⟨V, x⟩) (congrArg F (mul_assoc q r s).symm))).toFun
                (Subtype.ext (congrArg (fun g ↦ conj g x.1)
                  (congrArg sec (mul_assoc q r s).symm))))) ≫
          (Ω.hom.toFun hΩdeg ▷
              (A.act _).obj ((F ((q * r) * s)).equiv.functor.obj ⟨V, x⟩).obj ≫
            _ ◁ eqToHom (congrArg (fun t : ρ.ker ↦
              (A.act t.1).obj ((F ((q * r) * s)).equiv.functor.obj ⟨V, x⟩).obj) hΩdeg))) =
      ((ω (conj (sec q) (conj (sec r) (conj (sec s) x.1)))
          (conj (sec q) (sectionFactorSet sec r s)) (sectionFactorSet sec q (r * s)) : k) •
          assocInvC A (conj (sec q) (conj (sec r) (conj (sec s) x.1)))
            (conj (sec q) (sectionFactorSet sec r s))
            ((A.act (sec q)).obj ((A.act (sec r)).obj ((A.act (sec s)).obj V)))
            ((A.act (sec q)).obj (𝟙_ C)) (𝟙_ C)) ≫
        (((((psiScalar (⇑ω) sec q (conj (sec r) (conj (sec s) x.1))
              (sectionFactorSet sec r s) : kˣ) : k) •
              muC A (sec q) (conj (sec r) (conj (sec s) x.1))
                ((A.act (sec r)).obj ((A.act (sec s)).obj V)) (𝟙_ C)) ≫
            (A.act (sec q)).map
              (((chiScalar (⇑ω) sec r s x.1 : kˣ) : k) •
                chiC A sec r s (conj (sec r) (conj (sec s) x.1)) V) ≫
            ((((psiScalar (⇑ω) sec q (sectionFactorSet sec r s)
                (conj (sec (r * s)) x.1))⁻¹ : kˣ) : k) •
              deltaC A (sec q) (sectionFactorSet sec r s) (𝟙_ C) ((A.act (sec (r * s))).obj V))) ▷
            (A.act (conj (sec q) (conj (sec r) (conj (sec s) x.1)) *
              conj (sec q) (sectionFactorSet sec r s))).obj (𝟙_ C) ≫
          ((A.act (sec q)).obj (𝟙_ C) ⊗
              (A.act (conj (sec q) (sectionFactorSet sec r s))).obj
                ((A.act (sec q)).obj ((A.act (sec (r * s))).obj V))) ◁
            eqToHom (congrArg (fun t ↦ (A.act t).obj (𝟙_ C))
              (by rw [← conj_mul_ker, conj_sec_mul_factorSet, conj_mul_ker]))) ≫
        ((((ω (conj (sec q) (sectionFactorSet sec r s)) (conj (sec q) (conj (sec (r * s)) x.1))
            (sectionFactorSet sec q (r * s)))⁻¹ : kˣ) : k) •
          assocHomC A (conj (sec q) (sectionFactorSet sec r s))
            (conj (sec q) (conj (sec (r * s)) x.1))
            ((A.act (sec q)).obj (𝟙_ C)) ((A.act (sec q)).obj ((A.act (sec (r * s))).obj V))
            (𝟙_ C)) ≫
        ((A.act (sec q)).obj (𝟙_ C) ◁ (A.act (conj (sec q) (sectionFactorSet sec r s))).map
          (((chiScalar (⇑ω) sec q (r * s) x.1 : kˣ) : k) •
            chiC A sec q (r * s) (conj (sec q) (conj (sec (r * s)) x.1)) V)) ≫
        ((ω (conj (sec q) (sectionFactorSet sec r s)) (sectionFactorSet sec q (r * s))
          (conj (sec (q * (r * s))) x.1) : k) •
          assocInvC A (conj (sec q) (sectionFactorSet sec r s)) (sectionFactorSet sec q (r * s))
            ((A.act (sec q)).obj (𝟙_ C)) (𝟙_ C) ((A.act (sec (q * (r * s)))).obj V)) ≫
        (((A.act (sec q)).obj (𝟙_ C) ⊗
            (A.act (conj (sec q) (sectionFactorSet sec r s))).obj (𝟙_ C)) ◁
          (A.act (conj (sec q) (sectionFactorSet sec r s) * sectionFactorSet sec q (r * s))).map
            (eqToHom (congrArg (fun t ↦ (A.act t).obj V) (congrArg sec (mul_assoc q r s).symm)))) ≫
        ((((omegaScalar (⇑ω) sec q r s : kˣ) : k) • omegaC A sec q r s) ▷
            (A.act (conj (sec q) (sectionFactorSet sec r s) * sectionFactorSet sec q (r * s))).obj
              ((A.act (sec ((q * r) * s))).obj V) ≫
          (𝟙_ C ⊗ (A.act (sectionFactorSet sec q r)).obj (𝟙_ C)) ◁
            eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act (sec ((q * r) * s))).obj V))
              (factorSet_cocycle sec q r s))) := by
    refine congrArg₂ (· ≫ ·) (crossed_associator_inv_toFun A π ρ ω hω _ _ _ hL1) <|
      congrArg₂ (· ≫ ·) (congrArg (· ≫ _) (congrArg (· ▷ _) <|
        congrArg₂ (· ≫ ·) (anomalousAutoequiv_μ_toFun A π ρ ω hω sec q _ _ hL2a) <|
          congrArg₂ (· ≫ ·)
            ((anomalousAutoequiv_map_toFun A π ρ ω hω sec q
                ((Cmp r s).iso.hom.app ⟨V, x⟩)
                (Subtype.ext (conj_sec_mul_factorSet sec r s x.1)) hL2b).trans
              (congrArg ((A.act (sec q)).map)
                (anomalousComp_iso_hom_toFun A π ρ ω hω sec hsec r s ⟨V, x⟩
                  (Subtype.ext (conj_sec_mul_factorSet sec r s x.1)))))
            (anomalousAutoequiv_δ_toFun A π ρ ω hω sec q _ _ hL2c))) <|
      congrArg₂ (· ≫ ·) (crossed_associator_hom_toFun A π ρ ω hω _ _ _ hL3) <|
      congrArg₂ (· ≫ ·) (congrArg (_ ◁ (A.act _).map ·)
        (anomalousComp_iso_hom_toFun A π ρ ω hω sec hsec q (r * s) ⟨V, x⟩ _)) <|
      congrArg₂ (· ≫ ·) (crossed_associator_inv_toFun A π ρ ω hω _ _ _ hL5) <|
      congrArg₂ (· ≫ ·) (congrArg (_ ◁ (A.act _).map ·)
        (eqToHom_act_obj_toFun A π ρ ω hω sec (mul_assoc q r s).symm ⟨V, x⟩ _)) <|
      congrArg (· ≫ _) (congrArg (· ▷ _) (anomalousAssocIso_hom_toFun A π ρ ω hω sec hsec q r s _))
  have hRF :
      (((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩).obj ◁
          (A.act ((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩).deg.1).map
            (Ω.hom.toFun (Subtype.ext (factorSet_cocycle sec q r s)))) ≫
        (α_ ((((F q).comp (F r)).comp (F s)).equiv.functor.obj ⟨V, x⟩)
          (Cmp q r).obj (Cmp (q * r) s).obj).inv.toFun hR2 ≫
        ((((Cmp q r).iso.hom.app ((F s).equiv.functor.obj ⟨V, x⟩)).toFun hR3deg ▷
            (A.act _).obj (Cmp (q * r) s).obj.obj ≫
          _ ◁ eqToHom (congrArg (fun t : ρ.ker ↦ (A.act t.1).obj (Cmp (q * r) s).obj.obj)
            hR3deg)) ≫
        (α_ (Cmp q r).obj (((F (q * r)).comp (F s)).equiv.functor.obj ⟨V, x⟩)
          (Cmp (q * r) s).obj).hom.toFun hR4 ≫
        ((Cmp q r).obj.obj ◁
          (A.act (Cmp q r).obj.deg.1).map
            (((Cmp (q * r) s).iso.hom.app ⟨V, x⟩).toFun
              (Subtype.ext (conj_sec_mul_factorSet sec (q * r) s x.1)))) ≫
        (α_ (Cmp q r).obj (Cmp (q * r) s).obj
          ((F ((q * r) * s)).equiv.functor.obj ⟨V, x⟩)).inv.toFun (mul_assoc _ _ _).symm) =
      ((A.act (sec q)).obj ((A.act (sec r)).obj ((A.act (sec s)).obj V)) ◁
          (A.act (conj (sec q) (conj (sec r) (conj (sec s) x.1)))).map
            (((omegaScalar (⇑ω) sec q r s : kˣ) : k) • omegaC A sec q r s)) ≫
        ((ω (conj (sec q) (conj (sec r) (conj (sec s) x.1)))
          (sectionFactorSet sec q r) (sectionFactorSet sec (q * r) s) : k) •
          assocInvC A (conj (sec q) (conj (sec r) (conj (sec s) x.1))) (sectionFactorSet sec q r)
            ((A.act (sec q)).obj ((A.act (sec r)).obj ((A.act (sec s)).obj V))) (𝟙_ C) (𝟙_ C)) ≫
        ((((chiScalar (⇑ω) sec q r (conj (sec s) x.1) : kˣ) : k) •
            chiC A sec q r (conj (sec q) (conj (sec r) (conj (sec s) x.1)))
              ((A.act (sec s)).obj V)) ▷
            (A.act (conj (sec q) (conj (sec r) (conj (sec s) x.1)) *
              sectionFactorSet sec q r)).obj (𝟙_ C) ≫
          (𝟙_ C ⊗ (A.act (sectionFactorSet sec q r)).obj
              ((A.act (sec (q * r))).obj ((A.act (sec s)).obj V))) ◁
            eqToHom (congrArg (fun t ↦ (A.act t).obj (𝟙_ C))
              (conj_sec_mul_factorSet sec q r (conj (sec s) x.1)))) ≫
        ((((ω (sectionFactorSet sec q r) (conj (sec (q * r)) (conj (sec s) x.1))
          (sectionFactorSet sec (q * r) s))⁻¹ : kˣ) : k) •
          assocHomC A (sectionFactorSet sec q r) (conj (sec (q * r)) (conj (sec s) x.1))
            (𝟙_ C) ((A.act (sec (q * r))).obj ((A.act (sec s)).obj V)) (𝟙_ C)) ≫
        (𝟙_ C ◁ (A.act (sectionFactorSet sec q r)).map
          (((chiScalar (⇑ω) sec (q * r) s x.1 : kˣ) : k) •
            chiC A sec (q * r) s (conj (sec (q * r)) (conj (sec s) x.1)) V)) ≫
        ((ω (sectionFactorSet sec q r) (sectionFactorSet sec (q * r) s)
          (conj (sec ((q * r) * s)) x.1) : k) •
          assocInvC A (sectionFactorSet sec q r) (sectionFactorSet sec (q * r) s)
            (𝟙_ C) (𝟙_ C) ((A.act (sec ((q * r) * s))).obj V)) := by
    refine congrArg₂ (· ≫ ·) (congrArg (_ ◁ (A.act _).map ·)
        (anomalousAssocIso_hom_toFun A π ρ ω hω sec hsec q r s _)) <|
      congrArg₂ (· ≫ ·) (crossed_associator_inv_toFun A π ρ ω hω _ _ _ hR2) <|
      congrArg₂ (· ≫ ·) (congrArg (· ≫ _) (congrArg (· ▷ _)
        (anomalousComp_iso_hom_toFun A π ρ ω hω sec hsec q r
          ((F s).equiv.functor.obj ⟨V, x⟩) _))) <|
      congrArg₂ (· ≫ ·) (crossed_associator_hom_toFun A π ρ ω hω _ _ _ hR4) <|
      congrArg₂ (· ≫ ·) (congrArg (_ ◁ (A.act _).map ·)
        (anomalousComp_iso_hom_toFun A π ρ ω hω sec hsec (q * r) s ⟨V, x⟩ _)) <|
      crossed_associator_inv_toFun A π ρ ω hω _ _ _ _
  exact hLF.trans ((lemma37_comm_c A π ρ ω hω sec q r s x V).trans hRF.symm)

private def anomalousAssocAux (hsec : ∀ q : Q, ρ (sec q) = q) (q r s : Q) :
    InvertibleModification
      ((LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerLeft (anomalousAutoequiv A π ρ ω hω sec q)
            (anomalousComp A π ρ ω hω sec hsec r s))
          (anomalousComp A π ρ ω hω sec hsec q (r * s))).reassocSource.castTarget
          (congrArg (anomalousAutoequiv A π ρ ω hω sec) (mul_assoc q r s).symm))
      (LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerRight
          (anomalousComp A π ρ ω hω sec hsec q r)
          (anomalousAutoequiv A π ρ ω hω sec s))
        (anomalousComp A π ρ ω hω sec hsec (q * r) s)) where
  hom := anomalousAssocIso A π ρ ω hω sec hsec q r s
  comm := anomalousAssoc_comm A π ρ ω hω sec hsec q r s

/-- The invertible associator modification 3-cell `Ω_{q, r, s}` (Definition 3.6 & Lemma 3.7). -/
@[expose]
def anomalousAssoc (hsec : ∀ q : Q, ρ (sec q) = q) (q r s : Q) :
    InvertibleModification
      ((LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerLeft (anomalousAutoequiv A π ρ ω hω sec q)
            (anomalousComp A π ρ ω hω sec hsec r s))
          (anomalousComp A π ρ ω hω sec hsec q (r * s))).reassocSource.castTarget
          (congrArg (anomalousAutoequiv A π ρ ω hω sec) (mul_assoc q r s).symm))
      (LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerRight
          (anomalousComp A π ρ ω hω sec hsec q r)
          (anomalousAutoequiv A π ρ ω hω sec s))
        (anomalousComp A π ρ ω hω sec hsec (q * r) s)) where
  hom := anomalousAssocIso A π ρ ω hω sec hsec q r s
  comm := by exact (anomalousAssocAux A π ρ ω hω sec hsec q r s).comm

/-- Underlying isomorphism of `anomalousAssoc` is `anomalousAssocIso`. -/
@[simp]
theorem anomalousAssoc_hom (hsec : ∀ q : Q, ρ (sec q) = q) (q r s : Q) :
    (anomalousAssoc A π ρ ω hω sec hsec q r s).hom =
      anomalousAssocIso A π ρ ω hω sec hsec q r s := rfl

private lemma anomalousPentagonatorAux (hsec : ∀ q : Q, ρ (sec q) = q) (q r s t : Q) :
    let F := anomalousAutoequiv A π ρ ω hω sec
    let Cmp := anomalousComp A π ρ ω hω sec hsec
    let U := anomalousUnitObj A π ρ ω hω sec hsec
    let Ω := anomalousAssocIso A π ρ ω hω sec hsec
    ((Functor.LaxMonoidal.μ (F q).equiv.functor
          ((F r).equiv.functor.obj (U s t)) (U r (s * t)) ≫
        (F q).equiv.functor.map (Ω r s t).hom ≫
        Functor.OplaxMonoidal.δ (F q).equiv.functor
          (U r s) (U (r * s) t)) ▷ U q (r * (s * t))) ≫
      (((F q).equiv.functor.obj (U r s) ⊗ (F q).equiv.functor.obj (U (r * s) t)) ◁
        eqToHom (congrArg (fun x ↦ U q x) (mul_assoc r s t).symm)) ≫
      (α_ ((F q).equiv.functor.obj (U r s)) ((F q).equiv.functor.obj (U (r * s) t))
          (U q ((r * s) * t))).hom ≫
      ((F q).equiv.functor.obj (U r s) ◁ (Ω q (r * s) t).hom) ≫
      (α_ ((F q).equiv.functor.obj (U r s)) (U q (r * s)) (U (q * (r * s)) t)).inv ≫
      ((Ω q r s).hom ▷ U (q * (r * s)) t) ≫
      ((U q r ⊗ U (q * r) s) ◁
        eqToHom (congrArg (fun x ↦ U x t) (mul_assoc q r s).symm)) =
    (π.π q r s t : k) •
      ((α_ ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)))
            ((F q).equiv.functor.obj (U r (s * t))) (U q (r * (s * t)))).hom ≫
        ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)) ◁ (Ω q r (s * t)).hom) ≫
        (α_ ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)))
            (U q r) (U (q * r) (s * t))).inv ≫
        ((Cmp q r).iso.hom.app (U s t) ▷ U (q * r) (s * t)) ≫
        (α_ (U q r) ((F (q * r)).equiv.functor.obj (U s t)) (U (q * r) (s * t))).hom ≫
        (U q r ◁ (Ω (q * r) s t).hom) ≫
        (α_ (U q r) (U (q * r) s) (U ((q * r) * s) t)).inv) := by
  intro F Cmp U Ω
  refine HomogeneousCrossedProduct.hom_ext fun h ↦ ?_
  have hL1a : ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)) ⊗
        (F q).equiv.functor.obj (U r (s * t))).deg =
      ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t) ⊗ U r (s * t))).deg :=
    (conj_sub_mul ρ (sec q) _ _).symm
  have hL1b : ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t) ⊗ U r (s * t))).deg =
      ((F q).equiv.functor.obj (U r s ⊗ U (r * s) t)).deg :=
    congrArg (fun d : ρ.ker ↦ (⟨conj (sec q) d.1, conj_mem_ker ρ (sec q) d.2⟩ : ρ.ker))
      (Subtype.ext (factorSet_cocycle sec r s t))
  have hL1c : ((F q).equiv.functor.obj (U r s ⊗ U (r * s) t)).deg =
      ((F q).equiv.functor.obj (U r s) ⊗ (F q).equiv.functor.obj (U (r * s) t)).deg :=
    conj_sub_mul ρ (sec q) _ _
  have hL1 : (((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)) ⊗
        (F q).equiv.functor.obj (U r (s * t))) ⊗ U q (r * (s * t))).deg =
      (((F q).equiv.functor.obj (U r s) ⊗ (F q).equiv.functor.obj (U (r * s) t)) ⊗
        U q (r * (s * t))).deg :=
    congrArg (· * (U q (r * (s * t))).deg) (hL1a.trans (hL1b.trans hL1c))
  have hL2 : (((F q).equiv.functor.obj (U r s) ⊗ (F q).equiv.functor.obj (U (r * s) t)) ⊗
        U q (r * (s * t))).deg =
      (((F q).equiv.functor.obj (U r s) ⊗ (F q).equiv.functor.obj (U (r * s) t)) ⊗
        U q ((r * s) * t)).deg :=
    congrArg (_ * ·) (congrArg (fun x ↦ (U q x).deg) (mul_assoc r s t).symm)
  have hL3 : (((F q).equiv.functor.obj (U r s) ⊗ (F q).equiv.functor.obj (U (r * s) t)) ⊗
        U q ((r * s) * t)).deg =
      ((F q).equiv.functor.obj (U r s) ⊗ ((F q).equiv.functor.obj (U (r * s) t) ⊗
        U q ((r * s) * t))).deg := mul_assoc _ _ _
  have hL4 : ((F q).equiv.functor.obj (U r s) ⊗ ((F q).equiv.functor.obj (U (r * s) t) ⊗
        U q ((r * s) * t))).deg =
      ((F q).equiv.functor.obj (U r s) ⊗ (U q (r * s) ⊗ U (q * (r * s)) t)).deg :=
    congrArg (_ * ·) (Subtype.ext (factorSet_cocycle sec q (r * s) t))
  have hL5 : ((F q).equiv.functor.obj (U r s) ⊗ (U q (r * s) ⊗ U (q * (r * s)) t)).deg =
      (((F q).equiv.functor.obj (U r s) ⊗ U q (r * s)) ⊗ U (q * (r * s)) t).deg :=
    (mul_assoc _ _ _).symm
  have hL6deg : ((F q).equiv.functor.obj (U r s) ⊗ U q (r * s)).deg =
      (U q r ⊗ U (q * r) s).deg := Subtype.ext (factorSet_cocycle sec q r s)
  have hL6 : (((F q).equiv.functor.obj (U r s) ⊗ U q (r * s)) ⊗ U (q * (r * s)) t).deg =
      ((U q r ⊗ U (q * r) s) ⊗ U (q * (r * s)) t).deg :=
    congrArg (· * (U (q * (r * s)) t).deg) hL6deg
  have hR1 : (((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)) ⊗
        (F q).equiv.functor.obj (U r (s * t))) ⊗ U q (r * (s * t))).deg =
      ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)) ⊗
        ((F q).equiv.functor.obj (U r (s * t)) ⊗ U q (r * (s * t)))).deg := mul_assoc _ _ _
  have hR2 : ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)) ⊗
        ((F q).equiv.functor.obj (U r (s * t)) ⊗ U q (r * (s * t)))).deg =
      ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)) ⊗
        (U q r ⊗ U (q * r) (s * t))).deg :=
    congrArg (_ * ·) (Subtype.ext (factorSet_cocycle sec q r (s * t)))
  have hR3 : ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)) ⊗
        (U q r ⊗ U (q * r) (s * t))).deg =
      (((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)) ⊗ U q r) ⊗
        U (q * r) (s * t)).deg := (mul_assoc _ _ _).symm
  have hR4deg : ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)) ⊗ U q r).deg =
      (U q r ⊗ (F (q * r)).equiv.functor.obj (U s t)).deg :=
    Subtype.ext (conj_sec_mul_factorSet sec q r (sectionFactorSet sec s t))
  have hR4 : (((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)) ⊗ U q r) ⊗
        U (q * r) (s * t)).deg =
      ((U q r ⊗ (F (q * r)).equiv.functor.obj (U s t)) ⊗ U (q * r) (s * t)).deg :=
    congrArg (· * (U (q * r) (s * t)).deg) hR4deg
  have hR5 : ((U q r ⊗ (F (q * r)).equiv.functor.obj (U s t)) ⊗ U (q * r) (s * t)).deg =
      (U q r ⊗ ((F (q * r)).equiv.functor.obj (U s t) ⊗ U (q * r) (s * t))).deg :=
    mul_assoc _ _ _
  have hR6 : (U q r ⊗ ((F (q * r)).equiv.functor.obj (U s t) ⊗ U (q * r) (s * t))).deg =
      (U q r ⊗ (U (q * r) s ⊗ U ((q * r) * s) t)).deg :=
    congrArg (_ * ·) (Subtype.ext (factorSet_cocycle sec (q * r) s t))
  have hL :
      (((Functor.LaxMonoidal.μ (F q).equiv.functor
            ((F r).equiv.functor.obj (U s t)) (U r (s * t)) ≫
          (F q).equiv.functor.map (Ω r s t).hom ≫
          Functor.OplaxMonoidal.δ (F q).equiv.functor (U r s) (U (r * s) t)) ▷
            U q (r * (s * t))) ≫
        (((F q).equiv.functor.obj (U r s) ⊗ (F q).equiv.functor.obj (U (r * s) t)) ◁
          eqToHom (congrArg (fun x ↦ U q x) (mul_assoc r s t).symm)) ≫
        (α_ ((F q).equiv.functor.obj (U r s)) ((F q).equiv.functor.obj (U (r * s) t))
            (U q ((r * s) * t))).hom ≫
        ((F q).equiv.functor.obj (U r s) ◁ (Ω q (r * s) t).hom) ≫
        (α_ ((F q).equiv.functor.obj (U r s)) (U q (r * s)) (U (q * (r * s)) t)).inv ≫
        ((Ω q r s).hom ▷ U (q * (r * s)) t) ≫
        ((U q r ⊗ U (q * r) s) ◁
          eqToHom (congrArg (fun x ↦ U x t) (mul_assoc q r s).symm))).toFun h =
      ((((Functor.LaxMonoidal.μ (F q).equiv.functor
              ((F r).equiv.functor.obj (U s t)) (U r (s * t))).toFun hL1a ≫
            ((F q).equiv.functor.map (Ω r s t).hom).toFun hL1b ≫
            (Functor.OplaxMonoidal.δ (F q).equiv.functor (U r s) (U (r * s) t)).toFun hL1c) ▷
          (A.act _).obj (U q (r * (s * t))).obj ≫
        _ ◁ eqToHom (congrArg (fun d ↦ (A.act d.1).obj (U q (r * (s * t))).obj)
          (hL1a.trans (hL1b.trans hL1c)))) ≫
        (((F q).equiv.functor.obj (U r s) ⊗ (F q).equiv.functor.obj (U (r * s) t)).obj ◁
          (A.act _).map ((eqToHom (congrArg (fun x ↦ U q x) (mul_assoc r s t).symm)).toFun
            (congrArg (fun x ↦ (U q x).deg) (mul_assoc r s t).symm))) ≫
        (α_ ((F q).equiv.functor.obj (U r s)) ((F q).equiv.functor.obj (U (r * s) t))
          (U q ((r * s) * t))).hom.toFun hL3 ≫
        (((F q).equiv.functor.obj (U r s)).obj ◁
          (A.act _).map ((Ω q (r * s) t).hom.toFun
            (Subtype.ext (factorSet_cocycle sec q (r * s) t)))) ≫
        (α_ ((F q).equiv.functor.obj (U r s)) (U q (r * s)) (U (q * (r * s)) t)).inv.toFun hL5 ≫
        (((Ω q r s).hom.toFun hL6deg ▷ (A.act _).obj (U (q * (r * s)) t).obj ≫
          _ ◁ eqToHom (congrArg (fun d : ρ.ker ↦ (A.act d.1).obj (U (q * (r * s)) t).obj)
            hL6deg))) ≫
        ((U q r ⊗ U (q * r) s).obj ◁
          (A.act _).map ((eqToHom (congrArg (fun x ↦ U x t) (mul_assoc q r s).symm)).toFun
            (congrArg (fun x ↦ (U x t).deg) (mul_assoc q r s).symm)))) := by
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL1 h).trans (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (HomogeneousCrossedProduct.whiskerRight_toFun _ _ hL1).trans ?_
      refine congrArg (· ≫ _) (congrArg (· ▷ _) ?_)
      refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL1a _).trans (congrArg₂ (· ≫ ·) rfl ?_)
      exact HomogeneousCrossedProduct.comp_toFun_eq _ _ hL1b _
    · refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL2 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
      · exact HomogeneousCrossedProduct.whiskerLeft_toFun _ _ hL2
      · refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL3 _).trans (congrArg₂ (· ≫ ·) rfl ?_)
        refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL4 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
        · exact HomogeneousCrossedProduct.whiskerLeft_toFun _ _ hL4
        · refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL5 _).trans
            (congrArg₂ (· ≫ ·) rfl ?_)
          refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL6 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
          · exact HomogeneousCrossedProduct.whiskerRight_toFun _ _ hL6
          · exact HomogeneousCrossedProduct.whiskerLeft_toFun _ _ _
  have hR :
      ((π.π q r s t : k) •
        ((α_ ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)))
              ((F q).equiv.functor.obj (U r (s * t))) (U q (r * (s * t)))).hom ≫
          ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)) ◁ (Ω q r (s * t)).hom) ≫
          (α_ ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)))
              (U q r) (U (q * r) (s * t))).inv ≫
          ((Cmp q r).iso.hom.app (U s t) ▷ U (q * r) (s * t)) ≫
          (α_ (U q r) ((F (q * r)).equiv.functor.obj (U s t)) (U (q * r) (s * t))).hom ≫
          (U q r ◁ (Ω (q * r) s t).hom) ≫
          (α_ (U q r) (U (q * r) s) (U ((q * r) * s) t)).inv)).toFun h =
      (π.π q r s t : k) •
        ((α_ ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)))
            ((F q).equiv.functor.obj (U r (s * t))) (U q (r * (s * t)))).hom.toFun hR1 ≫
          (((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t))).obj ◁
            (A.act _).map ((Ω q r (s * t)).hom.toFun
              (Subtype.ext (factorSet_cocycle sec q r (s * t))))) ≫
          (α_ ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)))
            (U q r) (U (q * r) (s * t))).inv.toFun hR3 ≫
          ((((Cmp q r).iso.hom.app (U s t)).toFun hR4deg ▷
              (A.act _).obj (U (q * r) (s * t)).obj ≫
            _ ◁ eqToHom (congrArg (fun d : ρ.ker ↦ (A.act d.1).obj (U (q * r) (s * t)).obj)
              hR4deg))) ≫
          (α_ (U q r) ((F (q * r)).equiv.functor.obj (U s t)) (U (q * r) (s * t))).hom.toFun hR5 ≫
          ((U q r).obj ◁ (A.act _).map ((Ω (q * r) s t).hom.toFun
            (Subtype.ext (factorSet_cocycle sec (q * r) s t)))) ≫
          (α_ (U q r) (U (q * r) s) (U ((q * r) * s) t)).inv.toFun (mul_assoc _ _ _).symm) := by
    refine (HomogeneousCrossedProduct.smul_toFun _ _ h).trans (congrArg ((π.π q r s t : k) • ·) ?_)
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR1 h).trans (congrArg₂ (· ≫ ·) rfl ?_)
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR2 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact HomogeneousCrossedProduct.whiskerLeft_toFun _ _ hR2
    · refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR3 _).trans (congrArg₂ (· ≫ ·) rfl ?_)
      refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR4 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
      · exact HomogeneousCrossedProduct.whiskerRight_toFun _ _ hR4
      · refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR5 _).trans (congrArg₂ (· ≫ ·) rfl ?_)
        refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR6 _).trans (congrArg₂ (· ≫ ·) ?_ rfl)
        exact HomogeneousCrossedProduct.whiskerLeft_toFun _ _ hR6
  refine hL.trans (Eq.trans ?_ hR.symm)
  have hLF :
      ((((Functor.LaxMonoidal.μ (F q).equiv.functor
              ((F r).equiv.functor.obj (U s t)) (U r (s * t))).toFun hL1a ≫
            ((F q).equiv.functor.map (Ω r s t).hom).toFun hL1b ≫
            (Functor.OplaxMonoidal.δ (F q).equiv.functor (U r s) (U (r * s) t)).toFun hL1c) ▷
          (A.act _).obj (U q (r * (s * t))).obj ≫
        _ ◁ eqToHom (congrArg (fun d ↦ (A.act d.1).obj (U q (r * (s * t))).obj)
          (hL1a.trans (hL1b.trans hL1c)))) ≫
        (((F q).equiv.functor.obj (U r s) ⊗ (F q).equiv.functor.obj (U (r * s) t)).obj ◁
          (A.act _).map ((eqToHom (congrArg (fun x ↦ U q x) (mul_assoc r s t).symm)).toFun
            (congrArg (fun x ↦ (U q x).deg) (mul_assoc r s t).symm))) ≫
        (α_ ((F q).equiv.functor.obj (U r s)) ((F q).equiv.functor.obj (U (r * s) t))
          (U q ((r * s) * t))).hom.toFun hL3 ≫
        (((F q).equiv.functor.obj (U r s)).obj ◁
          (A.act _).map ((Ω q (r * s) t).hom.toFun
            (Subtype.ext (factorSet_cocycle sec q (r * s) t)))) ≫
        (α_ ((F q).equiv.functor.obj (U r s)) (U q (r * s)) (U (q * (r * s)) t)).inv.toFun hL5 ≫
        (((Ω q r s).hom.toFun hL6deg ▷ (A.act _).obj (U (q * (r * s)) t).obj ≫
          _ ◁ eqToHom (congrArg (fun d : ρ.ker ↦ (A.act d.1).obj (U (q * (r * s)) t).obj)
            hL6deg))) ≫
        ((U q r ⊗ U (q * r) s).obj ◁
          (A.act _).map ((eqToHom (congrArg (fun x ↦ U x t) (mul_assoc q r s).symm)).toFun
            (congrArg (fun x ↦ (U x t).deg) (mul_assoc q r s).symm)))) =
      ((((((psiScalar (⇑ω) sec q (conj (sec r) (sectionFactorSet sec s t))
            (sectionFactorSet sec r (s * t)) : kˣ) : k) •
              muC A (sec q) (conj (sec r) (sectionFactorSet sec s t))
                ((A.act (sec r)).obj (𝟙_ C)) (𝟙_ C)) ≫
            (A.act (sec q)).map (((omegaScalar (⇑ω) sec r s t : kˣ) : k) • omegaC A sec r s t) ≫
            ((((psiScalar (⇑ω) sec q (sectionFactorSet sec r s)
                (sectionFactorSet sec (r * s) t))⁻¹ : kˣ) : k) •
              deltaC A (sec q) (sectionFactorSet sec r s) (𝟙_ C) (𝟙_ C))) ▷
            (A.act (conj (sec q) (conj (sec r) (sectionFactorSet sec s t)) *
              conj (sec q) (sectionFactorSet sec r (s * t)))).obj (𝟙_ C) ≫
          ((A.act (sec q)).obj (𝟙_ C) ⊗
              (A.act (conj (sec q) (sectionFactorSet sec r s))).obj ((A.act (sec q)).obj (𝟙_ C))) ◁
            eqToHom (congrArg (fun g ↦ (A.act g).obj (𝟙_ C))
              (by rw [← conj_mul_ker, factorSet_cocycle, conj_mul_ker]))) ≫
        (((A.act (sec q)).obj (𝟙_ C) ⊗
            (A.act (conj (sec q) (sectionFactorSet sec r s))).obj ((A.act (sec q)).obj (𝟙_ C))) ◁
          (A.act (conj (sec q) (sectionFactorSet sec r s) *
            conj (sec q) (sectionFactorSet sec (r * s) t))).map (𝟙 (𝟙_ C))) ≫
        ((((ω (conj (sec q) (sectionFactorSet sec r s))
            (conj (sec q) (sectionFactorSet sec (r * s) t))
            (sectionFactorSet sec q ((r * s) * t)))⁻¹ : kˣ) : k) •
          assocHomC A (conj (sec q) (sectionFactorSet sec r s))
            (conj (sec q) (sectionFactorSet sec (r * s) t))
            ((A.act (sec q)).obj (𝟙_ C)) ((A.act (sec q)).obj (𝟙_ C)) (𝟙_ C)) ≫
        ((A.act (sec q)).obj (𝟙_ C) ◁ (A.act (conj (sec q) (sectionFactorSet sec r s))).map
          (((omegaScalar (⇑ω) sec q (r * s) t : kˣ) : k) • omegaC A sec q (r * s) t)) ≫
        ((ω (conj (sec q) (sectionFactorSet sec r s)) (sectionFactorSet sec q (r * s))
          (sectionFactorSet sec (q * (r * s)) t) : k) •
          assocInvC A (conj (sec q) (sectionFactorSet sec r s)) (sectionFactorSet sec q (r * s))
            ((A.act (sec q)).obj (𝟙_ C)) (𝟙_ C) (𝟙_ C)) ≫
        ((((omegaScalar (⇑ω) sec q r s : kˣ) : k) • omegaC A sec q r s) ▷
            (A.act (conj (sec q) (sectionFactorSet sec r s) *
              sectionFactorSet sec q (r * s))).obj (𝟙_ C) ≫
          (𝟙_ C ⊗ (A.act (sectionFactorSet sec q r)).obj (𝟙_ C)) ◁
            eqToHom (congrArg (fun g ↦ (A.act g).obj (𝟙_ C)) (factorSet_cocycle sec q r s))) ≫
        ((𝟙_ C ⊗ (A.act (sectionFactorSet sec q r)).obj (𝟙_ C)) ◁
          (A.act (sectionFactorSet sec q r * sectionFactorSet sec (q * r) s)).map (𝟙 (𝟙_ C)))) := by
    refine congrArg₂ (· ≫ ·) (congrArg (· ≫ _) (congrArg (· ▷ _) <|
        congrArg₂ (· ≫ ·) (anomalousAutoequiv_μ_toFun A π ρ ω hω sec q _ _ hL1a) <|
          congrArg₂ (· ≫ ·)
            ((anomalousAutoequiv_map_toFun A π ρ ω hω sec q (Ω r s t).hom
                (Subtype.ext (factorSet_cocycle sec r s t)) hL1b).trans
              (congrArg ((A.act (sec q)).map)
                (anomalousAssocIso_hom_toFun A π ρ ω hω sec hsec r s t
                  (Subtype.ext (factorSet_cocycle sec r s t)))))
            (anomalousAutoequiv_δ_toFun A π ρ ω hω sec q _ _ hL1c))) <|
      congrArg₂ (· ≫ ·) (congrArg (_ ◁ (A.act _).map ·)
        (eqToHom_unitObj_toFun A π ρ ω hω sec hsec rfl (mul_assoc r s t).symm _)) <|
      congrArg₂ (· ≫ ·) (crossed_associator_hom_toFun A π ρ ω hω _ _ _ hL3) <|
      congrArg₂ (· ≫ ·) (congrArg (_ ◁ (A.act _).map ·)
        (anomalousAssocIso_hom_toFun A π ρ ω hω sec hsec q (r * s) t _)) <|
      congrArg₂ (· ≫ ·) (crossed_associator_inv_toFun A π ρ ω hω _ _ _ hL5) <|
      congrArg₂ (· ≫ ·) (congrArg (· ≫ _) (congrArg (· ▷ _)
        (anomalousAssocIso_hom_toFun A π ρ ω hω sec hsec q r s _))) <|
      congrArg (_ ◁ (A.act _).map ·)
        (eqToHom_unitObj_toFun A π ρ ω hω sec hsec (mul_assoc q r s).symm rfl _)
  have hRF :
      (π.π q r s t : k) •
        ((α_ ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)))
            ((F q).equiv.functor.obj (U r (s * t))) (U q (r * (s * t)))).hom.toFun hR1 ≫
          (((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t))).obj ◁
            (A.act _).map ((Ω q r (s * t)).hom.toFun
              (Subtype.ext (factorSet_cocycle sec q r (s * t))))) ≫
          (α_ ((F q).equiv.functor.obj ((F r).equiv.functor.obj (U s t)))
            (U q r) (U (q * r) (s * t))).inv.toFun hR3 ≫
          ((((Cmp q r).iso.hom.app (U s t)).toFun hR4deg ▷
              (A.act _).obj (U (q * r) (s * t)).obj ≫
            _ ◁ eqToHom (congrArg (fun d : ρ.ker ↦ (A.act d.1).obj (U (q * r) (s * t)).obj)
              hR4deg))) ≫
          (α_ (U q r) ((F (q * r)).equiv.functor.obj (U s t)) (U (q * r) (s * t))).hom.toFun hR5 ≫
          ((U q r).obj ◁ (A.act _).map ((Ω (q * r) s t).hom.toFun
            (Subtype.ext (factorSet_cocycle sec (q * r) s t)))) ≫
          (α_ (U q r) (U (q * r) s) (U ((q * r) * s) t)).inv.toFun (mul_assoc _ _ _).symm) =
      (π.π q r s t : k) •
        (((((ω (conj (sec q) (conj (sec r) (sectionFactorSet sec s t)))
            (conj (sec q) (sectionFactorSet sec r (s * t)))
            (sectionFactorSet sec q (r * (s * t))))⁻¹ : kˣ) : k) •
            assocHomC A (conj (sec q) (conj (sec r) (sectionFactorSet sec s t)))
              (conj (sec q) (sectionFactorSet sec r (s * t)))
              ((A.act (sec q)).obj ((A.act (sec r)).obj (𝟙_ C)))
              ((A.act (sec q)).obj (𝟙_ C)) (𝟙_ C)) ≫
          ((A.act (sec q)).obj ((A.act (sec r)).obj (𝟙_ C)) ◁
            (A.act (conj (sec q) (conj (sec r) (sectionFactorSet sec s t)))).map
              (((omegaScalar (⇑ω) sec q r (s * t) : kˣ) : k) • omegaC A sec q r (s * t))) ≫
          ((ω (conj (sec q) (conj (sec r) (sectionFactorSet sec s t))) (sectionFactorSet sec q r)
            (sectionFactorSet sec (q * r) (s * t)) : k) •
            assocInvC A (conj (sec q) (conj (sec r) (sectionFactorSet sec s t)))
              (sectionFactorSet sec q r)
              ((A.act (sec q)).obj ((A.act (sec r)).obj (𝟙_ C))) (𝟙_ C) (𝟙_ C)) ≫
          ((((chiScalar (⇑ω) sec q r (sectionFactorSet sec s t) : kˣ) : k) •
              chiC A sec q r (conj (sec q) (conj (sec r) (sectionFactorSet sec s t))) (𝟙_ C)) ▷
              (A.act (conj (sec q) (conj (sec r) (sectionFactorSet sec s t)) *
                sectionFactorSet sec q r)).obj (𝟙_ C) ≫
            (𝟙_ C ⊗ (A.act (sectionFactorSet sec q r)).obj ((A.act (sec (q * r))).obj (𝟙_ C))) ◁
              eqToHom (congrArg (fun g ↦ (A.act g).obj (𝟙_ C))
                (conj_sec_mul_factorSet sec q r (sectionFactorSet sec s t)))) ≫
          ((((ω (sectionFactorSet sec q r) (conj (sec (q * r)) (sectionFactorSet sec s t))
              (sectionFactorSet sec (q * r) (s * t)))⁻¹ : kˣ) : k) •
            assocHomC A (sectionFactorSet sec q r)
              (conj (sec (q * r)) (sectionFactorSet sec s t))
              (𝟙_ C) ((A.act (sec (q * r))).obj (𝟙_ C)) (𝟙_ C)) ≫
          (𝟙_ C ◁ (A.act (sectionFactorSet sec q r)).map
            (((omegaScalar (⇑ω) sec (q * r) s t : kˣ) : k) • omegaC A sec (q * r) s t)) ≫
          ((ω (sectionFactorSet sec q r) (sectionFactorSet sec (q * r) s)
            (sectionFactorSet sec ((q * r) * s) t) : k) •
            assocInvC A (sectionFactorSet sec q r) (sectionFactorSet sec (q * r) s)
              (𝟙_ C) (𝟙_ C) (𝟙_ C))) := by
    refine congrArg ((π.π q r s t : k) • ·) <|
      congrArg₂ (· ≫ ·) (crossed_associator_hom_toFun A π ρ ω hω _ _ _ hR1) <|
      congrArg₂ (· ≫ ·) (congrArg (_ ◁ (A.act _).map ·)
        (anomalousAssocIso_hom_toFun A π ρ ω hω sec hsec q r (s * t) _)) <|
      congrArg₂ (· ≫ ·) (crossed_associator_inv_toFun A π ρ ω hω _ _ _ hR3) <|
      congrArg₂ (· ≫ ·) (congrArg (· ≫ _) (congrArg (· ▷ _)
        (anomalousComp_iso_hom_toFun A π ρ ω hω sec hsec q r (U s t) _))) <|
      congrArg₂ (· ≫ ·) (crossed_associator_hom_toFun A π ρ ω hω _ _ _ hR5) <|
      congrArg₂ (· ≫ ·) (congrArg (_ ◁ (A.act _).map ·)
        (anomalousAssocIso_hom_toFun A π ρ ω hω sec hsec (q * r) s t _)) <|
      crossed_associator_inv_toFun A π ρ ω hω _ _ _ _
  exact hLF.trans ((theorem11_pentagonator_c A π ρ ω hω sec hsec q r s t).trans hRF.symm)

private lemma anomalousPentagonator (hsec : ∀ q : Q, ρ (sec q) = q) (q r s t : Q) :
    let act := anomalousAutoequiv A π ρ ω hω sec
    let comp := anomalousComp A π ρ ω hω sec hsec
    let assoc := anomalousAssoc A π ρ ω hω sec hsec
    ((Functor.LaxMonoidal.μ (act q).equiv.functor
          ((act r).equiv.functor.obj (comp s t).obj) (comp r (s * t)).obj ≫
        (act q).equiv.functor.map (assoc r s t).hom.hom ≫
        Functor.OplaxMonoidal.δ (act q).equiv.functor
          (comp r s).obj (comp (r * s) t).obj) ▷ (comp q (r * (s * t))).obj) ≫
      (((act q).equiv.functor.obj (comp r s).obj ⊗
          (act q).equiv.functor.obj (comp (r * s) t).obj) ◁
        eqToHom (congrArg (fun x ↦ (comp q x).obj) (mul_assoc r s t).symm)) ≫
      (α_ ((act q).equiv.functor.obj (comp r s).obj)
          ((act q).equiv.functor.obj (comp (r * s) t).obj)
          (comp q ((r * s) * t)).obj).hom ≫
      ((act q).equiv.functor.obj (comp r s).obj ◁ (assoc q (r * s) t).hom.hom) ≫
      (α_ ((act q).equiv.functor.obj (comp r s).obj)
          (comp q (r * s)).obj (comp (q * (r * s)) t).obj).inv ≫
      ((assoc q r s).hom.hom ▷ (comp (q * (r * s)) t).obj) ≫
      (((comp q r).obj ⊗ (comp (q * r) s).obj) ◁
        eqToHom (congrArg (fun x ↦ (comp x t).obj) (mul_assoc q r s).symm)) =
    (π.π q r s t : k) •
      ((α_ ((act q).equiv.functor.obj ((act r).equiv.functor.obj (comp s t).obj))
            ((act q).equiv.functor.obj (comp r (s * t)).obj)
            (comp q (r * (s * t))).obj).hom ≫
        ((act q).equiv.functor.obj ((act r).equiv.functor.obj (comp s t).obj) ◁
          (assoc q r (s * t)).hom.hom) ≫
        (α_ ((act q).equiv.functor.obj ((act r).equiv.functor.obj (comp s t).obj))
            (comp q r).obj (comp (q * r) (s * t)).obj).inv ≫
        ((comp q r).iso.hom.app (comp s t).obj ▷ (comp (q * r) (s * t)).obj) ≫
        (α_ (comp q r).obj ((act (q * r)).equiv.functor.obj (comp s t).obj)
            (comp (q * r) (s * t)).obj).hom ≫
        ((comp q r).obj ◁ (assoc (q * r) s t).hom.hom) ≫
        (α_ (comp q r).obj (comp (q * r) s).obj (comp ((q * r) * s) t).obj).inv) :=
  anomalousPentagonatorAux A π ρ ω hω sec hsec q r s t

/-- Homogeneous stage of Theorem 1.1 (explicit section form): constructs a `π`-anomalous
`Q`-action on the homogeneous crossed product `anomalousHomogCrossedProduct A π ρ ω hω` from a
unital section `sec : Q → G`. -/
def anomalousHomogActionOfSection (hsec : ∀ q : Q, ρ (sec q) = q) (hsec1 : sec 1 = 1) :
    AnomalousAction k Q CrossedCat π where
  act := anomalousAutoequiv A π ρ ω hω sec
  unit := anomalousUnit A π ρ ω hω sec hsec1
  comp := anomalousComp A π ρ ω hω sec hsec
  assoc := anomalousAssoc A π ρ ω hω sec hsec
  pentagonator := anomalousPentagonator A π ρ ω hω sec hsec

/-- Homogeneous stage of Theorem 1.1: constructs a `π`-anomalous `Q`-action on
`anomalousHomogCrossedProduct A π ρ ω hω` assuming only surjectivity of `ρ : G →* Q`. -/
def anomalousHomogAction (A : MonoidalGroupAction k G C) (π : NormalizedFourCocycle Q k)
    (ρ : G →* Q) (hρ : Function.Surjective ρ) (ω : NormalizedCochain₃ G kˣ)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w)) :
    AnomalousAction k Q (anomalousHomogCrossedProduct A π ρ ω hω) π :=
  let sec : Q → G := fun q ↦ by classical exact if q = 1 then 1 else Classical.choose (hρ q)
  anomalousHomogActionOfSection A π ρ ω hω sec
    (fun q ↦ by
      classical
      dsimp only [sec]
      split_ifs with hq
      · subst hq; exact ρ.map_one
      · exact Classical.choose_spec (hρ q))
    (by classical simp [sec])

/-- **Theorem 1.1 (Explicit Section Form)**: given a monoidal `G`-action `A` on `C`, a normalized
4-cocycle `π` on `Q`, a homomorphism `ρ : G →* Q`, a normalized 3-cochain `ω` on `G` trivializing
`ρ^* π`, and a unital section `sec : Q → G` (`sec 1 = 1`, `∀ q, ρ (sec q) = q`), constructs an
explicit `π`-anomalous `Q`-action on the direct-sum twisted crossed product
`C ⋊_{ω|_K} K = ⨁_{σ ∈ K} C_σ`. -/
def anomalousActionOfSection (hsec : ∀ q : Q, ρ (sec q) = q) (hsec1 : sec 1 = 1) :
    AnomalousAction k Q (anomalousCrossedProduct A π ρ ω hω) π :=
  (anomalousHomogActionOfSection A π ρ ω hω sec hsec hsec1).mapMat

/-- **Theorem 1.1 (Main Construction)**: given a group `Q` with normalized 4-cocycle `π`, a
surjective homomorphism `ρ : G →* Q` with kernel `K = ρ.ker`, a normalized 3-cochain `ω` on `G`
satisfying `d ω = ρ^* π`, and a monoidal `G`-action `A` on a `k`-linear monoidal category `C`,
constructs a `π`-anomalous action of `Q` on the direct-sum twisted crossed product
`C ⋊_{ω|_K} K = ⨁_{σ ∈ K} C_σ`. -/
def anomalousAction (A : MonoidalGroupAction k G C) (π : NormalizedFourCocycle Q k)
    (ρ : G →* Q) (hρ : Function.Surjective ρ) (ω : NormalizedCochain₃ G kˣ)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w)) :
    AnomalousAction k Q (anomalousCrossedProduct A π ρ ω hω) π :=
  (anomalousHomogAction A π ρ hρ ω hω).mapMat

/-- **Theorem 1.1 (Existence Form)**: under the hypotheses of Theorem 1.1, there exists a
`π`-anomalous action of `Q` on the direct-sum twisted crossed product
`C ⋊_{ω|_K} K = ⨁_{σ ∈ K} C_σ`. -/
theorem exists_anomalousAction (A : MonoidalGroupAction k G C) (π : NormalizedFourCocycle Q k)
    (ρ : G →* Q) (hρ : Function.Surjective ρ) (ω : NormalizedCochain₃ G kˣ)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w)) :
    Nonempty (AnomalousAction k Q (anomalousCrossedProduct A π ρ ω hω) π) :=
  ⟨anomalousAction A π ρ hρ ω hω⟩

end Stage3Public

end Papers.arxiv_2505_01826
