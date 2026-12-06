module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric M. Schmid Jr., Fernando Tohmé, and
   William Chin, "Sheaf Subcategories of Quiver Representations", arXiv:2510.23580,
   https://arxiv.org/abs/2510.23580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23580.LinearPicture
import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.RepresentationTheory.Quiver.Acyclic.PathAlgebra

/-!
# Section 6.6 (Part 3): Algebraic Bimodule Equivalence for Proposition 6.8

This module identifies the algebraic bimodule adjunction
$i^* = (-)e \dashv \mathrm{Hom}_B(Ae, -) = i_*$ on finite-dimensional right modules
(`finDimAlgResMod ⊣ finDimAlgCoindMod` in `CornerAlgebra.lean`, where $A = kQ$, $e = \sum_{u \in
\Sigma} e_u$, and $B = eAe \cong kQ_\Sigma$) with the quiver-representation adjunction
`resMod ⊣ coindMod` (`LinearPicture.lean`) across the canonical equivalences
`finDimRightModEquivModkQ` and `finDimCornerRightModEquivModReduced` (Proposition 6.8,
lines 910–926):

* `finDimAlgResModIsoResMod`: natural isomorphism identifying `finDimAlgResMod` ($i^* = (-)e$) with
  `resMod`;
* `finDimAlgCoindModIsoCoindMod`: natural isomorphism identifying `finDimAlgCoindMod`
  ($i_* = \mathrm{Hom}_B(Ae, -)$) with `coindMod` (via mate uniqueness);
* `AlgSheafSubcat`, `algSheafSubcat_finDimAlgCoindMod`,
  `isIso_finDimAlgResCoindUnit_iff_algSheafSubcat`: the algebraic sheaf subcategory
  $\mathrm{Sh}_k \subseteq \mathrm{mod}\text{-}A$ and unit-isomorphism criterion;
* `algSheafSubcatEquivFinDimRightModCorner`, `algSheafSubcatEquivModReduced`: Proposition 6.8
  equivalences $\mathrm{Sh}_k \simeq \mathrm{mod}\text{-}B \simeq \mathrm{mod}\text{-}kQ_\Sigma$ on
  right $A$-modules realized via $i^* = (-)e$ and $i_* = \mathrm{Hom}_B(Ae, -)$;
* `isZero_finDimAlgResMod_iff`: kernel identification $\ker(i^*) = \mathrm{mod}_{Q_0 \setminus
  \Sigma}$ for `finDimAlgResMod`.
-/

public section

namespace Papers.arxiv_2510_23580

open CategoryTheory CategoryTheory.Limits Opposite Quiver TauCeti
open scoped ModuleCat

universe u

section AlgebraicBimoduleEquivalence

variable (k : Type u) [Field k] {Q : Type u} [Quiver.{u} Q] [Finite Q]

private lemma vertexIdempotent_mul_sigmaIdempotent (U : Set Q) {v : Q} (hv : v ∈ U) :
    PathAlgebra.vertexIdempotent k v * sigmaIdempotent k U =
      PathAlgebra.vertexIdempotent k v := by
  rw [PathAlgebra.vertexIdempotent_eq_single, ← PathAlgebra.ofPath_eq_single]
  exact ofPath_mul_sigmaIdempotent_of_mem k hv

private lemma eqToHom_app_naturality {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (h : F = G) {X Y : C} (α : X ⟶ Y) :
    F.map α ≫ eqToHom (congrArg (fun K ↦ K.obj Y) h) =
      eqToHom (congrArg (fun K ↦ K.obj X) h) ≫ G.map α := by
  subst h; simp

private lemma eqToHom_inv_naturality {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (h : F = G) {X Y : C} (α : X ⟶ Y) :
    eqToHom (congrArg (fun K ↦ K.obj X) h).symm ≫ F.map α =
      G.map α ≫ eqToHom (congrArg (fun K ↦ K.obj Y) h).symm := by
  subst h; simp

private lemma quiverRepOfModule_map_paths {R : Type u} [Quiver.{u} R] [Finite R]
    (M : Type u) [AddCommGroup M] [Module k M] [Module (pathAlgebra k R) M]
    [IsScalarTower k (pathAlgebra k R) M] {z₁ z₂ : Paths R} (f : z₁ ⟶ z₂) :
    (TauCeti.quiverRepOfModule k R M).map f =
      ModuleCat.ofHom (TauCeti.pathMap k M (homToPath f)) :=
  TauCeti.quiverRepOfModule_map k R M (homToPath f)

private lemma quiverRepHomOfModule_app_paths {R : Type u} [Quiver.{u} R] [Finite R]
    {M N : Type u} [AddCommGroup M] [Module k M] [Module (pathAlgebra k R) M]
    [IsScalarTower k (pathAlgebra k R) M] [AddCommGroup N] [Module k N]
    [Module (pathAlgebra k R) N] [IsScalarTower k (pathAlgebra k R) N]
    (f : M →ₗ[pathAlgebra k R] N) (z : Paths R) :
    (TauCeti.quiverRepHomOfModule k R f).app z =
      ModuleCat.ofHom (TauCeti.vertexComponentMap k f (toVertex z)) :=
  TauCeti.quiverRepHomOfModule_app k R f (toVertex z)

private noncomputable def repIsoAlgRes (U : Set Q) (M : FinDimRightMod k (pathAlgebra k Q)) :
    let he := isIdempotentElem_sigmaIdempotent k U
    let M_A := (moduleCatEquivOfAlgEquiv (opPathAlgebraAlgEquiv k Q)).functor.obj M.obj
    let M_B := (moduleCatEquivOfAlgEquiv (opPathAlgebraAlgEquiv k (ReducedQuiver Q U))).functor.obj
      ((moduleCatEquivOfAlgEquiv (algEquivOp (cornerAlgEquivReducedPathAlgebra k U))).functor.obj
        ((algResMod he).obj M.obj))
    TauCeti.quiverRepOfModule k (ReducedQuiver Q U)ᵒᵖ M_B ≅
      (resRep k Q U).obj (TauCeti.quiverRepOfModule k Qᵒᵖ M_A) :=
  let he := isIdempotentElem_sigmaIdempotent k U
  let M_C :=
    (moduleCatEquivOfAlgEquiv (algEquivOp (cornerAlgEquivReducedPathAlgebra k U))).functor.obj
      ((algResMod he).obj M.obj)
  let M_A := (moduleCatEquivOfAlgEquiv (opPathAlgebraAlgEquiv k Q)).functor.obj M.obj
  let M_B :=
    (moduleCatEquivOfAlgEquiv (opPathAlgebraAlgEquiv k (ReducedQuiver Q U))).functor.obj M_C
  NatIso.ofComponents
    (fun z ↦
      let v : ReducedQuiver Q U := (toVertex z).unop
      let eqv : TauCeti.vertexComponent k (↥M_B) (op v) ≃ₗ[k]
          TauCeti.vertexComponent k (↥M_A) (op v.val) :=
        { toFun := fun y ↦
            let y₀ : RightCornerSubmodule he M.obj := y.1
            have hy : ((algEquivOp (cornerAlgEquivReducedPathAlgebra k U)).symm
                ((opPathAlgebraAlgEquiv k (ReducedQuiver Q U)).symm
                  (PathAlgebra.vertexIdempotent k (op v)))) • y₀ = y₀ :=
              TauCeti.mem_vertexComponent_iff_smul_eq_self.mp y.2
            have hval : (MulOpposite.op (PathAlgebra.vertexIdempotent k v.val)) • y₀.val =
                y₀.val := by
              have hval' := congrArg RightCornerSubmodule.val hy
              rw [opPathAlgebraAlgEquiv_symm_vertexIdempotent, algEquivOp_symm_apply,
                RightCornerSubmodule.val_smul_cornerOp, MulOpposite.unop_op,
                cornerAlgEquivReducedPathAlgebra_symm_vertexIdempotent] at hval'
              exact hval'
            let y_A : ↥M_A := y₀.val
            have hx : (PathAlgebra.vertexIdempotent k (op v.val) : pathAlgebra k Qᵒᵖ) •
                y_A = y_A := by
              change ((opPathAlgebraAlgEquiv k Q).symm
                (PathAlgebra.vertexIdempotent k (op v.val))) • y₀.val = y₀.val
              rw [opPathAlgebraAlgEquiv_symm_vertexIdempotent]
              exact hval
            ⟨y_A, TauCeti.mem_vertexComponent_iff_smul_eq_self.mpr hx⟩
          invFun := fun x ↦
            let x₀ : M.obj := x.1
            have hx' : (PathAlgebra.vertexIdempotent k (op v.val) : pathAlgebra k Qᵒᵖ) •
                x.1 = x.1 :=
              TauCeti.mem_vertexComponent_iff_smul_eq_self.mp x.2
            have hx : (MulOpposite.op (PathAlgebra.vertexIdempotent k v.val)) • x₀ = x₀ := by
              change ((opPathAlgebraAlgEquiv k Q).symm
                (PathAlgebra.vertexIdempotent k (op v.val))) • x₀ = x₀ at hx'
              rwa [opPathAlgebraAlgEquiv_symm_vertexIdempotent] at hx'
            have hx_e : (MulOpposite.op (sigmaIdempotent k U)) • x₀ = x₀ := by
              have h1 : (MulOpposite.op (sigmaIdempotent k U)) • x₀ =
                  (MulOpposite.op (PathAlgebra.vertexIdempotent k v.val * sigmaIdempotent k U)) •
                    x₀ := by conv_lhs => rw [← hx, ← mul_smul, ← MulOpposite.op_mul]
              rwa [vertexIdempotent_mul_sigmaIdempotent k U v.prop, hx] at h1
            let y₀ : RightCornerSubmodule he M.obj := ⟨x₀, hx_e⟩
            let y_B : ↥M_B := y₀
            have hy : (PathAlgebra.vertexIdempotent k (op v) :
                pathAlgebra k (ReducedQuiver Q U)ᵒᵖ) • y_B = y_B := by
              apply RightCornerSubmodule.ext
              change (((algEquivOp (cornerAlgEquivReducedPathAlgebra k U)).symm
                ((opPathAlgebraAlgEquiv k (ReducedQuiver Q U)).symm
                  (PathAlgebra.vertexIdempotent k (op v)))) • y₀).val = y₀.val
              rw [opPathAlgebraAlgEquiv_symm_vertexIdempotent, algEquivOp_symm_apply,
                RightCornerSubmodule.val_smul_cornerOp, MulOpposite.unop_op,
                cornerAlgEquivReducedPathAlgebra_symm_vertexIdempotent]
              exact hx
            ⟨y_B, TauCeti.mem_vertexComponent_iff_smul_eq_self.mpr hy⟩
          left_inv := fun _ ↦ Subtype.ext (RightCornerSubmodule.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun c y ↦ Subtype.ext (by
            let y₀ : RightCornerSubmodule he M.obj := y.1
            let x₀ : M.obj := y₀.val
            change ((algEquivOp (cornerAlgEquivReducedPathAlgebra k U)).symm
                ((opPathAlgebraAlgEquiv k (ReducedQuiver Q U)).symm (algebraMap k _ c)) •
                y₀).val =
              ((opPathAlgebraAlgEquiv k Q).symm (algebraMap k _ c)) • x₀
            rw [AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes,
              RightCornerSubmodule.val_smul_cornerOp, MulOpposite.algebraMap_apply,
              MulOpposite.unop_op, IsIdempotentElem.Corner.val_algebraMap,
              MulOpposite.algebraMap_apply, Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul,
              MulOpposite.op_smul, smul_assoc, smul_assoc, y₀.op_idemp_smul, MulOpposite.op_one,
              one_smul]) }
      eqv.toModuleIso)
    (fun {z₁ z₂} f ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ Subtype.ext ?_)
      let v₁ : (ReducedQuiver Q U)ᵒᵖ := toVertex z₁
      let v₂ : (ReducedQuiver Q U)ᵒᵖ := toVertex z₂
      let p : Path v₂.unop v₁.unop := pathUnop (homToPath f)
      let y_comp : TauCeti.vertexComponent k (↥M_B) v₁ := y
      let y₀ : RightCornerSubmodule he M.obj := y_comp.1
      let x₀ : M.obj := y₀.val
      have hL : ((TauCeti.quiverRepOfModule k (ReducedQuiver Q U)ᵒᵖ M_B).map f y).1.val =
          (MulOpposite.op (PathAlgebra.ofPath
            ⟨v₂.unop.val, v₁.unop.val, expandReducedPath p⟩ : pathAlgebra k Q)) • x₀ := by
        have hstep : ((TauCeti.quiverRepOfModule k (ReducedQuiver Q U)ᵒᵖ M_B).map f y).1 =
            (TauCeti.pathMap k (↥M_B) (homToPath f) y_comp).1 := rfl
        rw [hstep, TauCeti.coe_pathMap_apply]
        change (((algEquivOp (cornerAlgEquivReducedPathAlgebra k U)).symm
          ((opPathAlgebraAlgEquiv k (ReducedQuiver Q U)).symm
            (PathAlgebra.ofPath ⟨v₁, v₂, homToPath f⟩))) • y₀).val = _
        rw [opPathAlgebraAlgEquiv_symm_ofPath, algEquivOp_symm_apply,
          RightCornerSubmodule.val_smul_cornerOp, MulOpposite.unop_op,
          cornerAlgEquivReducedPathAlgebra_symm_ofPath]
      have hR (hx_mem : y₀.val ∈ TauCeti.vertexComponent k (↥M_A) (op v₁.unop.val)) :
          (((resRep k Q U).obj (TauCeti.quiverRepOfModule k Qᵒᵖ M_A)).map f
            ⟨y₀.val, hx_mem⟩).1 =
          (MulOpposite.op (PathAlgebra.ofPath
            ⟨v₂.unop.val, v₁.unop.val, expandReducedPath p⟩ : pathAlgebra k Q)) • x₀ := by
        let q : Path (op v₁.unop.val) (op v₂.unop.val) := pathOp (expandReducedPath p)
        have hstep : (((resRep k Q U).obj (TauCeti.quiverRepOfModule k Qᵒᵖ M_A)).map f
            ⟨y₀.val, hx_mem⟩).1 =
            (TauCeti.pathMap k (↥M_A) q ⟨y₀.val, hx_mem⟩).1 := rfl
        rw [hstep, TauCeti.coe_pathMap_apply]
        change ((opPathAlgebraAlgEquiv k Q).symm
          (PathAlgebra.ofPath ⟨op v₁.unop.val, op v₂.unop.val, q⟩)) • x₀ = _
        rw [opPathAlgebraAlgEquiv_symm_ofPath]
        simp [q, p]
      exact hL.trans (hR _).symm)

/-- Natural isomorphism identifying the algebraic restriction functor $i^* = (-)e$
(`finDimAlgResMod`) with `resMod` across $\mathrm{mod}\text{-}A \simeq \mathrm{mod}\text{-}kQ$
and $\mathrm{mod}\text{-}B \simeq \mathrm{mod}\text{-}kQ_\Sigma$ (Proposition 6.8,
lines 914–920). -/
noncomputable def finDimAlgResModIsoResMod (U : Set Q) :
    finDimAlgResMod k (isIdempotentElem_sigmaIdempotent k U) ⋙
        (finDimCornerRightModEquivModReduced k U).functor ≅
      (finDimRightModEquivModkQ k Q).functor ⋙ resMod k Q U :=
  let he := isIdempotentElem_sigmaIdempotent k U
  let invR := TauCeti.quiverRepEquivalence_inverse.{u, u, u, u} k (ReducedQuiver Q U)ᵒᵖ
  let invQ := TauCeti.quiverRepEquivalence_inverse.{u, u, u, u} k Qᵒᵖ
  let toM_A (M : FinDimRightMod k (pathAlgebra k Q)) :=
    (moduleCatEquivOfAlgEquiv (opPathAlgebraAlgEquiv k Q)).functor.obj M.obj
  let toM_B (M : FinDimRightMod k (pathAlgebra k Q)) :=
    (moduleCatEquivOfAlgEquiv (opPathAlgebraAlgEquiv k (ReducedQuiver Q U))).functor.obj
      ((moduleCatEquivOfAlgEquiv (algEquivOp (cornerAlgEquivReducedPathAlgebra k U))).functor.obj
        ((algResMod he).obj M.obj))
  NatIso.ofComponents
    (fun M ↦
      (ObjectProperty.ι _).preimageIso
        (eqToIso (congrArg (fun F ↦ F.obj (toM_B M)) invR) ≪≫ repIsoAlgRes k U M ≪≫
          (eqToIso (congrArg (fun F ↦ (resRep k Q U).obj (F.obj (toM_A M))) invQ)).symm))
    (fun {M₁ M₂} α ↦ by
      apply (ObjectProperty.ι _).map_injective
      rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage,
        Functor.preimageIso_hom, Functor.map_preimage]
      simp only [Functor.comp_map, Iso.trans_hom]
      let φ₁ := algEquivOp (cornerAlgEquivReducedPathAlgebra k U)
      let α_B : toM_B M₁ ⟶ toM_B M₂ :=
        (moduleCatEquivOfAlgEquiv (opPathAlgebraAlgEquiv k (ReducedQuiver Q U))).functor.map
          ((moduleCatEquivOfAlgEquiv φ₁).functor.map ((algResMod he).map α.hom))
      let α_A : toM_A M₁ ⟶ toM_A M₂ :=
        (moduleCatEquivOfAlgEquiv (opPathAlgebraAlgEquiv k Q)).functor.map α.hom
      have h1 := eqToHom_app_naturality invR α_B
      have h2 := eqToHom_inv_naturality (congrArg (fun F ↦ F ⋙ resRep k Q U) invQ) α_A
      have hmid : (TauCeti.quiverRepFunctor k (ReducedQuiver Q U)ᵒᵖ).map α_B ≫
            (repIsoAlgRes k U M₂).hom = (repIsoAlgRes k U M₁).hom ≫
            (resRep k Q U).map ((TauCeti.quiverRepFunctor k Qᵒᵖ).map α_A) := by
        refine NatTrans.ext (funext fun z ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_))
        apply Subtype.ext
        let v : (ReducedQuiver Q U)ᵒᵖ := toVertex z
        let y_comp : TauCeti.vertexComponent k (↥(toM_B M₁)) v := y
        have hLHS : (((repIsoAlgRes k U M₂).hom.app z)
            (((TauCeti.quiverRepFunctor k (ReducedQuiver Q U)ᵒᵖ).map α_B).app z y)).1 =
            α.hom.hom y.1.val := by
          have hstep : (((TauCeti.quiverRepFunctor k (ReducedQuiver Q U)ᵒᵖ).map α_B).app z y).1 =
              (TauCeti.vertexComponentMap k α_B.hom v y_comp).1 := by
            rw [TauCeti.quiverRepFunctor_map, quiverRepHomOfModule_app_paths]
            rfl
          change ((TauCeti.quiverRepFunctor k (ReducedQuiver Q U)ᵒᵖ).map α_B |>.app z y |>.1).val =
            α.hom.hom y.1.val
          rw [hstep, TauCeti.coe_vertexComponentMap_apply]
          rfl
        have hRHS : (((resRep k Q U).map ((TauCeti.quiverRepFunctor k Qᵒᵖ).map α_A)).app z
            ((repIsoAlgRes k U M₁).hom.app z y)).1 = α.hom.hom y.1.val := by
          let yA_comp : TauCeti.vertexComponent k (↥(toM_A M₁)) (op v.unop.val) :=
            (repIsoAlgRes k U M₁).hom.app z y
          have hstep :
              (((resRep k Q U).map ((TauCeti.quiverRepFunctor k Qᵒᵖ).map α_A)).app z
                ((repIsoAlgRes k U M₁).hom.app z y)).1 =
              (TauCeti.vertexComponentMap k α_A.hom (op v.unop.val) yA_comp).1 := by
            change (((TauCeti.quiverRepFunctor k Qᵒᵖ).map α_A).app (ofVertex (op v.unop.val))
              ((repIsoAlgRes k U M₁).hom.app z y)).1 = _
            rw [TauCeti.quiverRepFunctor_map, quiverRepHomOfModule_app_paths]
            rfl
          rw [hstep, TauCeti.coe_vertexComponentMap_apply]
          rfl
        exact hLHS.trans hRHS.symm
      let hR₁ := congrArg (fun K ↦ K.obj (toM_B M₁)) invR
      let hR₂ := congrArg (fun K ↦ K.obj (toM_B M₂)) invR
      let hQ₁ :=
        (congrArg (fun K ↦ K.obj (toM_A M₁)) (congrArg (fun F ↦ F ⋙ resRep k Q U) invQ)).symm
      let hQ₂ :=
        (congrArg (fun K ↦ K.obj (toM_A M₂)) (congrArg (fun F ↦ F ⋙ resRep k Q U) invQ)).symm
      have s1 :
          (TauCeti.quiverRepEquivalence k (ReducedQuiver Q U)ᵒᵖ).inverse.map α_B ≫
              (eqToHom hR₂ ≫ (repIsoAlgRes k U M₂).hom ≫ eqToHom hQ₂) =
            eqToHom hR₁ ≫
              ((TauCeti.quiverRepFunctor k (ReducedQuiver Q U)ᵒᵖ).map α_B ≫
                (repIsoAlgRes k U M₂).hom) ≫ eqToHom hQ₂ := by
        have ha : (TauCeti.quiverRepEquivalence k (ReducedQuiver Q U)ᵒᵖ).inverse.map α_B ≫
              (eqToHom hR₂ ≫ (repIsoAlgRes k U M₂).hom ≫ eqToHom hQ₂) =
            ((TauCeti.quiverRepEquivalence k (ReducedQuiver Q U)ᵒᵖ).inverse.map α_B ≫
              eqToHom hR₂) ≫ (repIsoAlgRes k U M₂).hom ≫ eqToHom hQ₂ := by
          ext z x; rfl
        have hb := congrArg (fun g ↦ g ≫ (repIsoAlgRes k U M₂).hom ≫ eqToHom hQ₂) h1
        have hc : (eqToHom hR₁ ≫ (TauCeti.quiverRepFunctor k (ReducedQuiver Q U)ᵒᵖ).map α_B) ≫
              (repIsoAlgRes k U M₂).hom ≫ eqToHom hQ₂ =
            eqToHom hR₁ ≫
              ((TauCeti.quiverRepFunctor k (ReducedQuiver Q U)ᵒᵖ).map α_B ≫
                (repIsoAlgRes k U M₂).hom) ≫ eqToHom hQ₂ := by
          ext z x; rfl
        exact ha.trans (hb.trans hc)
      have s2 :
          eqToHom hR₁ ≫
              ((TauCeti.quiverRepFunctor k (ReducedQuiver Q U)ᵒᵖ).map α_B ≫
                (repIsoAlgRes k U M₂).hom) ≫ eqToHom hQ₂ =
            eqToHom hR₁ ≫ ((repIsoAlgRes k U M₁).hom ≫
              (resRep k Q U).map ((TauCeti.quiverRepFunctor k Qᵒᵖ).map α_A)) ≫ eqToHom hQ₂ :=
        congrArg (fun g ↦ eqToHom hR₁ ≫ g ≫ eqToHom hQ₂) hmid
      have s3 :
          eqToHom hR₁ ≫ ((repIsoAlgRes k U M₁).hom ≫
              (resRep k Q U).map ((TauCeti.quiverRepFunctor k Qᵒᵖ).map α_A)) ≫ eqToHom hQ₂ =
            (eqToHom hR₁ ≫ (repIsoAlgRes k U M₁).hom ≫ eqToHom hQ₁) ≫
              (resRep k Q U).map ((TauCeti.quiverRepEquivalence k Qᵒᵖ).inverse.map α_A) := by
        have h_assoc1 :
            eqToHom hR₁ ≫ ((repIsoAlgRes k U M₁).hom ≫
                (resRep k Q U).map ((TauCeti.quiverRepFunctor k Qᵒᵖ).map α_A)) ≫ eqToHom hQ₂ =
              (eqToHom hR₁ ≫ (repIsoAlgRes k U M₁).hom) ≫
                ((TauCeti.quiverRepFunctor k Qᵒᵖ ⋙ resRep k Q U).map α_A ≫ eqToHom hQ₂) := by
          ext z x; rfl
        have h2_step :
            (eqToHom hR₁ ≫ (repIsoAlgRes k U M₁).hom) ≫
                ((TauCeti.quiverRepFunctor k Qᵒᵖ ⋙ resRep k Q U).map α_A ≫ eqToHom hQ₂) =
              (eqToHom hR₁ ≫ (repIsoAlgRes k U M₁).hom) ≫
                (eqToHom hQ₁ ≫
                  ((TauCeti.quiverRepEquivalence k Qᵒᵖ).inverse ⋙ resRep k Q U).map α_A) :=
          congrArg (fun g ↦ (eqToHom hR₁ ≫ (repIsoAlgRes k U M₁).hom) ≫ g) h2.symm
        have h_assoc2 :
            (eqToHom hR₁ ≫ (repIsoAlgRes k U M₁).hom) ≫
                (eqToHom hQ₁ ≫
                  ((TauCeti.quiverRepEquivalence k Qᵒᵖ).inverse ⋙ resRep k Q U).map α_A) =
              (eqToHom hR₁ ≫ (repIsoAlgRes k U M₁).hom ≫ eqToHom hQ₁) ≫
                (resRep k Q U).map ((TauCeti.quiverRepEquivalence k Qᵒᵖ).inverse.map α_A) := by
          ext z x; rfl
        exact h_assoc1.trans (h2_step.trans h_assoc2)
      exact s1.trans (s2.trans s3))

/-- Natural isomorphism identifying the algebraic bimodule coinduction functor
$i_* = \mathrm{Hom}_B(Ae, -)$ (`finDimAlgCoindMod`) with `coindMod` across the module equivalences
$\mathrm{mod}\text{-}A \simeq \mathrm{mod}\text{-}kQ$ and
$\mathrm{mod}\text{-}B \simeq \mathrm{mod}\text{-}kQ_\Sigma$, deduced by mate uniqueness from
`finDimAlgResModIsoResMod` (Proposition 6.8, lines 915–920). -/
noncomputable def finDimAlgCoindModIsoCoindMod [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    let _ : FiniteDimensional k (pathAlgebra k Q) :=
      TauCeti.finiteDimensional_pathAlgebra_of_isAcyclic k Q hQ
    finDimAlgCoindMod k (isIdempotentElem_sigmaIdempotent k U) ⋙
        (finDimRightModEquivModkQ k Q).functor ≅
      (finDimCornerRightModEquivModReduced k U).functor ⋙ coindMod k hQ U := by
  let _ : FiniteDimensional k (pathAlgebra k Q) :=
    TauCeti.finiteDimensional_pathAlgebra_of_isAcyclic k Q hQ
  let he := isIdempotentElem_sigmaIdempotent k U
  let E_A := finDimRightModEquivModkQ k Q
  let E_B := finDimCornerRightModEquivModReduced k U
  let adj₁ := (finDimAlgResCoindAdjunction k he).comp E_B.toAdjunction
  let adj₂ := E_A.toAdjunction.comp (resCoindAdjunction k hQ U)
  let β : E_B.inverse ⋙ finDimAlgCoindMod k he ≅ coindMod k hQ U ⋙ E_A.inverse :=
    CategoryTheory.conjugateIsoEquiv adj₁ adj₂ (finDimAlgResModIsoResMod k U).symm
  exact
    (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight E_B.unitIso (finDimAlgCoindMod k he ⋙ E_A.functor) ≪≫
    Functor.associator E_B.functor E_B.inverse (finDimAlgCoindMod k he ⋙ E_A.functor) ≪≫
    Functor.isoWhiskerLeft E_B.functor
      ((Functor.associator E_B.inverse (finDimAlgCoindMod k he) E_A.functor).symm ≪≫
       Functor.isoWhiskerRight β E_A.functor ≪≫
       Functor.associator (coindMod k hQ U) E_A.inverse E_A.functor ≪≫
       Functor.isoWhiskerLeft (coindMod k hQ U) E_A.counitIso ≪≫
       Functor.rightUnitor (coindMod k hQ U))

/-- The algebraic sheaf subcategory $\mathrm{Sh}_k \subseteq \mathrm{mod}\text{-}A$ of
finite-dimensional right modules over $A = kQ$ whose corresponding quiver representations satisfy
$M(w) \xrightarrow{\sim} \bigoplus_{a : v \to w} M(v)$ for all $w \notin \Sigma$
(Proposition 6.8, lines 911–914). -/
def AlgSheafSubcat (U : Set Q) : ObjectProperty (FinDimRightMod k (pathAlgebra k Q)) :=
  fun M ↦ SheafSubcat k Q U ((finDimRightModEquivModkQ k Q).functor.obj M)

theorem algSheafSubcat_finDimAlgCoindMod [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (N : FinDimRightMod k (isIdempotentElem_sigmaIdempotent k U).Corner) :
    let _ : FiniteDimensional k (pathAlgebra k Q) :=
      TauCeti.finiteDimensional_pathAlgebra_of_isAcyclic k Q hQ
    AlgSheafSubcat k U ((finDimAlgCoindMod k (isIdempotentElem_sigmaIdempotent k U)).obj N) := by
  let _ : FiniteDimensional k (pathAlgebra k Q) :=
    TauCeti.finiteDimensional_pathAlgebra_of_isAcyclic k Q hQ
  have hsh : SheafSubcat k Q U
      ((coindMod k hQ U).obj ((finDimCornerRightModEquivModReduced k U).functor.obj N)) :=
    sheafSubcat_coindMod k hQ U _
  exact (SheafSubcat k Q U).prop_of_iso
    ((finDimAlgCoindModIsoCoindMod k hQ U).symm.app N) hsh

/-- The unit of the algebraic adjunction $i^* = (-)e \dashv \mathrm{Hom}_B(Ae, -) = i_*$ is an
isomorphism at $M \in \mathrm{mod}\text{-}A$ iff $M \in \mathrm{Sh}_k$ (Proposition 6.8). -/
theorem isIso_finDimAlgResCoindUnit_iff_algSheafSubcat [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : Quiver.IsAcyclic Q) (U : Set Q) (M : FinDimRightMod k (pathAlgebra k Q)) :
    let _ : FiniteDimensional k (pathAlgebra k Q) :=
      TauCeti.finiteDimensional_pathAlgebra_of_isAcyclic k Q hQ
    IsIso ((finDimAlgResCoindAdjunction k (isIdempotentElem_sigmaIdempotent k U)).unit.app M) ↔
      AlgSheafSubcat k U M := by
  dsimp only
  let _ : FiniteDimensional k (pathAlgebra k Q) :=
    TauCeti.finiteDimensional_pathAlgebra_of_isAcyclic k Q hQ
  let he := isIdempotentElem_sigmaIdempotent k U
  let E_A := finDimRightModEquivModkQ k Q
  let E_B := finDimCornerRightModEquivModReduced k U
  let adj₁ := (finDimAlgResCoindAdjunction k he).comp E_B.toAdjunction
  let adj₂ := E_A.toAdjunction.comp (resCoindAdjunction k hQ U)
  let α := (finDimAlgResModIsoResMod k U).inv
  have hmate := CategoryTheory.unit_conjugateEquiv adj₁ adj₂ α M
  have hIso₁ : IsIso ((finDimAlgResCoindAdjunction k he).unit.app M) ↔ IsIso (adj₁.unit.app M) :=
    ⟨fun h ↦ by
      have _ := h
      dsimp only [adj₁]
      rw [Adjunction.comp_unit_app]
      infer_instance,
     fun h ↦ by
      dsimp only [adj₁] at h
      rw [Adjunction.comp_unit_app] at h
      have _ := h
      have _ : IsIso ((finDimAlgCoindMod k he).map
          (E_B.toAdjunction.unit.app ((finDimAlgResMod k he).obj M))) := inferInstance
      exact IsIso.of_isIso_comp_right ((finDimAlgResCoindAdjunction k he).unit.app M)
        ((finDimAlgCoindMod k he).map
          (E_B.toAdjunction.unit.app ((finDimAlgResMod k he).obj M)))⟩
  have hIso₂ : IsIso (adj₂.unit.app M) ↔
      IsIso ((resCoindUnit k hQ U).app (E_A.functor.obj M)) :=
    ⟨fun h ↦ by
      dsimp only [adj₂] at h
      rw [Adjunction.comp_unit_app] at h
      have _ := h
      have _ : IsIso (E_A.inverse.map
          ((resCoindAdjunction k hQ U).unit.app (E_A.functor.obj M))) :=
        IsIso.of_isIso_comp_left (E_A.toAdjunction.unit.app M)
          (E_A.inverse.map ((resCoindAdjunction k hQ U).unit.app (E_A.functor.obj M)))
      exact isIso_of_reflects_iso
        ((resCoindAdjunction k hQ U).unit.app (E_A.functor.obj M)) E_A.inverse,
     fun h ↦ by
      have _ : IsIso ((resCoindAdjunction k hQ U).unit.app (E_A.functor.obj M)) := h
      dsimp only [adj₂]
      rw [Adjunction.comp_unit_app]
      infer_instance⟩
  have hIso12 : IsIso (adj₁.unit.app M) ↔ IsIso (adj₂.unit.app M) :=
    ⟨fun h ↦ by
      have _ := h
      have _ : IsIso (adj₂.unit.app M ≫ (coindMod k hQ U ⋙ E_A.inverse).map (α.app M)) :=
        hmate ▸ inferInstance
      exact IsIso.of_isIso_comp_right (adj₂.unit.app M)
        ((coindMod k hQ U ⋙ E_A.inverse).map (α.app M)),
     fun h ↦ by
      have _ := h
      have _ : IsIso (adj₁.unit.app M ≫
          (CategoryTheory.conjugateEquiv adj₁ adj₂ α).app
            ((finDimAlgResMod k he ⋙ E_B.functor).obj M)) :=
        hmate.symm ▸ inferInstance
      exact IsIso.of_isIso_comp_right (adj₁.unit.app M)
        ((CategoryTheory.conjugateEquiv adj₁ adj₂ α).app
          ((finDimAlgResMod k he ⋙ E_B.functor).obj M))⟩
  rw [hIso₁, hIso12, hIso₂, isIso_resCoindUnit_iff_sheafSubcat k hQ U (E_A.functor.obj M)]
  rfl

/-- Proposition 6.8 on module categories (lines 911–920): restriction $i^* = (-)e$ gives
$\mathrm{Sh}_k \simeq \mathrm{mod}\text{-}B$ ($B = eAe \cong kQ_\Sigma$), realized by coinduction
$i_* = \mathrm{Hom}_B(Ae, -)$. -/
noncomputable def algSheafSubcatEquivFinDimRightModCorner [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    (AlgSheafSubcat k U).FullSubcategory ≌
      FinDimRightMod k (isIdempotentElem_sigmaIdempotent k U).Corner :=
  let _ : FiniteDimensional k (pathAlgebra k Q) :=
    TauCeti.finiteDimensional_pathAlgebra_of_isAcyclic k Q hQ
  let he := isIdempotentElem_sigmaIdempotent k U
  let adj := finDimAlgResCoindAdjunction k he
  CategoryTheory.Equivalence.mk
    (ObjectProperty.ι (AlgSheafSubcat k U) ⋙ finDimAlgResMod k he)
    (ObjectProperty.lift (AlgSheafSubcat k U) (finDimAlgCoindMod k he)
      (algSheafSubcat_finDimAlgCoindMod k hQ U))
    (NatIso.ofComponents
      (fun M ↦
        have hIso : IsIso (adj.unit.app M.obj) :=
          (isIso_finDimAlgResCoindUnit_iff_algSheafSubcat k hQ U M.obj).mpr M.property
        { hom := ObjectProperty.homMk (adj.unit.app M.obj)
          inv := ObjectProperty.homMk (@CategoryTheory.inv _ _ _ _ (adj.unit.app M.obj) hIso)
          hom_inv_id := (ObjectProperty.ι _).map_injective
            (@IsIso.hom_inv_id _ _ _ _ (adj.unit.app M.obj) hIso)
          inv_hom_id := (ObjectProperty.ι _).map_injective
            (@IsIso.inv_hom_id _ _ _ _ (adj.unit.app M.obj) hIso) })
      fun f ↦ (ObjectProperty.ι _).map_injective (adj.unit.naturality f.hom))
    (asIso adj.counit)

/-- Proposition 6.8 algebraic equivalence (lines
911–920): $\mathrm{Sh}_k \simeq \mathrm{mod}\text{-}kQ_\Sigma$ on right $A$-modules
`FinDimRightMod k (pathAlgebra k Q)`, realized via coinduction $i_* = \mathrm{Hom}_B(Ae, -)$ and
$B \cong kQ_\Sigma$. -/
noncomputable def algSheafSubcatEquivModReduced [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    (AlgSheafSubcat k U).FullSubcategory ≌ ModkQ k (ReducedQuiver Q U) :=
  (algSheafSubcatEquivFinDimRightModCorner k hQ U).trans
    (finDimCornerRightModEquivModReduced k U)

/-- Kernel of the algebraic restriction functor `finDimAlgResMod` ($i^* = (-)e$) on
$\mathrm{mod}\text{-}A$: `M : FinDimRightMod k (pathAlgebra k Q)` lies in the kernel of $i^*$ iff
$M$ is supported on $Q_0 \setminus \Sigma$ (Proposition 6.8, line 920). -/
theorem isZero_finDimAlgResMod_iff (U : Set Q)
    (M : FinDimRightMod k (pathAlgebra k Q)) :
    IsZero ((finDimAlgResMod k (isIdempotentElem_sigmaIdempotent k U)).obj M) ↔
      ModOff k Q U ((finDimRightModEquivModkQ k Q).functor.obj M) := by
  let E_B := finDimCornerRightModEquivModReduced k U
  rw [← isZero_resMod_iff k Q U ((finDimRightModEquivModkQ k Q).functor.obj M)]
  refine ⟨fun hz ↦ (Functor.map_isZero E_B.functor hz).of_iso
      ((finDimAlgResModIsoResMod k U).symm.app M), fun hz ↦ ?_⟩
  have hz' : IsZero (E_B.inverse.obj (E_B.functor.obj
      ((finDimAlgResMod k (isIdempotentElem_sigmaIdempotent k U)).obj M))) :=
    Functor.map_isZero E_B.inverse (hz.of_iso ((finDimAlgResModIsoResMod k U).app M))
  exact hz'.of_iso (E_B.unitIso.app _)

end AlgebraicBimoduleEquivalence

end Papers.arxiv_2510_23580
