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

public import Papers.arxiv_2510_23580.CornerAlgebra
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Localization.Adjunction
public import TauCeti.RepresentationTheory.Quiver.Representation.KrullSchmidt
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Classification
public import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Dimension
import Mathlib.Algebra.Module.Shrink
import TauCeti.RepresentationTheory.Quiver.Acyclic.PathAlgebra

/-!
# Section 6.6 (Part 2): Linear Sheaf Subcategories, Serre Quotients, and Projectives

This module completes Section 6.6 of arXiv:2510.23580 (Proposition 6.8 & Corollary 6.9):

* **Proposition 6.8**:
  - Linear one-step map `thetaLinear M w` and sheaf subcategory `SheafSubcat k Q U`
    ($\mathrm{Sh}_k = \mathcal{S}_\Sigma$);
  - Exact restriction functor `resMod` ($i^* = (-)e$) and fully faithful right adjoint coinduction
    `coindMod` ($i_* = \mathrm{Hom}_B(Ae, -)$), connected by `resCoindAdjunction`;
  - Equivalence `sheafSubcatEquivModReduced : (SheafSubcat k Q U).FullSubcategory ≌
    ModkQ k (ReducedQuiver Q U)` (with the explicit identification to `finDimAlgResMod` and
    `finDimAlgCoindMod` proved in `AlgebraicLinearPicture.lean`);
  - Serre class `ModOff k Q U` ($\mathrm{mod}_{Q_0 \setminus \Sigma}$), kernel identification
    `isZero_resMod_iff`, localization `resMod_isLocalization_serre`, and Serre quotient equivalence
    `modReducedEquivSerreQuotient`.
* **Corollary 6.9**:
  - Indecomposable projectives `indecProjMod` ($P_{Q_\Sigma}(u) = k\,C(-, u)|_\Sigma$) and unique
    classification `existsUnique_iso_indecProjMod`;
  - Krull–Schmidt decomposition of every projective object in $\mathrm{mod}\text{-}kQ_\Sigma$ as a
    finite biproduct (`projective_modReduced_iff_exists_biproduct`), together with the transported
    objects `sheafIndecProjMod` in $\mathcal{S}_\Sigma$ (whose intrinsic biproduct characterization
    is completed in `PerpendicularWide.lean` once $\mathcal{S}_\Sigma$ is shown to be abelian);
  - Heredity of $kQ_\Sigma$ and $B = eAe$ for arbitrary (not necessarily finite-dimensional) left
    and right modules (`hasProjectiveDimensionLT_two_reducedPathAlgebra`,
    `hasProjectiveDimensionLT_two_reducedPathAlgebra_right`,
    `hasProjectiveDimensionLT_two_cornerAlgebra_right`, `projective_of_mono_reducedPathAlgebra`),
    plus `hasProjectiveDimensionLT_two_modkQ` and `hasProjectiveDimensionLT_two_modReduced`.
-/

public section

namespace Papers.arxiv_2510_23580

open CategoryTheory CategoryTheory.Limits Opposite Quiver TauCeti
open scoped ModuleCat

universe u

/-! ### Part 3: Proposition 6.8 — Linear Sheaf Subcategory, Coinduction, and Serre Quotient -/

section LinearSheafHelpers

/-- Linear one-step map $\theta^M_w : M(w) \to \prod_{a : v \to w} M(v)$ assembled from the
structure maps of $M \in \mathrm{mod}\text{-}kQ$ (Proposition 6.8 & Lemma 7.1). -/
@[expose] def thetaLinear {k : Type u} [Field k] {Q : Type u} [Quiver.{u} Q]
    (M : ModkQ k Q) (w : Q) :
    M.eval w →ₗ[k] (∀ p : Σ v : Q, v ⟶ w, M.eval p.1) where
  toFun x p := (M.mapArrow p.2) x
  map_add' x y := funext fun p ↦ map_add (M.mapArrow p.2).hom x y
  map_smul' c x := funext fun p ↦ map_smul (M.mapArrow p.2).hom c x

/-- Finite-biproduct presentation $M(w) \to \bigoplus_{a : v \to w} M(v)$ of $\theta^M_w$ in
`ModuleCat k` when incoming arrows are finite. -/
noncomputable def thetaBiproductHom {k : Type u} [Field k] {Q : Type u} [Quiver.{u} Q]
    (M : ModkQ k Q) (w : Q) [Finite (Σ v : Q, v ⟶ w)] :
    M.eval w ⟶ ⨁ fun p : Σ v : Q, v ⟶ w ↦ M.eval p.1 :=
  biproduct.lift fun p ↦ M.mapArrow p.2

theorem isIso_thetaBiproductHom_iff_bijective_thetaLinear {k : Type u} [Field k]
    {Q : Type u} [Quiver.{u} Q] (M : ModkQ k Q) (w : Q) [Finite (Σ v : Q, v ⟶ w)] :
    IsIso (thetaBiproductHom M w) ↔ Function.Bijective (thetaLinear M w) := by
  let f : (Σ v : Q, v ⟶ w) → ModuleCat.{u} k := fun p ↦ M.eval p.1
  let isoPi : (⨁ f) ≅ ModuleCat.of k (∀ p : Σ v : Q, v ⟶ w, M.eval p.1) :=
    IsLimit.conePointUniqueUpToIso (biproduct.isLimit f)
      (ModuleCat.HasLimit.productLimitCone f).isLimit
  have hcomp : thetaBiproductHom M w ≫ isoPi.hom = ModuleCat.ofHom (thetaLinear M w) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun p ↦ ?_)
    change (thetaBiproductHom M w ≫ biproduct.π f p) x = (M.mapArrow p.2) x
    rw [thetaBiproductHom, biproduct.lift_π]
  have hiso_iff : IsIso (thetaBiproductHom M w) ↔ IsIso (thetaBiproductHom M w ≫ isoPi.hom) :=
    ⟨fun _ ↦ inferInstance, fun h ↦ by
      have _ := h
      have h' : IsIso ((thetaBiproductHom M w ≫ isoPi.hom) ≫ isoPi.inv) := inferInstance
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'⟩
  rw [hiso_iff, hcomp, ConcreteCategory.isIso_iff_bijective]
  rfl

/-- Underlying set-valued presheaf `(Paths Q)ᵒᵖ ⥤ Type u` of $M \in \mathrm{mod}\text{-}kQ$. -/
def toTypePresheaf {k : Type u} [Field k] {Q : Type u} [Quiver.{u} Q]
    (M : ModkQ k Q) : (Paths Q)ᵒᵖ ⥤ Type u where
  obj op_z := M.eval (toVertex op_z.unop)
  map {op_w op_z} f := TypeCat.ofHom fun x ↦ M.mapPath (homToPath f.unop) x
  map_id op_z := by
    ext x
    change M.mapPath (homToPath (𝟙 op_z.unop)) x = x
    rw [homToPath_id, ModkQ.mapPath_nil]
    rfl
  map_comp {op_w op_y op_z} f g := by
    ext x
    change M.mapPath (homToPath (g.unop ≫ f.unop)) x =
      M.mapPath (homToPath g.unop) (M.mapPath (homToPath f.unop) x)
    rw [homToPath_comp, ModkQ.mapPath_comp]
    rfl

/-- Functor `Paths (ReducedQuiver Q U)ᵒᵖ ⥤ Paths Qᵒᵖ` expanding opposite reduced paths. -/
@[expose] def reducedOpToPaths (Q : Type u) [Quiver.{u} Q] (U : Set Q) :
    Paths (ReducedQuiver Q U)ᵒᵖ ⥤ Paths Qᵒᵖ where
  obj x := ofVertex (op (toVertex x).unop.val)
  map {x y} f := pathToHom (R := Qᵒᵖ) (pathOp (expandReducedPath (pathUnop (homToPath f))))
  map_id x := by
    rw [homToPath_id]
    exact pathToHom_nil (op (toVertex x).unop.val)
  map_comp {x y z} f g := by
    rw [homToPath_comp, pathUnop_comp, expandReducedPath_comp, pathOp_comp, pathToHom_comp]

/-- Coinduction transition linear map on
$\prod_{t \in \mathrm{TailTo}(Q, \Sigma, w)} N(t.\mathrm{src})$ induced by a path $p : w_2 \to w_1$
in $Q$. -/
noncomputable def coindStepLinear {k : Type u} [Field k] {Q : Type u} [Quiver.{u} Q]
    (U : Set Q) (N : QuiverRep.{u, u, u, u} k (ReducedQuiver Q U)ᵒᵖ)
    {w₁ w₂ : Q} (p : Path w₂ w₁) :
    (∀ t : TailTo Q U w₁, N.obj (ofVertex (op t.src))) →ₗ[k]
      (∀ t : TailTo Q U w₂, N.obj (ofVertex (op t.src))) where
  toFun y tz :=
    let st := extendStep U tz p
    N.map (pathToHom (R := (ReducedQuiver Q U)ᵒᵖ) (pathOp st.2)) (y st.1)
  map_add' y₁ y₂ := funext fun tz ↦ by
    let st := extendStep U tz p
    exact map_add (N.map (pathToHom (R := (ReducedQuiver Q U)ᵒᵖ) (pathOp st.2))).hom
      (y₁ st.1) (y₂ st.1)
  map_smul' c y := funext fun tz ↦ by
    let st := extendStep U tz p
    exact map_smul (N.map (pathToHom (R := (ReducedQuiver Q U)ᵒᵖ) (pathOp st.2))).hom
      c (y st.1)

theorem finite_tailTo {Q : Type u} [Quiver.{u} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : Quiver.IsAcyclic Q) (U : Set Q) (w : Q) : Finite (TailTo Q U w) := by
  have _ : ∀ u : ReducedQuiver Q U, Finite (Path u.val w) :=
    fun u ↦ finite_path_of_isAcyclic hQ u.val w
  exact Finite.of_injective
    (fun t : TailTo Q U w ↦ (⟨t.src, t.path⟩ : Σ u : ReducedQuiver Q U, Path u.val w))
    fun t₁ t₂ h ↦ by
      rcases t₁ with ⟨u₁, p₁, hd₁⟩
      rcases t₂ with ⟨u₂, p₂, hd₂⟩
      dsimp only at h
      injection h with hu hp
      subst hu
      have hp' : p₁ = p₂ := eq_of_heq hp
      subst hp'
      rfl

end LinearSheafHelpers

section LinearSheafAndSerreQuotient

variable (k : Type u) [Field k] (Q : Type u) [Quiver.{u} Q]

/-- The $k$-linear sheaf subcategory $\mathrm{Sh}_k = \mathcal{S}_\Sigma \subseteq
\mathrm{mod}\text{-}kQ$ consisting of representations $M$ for which $\theta^M_w$ is bijective for
every $w \notin \Sigma$ (Proposition 6.8, lines 911–914; Section 7, line
1009). -/
@[expose] def SheafSubcat (U : Set Q) : ObjectProperty (ModkQ k Q) :=
  fun M ↦ ∀ w ∉ U, Function.Bijective (thetaLinear M w)

instance instIsClosedUnderIsomorphismsSheafSubcat (U : Set Q) :
    (SheafSubcat k Q U).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM w hw := by
    let e_v (v : Q) : M.eval v ≃ₗ[k] N.eval v :=
      (((CategoryTheory.evaluation _ _).obj (ofVertex (op v))).mapIso
        ((ObjectProperty.ι _).mapIso e)).toLinearEquiv
    let e_pi : (∀ p : Σ v : Q, v ⟶ w, M.eval p.1) ≃ₗ[k] (∀ p : Σ v : Q, v ⟶ w, N.eval p.1) :=
      LinearEquiv.piCongrRight fun p ↦ e_v p.1
    have hcomm : ⇑e_pi ∘ ⇑(thetaLinear M w) = ⇑(thetaLinear N w) ∘ ⇑(e_v w) := by
      funext x p
      exact LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (ModkQ.appHom_naturality_path e.hom p.2.toPath)) x
    have hbij : Function.Bijective (⇑(thetaLinear N w) ∘ ⇑(e_v w)) := by
      rw [← hcomm]
      exact e_pi.bijective.comp (hM w hw)
    have hN : ⇑(thetaLinear N w) = (⇑(thetaLinear N w) ∘ ⇑(e_v w)) ∘ ⇑(e_v w).symm := by
      funext y
      simp
    rw [hN]
    exact hbij.comp (e_v w).symm.bijective

theorem sheafSubcat_iff_isSheaf_toTypePresheaf [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (M : ModkQ k Q) :
    SheafSubcat k Q U M ↔ Presieve.IsSheaf (subcatTopology hQ U) (toTypePresheaf M) := by
  rw [isSheaf_subcatTopology_iff_unrolled hQ U (toTypePresheaf M),
    unrolled_bijective_iff_thetaSet_bijective hQ U (toTypePresheaf M)]
  refine forall₂_congr fun w _ ↦ ?_
  have heq : thetaSet (toTypePresheaf M) w = ⇑(thetaLinear M w) := by
    funext x ⟨v, a⟩
    change M.mapPath (homToPath ((Paths.of Q).map a)) x = (M.mapArrow a) x
    have hp : homToPath ((Paths.of Q).map a) = a.toPath := rfl
    rw [hp]
    rfl
  rw [heq]
  exact Iff.rfl

/-- Ambient restriction functor on `QuiverRep`. -/
@[expose] def resRep (U : Set Q) :
    QuiverRep.{u, u, u, u} k Qᵒᵖ ⥤ QuiverRep.{u, u, u, u} k (ReducedQuiver Q U)ᵒᵖ :=
  (Functor.whiskeringLeft _ _ _).obj (reducedOpToPaths Q U)

instance instPreservesFiniteLimitsResRep (U : Set Q) :
    PreservesFiniteLimits (resRep k Q U) :=
  inferInstanceAs
    (PreservesFiniteLimits ((Functor.whiskeringLeft _ _ _).obj (reducedOpToPaths Q U)))

instance instPreservesFiniteColimitsResRep (U : Set Q) :
    PreservesFiniteColimits (resRep k Q U) :=
  inferInstanceAs
    (PreservesFiniteColimits ((Functor.whiskeringLeft _ _ _).obj (reducedOpToPaths Q U)))

/-- Restriction functor $i^* = (-)e : \mathrm{mod}\text{-}kQ \to \mathrm{mod}\text{-}kQ_\Sigma$
(Proposition 6.8, lines 914–920). -/
@[expose] noncomputable def resMod (U : Set Q) :
    ModkQ k Q ⥤ ModkQ k (ReducedQuiver Q U) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ resRep k Q U) fun M ↦
    TauCeti.isFinDim_iff.mpr fun x ↦
      TauCeti.isFinDim_iff.mp M.property (ofVertex (op (toVertex x).unop.val))

instance instAdditiveResMod (U : Set Q) : (resMod k Q U).Additive where
  map_add := by
    intro M N f g
    apply (ObjectProperty.ι _).map_injective
    ext x v
    rfl

instance instLinearResMod (U : Set Q) : (resMod k Q U).Linear k where
  map_smul := by
    intro M N f c
    apply (ObjectProperty.ι _).map_injective
    ext x v
    rfl

/-- Exactness of $i^* = (-)e$ (Proposition 6.8, line 920): `resMod` preserves finite limits. -/
instance instPreservesFiniteLimitsResMod (U : Set Q) :
    PreservesFiniteLimits (resMod k Q U) := by
  have _ : PreservesFiniteLimits (resMod k Q U ⋙ ObjectProperty.ι _) :=
    comp_preservesFiniteLimits (ObjectProperty.ι _) (resRep k Q U)
  exact preservesFiniteLimits_of_reflects_of_preserves (resMod k Q U) (ObjectProperty.ι _)

/-- Exactness of $i^* = (-)e$ (Proposition 6.8, line 920): `resMod` preserves finite colimits. -/
instance instPreservesFiniteColimitsResMod (U : Set Q) :
    PreservesFiniteColimits (resMod k Q U) := by
  have _ : PreservesFiniteColimits (resMod k Q U ⋙ ObjectProperty.ι _) :=
    comp_preservesFiniteColimits (ObjectProperty.ι _) (resRep k Q U)
  exact preservesFiniteColimits_of_reflects_of_preserves (resMod k Q U) (ObjectProperty.ι _)

/-- Ambient coinduction functor $\mathrm{Hom}_B(Ae, -)$ on `QuiverRep`. -/
@[expose] noncomputable def coindRep (U : Set Q) :
    QuiverRep.{u, u, u, u} k (ReducedQuiver Q U)ᵒᵖ ⥤ QuiverRep.{u, u, u, u} k Qᵒᵖ where
  obj N :=
    { obj z := ModuleCat.of k (∀ t : TailTo Q U (toVertex z).unop, N.obj (ofVertex (op t.src)))
      map {z₁ z₂} f := ModuleCat.ofHom (coindStepLinear U N (pathUnop (homToPath f)))
      map_id z := by
        ext y t
        change N.map (pathToHom (R := (ReducedQuiver Q U)ᵒᵖ)
          (pathOp (extendStep U t (pathUnop (homToPath (𝟙 z)))).2))
          (y (extendStep U t (pathUnop (homToPath (𝟙 z)))).1) = y t
        rw [homToPath_id, pathUnop_nil, extendStep_nil, pathOp_nil, pathToHom_nil, N.map_id]
        rfl
      map_comp {z₁ z₂ z₃} f g := by
        ext y tz
        change N.map (pathToHom (R := (ReducedQuiver Q U)ᵒᵖ)
            (pathOp (extendStep U tz (pathUnop (homToPath (f ≫ g)))).2))
            (y (extendStep U tz (pathUnop (homToPath (f ≫ g)))).1) =
          N.map (pathToHom (R := (ReducedQuiver Q U)ᵒᵖ)
            (pathOp (extendStep U tz (pathUnop (homToPath g))).2))
            (N.map (pathToHom (R := (ReducedQuiver Q U)ᵒᵖ)
              (pathOp (extendStep U (extendStep U tz (pathUnop (homToPath g))).1
                (pathUnop (homToPath f))).2))
              (y (extendStep U (extendStep U tz (pathUnop (homToPath g))).1
                (pathUnop (homToPath f))).1))
        rw [homToPath_comp, pathUnop_comp, extendStep_comp, pathOp_comp, pathToHom_comp, N.map_comp]
        rfl }
  map {N₁ N₂} η :=
    { app z := ModuleCat.ofHom
        { toFun := fun y t ↦ η.app (ofVertex (op t.src)) (y t)
          map_add' := fun y₁ y₂ ↦ funext fun t ↦ map_add (η.app _).hom (y₁ t) (y₂ t)
          map_smul' := fun c y ↦ funext fun t ↦ map_smul (η.app _).hom c (y t) }
      naturality {z₁ z₂} f := by
        ext y tz
        let st := extendStep U tz (pathUnop (homToPath f))
        exact ConcreteCategory.congr_hom
          (η.naturality (pathToHom (R := (ReducedQuiver Q U)ᵒᵖ) (pathOp st.2))) (y st.1) }
  map_id _ := by
    ext z y t
    rfl
  map_comp _ _ := by
    ext z y t
    rfl

end LinearSheafAndSerreQuotient

section CoindAndEquivalence

variable (k : Type u) [Field k]

/-- Coinduction functor $i_* = \mathrm{Hom}_B(Ae, -) : \mathrm{mod}\text{-}kQ_\Sigma \to
\mathrm{mod}\text{-}kQ$ (Proposition 6.8, lines 915–919). -/
@[expose] noncomputable def coindMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    ModkQ k (ReducedQuiver Q U) ⥤ ModkQ k Q :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ coindRep k Q U) fun N ↦
    TauCeti.isFinDim_iff.mpr fun z ↦ by
      let _ : Finite (TailTo Q U (toVertex z).unop) := finite_tailTo hQ U (toVertex z).unop
      have _ : ∀ t : TailTo Q U (toVertex z).unop,
          FiniteDimensional k (N.obj.obj (ofVertex (op t.src))) :=
        fun t ↦ TauCeti.isFinDim_iff.mp N.property (ofVertex (op t.src))
      exact inferInstanceAs
        (FiniteDimensional k (∀ t : TailTo Q U (toVertex z).unop, N.obj.obj (ofVertex (op t.src))))

instance instAdditiveCoindMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    (coindMod k hQ U).Additive where
  map_add := by
    intro N₁ N₂ f g
    apply (ObjectProperty.ι _).map_injective
    refine NatTrans.ext (funext fun z ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ funext fun t ↦ ?_))
    rfl

instance instLinearCoindMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    (coindMod k hQ U).Linear k where
  map_smul := by
    intro N₁ N₂ f c
    apply (ObjectProperty.ι _).map_injective
    refine NatTrans.ext (funext fun z ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ funext fun t ↦ ?_))
    rfl

/-- Natural isomorphism $i^* i_* \cong \mathbf{1}_{\mathrm{mod}\text{-}kQ_\Sigma}$. -/
noncomputable def coindResIso {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    coindMod k hQ U ⋙ resMod k Q U ≅ 𝟭 (ModkQ k (ReducedQuiver Q U)) :=
  NatIso.ofComponents
    (fun N ↦
      { hom := ObjectProperty.homMk
          { app x := ModuleCat.ofHom
              { toFun := fun y ↦
                  N.obj.map (ofVertexToHom (R := (ReducedQuiver Q U)ᵒᵖ)
                    (u := op (toVertex x).unop) (z := x) Path.nil)
                    (y (tailToOfMem (toVertex x).unop.prop))
                map_add' := fun y₁ y₂ ↦ map_add _ _ _
                map_smul' := fun c y ↦ map_smul _ _ _ }
            naturality {x₁ x₂} P := by
              refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
              let y_fun : ∀ t : TailTo Q U (toVertex x₁).unop.val,
                  N.obj.obj (ofVertex (op t.src)) := y
              let q_exp : Path (toVertex x₂).unop.val (toVertex x₁).unop.val :=
                pathUnop (homToPath ((reducedOpToPaths Q U).map P))
              have hq_exp : q_exp = expandReducedPath (pathUnop (homToPath P)) :=
                pathUnop_pathOp (expandReducedPath (pathUnop (homToPath P)))
              have hst :
                  extendStep U (tailToOfMem (toVertex x₂).unop.prop) q_exp =
                  ⟨tailToOfMem (toVertex x₁).unop.prop, pathUnop (homToPath P)⟩ := by
                rw [hq_exp]
                exact extendStep_of_mem_mem U (pathUnop (homToPath P))
              have hstep_val :
                  N.obj.map (pathToHom (R := (ReducedQuiver Q U)ᵒᵖ)
                    (pathOp (extendStep U (tailToOfMem (toVertex x₂).unop.prop) q_exp).2))
                    (y_fun (extendStep U (tailToOfMem (toVertex x₂).unop.prop) q_exp).1) =
                  N.obj.map (pathToHom (R := (ReducedQuiver Q U)ᵒᵖ) (homToPath P))
                    (y_fun (tailToOfMem (toVertex x₁).unop.prop)) := by
                rw [hst]
                exact congrArg
                  (fun q ↦ N.obj.map (pathToHom (R := (ReducedQuiver Q U)ᵒᵖ) q)
                    (y_fun (tailToOfMem (toVertex x₁).unop.prop)))
                  (pathOp_pathUnop (homToPath P))
              let g₁ : ofVertex (op (toVertex x₁).unop) ⟶ ofVertex (op (toVertex x₂).unop) :=
                pathToHom (R := (ReducedQuiver Q U)ᵒᵖ) (homToPath P)
              let g₂ : ofVertex (op (toVertex x₂).unop) ⟶ x₂ :=
                ofVertexToHom (u := op (toVertex x₂).unop) (z := x₂) Path.nil
              let h₁ : ofVertex (op (toVertex x₁).unop) ⟶ x₁ :=
                ofVertexToHom (u := op (toVertex x₁).unop) (z := x₁) Path.nil
              have hhom_eq : g₁ ≫ g₂ = h₁ ≫ P := by
                apply ofVertexHomToPath_injective
                change (homToPath P).comp Path.nil = Path.nil.comp (homToPath P)
                rw [Path.comp_nil, Path.nil_comp]
              let b₁ := y_fun (tailToOfMem (toVertex x₁).unop.prop)
              have hmid : N.obj.map g₂ (N.obj.map g₁ b₁) = N.obj.map P (N.obj.map h₁ b₁) := by
                have hl := ConcreteCategory.congr_hom (N.obj.map_comp g₁ g₂).symm b₁
                have hr := ConcreteCategory.congr_hom (N.obj.map_comp h₁ P).symm b₁
                exact hl.trans ((congrArg (fun g ↦ N.obj.map g b₁) hhom_eq).trans hr.symm)
              exact (congrArg (N.obj.map g₂) hstep_val).trans hmid }
        inv := ObjectProperty.homMk
          { app x := ModuleCat.ofHom
              { toFun := fun a t ↦
                  have ht_src : op t.src = toVertex x :=
                    (congrArg op
                      (congrArg TailTo.src (tailTo_eq_of_mem (toVertex x).unop.prop t))).trans
                      (Opposite.op_unop _)
                  N.obj.map (homToOfVertex (z := x) Path.nil ≫
                    eqToHom (congrArg ofVertex ht_src.symm)) a
                map_add' := fun a₁ a₂ ↦ funext fun t ↦ map_add _ a₁ a₂
                map_smul' := fun c a ↦ funext fun t ↦ map_smul _ c a }
            naturality {x₁ x₂} P := by
              refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ funext fun t ↦ ?_)
              have ht : t = tailToOfMem (toVertex x₂).unop.prop :=
                tailTo_eq_of_mem (toVertex x₂).unop.prop t
              subst ht
              let t₁ : TailTo Q U (toVertex x₁).unop.val := tailToOfMem (toVertex x₁).unop.prop
              let t₂ : TailTo Q U (toVertex x₂).unop.val := tailToOfMem (toVertex x₂).unop.prop
              let q_exp : Path (toVertex x₂).unop.val (toVertex x₁).unop.val :=
                pathUnop (homToPath ((reducedOpToPaths Q U).map P))
              have hq_exp : q_exp = expandReducedPath (pathUnop (homToPath P)) :=
                pathUnop_pathOp (expandReducedPath (pathUnop (homToPath P)))
              let k₁ : x₁ ⟶ ofVertex (op t₁.src) :=
                homToOfVertex (z := x₁) Path.nil ≫
                  eqToHom (congrArg ofVertex
                    (((congrArg op (congrArg TailTo.src
                      (tailTo_eq_of_mem (toVertex x₁).unop.prop t₁))).trans
                      (Opposite.op_unop _)).symm))
              let k₂ : x₂ ⟶ ofVertex (op t₂.src) :=
                homToOfVertex (z := x₂) Path.nil ≫
                  eqToHom (congrArg ofVertex
                    (((congrArg op (congrArg TailTo.src
                      (tailTo_eq_of_mem (toVertex x₂).unop.prop t₂))).trans
                      (Opposite.op_unop _)).symm))
              have hst : extendStep U t₂ q_exp = ⟨t₁, pathUnop (homToPath P)⟩ := by
                rw [hq_exp]
                exact extendStep_of_mem_mem U (pathUnop (homToPath P))
              have h_rhs :
                  N.obj.map (pathToHom (pathOp (extendStep U t₂ q_exp).2))
                    (N.obj.map (homToOfVertex (z := x₁) Path.nil ≫
                      eqToHom (congrArg ofVertex
                        (((congrArg op (congrArg TailTo.src
                          (tailTo_eq_of_mem (toVertex x₁).unop.prop
                            (extendStep U t₂ q_exp).1))).trans
                          (Opposite.op_unop _)).symm))) a) =
                  N.obj.map (pathToHom (homToPath P)) (N.obj.map k₁ a) := by
                rw [hst]
                exact congrArg (fun q ↦ N.obj.map (pathToHom q) (N.obj.map k₁ a))
                  (pathOp_pathUnop (homToPath P))
              have hmor : P ≫ k₂ = k₁ ≫ pathToHom (homToPath P) := by
                have hk₁ : k₁ = homToOfVertex (z := x₁) Path.nil :=
                  (congrArg (homToOfVertex (z := x₁) Path.nil ≫ ·) (eqToHom_refl _ _)).trans
                    (Category.comp_id _)
                have hk₂ : k₂ = homToOfVertex (z := x₂) Path.nil :=
                  (congrArg (homToOfVertex (z := x₂) Path.nil ≫ ·) (eqToHom_refl _ _)).trans
                    (Category.comp_id _)
                apply homToOfVertexPath_injective
                refine (congrArg homToOfVertexPath (congrArg (P ≫ ·) hk₂)).trans
                  (Eq.trans ?_
                    (congrArg homToOfVertexPath
                      (congrArg (· ≫ pathToHom (homToPath P)) hk₁)).symm)
                change (homToPath P).comp Path.nil = Path.nil.comp (homToPath P)
                rw [Path.comp_nil, Path.nil_comp]
              have hl := ConcreteCategory.congr_hom (N.obj.map_comp P k₂).symm a
              have hr := ConcreteCategory.congr_hom
                (N.obj.map_comp k₁ (pathToHom (homToPath P))).symm a
              exact hl.trans ((congrArg (fun g ↦ N.obj.map g a) hmor).trans
                (hr.symm.trans h_rhs.symm)) }
        hom_inv_id := by
          apply (ObjectProperty.ι _).map_injective
          refine NatTrans.ext (funext fun x ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦
            funext fun t ↦ ?_))
          have ht : t = tailToOfMem (toVertex x).unop.prop :=
            tailTo_eq_of_mem (toVertex x).unop.prop t
          subst ht
          let t₀ : TailTo Q U (toVertex x).unop.val := tailToOfMem (toVertex x).unop.prop
          let b₀ : N.obj.obj (ofVertex (op t₀.src)) := y t₀
          let m₁ : ofVertex (op (toVertex x).unop) ⟶ x :=
            ofVertexToHom (R := (ReducedQuiver Q U)ᵒᵖ)
              (u := op (toVertex x).unop) (z := x) Path.nil
          let m₂ : x ⟶ ofVertex (op t₀.src) :=
            homToOfVertex (z := x) Path.nil ≫
              eqToHom (congrArg ofVertex
                (((congrArg op (congrArg TailTo.src
                  (tailTo_eq_of_mem (toVertex x).unop.prop t₀))).trans
                  (Opposite.op_unop _)).symm))
          have htot : m₁ ≫ m₂ = 𝟙 (ofVertex (op t₀.src)) := by
            have hm₂ : m₂ = homToOfVertex (z := x) Path.nil :=
              (congrArg (homToOfVertex (z := x) Path.nil ≫ ·) (eqToHom_refl _ _)).trans
                (Category.comp_id _)
            exact (congrArg (m₁ ≫ ·) hm₂).trans (ofVertexToHom_nil_comp_homToOfVertex_nil x)
          exact (ConcreteCategory.congr_hom (N.obj.map_comp m₁ m₂).symm b₀).trans
            (ConcreteCategory.congr_hom (congrArg N.obj.map htot |>.trans (N.obj.map_id _)) b₀)
        inv_hom_id := by
          apply (ObjectProperty.ι _).map_injective
          refine NatTrans.ext (funext fun x ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_))
          let t₀ : TailTo Q U (toVertex x).unop.val := tailToOfMem (toVertex x).unop.prop
          let m₁ : x ⟶ ofVertex (op t₀.src) :=
            homToOfVertex (R := (ReducedQuiver Q U)ᵒᵖ) (z := x) Path.nil ≫
              eqToHom (congrArg ofVertex
                (((congrArg op (congrArg TailTo.src
                  (tailTo_eq_of_mem (toVertex x).unop.prop t₀))).trans
                  (Opposite.op_unop _)).symm))
          let m₂ : ofVertex (op (toVertex x).unop) ⟶ x :=
            ofVertexToHom (u := op (toVertex x).unop) (z := x) Path.nil
          have htot : m₁ ≫ m₂ = 𝟙 x := by
            have hm₁ : m₁ = homToOfVertex (z := x) Path.nil :=
              (congrArg (homToOfVertex (z := x) Path.nil ≫ ·) (eqToHom_refl _ _)).trans
                (Category.comp_id _)
            exact (congrArg (· ≫ m₂) hm₁).trans (homToOfVertex_nil_comp_ofVertexToHom_nil x)
          exact (ConcreteCategory.congr_hom (N.obj.map_comp m₁ m₂).symm a).trans
            (ConcreteCategory.congr_hom (congrArg N.obj.map htot |>.trans (N.obj.map_id _)) a) })
    fun {N₁ N₂} η ↦ by
      apply (ObjectProperty.ι _).map_injective
      refine NatTrans.ext (funext fun x ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_))
      exact (ConcreteCategory.congr_hom
        (η.hom.naturality (ofVertexToHom (u := op (toVertex x).unop) (z := x) Path.nil))
        (y (tailToOfMem (toVertex x).unop.prop))).symm

/-- Unit natural transformation $\eta : \mathbf{1} \to i_* i^*$ on `ModkQ k Q`. -/
@[expose] noncomputable def resCoindUnit {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    𝟭 (ModkQ k Q) ⟶ resMod k Q U ⋙ coindMod k hQ U where
  app M := ObjectProperty.homMk
    { app z := ModuleCat.ofHom
        { toFun := fun x t ↦
            M.obj.map (homToOfVertex (R := Qᵒᵖ) (z := z) Path.nil ≫
              pathToHom (pathOp t.path)) x
          map_add' := fun x₁ x₂ ↦ funext fun t ↦ map_add _ x₁ x₂
          map_smul' := fun c x ↦ funext fun t ↦ map_smul _ c x }
      naturality {z₁ z₂} f := by
        obtain ⟨w₁, rfl⟩ : ∃ w₁ : Q, ofVertex (op w₁) = z₁ :=
          ⟨(toVertex z₁).unop, (congrArg ofVertex (Opposite.op_unop _)).trans rfl⟩
        obtain ⟨w₂, rfl⟩ : ∃ w₂ : Q, ofVertex (op w₂) = z₂ :=
          ⟨(toVertex z₂).unop, (congrArg ofVertex (Opposite.op_unop _)).trans rfl⟩
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun tz ↦ ?_)
        let st := extendStep U tz (pathUnop (homToPath f))
        let g₂ : ofVertex (op w₂) ⟶ ofVertex (op tz.src.val) :=
          homToOfVertex (R := Qᵒᵖ) (z := ofVertex (op w₂)) Path.nil ≫ pathToHom (pathOp tz.path)
        let g₁ : ofVertex (op w₁) ⟶ ofVertex (op st.1.src.val) :=
          homToOfVertex (R := Qᵒᵖ) (z := ofVertex (op w₁)) Path.nil ≫
            pathToHom (pathOp st.1.path)
        let g_red' : ofVertex (op st.1.src.val) ⟶ ofVertex (op tz.src.val) :=
          (reducedOpToPaths Q U).map (pathToHom (R := (ReducedQuiver Q U)ᵒᵖ) (pathOp st.2))
        have hg_red : g_red' = pathToHom (R := Qᵒᵖ) (pathOp (expandReducedPath st.2)) :=
          congrArg (fun r ↦ pathToHom (R := Qᵒᵖ) (pathOp (expandReducedPath r)))
            (pathUnop_pathOp st.2)
        have hpath : f ≫ g₂ = g₁ ≫ g_red' := by
          rw [hg_red]
          apply ofVertexHomToPath_injective (R := Qᵒᵖ)
          have hspec : (expandReducedPath st.2).comp st.1.path =
              tz.path.comp (pathUnop (homToPath f)) :=
            extendStep_spec U tz (pathUnop (homToPath f))
          have hop := congrArg pathOp hspec
          rw [pathOp_comp, pathOp_comp, pathOp_pathUnop] at hop
          change (homToPath f).comp ((Path.nil : Path (op w₂) (op w₂)).comp (pathOp tz.path)) =
            ((Path.nil : Path (op w₁) (op w₁)).comp (pathOp st.1.path)).comp
              (pathOp (expandReducedPath st.2))
          rw [Path.nil_comp, Path.nil_comp]
          exact hop.symm
        have hl := ConcreteCategory.congr_hom (M.obj.map_comp f g₂).symm x
        have hr := ConcreteCategory.congr_hom (M.obj.map_comp g₁ g_red').symm x
        exact hl.trans ((congrArg (fun g ↦ M.obj.map g x) hpath).trans hr.symm) }
  naturality {M₁ M₂} α := by
    apply (ObjectProperty.ι _).map_injective
    refine NatTrans.ext (funext fun z ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun t ↦ ?_))
    exact (ConcreteCategory.congr_hom
      (α.hom.naturality (homToOfVertex (z := z) Path.nil ≫ pathToHom (pathOp t.path))) x).symm

/-- Proposition 6.8 adjunction (lines 916–920): restriction $i^* = (-)e$ is
left adjoint to coinduction $i_* = \mathrm{Hom}_B(Ae, -)$. -/
@[expose] noncomputable def resCoindAdjunction {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    resMod k Q U ⊣ coindMod k hQ U :=
  Adjunction.mkOfUnitCounit
    { unit := resCoindUnit k hQ U
      counit := (coindResIso k hQ U).hom
      left_triangle := by
        refine NatTrans.ext (funext fun M ↦ ?_)
        dsimp only [NatTrans.comp_app, NatTrans.id_app, Functor.whiskerRight_app,
          Functor.associator_hom_app, Functor.whiskerLeft_app]
        rw [Category.id_comp]
        apply (ObjectProperty.ι _).map_injective
        refine NatTrans.ext (funext fun x ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_))
        let u₀ : Qᵒᵖ := op (toVertex x).unop.val
        let a₀ : M.obj.obj (ofVertex u₀) := a
        let m₁ : ofVertex u₀ ⟶ ofVertex u₀ :=
          homToOfVertex (R := Qᵒᵖ) (z := ofVertex u₀) Path.nil ≫ pathToHom Path.nil
        let m₂ : ofVertex u₀ ⟶ ofVertex u₀ :=
          (reducedOpToPaths Q U).map
            (ofVertexToHom (u := op (toVertex x).unop) (z := x) Path.nil)
        have htot : m₁ ≫ m₂ = 𝟙 (ofVertex u₀) := by
          apply ofVertexHomToPath_injective (R := Qᵒᵖ)
          change ((Path.nil : Path u₀ u₀).comp Path.nil).comp Path.nil = Path.nil
          simp
        exact (ConcreteCategory.congr_hom (M.obj.map_comp m₁ m₂).symm a₀).trans
          (ConcreteCategory.congr_hom (congrArg M.obj.map htot |>.trans (M.obj.map_id _)) a₀)
      right_triangle := by
        refine NatTrans.ext (funext fun N ↦ ?_)
        dsimp only [NatTrans.comp_app, NatTrans.id_app, Functor.whiskerLeft_app,
          Functor.associator_inv_app, Functor.whiskerRight_app]
        rw [Category.id_comp]
        apply (ObjectProperty.ι _).map_injective
        refine NatTrans.ext (funext fun z ↦ ?_)
        obtain ⟨w, rfl⟩ : ∃ w : Q, ofVertex (op w) = z :=
          ⟨(toVertex z).unop, (congrArg ofVertex (Opposite.op_unop _)).trans rfl⟩
        refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ funext fun tv ↦ ?_)
        let y_fun : ∀ t : TailTo Q U w, N.obj.obj (ofVertex (op t.src)) := y
        let tv' : TailTo Q U w := tv
        have hst : extendStep U (tailToOfMem tv'.src.prop) tv'.path = ⟨tv', Path.nil⟩ :=
          extendStep_tailToOfMem U tv'
        let p_in : Path tv'.src.val w :=
          pathUnop (homToPath (homToOfVertex (R := Qᵒᵖ) (z := ofVertex (op w)) Path.nil ≫
            pathToHom (pathOp tv'.path)))
        have hpath_unop : p_in = tv'.path :=
          (congrArg pathUnop (Path.nil_comp (pathOp tv'.path))).trans (pathUnop_pathOp tv'.path)
        have hstep_val :
            N.obj.map (pathToHom (R := (ReducedQuiver Q U)ᵒᵖ)
              (pathOp (extendStep U (tailToOfMem tv'.src.prop) p_in).2))
              (y_fun (extendStep U (tailToOfMem tv'.src.prop) p_in).1) =
            N.obj.map (pathToHom Path.nil) (y_fun tv') := by
          rw [hpath_unop, hst]
          rfl
        let n₁ : ofVertex (op tv'.src) ⟶ ofVertex (op tv'.src) := pathToHom Path.nil
        let n₂ : ofVertex (op (toVertex (ofVertex (op tv'.src))).unop) ⟶ ofVertex (op tv'.src) :=
          ofVertexToHom (u := op (toVertex (ofVertex (op tv'.src))).unop)
            (z := ofVertex (op tv'.src)) Path.nil
        have htot : n₁ ≫ n₂ = 𝟙 (ofVertex (op tv'.src)) := by
          apply ofVertexHomToPath_injective
          change (Path.nil : Path (op tv'.src) (op tv'.src)).comp Path.nil = Path.nil
          simp
        have hfin : N.obj.map n₂ (N.obj.map n₁ (y_fun tv')) = y_fun tv' :=
          (ConcreteCategory.congr_hom (N.obj.map_comp n₁ n₂).symm (y_fun tv')).trans
            (ConcreteCategory.congr_hom (congrArg N.obj.map htot |>.trans (N.obj.map_id _))
              (y_fun tv'))
        exact (congrArg (N.obj.map n₂) hstep_val).trans hfin }

instance instIsIsoResCoindCounit {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    IsIso (resCoindAdjunction k hQ U).counit := by
  rw [resCoindAdjunction, Adjunction.mkOfUnitCounit_counit]
  infer_instance

/-- Coinduction $i_*$ is fully faithful. -/
noncomputable def coindModFullyFaithful {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    (coindMod k hQ U).FullyFaithful :=
  (resCoindAdjunction k hQ U).fullyFaithfulROfIsIsoCounit

instance instFullCoindMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    (coindMod k hQ U).Full :=
  (coindModFullyFaithful k hQ U).full

instance instFaithfulCoindMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    (coindMod k hQ U).Faithful :=
  (coindModFullyFaithful k hQ U).faithful

/-- Unit isomorphism criterion: `(resCoindUnit k hQ U).app M` is an isomorphism in `ModkQ k Q` iff
$M \in \mathrm{Sh}_k = \mathcal{S}_\Sigma$. -/
theorem isIso_resCoindUnit_iff_sheafSubcat {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) (M : ModkQ k Q) :
    IsIso ((resCoindUnit k hQ U).app M) ↔ SheafSubcat k Q U M := by
  rw [sheafSubcat_iff_isSheaf_toTypePresheaf k Q hQ U M,
    ← isIso_unit_iff_isSheaf_subcatTopology hQ U (toTypePresheaf M),
    NatTrans.isIso_iff_isIso_app]
  have hiso_mod :
      IsIso ((resCoindUnit k hQ U).app M) ↔
        ∀ w : Q, IsIso (((resCoindUnit k hQ U).app M).hom.app (ofVertex (op w))) := by
    constructor
    · intro h w
      have _ := h
      have _ : IsIso ((ObjectProperty.ι _).map ((resCoindUnit k hQ U).app M)) := inferInstance
      exact NatIso.isIso_app_of_isIso _ (ofVertex (op w))
    · intro h
      have _ : ∀ z : Paths Qᵒᵖ,
          IsIso (((ObjectProperty.ι _).map ((resCoindUnit k hQ U).app M)).app z) := by
        intro z
        have hz : z = ofVertex (op (toVertex z).unop) := by
          rw [Opposite.op_unop]
          rfl
        rw [hz]
        exact h (toVertex z).unop
      have _ : IsIso ((ObjectProperty.ι _).map ((resCoindUnit k hQ U).app M)) :=
        NatIso.isIso_of_isIso_app _
      exact isIso_of_fully_faithful (ObjectProperty.ι _) ((resCoindUnit k hQ U).app M)
  rw [hiso_mod]
  have hfun : ∀ w : Q,
      ⇑(((restrictExtendUnit.{u, u, u} Q U).app (toTypePresheaf M)).app (op (ofVertex w))) =
        ⇑(((resCoindUnit k hQ U).app M).hom.app (ofVertex (op w))) := fun w ↦ by
    funext x t
    have hmor :
        pathToHom (R := Qᵒᵖ)
          (pathOp (homToPath (ofVertexToHom (u := t.src.val) (z := ofVertex w) t.path))) =
        homToOfVertex (R := Qᵒᵖ) (z := ofVertex (op w)) Path.nil ≫ pathToHom (pathOp t.path) :=
      ofVertexHomToPath_injective (Path.nil_comp (pathOp t.path)).symm
    exact congrArg (fun g ↦ M.obj.map g x) hmor
  constructor
  · intro h op_v
    let w := toVertex op_v.unop
    have hv : op_v = op (ofVertex w) := rfl
    rw [hv, isIso_iff_bijective]
    have hbij : Function.Bijective (((resCoindUnit k hQ U).app M).hom.app (ofVertex (op w))) :=
      (ConcreteCategory.isIso_iff_bijective _).mp (h w)
    rwa [hfun w]
  · intro h w
    rw [ConcreteCategory.isIso_iff_bijective]
    have hbij : Function.Bijective
        (((restrictExtendUnit.{u, u, u} Q U).app (toTypePresheaf M)).app (op (ofVertex w))) :=
      (isIso_iff_bijective _).mp (h (op (ofVertex w)))
    rwa [← hfun w]

/-- Coinduction lands in the sheaf subcategory $\mathrm{Sh}_k = \mathcal{S}_\Sigma$. -/
theorem sheafSubcat_coindMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (N : ModkQ k (ReducedQuiver Q U)) :
    SheafSubcat k Q U ((coindMod k hQ U).obj N) := by
  rw [← isIso_resCoindUnit_iff_sheafSubcat k hQ U]
  have hrt := (resCoindAdjunction k hQ U).right_triangle_components N
  rw [resCoindAdjunction, Adjunction.mkOfUnitCounit_unit, Adjunction.mkOfUnitCounit_counit] at hrt
  dsimp only at hrt
  have _ : IsIso ((resCoindUnit k hQ U).app ((coindMod k hQ U).obj N) ≫
      (coindMod k hQ U).map ((coindResIso k hQ U).hom.app N)) :=
    hrt.symm ▸ inferInstanceAs (IsIso (𝟙 ((coindMod k hQ U).obj N)))
  exact IsIso.of_isIso_comp_right
    ((resCoindUnit k hQ U).app ((coindMod k hQ U).obj N))
    ((coindMod k hQ U).map ((coindResIso k hQ U).hom.app N))

/-- Proposition 6.8, sheaf equivalence (lines 914–919):
restriction $i^*$ and coinduction $i_*$ restrict to an equivalence of categories
$\mathrm{Sh}_k \simeq \mathrm{mod}\text{-}kQ_\Sigma$. -/
@[expose] noncomputable def sheafSubcatEquivModReduced {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    (SheafSubcat k Q U).FullSubcategory ≌ ModkQ k (ReducedQuiver Q U) :=
  CategoryTheory.Equivalence.mk
    (ObjectProperty.ι (SheafSubcat k Q U) ⋙ resMod k Q U)
    (ObjectProperty.lift (SheafSubcat k Q U) (coindMod k hQ U) (sheafSubcat_coindMod k hQ U))
    (NatIso.ofComponents
      (fun M ↦
        have hIso : IsIso ((resCoindUnit k hQ U).app M.obj) :=
          (isIso_resCoindUnit_iff_sheafSubcat k hQ U M.obj).mpr M.property
        { hom := ObjectProperty.homMk ((resCoindUnit k hQ U).app M.obj)
          inv := ObjectProperty.homMk
            (@CategoryTheory.inv _ _ _ _ ((resCoindUnit k hQ U).app M.obj) hIso)
          hom_inv_id := (ObjectProperty.ι _).map_injective
            (@IsIso.hom_inv_id _ _ _ _ ((resCoindUnit k hQ U).app M.obj) hIso)
          inv_hom_id := (ObjectProperty.ι _).map_injective
            (@IsIso.inv_hom_id _ _ _ _ ((resCoindUnit k hQ U).app M.obj) hIso) })
      fun f ↦ (ObjectProperty.ι _).map_injective ((resCoindUnit k hQ U).naturality f.hom))
    (coindResIso k hQ U)

instance instAdditiveSheafSubcatEquivFunctor {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    (sheafSubcatEquivModReduced k hQ U).functor.Additive :=
  inferInstanceAs ((ObjectProperty.ι (SheafSubcat k Q U) ⋙ resMod k Q U).Additive)

instance instLinearSheafSubcatEquivFunctor {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    (sheafSubcatEquivModReduced k hQ U).functor.Linear k where
  map_smul {X Y} f c := by
    apply (ObjectProperty.ι _).map_injective
    ext x v
    rfl

end CoindAndEquivalence

section SerreLocalization

variable (k : Type u) [Field k] (Q : Type u) [Quiver.{u} Q]

/-- Subcategory $\mathrm{mod}_{Q_0 \setminus \Sigma}$ of representations supported off $\Sigma$,
i.e. vanishing at every $u \in \Sigma$ (Proposition 6.8, lines 920–925). -/
@[expose] def ModOff (U : Set Q) : ObjectProperty (ModkQ k Q) :=
  fun M ↦ ∀ u ∈ U, IsZero (M.eval u)

/-- Kernel identification of $i^* = (-)e$ (Proposition 6.8, line 920): `(resMod k Q U).obj M` is
zero iff $M$ is supported on $Q_0 \setminus \Sigma$. -/
theorem isZero_resMod_iff (U : Set Q) (M : ModkQ k Q) :
    IsZero ((resMod k Q U).obj M) ↔ ModOff k Q U M := by
  constructor
  · intro hz u hu
    have hz' : IsZero (((resMod k Q U).obj M).obj) :=
      Functor.map_isZero (ObjectProperty.ι _) hz
    exact hz'.obj (ofVertex (op (⟨u, hu⟩ : ReducedQuiver Q U)))
  · intro hM
    rw [IsZero.iff_id_eq_zero]
    apply (ObjectProperty.ι _).map_injective
    refine NatTrans.ext (funext fun x ↦ ?_)
    exact (hM (toVertex x).unop.val (toVertex x).unop.prop).eq_of_src _ _

theorem modOff_eq_inverseImage_isZero (U : Set Q) :
    ModOff k Q U =
      ObjectProperty.inverseImage (IsZero (C := ModkQ k (ReducedQuiver Q U))) (resMod k Q U) := by
  ext M
  exact (isZero_resMod_iff k Q U M).symm

/-- `ModOff k Q U` ($\mathrm{mod}_{Q_0 \setminus \Sigma}$) is a Serre class in `ModkQ k Q`. -/
instance instIsSerreClassModOff (U : Set Q) : (ModOff k Q U).IsSerreClass := by
  rw [modOff_eq_inverseImage_isZero k Q U]
  infer_instance

/-- Morphisms inverted by $i^* = \mathrm{resMod}$ are precisely the isomorphisms modulo the Serre
class $\mathrm{mod}_{Q_0 \setminus \Sigma}$. -/
theorem inverseImage_isomorphisms_resMod_eq_isoModSerre (U : Set Q) :
    (MorphismProperty.isomorphisms (ModkQ k (ReducedQuiver Q U))).inverseImage (resMod k Q U) =
      (ModOff k Q U).isoModSerre := by
  ext M N f
  change IsIso ((resMod k Q U).map f) ↔
    ModOff k Q U (kernel f) ∧ ModOff k Q U (cokernel f)
  rw [← isZero_resMod_iff k Q U (kernel f), ← isZero_resMod_iff k Q U (cokernel f)]
  have hk : IsZero ((resMod k Q U).obj (kernel f)) ↔ IsZero (kernel ((resMod k Q U).map f)) :=
    ⟨fun h ↦ h.of_iso (PreservesKernel.iso (resMod k Q U) f).symm,
     fun h ↦ h.of_iso (PreservesKernel.iso (resMod k Q U) f)⟩
  have hc : IsZero ((resMod k Q U).obj (cokernel f)) ↔ IsZero (cokernel ((resMod k Q U).map f)) :=
    ⟨fun h ↦ h.of_iso (PreservesCokernel.iso (resMod k Q U) f).symm,
     fun h ↦ h.of_iso (PreservesCokernel.iso (resMod k Q U) f)⟩
  rw [hk, hc]
  constructor
  · intro hf
    have _ := hf
    have hki : kernel.ι ((resMod k Q U).map f) = 0 :=
      (cancel_mono ((resMod k Q U).map f)).mp (by rw [kernel.condition, zero_comp])
    have hcp : cokernel.π ((resMod k Q U).map f) = 0 :=
      (cancel_epi ((resMod k Q U).map f)).mp (by rw [cokernel.condition, comp_zero])
    exact ⟨(IsZero.iff_id_eq_zero _).mpr
        ((cancel_mono (kernel.ι _)).mp (by rw [Category.id_comp, zero_comp, hki])),
      (IsZero.iff_id_eq_zero _).mpr
        ((cancel_epi (cokernel.π _)).mp (by rw [Category.comp_id, comp_zero, hcp]))⟩
  · rintro ⟨hker, hcok⟩
    have _ : Mono ((resMod k Q U).map f) :=
      Preadditive.mono_of_kernel_zero (hker.eq_of_src (kernel.ι _) 0)
    have _ : Epi ((resMod k Q U).map f) :=
      Preadditive.epi_of_cokernel_zero (hcok.eq_of_tgt (cokernel.π _) 0)
    exact isIso_of_mono_of_epi ((resMod k Q U).map f)

/-- Proposition 6.8, Serre localization (lines 920–926): restriction
$i^* : \mathrm{mod}\text{-}kQ \to \mathrm{mod}\text{-}kQ_\Sigma$ is a localization functor with
respect to the Serre class $\mathrm{mod}_{Q_0 \setminus \Sigma}$. -/
theorem resMod_isLocalization_serre [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    (resMod k Q U).IsLocalization (ModOff k Q U).isoModSerre := by
  rw [← inverseImage_isomorphisms_resMod_eq_isoModSerre k Q U]
  exact (resCoindAdjunction k hQ U).isLocalization

/-- Proposition 6.8, Serre quotient equivalence (lines
922–926): $\mathrm{mod}\text{-}kQ_\Sigma \simeq \mathrm{mod}\text{-}kQ /
\mathrm{mod}_{Q_0 \setminus \Sigma}$. -/
noncomputable def modReducedEquivSerreQuotient [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    ModkQ k (ReducedQuiver Q U) ≌ (ModOff k Q U).isoModSerre.Localization := by
  have _ : (resMod k Q U).IsLocalization (ModOff k Q U).isoModSerre :=
    resMod_isLocalization_serre k Q hQ U
  exact Localization.uniq (resMod k Q U) (ModOff k Q U).isoModSerre.Q (ModOff k Q U).isoModSerre

end SerreLocalization

/-! ### Part 4: Corollary 6.9 — Indecomposable Projectives, Direct Sums, and Heredity -/

section Corollary69

theorem projective_biproduct_of_finite {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {ι : Type*} [Finite ι] (g : ι → C) [∀ i, Projective (g i)] :
    Projective (⨁ g) where
  factors f e _ :=
    ⟨biproduct.desc fun i ↦ Projective.factorThru (biproduct.ι g i ≫ f) e, by
      ext i
      simp⟩

variable (k : Type u) [Field k]

/-- Vertex simple module $S_v \in \mathrm{mod}\text{-}kQ$. -/
@[expose] noncomputable def simpleMod (Q : Type u) [Quiver.{u} Q] (v : Q) : ModkQ k Q :=
  ⟨TauCeti.simpleRep k Qᵒᵖ (op v),
   TauCeti.isFinDim_iff.mpr fun x ↦ TauCeti.finiteDimensional_simpleRep_obj (op v) (toVertex x)⟩

/-- Indecomposable projective module $P_Q(v) = k\,C(-, v) \in \mathrm{mod}\text{-}kQ$ for a finite
acyclic quiver $Q$ with finite arrow sets (Section 6.6, Corollary 6.9 & Section 7.1). -/
@[expose] noncomputable def indecProjMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (v : Q) : ModkQ k Q :=
  ⟨TauCeti.indecProjRep k Qᵒᵖ (op v),
   TauCeti.isFinDim_iff.mpr fun x ↦ by
     let _ : Finite (Path (op v) (toVertex x)) :=
       finite_path_of_isAcyclic (isAcyclic_opposite hQ) (op v) (toVertex x)
     exact TauCeti.finiteDimensional_indecProjRep_obj (op v) (toVertex x)⟩

/-- Yoneda isomorphism $\mathrm{Hom}_{\mathrm{mod}\text{-}kQ}(P(v), M) \simeq_k M(v)$
(proof of Lemma 7.1, line 1058). -/
@[expose] noncomputable def indecProjModHomEquiv {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (v : Q) (M : ModkQ k Q) :
    (indecProjMod k hQ v ⟶ M) ≃ₗ[k] M.eval v where
  toFun f := TauCeti.indecProjRepHomEquiv (op v) M.obj f.hom
  invFun x := ObjectProperty.homMk ((TauCeti.indecProjRepHomEquiv (op v) M.obj).symm x)
  left_inv f := (ObjectProperty.ι _).map_injective
    ((TauCeti.indecProjRepHomEquiv (op v) M.obj).symm_apply_apply f.hom)
  right_inv x := (TauCeti.indecProjRepHomEquiv (op v) M.obj).apply_symm_apply x
  map_add' f g := map_add (TauCeti.indecProjRepHomEquiv (op v) M.obj) f.hom g.hom
  map_smul' c f := map_smul (TauCeti.indecProjRepHomEquiv (op v) M.obj) c f.hom

theorem projective_of_projective_obj {Q : Type u} [Quiver.{u} Q] (P : ModkQ k Q)
    [Projective P.obj] : Projective P where
  factors {E X} f e _ := by
    have _ : Epi e.hom := (ObjectProperty.ι _).map_epi e
    obtain ⟨g, hg⟩ := Projective.factors f.hom e.hom
    exact ⟨ObjectProperty.homMk g, (ObjectProperty.ι _).map_injective hg⟩

instance instProjectiveIndecProjMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (v : Q) :
    Projective (indecProjMod k hQ v) := by
  have _ : Projective (indecProjMod k hQ v).obj := TauCeti.projective_indecProjRep (op v)
  exact projective_of_projective_obj k (indecProjMod k hQ v)

/-- Enough projectives in $\mathrm{mod}\text{-}kR$ for any finite acyclic quiver $R$ with finite
arrow sets, with explicit presentation by a finite biproduct of vertex projectives. -/
theorem exists_biproduct_indecProjMod_epi {R : Type u} [Quiver.{u} R] [Finite R]
    [∀ a b : R, Finite (a ⟶ b)] (hR : Quiver.IsAcyclic R) (M : ModkQ k R) :
    ∃ (ι : Type u) (_ : Finite ι) (u : ι → R)
      (π : (⨁ fun i : ι ↦ indecProjMod k hR (u i)) ⟶ M), Epi π := by
  let idx := Σ v : R, Fin (Module.finrank k (M.eval v))
  let _ : Fintype R := Fintype.ofFinite R
  let fam : idx → ModkQ k R := fun p ↦ indecProjMod k hR p.1
  let P₀ : ModkQ k R := ⨁ fam
  let basis_v (v : R) := Module.finBasis k (M.eval v)
  let π : P₀ ⟶ M := biproduct.desc fun p ↦
    (indecProjModHomEquiv k hR p.1 M).symm (basis_v p.1 p.2)
  have hπ_epi : Epi π := by
    refine ⟨fun g₁ g₂ h ↦ ?_⟩
    apply (ObjectProperty.ι _).map_injective
    have h_obj : π.hom ≫ g₁.hom = π.hom ≫ g₂.hom := congrArg (ObjectProperty.ι _).map h
    suffices Epi π.hom from (cancel_epi π.hom).mp h_obj
    rw [NatTrans.epi_iff_epi_app]
    intro z
    let v := (toVertex z).unop
    have hz : z = ofVertex (op v) := by
      rw [Opposite.op_unop]
      rfl
    rw [hz]
    change Epi (ModkQ.appHom π v)
    rw [ModuleCat.epi_iff_surjective, ← LinearMap.range_eq_top, eq_top_iff,
      ← (basis_v v).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    let p : idx := ⟨v, j⟩
    have hcomp : biproduct.ι fam p ≫ π =
        (indecProjModHomEquiv k hR v M).symm (basis_v v j) := biproduct.ι_desc _ p
    let b₀ : (fam p).eval v := TauCeti.indecProjRepBasis k (op v) (op v) Path.nil
    refine ⟨(ModkQ.appHom (biproduct.ι fam p) v) b₀, ?_⟩
    have h_ev :
        TauCeti.indecProjRepHomEquiv (op v) (⨁ fam).obj (biproduct.ι fam p).hom =
          (ModkQ.appHom (biproduct.ι fam p) v) b₀ :=
      TauCeti.indecProjRepHomEquiv_apply (op v) (⨁ fam).obj (biproduct.ι fam p).hom
    exact (congrArg (ModkQ.appHom π v) h_ev.symm).trans
      ((TauCeti.indecProjRepHomEquiv_comp (op v) (biproduct.ι fam p).hom π.hom).symm.trans
        ((congrArg (indecProjModHomEquiv k hR v M) hcomp).trans
          ((indecProjModHomEquiv k hR v M).apply_symm_apply (basis_v v j))))
  exact ⟨idx, inferInstance, Sigma.fst, π, hπ_epi⟩

theorem enoughProjectives_modkQ {R : Type u} [Quiver.{u} R] [Finite R]
    [∀ a b : R, Finite (a ⟶ b)] (hR : Quiver.IsAcyclic R) :
    EnoughProjectives (ModkQ k R) where
  presentation M := by
    obtain ⟨ι, _, u, π, hπ⟩ := exists_biproduct_indecProjMod_epi k hR M
    exact ⟨{ p := ⨁ fun i : ι ↦ indecProjMod k hR (u i)
             projective := projective_biproduct_of_finite _
             f := π
             epi := hπ }⟩

theorem projective_obj_of_projective_modkQ {R : Type u} [Quiver.{u} R] [Finite R]
    [∀ a b : R, Finite (a ⟶ b)] (hR : Quiver.IsAcyclic R) (P : ModkQ k R) [Projective P] :
    Projective P.obj := by
  obtain ⟨ι, _, u, π, _⟩ := exists_biproduct_indecProjMod_epi k hR P
  let s := Projective.factorThru (𝟙 P) π
  have hsπ : s.hom ≫ π.hom = 𝟙 P.obj :=
    congrArg (ObjectProperty.ι _).map (Projective.factorThru_comp (𝟙 P) π)
  let fam : ι → ModkQ k R := fun i ↦ indecProjMod k hR (u i)
  let fam_obj : ι → QuiverRep.{u, u, u, u} k Rᵒᵖ := fun i ↦ (fam i).obj
  have _ : ∀ i : ι, Projective (fam_obj i) := fun i ↦ TauCeti.projective_indecProjRep (op (u i))
  have hProj_biprod : Projective (⨁ fam_obj) := projective_biproduct_of_finite fam_obj
  have hProj_dom : Projective (⨁ fam).obj :=
    Projective.of_iso ((ObjectProperty.ι _).mapBiproduct fam).symm hProj_biprod
  exact
    { factors := fun f ep _ ↦
        let ⟨g, hg⟩ := hProj_dom.factors (π.hom ≫ f) ep
        ⟨s.hom ≫ g, by rw [Category.assoc, hg, ← Category.assoc, hsπ, Category.id_comp]⟩ }

theorem indecomposable_iff_indecomposable_obj {R : Type u} [Quiver.{u} R] (M : ModkQ k R) :
    Indecomposable M ↔ Indecomposable M.obj := by
  let ιF := ObjectProperty.ι (TauCeti.IsFinDim.{u, u, u, u} k Rᵒᵖ)
  have _ : PreservesBinaryBiproducts ιF :=
    preservesBinaryBiproducts_of_preservesBiproducts ιF
  constructor
  · intro hM
    refine ⟨fun hz ↦ hM.1 (by
        rw [IsZero.iff_id_eq_zero]
        exact ιF.map_injective (hz.eq_of_src _ _)), fun {A B} e ↦ ?_⟩
    have _ : Mono (biprod.inl ≫ e.inv) := mono_comp _ _
    have _ : Mono (biprod.inr ≫ e.inv) := mono_comp _ _
    have hA : TauCeti.IsFinDim k Rᵒᵖ A := M.property.of_mono (biprod.inl ≫ e.inv)
    have hB : TauCeti.IsFinDim k Rᵒᵖ B := M.property.of_mono (biprod.inr ≫ e.inv)
    let A' : ModkQ k R := ⟨A, hA⟩
    let B' : ModkQ k R := ⟨B, hB⟩
    let e' : M ≅ A' ⊞ B' := ιF.preimageIso (e ≪≫ (ιF.mapBiprod A' B').symm)
    rcases hM.2 A' B' e' with hzA | hzB
    · exact Or.inl (Functor.map_isZero ιF hzA)
    · exact Or.inr (Functor.map_isZero ιF hzB)
  · intro hM
    refine ⟨fun hz ↦ hM.1 (Functor.map_isZero ιF hz), fun {X Y} e ↦ ?_⟩
    rcases hM.2 (ιF.obj X) (ιF.obj Y) (ιF.mapIso e ≪≫ ιF.mapBiprod X Y) with hzX | hzY
    · left
      rw [IsZero.iff_id_eq_zero]
      exact ιF.map_injective (hzX.eq_of_src _ _)
    · right
      rw [IsZero.iff_id_eq_zero]
      exact ιF.map_injective (hzY.eq_of_src _ _)

theorem indecomposable_indecProjMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (v : Q) :
    Indecomposable (indecProjMod k hQ v) :=
  (indecomposable_iff_indecomposable_obj k (indecProjMod k hQ v)).mpr
    (TauCeti.indecomposable_indecProjRep_of_isAcyclic (isAcyclic_opposite hQ) (op v))

/-- Classification of indecomposable projectives in `ModkQ k R`: every indecomposable projective in
$\mathrm{mod}\text{-}kR$ is isomorphic to $P_R(v)$ for a unique vertex $v \in R_0$. -/
theorem existsUnique_iso_indecProjMod {R : Type u} [Quiver.{u} R] [Finite R]
    [∀ a b : R, Finite (a ⟶ b)] (hR : Quiver.IsAcyclic R)
    (P : ModkQ k R) (hInd : Indecomposable P) [Projective P] :
    ∃! v : R, Nonempty (P ≅ indecProjMod k hR v) := by
  have _ : Projective P.obj := projective_obj_of_projective_modkQ k hR P
  have hInd_obj : Indecomposable P.obj := (indecomposable_iff_indecomposable_obj k P).mp hInd
  obtain ⟨x_op, ⟨e_obj⟩, huniq⟩ :=
    TauCeti.existsUnique_iso_indecProjRep_of_projective (isAcyclic_opposite hR) P.obj P.property
      hInd_obj
  obtain ⟨v, rfl⟩ : ∃ v : R, op v = x_op := ⟨x_op.unop, Opposite.op_unop x_op⟩
  refine ⟨v, ⟨(ObjectProperty.ι _).preimageIso e_obj⟩, fun w ⟨e_w⟩ ↦ ?_⟩
  have hop := huniq (op w) ⟨(ObjectProperty.ι _).mapIso e_w⟩
  exact Opposite.op_injective hop

/-- Corollary 6.9, projectives as direct sums (lines 947–949): in
$\mathrm{mod}\text{-}kR$ for any finite acyclic quiver $R$ with finite arrow sets (in particular
$R = Q_\Sigma$), an object is projective iff it is isomorphic to a finite biproduct of the
indecomposable projectives $P_R(u)$. -/
theorem projective_modkQ_iff_exists_biproduct {R : Type u} [Quiver.{u} R] [Finite R]
    [∀ a b : R, Finite (a ⟶ b)] (hR : Quiver.IsAcyclic R) (P : ModkQ k R) :
    Projective P ↔
      ∃ (n : ℕ) (u : Fin n → R),
        Nonempty (P ≅ ⨁ fun i : Fin n ↦ indecProjMod k hR (u i)) := by
  constructor
  · intro hP
    have _ := hP
    obtain ⟨n, F_obj, hInd_obj, hFin_obj, ⟨e_obj⟩⟩ :=
      TauCeti.QuiverRep.exists_indecomposable_iso_biproduct P.obj P.property
    let F : Fin n → ModkQ k R := fun i ↦ ⟨F_obj i, hFin_obj i⟩
    let e : P ≅ ⨁ F :=
      (ObjectProperty.ι _).preimageIso
        (e_obj ≪≫ ((ObjectProperty.ι _).mapBiproduct F).symm)
    have hProjF : ∀ i : Fin n, Projective (F i) := fun i ↦
      { factors := fun f ep _ ↦
          let ⟨g, hg⟩ := Projective.factors (e.hom ≫ biproduct.π F i ≫ f) ep
          ⟨biproduct.ι F i ≫ e.inv ≫ g, by
            calc
              (biproduct.ι F i ≫ e.inv ≫ g) ≫ ep =
                  biproduct.ι F i ≫ e.inv ≫ (g ≫ ep) := by simp only [Category.assoc]
              _ = biproduct.ι F i ≫ (e.inv ≫ e.hom) ≫ biproduct.π F i ≫ f := by
                  rw [hg]
                  simp only [Category.assoc]
              _ = f := by rw [e.inv_hom_id, Category.id_comp, biproduct.ι_π_self_assoc]⟩ }
    have hIndF : ∀ i : Fin n, Indecomposable (F i) := fun i ↦
      (indecomposable_iff_indecomposable_obj k (F i)).mpr (hInd_obj i)
    have hex : ∀ i : Fin n, ∃ u : R, Nonempty (F i ≅ indecProjMod k hR u) := fun i ↦ by
      have _ := hProjF i
      exact (existsUnique_iso_indecProjMod k hR (F i) (hIndF i)).exists
    choose u hu using hex
    exact ⟨n, u, ⟨e ≪≫ biproduct.mapIso fun i ↦ (hu i).some⟩⟩
  · rintro ⟨n, u, ⟨e⟩⟩
    have _ : Projective (⨁ fun i : Fin n ↦ indecProjMod k hR (u i)) :=
      projective_biproduct_of_finite fun i : Fin n ↦ indecProjMod k hR (u i)
    exact Projective.of_iso e.symm inferInstance

/-- Corollary 6.9 specialized to $Q_\Sigma$ (lines 947–949). -/
theorem projective_modReduced_iff_exists_biproduct {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (P : ModkQ k (ReducedQuiver Q U)) :
    let _ : ∀ a b : ReducedQuiver Q U, Finite (a ⟶ b) := finite_hom_reducedQuiver hQ U
    Projective P ↔
      ∃ (n : ℕ) (u : Fin n → ReducedQuiver Q U),
        Nonempty (P ≅ ⨁ fun i : Fin n ↦ indecProjMod k (isAcyclic_reducedQuiver hQ U) (u i)) := by
  let _ : ∀ a b : ReducedQuiver Q U, Finite (a ⟶ b) := finite_hom_reducedQuiver hQ U
  exact projective_modkQ_iff_exists_biproduct k (isAcyclic_reducedQuiver hQ U) P

/-- Sheaf-subcategory indecomposable projective $a\,P(u) = i_*(P_{Q_\Sigma}(u)) \in
\mathcal{S}_\Sigma$ indexed by $u \in \Sigma$ (Corollary 6.9, line 948). -/
@[expose] noncomputable def sheafIndecProjMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (u : ReducedQuiver Q U) : (SheafSubcat k Q U).FullSubcategory :=
  let _ : ∀ x y : ReducedQuiver Q U, Finite (x ⟶ y) := finite_hom_reducedQuiver hQ U
  (sheafSubcatEquivModReduced k hQ U).inverse.obj
    (indecProjMod k (isAcyclic_reducedQuiver hQ U) u)

private theorem hasProjectiveDimensionLT_two_of_equivalence {C D : Type*} [Category* C]
    [Category* D] [Abelian C] [Abelian D] [EnoughProjectives C] (E : C ≌ D) (M : C)
    (hM : HasProjectiveDimensionLT (E.functor.obj M) 2) :
    HasProjectiveDimensionLT M 2 := by
  let S := Projective.kernelShortComplex M
  have hS : S.ShortExact := Projective.kernelShortComplex_shortExact M
  have hSE : (S.map E.functor).ShortExact := hS.map_of_exact E.functor
  have _ : Projective (S.map E.functor).X₂ := (E.map_projective_iff S.X₂).mpr inferInstance
  have hK : HasProjectiveDimensionLT (E.functor.obj S.X₁) 1 :=
    hSE.hasProjectiveDimensionLT_X₁ 1 (hasProjectiveDimensionLT_of_ge _ 1 1 le_rfl) hM
  have _ : Projective S.X₁ :=
    (E.map_projective_iff S.X₁).mp (projective_iff_hasProjectiveDimensionLT_one.mpr hK)
  exact hS.hasProjectiveDimensionLT_X₃ 1 (hasProjectiveDimensionLT_of_ge S.X₁ 1 1 le_rfl)
    (hasProjectiveDimensionLT_of_ge S.X₂ 1 2 (by omega))

/-- Any module (not necessarily finite-dimensional) over the path algebra of a finite acyclic
quiver with finite arrow sets has projective dimension at most $1$. -/
theorem hasProjectiveDimensionLT_two_pathAlgebra_of_isAcyclic {R : Type u} [Quiver.{u} R] [Finite R]
    [∀ a b : R, Finite (a ⟶ b)] (hR : Quiver.IsAcyclic R) (M : ModuleCat.{u} (pathAlgebra k R)) :
    HasProjectiveDimensionLT M 2 := by
  have _ : FiniteDimensional k (pathAlgebra k R) :=
    TauCeti.finiteDimensional_pathAlgebra_of_isAcyclic k R hR
  refine ModuleCat.hasProjectiveDimensionLE_of_quotients 1 (fun I ↦ ?_) M
  have _ : Module.Finite (pathAlgebra k R) ((pathAlgebra k R) ⧸ I) :=
    Module.Finite.of_surjective I.mkQ (Submodule.mkQ_surjective I)
  exact TauCeti.hasProjectiveDimensionLT_two_pathAlgebra_of_moduleFinite k R _
    (Module.Finite.equiv (Shrink.linearEquiv (pathAlgebra k R) ((pathAlgebra k R) ⧸ I)).symm)

/-- Corollary 6.9, heredity of $kQ_\Sigma$ (lines 949–951): for every subset
$\Sigma \subseteq Q_0$, every left module (possibly infinite-dimensional) over $kQ_\Sigma$ has
projective dimension at most $1$. -/
theorem hasProjectiveDimensionLT_two_reducedPathAlgebra {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (M : ModuleCat.{u} (pathAlgebra k (ReducedQuiver Q U))) :
    HasProjectiveDimensionLT M 2 :=
  let _ : ∀ a b : ReducedQuiver Q U, Finite (a ⟶ b) := finite_hom_reducedQuiver hQ U
  hasProjectiveDimensionLT_two_pathAlgebra_of_isAcyclic k (isAcyclic_reducedQuiver hQ U) M

/-- Corollary 6.9, right heredity of $kQ_\Sigma$ (lines 949–951): for every
subset $\Sigma \subseteq Q_0$, every right module (possibly infinite-dimensional) over $kQ_\Sigma$
has projective dimension at most $1$. -/
theorem hasProjectiveDimensionLT_two_reducedPathAlgebra_right {Q : Type u} [Quiver.{u} Q]
    [Finite Q] [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (M : ModuleCat.{u} (pathAlgebra k (ReducedQuiver Q U))ᵐᵒᵖ) :
    HasProjectiveDimensionLT M 2 :=
  let _ : ∀ a b : ReducedQuiver Q U, Finite (a ⟶ b) := finite_hom_reducedQuiver hQ U
  let E := moduleCatEquivOfAlgEquiv (opPathAlgebraAlgEquiv k (ReducedQuiver Q U))
  hasProjectiveDimensionLT_two_of_equivalence E M
    (hasProjectiveDimensionLT_two_pathAlgebra_of_isAcyclic k
      (isAcyclic_opposite (isAcyclic_reducedQuiver hQ U)) (E.functor.obj M))

/-- Corollary 6.9, heredity of the corner algebra $B = e(kQ)e \cong kQ_\Sigma$ on arbitrary right
$B$-modules (lines 949–951). -/
theorem hasProjectiveDimensionLT_two_cornerAlgebra_right {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (M : ModuleCat.{u} (isIdempotentElem_sigmaIdempotent k U).Cornerᵐᵒᵖ) :
    HasProjectiveDimensionLT M 2 :=
  let E := moduleCatEquivOfAlgEquiv (algEquivOp (cornerAlgEquivReducedPathAlgebra k U))
  hasProjectiveDimensionLT_two_of_equivalence E M
    (hasProjectiveDimensionLT_two_reducedPathAlgebra_right k hQ U (E.functor.obj M))

/-- Every submodule (monomorphism source) of a projective left $kQ_\Sigma$-module is projective. -/
theorem projective_of_mono_reducedPathAlgebra {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    {M P : ModuleCat.{u} (pathAlgebra k (ReducedQuiver Q U))}
    (f : M ⟶ P) [Mono f] [Projective P] : Projective M :=
  (CategoryTheory.forall_hasProjectiveDimensionLE_one_iff_projective_of_mono _).mp
    (hasProjectiveDimensionLT_two_reducedPathAlgebra k hQ U) f

/-- Every submodule (monomorphism source) of a projective right $kQ_\Sigma$-module is projective. -/
theorem projective_of_mono_reducedPathAlgebra_right {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    {M P : ModuleCat.{u} (pathAlgebra k (ReducedQuiver Q U))ᵐᵒᵖ}
    (f : M ⟶ P) [Mono f] [Projective P] : Projective M :=
  (CategoryTheory.forall_hasProjectiveDimensionLE_one_iff_projective_of_mono _).mp
    (hasProjectiveDimensionLT_two_reducedPathAlgebra_right k hQ U) f

/-- Every object in $\mathrm{mod}\text{-}kR$ for a finite acyclic quiver $R$ has projective
dimension at most $1$ (`HasProjectiveDimensionLT X 2`). -/
theorem hasProjectiveDimensionLT_two_modkQ {R : Type u} [Quiver.{u} R] [Finite R]
    [∀ a b : R, Finite (a ⟶ b)] (hR : Quiver.IsAcyclic R) (X : ModkQ k R) :
    HasProjectiveDimensionLT X 2 := by
  obtain ⟨ι, _, u, π, _⟩ := exists_biproduct_indecProjMod_epi k hR X
  let E := TauCeti.quiverRepEquivalence.{u, u, u, u} k Rᵒᵖ
  let fam : ι → ModkQ k R := fun i ↦ indecProjMod k hR (u i)
  let P₀ : ModkQ k R := ⨁ fam
  let S : ShortComplex (ModkQ k R) := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
  let fam_obj : ι → QuiverRep.{u, u, u, u} k Rᵒᵖ := fun i ↦ (fam i).obj
  have _ : ∀ i : ι, Projective (fam_obj i) := fun i ↦ TauCeti.projective_indecProjRep (op (u i))
  have hProj_P₀_obj : Projective P₀.obj :=
    Projective.of_iso ((ObjectProperty.ι _).mapBiproduct fam).symm
      (projective_biproduct_of_finite fam_obj)
  let G := ObjectProperty.ι (TauCeti.IsFinDim.{u, u, u, u} k Rᵒᵖ) ⋙ E.functor
  have _ : PreservesFiniteLimits G := comp_preservesFiniteLimits _ _
  have _ : PreservesFiniteColimits G := comp_preservesFiniteColimits _ _
  have hSG : (S.map G).ShortExact := hS.map_of_exact G
  have _ : Projective (S.map G).X₂ := (E.map_projective_iff P₀.obj).mpr hProj_P₀_obj
  have hK_dim : HasProjectiveDimensionLT (G.obj (kernel π)) 1 :=
    hSG.hasProjectiveDimensionLT_X₁ 1 (hasProjectiveDimensionLT_of_ge _ 1 1 le_rfl)
      (hasProjectiveDimensionLT_two_pathAlgebra_of_isAcyclic k (isAcyclic_opposite hR) (G.obj X))
  have _ : Projective (kernel π).obj :=
    (E.map_projective_iff (kernel π).obj).mp
      (projective_iff_hasProjectiveDimensionLT_one.mpr hK_dim)
  have _ : Projective (kernel π) := projective_of_projective_obj k (kernel π)
  have _ : Projective P₀ := projective_biproduct_of_finite fam
  exact hS.hasProjectiveDimensionLT_X₃ 1
    (hasProjectiveDimensionLT_of_ge (kernel π) 1 1 le_rfl)
    (hasProjectiveDimensionLT_of_ge P₀ 1 2 (by omega))

/-- Corollary 6.9, hereditary property of $\mathrm{mod}\text{-}kQ_\Sigma$ (lines
949–951): every object of $\mathrm{mod}\text{-}kQ_\Sigma$ has projective dimension at most $1$. -/
theorem hasProjectiveDimensionLT_two_modReduced {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (Y : ModkQ k (ReducedQuiver Q U)) :
    HasProjectiveDimensionLT Y 2 :=
  let _ : ∀ a b : ReducedQuiver Q U, Finite (a ⟶ b) := finite_hom_reducedQuiver hQ U
  hasProjectiveDimensionLT_two_modkQ k (isAcyclic_reducedQuiver hQ U) Y

end Corollary69

end Papers.arxiv_2510_23580
