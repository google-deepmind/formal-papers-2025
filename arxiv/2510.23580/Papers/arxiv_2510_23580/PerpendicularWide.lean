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
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Preadditive.LeftExact
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Simple.Resolution

/-!
# Sections 7 & 8: Perpendicular Categories, Wide & Serre Subcategories, and Intrinsic Recognition

This module formalizes all results of Sections 7 and 8 of arXiv:2510.23580:

* **Lemma 7.1**:
  - Projective resolution `simpleModResolution` ($0 \to \bigoplus_{a : u \to v} P(u) \to P(v) \to
    S_v \to 0$) in `ModkQ k Q` and `shortExact_simpleModResolution`;
  - Linear identifications `homSimpleModEquivKerTheta` ($\mathrm{Hom}(S_v, M) \simeq_k
    \ker \theta^M_v$) and `extOneSimpleModEquivCokerTheta` ($\mathrm{Ext}^1(S_v, M) \simeq_k
    \mathrm{coker}\,\theta^M_v$), together with `rightPerp_simpleMod_iff_bijective_thetaLinear`.
* **Theorem 7.2**:
  - `RightPerp` and `LeftPerp` in an abelian category;
  - `sheafSubcat_eq_rightPerp_biproduct` and `sheafSubcat_eq_iInf_rightPerp_simpleMod`
    ($\mathcal{S}_\Sigma = (\bigoplus_{v \notin \Sigma} S_v)^\perp = \bigcap_{v \notin \Sigma}
    S_v^\perp$).
* **Proposition 7.3**:
  - `IsWideSubcategory`, closure under finite biproducts and retracts, abelianness of the full
    subcategory, and exactness of its inclusion;
  - Geigle–Lenzing Proposition 1.1 (`isWideSubcategory_rightPerp_of_hasProjectiveDimensionLT_two`);
  - `isWideSubcategory_sheafSubcat`, `abelianSheafSubcatFullSubcategory`, exactness of
    `ObjectProperty.ι (SheafSubcat k Q U)`, completion of Corollary 6.9 on $\mathcal{S}_\Sigma$
    (`projective_sheafSubcat_iff_exists_biproduct`), and heredity of $\mathcal{S}_\Sigma$
    (`hasProjectiveDimensionLT_two_sheafSubcat`).
 * **Proposition 7.4**:
  - Sharp characterization of $S_v \in \mathcal{S}_\Sigma$ in both arrow form
    (`sheafSubcat_simpleMod_iff_no_arrow_out`) and $\Sigma$-reduced-path form
    (`sheafSubcat_simpleMod_iff_no_redPath_out`); see `WideClassification.lean` and
    `README.md#formalization-notes` for
    the concrete counterexample on $A_3$ to the unreduced-path phrasing in the first sentence;
  - `IsSuccessorClosed`, Serre characterization `isSerreClass_sheafSubcat_iff_isSuccessorClosed`,
    support identification `sheafSubcat_eq_modOff_compl_of_isSuccessorClosed`, and full-subquiver
    arrow equivalence `reducedQuiverHomEquivOfIsSuccessorClosed`.
* **Proposition 7.5**:
  - Boolean topology anti-isomorphism `subcatTopologyOrderIso` and order embedding
    `sheafWideOrderEmbedding : Set Q ↪o WideSubcategory (ModkQ k Q)`.
* **Proposition 8.1**:
  - `eq_modOff_of_isSerreClass`, `leftPerp_sheafSubcat_eq_modOff`,
    `rightPerp_modOff_eq_sheafSubcat`, and the intrinsic characterization
    `exists_sheafSubcat_iff_doublePerp_and_isSerreClass`.
-/

public section

namespace Papers.arxiv_2510_23580

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite Quiver TauCeti
open scoped ModuleCat ZeroObject

universe u

/-! ### Section 7.1: Perpendicular Categories, Lemma 7.1, and Theorem 7.2 -/

section PerpendicularDefs

/-- Right perpendicular subcategory $\mathcal{X}^\perp = \{ M \mid \mathrm{Hom}(X, M) = 0 =
\mathrm{Ext}^1(X, M) \text{ for all } X \in \mathcal{X} \}$ (Section 7.1, lines 1029–1034). -/
@[expose] def RightPerp {C : Type*} [Category* C] [Abelian C] [HasExt C]
    (X : ObjectProperty C) : ObjectProperty C :=
  fun M ↦ ∀ A : C, X A → Subsingleton (A ⟶ M) ∧ Subsingleton (Ext A M 1)

/-- Left perpendicular subcategory ${}^\perp\mathcal{Y} = \{ A \mid \mathrm{Hom}(A, M) = 0 =
\mathrm{Ext}^1(A, M) \text{ for all } M \in \mathcal{Y} \}$ (Section 8.4, Proposition 8.1). -/
@[expose] def LeftPerp {C : Type*} [Category* C] [Abelian C] [HasExt C]
    (Y : ObjectProperty C) : ObjectProperty C :=
  fun A ↦ ∀ M : C, Y M → Subsingleton (A ⟶ M) ∧ Subsingleton (Ext A M 1)

theorem rightPerp_antitone {C : Type*} [Category* C] [Abelian C] [HasExt C]
    {X₁ X₂ : ObjectProperty C} (h : X₁ ≤ X₂) : RightPerp X₂ ≤ RightPerp X₁ :=
  fun _ hM A hA ↦ hM A (h A hA)

theorem leftPerp_antitone {C : Type*} [Category* C] [Abelian C] [HasExt C]
    {Y₁ Y₂ : ObjectProperty C} (h : Y₁ ≤ Y₂) : LeftPerp Y₂ ≤ LeftPerp Y₁ :=
  fun _ hA M hM ↦ hA M (h M hM)

theorem le_rightPerp_leftPerp {C : Type*} [Category* C] [Abelian C] [HasExt C]
    (W : ObjectProperty C) : W ≤ RightPerp (LeftPerp W) :=
  fun M hM _A hA ↦ hA M hM

end PerpendicularDefs

section Lemma71AndTheorem72

variable (k : Type u) [Field k]

/-- Equivalence between incoming arrows into $v$ in $Q$ and outgoing arrows from $\mathrm{op}(v)$ in
$Q^{\mathrm{op}}$. -/
def incomingArrowEquivOpOut {Q : Type u} [Quiver.{u} Q] (v : Q) :
    (Σ u : Q, u ⟶ v) ≃ ((j : Qᵒᵖ) × (op v ⟶ j)) where
  toFun p := ⟨op p.1, p.2.op⟩
  invFun q := ⟨q.1.unop, q.2.unop⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Arrow-induced morphism $P(u) \to P(v)$ in `ModkQ k Q` associated to an arrow $a : u \to v$. -/
noncomputable def indecProjModArrowHom {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) {u v : Q} (a : u ⟶ v) :
    indecProjMod k hQ u ⟶ indecProjMod k hQ v :=
  ObjectProperty.homMk (TauCeti.indecProjRepArrowHom k a.op)

/-- Assembled morphism $\bigoplus_{a : u \to v} P(u) \to P(v)$ in `ModkQ k Q` (Lemma 7.1). -/
noncomputable def incomingArrowSumToIndecProjMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (v : Q) :
    (⨁ fun p : Σ u : Q, u ⟶ v ↦ indecProjMod k hQ p.1) ⟶ indecProjMod k hQ v :=
  biproduct.desc fun p ↦ indecProjModArrowHom k hQ p.2

/-- Canonical surjection $P(v) \twoheadrightarrow S_v$ in `ModkQ k Q` (Lemma 7.1). -/
noncomputable def indecProjModToSimpleMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (v : Q) :
    indecProjMod k hQ v ⟶ simpleMod k Q v :=
  ObjectProperty.homMk (TauCeti.indecProjRepToSimpleRep k (op v))

theorem incomingArrowSumToIndecProjMod_comp_toSimpleMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (v : Q) :
    incomingArrowSumToIndecProjMod k hQ v ≫ indecProjModToSimpleMod k hQ v = 0 := by
  refine biproduct.hom_ext' _ _ fun p ↦ ?_
  rw [incomingArrowSumToIndecProjMod, biproduct.ι_desc_assoc, comp_zero]
  apply (ObjectProperty.ι _).map_injective
  change TauCeti.indecProjRepArrowHom k p.2.op ≫ TauCeti.indecProjRepToSimpleRep k (op v) = 0
  rw [← TauCeti.ι_arrowSumToIndecProjRep k (op v) ⟨op p.1, p.2.op⟩, Category.assoc,
    TauCeti.arrowSumToIndecProjRep_comp_indecProjRepToSimpleRep, comp_zero]

/-- Projective resolution short complex
$0 \to \bigoplus_{a : u \to v} P(u) \to P(v) \to S_v \to 0$ in `ModkQ k Q`
(Lemma 7.1, lines 1037–1041). -/
@[expose] noncomputable def simpleModResolution {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (v : Q) :
    ShortComplex (ModkQ k Q) :=
  ShortComplex.mk (incomingArrowSumToIndecProjMod k hQ v) (indecProjModToSimpleMod k hQ v)
    (incomingArrowSumToIndecProjMod_comp_toSimpleMod k hQ v)

/-- Lemma 7.1, exactness of the projective resolution:
$0 \to \bigoplus_{a : u \to v} P(u) \to P(v) \to S_v \to 0$ is short exact in `ModkQ k Q`. -/
theorem shortExact_simpleModResolution {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (v : Q) :
    (simpleModResolution k hQ v).ShortExact := by
  let ιF := ObjectProperty.ι (TauCeti.IsFinDim.{u, u, u, u} k Qᵒᵖ)
  let S₀ := ShortComplex.mk (TauCeti.arrowSumToIndecProjRep k (op v))
    (TauCeti.indecProjRepToSimpleRep k (op v))
    (TauCeti.arrowSumToIndecProjRep_comp_indecProjRepToSimpleRep k (op v))
  have hS₀ : S₀.ShortExact := TauCeti.shortExact_arrowSumToIndecProjRep k (op v)
  let fam : (Σ u : Q, u ⟶ v) → ModkQ k Q := fun p ↦ indecProjMod k hQ p.1
  let g_op : ((j : Qᵒᵖ) × (op v ⟶ j)) → QuiverRep.{u, u, u, u} k Qᵒᵖ :=
    fun a ↦ TauCeti.indecProjRep k Qᵒᵖ a.1
  let w_iso (x : Σ u : Q, u ⟶ v) : g_op ((incomingArrowEquivOpOut v) x) ≅ (ιF.obj ∘ fam) x :=
    { hom := 𝟙 (g_op ⟨op x.1, x.2.op⟩)
      inv := 𝟙 (g_op ⟨op x.1, x.2.op⟩)
      hom_inv_id := Category.id_comp _
      inv_hom_id := Category.id_comp _ }
  let e_wh : (⨁ (ιF.obj ∘ fam)) ≅ (⨁ g_op) :=
    biproduct.whiskerEquiv (f := ιF.obj ∘ fam) (g := g_op)
      (incomingArrowEquivOpOut v) w_iso
  let e₁ : ((simpleModResolution k hQ v).map ιF).X₁ ≅ S₀.X₁ := ιF.mapBiproduct fam ≪≫ e_wh
  let e₂ : ((simpleModResolution k hQ v).map ιF).X₂ ≅ S₀.X₂ := Iso.refl S₀.X₂
  let e₃ : ((simpleModResolution k hQ v).map ιF).X₃ ≅ S₀.X₃ := Iso.refl S₀.X₃
  let isoSC : (simpleModResolution k hQ v).map ιF ≅ S₀ :=
    ShortComplex.isoMk e₁ e₂ e₃
      (by
        have hgoal :
            (ιF.mapBiproduct fam ≪≫ e_wh).hom ≫ S₀.f =
              ιF.map (incomingArrowSumToIndecProjMod k hQ v) := by
          apply (cancel_epi (ιF.mapBiproduct fam).inv).mp
          rw [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
          refine biproduct.hom_ext' _ _ fun j ↦ ?_
          have hl :
              biproduct.ι (ιF.obj ∘ fam) j ≫ e_wh.hom ≫ S₀.f =
                TauCeti.indecProjRepArrowHom k j.2.op := by
            dsimp only [e_wh]
            rw [biproduct.whiskerEquiv_hom, biproduct.ι_desc_assoc]
            have hS₀_j :
                biproduct.ι g_op ((incomingArrowEquivOpOut v) j) ≫ S₀.f =
                  TauCeti.indecProjRepArrowHom k j.2.op :=
              TauCeti.ι_arrowSumToIndecProjRep k (op v) ⟨op j.1, j.2.op⟩
            have hw_id :
                (w_iso j).inv ≫ TauCeti.indecProjRepArrowHom k j.2.op =
                  TauCeti.indecProjRepArrowHom k j.2.op :=
              Category.id_comp _
            exact (congrArg ((w_iso j).inv ≫ ·) hS₀_j).trans hw_id
          have hr :
              biproduct.ι (ιF.obj ∘ fam) j ≫ (ιF.mapBiproduct fam).inv ≫
                ιF.map (incomingArrowSumToIndecProjMod k hQ v) =
                TauCeti.indecProjRepArrowHom k j.2.op := by
            rw [Functor.mapBiproduct_inv, biproduct.ι_desc_assoc, ← ιF.map_comp,
              incomingArrowSumToIndecProjMod, biproduct.ι_desc]
            rfl
          exact hl.trans hr.symm
        exact hgoal.trans
          (Category.comp_id (ιF.map (incomingArrowSumToIndecProjMod k hQ v))).symm)
      (by
        change 𝟙 S₀.X₂ ≫ S₀.g = S₀.g ≫ 𝟙 S₀.X₃
        rw [Category.id_comp, Category.comp_id])
  have hMap : ((simpleModResolution k hQ v).map ιF).ShortExact :=
    ShortComplex.shortExact_of_iso isoSC.symm hS₀
  have _ : Mono ((simpleModResolution k hQ v).map ιF).f := hMap.mono_f
  have _ : Epi ((simpleModResolution k hQ v).map ιF).g := hMap.epi_g
  have hMono : Mono (simpleModResolution k hQ v).f :=
    ⟨fun g₁ g₂ h ↦ ιF.map_injective ((cancel_mono ((simpleModResolution k hQ v).map ιF).f).mp
      (congrArg ιF.map h))⟩
  have hEpi : Epi (simpleModResolution k hQ v).g :=
    ⟨fun g₁ g₂ h ↦ ιF.map_injective ((cancel_epi ((simpleModResolution k hQ v).map ιF).g).mp
      (congrArg ιF.map h))⟩
  have hEx : (simpleModResolution k hQ v).Exact := by
    rw [ShortComplex.exact_iff_isZero_homology]
    have hz_map : IsZero ((simpleModResolution k hQ v).map ιF).homology :=
      (ShortComplex.exact_iff_isZero_homology _).mp hMap.exact
    have hz_obj : IsZero (ιF.obj (simpleModResolution k hQ v).homology) :=
      hz_map.of_iso (ShortComplex.mapHomologyIso (simpleModResolution k hQ v) ιF).symm
    rw [IsZero.iff_id_eq_zero]
    exact ιF.map_injective (hz_obj.eq_of_src _ _)
  exact ShortComplex.ShortExact.mk' hEx hMono hEpi

/-- Linear equivalence $\mathrm{Hom}(\bigoplus_{a : u \to v} P(u), M) \simeq_k \prod_{a : u \to v}
M(u)$ induced by Yoneda on each summand. -/
noncomputable def incomingArrowSumHomEquiv {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (v : Q) (M : ModkQ k Q) :
    ((⨁ fun p : Σ u : Q, u ⟶ v ↦ indecProjMod k hQ p.1) ⟶ M) ≃ₗ[k]
      (∀ p : Σ u : Q, u ⟶ v, M.eval p.1) where
  toFun ψ p := indecProjModHomEquiv k hQ p.1 M
    (biproduct.ι (fun q : Σ u : Q, u ⟶ v ↦ indecProjMod k hQ q.1) p ≫ ψ)
  invFun y := biproduct.desc fun p ↦ (indecProjModHomEquiv k hQ p.1 M).symm (y p)
  left_inv ψ := by
    refine biproduct.hom_ext' _ _ fun p ↦ ?_
    rw [biproduct.ι_desc, LinearEquiv.symm_apply_apply]
  right_inv y := funext fun p ↦ by
    dsimp only
    rw [biproduct.ι_desc, LinearEquiv.apply_symm_apply]
  map_add' ψ₁ ψ₂ := funext fun p ↦ by
    rw [Preadditive.comp_add, map_add]
    rfl
  map_smul' c ψ := funext fun p ↦ by
    rw [Linear.comp_smul, map_smul]
    rfl

/-- Commuting Yoneda square in the proof of Lemma 7.1 (lines 1058–1063): precomposition along
$\bigoplus_{a : u \to v} P(u) \to P(v)$ intertwines the Yoneda isomorphisms with $\theta^M_v$. -/
theorem incomingArrowSumHomEquiv_precomp_eq_thetaLinear {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (v : Q) (M : ModkQ k Q)
    (φ : indecProjMod k hQ v ⟶ M) :
    incomingArrowSumHomEquiv k hQ v M (incomingArrowSumToIndecProjMod k hQ v ≫ φ) =
      thetaLinear M v (indecProjModHomEquiv k hQ v M φ) := by
  funext ⟨u, a⟩
  change indecProjModHomEquiv k hQ u M
      (biproduct.ι (fun q : Σ u : Q, u ⟶ v ↦ indecProjMod k hQ q.1) ⟨u, a⟩ ≫
        (incomingArrowSumToIndecProjMod k hQ v ≫ φ)) =
    (M.mapArrow a) (indecProjModHomEquiv k hQ v M φ)
  rw [← Category.assoc, incomingArrowSumToIndecProjMod, biproduct.ι_desc]
  have hcomp := TauCeti.indecProjRepHomEquiv_comp (op u)
    (TauCeti.indecProjRepArrowHom k a.op) φ.hom
  have happ :
      TauCeti.indecProjRepHomEquiv (op u) (TauCeti.indecProjRep k Qᵒᵖ (op v))
        (TauCeti.indecProjRepArrowHom k a.op) =
      TauCeti.indecProjRepBasis k (op v) (op u) a.op.toPath := by
    rw [TauCeti.indecProjRepHomEquiv_apply, TauCeti.indecProjRepArrowHom_app_basis, Path.comp_nil]
  have hnat := ConcreteCategory.congr_hom
    (ModkQ.appHom_naturality_path φ a.toPath)
    (TauCeti.indecProjRepBasis k (op v) (op v) Path.nil)
  simp only [ModuleCat.hom_comp] at hnat
  have hbas :
      ((indecProjMod k hQ v).mapPath a.toPath)
        (TauCeti.indecProjRepBasis k (op v) (op v) Path.nil) =
      TauCeti.indecProjRepBasis k (op v) (op u) a.op.toPath := by
    change (TauCeti.indecProjRep k Qᵒᵖ (op v)).map a.op.toPath
      (TauCeti.indecProjRepBasis k (op v) (op v) Path.nil) = _
    rw [TauCeti.indecProjRep_map_basis, Path.nil_comp]
  have heqv :
      indecProjModHomEquiv k hQ v M φ =
        φ.hom.app ((Paths.of Qᵒᵖ).obj (op v))
          (TauCeti.indecProjRepBasis k (op v) (op v) Path.nil) :=
    TauCeti.indecProjRepHomEquiv_apply (op v) M.obj φ.hom
  have hnat' :
      φ.hom.app ((Paths.of Qᵒᵖ).obj (op u))
        (((indecProjMod k hQ v).mapPath a.toPath)
          (TauCeti.indecProjRepBasis k (op v) (op v) Path.nil)) =
      (M.mapPath a.toPath)
        (φ.hom.app ((Paths.of Qᵒᵖ).obj (op v))
          (TauCeti.indecProjRepBasis k (op v) (op v) Path.nil)) :=
    hnat
  change TauCeti.indecProjRepHomEquiv (op u) M.obj
      (TauCeti.indecProjRepArrowHom k a.op ≫ φ.hom) =
    (M.mapPath a.toPath) (indecProjModHomEquiv k hQ v M φ)
  rw [hcomp, happ, heqv, ← hbas]
  exact hnat'

/-- Lemma 7.1, Hom part (line 1044):
$\mathrm{Hom}_{\mathrm{mod}\text{-}kQ}(S_v, M) \simeq_k \ker \theta^M_v$. -/
noncomputable def homSimpleModEquivKerTheta {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (v : Q) (M : ModkQ k Q) :
    (simpleMod k Q v ⟶ M) ≃ₗ[k] LinearMap.ker (thetaLinear M v) := by
  have hS : (simpleModResolution k hQ v).ShortExact := shortExact_simpleModResolution k hQ v
  have _ : Epi (indecProjModToSimpleMod k hQ v) := hS.epi_g
  have hcok : IsColimit (CokernelCofork.ofπ (indecProjModToSimpleMod k hQ v)
      (incomingArrowSumToIndecProjMod_comp_toSimpleMod k hQ v)) := hS.gIsCokernel
  let toKer : (simpleMod k Q v ⟶ M) →ₗ[k] LinearMap.ker (thetaLinear M v) :=
    { toFun := fun α ↦
        ⟨indecProjModHomEquiv k hQ v M (indecProjModToSimpleMod k hQ v ≫ α), by
          rw [LinearMap.mem_ker, ← incomingArrowSumHomEquiv_precomp_eq_thetaLinear k hQ v M,
            ← Category.assoc, incomingArrowSumToIndecProjMod_comp_toSimpleMod, zero_comp,
            map_zero]⟩
      map_add' := fun α₁ α₂ ↦ Subtype.ext (by
        change indecProjModHomEquiv k hQ v M (indecProjModToSimpleMod k hQ v ≫ (α₁ + α₂)) = _
        rw [Preadditive.comp_add, map_add]
        rfl)
      map_smul' := fun c α ↦ Subtype.ext (by
        change indecProjModHomEquiv k hQ v M (indecProjModToSimpleMod k hQ v ≫ (c • α)) = _
        rw [Linear.comp_smul, map_smul]
        rfl) }
  refine LinearEquiv.ofBijective toKer ⟨?_, ?_⟩
  · intro α₁ α₂ h
    have h_eq : indecProjModToSimpleMod k hQ v ≫ α₁ = indecProjModToSimpleMod k hQ v ≫ α₂ :=
      (indecProjModHomEquiv k hQ v M).injective (congrArg Subtype.val h)
    exact (cancel_epi (indecProjModToSimpleMod k hQ v)).mp h_eq
  · rintro ⟨x, hx⟩
    let φ : indecProjMod k hQ v ⟶ M := (indecProjModHomEquiv k hQ v M).symm x
    have hfφ : incomingArrowSumToIndecProjMod k hQ v ≫ φ = 0 := by
      apply (incomingArrowSumHomEquiv k hQ v M).injective
      rw [map_zero]
      exact (incomingArrowSumHomEquiv_precomp_eq_thetaLinear k hQ v M φ).trans
        ((congrArg (thetaLinear M v)
          ((indecProjModHomEquiv k hQ v M).apply_symm_apply x)).trans hx)
    let α : simpleMod k Q v ⟶ M := hcok.desc (CokernelCofork.ofπ φ hfφ)
    have hgα : indecProjModToSimpleMod k hQ v ≫ α = φ :=
      hcok.fac (CokernelCofork.ofπ φ hfφ) WalkingParallelPair.one
    refine ⟨α, Subtype.ext ?_⟩
    change indecProjModHomEquiv k hQ v M (indecProjModToSimpleMod k hQ v ≫ α) = x
    rw [hgα, LinearEquiv.apply_symm_apply]

/-- Lemma 7.1, $\mathrm{Ext}^1$ part (lines 1044–1045):
$\mathrm{Ext}^1_{\mathrm{mod}\text{-}kQ}(S_v, M) \simeq_k \mathrm{coker}\,\theta^M_v$. -/
noncomputable def extOneSimpleModEquivCokerTheta {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (v : Q) (M : ModkQ k Q) :
    Ext (simpleMod k Q v) M 1 ≃ₗ[k]
      ((∀ p : Σ u : Q, u ⟶ v, M.eval p.1) ⧸ LinearMap.range (thetaLinear M v)) := by
  have hS : (simpleModResolution k hQ v).ShortExact := shortExact_simpleModResolution k hQ v
  let e₁ : ((simpleModResolution k hQ v).X₁ ⟶ M) ≃ₗ[k] (∀ p : Σ u : Q, u ⟶ v, M.eval p.1) :=
    incomingArrowSumHomEquiv k hQ v M
  let e₂ : ((simpleModResolution k hQ v).X₂ ⟶ M) ≃ₗ[k] M.eval v :=
    indecProjModHomEquiv k hQ v M
  let conn : (∀ p : Σ u : Q, u ⟶ v, M.eval p.1) →ₗ[k] Ext (simpleMod k Q v) M 1 :=
    (Ext.precompOfLinear hS.extClass k M (add_zero 1)).comp
      ((Ext.linearEquiv₀ (R := k)).symm.toLinearMap.comp e₁.symm.toLinearMap)
  have hconn_surj : Function.Surjective conn := by
    intro ξ
    have _ : Projective (simpleModResolution k hQ v).X₂ :=
      inferInstanceAs (Projective (indecProjMod k hQ v))
    have hgξ : (Ext.mk₀ (simpleModResolution k hQ v).g).comp ξ (zero_add 1) = 0 :=
      Ext.eq_zero_of_projective _
    obtain ⟨x₀, hx₀⟩ := Ext.contravariant_sequence_exact₃ hS M ξ hgξ (add_zero 1)
    let ψ : (simpleModResolution k hQ v).X₁ ⟶ M := Ext.linearEquiv₀ (R := k) x₀
    refine ⟨e₁ ψ, ?_⟩
    change hS.extClass.comp ((Ext.linearEquiv₀ (R := k)).symm (e₁.symm (e₁ ψ))) (add_zero 1) = ξ
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact hx₀
  have hker_eq : LinearMap.ker conn = LinearMap.range (thetaLinear M v) := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hy
      change hS.extClass.comp ((Ext.linearEquiv₀ (R := k)).symm (e₁.symm y)) (add_zero 1) = 0 at hy
      obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS M
        ((Ext.linearEquiv₀ (R := k)).symm (e₁.symm y)) (add_zero 1) hy
      let φ : (simpleModResolution k hQ v).X₂ ⟶ M := Ext.linearEquiv₀ (R := k) x₂
      refine ⟨e₂ φ, ?_⟩
      have hcomm : thetaLinear M v (e₂ φ) = e₁ ((simpleModResolution k hQ v).f ≫ φ) :=
        (incomingArrowSumHomEquiv_precomp_eq_thetaLinear k hQ v M φ).symm
      rw [hcomm]
      have hmk : Ext.mk₀ ((simpleModResolution k hQ v).f ≫ φ) =
          (Ext.linearEquiv₀ (R := k)).symm (e₁.symm y) := by
        rw [← Ext.mk₀_comp_mk₀, show Ext.mk₀ φ = x₂ from
          Ext.mk₀_linearEquiv₀_apply (R := k) x₂]
        exact hx₂
      have hhom : (simpleModResolution k hQ v).f ≫ φ = e₁.symm y :=
        (Ext.linearEquiv₀ (R := k)).symm.injective
          ((Ext.linearEquiv₀_symm_apply _).trans hmk)
      rw [hhom, LinearEquiv.apply_symm_apply]
    · rintro ⟨x, rfl⟩
      let φ : (simpleModResolution k hQ v).X₂ ⟶ M := e₂.symm x
      have htheta : thetaLinear M v x = e₁ ((simpleModResolution k hQ v).f ≫ φ) := by
        have hcomm :=
          (incomingArrowSumHomEquiv_precomp_eq_thetaLinear k hQ v M φ).symm
        have hx_eq : indecProjModHomEquiv k hQ v M φ = x := e₂.apply_symm_apply x
        exact (congrArg (thetaLinear M v) hx_eq.symm).trans hcomm
      rw [htheta]
      change hS.extClass.comp
        ((Ext.linearEquiv₀ (R := k)).symm (e₁.symm (e₁ ((simpleModResolution k hQ v).f ≫ φ))))
        (add_zero 1) = 0
      rw [LinearEquiv.symm_apply_apply]
      have hsymm : (Ext.linearEquiv₀ (R := k)).symm ((simpleModResolution k hQ v).f ≫ φ) =
          Ext.mk₀ ((simpleModResolution k hQ v).f ≫ φ) :=
        Ext.linearEquiv₀_symm_apply _
      rw [hsymm, ← Ext.mk₀_comp_mk₀,
        ← Ext.comp_assoc (a₁₂ := 1) _ _ _ (add_zero 1) (zero_add 0) (add_zero 1),
        hS.extClass_comp, Ext.zero_comp]
  exact ((Submodule.quotEquivOfEq _ _ hker_eq).symm.trans
    (conn.quotKerEquivOfSurjective hconn_surj)).symm

/-- Corollary of Lemma 7.1 (proof of Theorem 7.2, line 1078): $M \in S_v^\perp$ if and only if
$\theta^M_v$ is bijective. -/
theorem rightPerp_simpleMod_iff_bijective_thetaLinear {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (v : Q) (M : ModkQ k Q) :
    RightPerp (ObjectProperty.singleton (simpleMod k Q v)) M ↔
      Function.Bijective (thetaLinear M v) := by
  have hsingle :
      RightPerp (ObjectProperty.singleton (simpleMod k Q v)) M ↔
        Subsingleton (simpleMod k Q v ⟶ M) ∧ Subsingleton (Ext (simpleMod k Q v) M 1) :=
    ⟨fun h ↦ h (simpleMod k Q v) ⟨()⟩, fun h A hA ↦ by cases hA; exact h⟩
  rw [hsingle, (homSimpleModEquivKerTheta k hQ v M).toEquiv.subsingleton_congr,
    (extOneSimpleModEquivCokerTheta k hQ v M).toEquiv.subsingleton_congr]
  have hinj : Subsingleton (LinearMap.ker (thetaLinear M v)) ↔
      Function.Injective (thetaLinear M v) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact ⟨fun h x hx ↦ congrArg Subtype.val (h.elim ⟨x, hx⟩ 0),
      fun h ↦ ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ((h x hx).trans (h y hy).symm)⟩⟩
  have hsurj :
      Subsingleton ((∀ p : Σ u : Q, u ⟶ v, M.eval p.1) ⧸ LinearMap.range (thetaLinear M v)) ↔
        Function.Surjective (thetaLinear M v) := by
    rw [← LinearMap.range_eq_top, Submodule.Quotient.subsingleton_iff]
  rw [hinj, hsurj]
  exact Iff.rfl

/-- Direct sum $\bigoplus_{v \notin \Sigma} S_v \in \mathrm{mod}\text{-}kQ$ of vertex simples
outside $\Sigma$ (Theorem 7.2, line 1070). -/
noncomputable def nonMemSimpleBiproduct (Q : Type u) [Quiver.{u} Q] [Finite Q] (U : Set Q) :
    ModkQ k Q :=
  ⨁ fun v : { w : Q // w ∉ U } ↦ simpleMod k Q v.1

theorem rightPerp_biproduct_iff {C : Type*} [Category* C] [Abelian C] [HasFiniteBiproducts C]
    [HasExt C] {ι : Type*} [Finite ι] (F : ι → C) (M : C) :
    RightPerp (ObjectProperty.singleton (⨁ F)) M ↔
      ∀ i : ι, RightPerp (ObjectProperty.singleton (F i)) M := by
  constructor
  · intro h i A hA
    cases hA
    obtain ⟨hHom, hExt⟩ := h (⨁ F) ⟨()⟩
    refine ⟨⟨fun f₁ f₂ ↦ ?_⟩, ⟨fun e₁ e₂ ↦ ?_⟩⟩
    · have heq : biproduct.π F i ≫ f₁ = biproduct.π F i ≫ f₂ := hHom.elim _ _
      simpa only [biproduct.ι_π_self_assoc] using congrArg (biproduct.ι F i ≫ ·) heq
    · have heq : (Ext.mk₀ (biproduct.π F i)).comp e₁ (zero_add 1) =
          (Ext.mk₀ (biproduct.π F i)).comp e₂ (zero_add 1) := hExt.elim _ _
      have hcomp := congrArg (fun z ↦ (Ext.mk₀ (biproduct.ι F i)).comp z (zero_add 1)) heq
      have h_id_l : ∀ z : Ext (F i) M 1, (Ext.mk₀ (𝟙 (F i))).comp z (zero_add 1) = z := by
        intro z
        simp
      simpa only [← Ext.comp_assoc (a₁₂ := 0) _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
        Ext.mk₀_comp_mk₀, biproduct.ι_π_self, h_id_l] using hcomp
  · intro h A hA
    cases hA
    let _ : DecidableEq ι := Classical.decEq ι
    let _ : Fintype ι := Fintype.ofFinite ι
    refine ⟨⟨fun f₁ f₂ ↦ biproduct.hom_ext' _ _ fun i ↦ ?_⟩,
      subsingleton_of_forall_eq 0 fun e ↦ ?_⟩
    · exact (h i (F i) ⟨()⟩).1.elim _ _
    · have hid : ∑ i : ι, biproduct.π F i ≫ biproduct.ι F i = 𝟙 (⨁ F) := biproduct.total
      have he_id : (Ext.mk₀ (𝟙 (⨁ F))).comp e (zero_add 1) = e := by simp
      rw [← he_id, ← hid]
      suffices ∀ s : Finset ι,
          (Ext.mk₀ (∑ i ∈ s, biproduct.π F i ≫ biproduct.ι F i)).comp e (zero_add 1) = 0 from
        this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Ext.mk₀_add, Ext.add_comp, ih, add_zero, ← Ext.mk₀_comp_mk₀,
          Ext.comp_assoc (a₁₂ := 0) _ _ _ (zero_add 0) (zero_add 1) (zero_add 1)]
        have hi0 : (Ext.mk₀ (biproduct.ι F i)).comp e (zero_add 1) = 0 :=
          (h i (F i) ⟨()⟩).2.elim _ 0
        rw [hi0, Ext.comp_zero]

/-- Theorem 7.2, intersection form (line 1071):
$\mathcal{S}_\Sigma = \bigcap_{v \notin \Sigma} S_v^\perp$. -/
theorem sheafSubcat_eq_iInf_rightPerp_simpleMod {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    SheafSubcat k Q U =
      ⨅ (v : Q) (_ : v ∉ U), RightPerp (ObjectProperty.singleton (simpleMod k Q v)) := by
  apply le_antisymm
  · refine le_iInf₂ fun v hv M hM ↦ ?_
    exact (rightPerp_simpleMod_iff_bijective_thetaLinear k hQ v M).mpr (hM v hv)
  · intro M hM v hv
    have hv_le : (⨅ (w : Q) (_ : w ∉ U),
        RightPerp (ObjectProperty.singleton (simpleMod k Q w))) ≤
        RightPerp (ObjectProperty.singleton (simpleMod k Q v)) :=
      iInf₂_le v hv
    exact (rightPerp_simpleMod_iff_bijective_thetaLinear k hQ v M).mp (hv_le M hM)

/-- Theorem 7.2, biproduct form (lines 1070–1071):
$\mathcal{S}_\Sigma = (\bigoplus_{v \notin \Sigma} S_v)^\perp$. -/
theorem sheafSubcat_eq_rightPerp_biproduct {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    SheafSubcat k Q U =
      RightPerp (ObjectProperty.singleton (nonMemSimpleBiproduct k Q U)) := by
  ext M
  rw [nonMemSimpleBiproduct, rightPerp_biproduct_iff]
  change (∀ w ∉ U, Function.Bijective (thetaLinear M w)) ↔ _
  rw [Subtype.forall]
  exact forall₂_congr fun v _ ↦ (rightPerp_simpleMod_iff_bijective_thetaLinear k hQ v M).symm

end Lemma71AndTheorem72

/-! ### Section 7.2 (Part 1): Wide Subcategories and Proposition 7.3 -/

section WideAndProposition73

/-- A full subcategory `W : ObjectProperty C` of an abelian category `C` is **wide** if it contains
zero and is closed under isomorphisms, kernels, cokernels, and extensions taken in `C`
(Proposition 7.3, lines 1094–1096). -/
class IsWideSubcategory {C : Type*} [Category* C] [Abelian C] (W : ObjectProperty C) : Prop
    extends W.ContainsZero, W.IsClosedUnderIsomorphisms, W.IsClosedUnderKernels,
      W.IsClosedUnderCokernels, W.IsClosedUnderExtensions

instance instIsClosedUnderBinaryProductsOfWide {C : Type*} [Category* C] [Abelian C]
    (W : ObjectProperty C) [IsWideSubcategory W] : W.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro Z ⟨p⟩
    let X := p.diag.obj ⟨WalkingPair.left⟩
    let Y := p.diag.obj ⟨WalkingPair.right⟩
    have hX : W X := p.prop_diag_obj ⟨WalkingPair.left⟩
    have hY : W Y := p.prop_diag_obj ⟨WalkingPair.right⟩
    have hBiprod : W (X ⊞ Y) :=
      W.prop_X₂_of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact hX hY
    let isoB : Z ≅ X ⊞ Y :=
      IsLimit.conePointUniqueUpToIso p.isLimit (limit.isLimit p.diag) ≪≫
        HasLimit.isoOfNatIso (diagramIsoPair p.diag) ≪≫
        IsLimit.conePointUniqueUpToIso (limit.isLimit (pair X Y)) (BinaryBiproduct.isLimit X Y)
    exact W.prop_of_iso isoB.symm hBiprod

instance instIsClosedUnderFiniteProductsOfWide {C : Type*} [Category* C] [Abelian C]
    (W : ObjectProperty C) [IsWideSubcategory W] : W.IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- Every wide subcategory is closed under direct summands (retracts) (Proposition 7.3, line 1095).
-/
theorem IsWideSubcategory.prop_of_retract {C : Type*} [Category* C] [Abelian C]
    {W : ObjectProperty C} [IsWideSubcategory W] {X Y : C} (r : Retract X Y) (hY : W Y) :
    W X := by
  let p : Y ⟶ Y := 𝟙 Y - r.r ≫ r.i
  have hw : r.i ≫ p = 0 := by
    simp [p, Preadditive.comp_sub, ← Category.assoc, r.retract]
  have hLim : IsLimit (KernelFork.ofι r.i hw) :=
    KernelFork.IsLimit.ofι r.i hw (fun k hk ↦ k ≫ r.r)
      (fun k hk ↦ by
        have hsub : k - (k ≫ r.r) ≫ r.i = 0 := by
          simpa [p, Preadditive.comp_sub, Category.assoc] using hk
        exact (sub_eq_zero.mp hsub).symm)
      (fun k _ m hm ↦ by
        have h := congrArg (· ≫ r.r) hm
        simpa [Category.assoc, r.retract] using h)
  exact W.prop_of_isLimit_kernelFork hLim hY hY

/-- Every wide subcategory is closed under finite biproducts (direct sums) (Proposition 7.3). -/
theorem IsWideSubcategory.prop_biproduct {C : Type*} [Category* C] [Abelian C]
    {W : ObjectProperty C} [IsWideSubcategory W] {ι : Type*} [Finite ι] (F : ι → C)
    (hF : ∀ i, W (F i)) :
    let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    W (⨁ F) := by
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact W.prop_of_isLimit_fan (biproduct.isLimit F) hF

/-- The full subcategory of any wide subcategory is abelian (Proposition 7.3). -/
@[instance_reducible]
noncomputable instance instAbelianFullSubcategoryOfWide {C : Type*} [Category* C] [Abelian C]
    (W : ObjectProperty C) [IsWideSubcategory W] : Abelian W.FullSubcategory :=
  inferInstance

/-- Inclusion of a wide subcategory preserves finite limits (exactness, Proposition 7.3). -/
noncomputable instance instPreservesFiniteLimitsIotaOfWide {C : Type*} [Category* C] [Abelian C]
    (W : ObjectProperty C) [IsWideSubcategory W] : PreservesFiniteLimits W.ι := by
  have _ := W.preservesKernels_ι
  exact Functor.preservesFiniteLimits_of_preservesKernels W.ι

/-- Inclusion of a wide subcategory preserves finite colimits (exactness, Proposition 7.3). -/
noncomputable instance instPreservesFiniteColimitsIotaOfWide {C : Type*} [Category* C] [Abelian C]
    (W : ObjectProperty C) [IsWideSubcategory W] : PreservesFiniteColimits W.ι := by
  have _ := W.preservesCokernels_ι
  exact Functor.preservesFiniteColimits_of_preservesCokernels W.ι

instance instIsWideSubcategoryOfIsSerreClass {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.IsSerreClass] : IsWideSubcategory P where

theorem ext_subsingleton_zero_right {C : Type*} [Category* C] [Abelian C] [HasExt C]
    (A Z : C) (hZ : IsZero Z) (n : ℕ) : Subsingleton (Ext A Z n) :=
  subsingleton_of_forall_eq 0 fun e ↦ by
    have hid : e.comp (Ext.mk₀ (𝟙 Z)) (add_zero n) = e := by simp
    rw [← hid, hZ.eq_of_src (𝟙 Z) 0, Ext.mk₀_zero, Ext.comp_zero]

theorem ext_subsingleton_zero_left {C : Type*} [Category* C] [Abelian C] [HasExt C]
    (Z M : C) (hZ : IsZero Z) (n : ℕ) : Subsingleton (Ext Z M n) :=
  subsingleton_of_forall_eq 0 fun e ↦ by
    have hid : (Ext.mk₀ (𝟙 Z)).comp e (zero_add n) = e := by simp
    rw [← hid, hZ.eq_of_src (𝟙 Z) 0, Ext.mk₀_zero, Ext.zero_comp]

instance instContainsZeroRightPerp {C : Type*} [Category* C] [Abelian C] [HasExt C]
    (X : ObjectProperty C) : (RightPerp X).ContainsZero where
  exists_zero :=
    ⟨0, isZero_zero C, fun A _ ↦
      ⟨⟨fun f g ↦ (isZero_zero C).eq_of_tgt f g⟩,
       ext_subsingleton_zero_right A 0 (isZero_zero C) 1⟩⟩

instance instContainsZeroLeftPerp {C : Type*} [Category* C] [Abelian C] [HasExt C]
    (Y : ObjectProperty C) : (LeftPerp Y).ContainsZero where
  exists_zero :=
    ⟨0, isZero_zero C, fun M _ ↦
      ⟨⟨fun f g ↦ (isZero_zero C).eq_of_src f g⟩,
       ext_subsingleton_zero_left 0 M (isZero_zero C) 1⟩⟩

instance instIsClosedUnderIsomorphismsRightPerp {C : Type*} [Category* C] [Abelian C] [HasExt C]
    (X : ObjectProperty C) : (RightPerp X).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM A hA := by
    obtain ⟨hHom, hExt⟩ := hM A hA
    refine ⟨⟨fun f₁ f₂ ↦ ?_⟩, subsingleton_of_forall_eq 0 fun x ↦ ?_⟩
    · have h : f₁ ≫ e.inv = f₂ ≫ e.inv := hHom.elim _ _
      simpa using congrArg (· ≫ e.hom) h
    · have hx : x.comp (Ext.mk₀ e.inv) (add_zero 1) = 0 := hExt.elim _ 0
      have hcomp := congrArg (fun y ↦ y.comp (Ext.mk₀ e.hom) (add_zero 1)) hx
      have h_id_r : x.comp (Ext.mk₀ (𝟙 N)) (add_zero 1) = x := by simp
      simpa only [Ext.zero_comp,
        Ext.comp_assoc (a₁₂ := 1) _ _ _ (add_zero 1) (add_zero 0) (add_zero 1),
        Ext.mk₀_comp_mk₀, e.inv_hom_id, h_id_r] using hcomp

instance instIsClosedUnderIsomorphismsLeftPerp {C : Type*} [Category* C] [Abelian C] [HasExt C]
    (Y : ObjectProperty C) : (LeftPerp Y).IsClosedUnderIsomorphisms where
  of_iso {X₁ X₂} e hX M hM := by
    obtain ⟨hHom, hExt⟩ := hX M hM
    refine ⟨⟨fun f₁ f₂ ↦ ?_⟩, subsingleton_of_forall_eq 0 fun x ↦ ?_⟩
    · have h : e.hom ≫ f₁ = e.hom ≫ f₂ := hHom.elim _ _
      simpa using congrArg (e.inv ≫ ·) h
    · have hx : (Ext.mk₀ e.hom).comp x (zero_add 1) = 0 := hExt.elim _ 0
      have hcomp := congrArg (fun y ↦ (Ext.mk₀ e.inv).comp y (zero_add 1)) hx
      have h_id_l : (Ext.mk₀ (𝟙 X₂)).comp x (zero_add 1) = x := by simp
      simpa only [Ext.comp_zero,
        ← Ext.comp_assoc (a₁₂ := 0) _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
        Ext.mk₀_comp_mk₀, e.inv_hom_id, h_id_l] using hcomp

instance instIsClosedUnderExtensionsRightPerp {C : Type*} [Category* C] [Abelian C] [HasExt C]
    (X : ObjectProperty C) : (RightPerp X).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ A hA := by
    obtain ⟨hHom₁, hExt₁⟩ := h₁ A hA
    obtain ⟨hHom₃, hExt₃⟩ := h₃ A hA
    refine ⟨subsingleton_of_forall_eq 0 fun φ ↦ ?_, subsingleton_of_forall_eq 0 fun e₂ ↦ ?_⟩
    · have hφg : φ ≫ S.g = 0 := hHom₃.elim _ 0
      let ψ := hS.fIsKernel.lift (KernelFork.ofι φ hφg)
      have hψ : ψ ≫ S.f = φ :=
        hS.fIsKernel.fac (KernelFork.ofι φ hφg) WalkingParallelPair.zero
      rw [← hψ, hHom₁.elim ψ 0, zero_comp]
    · have he₂ : e₂.comp (Ext.mk₀ S.g) (add_zero 1) = 0 := hExt₃.elim _ 0
      obtain ⟨e₁, rfl⟩ := Ext.covariant_sequence_exact₂ A hS e₂ he₂
      rw [hExt₁.elim e₁ 0, Ext.zero_comp]

instance instIsClosedUnderExtensionsLeftPerp {C : Type*} [Category* C] [Abelian C] [HasExt C]
    (Y : ObjectProperty C) : (LeftPerp Y).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ M hM := by
    obtain ⟨hHom₁, hExt₁⟩ := h₁ M hM
    obtain ⟨hHom₃, hExt₃⟩ := h₃ M hM
    refine ⟨subsingleton_of_forall_eq 0 fun φ ↦ ?_, subsingleton_of_forall_eq 0 fun e₂ ↦ ?_⟩
    · have hfφ : S.f ≫ φ = 0 := hHom₁.elim _ 0
      let ψ := hS.gIsCokernel.desc (CokernelCofork.ofπ φ hfφ)
      have hψ : S.g ≫ ψ = φ :=
        hS.gIsCokernel.fac (CokernelCofork.ofπ φ hfφ) WalkingParallelPair.one
      rw [← hψ, hHom₃.elim ψ 0, comp_zero]
    · have he₂ : (Ext.mk₀ S.f).comp e₂ (zero_add 1) = 0 := hExt₁.elim _ 0
      obtain ⟨e₃, rfl⟩ := Ext.contravariant_sequence_exact₂ hS M e₂ he₂
      rw [hExt₃.elim e₃ 0, Ext.comp_zero]

/-- Geigle–Lenzing Proposition 1.1 (`\cite[Prop.~1.1]{GL}`, Section 8.3 bullet 1, lines 1312–1319):
for any class `X` of objects of projective dimension at most $1$ in an abelian category `C`,
`RightPerp X` is a wide subcategory of `C`. -/
theorem isWideSubcategory_rightPerp_of_hasProjectiveDimensionLT_two
    {C : Type*} [Category* C] [Abelian C] [HasExt C] (X : ObjectProperty C)
    (hpd : ∀ A : C, X A → HasProjectiveDimensionLT A 2) :
    IsWideSubcategory (RightPerp X) := by
  have hKer_Coker : ∀ {M₁ M₂ : C} (f : M₁ ⟶ M₂),
      RightPerp X M₁ → RightPerp X M₂ → RightPerp X (kernel f) ∧ RightPerp X (cokernel f) := by
    intro M₁ M₂ f hM₁ hM₂
    let p : M₁ ⟶ Abelian.image f := Abelian.factorThruImage f
    let i : Abelian.image f ⟶ M₂ := Abelian.image.ι f
    have hkp : kernel.ι f ≫ p = 0 :=
      (cancel_mono i).mp (by rw [Category.assoc, Abelian.image.fac, kernel.condition, zero_comp])
    have hLim_p : IsLimit (KernelFork.ofι (kernel.ι f) hkp) :=
      KernelFork.IsLimit.ofι _ hkp
        (fun k hk ↦ kernel.lift f k
          (by rw [← Abelian.image.fac f, ← Category.assoc, hk, zero_comp]))
        (fun _ _ ↦ kernel.lift_ι _ _ _)
        (fun _ _ _ hm ↦ (cancel_mono (kernel.ι f)).mp (hm.trans (kernel.lift_ι _ _ _).symm))
    let S₁ : ShortComplex C := ShortComplex.mk (kernel.ι f) p hkp
    have hS₁ : S₁.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S₁ hLim_p)
        inferInstance inferInstance
    have hic : i ≫ cokernel.π f = 0 :=
      (cancel_epi p).mp (by rw [← Category.assoc, Abelian.image.fac, cokernel.condition, comp_zero])
    have hColim_i : IsColimit (CokernelCofork.ofπ (cokernel.π f) hic) :=
      CokernelCofork.IsColimit.ofπ _ hic
        (fun k hk ↦ cokernel.desc f k
          (by rw [← Abelian.image.fac f, Category.assoc, hk, comp_zero]))
        (fun _ _ ↦ cokernel.π_desc _ _ _)
        (fun _ _ _ hm ↦ (cancel_epi (cokernel.π f)).mp (hm.trans (cokernel.π_desc _ _ _).symm))
    let S₂ : ShortComplex C := ShortComplex.mk i (cokernel.π f) hic
    have hS₂ : S₂.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel S₂ hColim_i)
        inferInstance inferInstance
    have hKer : RightPerp X (kernel f) := fun A hA ↦ by
      obtain ⟨hHom₁, hExt₁⟩ := hM₁ A hA
      obtain ⟨hHom₂, _⟩ := hM₂ A hA
      have hHomI : Subsingleton (A ⟶ Abelian.image f) :=
        subsingleton_of_forall_eq 0 fun g ↦
          (cancel_mono i).mp ((hHom₂.elim (g ≫ i) 0).trans (zero_comp).symm)
      refine ⟨subsingleton_of_forall_eq 0 fun g ↦
          (cancel_mono (kernel.ι f)).mp ((hHom₁.elim (g ≫ kernel.ι f) 0).trans (zero_comp).symm),
        subsingleton_of_forall_eq 0 fun x₁ ↦ ?_⟩
      have hx₁ : x₁.comp (Ext.mk₀ S₁.f) (add_zero 1) = 0 := hExt₁.elim _ 0
      obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ A hS₁ x₁ hx₁ (zero_add 1)
      have hx₃ : x₃ = 0 := Ext.addEquiv₀.injective (by rw [map_zero]; exact hHomI.elim _ 0)
      rw [hx₃, Ext.zero_comp]
    have hCoker : RightPerp X (cokernel f) := fun A hA ↦ by
      have _ : HasProjectiveDimensionLT A 2 := hpd A hA
      obtain ⟨_, hExt₁⟩ := hM₁ A hA
      obtain ⟨hHom₂, hExt₂⟩ := hM₂ A hA
      have hExt2_ker : Subsingleton (Ext A (kernel f) 2) :=
        HasProjectiveDimensionLT.subsingleton A 2 2 le_rfl (kernel f)
      have hExt2_im : Subsingleton (Ext A (Abelian.image f) 2) :=
        HasProjectiveDimensionLT.subsingleton A 2 2 le_rfl (Abelian.image f)
      have hExt1_im : Subsingleton (Ext A (Abelian.image f) 1) :=
        subsingleton_of_forall_eq 0 fun y ↦ by
          have hy : y.comp hS₁.extClass rfl = 0 := hExt2_ker.elim _ 0
          obtain ⟨y₂, rfl⟩ := Ext.covariant_sequence_exact₃ A hS₁ y rfl hy
          rw [hExt₁.elim y₂ 0, Ext.zero_comp]
      refine ⟨subsingleton_of_forall_eq 0 fun g ↦ ?_, subsingleton_of_forall_eq 0 fun z₁ ↦ ?_⟩
      · let z₀ : Ext A (cokernel f) 0 := Ext.mk₀ g
        have hz₀ : z₀.comp hS₂.extClass (zero_add 1) = 0 := hExt1_im.elim _ 0
        obtain ⟨y₀, hy₀⟩ := Ext.covariant_sequence_exact₃ A hS₂ z₀ (zero_add 1) hz₀
        have hy₀_zero : y₀ = 0 :=
          Ext.addEquiv₀.injective (by rw [map_zero]; exact hHom₂.elim _ 0)
        rw [hy₀_zero, Ext.zero_comp] at hy₀
        simpa [z₀] using congrArg Ext.addEquiv₀ hy₀.symm
      · have hz₁ : z₁.comp hS₂.extClass rfl = 0 := hExt2_im.elim _ 0
        obtain ⟨y₁, rfl⟩ := Ext.covariant_sequence_exact₃ A hS₂ z₁ rfl hz₁
        rw [hExt₂.elim y₁ 0, Ext.zero_comp]
    exact ⟨hKer, hCoker⟩
  refine
    { kernels_le := ?_
      cokernels_le := ?_ }
  · rintro K ⟨f, k, hk, ⟨hM₁, hM₂⟩⟩
    let isoK : kernel f ≅ k.pt :=
      IsLimit.conePointUniqueUpToIso (limit.isLimit (parallelPair f 0)) hk
    exact (RightPerp X).prop_of_iso isoK (hKer_Coker f hM₁ hM₂).1
  · rintro Q₀ ⟨f, c, hc, ⟨hM₁, hM₂⟩⟩
    let isoC : cokernel f ≅ c.pt :=
      IsColimit.coconePointUniqueUpToIso (colimit.isColimit (parallelPair f 0)) hc
    exact (RightPerp X).prop_of_iso isoC (hKer_Coker f hM₁ hM₂).2

/-- Proposition 7.3 (lines 1094–1099): for a finite acyclic
quiver $Q$ with finite arrow sets, every $\mathcal{S}_\Sigma = \mathrm{SheafSubcat}\ k\ Q\ U$ is a
wide subcategory of $\mathrm{mod}\text{-}kQ$. -/
theorem isWideSubcategory_sheafSubcat (k : Type u) [Field k] {Q : Type u} [Quiver.{u} Q]
    [Finite Q] [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    IsWideSubcategory (SheafSubcat k Q U) := by
  rw [sheafSubcat_eq_rightPerp_biproduct k hQ U]
  refine isWideSubcategory_rightPerp_of_hasProjectiveDimensionLT_two _ fun A hA ↦ ?_
  cases hA
  exact hasProjectiveDimensionLT_two_modkQ k hQ _

/-- Proposition 7.3, abelian structure on $\mathcal{S}_\Sigma$. -/
@[instance_reducible]
noncomputable def abelianSheafSubcatFullSubcategory (k : Type u) [Field k] {Q : Type u}
    [Quiver.{u} Q] [Finite Q] [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q)
    (U : Set Q) : Abelian (SheafSubcat k Q U).FullSubcategory := by
  have _ := isWideSubcategory_sheafSubcat k hQ U
  exact inferInstance

/-- Proposition 7.3, left exactness of the inclusion $\mathcal{S}_\Sigma \hookrightarrow
\mathrm{mod}\text{-}kQ$. -/
theorem preservesFiniteLimits_sheafSubcat_iota (k : Type u) [Field k] {Q : Type u}
    [Quiver.{u} Q] [Finite Q] [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q)
    (U : Set Q) : PreservesFiniteLimits (ObjectProperty.ι (SheafSubcat k Q U)) := by
  have _ := isWideSubcategory_sheafSubcat k hQ U
  exact inferInstance

/-- Proposition 7.3, right exactness of the inclusion $\mathcal{S}_\Sigma \hookrightarrow
\mathrm{mod}\text{-}kQ$. -/
theorem preservesFiniteColimits_sheafSubcat_iota (k : Type u) [Field k] {Q : Type u}
    [Quiver.{u} Q] [Finite Q] [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q)
    (U : Set Q) : PreservesFiniteColimits (ObjectProperty.ι (SheafSubcat k Q U)) := by
  have _ := isWideSubcategory_sheafSubcat k hQ U
  exact inferInstance

/-- Corollary 6.9 completed intrinsically on $\mathcal{S}_\Sigma$: with respect
to the abelian structure on $\mathcal{S}_\Sigma$, an object $X \in \mathcal{S}_\Sigma$ is projective
if and only if it is isomorphic to a finite biproduct of `sheafIndecProjMod k hQ U u` ($u \in
\Sigma$). -/
theorem projective_sheafSubcat_iff_exists_biproduct (k : Type u) [Field k] {Q : Type u}
    [Quiver.{u} Q] [Finite Q] [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q)
    (U : Set Q) [IsWideSubcategory (SheafSubcat k Q U)]
    (X : (SheafSubcat k Q U).FullSubcategory) :
    let _ : HasFiniteBiproducts (SheafSubcat k Q U).FullSubcategory :=
      Abelian.hasFiniteBiproducts (C := (SheafSubcat k Q U).FullSubcategory)
    Projective X ↔
      ∃ (n : ℕ) (u : Fin n → ReducedQuiver Q U),
        Nonempty (X ≅ ⨁ fun i : Fin n ↦ sheafIndecProjMod k hQ U (u i)) := by
  let _ : HasFiniteBiproducts (SheafSubcat k Q U).FullSubcategory :=
    Abelian.hasFiniteBiproducts (C := (SheafSubcat k Q U).FullSubcategory)
  let _ : ∀ a b : ReducedQuiver Q U, Finite (a ⟶ b) := finite_hom_reducedQuiver hQ U
  let eqv := sheafSubcatEquivModReduced k hQ U
  have _ : eqv.inverse.Additive := eqv.inverse.additive_of_preserves_binary_products
  rw [← eqv.map_projective_iff X, projective_modkQ_iff_exists_biproduct k
    (isAcyclic_reducedQuiver hQ U) (eqv.functor.obj X)]
  constructor
  · rintro ⟨n, u, ⟨e⟩⟩
    refine ⟨n, u, ⟨eqv.unitIso.app X ≪≫ eqv.inverse.mapIso e ≪≫
      eqv.inverse.mapBiproduct (fun i ↦ indecProjMod k (isAcyclic_reducedQuiver hQ U) (u i))⟩⟩
  · rintro ⟨n, u, ⟨e⟩⟩
    refine ⟨n, u, ⟨eqv.functor.mapIso e ≪≫
      eqv.functor.mapBiproduct (fun i ↦ sheafIndecProjMod k hQ U (u i)) ≪≫
      biproduct.mapIso fun i ↦ eqv.counitIso.app _⟩⟩

/-- Proposition 7.3, heredity of $\mathcal{S}_\Sigma$ (lines 1097–1098): every
object of the abelian category $\mathcal{S}_\Sigma$ has projective dimension at most $1$. -/
theorem hasProjectiveDimensionLT_two_sheafSubcat (k : Type u) [Field k] {Q : Type u}
    [Quiver.{u} Q] [Finite Q] [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q)
    (U : Set Q) [IsWideSubcategory (SheafSubcat k Q U)]
    (X : (SheafSubcat k Q U).FullSubcategory) :
    HasProjectiveDimensionLT X 2 := by
  let eqv := sheafSubcatEquivModReduced k hQ U
  rw [← eqv.hasProjectiveDimensionLT_functor_obj_iff X 2]
  exact hasProjectiveDimensionLT_two_modReduced k hQ U (eqv.functor.obj X)

end WideAndProposition73

/-! ### Section 7.2 (Part 2): Proposition 7.4 — Simples in $\mathcal{S}_\Sigma$ and Serre Criterion
-/

section Proposition74

theorem not_isZero_simpleMod_eval_self (k : Type u) [Field k] (Q : Type u) [Quiver.{u} Q] (v : Q) :
    ¬ IsZero ((simpleMod k Q v).eval v) := by
  intro hz
  have hsub : Subsingleton ((simpleMod k Q v).eval v) := ModuleCat.subsingleton_of_isZero hz
  exact TauCeti.simpleRepGenerator_ne_zero k (op v) (hsub.elim _ _)

theorem isZero_simpleMod_eval_of_ne (k : Type u) [Field k] (Q : Type u) [Quiver.{u} Q] {v w : Q}
    (hwv : w ≠ v) : IsZero ((simpleMod k Q v).eval w) :=
  TauCeti.isZero_simpleRep_obj (fun h ↦ hwv (Opposite.op_injective h))

theorem thetaLinear_simpleMod_eq_zero (k : Type u) [Field k] (Q : Type u) [Quiver.{u} Q]
    (v w : Q) : thetaLinear (simpleMod k Q v) w = 0 := by
  ext x ⟨u, a⟩
  change ((TauCeti.simpleRep k Qᵒᵖ (op v)).map a.op.toPath) x = 0
  rw [TauCeti.simpleRep_map_toPath]
  rfl

/-- Sharp repaired form (arrow formulation) of the first claim of Proposition 7.4:
$S_v \in \mathcal{S}_\Sigma$ if and only if $v \in \Sigma$ and no arrow in $Q$ leaves $v$ for a
vertex outside $\Sigma$. -/
theorem sheafSubcat_simpleMod_iff_no_arrow_out (k : Type u) [Field k] (Q : Type u) [Quiver.{u} Q]
    (U : Set Q) (v : Q) :
    SheafSubcat k Q U (simpleMod k Q v) ↔ v ∈ U ∧ ∀ w ∉ U, IsEmpty (v ⟶ w) := by
  let _ : DecidableEq Q := Classical.decEq Q
  constructor
  · intro hS
    have hv : v ∈ U := by
      by_contra hv_not
      have hbij := hS v hv_not
      rw [thetaLinear_simpleMod_eq_zero] at hbij
      have hgen_ne : (TauCeti.simpleRepGenerator k (op v) : (simpleMod k Q v).eval v) ≠ 0 :=
        TauCeti.simpleRepGenerator_ne_zero k (op v)
      exact hgen_ne (hbij.1 rfl)
    refine ⟨hv, fun w hw ↦ ⟨fun a ↦ ?_⟩⟩
    have hbij := hS w hw
    rw [thetaLinear_simpleMod_eq_zero] at hbij
    let y : ∀ p : Σ u : Q, u ⟶ w, (simpleMod k Q v).eval p.1 := fun p ↦
      if hp : p.1 = v then
        cast (congrArg (fun z ↦ ((simpleMod k Q v).eval z : Type u)) hp.symm)
          (TauCeti.simpleRepGenerator k (op v))
      else 0
    obtain ⟨x, hx⟩ := hbij.2 y
    have hy_a : y ⟨v, a⟩ = 0 := by
      simpa using (congrFun hx ⟨v, a⟩).symm
    have hy_val : y ⟨v, a⟩ = TauCeti.simpleRepGenerator k (op v) := by
      simp only [y, ↓reduceDIte]
      rfl
    rw [hy_val] at hy_a
    exact TauCeti.simpleRepGenerator_ne_zero k (op v) hy_a
  · rintro ⟨hv, hno⟩ w hw
    rw [thetaLinear_simpleMod_eq_zero]
    have hwv : w ≠ v := fun h ↦ hw (h ▸ hv)
    have _ : Subsingleton ((simpleMod k Q v).eval w) :=
      ModuleCat.subsingleton_of_isZero (isZero_simpleMod_eval_of_ne k Q hwv)
    have _ : ∀ p : Σ u : Q, u ⟶ w, Subsingleton ((simpleMod k Q v).eval p.1) := fun ⟨u, a⟩ ↦ by
      have huv : u ≠ v := fun h ↦ (hno w hw).false (h ▸ a)
      exact ModuleCat.subsingleton_of_isZero (isZero_simpleMod_eval_of_ne k Q huv)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

theorem exists_arrow_not_mem_of_disjoint_strictInterior {Q : Type u} [Quiver.{u} Q] {U : Set Q}
    {v w : Q} (p : Path v w) (hp : 0 < p.length)
    (hdisj : Disjoint (strictInteriorVertices p) U) (hw : w ∉ U) :
    ∃ y ∉ U, Nonempty (v ⟶ y) := by
  induction p with
  | nil => simp at hp
  | @cons b c g a ih =>
    by_cases hg : g.length = 0
    · have hvb : v = b := Path.eq_of_length_zero g hg
      subst hvb
      exact ⟨c, hw, ⟨a⟩⟩
    · have hg_pos : 0 < g.length := Nat.pos_of_ne_zero hg
      rw [strictInteriorVertices_cons_of_length_pos hg_pos a] at hdisj
      have hb_not : b ∉ U := fun hbU ↦
        Set.disjoint_left.mp hdisj (Set.mem_insert b _) hbU
      have hdisj_g : Disjoint (strictInteriorVertices g) U :=
        Disjoint.mono_left (Set.subset_insert b _) hdisj
      exact ih hg_pos hdisj_g hb_not

/-- Sharp repaired form ($\Sigma$-reduced-path formulation, matching lines 1133–1135 of the paper's
proof) of the first claim of Proposition 7.4:
$S_v \in \mathcal{S}_\Sigma$ if and only if $v \in \Sigma$ and no $\Sigma$-reduced path runs from
$v$ to a vertex outside $\Sigma$. -/
theorem sheafSubcat_simpleMod_iff_no_redPath_out (k : Type u) [Field k] (Q : Type u) [Quiver.{u} Q]
    (U : Set Q) (v : Q) :
    SheafSubcat k Q U (simpleMod k Q v) ↔
      v ∈ U ∧ ∀ w ∉ U, ∀ r : RedPath Q U w, r.src.val ≠ v := by
  rw [sheafSubcat_simpleMod_iff_no_arrow_out]
  refine and_congr_right fun hv ↦ ⟨fun hno w hw r hsrc ↦ ?_, fun hred w hw ↦ ⟨fun a ↦ ?_⟩⟩
  · obtain ⟨y, hy, ⟨a⟩⟩ :=
      exists_arrow_not_mem_of_disjoint_strictInterior r.path r.length_pos r.disjoint_interior hw
    exact (hno y hy).false (hsrc ▸ a)
  · let r : RedPath Q U w :=
      { src := ⟨v, hv⟩
        path := a.toPath
        length_pos := by simp
        disjoint_interior := by simp }
    exact hred w hw r rfl

/-- Successor-closure of a vertex subset $\Sigma \subseteq Q_0$: every path starting in $\Sigma$
ends in $\Sigma$ (Proposition 7.4, line 1122). -/
@[expose] def IsSuccessorClosed (Q : Type*) [Quiver Q] (U : Set Q) : Prop :=
  ∀ u ∈ U, ∀ w : Q, Nonempty (Path u w) → w ∈ U

theorem isSuccessorClosed_iff_forall_arrow_mem (Q : Type*) [Quiver Q] (U : Set Q) :
    IsSuccessorClosed Q U ↔ ∀ u ∈ U, ∀ w ∉ U, IsEmpty (u ⟶ w) := by
  constructor
  · intro hsucc u hu w hw
    exact ⟨fun a ↦ hw (hsucc u hu w ⟨a.toPath⟩)⟩
  · intro harr u hu w ⟨p⟩
    induction p with
    | nil => exact hu
    | @cons b c _ a ih =>
      by_contra hc
      exact (harr b ih c hc).false a

theorem finrank_eval_eq_of_shortExact (k : Type u) [Field k] {Q : Type u} [Quiver.{u} Q]
    {S : ShortComplex (ModkQ k Q)} (hS : S.ShortExact) (x : Q) :
    Module.finrank k (S.X₂.eval x) =
      Module.finrank k (S.X₁.eval x) + Module.finrank k (S.X₃.eval x) := by
  let evalAt : ModkQ k Q ⥤ ModuleCat.{u} k :=
    ObjectProperty.ι _ ⋙ (CategoryTheory.evaluation _ _).obj (ofVertex (op x))
  have _ : PreservesFiniteLimits evalAt := comp_preservesFiniteLimits _ _
  have _ : PreservesFiniteColimits evalAt := comp_preservesFiniteColimits _ _
  have hSx : (S.map evalAt).ShortExact := hS.map_of_exact evalAt
  have hker : LinearMap.range ((S.map evalAt).f).hom =
      LinearMap.ker ((S.map evalAt).g).hom := hSx.exact.moduleCat_range_eq_ker
  have hinj : Function.Injective ((S.map evalAt).f).hom := hSx.moduleCat_injective_f
  have hsurj : Function.Surjective ((S.map evalAt).g).hom := hSx.moduleCat_surjective_g
  have _ : FiniteDimensional k (S.map evalAt).X₂ :=
    TauCeti.isFinDim_iff.mp S.X₂.property (ofVertex (op x))
  have hrk := LinearMap.finrank_range_add_finrank_ker ((S.map evalAt).g).hom
  have hr_g : Module.finrank k (LinearMap.range ((S.map evalAt).g).hom) =
      Module.finrank k (S.X₃.eval x) :=
    (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hsurj)).finrank_eq
  have hr_f : Module.finrank k (LinearMap.ker ((S.map evalAt).g).hom) =
      Module.finrank k (S.X₁.eval x) := by
    rw [← hker]
    exact (LinearEquiv.ofInjective ((S.map evalAt).f).hom hinj).finrank_eq.symm
  have hX₂ : Module.finrank k (S.map evalAt).X₂ = Module.finrank k (S.X₂.eval x) := rfl
  omega

/-- Strong-induction support characterization of Serre classes in `ModkQ k Q`
(`\cite[Prop.~5.3]{GL}`, proof of Proposition 7.4, lines 1139–1141 & Proposition 8.1): for any
Serre class `P` in `ModkQ k Q`, $M \in P$ iff $S_x \in P$ for every vertex $x$ with $M(x) \neq 0$.
-/
theorem serre_iff_forall_eval_not_isZero (k : Type u) [Field k] {Q : Type u} [Quiver.{u} Q]
    [Finite Q] (hQ : Quiver.IsAcyclic Q) (P : ObjectProperty (ModkQ k Q)) [P.IsSerreClass]
    (M : ModkQ k Q) :
    P M ↔ ∀ x : Q, ¬ IsZero (M.eval x) → P (simpleMod k Q x) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  suffices ∀ n : ℕ, ∀ N : ModkQ k Q, (∑ x : Q, Module.finrank k (N.eval x)) = n →
      (P N ↔ ∀ x : Q, ¬ IsZero (N.eval x) → P (simpleMod k Q x)) from
    this _ M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N hn
    by_cases hN_zero : IsZero N
    · refine ⟨fun _ x hx ↦ False.elim (hx ?_), fun _ ↦ P.prop_of_isZero hN_zero⟩
      exact (Functor.map_isZero (ObjectProperty.ι _) hN_zero).obj (ofVertex (op x))
    · have hN_obj : ¬ IsZero N.obj := fun hz ↦
        hN_zero (by
          rw [IsZero.iff_id_eq_zero]
          exact (ObjectProperty.ι _).map_injective (hz.eq_of_src _ _))
      obtain ⟨u_op, f₀, hf₀⟩ :=
        TauCeti.exists_mono_simpleRep_of_not_isZero (isAcyclic_opposite hQ) hN_obj
      obtain ⟨u, rfl⟩ : ∃ u : Q, op u = u_op := ⟨u_op.unop, Opposite.op_unop u_op⟩
      have _ := hf₀
      let f : simpleMod k Q u ⟶ N := ObjectProperty.homMk f₀
      have _ : Mono f :=
        ⟨fun g₁ g₂ h ↦ (ObjectProperty.ι _).map_injective
          ((cancel_mono f₀).mp (congrArg (ObjectProperty.ι _).map h))⟩
      let S : ShortComplex (ModkQ k Q) :=
        ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
      have hS : S.ShortExact :=
        ShortComplex.ShortExact.mk'
          (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel f))
          inferInstance inferInstance
      let evalAt (x : Q) : ModkQ k Q ⥤ ModuleCat.{u} k :=
        ObjectProperty.ι _ ⋙ (CategoryTheory.evaluation _ _).obj (ofVertex (op x))
      have hSx (x : Q) : (S.map (evalAt x)).ShortExact := by
        have _ : PreservesFiniteLimits (evalAt x) := comp_preservesFiniteLimits _ _
        have _ : PreservesFiniteColimits (evalAt x) := comp_preservesFiniteColimits _ _
        exact hS.map_of_exact (evalAt x)
      have hdim_eq : ∀ x : Q,
          Module.finrank k (N.eval x) =
            Module.finrank k ((simpleMod k Q u).eval x) +
              Module.finrank k ((cokernel f).eval x) :=
        fun x ↦ finrank_eval_eq_of_shortExact k hS x
      have hu_pos : 0 < Module.finrank k ((simpleMod k Q u).eval u) := by
        have _ : Nontrivial ((simpleMod k Q u).eval u) :=
          ⟨⟨TauCeti.simpleRepGenerator k (op u), 0, TauCeti.simpleRepGenerator_ne_zero k (op u)⟩⟩
        exact Module.finrank_pos
      have hsum_lt : ∑ x : Q, Module.finrank k ((cokernel f).eval x) < n := by
        rw [← hn]
        have hsum_eq : ∑ x : Q, Module.finrank k (N.eval x) =
            ∑ x : Q, Module.finrank k ((simpleMod k Q u).eval x) +
              ∑ x : Q, Module.finrank k ((cokernel f).eval x) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ hdim_eq x
        have hpos_sum : 0 < ∑ x : Q, Module.finrank k ((simpleMod k Q u).eval x) :=
          lt_of_lt_of_le hu_pos
            (Finset.single_le_sum (f := fun x ↦ Module.finrank k ((simpleMod k Q u).eval x))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))
        omega
      have ih_cok := ih _ hsum_lt (cokernel f) rfl
      have hsupp : ∀ x : Q,
          ¬ IsZero (N.eval x) ↔ x = u ∨ ¬ IsZero ((cokernel f).eval x) := fun x ↦ by
        have hzero_iff : IsZero (N.eval x) ↔
            IsZero ((simpleMod k Q u).eval x) ∧ IsZero ((cokernel f).eval x) := by
          let Pz : ObjectProperty (ModuleCat.{u} k) := IsZero
          exact Pz.prop_iff_of_shortExact (hSx x)
        have hsimple_zero : IsZero ((simpleMod k Q u).eval x) ↔ x ≠ u :=
          ⟨fun hz hxu ↦ not_isZero_simpleMod_eval_self k Q u (hxu ▸ hz),
           fun hne ↦ isZero_simpleMod_eval_of_ne k Q hne⟩
        rw [hzero_iff, hsimple_zero]
        tauto
      rw [P.prop_iff_of_shortExact hS]
      change P (simpleMod k Q u) ∧ P (cokernel f) ↔ _
      rw [ih_cok]
      constructor
      · rintro ⟨hPu, hPcok⟩ x hx
        rcases (hsupp x).mp hx with rfl | hxc
        · exact hPu
        · exact hPcok x hxc
      · intro hall
        refine ⟨hall u ((hsupp u).mpr (Or.inl rfl)), fun x hxc ↦ ?_⟩
        exact hall x ((hsupp x).mpr (Or.inr hxc))

/-- Proposition 7.4, support identification when $\Sigma$ is successor-closed
(lines 1123–1124 & 1146–1148): $\mathcal{S}_\Sigma$ is precisely the subcategory `ModOff k Q Uᶜ`
of representations supported on $\Sigma$. -/
theorem sheafSubcat_eq_modOff_compl_of_isSuccessorClosed (k : Type u) [Field k] {Q : Type u}
    [Quiver.{u} Q] [Finite Q] (hQ : Quiver.IsAcyclic Q) {U : Set Q}
    (hU : IsSuccessorClosed Q U) :
    SheafSubcat k Q U = ModOff k Q Uᶜ := by
  ext M
  constructor
  · intro hM w hw
    have hwU : w ∉ U := hw
    refine (wellFounded_incoming hQ).induction
      (C := fun z : Q ↦ z ∉ U → IsZero (M.eval z)) w
      (fun z ih hzU ↦ ?_) hwU
    have _ : ∀ p : Σ v : Q, v ⟶ z, Subsingleton (M.eval p.1) := fun ⟨v, a⟩ ↦ by
      have hvU : v ∉ U := fun hv ↦ hzU (hU v hv z ⟨a.toPath⟩)
      exact ModuleCat.subsingleton_of_isZero (ih v ⟨a⟩ hvU)
    have hbij := hM z hzU
    have _ : Subsingleton (M.eval z) :=
      ⟨fun x₁ x₂ ↦ hbij.1 (Subsingleton.elim _ _)⟩
    exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  · intro hM w hwU
    have hz_w : IsZero (M.eval w) := hM w hwU
    have _ : Subsingleton (M.eval w) := ModuleCat.subsingleton_of_isZero hz_w
    have _ : ∀ p : Σ v : Q, v ⟶ w, Subsingleton (M.eval p.1) := fun ⟨v, a⟩ ↦ by
      have hvU : v ∉ U := fun hv ↦ hwU (hU v hv w ⟨a.toPath⟩)
      exact ModuleCat.subsingleton_of_isZero (hM v hvU)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- Proposition 7.4, main Serre characterization (lines
1120–1123): $\mathcal{S}_\Sigma$ is a Serre subcategory of $\mathrm{mod}\text{-}kQ$ if and only if
$\Sigma$ is closed under successors. -/
theorem isSerreClass_sheafSubcat_iff_isSuccessorClosed (k : Type u) [Field k] {Q : Type u}
    [Quiver.{u} Q] [Finite Q] [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q)
    (U : Set Q) :
    (SheafSubcat k Q U).IsSerreClass ↔ IsSuccessorClosed Q U := by
  constructor
  · intro hSerre
    have _ := hSerre
    rw [isSuccessorClosed_iff_forall_arrow_mem]
    intro u hu
    suffices SheafSubcat k Q U (simpleMod k Q u) from
      ((sheafSubcat_simpleMod_iff_no_arrow_out k Q U u).mp this).2
    let u₀ : ReducedQuiver Q U := ⟨u, hu⟩
    let N : ModkQ k (ReducedQuiver Q U) := simpleMod k (ReducedQuiver Q U) u₀
    let M : ModkQ k Q := (coindMod k hQ U).obj N
    have hM_sheaf : SheafSubcat k Q U M := sheafSubcat_coindMod k hQ U N
    have hMu_nonzero : ¬ IsZero (M.eval u) := by
      intro hz
      have hN_zero : IsZero (N.eval u₀) :=
        hz.of_iso ((((CategoryTheory.evaluation _ _).obj (ofVertex (op u₀))).mapIso
          ((ObjectProperty.ι _).mapIso ((coindResIso k hQ U).app N))).symm)
      exact not_isZero_simpleMod_eval_self k (ReducedQuiver Q U) u₀ hN_zero
    exact (serre_iff_forall_eval_not_isZero k hQ (SheafSubcat k Q U) M).mp hM_sheaf u hMu_nonzero
  · intro hU
    rw [sheafSubcat_eq_modOff_compl_of_isSuccessorClosed k hQ hU]
    infer_instance

theorem path_eq_toPath_of_isSuccessorClosed {Q : Type u} [Quiver.{u} Q] {U : Set Q}
    (hU : IsSuccessorClosed Q U) {u₀ : Q} (hu : u₀ ∈ U) :
    ∀ {w₀ : Q} (p : Path u₀ w₀), 0 < p.length → Disjoint (strictInteriorVertices p) U →
      ∃ a : u₀ ⟶ w₀, p = a.toPath
  | _, .nil, hp, _ => False.elim (Nat.lt_irrefl 0 hp)
  | _, @Path.cons _ _ _ b _ g a, _, hdisj => by
    by_cases hg : g.length = 0
    · have hub : u₀ = b := Path.eq_of_length_zero g hg
      subst hub
      have hgnil : g = Path.nil := Path.eq_nil_of_length_zero g hg
      subst hgnil
      exact ⟨a, rfl⟩
    · exfalso
      have hg_pos : 0 < g.length := Nat.pos_of_ne_zero hg
      rw [strictInteriorVertices_cons_of_length_pos hg_pos a] at hdisj
      exact Set.disjoint_left.mp hdisj (Set.mem_insert b _) (hU u₀ hu b ⟨g⟩)

/-- Proposition 7.4, full-subquiver identification (lines 1122–1123 &
1148–1150): when $\Sigma$ is successor-closed, arrows $u \to w$ in the reduced quiver $Q_\Sigma$
are canonically in bijection with arrows $u \to w$ of $Q$ (so $Q_\Sigma$ is the full subquiver on
$\Sigma$). -/
noncomputable def reducedQuiverHomEquivOfIsSuccessorClosed {Q : Type u} [Quiver.{u} Q] {U : Set Q}
    (hU : IsSuccessorClosed Q U) (u w : ReducedQuiver Q U) :
    (u ⟶ w) ≃ (u.val ⟶ w.val) :=
  Equiv.ofBijective
    (fun a : u.val ⟶ w.val ↦
      ({ path := a.toPath
         length_pos := by simp
         disjoint_interior := by simp } : u ⟶ w))
    ⟨fun a₁ a₂ h ↦ by
      have hp : a₁.toPath = a₂.toPath := congrArg ReducedArrow.path h
      exact (Path.hom_heq_of_cons_eq_cons hp).eq,
     fun e ↦ by
      obtain ⟨a, ha⟩ :=
        path_eq_toPath_of_isSuccessorClosed hU u.prop e.path e.length_pos e.disjoint_interior
      exact ⟨a, ReducedArrow.ext ha.symm⟩⟩ |>.symm

end Proposition74

/-! ### Section 8.4 & Section 7.3: Intrinsic Characterization (Prop. 8.1) and Wide Lattice (Prop.
7.5) -/

section Proposition81And75

/-- Every Serre class `P` in `ModkQ k Q` is `ModOff` for the set of vertices $u$ whose simple module
$S_u$ does not lie in `P` (`\cite[Prop.~5.3]{GL}`, proof of Proposition 8.1). -/
theorem eq_modOff_of_isSerreClass (k : Type u) [Field k] {Q : Type u} [Quiver.{u} Q] [Finite Q]
    (hQ : Quiver.IsAcyclic Q) (P : ObjectProperty (ModkQ k Q)) [P.IsSerreClass] :
    P = ModOff k Q { u : Q | ¬ P (simpleMod k Q u) } := by
  ext M
  rw [serre_iff_forall_eval_not_isZero k hQ P M]
  refine ⟨fun h u hu ↦ ?_, fun h x hx ↦ ?_⟩
  · by_contra hMu
    exact hu (h u hMu)
  · by_contra hPx
    exact hx (h x hPx)

/-- Left perpendicular of $\mathcal{S}_\Sigma$: ${}^\perp(\mathcal{S}_\Sigma) =
\mathrm{mod}_{Q_0 \setminus \Sigma}$ (proof of Proposition 8.1, lines 1400–1404). -/
theorem leftPerp_sheafSubcat_eq_modOff (k : Type u) [Field k] {Q : Type u} [Quiver.{u} Q]
    [Finite Q] [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    LeftPerp (SheafSubcat k Q U) = ModOff k Q U := by
  ext X
  constructor
  · intro hX
    rw [← isZero_resMod_iff k Q U X, IsZero.iff_id_eq_zero]
    let Y : ModkQ k Q := (coindMod k hQ U).obj ((resMod k Q U).obj X)
    have hY : SheafSubcat k Q U Y := sheafSubcat_coindMod k hQ U ((resMod k Q U).obj X)
    have hHom : Subsingleton (X ⟶ Y) := (hX Y hY).1
    have hunit_zero : (resCoindAdjunction k hQ U).unit.app X = 0 := hHom.elim _ 0
    have htri := (resCoindAdjunction k hQ U).left_triangle_components X
    rw [hunit_zero, Functor.map_zero, zero_comp] at htri
    exact htri.symm
  · intro hX
    let _ : Fintype Q := Fintype.ofFinite Q
    suffices ∀ n : ℕ, ∀ Z : ModkQ k Q, (∑ x : Q, Module.finrank k (Z.eval x)) = n →
        ModOff k Q U Z → LeftPerp (SheafSubcat k Q U) Z from
      this _ X rfl hX
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Z hn hZ
      by_cases hZ_zero : IsZero Z
      · exact (LeftPerp (SheafSubcat k Q U)).prop_of_isZero hZ_zero
      · have hZ_obj : ¬ IsZero Z.obj := fun hz ↦
          hZ_zero (by
            rw [IsZero.iff_id_eq_zero]
            exact (ObjectProperty.ι _).map_injective (hz.eq_of_src _ _))
        obtain ⟨v_op, f₀, hf₀⟩ :=
          TauCeti.exists_mono_simpleRep_of_not_isZero (isAcyclic_opposite hQ) hZ_obj
        obtain ⟨v, rfl⟩ : ∃ v : Q, op v = v_op := ⟨v_op.unop, Opposite.op_unop v_op⟩
        have _ := hf₀
        let f : simpleMod k Q v ⟶ Z := ObjectProperty.homMk f₀
        have _ : Mono f :=
          ⟨fun g₁ g₂ h ↦ (ObjectProperty.ι _).map_injective
            ((cancel_mono f₀).mp (congrArg (ObjectProperty.ι _).map h))⟩
        let S : ShortComplex (ModkQ k Q) :=
          ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
        have hS : S.ShortExact :=
          ShortComplex.ShortExact.mk'
            (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel f))
            inferInstance inferInstance
        have hZ_serre := (ModOff k Q U).prop_iff_of_shortExact hS |>.mp hZ
        have hv_not : v ∉ U := fun hvU ↦
          not_isZero_simpleMod_eval_self k Q v (hZ_serre.1 v hvU)
        have hSimple_perp : LeftPerp (SheafSubcat k Q U) (simpleMod k Q v) := by
          intro M hM
          have hM_perp : RightPerp (ObjectProperty.singleton (simpleMod k Q v)) M := by
            rw [rightPerp_simpleMod_iff_bijective_thetaLinear k hQ v M]
            exact hM v hv_not
          exact hM_perp (simpleMod k Q v) ⟨()⟩
        have hdim_eq : ∀ x : Q,
            Module.finrank k (Z.eval x) =
              Module.finrank k ((simpleMod k Q v).eval x) +
                Module.finrank k ((cokernel f).eval x) :=
          fun x ↦ finrank_eval_eq_of_shortExact k hS x
        have hv_pos : 0 < Module.finrank k ((simpleMod k Q v).eval v) := by
          have _ : Nontrivial ((simpleMod k Q v).eval v) :=
            ⟨⟨TauCeti.simpleRepGenerator k (op v), 0,
              TauCeti.simpleRepGenerator_ne_zero k (op v)⟩⟩
          exact Module.finrank_pos
        have hsum_lt : ∑ x : Q, Module.finrank k ((cokernel f).eval x) < n := by
          rw [← hn]
          have hsum_eq : ∑ x : Q, Module.finrank k (Z.eval x) =
              ∑ x : Q, Module.finrank k ((simpleMod k Q v).eval x) +
                ∑ x : Q, Module.finrank k ((cokernel f).eval x) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ hdim_eq x
          have hpos_sum : 0 < ∑ x : Q, Module.finrank k ((simpleMod k Q v).eval x) :=
            lt_of_lt_of_le hv_pos
              (Finset.single_le_sum (f := fun x ↦ Module.finrank k ((simpleMod k Q v).eval x))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v))
          omega
        have hCok_perp := ih _ hsum_lt (cokernel f) rfl hZ_serre.2
        exact (LeftPerp (SheafSubcat k Q U)).prop_X₂_of_shortExact hS hSimple_perp hCok_perp

/-- Right perpendicular of $\mathrm{mod}_{Q_0 \setminus \Sigma}$: $(\mathrm{mod}_{Q_0 \setminus
\Sigma})^\perp = \mathcal{S}_\Sigma$ (`\cite[Cor.~1.5(a)]{GL}`, proof of Proposition 8.1). -/
theorem rightPerp_modOff_eq_sheafSubcat (k : Type u) [Field k] {Q : Type u} [Quiver.{u} Q]
    [Finite Q] [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    RightPerp (ModOff k Q U) = SheafSubcat k Q U := by
  apply le_antisymm
  · intro M hM w hwU
    rw [← rightPerp_simpleMod_iff_bijective_thetaLinear k hQ w M]
    intro A hA
    cases hA
    refine hM (simpleMod k Q w) fun u huU ↦ ?_
    have huw : u ≠ w := fun h ↦ hwU (h ▸ huU)
    exact isZero_simpleMod_eval_of_ne k Q huw
  · rw [← leftPerp_sheafSubcat_eq_modOff k hQ U]
    exact le_rightPerp_leftPerp (SheafSubcat k Q U)

/-- Proposition 8.1 (lines 1385–1394): a full subcategory $\mathcal{W}
\subseteq \mathrm{mod}\text{-}kQ$ is a sheaf subcategory ($\mathcal{W} = \mathcal{S}_\Sigma$ for
some $\Sigma \subseteq Q_0$) if and only if $\mathcal{W} = ({}^\perp\mathcal{W})^\perp$ and
${}^\perp\mathcal{W}$ is a Serre subcategory. -/
theorem exists_sheafSubcat_iff_doublePerp_and_isSerreClass (k : Type u) [Field k] {Q : Type u}
    [Quiver.{u} Q] [Finite Q] [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q)
    (W : ObjectProperty (ModkQ k Q)) :
    (∃ U : Set Q, W = SheafSubcat k Q U) ↔
      W = RightPerp (LeftPerp W) ∧ (LeftPerp W).IsSerreClass := by
  constructor
  · rintro ⟨U, rfl⟩
    rw [leftPerp_sheafSubcat_eq_modOff k hQ U, rightPerp_modOff_eq_sheafSubcat k hQ U]
    exact ⟨rfl, inferInstance⟩
  · rintro ⟨hW, hSerre⟩
    have _ := hSerre
    let U : Set Q := { u : Q | ¬ LeftPerp W (simpleMod k Q u) }
    refine ⟨U, ?_⟩
    rw [hW, eq_modOff_of_isSerreClass k hQ (LeftPerp W), rightPerp_modOff_eq_sheafSubcat k hQ U]

/-- Proposition 7.5, order-reflection & monotonicity (lines 1182–1188):
$\mathcal{S}_{\Sigma_1} \subseteq \mathcal{S}_{\Sigma_2} \iff \Sigma_1 \subseteq \Sigma_2$. -/
theorem sheafSubcat_le_iff (k : Type u) [Field k] {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) (U₁ U₂ : Set Q) :
    SheafSubcat k Q U₁ ≤ SheafSubcat k Q U₂ ↔ U₁ ⊆ U₂ := by
  constructor
  · intro hle u hu₁
    by_contra hu₂
    have hperp : ModOff k Q U₂ ≤ ModOff k Q U₁ := by
      rw [← leftPerp_sheafSubcat_eq_modOff k hQ U₂, ← leftPerp_sheafSubcat_eq_modOff k hQ U₁]
      exact leftPerp_antitone hle
    have hSu_in₂ : ModOff k Q U₂ (simpleMod k Q u) := fun x hx₂ ↦
      isZero_simpleMod_eval_of_ne k Q (fun h ↦ hu₂ (h ▸ hx₂))
    exact not_isZero_simpleMod_eval_self k Q u (hperp _ hSu_in₂ u hu₁)
  · intro hsub M hM w hw₂
    exact hM w fun hw₁ ↦ hw₂ (hsub hw₁)

/-- Bundled wide subcategory of an abelian category `C`, ordered by inclusion (Proposition 7.5). -/
@[expose] def WideSubcategory (C : Type*) [Category* C] [Abelian C] : Type _ :=
  { W : ObjectProperty C // IsWideSubcategory W }

namespace WideSubcategory

/-- Underlying predicate on objects of `C`. -/
@[expose] def prop {C : Type*} [Category* C] [Abelian C] (W : WideSubcategory C) :
    ObjectProperty C :=
  W.1

/-- Wide-subcategory proof (contains zero, closed under isos, kernels, cokernels, extensions). -/
theorem isWide {C : Type*} [Category* C] [Abelian C] (W : WideSubcategory C) :
    IsWideSubcategory W.prop :=
  W.2

@[ext]
theorem ext {C : Type*} [Category* C] [Abelian C] {W₁ W₂ : WideSubcategory C}
    (h : W₁.prop = W₂.prop) : W₁ = W₂ :=
  Subtype.ext h

end WideSubcategory

instance instPartialOrderWideSubcategory (C : Type*) [Category* C] [Abelian C] :
    PartialOrder (WideSubcategory C) :=
  PartialOrder.lift WideSubcategory.prop fun _ _ ↦ WideSubcategory.ext

@[simp]
theorem wideSubcategory_le_iff {C : Type*} [Category* C] [Abelian C]
    (W₁ W₂ : WideSubcategory C) : W₁ ≤ W₂ ↔ W₁.prop ≤ W₂.prop :=
  Iff.rfl

/-- Proposition 7.5, Boolean anti-isomorphism $\Sigma \mapsto G_\Sigma$ from $2^{Q_0}$ onto the
lattice of Grothendieck topologies on $\mathrm{Paths}(Q)$ (lines 1162–1164). -/
noncomputable def subcatTopologyOrderIso {Q : Type u} [Quiver.{u} Q] [Finite Q]
    [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) :
    (Set Q)ᵒᵈ ≃o GrothendieckTopology (Paths Q) :=
  grothendieckTopologyOrderIsoSetDual hQ

/-- Proposition 7.5, injective order-preserving map $\Sigma \mapsto \mathcal{S}_\Sigma$ from
$2^{Q_0}$ into the poset of wide subcategories of $\mathrm{mod}\text{-}kQ$
(lines 1164–1166). -/
@[expose] noncomputable def sheafWideOrderEmbedding (k : Type u) [Field k] {Q : Type u}
    [Quiver.{u} Q] [Finite Q] [∀ x y : Q, Finite (x ⟶ y)] (hQ : Quiver.IsAcyclic Q) :
    Set Q ↪o WideSubcategory (ModkQ k Q) :=
  OrderEmbedding.ofMapLEIff
    (fun U ↦ Subtype.mk (SheafSubcat k Q U) (isWideSubcategory_sheafSubcat k hQ U))
    (fun U₁ U₂ ↦ sheafSubcat_le_iff k hQ U₁ U₂)

end Proposition81And75

end Papers.arxiv_2510_23580
