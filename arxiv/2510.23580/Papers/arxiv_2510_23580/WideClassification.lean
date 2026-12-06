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

public import Papers.arxiv_2510_23580.Examples
public import Papers.arxiv_2510_23580.PerpendicularWide
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Proposition 7.4 Counterexample, Complete $A_2$ Wide Lattice, and $A_n$ Serre Count

This module completes the linear-representation worked examples, classifications, and
counterexamples of Sections 6.6, 7.2, 7.4, and 8.4 of arXiv:2510.23580:

* **Proposition 7.4 Counterexample (`counterexample_prop74_unreduced_path`,
  `not_prop74_literal_unreduced_path`)**:
  - On equioriented $A_3 = (1 \xrightarrow{a} 2 \xrightarrow{b} 3)$ with $\Sigma = \{1, 2\}$ and
    $v = 1$, $S_1 \in \mathcal{S}_{\{1, 2\}}$ holds even though the composite path $ba : 1 \to 2 \to
    3$ leads outside $\Sigma$ (refuting the unreduced-path wording in the first sentence of
    Proposition 7.4 while confirming our sharp repaired characterizations
    `sheafSubcat_simpleMod_iff_no_arrow_out` and `sheafSubcat_simpleMod_iff_no_redPath_out`).
* **Section 7.2 Remark (`singleArrow_sheafSubcat_v1_not_subobjects_not_quotients`)**:
  - On $A_2 = (1 \xrightarrow{a} 2)$ with $\Sigma = \{1\}$, $P(2) \in \mathcal{S}_{\{1\}}$ admits
    both a subobject and a quotient outside $\mathcal{S}_{\{1\}}$, so $\mathcal{S}_{\{1\}}$ is
    neither Serre, nor a torsion class, nor a torsion-free class.
* **Sections 7.4 & 8.4**:
  - Complete classification of all $5 = C_3$ wide subcategories of $\mathrm{mod}\text{-}kA_2$
    (`wideSubcategory_singleArrow_classification`, `wideSubcategorySingleArrowEquiv`,
    `card_wideSubcategory_singleArrow`);
  - Verification of the left-perpendicular asymmetry on the missing fifth wide subcategory
    `missingFifthWideA2` ($\langle S_1 \rangle$): it is Serre and satisfies double-perpendicular
    closure, yet ${}^\perp\langle S_1 \rangle = \mathcal{S}_{\{1\}}$ is not Serre, so $\langle S_1
    \rangle$ is not a sheaf subcategory (`leftPerp_missingFifthWideA2`,
    `not_isSerreClass_leftPerp_missingFifthWideA2`, `not_exists_sheafSubcat_missingFifthWideA2`).
* **Section 7.4 $A_n$ Serre Count (`card_isSuccessorClosed_equiorientedAn`,
  `card_isSerreClass_sheafSubcat_equiorientedAn`)**:
  - On equioriented $A_n$, exactly $n + 1$ of the $2^n$ sheaf subcategories are Serre.
-/

public section

namespace Papers.arxiv_2510_23580

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite Quiver TauCeti
open scoped ModuleCat ZeroObject

/-! ### Counterexample to Proposition 7.4's First Sentence -/

section Prop74Counterexample

/-- Counterexample to the literal unreduced-path phrasing in Proposition
7.4's first sentence (lines 1119–1120):
on $Q = A_3 = (1 \xrightarrow{a} 2 \xrightarrow{b} 3)$ with $\Sigma = \{1, 2\}$ and $v = 1$,
$S_1 \in \mathcal{S}_{\{1, 2\}}$ holds even though the composite path $ba : 1 \to 2 \to 3$ in $Q$
leads from $1 \in \Sigma$ to $3 \notin \Sigma$ (because $ba$ visits interior vertex $2 \in \Sigma$
and is not $\Sigma$-reduced). -/
theorem counterexample_prop74_unreduced_path (k : Type) [Field k] :
    let U : Set EquiorientedA3 := {.v1, .v2}
    EquiorientedA3.v1 ∈ U ∧
      EquiorientedA3.v3 ∉ U ∧
      Nonempty (Path EquiorientedA3.v1 EquiorientedA3.v3) ∧
      SheafSubcat k EquiorientedA3 U (simpleMod k EquiorientedA3 .v1) := by
  intro U
  refine ⟨by simp [U], by simp [U], ⟨(a3ArrowA.toPath).cons a3ArrowB⟩, ?_⟩
  rw [sheafSubcat_simpleMod_iff_no_arrow_out]
  refine ⟨by simp [U], fun w hw ↦ ⟨fun e ↦ ?_⟩⟩
  cases w with
  | v1 => exact hw (by simp [U])
  | v2 => exact hw (by simp [U])
  | v3 => exact nomatch e.down

/-- Corollary of `counterexample_prop74_unreduced_path`: the literal biconditional
"$S_v \in \mathcal{S}_\Sigma \iff v \in \Sigma \wedge \forall w \notin \Sigma,\ \mathrm{IsEmpty}
(\mathrm{Path}\ v\ w)$" is false on `EquiorientedA3` at $\Sigma = \{1, 2\}$, $v = 1$. -/
theorem not_prop74_literal_unreduced_path (k : Type) [Field k] :
    ¬ (SheafSubcat k EquiorientedA3 {.v1, .v2} (simpleMod k EquiorientedA3 .v1) ↔
        (EquiorientedA3.v1 ∈ ({.v1, .v2} : Set EquiorientedA3) ∧
          ∀ w ∉ ({.v1, .v2} : Set EquiorientedA3), IsEmpty (Path .v1 w))) := by
  obtain ⟨_, hv3_not, ⟨p⟩, hS1⟩ := counterexample_prop74_unreduced_path k
  intro hiff
  exact ((hiff.mp hS1).2 .v3 hv3_not).false p

end Prop74Counterexample

/-! ### Explicit Representation & Morphism Constructors on `SingleArrowQuiver` -/

section SingleArrowToolkit

instance instSubsingletonHomSingleArrow (a b : SingleArrowQuiver) : Subsingleton (a ⟶ b) := by
  cases a <;> cases b <;> dsimp [Quiver.Hom] <;> infer_instance

instance instSubsingletonHomSingleArrowOp (a b : SingleArrowQuiverᵒᵖ) : Subsingleton (a ⟶ b) :=
  ⟨fun e₁ e₂ ↦ congrArg Quiver.Hom.op (Subsingleton.elim e₁.unop e₂.unop)⟩

theorem appHom_id {k : Type} [Field k] {Q : Type} [Quiver.{0} Q]
    (M : ModkQ k Q) (v : Q) :
    ModkQ.appHom (𝟙 M) v = 𝟙 (M.eval v) :=
  rfl

@[simp]
theorem hom_appHom_id {k : Type} [Field k] {Q : Type} [Quiver.{0} Q]
    (M : ModkQ k Q) (v : Q) :
    (ModkQ.appHom (𝟙 M) v).hom = LinearMap.id :=
  rfl

@[simp]
theorem hom_appHom_comp {k : Type} [Field k] {Q : Type} [Quiver.{0} Q]
    {X Y Z : ModkQ k Q} (f : X ⟶ Y) (g : Y ⟶ Z) (v : Q) :
    (ModkQ.appHom (f ≫ g) v).hom = (ModkQ.appHom g v).hom.comp (ModkQ.appHom f v).hom :=
  rfl

@[simp]
theorem hom_appHom_zero {k : Type} [Field k] {Q : Type} [Quiver.{0} Q]
    (M N : ModkQ k Q) (v : Q) :
    (ModkQ.appHom (0 : M ⟶ N) v).hom = 0 :=
  rfl

@[simp]
theorem appHom_add {k : Type} [Field k] {Q : Type} [Quiver.{0} Q]
    {M N : ModkQ k Q} (f g : M ⟶ N) (v : Q) :
    ModkQ.appHom (f + g) v = ModkQ.appHom f v + ModkQ.appHom g v :=
  rfl

theorem appHom_sum {k : Type} [Field k] {Q : Type} [Quiver.{0} Q]
    {M N : ModkQ k Q} {ι : Type*} (s : Finset ι) (F : ι → (M ⟶ N)) (v : Q) :
    ModkQ.appHom (∑ i ∈ s, F i) v = ∑ i ∈ s, ModkQ.appHom (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, appHom_add, ih, Finset.sum_insert ha]

/-- Underlying prefunctor `SingleArrowQuiverᵒᵖ ⥤q ModuleCat k` of a linear representation
$V_2 \xrightarrow{\varphi} V_1$ of `SingleArrowQuiver`. -/
@[expose] def singleArrowPrefunctor (k : Type) [Field k] (V₁ V₂ : ModuleCat.{0} k) (φ : V₂ ⟶ V₁) :
    SingleArrowQuiverᵒᵖ ⥤q ModuleCat.{0} k where
  obj z :=
    match z.unop with
    | .v1 => V₁
    | .v2 => V₂
  map {z₁ z₂} e :=
    match z₁, z₂, e with
    | ⟨.v2⟩, ⟨.v1⟩, _ => φ
    | ⟨.v1⟩, ⟨.v1⟩, e => e.unop.elim
    | ⟨.v1⟩, ⟨.v2⟩, e => e.unop.elim
    | ⟨.v2⟩, ⟨.v2⟩, e => e.unop.elim

/-- Explicit finite-dimensional representation $(V_1, V_2, \varphi : V_2 \to_k V_1)$ in
`ModkQ k SingleArrowQuiver`. -/
@[expose] def mkSingleArrowMod (k : Type) [Field k] (V₁ V₂ : Type)
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (φ : V₂ →ₗ[k] V₁) : ModkQ k SingleArrowQuiver :=
  ⟨Paths.lift (singleArrowPrefunctor k (ModuleCat.of k V₁) (ModuleCat.of k V₂)
      (ModuleCat.ofHom φ)),
   TauCeti.isFinDim_iff.mpr fun z ↦ by
     have hz : z = ofVertex (op (toVertex z).unop) := by
       rw [Opposite.op_unop]
       rfl
     rw [hz]
     cases (toVertex z).unop
     · exact inferInstanceAs (FiniteDimensional k V₁)
     · exact inferInstanceAs (FiniteDimensional k V₂)⟩

theorem mkSingleArrowMod_eval_v1 (k : Type) [Field k] (V₁ V₂ : Type)
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (φ : V₂ →ₗ[k] V₁) :
    (mkSingleArrowMod k V₁ V₂ φ).eval .v1 = ModuleCat.of k V₁ :=
  rfl

theorem mkSingleArrowMod_eval_v2 (k : Type) [Field k] (V₁ V₂ : Type)
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (φ : V₂ →ₗ[k] V₁) :
    (mkSingleArrowMod k V₁ V₂ φ).eval .v2 = ModuleCat.of k V₂ :=
  rfl

theorem mkSingleArrowMod_mapArrow (k : Type) [Field k] (V₁ V₂ : Type)
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (φ : V₂ →ₗ[k] V₁) :
    (mkSingleArrowMod k V₁ V₂ φ).mapArrow singleArrowA = ModuleCat.ofHom φ := by
  change (Paths.lift (singleArrowPrefunctor k (ModuleCat.of k V₁) (ModuleCat.of k V₂)
    (ModuleCat.ofHom φ))).map singleArrowA.op.toPath = ModuleCat.ofHom φ
  rw [Paths.lift_toPath]
  rfl

theorem mkSingleArrowMod_mapArrow_apply (k : Type) [Field k] (V₁ V₂ : Type)
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (φ : V₂ →ₗ[k] V₁) (x : V₂) :
    ((mkSingleArrowMod k V₁ V₂ φ).mapArrow singleArrowA).hom x = φ x :=
  congrArg (fun q ↦ ModuleCat.Hom.hom q x) (mkSingleArrowMod_mapArrow k V₁ V₂ φ)

/-- Component family of a morphism in `ModkQ k SingleArrowQuiver`. -/
def singleArrowHomApp {k : Type} [Field k] {M N : ModkQ k SingleArrowQuiver}
    (f₁ : M.eval .v1 →ₗ[k] N.eval .v1) (f₂ : M.eval .v2 →ₗ[k] N.eval .v2)
    (z : Paths SingleArrowQuiverᵒᵖ) : M.obj.obj z ⟶ N.obj.obj z :=
  let g₁ : M.obj.obj (ofVertex (op SingleArrowQuiver.v1)) ⟶
      N.obj.obj (ofVertex (op SingleArrowQuiver.v1)) := ModuleCat.ofHom f₁
  let g₂ : M.obj.obj (ofVertex (op SingleArrowQuiver.v2)) ⟶
      N.obj.obj (ofVertex (op SingleArrowQuiver.v2)) := ModuleCat.ofHom f₂
  match hz : (toVertex z).unop with
  | .v1 =>
    eqToHom (by
      have h : z = ofVertex (op SingleArrowQuiver.v1) := by
        rw [← hz, Opposite.op_unop]
        rfl
      rw [h]) ≫
    g₁ ≫
    eqToHom (by
      have h : z = ofVertex (op SingleArrowQuiver.v1) := by
        rw [← hz, Opposite.op_unop]
        rfl
      rw [h])
  | .v2 =>
    eqToHom (by
      have h : z = ofVertex (op SingleArrowQuiver.v2) := by
        rw [← hz, Opposite.op_unop]
        rfl
      rw [h]) ≫
    g₂ ≫
    eqToHom (by
      have h : z = ofVertex (op SingleArrowQuiver.v2) := by
        rw [← hz, Opposite.op_unop]
        rfl
      rw [h])

@[simp]
theorem singleArrowHomApp_v1 {k : Type} [Field k] {M N : ModkQ k SingleArrowQuiver}
    (f₁ : M.eval .v1 →ₗ[k] N.eval .v1) (f₂ : M.eval .v2 →ₗ[k] N.eval .v2) :
    singleArrowHomApp f₁ f₂ (ofVertex (op SingleArrowQuiver.v1)) =
      (ModuleCat.ofHom f₁ : M.eval .v1 ⟶ N.eval .v1) := by
  unfold singleArrowHomApp
  dsimp only
  split
  · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  · next hz =>
    rw [toVertex_ofVertex, Opposite.unop_op] at hz
    cases hz

@[simp]
theorem singleArrowHomApp_v2 {k : Type} [Field k] {M N : ModkQ k SingleArrowQuiver}
    (f₁ : M.eval .v1 →ₗ[k] N.eval .v1) (f₂ : M.eval .v2 →ₗ[k] N.eval .v2) :
    singleArrowHomApp f₁ f₂ (ofVertex (op SingleArrowQuiver.v2)) =
      (ModuleCat.ofHom f₂ : M.eval .v2 ⟶ N.eval .v2) := by
  unfold singleArrowHomApp
  dsimp only
  split
  · next hz =>
    rw [toVertex_ofVertex, Opposite.unop_op] at hz
    cases hz
  · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Morphism constructor in `ModkQ k SingleArrowQuiver` from vertex linear maps `(f₁, f₂)`
intertwining `singleArrowA`. -/
def mkSingleArrowHom {k : Type} [Field k] {M N : ModkQ k SingleArrowQuiver}
    (f₁ : M.eval .v1 →ₗ[k] N.eval .v1) (f₂ : M.eval .v2 →ₗ[k] N.eval .v2)
    (hcomm : f₁.comp (M.mapArrow singleArrowA).hom =
      (N.mapArrow singleArrowA).hom.comp f₂) : M ⟶ N :=
  ObjectProperty.homMk
    { app := singleArrowHomApp f₁ f₂
      naturality := fun {z₁ z₂} g ↦ by
        refine Paths.induction
          (P := fun {a b} (h : a ⟶ b) ↦
            M.obj.map h ≫ singleArrowHomApp f₁ f₂ b =
              singleArrowHomApp f₁ f₂ a ≫ N.obj.map h)
          (fun {v} ↦ by simp)
          (fun {u v w} p q ih ↦ ?_) g
        have hstep :
            M.obj.map ((Paths.of SingleArrowQuiverᵒᵖ).map q) ≫
              singleArrowHomApp f₁ f₂ ((Paths.of SingleArrowQuiverᵒᵖ).obj w) =
            singleArrowHomApp f₁ f₂ ((Paths.of SingleArrowQuiverᵒᵖ).obj v) ≫
              N.obj.map ((Paths.of SingleArrowQuiverᵒᵖ).map q) := by
          rcases v with ⟨_ | _⟩ <;> rcases w with ⟨_ | _⟩
          · exact q.unop.elim
          · exact q.unop.elim
          · have hq : q = singleArrowA.op := Subsingleton.elim _ _
            subst hq
            change M.mapArrow singleArrowA ≫ singleArrowHomApp f₁ f₂ (ofVertex (op .v1)) =
              singleArrowHomApp f₁ f₂ (ofVertex (op .v2)) ≫ N.mapArrow singleArrowA
            rw [singleArrowHomApp_v1, singleArrowHomApp_v2]
            exact ModuleCat.hom_ext hcomm
          · exact q.unop.elim
        rw [M.obj.map_comp, Category.assoc, hstep, ← Category.assoc, ih, Category.assoc,
          ← N.obj.map_comp] }

theorem appHom_mkSingleArrowHom_v1 {k : Type} [Field k] {M N : ModkQ k SingleArrowQuiver}
    (f₁ : M.eval .v1 →ₗ[k] N.eval .v1) (f₂ : M.eval .v2 →ₗ[k] N.eval .v2)
    (hcomm : f₁.comp (M.mapArrow singleArrowA).hom =
      (N.mapArrow singleArrowA).hom.comp f₂) :
    ModkQ.appHom (mkSingleArrowHom f₁ f₂ hcomm) .v1 =
      (ModuleCat.ofHom f₁ : M.eval .v1 ⟶ N.eval .v1) :=
  singleArrowHomApp_v1 f₁ f₂

theorem appHom_mkSingleArrowHom_v2 {k : Type} [Field k] {M N : ModkQ k SingleArrowQuiver}
    (f₁ : M.eval .v1 →ₗ[k] N.eval .v1) (f₂ : M.eval .v2 →ₗ[k] N.eval .v2)
    (hcomm : f₁.comp (M.mapArrow singleArrowA).hom =
      (N.mapArrow singleArrowA).hom.comp f₂) :
    ModkQ.appHom (mkSingleArrowHom f₁ f₂ hcomm) .v2 =
      (ModuleCat.ofHom f₂ : M.eval .v2 ⟶ N.eval .v2) :=
  singleArrowHomApp_v2 f₁ f₂

@[simp]
theorem hom_appHom_mkSingleArrowHom_v1 {k : Type} [Field k] {M N : ModkQ k SingleArrowQuiver}
    (f₁ : M.eval .v1 →ₗ[k] N.eval .v1) (f₂ : M.eval .v2 →ₗ[k] N.eval .v2)
    (hcomm : f₁.comp (M.mapArrow singleArrowA).hom =
      (N.mapArrow singleArrowA).hom.comp f₂) :
    (ModkQ.appHom (mkSingleArrowHom f₁ f₂ hcomm) .v1).hom = f₁ := by
  rw [appHom_mkSingleArrowHom_v1]
  rfl

@[simp]
theorem hom_appHom_mkSingleArrowHom_v2 {k : Type} [Field k] {M N : ModkQ k SingleArrowQuiver}
    (f₁ : M.eval .v1 →ₗ[k] N.eval .v1) (f₂ : M.eval .v2 →ₗ[k] N.eval .v2)
    (hcomm : f₁.comp (M.mapArrow singleArrowA).hom =
      (N.mapArrow singleArrowA).hom.comp f₂) :
    (ModkQ.appHom (mkSingleArrowHom f₁ f₂ hcomm) .v2).hom = f₂ := by
  rw [appHom_mkSingleArrowHom_v2]
  rfl

theorem singleArrow_hom_ext {k : Type} [Field k] {M N : ModkQ k SingleArrowQuiver}
    {f g : M ⟶ N}
    (h₁ : (ModkQ.appHom f .v1).hom = (ModkQ.appHom g .v1).hom)
    (h₂ : (ModkQ.appHom f .v2).hom = (ModkQ.appHom g .v2).hom) :
    f = g :=
  ModkQ.hom_ext fun v ↦ by
    cases v
    · exact ModuleCat.hom_ext h₁
    · exact ModuleCat.hom_ext h₂

/-- Isomorphism constructor in `ModkQ k SingleArrowQuiver` from vertex linear equivalences
`(e₁, e₂)` intertwining `singleArrowA`. -/
def mkSingleArrowIso {k : Type} [Field k] {M N : ModkQ k SingleArrowQuiver}
    (e₁ : M.eval .v1 ≃ₗ[k] N.eval .v1) (e₂ : M.eval .v2 ≃ₗ[k] N.eval .v2)
    (hcomm : e₁.toLinearMap.comp (M.mapArrow singleArrowA).hom =
      (N.mapArrow singleArrowA).hom.comp e₂.toLinearMap) : M ≅ N where
  hom := mkSingleArrowHom e₁.toLinearMap e₂.toLinearMap hcomm
  inv := mkSingleArrowHom e₁.symm.toLinearMap e₂.symm.toLinearMap (by
    ext x
    apply e₁.injective
    have hc := LinearMap.congr_fun hcomm (e₂.symm x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
      hc.symm)
  hom_inv_id := singleArrow_hom_ext
    (LinearMap.ext fun x ↦ by simp)
    (LinearMap.ext fun x ↦ by simp)
  inv_hom_id := singleArrow_hom_ext
    (LinearMap.ext fun x ↦ by simp)
    (LinearMap.ext fun x ↦ by simp)

/-- Pointwise short-exactness criterion in `ModkQ k SingleArrowQuiver`. -/
theorem shortExact_singleArrow_of_exact {k : Type} [Field k]
    (S : ShortComplex (ModkQ k SingleArrowQuiver))
    (hinj : ∀ v : SingleArrowQuiver, Function.Injective (ModkQ.appHom S.f v).hom)
    (hsurj : ∀ v : SingleArrowQuiver, Function.Surjective (ModkQ.appHom S.g v).hom)
    (hex : ∀ v : SingleArrowQuiver,
      LinearMap.range (ModkQ.appHom S.f v).hom = LinearMap.ker (ModkQ.appHom S.g v).hom) :
    S.ShortExact := by
  have hMono : Mono S.f :=
    ⟨fun α β h ↦ singleArrow_hom_ext
      (LinearMap.ext fun x ↦ hinj .v1 (by
        have hc := congrArg (fun m ↦ (ModkQ.appHom m .v1).hom x) h
        simpa using hc))
      (LinearMap.ext fun x ↦ hinj .v2 (by
        have hc := congrArg (fun m ↦ (ModkQ.appHom m .v2).hom x) h
        simpa using hc))⟩
  have hEpi : Epi S.g :=
    ⟨fun α β h ↦ singleArrow_hom_ext
      (LinearMap.ext fun y ↦ by
        obtain ⟨x, rfl⟩ := hsurj .v1 y
        have hc := congrArg (fun m ↦ (ModkQ.appHom m .v1).hom x) h
        simpa using hc)
      (LinearMap.ext fun y ↦ by
        obtain ⟨x, rfl⟩ := hsurj .v2 y
        have hc := congrArg (fun m ↦ (ModkQ.appHom m .v2).hom x) h
        simpa using hc)⟩
  have hLim : IsLimit (KernelFork.ofι S.f S.zero) := by
    refine KernelFork.IsLimit.ofι S.f S.zero
      (fun {Z} m hm ↦ ?_)
      (fun {Z} m hm ↦ ?_)
      (fun {Z} m hm l hl ↦ ?_)
    · let liftAt (v : SingleArrowQuiver) : Z.eval v →ₗ[k] S.X₁.eval v :=
        (LinearEquiv.ofInjective (ModkQ.appHom S.f v).hom (hinj v)).symm.toLinearMap.comp
          ((ModkQ.appHom m v).hom.codRestrict (LinearMap.range (ModkQ.appHom S.f v).hom) fun z ↦ by
            rw [hex v, LinearMap.mem_ker]
            have hz := congrArg (fun q ↦ (ModkQ.appHom q v).hom z) hm
            simpa using hz)
      have hfacAt : ∀ (v : SingleArrowQuiver) (z : Z.eval v),
          (ModkQ.appHom S.f v).hom (liftAt v z) = (ModkQ.appHom m v).hom z := fun v z ↦ by
        let e := LinearEquiv.ofInjective (ModkQ.appHom S.f v).hom (hinj v)
        have hmem : (ModkQ.appHom m v).hom z ∈ LinearMap.range (ModkQ.appHom S.f v).hom := by
          rw [hex v, LinearMap.mem_ker]
          have hz := congrArg (fun q ↦ (ModkQ.appHom q v).hom z) hm
          simpa using hz
        have he := e.apply_symm_apply ⟨(ModkQ.appHom m v).hom z, hmem⟩
        exact congrArg Subtype.val he
      refine mkSingleArrowHom (liftAt .v1) (liftAt .v2) (LinearMap.ext fun z ↦ hinj .v1 ?_)
      have hm_nat := congrArg (fun q ↦ ModuleCat.Hom.hom q z)
        (ModkQ.appHom_naturality_path m singleArrowA.toPath)
      have hf_nat := congrArg (fun q ↦ ModuleCat.Hom.hom q (liftAt .v2 z))
        (ModkQ.appHom_naturality_path S.f singleArrowA.toPath)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hm_nat hf_nat
      change (ModkQ.appHom S.f .v1).hom (liftAt .v1 ((Z.mapPath singleArrowA.toPath).hom z)) =
        (ModkQ.appHom S.f .v1).hom ((S.X₁.mapPath singleArrowA.toPath).hom (liftAt .v2 z))
      rw [hfacAt .v1, hm_nat, hf_nat, hfacAt .v2]
    · refine singleArrow_hom_ext (LinearMap.ext fun z ↦ ?_) (LinearMap.ext fun z ↦ ?_)
      · simp only [hom_appHom_comp, hom_appHom_mkSingleArrowHom_v1, LinearMap.comp_apply]
        let e := LinearEquiv.ofInjective (ModkQ.appHom S.f .v1).hom (hinj .v1)
        exact congrArg Subtype.val (e.apply_symm_apply ⟨_, _⟩)
      · simp only [hom_appHom_comp, hom_appHom_mkSingleArrowHom_v2, LinearMap.comp_apply]
        let e := LinearEquiv.ofInjective (ModkQ.appHom S.f .v2).hom (hinj .v2)
        exact congrArg Subtype.val (e.apply_symm_apply ⟨_, _⟩)
    · refine (cancel_mono S.f).mp (hl.trans ?_)
      symm
      refine singleArrow_hom_ext (LinearMap.ext fun z ↦ ?_) (LinearMap.ext fun z ↦ ?_)
      · simp only [hom_appHom_comp, hom_appHom_mkSingleArrowHom_v1, LinearMap.comp_apply]
        let e := LinearEquiv.ofInjective (ModkQ.appHom S.f .v1).hom (hinj .v1)
        exact congrArg Subtype.val (e.apply_symm_apply ⟨_, _⟩)
      · simp only [hom_appHom_comp, hom_appHom_mkSingleArrowHom_v2, LinearMap.comp_apply]
        let e := LinearEquiv.ofInjective (ModkQ.appHom S.f .v2).hom (hinj .v2)
        exact congrArg Subtype.val (e.apply_symm_apply ⟨_, _⟩)
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S hLim) hMono hEpi

/-- Explicit model $(k, 0, 0)$ of the vertex simple $S_1$ on `SingleArrowQuiver`. -/
@[expose] def repS1 (k : Type) [Field k] : ModkQ k SingleArrowQuiver :=
  mkSingleArrowMod k k PUnit 0

/-- Explicit model $(0, k, 0)$ of the vertex simple $S_2$ on `SingleArrowQuiver`. -/
@[expose] def repS2 (k : Type) [Field k] : ModkQ k SingleArrowQuiver :=
  mkSingleArrowMod k PUnit k 0

/-- Explicit model $(k, k, \mathrm{id}_k)$ of the indecomposable projective $P(2)$ on
`SingleArrowQuiver`. -/
@[expose] def repP2 (k : Type) [Field k] : ModkQ k SingleArrowQuiver :=
  mkSingleArrowMod k k k LinearMap.id

instance instSubsingletonRepS1V2 (k : Type) [Field k] :
    Subsingleton ((repS1 k).eval .v2) :=
  inferInstanceAs (Subsingleton PUnit)

instance instSubsingletonRepS2V1 (k : Type) [Field k] :
    Subsingleton ((repS2 k).eval .v1) :=
  inferInstanceAs (Subsingleton PUnit)

/-- Canonical linear identification `(mkSingleArrowMod k V₁ V₂ φ).eval .v1 ≃ₗ[k] V₁`. -/
def mkSingleArrowEvalV1Equiv (k : Type) [Field k] (V₁ V₂ : Type)
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (φ : V₂ →ₗ[k] V₁) : (mkSingleArrowMod k V₁ V₂ φ).eval .v1 ≃ₗ[k] V₁ :=
  { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Canonical linear identification `(mkSingleArrowMod k V₁ V₂ φ).eval .v2 ≃ₗ[k] V₂`. -/
def mkSingleArrowEvalV2Equiv (k : Type) [Field k] (V₁ V₂ : Type)
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (φ : V₂ →ₗ[k] V₁) : (mkSingleArrowMod k V₁ V₂ φ).eval .v2 ≃ₗ[k] V₂ :=
  { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Canonical linear identification `(repS1 k).eval .v1 ≃ₗ[k] k`. -/
def repS1V1Equiv (k : Type) [Field k] : (repS1 k).eval .v1 ≃ₗ[k] k :=
  mkSingleArrowEvalV1Equiv k k PUnit 0

/-- Canonical linear identification `(repS2 k).eval .v2 ≃ₗ[k] k`. -/
def repS2V2Equiv (k : Type) [Field k] : (repS2 k).eval .v2 ≃ₗ[k] k :=
  mkSingleArrowEvalV2Equiv k PUnit k 0

/-- Canonical linear identification `(repP2 k).eval .v1 ≃ₗ[k] k`. -/
def repP2V1Equiv (k : Type) [Field k] : (repP2 k).eval .v1 ≃ₗ[k] k :=
  mkSingleArrowEvalV1Equiv k k k LinearMap.id

/-- Canonical linear identification `(repP2 k).eval .v2 ≃ₗ[k] k`. -/
def repP2V2Equiv (k : Type) [Field k] : (repP2 k).eval .v2 ≃ₗ[k] k :=
  mkSingleArrowEvalV2Equiv k k k LinearMap.id

@[simp]
theorem hom_mapArrow_repS1 (k : Type) [Field k] :
    ((repS1 k).mapArrow singleArrowA).hom = 0 :=
  LinearMap.ext fun u ↦ mkSingleArrowMod_mapArrow_apply k k PUnit 0 u

@[simp]
theorem hom_mapArrow_repS2 (k : Type) [Field k] :
    ((repS2 k).mapArrow singleArrowA).hom = 0 :=
  LinearMap.ext fun _ ↦ Subsingleton.elim _ _

@[simp]
theorem hom_mapArrow_repP2 (k : Type) [Field k] :
    ((repP2 k).mapArrow singleArrowA).hom =
      (repP2V1Equiv k).symm.toLinearMap.comp (repP2V2Equiv k).toLinearMap :=
  LinearMap.ext fun x ↦ mkSingleArrowMod_mapArrow_apply k k k LinearMap.id x

/-- Inclusion $S_1 \hookrightarrow P(2)$ on `SingleArrowQuiver`. -/
def inlRepS1P2 (k : Type) [Field k] : repS1 k ⟶ repP2 k :=
  mkSingleArrowHom ((repP2V1Equiv k).symm.toLinearMap.comp (repS1V1Equiv k).toLinearMap) 0
    (LinearMap.ext fun _ ↦ by simp)

/-- Projection $P(2) \twoheadrightarrow S_2$ on `SingleArrowQuiver`. -/
def prjRepP2S2 (k : Type) [Field k] : repP2 k ⟶ repS2 k :=
  mkSingleArrowHom 0 ((repS2V2Equiv k).symm.toLinearMap.comp (repP2V2Equiv k).toLinearMap)
    (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

theorem inlRepS1P2_comp_prjRepP2S2 (k : Type) [Field k] :
    inlRepS1P2 k ≫ prjRepP2S2 k = 0 :=
  singleArrow_hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
    (LinearMap.ext fun _ ↦ by simp [inlRepS1P2, prjRepP2S2])

/-- Canonical short exact sequence $0 \to S_1 \to P(2) \to S_2 \to 0$ on `SingleArrowQuiver`. -/
theorem shortExact_repS1_repP2_repS2 (k : Type) [Field k] :
    (ShortComplex.mk (inlRepS1P2 k) (prjRepP2S2 k) (inlRepS1P2_comp_prjRepP2S2 k)).ShortExact := by
  refine shortExact_singleArrow_of_exact _ (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_)
  · cases v
    · change Function.Injective (ModkQ.appHom (inlRepS1P2 k) .v1).hom
      rw [inlRepS1P2, hom_appHom_mkSingleArrowHom_v1]
      exact (repP2V1Equiv k).symm.injective.comp (repS1V1Equiv k).injective
    · exact fun _ _ _ ↦ Subsingleton.elim _ _
  · cases v
    · exact fun y ↦ ⟨0, Subsingleton.elim _ y⟩
    · change Function.Surjective (ModkQ.appHom (prjRepP2S2 k) .v2).hom
      rw [prjRepP2S2, hom_appHom_mkSingleArrowHom_v2]
      exact (repS2V2Equiv k).symm.surjective.comp (repP2V2Equiv k).surjective
  · cases v
    · rw [LinearMap.range_eq_top.mpr, LinearMap.ker_eq_top.mpr]
      · exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _
      · change Function.Surjective (ModkQ.appHom (inlRepS1P2 k) .v1).hom
        rw [inlRepS1P2, hom_appHom_mkSingleArrowHom_v1]
        exact (repP2V1Equiv k).symm.surjective.comp (repS1V1Equiv k).surjective
    · rw [show (ModkQ.appHom (inlRepS1P2 k) .v2).hom = 0 from
          hom_appHom_mkSingleArrowHom_v2 _ _ _,
        LinearMap.range_zero, LinearMap.ker_eq_bot.mpr]
      change Function.Injective (ModkQ.appHom (prjRepP2S2 k) .v2).hom
      rw [prjRepP2S2, hom_appHom_mkSingleArrowHom_v2]
      exact (repS2V2Equiv k).symm.injective.comp (repP2V2Equiv k).injective

/-- Canonical isomorphism `repS1 k ≅ simpleMod k SingleArrowQuiver .v1`. -/
noncomputable def repS1IsoSimpleV1 (k : Type) [Field k] :
    repS1 k ≅ simpleMod k SingleArrowQuiver .v1 := by
  let S := simpleMod k SingleArrowQuiver .v1
  let res := simpleModResolution k isAcyclic_singleArrowQuiver .v1
  have hres := shortExact_simpleModResolution k isAcyclic_singleArrowQuiver .v1
  have hsurj : Function.Surjective (ModkQ.appHom res.g .v1).hom := by
    let ev1 : ModkQ k SingleArrowQuiver ⥤ ModuleCat.{0} k :=
      ObjectProperty.ι _ ⋙ (CategoryTheory.evaluation _ _).obj (ofVertex (op SingleArrowQuiver.v1))
    have _ : PreservesFiniteColimits ev1 := comp_preservesFiniteColimits _ _
    exact (hres.map_of_exact ev1).moduleCat_surjective_g
  let g₀ : S.eval .v1 :=
    (ModkQ.appHom res.g .v1).hom
      (TauCeti.indecProjRepBasis k (op SingleArrowQuiver.v1) (op SingleArrowQuiver.v1) Path.nil)
  have hspan : ∀ x : S.eval .v1, ∃ c : k, x = c • g₀ := fun x ↦ by
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨c, rfl⟩ := TauCeti.exists_eq_smul_indecProjRepBasis_nil k (op SingleArrowQuiver.v1)
      (fun p ↦ (isAcyclic_opposite isAcyclic_singleArrowQuiver).eq_nil p) y
    exact ⟨c, map_smul _ _ _⟩
  have hg₀_ne : g₀ ≠ 0 := by
    intro hg₀
    have hsub : Subsingleton (S.eval .v1) :=
      ⟨fun x₁ x₂ ↦ by
        obtain ⟨c₁, rfl⟩ := hspan x₁
        obtain ⟨c₂, rfl⟩ := hspan x₂
        simp [hg₀]⟩
    exact not_isZero_simpleMod_eval_self k SingleArrowQuiver .v1
      (ModuleCat.isZero_iff_subsingleton.mpr hsub)
  let f₁ : k →ₗ[k] S.eval .v1 := LinearMap.toSpanSingleton k (S.eval .v1) g₀
  have hf₁ : Function.Bijective f₁ :=
    ⟨fun c₁ c₂ h ↦ smul_left_injective k hg₀_ne h,
     fun x ↦ let ⟨c, hc⟩ := hspan x; ⟨c, hc.symm⟩⟩
  have _ : Subsingleton (S.eval .v2) :=
    ModuleCat.subsingleton_of_isZero (isZero_simpleMod_eval_of_ne k SingleArrowQuiver (by decide))
  let e₁ : (repS1 k).eval .v1 ≃ₗ[k] S.eval .v1 :=
    (repS1V1Equiv k).trans (LinearEquiv.ofBijective f₁ hf₁)
  let e₂ : (repS1 k).eval .v2 ≃ₗ[k] S.eval .v2 :=
    { toFun := 0, invFun := 0, left_inv := fun _ ↦ Subsingleton.elim _ _,
      right_inv := fun _ ↦ Subsingleton.elim _ _,
      map_add' := fun _ _ ↦ Subsingleton.elim _ _,
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
  exact mkSingleArrowIso e₁ e₂ (LinearMap.ext fun u ↦ by
    have hu : u = 0 := Subsingleton.elim _ _
    simp [hu])

/-- Canonical isomorphism `repS2 k ≅ simpleMod k SingleArrowQuiver .v2`. -/
noncomputable def repS2IsoSimpleV2 (k : Type) [Field k] :
    repS2 k ≅ simpleMod k SingleArrowQuiver .v2 := by
  let S := simpleMod k SingleArrowQuiver .v2
  have _ : Subsingleton (S.eval .v1) :=
    ModuleCat.subsingleton_of_isZero (isZero_simpleMod_eval_of_ne k SingleArrowQuiver (by decide))
  let res := simpleModResolution k isAcyclic_singleArrowQuiver .v2
  have hres := shortExact_simpleModResolution k isAcyclic_singleArrowQuiver .v2
  have hsurj : Function.Surjective (ModkQ.appHom res.g .v2).hom := by
    let ev2 : ModkQ k SingleArrowQuiver ⥤ ModuleCat.{0} k :=
      ObjectProperty.ι _ ⋙ (CategoryTheory.evaluation _ _).obj (ofVertex (op SingleArrowQuiver.v2))
    have _ : PreservesFiniteColimits ev2 := comp_preservesFiniteColimits _ _
    exact (hres.map_of_exact ev2).moduleCat_surjective_g
  let g₀ : S.eval .v2 :=
    (ModkQ.appHom res.g .v2).hom
      (TauCeti.indecProjRepBasis k (op SingleArrowQuiver.v2) (op SingleArrowQuiver.v2) Path.nil)
  have hspan : ∀ x : S.eval .v2, ∃ c : k, x = c • g₀ := fun x ↦ by
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨c, rfl⟩ := TauCeti.exists_eq_smul_indecProjRepBasis_nil k (op SingleArrowQuiver.v2)
      (fun p ↦ (isAcyclic_opposite isAcyclic_singleArrowQuiver).eq_nil p) y
    exact ⟨c, map_smul _ _ _⟩
  have hg₀_ne : g₀ ≠ 0 := by
    intro hg₀
    have hsub : Subsingleton (S.eval .v2) :=
      ⟨fun x₁ x₂ ↦ by
        obtain ⟨c₁, rfl⟩ := hspan x₁
        obtain ⟨c₂, rfl⟩ := hspan x₂
        simp [hg₀]⟩
    exact not_isZero_simpleMod_eval_self k SingleArrowQuiver .v2
      (ModuleCat.isZero_iff_subsingleton.mpr hsub)
  let e₁ : (repS2 k).eval .v1 ≃ₗ[k] S.eval .v1 :=
    { toFun := 0, invFun := 0, left_inv := fun _ ↦ Subsingleton.elim _ _,
      right_inv := fun _ ↦ Subsingleton.elim _ _,
      map_add' := fun _ _ ↦ Subsingleton.elim _ _,
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
  let f₂ : k →ₗ[k] S.eval .v2 := LinearMap.toSpanSingleton k (S.eval .v2) g₀
  have hf₂ : Function.Bijective f₂ :=
    ⟨fun c₁ c₂ h ↦ smul_left_injective k hg₀_ne h,
     fun x ↦ let ⟨c, hc⟩ := hspan x; ⟨c, hc.symm⟩⟩
  let e₂ : (repS2 k).eval .v2 ≃ₗ[k] S.eval .v2 :=
    (repS2V2Equiv k).trans (LinearEquiv.ofBijective f₂ hf₂)
  exact mkSingleArrowIso e₁ e₂ (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- Canonical isomorphism `repP2 k ≅ indecProjMod k isAcyclic_singleArrowQuiver .v2`. -/
noncomputable def repP2IsoIndecProjV2 (k : Type) [Field k] :
    repP2 k ≅ indecProjMod k isAcyclic_singleArrowQuiver .v2 := by
  let P2 := indecProjMod k isAcyclic_singleArrowQuiver .v2
  let b2 : P2.eval .v2 :=
    TauCeti.indecProjRepBasis k (op SingleArrowQuiver.v2) (op SingleArrowQuiver.v2) Path.nil
  let b1 : P2.eval .v1 :=
    TauCeti.indecProjRepBasis k (op SingleArrowQuiver.v2) (op SingleArrowQuiver.v1)
      singleArrowA.op.toPath
  have hb2_ne : b2 ≠ 0 :=
    (TauCeti.indecProjRepBasis k (op SingleArrowQuiver.v2) (op SingleArrowQuiver.v2)).ne_zero
      Path.nil
  have hb1_ne : b1 ≠ 0 :=
    (TauCeti.indecProjRepBasis k (op SingleArrowQuiver.v2) (op SingleArrowQuiver.v1)).ne_zero
      singleArrowA.op.toPath
  have hspan2 : ∀ x : P2.eval .v2, ∃ c : k, x = c • b2 :=
    TauCeti.exists_eq_smul_indecProjRepBasis_nil k (op SingleArrowQuiver.v2)
      (fun p ↦ (isAcyclic_opposite isAcyclic_singleArrowQuiver).eq_nil p)
  have hpath_unique : ∀ q : Path (op SingleArrowQuiver.v2) (op SingleArrowQuiver.v1),
      q = singleArrowA.op.toPath := by
    intro q
    cases q with
    | @cons c _ r e =>
      rcases c with ⟨_ | _⟩
      · exact e.unop.elim
      · have hr : r = Path.nil := (isAcyclic_opposite isAcyclic_singleArrowQuiver).eq_nil r
        subst hr
        have he : e = singleArrowA.op := Subsingleton.elim _ _
        subst he
        rfl
  have hspan1 : ∀ y : P2.eval .v1, ∃ c : k, y = c • b1 := fun y ↦ by
    let p₀ : Path (op SingleArrowQuiver.v2) (op SingleArrowQuiver.v1) := singleArrowA.op.toPath
    let _ : Unique (Path (op SingleArrowQuiver.v2) (op SingleArrowQuiver.v1)) :=
      ⟨⟨p₀⟩, hpath_unique⟩
    let _ : Fintype (Path (op SingleArrowQuiver.v2) (op SingleArrowQuiver.v1)) :=
      Fintype.ofSubsingleton p₀
    have hsum := (TauCeti.indecProjRepBasis k (op SingleArrowQuiver.v2)
      (op SingleArrowQuiver.v1)).sum_repr y
    rw [Fintype.sum_unique] at hsum
    exact ⟨(TauCeti.indecProjRepBasis k (op SingleArrowQuiver.v2)
      (op SingleArrowQuiver.v1)).repr y p₀, hsum.symm⟩
  have hmap_b2 :
      ((indecProjMod k isAcyclic_singleArrowQuiver .v2).mapArrow singleArrowA).hom b2 = b1 := by
    change (TauCeti.indecProjRep k SingleArrowQuiverᵒᵖ (op SingleArrowQuiver.v2)).map
      singleArrowA.op.toPath b2 = b1
    rw [TauCeti.indecProjRep_map_basis, Path.nil_comp]
  let f₁ : k →ₗ[k] P2.eval .v1 := LinearMap.toSpanSingleton k (P2.eval .v1) b1
  let f₂ : k →ₗ[k] P2.eval .v2 := LinearMap.toSpanSingleton k (P2.eval .v2) b2
  have hf₁ : Function.Bijective f₁ :=
    ⟨fun c₁ c₂ h ↦ smul_left_injective k hb1_ne h,
     fun y ↦ let ⟨c, hc⟩ := hspan1 y; ⟨c, hc.symm⟩⟩
  have hf₂ : Function.Bijective f₂ :=
    ⟨fun c₁ c₂ h ↦ smul_left_injective k hb2_ne h,
     fun x ↦ let ⟨c, hc⟩ := hspan2 x; ⟨c, hc.symm⟩⟩
  let e₁ : (repP2 k).eval .v1 ≃ₗ[k] P2.eval .v1 :=
    (repP2V1Equiv k).trans (LinearEquiv.ofBijective f₁ hf₁)
  let e₂ : (repP2 k).eval .v2 ≃ₗ[k] P2.eval .v2 :=
    (repP2V2Equiv k).trans (LinearEquiv.ofBijective f₂ hf₂)
  exact mkSingleArrowIso e₁ e₂ (LinearMap.ext fun x ↦ by simp [e₁, e₂, f₁, f₂, hmap_b2])

end SingleArrowToolkit

/-! ### Section 7.2, 7.4 & 8.4: Complete $A_2$ Wide Lattice and Left-Perpendicular Asymmetry -/

section WideLatticeA2

theorem sheafSubcat_singleArrow_v1_iff {k : Type} [Field k] (M : ModkQ k SingleArrowQuiver) :
    SheafSubcat k SingleArrowQuiver {.v1} M ↔
      Function.Bijective (M.mapArrow singleArrowA).hom := by
  constructor
  · intro hM
    have hbij := hM .v2 (by simp)
    refine ⟨fun x₁ x₂ h ↦ hbij.1 (funext fun ⟨u, e⟩ ↦ ?_), fun y ↦ ?_⟩
    · cases u with
      | v2 => exact e.elim
      | v1 =>
        have he : e = singleArrowA := Subsingleton.elim _ _
        subst he
        exact h
    · let fam : ∀ p : Σ u : SingleArrowQuiver, u ⟶ .v2, M.eval p.1 := fun ⟨u, e⟩ ↦
        match u, e with
        | .v1, _ => y
        | .v2, e => e.elim
      obtain ⟨x, hx⟩ := hbij.2 fam
      exact ⟨x, congrFun hx ⟨.v1, singleArrowA⟩⟩
  · intro hbij w hw
    cases w with
    | v1 => exact False.elim (hw (by simp))
    | v2 =>
      refine ⟨fun x₁ x₂ h ↦ hbij.1 (congrFun h ⟨.v1, singleArrowA⟩), fun fam ↦ ?_⟩
      obtain ⟨x, hx⟩ := hbij.2 (fam ⟨.v1, singleArrowA⟩)
      refine ⟨x, funext fun ⟨u, e⟩ ↦ ?_⟩
      cases u with
      | v2 => exact e.elim
      | v1 =>
        have he : e = singleArrowA := Subsingleton.elim _ _
        subst he
        exact hx

theorem sheafSubcat_singleArrow_v2_eq_modOff (k : Type) [Field k] :
    SheafSubcat k SingleArrowQuiver {.v2} = ModOff k SingleArrowQuiver {.v1} := by
  have hsucc : IsSuccessorClosed SingleArrowQuiver {.v2} := by
    rw [isSuccessorClosed_iff_forall_arrow_mem]
    rintro u hu w hw
    have hu2 : u = .v2 := hu
    subst hu2
    exact ⟨fun e ↦ by cases w <;> exact e.elim⟩
  have hcompl : ({.v2} : Set SingleArrowQuiver)ᶜ = {.v1} := by
    ext v
    cases v <;> simp
  rw [sheafSubcat_eq_modOff_compl_of_isSuccessorClosed k isAcyclic_singleArrowQuiver hsucc, hcompl]

theorem sheafSubcat_repP2_v1 (k : Type) [Field k] :
    SheafSubcat k SingleArrowQuiver {.v1} (repP2 k) := by
  rw [sheafSubcat_singleArrow_v1_iff, hom_mapArrow_repP2]
  exact (repP2V1Equiv k).symm.bijective.comp (repP2V2Equiv k).bijective

theorem not_sheafSubcat_repS1_v1 (k : Type) [Field k] :
    ¬ SheafSubcat k SingleArrowQuiver {.v1} (repS1 k) := by
  rw [sheafSubcat_singleArrow_v1_iff, hom_mapArrow_repS1]
  intro hbij
  obtain ⟨_, h1⟩ := hbij.2 ((repS1V1Equiv k).symm 1)
  have h := congrArg (repS1V1Equiv k) h1.symm
  simp at h

theorem not_sheafSubcat_repS2_v1 (k : Type) [Field k] :
    ¬ SheafSubcat k SingleArrowQuiver {.v1} (repS2 k) := by
  rw [sheafSubcat_singleArrow_v1_iff, hom_mapArrow_repS2]
  intro hbij
  have heq : (0 : (repS2 k).eval .v2 →ₗ[k] (repS2 k).eval .v1) ((repS2V2Equiv k).symm 1) =
      (0 : (repS2 k).eval .v2 →ₗ[k] (repS2 k).eval .v1) 0 := rfl
  have h := congrArg (repS2V2Equiv k) (hbij.1 heq)
  simp at h

/-- Section 7.2 Remark (lines 1153–1157): on `SingleArrowQuiver` with $\Sigma = \{1\}$, the
indecomposable projective $P(2)$ belongs to $\mathcal{S}_{\{1\}}$ yet has both a subobject and a
quotient outside $\mathcal{S}_{\{1\}}$, so $\mathcal{S}_{\{1\}}$ is neither closed under subobjects
nor under quotients. -/
theorem singleArrow_sheafSubcat_v1_not_subobjects_not_quotients (k : Type) [Field k] :
    let U : Set SingleArrowQuiver := {.v1}
    let P2 := indecProjMod k isAcyclic_singleArrowQuiver .v2
    SheafSubcat k SingleArrowQuiver U P2 ∧
      (∃ (A : ModkQ k SingleArrowQuiver) (i : A ⟶ P2),
        Mono i ∧ ¬ SheafSubcat k SingleArrowQuiver U A) ∧
      (∃ (B : ModkQ k SingleArrowQuiver) (π : P2 ⟶ B),
        Epi π ∧ ¬ SheafSubcat k SingleArrowQuiver U B) := by
  intro U P2
  have hS := shortExact_repS1_repP2_repS2 k
  have _ : Mono (inlRepS1P2 k) := hS.mono_f
  have _ : Epi (prjRepP2S2 k) := hS.epi_g
  let e := repP2IsoIndecProjV2 k
  refine ⟨(SheafSubcat k SingleArrowQuiver U).prop_of_iso e (sheafSubcat_repP2_v1 k),
    ⟨repS1 k, inlRepS1P2 k ≫ e.hom, mono_comp _ _, not_sheafSubcat_repS1_v1 k⟩,
    ⟨repS2 k, e.inv ≫ prjRepP2S2 k, epi_comp _ _, not_sheafSubcat_repS2_v1 k⟩⟩

/-- Retract Lemma 1 on `SingleArrowQuiver`: if $M(a) \neq 0$, then `repP2 k` is a retract of $M$. -/
noncomputable def retractRepP2OfMapArrowNeZero {k : Type} [Field k]
    {M : ModkQ k SingleArrowQuiver} (hne : (M.mapArrow singleArrowA).hom ≠ 0) :
    Retract (repP2 k) M := by
  have hex : ∃ x : M.eval .v2, (M.mapArrow singleArrowA).hom x ≠ 0 := by
    by_contra hall
    exact hne (LinearMap.ext fun x ↦ Classical.not_not.mp fun hx ↦ hall ⟨x, hx⟩)
  choose x hx using hex
  choose μ hμx using Module.Projective.exists_dual_eq_one k hx
  let φ := (M.mapArrow singleArrowA).hom
  refine
    { i := mkSingleArrowHom
        ((LinearMap.toSpanSingleton k (M.eval .v1) (φ x)).comp (repP2V1Equiv k).toLinearMap)
        ((LinearMap.toSpanSingleton k (M.eval .v2) x).comp (repP2V2Equiv k).toLinearMap)
        (LinearMap.ext fun c ↦ by simp [φ])
      r := mkSingleArrowHom
        ((repP2V1Equiv k).symm.toLinearMap.comp μ)
        ((repP2V2Equiv k).symm.toLinearMap.comp (μ.comp φ))
        (LinearMap.ext fun z ↦ by simp [φ])
      retract := singleArrow_hom_ext
        (LinearMap.ext fun c ↦ by simp [φ, hμx])
        (LinearMap.ext fun c ↦ by simp [φ, hμx]) }

/-- Retract Lemma 2 on `SingleArrowQuiver`: if $M(a)$ is not injective, then `repS2 k` is a retract
of $M$. -/
noncomputable def retractRepS2OfNotInjective {k : Type} [Field k]
    {M : ModkQ k SingleArrowQuiver} (hninj : ¬ Function.Injective (M.mapArrow singleArrowA).hom) :
    Retract (repS2 k) M := by
  have hex : ∃ x : M.eval .v2, x ≠ 0 ∧ (M.mapArrow singleArrowA).hom x = 0 := by
    by_contra hall
    apply hninj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hxne
    exact hall ⟨x, hxne, hx⟩
  choose x hxne hx0 using hex
  choose ν hνx using Module.Projective.exists_dual_eq_one k hxne
  refine
    { i := mkSingleArrowHom 0
        ((LinearMap.toSpanSingleton k (M.eval .v2) x).comp (repS2V2Equiv k).toLinearMap)
        (LinearMap.ext fun c ↦ by simp [hx0])
      r := mkSingleArrowHom 0 ((repS2V2Equiv k).symm.toLinearMap.comp ν)
        (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
      retract := singleArrow_hom_ext
        (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
        (LinearMap.ext fun c ↦ by simp [hνx]) }

/-- Retract Lemma 3 on `SingleArrowQuiver`: if $M(a)$ is not surjective, then `repS1 k` is a retract
of $M$. -/
noncomputable def retractRepS1OfNotSurjective {k : Type} [Field k]
    {M : ModkQ k SingleArrowQuiver} (hnsurj : ¬ Function.Surjective (M.mapArrow singleArrowA).hom) :
    Retract (repS1 k) M := by
  let φ := (M.mapArrow singleArrowA).hom
  have hex : ∃ y : M.eval .v1, y ∉ LinearMap.range φ := by
    by_contra hall
    exact hnsurj fun y ↦ Classical.not_not.mp fun hy ↦ hall ⟨y, hy⟩
  choose y hy using hex
  have hqy_ne : (LinearMap.range φ).mkQ y ≠ 0 := by
    rw [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hy
  choose μ₀ hμ₀ using Module.Projective.exists_dual_eq_one k hqy_ne
  let μ : M.eval .v1 →ₗ[k] k := μ₀.comp (LinearMap.range φ).mkQ
  have hμy : μ y = 1 := hμ₀
  have hμφ : ∀ z : M.eval .v2, μ ((M.mapArrow singleArrowA).hom z) = 0 := fun z ↦ by
    change μ₀ ((LinearMap.range φ).mkQ (φ z)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self φ z),
      map_zero]
  refine
    { i := mkSingleArrowHom
        ((LinearMap.toSpanSingleton k (M.eval .v1) y).comp (repS1V1Equiv k).toLinearMap) 0
        (LinearMap.ext fun _ ↦ by simp)
      r := mkSingleArrowHom ((repS1V1Equiv k).symm.toLinearMap.comp μ) 0
        (LinearMap.ext fun z ↦ by simp [hμφ z])
      retract := singleArrow_hom_ext
        (LinearMap.ext fun c ↦ by simp [hμy])
        (LinearMap.ext fun _ ↦ Subsingleton.elim _ _) }

private noncomputable def isoBiproductOfSplit {k : Type} [Field k] {d : ℕ}
    {M R : ModkQ k SingleArrowQuiver} (inj : Fin d → (R ⟶ M)) (prj : Fin d → (M ⟶ R))
    (hinj_prj : ∀ i j : Fin d, inj i ≫ prj j = if i = j then 𝟙 R else 0)
    (hsum : ∑ i : Fin d, prj i ≫ inj i = 𝟙 M) :
    M ≅ ⨁ fun _ : Fin d ↦ R where
  hom := biproduct.lift prj
  inv := biproduct.desc inj
  hom_inv_id := by rw [biproduct.lift_desc, hsum]
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, Category.id_comp,
      hinj_prj, biproduct.ι_π]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

/-- Every $M$ with $M(a)$ bijective is isomorphic to a finite biproduct of copies of `repP2 k`. -/
theorem isoBiproductRepP2OfBijective {k : Type} [Field k] {M : ModkQ k SingleArrowQuiver}
    (hbij : Function.Bijective (M.mapArrow singleArrowA).hom) :
    Nonempty (M ≅ ⨁ fun _ : Fin (Module.finrank k (M.eval .v2)) ↦ repP2 k) := by
  let d := Module.finrank k (M.eval .v2)
  let b := Module.finBasis k (M.eval .v2)
  let eφ := LinearEquiv.ofBijective (M.mapArrow singleArrowA).hom hbij
  let inj (i : Fin d) : repP2 k ⟶ M :=
    mkSingleArrowHom
      ((LinearMap.toSpanSingleton k (M.eval .v1) (eφ (b i))).comp (repP2V1Equiv k).toLinearMap)
      ((LinearMap.toSpanSingleton k (M.eval .v2) (b i)).comp (repP2V2Equiv k).toLinearMap)
      (LinearMap.ext fun c ↦ by simp [eφ])
  let prj (i : Fin d) : M ⟶ repP2 k :=
    mkSingleArrowHom
      ((repP2V1Equiv k).symm.toLinearMap.comp
        ((Finsupp.lapply i).comp (b.repr.toLinearMap.comp eφ.symm.toLinearMap)))
      ((repP2V2Equiv k).symm.toLinearMap.comp ((Finsupp.lapply i).comp b.repr.toLinearMap))
      (LinearMap.ext fun x ↦ by
        have hx : (M.mapArrow singleArrowA).hom x = eφ x := rfl
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hom_mapArrow_repP2, hx,
          LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply])
  have hinj_prj : ∀ i j : Fin d, inj i ≫ prj j = if i = j then 𝟙 (repP2 k) else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      refine singleArrow_hom_ext (LinearMap.ext fun c ↦ by simp [inj, prj])
        (LinearMap.ext fun c ↦ by simp [inj, prj])
    · refine singleArrow_hom_ext
        (LinearMap.ext fun c ↦ by simp [inj, prj, hij])
        (LinearMap.ext fun c ↦ by simp [inj, prj, hij])
  have hsum : ∑ i : Fin d, prj i ≫ inj i = 𝟙 M := by
    refine singleArrow_hom_ext (LinearMap.ext fun y₁ ↦ ?_) (LinearMap.ext fun y₂ ↦ ?_)
    · rw [appHom_sum, appHom_id]
      simp only [ModuleCat.hom_sum, ModuleCat.hom_id, LinearMap.sum_apply, LinearMap.id_apply]
      have hterm : ∀ i : Fin d,
          (ModkQ.appHom (prj i ≫ inj i) .v1).hom y₁ = (b.repr (eφ.symm y₁) i) • eφ (b i) :=
        fun i ↦ by simp [prj, inj]
      simp_rw [hterm, ← eφ.map_smul]
      rw [← map_sum, b.sum_repr (eφ.symm y₁), eφ.apply_symm_apply]
    · rw [appHom_sum, appHom_id]
      simp only [ModuleCat.hom_sum, ModuleCat.hom_id, LinearMap.sum_apply, LinearMap.id_apply]
      have hterm : ∀ i : Fin d,
          (ModkQ.appHom (prj i ≫ inj i) .v2).hom y₂ = (b.repr y₂ i) • b i := fun i ↦ by
        simp [prj, inj]
      simp_rw [hterm]
      exact b.sum_repr y₂
  exact ⟨isoBiproductOfSplit inj prj hinj_prj hsum⟩

/-- Every $M$ with $M(2) = 0$ is isomorphic to a finite biproduct of copies of `repS1 k`. -/
theorem isoBiproductRepS1OfSubsingletonV2 {k : Type} [Field k] {M : ModkQ k SingleArrowQuiver}
    (hsub : Subsingleton (M.eval .v2)) :
    Nonempty (M ≅ ⨁ fun _ : Fin (Module.finrank k (M.eval .v1)) ↦ repS1 k) := by
  let d := Module.finrank k (M.eval .v1)
  let b := Module.finBasis k (M.eval .v1)
  let inj (i : Fin d) : repS1 k ⟶ M :=
    mkSingleArrowHom
      ((LinearMap.toSpanSingleton k (M.eval .v1) (b i)).comp (repS1V1Equiv k).toLinearMap) 0
      (LinearMap.ext fun _ ↦ by simp)
  let prj (i : Fin d) : M ⟶ repS1 k :=
    mkSingleArrowHom
      ((repS1V1Equiv k).symm.toLinearMap.comp ((Finsupp.lapply i).comp b.repr.toLinearMap)) 0
      (LinearMap.ext fun z ↦ by
        have hz : z = 0 := hsub.elim z 0
        simp [hz])
  have hinj_prj : ∀ i j : Fin d, inj i ≫ prj j = if i = j then 𝟙 (repS1 k) else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      exact singleArrow_hom_ext (LinearMap.ext fun c ↦ by simp [inj, prj])
        (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
    · exact singleArrow_hom_ext
        (LinearMap.ext fun c ↦ by simp [inj, prj, hij])
        (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
  have hsum : ∑ i : Fin d, prj i ≫ inj i = 𝟙 M := by
    refine singleArrow_hom_ext (LinearMap.ext fun y₁ ↦ ?_)
      (LinearMap.ext fun _ ↦ hsub.elim _ _)
    rw [appHom_sum, appHom_id]
    simp only [ModuleCat.hom_sum, ModuleCat.hom_id, LinearMap.sum_apply, LinearMap.id_apply]
    have hterm : ∀ i : Fin d,
        (ModkQ.appHom (prj i ≫ inj i) .v1).hom y₁ = (b.repr y₁ i) • b i := fun i ↦ by
      simp [prj, inj]
    simp_rw [hterm]
    exact b.sum_repr y₁
  exact ⟨isoBiproductOfSplit inj prj hinj_prj hsum⟩

/-- Every $M$ with $M(1) = 0$ is isomorphic to a finite biproduct of copies of `repS2 k`. -/
theorem isoBiproductRepS2OfSubsingletonV1 {k : Type} [Field k] {M : ModkQ k SingleArrowQuiver}
    (hsub : Subsingleton (M.eval .v1)) :
    Nonempty (M ≅ ⨁ fun _ : Fin (Module.finrank k (M.eval .v2)) ↦ repS2 k) := by
  let d := Module.finrank k (M.eval .v2)
  let b := Module.finBasis k (M.eval .v2)
  let inj (i : Fin d) : repS2 k ⟶ M :=
    mkSingleArrowHom 0
      ((LinearMap.toSpanSingleton k (M.eval .v2) (b i)).comp (repS2V2Equiv k).toLinearMap)
      (LinearMap.ext fun _ ↦ hsub.elim _ _)
  let prj (i : Fin d) : M ⟶ repS2 k :=
    mkSingleArrowHom 0
      ((repS2V2Equiv k).symm.toLinearMap.comp ((Finsupp.lapply i).comp b.repr.toLinearMap))
      (LinearMap.ext fun _ ↦ by simp)
  have hinj_prj : ∀ i j : Fin d, inj i ≫ prj j = if i = j then 𝟙 (repS2 k) else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      exact singleArrow_hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
        (LinearMap.ext fun c ↦ by simp [inj, prj])
    · exact singleArrow_hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
        (LinearMap.ext fun c ↦ by simp [inj, prj, hij])
  have hsum : ∑ i : Fin d, prj i ≫ inj i = 𝟙 M := by
    refine singleArrow_hom_ext (LinearMap.ext fun _ ↦ hsub.elim _ _)
      (LinearMap.ext fun y₂ ↦ ?_)
    rw [appHom_sum, appHom_id]
    simp only [ModuleCat.hom_sum, ModuleCat.hom_id, LinearMap.sum_apply, LinearMap.id_apply]
    have hterm : ∀ i : Fin d,
        (ModkQ.appHom (prj i ≫ inj i) .v2).hom y₂ = (b.repr y₂ i) • b i := fun i ↦ by
      simp [prj, inj]
    simp_rw [hterm]
    exact b.sum_repr y₂
  exact ⟨isoBiproductOfSplit inj prj hinj_prj hsum⟩

/-- Every $M \in \mathrm{mod}\text{-}kA_2$ sits in a short exact sequence
$0 \to (M(1), 0, 0) \to M \to (0, M(2), 0) \to 0$. -/
theorem exists_shortExact_subV1_quotV2 {k : Type} [Field k] (M : ModkQ k SingleArrowQuiver) :
    ∃ (S : ShortComplex (ModkQ k SingleArrowQuiver)),
      S.ShortExact ∧ S.X₂ = M ∧ Subsingleton (S.X₁.eval .v2) ∧ Subsingleton (S.X₃.eval .v1) := by
  let X₁ := mkSingleArrowMod k (M.eval .v1) PUnit 0
  let X₃ := mkSingleArrowMod k PUnit (M.eval .v2) 0
  let _ : Subsingleton (X₁.eval .v2) := inferInstanceAs (Subsingleton PUnit)
  let _ : Subsingleton (X₃.eval .v1) := inferInstanceAs (Subsingleton PUnit)
  let eX₁ : X₁.eval .v1 ≃ₗ[k] M.eval .v1 := mkSingleArrowEvalV1Equiv k (M.eval .v1) PUnit 0
  let eX₃ : M.eval .v2 ≃ₗ[k] X₃.eval .v2 := (mkSingleArrowEvalV2Equiv k PUnit (M.eval .v2) 0).symm
  let f : X₁ ⟶ M := mkSingleArrowHom eX₁.toLinearMap 0 (LinearMap.ext fun u ↦ by
    have hu : u = 0 := Subsingleton.elim _ _
    simp [hu])
  let g : M ⟶ X₃ := mkSingleArrowHom 0 eX₃.toLinearMap (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
  have hfg : f ≫ g = 0 :=
    singleArrow_hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
      (LinearMap.ext fun _ ↦ by simp [f, g])
  let S := ShortComplex.mk f g hfg
  refine ⟨S, shortExact_singleArrow_of_exact S (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_),
    rfl, inferInstance, inferInstance⟩
  · cases v
    · change Function.Injective (ModkQ.appHom f .v1).hom
      rw [hom_appHom_mkSingleArrowHom_v1]
      exact eX₁.injective
    · exact fun _ _ _ ↦ Subsingleton.elim _ _
  · cases v
    · exact fun y ↦ ⟨0, Subsingleton.elim _ y⟩
    · change Function.Surjective (ModkQ.appHom g .v2).hom
      rw [hom_appHom_mkSingleArrowHom_v2]
      exact eX₃.surjective
  · cases v
    · rw [LinearMap.range_eq_top.mpr, LinearMap.ker_eq_top.mpr]
      · exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _
      · change Function.Surjective (ModkQ.appHom f .v1).hom
        rw [hom_appHom_mkSingleArrowHom_v1]
        exact eX₁.surjective
    · change LinearMap.range (ModkQ.appHom f .v2).hom = LinearMap.ker (ModkQ.appHom g .v2).hom
      simp only [f, g, hom_appHom_mkSingleArrowHom_v2, LinearMap.range_zero]
      exact (LinearMap.ker_eq_bot.mpr eX₃.injective).symm

/-- The missing fifth wide subcategory $\langle S_1 \rangle = \mathrm{ModOff}\ k\ A_2\ \{2\}$ of
`ModkQ k SingleArrowQuiver` (Sections 7.4 & 8.4, lines 1213–1220 & 1415–1424). -/
def missingFifthWideA2 (k : Type) [Field k] : ObjectProperty (ModkQ k SingleArrowQuiver) :=
  ModOff k SingleArrowQuiver {.v2}

instance instIsSerreClassMissingFifthWideA2 (k : Type) [Field k] :
    (missingFifthWideA2 k).IsSerreClass :=
  inferInstanceAs ((ModOff k SingleArrowQuiver {.v2}).IsSerreClass)

instance instIsWideMissingFifthWideA2 (k : Type) [Field k] :
    IsWideSubcategory (missingFifthWideA2 k) :=
  inferInstance

theorem leftPerp_retract {C : Type*} [Category* C] [Abelian C] [HasExt C]
    {Y : ObjectProperty C} {A B : C} (r : Retract A B) (hB : LeftPerp Y B) :
    LeftPerp Y A := fun M hM ↦ by
  obtain ⟨hHom, hExt⟩ := hB M hM
  refine ⟨⟨fun f₁ f₂ ↦ ?_⟩, subsingleton_of_forall_eq 0 fun e ↦ ?_⟩
  · have h : r.r ≫ f₁ = r.r ≫ f₂ := hHom.elim _ _
    simpa only [← Category.assoc, r.retract, Category.id_comp] using congrArg (r.i ≫ ·) h
  · have he0 : (Ext.mk₀ r.r).comp e (zero_add 1) = 0 := hExt.elim _ 0
    have hcomp := congrArg (fun z ↦ (Ext.mk₀ r.i).comp z (zero_add 1)) he0
    have hid : (Ext.mk₀ (𝟙 A)).comp e (zero_add 1) = e := by simp
    simpa only [Ext.comp_zero,
      ← Ext.comp_assoc (a₁₂ := 0) _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
      Ext.mk₀_comp_mk₀, r.retract, hid] using hcomp

theorem leftPerp_biproduct_of_forall {C : Type*} [Category* C] [Abelian C] [HasFiniteBiproducts C]
    [HasExt C] {Y : ObjectProperty C} {ι : Type*} [Finite ι] (F : ι → C)
    (hF : ∀ i, LeftPerp Y (F i)) : LeftPerp Y (⨁ F) := fun M hM ↦ by
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨⟨fun f₁ f₂ ↦ biproduct.hom_ext' _ _ fun i ↦ (hF i M hM).1.elim _ _⟩,
    subsingleton_of_forall_eq 0 fun e ↦ ?_⟩
  have hid : ∑ i : ι, biproduct.π F i ≫ biproduct.ι F i = 𝟙 (⨁ F) := biproduct.total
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
      (hF i M hM).2.elim _ 0
    rw [hi0, Ext.comp_zero]

/-- Section 8.4 concrete calculation (lines 1415–1418): for $\mathcal{W} = \langle S_1 \rangle =
\mathrm{missingFifthWideA2}\ k$, its left perpendicular is ${}^\perp\langle S_1 \rangle =
\mathcal{S}_{\{1\}} = \mathrm{add}(P(2))$. -/
theorem leftPerp_missingFifthWideA2 (k : Type) [Field k] :
    LeftPerp (missingFifthWideA2 k) = SheafSubcat k SingleArrowQuiver {.v1} := by
  ext X
  rw [sheafSubcat_singleArrow_v1_iff]
  constructor
  · intro hX
    have hS1_mem : missingFifthWideA2 k (repS1 k) := fun w hw ↦ by
      have hw2 : w = .v2 := hw
      subst hw2
      exact ModuleCat.isZero_iff_subsingleton.mpr (inferInstanceAs (Subsingleton PUnit))
    refine ⟨?_, ?_⟩
    · by_contra hninj
      let r := retractRepS2OfNotInjective hninj
      have hS2_perp : LeftPerp (missingFifthWideA2 k) (repS2 k) := leftPerp_retract r hX
      have hExt_sub : Subsingleton (Ext (repS2 k) (repS1 k) 1) := (hS2_perp (repS1 k) hS1_mem).2
      let SC := ShortComplex.mk (inlRepS1P2 k) (prjRepP2S2 k) (inlRepS1P2_comp_prjRepP2S2 k)
      have hS : SC.ShortExact := shortExact_repS1_repP2_repS2 k
      have hext0 : hS.extClass = 0 := hExt_sub.elim _ 0
      have hcomp0 : hS.extClass.comp (Ext.mk₀ (𝟙 (repS1 k))) (add_zero 1) = 0 := by
        rw [hext0, Ext.zero_comp]
      obtain ⟨x₀, hx₀⟩ :=
        Ext.contravariant_sequence_exact₁ hS (repS1 k) (Ext.mk₀ (𝟙 (repS1 k))) (add_zero 1) hcomp0
      let ρ : repP2 k ⟶ repS1 k := Ext.addEquiv₀ x₀
      have hsplit : inlRepS1P2 k ≫ ρ = 𝟙 (repS1 k) := by
        have hmk : Ext.mk₀ (inlRepS1P2 k ≫ ρ) = Ext.mk₀ (𝟙 (repS1 k)) := by
          change Ext.mk₀ (SC.f ≫ ρ) = _
          rw [← Ext.mk₀_comp_mk₀, show Ext.mk₀ ρ = x₀ from Ext.addEquiv₀.symm_apply_apply x₀]
          exact hx₀
        exact Ext.addEquiv₀.symm.injective hmk
      let e1 : (repS1 k).eval .v1 := (repS1V1Equiv k).symm 1
      let p1 : (repP2 k).eval .v1 := (repP2V1Equiv k).symm 1
      let p2 : (repP2 k).eval .v2 := (repP2V2Equiv k).symm 1
      have hρ1_zero : (ModkQ.appHom ρ .v1).hom p1 = 0 := by
        have hnat := congrArg (fun q ↦ ModuleCat.Hom.hom q p2)
          (ModkQ.appHom_naturality_path ρ singleArrowA.toPath)
        have h2 : (ModkQ.appHom ρ .v2).hom p2 = 0 := Subsingleton.elim _ _
        have hmap : ((repP2 k).mapPath singleArrowA.toPath).hom p2 = p1 := by
          change ((repP2 k).mapArrow singleArrowA).hom p2 = p1
          simp [p1, p2]
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hmap, h2, map_zero] at hnat
        exact hnat
      have h1 : (ModkQ.appHom (inlRepS1P2 k ≫ ρ) .v1).hom e1 = e1 := by
        rw [hsplit]
        rfl
      have h0 : (ModkQ.appHom (inlRepS1P2 k ≫ ρ) .v1).hom e1 = 0 := by
        simpa [inlRepS1P2, e1, p1] using hρ1_zero
      have hc := congrArg (repS1V1Equiv k) (h1.symm.trans h0)
      simp [e1] at hc
    · by_contra hnsurj
      let r := retractRepS1OfNotSurjective hnsurj
      have hHom_sub : Subsingleton (X ⟶ repS1 k) := (hX (repS1 k) hS1_mem).1
      have hr0 : r.r = 0 := hHom_sub.elim _ 0
      have hid0 : 𝟙 (repS1 k) = 0 := by
        rw [← r.retract, hr0, comp_zero]
      let e1 : (repS1 k).eval .v1 := (repS1V1Equiv k).symm 1
      have h10 := congrArg (fun m : repS1 k ⟶ repS1 k ↦
        repS1V1Equiv k ((ModkQ.appHom m .v1).hom e1)) hid0
      simp [e1] at h10
  · intro hbij
    obtain ⟨isoB⟩ := isoBiproductRepP2OfBijective hbij
    refine (LeftPerp (missingFifthWideA2 k)).prop_of_iso isoB.symm ?_
    refine leftPerp_biproduct_of_forall _ fun _ ↦ ?_
    refine (LeftPerp (missingFifthWideA2 k)).prop_of_iso (repP2IsoIndecProjV2 k).symm ?_
    intro N hN
    have hz2 : IsZero (N.eval .v2) := hN .v2 rfl
    have _ : Subsingleton (N.eval .v2) := ModuleCat.subsingleton_of_isZero hz2
    have hHom_sub : Subsingleton (indecProjMod k isAcyclic_singleArrowQuiver .v2 ⟶ N) :=
      (indecProjModHomEquiv k isAcyclic_singleArrowQuiver .v2 N).toEquiv.subsingleton_congr.mpr
        inferInstance
    exact ⟨hHom_sub, Ext.subsingleton_of_projective _ N 0⟩

/-- Section 8.4 asymmetry (lines 1417–1424): although `missingFifthWideA2 k` is itself Serre, its
left perpendicular is **not** Serre, and hence `missingFifthWideA2 k` is **not** a sheaf subcategory
of `ModkQ k SingleArrowQuiver`. -/
theorem not_isSerreClass_leftPerp_missingFifthWideA2 (k : Type) [Field k] :
    ¬ (LeftPerp (missingFifthWideA2 k)).IsSerreClass := by
  rw [leftPerp_missingFifthWideA2 k,
    isSerreClass_sheafSubcat_iff_isSuccessorClosed k isAcyclic_singleArrowQuiver]
  intro hsucc
  have hv2 : SingleArrowQuiver.v2 ∈ ({.v1} : Set SingleArrowQuiver) :=
    hsucc .v1 rfl .v2 ⟨singleArrowA.toPath⟩
  simp at hv2

theorem not_exists_sheafSubcat_missingFifthWideA2 (k : Type) [Field k] :
    ¬ ∃ U : Set SingleArrowQuiver, missingFifthWideA2 k = SheafSubcat k SingleArrowQuiver U := by
  rw [exists_sheafSubcat_iff_doublePerp_and_isSerreClass k isAcyclic_singleArrowQuiver]
  exact fun ⟨_, hSerre⟩ ↦ not_isSerreClass_leftPerp_missingFifthWideA2 k hSerre

/-- Section 7.4 complete classification (lines 1204–1220): every wide
subcategory of $\mathrm{mod}\text{-}kA_2$ is either one of the $4$ sheaf subcategories
$\mathcal{S}_\Sigma$ or the missing fifth wide subcategory $\langle S_1 \rangle$. -/
theorem wideSubcategory_singleArrow_classification (k : Type) [Field k]
    (W : WideSubcategory (ModkQ k SingleArrowQuiver)) :
    (∃ U : Set SingleArrowQuiver, W.prop = SheafSubcat k SingleArrowQuiver U) ∨
      W.prop = missingFifthWideA2 k := by
  have _ : IsWideSubcategory W.prop := W.isWide
  have hS := shortExact_repS1_repP2_repS2 k
  by_cases h1 : W.prop (repS1 k) <;> by_cases h2 : W.prop (repS2 k) <;>
    by_cases hp : W.prop (repP2 k)
  · -- (T, T, T): W = ⊤ = SheafSubcat {.v1, .v2}
    left
    refine ⟨{.v1, .v2}, ?_⟩
    ext M
    have htop : SheafSubcat k SingleArrowQuiver {.v1, .v2} M := fun w hw ↦ by
      cases w <;> simp at hw
    refine ⟨fun _ ↦ htop, fun _ ↦ ?_⟩
    obtain ⟨S_M, hSM, rfl, hsub1, hsub3⟩ := exists_shortExact_subV1_quotV2 M
    obtain ⟨iso1⟩ := isoBiproductRepS1OfSubsingletonV2 hsub1
    obtain ⟨iso3⟩ := isoBiproductRepS2OfSubsingletonV1 hsub3
    have hX₁ : W.prop S_M.X₁ :=
      W.prop.prop_of_iso iso1.symm (IsWideSubcategory.prop_biproduct _ fun _ ↦ h1)
    have hX₃ : W.prop S_M.X₃ :=
      W.prop.prop_of_iso iso3.symm (IsWideSubcategory.prop_biproduct _ fun _ ↦ h2)
    exact W.prop.prop_X₂_of_shortExact hSM hX₁ hX₃
  · -- (T, T, F): impossible since repP2 is an extension of repS2 by repS1
    exact False.elim (hp (W.prop.prop_X₂_of_shortExact hS h1 h2))
  · -- (T, F, T): impossible since repS2 is the cokernel of inlRepS1P2
    exact False.elim (h2 (W.prop.prop_of_isColimit_cokernelCofork hS.gIsCokernel h1 hp))
  · -- (T, F, F): W = missingFifthWideA2 k = ⟨S_1⟩
    right
    ext M
    constructor
    · intro hM w hw
      have hw2 : w = .v2 := hw
      subst hw2
      have hφ0 : (M.mapArrow singleArrowA).hom = 0 := by
        by_contra hne
        exact hp (IsWideSubcategory.prop_of_retract (retractRepP2OfMapArrowNeZero hne) hM)
      have hinj : Function.Injective (M.mapArrow singleArrowA).hom := by
        by_contra hninj
        exact h2 (IsWideSubcategory.prop_of_retract (retractRepS2OfNotInjective hninj) hM)
      have _ : Subsingleton (M.eval .v2) :=
        ⟨fun x₁ x₂ ↦ hinj (by simp [hφ0])⟩
      exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    · intro hM
      have hsub : Subsingleton (M.eval .v2) :=
        ModuleCat.subsingleton_of_isZero (hM .v2 rfl)
      obtain ⟨iso1⟩ := isoBiproductRepS1OfSubsingletonV2 hsub
      exact W.prop.prop_of_iso iso1.symm (IsWideSubcategory.prop_biproduct _ fun _ ↦ h1)
  · -- (F, T, T): impossible since repS1 is the kernel of prjRepP2S2
    exact False.elim (h1 (W.prop.prop_of_isLimit_kernelFork hS.fIsKernel hp h2))
  · -- (F, T, F): W = SheafSubcat {.v2} = ModOff {.v1} = ⟨S_2⟩
    left
    refine ⟨{.v2}, ?_⟩
    rw [sheafSubcat_singleArrow_v2_eq_modOff k]
    ext M
    constructor
    · intro hM w hw
      have hw1 : w = .v1 := hw
      subst hw1
      have hφ0 : (M.mapArrow singleArrowA).hom = 0 := by
        by_contra hne
        exact hp (IsWideSubcategory.prop_of_retract (retractRepP2OfMapArrowNeZero hne) hM)
      have hsurj : Function.Surjective (M.mapArrow singleArrowA).hom := by
        by_contra hnsurj
        exact h1 (IsWideSubcategory.prop_of_retract (retractRepS1OfNotSurjective hnsurj) hM)
      have _ : Subsingleton (M.eval .v1) :=
        ⟨fun y₁ y₂ ↦ by
          obtain ⟨x₁, rfl⟩ := hsurj y₁
          obtain ⟨x₂, rfl⟩ := hsurj y₂
          simp [hφ0]⟩
      exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    · intro hM
      have hsub : Subsingleton (M.eval .v1) :=
        ModuleCat.subsingleton_of_isZero (hM .v1 rfl)
      obtain ⟨iso2⟩ := isoBiproductRepS2OfSubsingletonV1 hsub
      exact W.prop.prop_of_iso iso2.symm (IsWideSubcategory.prop_biproduct _ fun _ ↦ h2)
  · -- (F, F, T): W = SheafSubcat {.v1} = ⟨P(2)⟩
    left
    refine ⟨{.v1}, ?_⟩
    ext M
    rw [sheafSubcat_singleArrow_v1_iff]
    constructor
    · intro hM
      refine ⟨?_, ?_⟩
      · by_contra hninj
        exact h2 (IsWideSubcategory.prop_of_retract (retractRepS2OfNotInjective hninj) hM)
      · by_contra hnsurj
        exact h1 (IsWideSubcategory.prop_of_retract (retractRepS1OfNotSurjective hnsurj) hM)
    · intro hbij
      obtain ⟨isoP⟩ := isoBiproductRepP2OfBijective hbij
      exact W.prop.prop_of_iso isoP.symm (IsWideSubcategory.prop_biproduct _ fun _ ↦ hp)
  · -- (F, F, F): W = ⊥ = SheafSubcat ∅
    left
    refine ⟨∅, ?_⟩
    ext M
    constructor
    · intro hM w _
      have hφ0 : (M.mapArrow singleArrowA).hom = 0 := by
        by_contra hne
        exact hp (IsWideSubcategory.prop_of_retract (retractRepP2OfMapArrowNeZero hne) hM)
      have hinj : Function.Injective (M.mapArrow singleArrowA).hom := by
        by_contra hninj
        exact h2 (IsWideSubcategory.prop_of_retract (retractRepS2OfNotInjective hninj) hM)
      have hsurj : Function.Surjective (M.mapArrow singleArrowA).hom := by
        by_contra hnsurj
        exact h1 (IsWideSubcategory.prop_of_retract (retractRepS1OfNotSurjective hnsurj) hM)
      have hsub2 : Subsingleton (M.eval .v2) := ⟨fun x₁ x₂ ↦ hinj (by simp [hφ0])⟩
      have hsub1 : Subsingleton (M.eval .v1) :=
        ⟨fun y₁ y₂ ↦ by
          obtain ⟨x₁, rfl⟩ := hsurj y₁
          obtain ⟨x₂, rfl⟩ := hsurj y₂
          simp [hφ0]⟩
      let _ : ∀ v : SingleArrowQuiver, Subsingleton (M.eval v) := fun v ↦ by
        cases v
        · exact hsub1
        · exact hsub2
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
    · intro hM
      have hsub1 : Subsingleton (M.eval .v1) := by
        have hbij1 := hM .v1 (by simp)
        exact ⟨fun x₁ x₂ ↦ hbij1.1 (funext fun ⟨u, e⟩ ↦ by cases u <;> exact e.elim)⟩
      have hsub2 : Subsingleton (M.eval .v2) := by
        have hbij2 := hM .v2 (by simp)
        refine ⟨fun x₁ x₂ ↦ hbij2.1 (funext fun ⟨u, e⟩ ↦ ?_)⟩
        cases u
        · exact hsub1.elim _ _
        · exact e.elim
      have hzM : IsZero M := by
        rw [IsZero.iff_id_eq_zero]
        exact singleArrow_hom_ext (LinearMap.ext fun _ ↦ hsub1.elim _ _)
          (LinearMap.ext fun _ ↦ hsub2.elim _ _)
      exact W.prop.prop_of_isZero hzM

/-- Explicit 5-element bijection `Set SingleArrowQuiver ⊕ Unit ≃ WideSubcategory (ModkQ k A_2)`. -/
noncomputable def wideSubcategorySingleArrowEquiv (k : Type) [Field k] :
    Set SingleArrowQuiver ⊕ Unit ≃ WideSubcategory (ModkQ k SingleArrowQuiver) := by
  let f : Set SingleArrowQuiver ⊕ Unit → WideSubcategory (ModkQ k SingleArrowQuiver) := fun x ↦
    match x with
    | Sum.inl U => sheafWideOrderEmbedding k isAcyclic_singleArrowQuiver U
    | Sum.inr () => Subtype.mk (missingFifthWideA2 k) inferInstance
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (U₁ | ⟨⟩) (U₂ | ⟨⟩) h
    · exact congrArg Sum.inl ((sheafWideOrderEmbedding k isAcyclic_singleArrowQuiver).injective h)
    · exfalso
      exact not_exists_sheafSubcat_missingFifthWideA2 k ⟨U₁, (congrArg WideSubcategory.prop h).symm⟩
    · exfalso
      exact not_exists_sheafSubcat_missingFifthWideA2 k ⟨U₂, congrArg WideSubcategory.prop h⟩
    · rfl
  · intro W
    rcases wideSubcategory_singleArrow_classification k W with ⟨U, hU⟩ | h5
    · exact ⟨Sum.inl U, WideSubcategory.ext hU.symm⟩
    · exact ⟨Sum.inr (), WideSubcategory.ext h5.symm⟩

/-- Section 7.4 (lines 1204–1205): `ModkQ k SingleArrowQuiver` has exactly $5 = C_3$ wide
subcategories. -/
theorem card_wideSubcategory_singleArrow (k : Type) [Field k] :
    Nat.card (WideSubcategory (ModkQ k SingleArrowQuiver)) = 5 ∧
      Nat.card (WideSubcategory (ModkQ k SingleArrowQuiver)) = catalan 3 := by
  let eSet : Bool × Bool ≃ Set SingleArrowQuiver :=
    { toFun := fun p ↦ { v | match v with | .v1 => p.1 = true | .v2 => p.2 = true }
      invFun := fun U ↦ (@decide (.v1 ∈ U) (Classical.dec _),
        @decide (.v2 ∈ U) (Classical.dec _))
      left_inv := fun ⟨b₁, b₂⟩ ↦ Prod.ext
        (Bool.eq_iff_iff.mpr (@decide_eq_true_iff _ (Classical.dec _)))
        (Bool.eq_iff_iff.mpr (@decide_eq_true_iff _ (Classical.dec _)))
      right_inv := fun U ↦ Set.ext fun v ↦ by
        cases v <;> exact @decide_eq_true_iff _ (Classical.dec _) }
  have h5 : Nat.card (WideSubcategory (ModkQ k SingleArrowQuiver)) = 5 := by
    rw [← Nat.card_congr (wideSubcategorySingleArrowEquiv k),
      ← Nat.card_congr (Equiv.sumCongr eSet (Equiv.refl Unit)), Nat.card_eq_fintype_card]
    decide
  exact ⟨h5, h5.trans catalan_three.symm⟩

end WideLatticeA2

/-! ### Section 7.4: Successor-Closed & Serre Sheaf Subcategories of Equioriented $A_n$ -/

section EquiorientedAnCount

/-- The equioriented $A_n$ quiver $0 \to 1 \to \dots \to (n - 1)$ (Section 7.4, lines 1222–1223). -/
@[ext]
structure EquiorientedAn (n : ℕ) : Type where
  /-- Vertex index in `Fin n`. -/
  val : Fin n
  deriving DecidableEq

instance instFintypeEquiorientedAn (n : ℕ) : Fintype (EquiorientedAn n) :=
  Fintype.ofEquiv (Fin n)
    { toFun := EquiorientedAn.mk
      invFun := EquiorientedAn.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

instance instQuiverEquiorientedAn (n : ℕ) : Quiver.{0} (EquiorientedAn n) where
  Hom a b := PLift (a.val.val + 1 = b.val.val)

instance instFiniteHomEquiorientedAn (n : ℕ) (a b : EquiorientedAn n) : Finite (a ⟶ b) := by
  dsimp [Quiver.Hom]
  infer_instance

theorem equiorientedAn_val_add_length {n : ℕ} {u w : EquiorientedAn n} (p : Path u w) :
    u.val.val + p.length = w.val.val := by
  induction p with
  | nil => simp
  | @cons c d _ e ih =>
    have he : c.val.val + 1 = d.val.val := e.down
    simp only [Path.length_cons]
    omega

theorem isAcyclic_equiorientedAn (n : ℕ) : Quiver.IsAcyclic (EquiorientedAn n) := by
  rw [Quiver.isAcyclic_iff_forall_not_length_pos]
  intro v p hp
  have h := equiorientedAn_val_add_length p
  omega

theorem nonempty_path_equiorientedAn_of_le {n : ℕ} {u w : EquiorientedAn n}
    (hle : u.val.val ≤ w.val.val) : Nonempty (Path u w) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, w.val.val = u.val.val + d := ⟨w.val.val - u.val.val, by omega⟩
  induction d generalizing w with
  | zero =>
    have huw : u = w := EquiorientedAn.ext (Fin.ext (by omega))
    subst huw
    exact ⟨Path.nil⟩
  | succ m ih =>
    let w' : EquiorientedAn n := ⟨⟨u.val.val + m, by have := w.val.isLt; omega⟩⟩
    obtain ⟨q⟩ := ih (w := w') (Nat.le_add_right u.val.val m) rfl
    have he : w'.val.val + 1 = w.val.val := by
      change (u.val.val + m) + 1 = w.val.val
      omega
    exact ⟨q.cons ⟨he⟩⟩

/-- Bijection between `Fin (n + 1)` and successor-closed subsets of `EquiorientedAn n`: each
threshold `m : Fin (n + 1)` sends to the upper interval `{ x | m.val ≤ x.val.val }`. -/
noncomputable def isSuccessorClosedEquiorientedAnEquiv (n : ℕ) :
    Fin (n + 1) ≃ { U : Set (EquiorientedAn n) // IsSuccessorClosed (EquiorientedAn n) U } := by
  let upperSet (m : Fin (n + 1)) :
      { U : Set (EquiorientedAn n) // IsSuccessorClosed (EquiorientedAn n) U } :=
    ⟨{ x : EquiorientedAn n | m.val ≤ x.val.val }, fun u hu w ⟨p⟩ ↦ by
      have hp := equiorientedAn_val_add_length p
      change m.val ≤ w.val.val
      change m.val ≤ u.val.val at hu
      omega⟩
  refine Equiv.ofBijective upperSet ⟨?_, ?_⟩
  · intro m₁ m₂ h
    by_contra hne
    wlog hlt : m₁.val < m₂.val generalizing m₁ m₂
    · exact this h.symm (Ne.symm hne) (by have : m₁.val ≠ m₂.val := Fin.val_ne_of_ne hne; omega)
    have hm₁_lt_n : m₁.val < n := by omega
    let x : EquiorientedAn n := ⟨⟨m₁.val, hm₁_lt_n⟩⟩
    have hx₁ : x ∈ (upperSet m₁).val := Nat.le_refl m₁.val
    have hx₂ : x ∈ (upperSet m₂).val := (congrArg Subtype.val h) ▸ hx₁
    change m₂.val ≤ m₁.val at hx₂
    omega
  · rintro ⟨U, hU⟩
    let _ : DecidablePred (· ∈ U) := Classical.decPred _
    by_cases hne : ∃ x : EquiorientedAn n, x ∈ U
    · let filt := Finset.univ.filter fun i : Fin n ↦ (⟨i⟩ : EquiorientedAn n) ∈ U
      have hfilt_ne : filt.Nonempty := by
        obtain ⟨⟨i⟩, hi⟩ := hne
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ := filt.min' hfilt_ne
      have hi₀_U : (⟨i₀⟩ : EquiorientedAn n) ∈ U :=
        (Finset.mem_filter.mp (Finset.min'_mem filt hfilt_ne)).2
      refine ⟨⟨i₀.val, by omega⟩, Subtype.ext ?_⟩
      ext ⟨j⟩
      change i₀.val ≤ j.val ↔ (⟨j⟩ : EquiorientedAn n) ∈ U
      constructor
      · intro hle
        exact hU ⟨i₀⟩ hi₀_U ⟨j⟩ (nonempty_path_equiorientedAn_of_le hle)
      · intro hjU
        exact Fin.le_iff_val_le_val.mp
          (Finset.min'_le filt j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjU⟩))
    · refine ⟨⟨n, Nat.lt_succ_self n⟩, Subtype.ext ?_⟩
      ext x
      have hnx : x ∉ U := fun hx ↦ hne ⟨x, hx⟩
      change n ≤ x.val.val ↔ x ∈ U
      exact iff_of_false (by have := x.val.isLt; omega) hnx

/-- Section 7.4 (lines 1222–1223): equioriented $A_n$ has exactly $n + 1$ successor-closed vertex
subsets. -/
theorem card_isSuccessorClosed_equiorientedAn (n : ℕ) :
    Nat.card { U : Set (EquiorientedAn n) // IsSuccessorClosed (EquiorientedAn n) U } = n + 1 := by
  rw [← Nat.card_congr (isSuccessorClosedEquiorientedAnEquiv n), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Section 7.4 (lines 1222–1223): among the $2^n$ sheaf subcategories $\mathcal{S}_\Sigma$ of
$\mathrm{mod}\text{-}kA_n$, exactly $n + 1$ are Serre subcategories. -/
theorem card_isSerreClass_sheafSubcat_equiorientedAn (k : Type) [Field k] (n : ℕ) :
    Nat.card { U : Set (EquiorientedAn n) //
      (SheafSubcat k (EquiorientedAn n) U).IsSerreClass } = n + 1 := by
  let e : { U : Set (EquiorientedAn n) // (SheafSubcat k (EquiorientedAn n) U).IsSerreClass } ≃
      { U : Set (EquiorientedAn n) // IsSuccessorClosed (EquiorientedAn n) U } :=
    Equiv.subtypeEquivRight fun U ↦
      isSerreClass_sheafSubcat_iff_isSuccessorClosed k (isAcyclic_equiorientedAn n) U
  rw [Nat.card_congr e, card_isSuccessorClosed_equiorientedAn n]

end EquiorientedAnCount

end Papers.arxiv_2510_23580
