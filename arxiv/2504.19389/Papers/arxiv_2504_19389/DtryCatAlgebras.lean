module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Lynch, Markus Lohmayer, "Directories:
   A Convenient and Well-Behaved Formalism for Hierarchical Organization in Categorical Systems
   Theory", arXiv:2504.19389, https://arxiv.org/abs/2504.19389v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19389.SymmetricMonoidalAlgebras
public import Papers.arxiv_2504_19389.StrictMonoidalAlgebras
public import Papers.arxiv_2504_19389.DtryCatVariantsTwoMonad
import Papers.arxiv_2504_19389.DtryCatBlockCoherence

/-!
# Symmetric, Cocartesian, and Cartesian Strict Monoidal 2-Algebras of `DtryCat`

Formalization of Section 3.4, Example 1601 (`directories.tex` lines 1601–1644) of Owen Lynch and
Markus Lohmayer, *"Directories: A Convenient and Well-Behaved Formalism for Hierarchical
Organization in Categorical Systems Theory"* (`arXiv:2504.19389v2`):

* `symStrictMonoidalFinFamEqFunctor`, `symStrictMonoidalFinFamEqAlgebra`: any symmetric strict
  monoidal category forms a strict `finFamEqMonad`-algebra.
* `symStrictMonoidalDtryCatIsoTwoAlgebra`, `cocartStrictMonoidalDtryCatTwoAlgebra`,
  `cartStrictMonoidalDtryCatOpTwoAlgebra`: pulling back along the strict monad morphisms into
  `finFamEqMonad`, `finFamFunEqMonad`, and `finFamFunEqOpMonad` equips any symmetric, cocartesian,
  or cartesian strict monoidal category with a strict 2-algebra structure for `dtryCatIsoTwoMonad`,
  `dtryCatTwoMonad`, or `dtryCatOpTwoMonad`, respectively.
* `dtryCatOp_diagram_direction_disproof`: concrete counterexample verifying that the forward-index
  TikZ diagram at `directories.tex` lines 1551–1559 does not describe `DtryCat((-)^{op})^{op}`.
* `dtryCatAlgebras_nonvacuity`: joint non-vacuity witness on nontrivial strict monoidal categories.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
  CategoryTheory.SymmetricCategory Opposite

universe v u

/-! ### Part 2: Symmetric Strict Monoidal `finFamEqMonad`-Algebra -/

/-- Action functor `FinFamEq C ⥤ C` of a symmetric monoidal category, sending a finite
family to its iterated tensor product and acting on bijective reindexings via `equivIso`. -/
@[expose] noncomputable def symStrictMonoidalFinFamEqFunctor (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory C] :
    FinFamEq C ⥤ C where
  obj X := strictTensorFin X.obj.len X.obj.obj
  map {X Y} α :=
    strictTensorFinMap (fun i ↦ α.hom.φ i) ≫ (equivIso Y.obj.obj (FinFamEq.equiv α)).hom
  map_id X := by
    have he : (equivIso X.obj.obj (FinFamEq.equiv (𝟙 X))).hom =
        𝟙 (strictTensorFin X.obj.len X.obj.obj) := by
      have h1 : (equivIso X.obj.obj (FinFamEq.equiv (𝟙 X))).hom ≍
          (equivIso X.obj.obj (Equiv.refl _)).hom :=
        equivIso_heq_congr rfl rfl (Y₂ := X.obj.obj) (fun _ ↦ rfl) _ _ fun _ ↦ rfl
      rw [equivIso_refl, Iso.refl_hom] at h1
      exact eq_of_heq h1
    change strictTensorFinMap (fun i ↦ 𝟙 (X.obj.obj i)) ≫
      (equivIso X.obj.obj (FinFamEq.equiv (𝟙 X))).hom = _
    rw [he, Category.comp_id, strictTensorFinMap_id]
  map_comp {X Y Z} α β := by
    have htr : (equivIso Z.obj.obj (FinFamEq.equiv (α ≫ β))).hom =
        (equivIso (Z.obj.obj ∘ FinFamEq.equiv β) (FinFamEq.equiv α)).hom ≫
          (equivIso Z.obj.obj (FinFamEq.equiv β)).hom := by
      rw [equivIso_trans]
      exact eq_of_heq (equivIso_heq_congr rfl rfl (Y₂ := Z.obj.obj) (fun _ ↦ rfl) _ _ fun _ ↦ rfl)
    have hcomp : strictTensorFinMap (fun i ↦ α.hom.φ i ≫ β.hom.φ (α.hom.f i)) =
        strictTensorFinMap (fun i ↦ α.hom.φ i) ≫
          strictTensorFinMap (fun i ↦ β.hom.φ (α.hom.f i)) :=
      strictTensorFinMap_comp (fun i ↦ α.hom.φ i) (fun i ↦ β.hom.φ (α.hom.f i))
    change strictTensorFinMap (fun i ↦ α.hom.φ i ≫ β.hom.φ (α.hom.f i)) ≫
      (equivIso Z.obj.obj (FinFamEq.equiv (α ≫ β))).hom = _
    calc strictTensorFinMap (fun i ↦ α.hom.φ i ≫ β.hom.φ (α.hom.f i)) ≫
          (equivIso Z.obj.obj (FinFamEq.equiv (α ≫ β))).hom
      _ = (strictTensorFinMap (fun i ↦ α.hom.φ i) ≫
            strictTensorFinMap (fun i ↦ β.hom.φ (α.hom.f i))) ≫
          ((equivIso (Z.obj.obj ∘ FinFamEq.equiv β) (FinFamEq.equiv α)).hom ≫
            (equivIso Z.obj.obj (FinFamEq.equiv β)).hom) := by rw [hcomp, htr]; rfl
      _ = (strictTensorFinMap (fun i ↦ α.hom.φ i) ≫
            (strictTensorFinMap (fun i ↦ β.hom.φ (α.hom.f i)) ≫
              (equivIso (Z.obj.obj ∘ FinFamEq.equiv β) (FinFamEq.equiv α)).hom)) ≫
          (equivIso Z.obj.obj (FinFamEq.equiv β)).hom :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (equivIso Z.obj.obj (FinFamEq.equiv β)).hom) (Category.assoc _ _ _))
      _ = (strictTensorFinMap (fun i ↦ α.hom.φ i) ≫
            ((equivIso Y.obj.obj (FinFamEq.equiv α)).hom ≫
              strictTensorFinMap (fun j ↦ β.hom.φ j))) ≫
          (equivIso Z.obj.obj (FinFamEq.equiv β)).hom := by
        erw [equivIso_natural (fun j ↦ β.hom.φ j) (FinFamEq.equiv α)]; rfl
      _ = ((strictTensorFinMap (fun i ↦ α.hom.φ i) ≫ (equivIso Y.obj.obj (FinFamEq.equiv α)).hom) ≫
            strictTensorFinMap (fun j ↦ β.hom.φ j)) ≫
          (equivIso Z.obj.obj (FinFamEq.equiv β)).hom :=
        congrArg (· ≫ (equivIso Z.obj.obj (FinFamEq.equiv β)).hom) (Category.assoc _ _ _).symm
      _ = (strictTensorFinMap (fun i ↦ α.hom.φ i) ≫ (equivIso Y.obj.obj (FinFamEq.equiv α)).hom) ≫
          (strictTensorFinMap (fun j ↦ β.hom.φ j) ≫ (equivIso Z.obj.obj (FinFamEq.equiv β)).hom) :=
        Category.assoc _ _ _

@[simp] theorem symStrictMonoidalFinFamEqFunctor_obj (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory C] (X : FinFamEq C) :
    (symStrictMonoidalFinFamEqFunctor C).obj X = strictTensorFin X.obj.len X.obj.obj := rfl

@[simp] theorem symStrictMonoidalFinFamEqFunctor_map (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory C] {X Y : FinFamEq C} (α : X ⟶ Y) :
    (symStrictMonoidalFinFamEqFunctor C).map α =
      strictTensorFinMap (fun i ↦ α.hom.φ i) ≫ (equivIso Y.obj.obj (FinFamEq.equiv α)).hom := rfl

/-- Unit law for `symStrictMonoidalFinFamEqFunctor`. -/
theorem symStrictMonoidalFinFamEqFunctor_unit (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory C] [StrictMonoidalCategory C] :
    finFamEqSingle C ⋙ symStrictMonoidalFinFamEqFunctor C = 𝟭 C := by
  refine strict_functor_ext (fun x ↦ strictTensorFin_one (fun _ ↦ x)) (fun {x y} f ↦ ?_)
  have he : (equivIso (fun _ : Fin 1 ↦ y) (FinFamEq.equiv ((finFamEqSingle C).map f))).hom =
      𝟙 (strictTensorFin 1 (fun _ : Fin 1 ↦ y)) := by
    have h1 : (equivIso (fun _ : Fin 1 ↦ y) (FinFamEq.equiv ((finFamEqSingle C).map f))).hom ≍
        (equivIso (fun _ : Fin 1 ↦ y) (Equiv.refl _)).hom :=
      equivIso_heq_congr rfl rfl (Y₂ := fun _ : Fin 1 ↦ y) (fun _ ↦ rfl) _ _ fun _ ↦ rfl
    rw [equivIso_refl, Iso.refl_hom] at h1
    exact eq_of_heq h1
  change strictTensorFinMap (fun _ : Fin 1 ↦ f) ≫
      (equivIso (fun _ : Fin 1 ↦ y) (FinFamEq.equiv ((finFamEqSingle C).map f))).hom ≍ f
  rw [he, Category.comp_id, strictTensorFinMap_succ, strictTensorFinMap_zero]
  change f ⊗ₘ 𝟙 (𝟙_ C) ≍ f
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  exact strict_whiskerRight_unit_heq f

/-- Associativity law for `symStrictMonoidalFinFamEqFunctor`. -/
theorem symStrictMonoidalFinFamEqFunctor_assoc (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory C] [StrictMonoidalCategory C] :
    finFamEqJoin C ⋙ symStrictMonoidalFinFamEqFunctor C =
      finFamEqMap (symStrictMonoidalFinFamEqFunctor C) ⋙ symStrictMonoidalFinFamEqFunctor C := by
  refine strict_functor_ext
    (fun X ↦ strictTensorFin_sigma X.obj.len (fun i ↦ (X.obj.obj i).obj.len)
      (fun i ↦ (X.obj.obj i).obj.obj))
    (fun {X Y} α ↦ ?_)
  let mX : Fin X.obj.len → ℕ := fun i ↦ (X.obj.obj i).obj.len
  let mY : Fin Y.obj.len → ℕ := fun j ↦ (Y.obj.obj j).obj.len
  let ZX : (i : Fin X.obj.len) → Fin (mX i) → C := fun i ↦ (X.obj.obj i).obj.obj
  let ZY : (j : Fin Y.obj.len) → Fin (mY j) → C := fun j ↦ (Y.obj.obj j).obj.obj
  let eOut : Fin X.obj.len ≃ Fin Y.obj.len := FinFamEq.equiv α
  let eIn : ∀ i : Fin X.obj.len, Fin (mX i) ≃ Fin (mY (eOut i)) :=
    fun i ↦ FinFamEq.equiv (α.hom.φ i)
  let eFlat : Fin (∑ i, mX i) ≃ Fin (∑ j, mY j) := FinFamEq.equiv ((finFamEqJoin C).map α)
  have hFlat : eFlat = (sigmaInnerEquiv eIn).trans (sigmaOuterEquiv mY eOut) := by
    ext p
    have hL : eFlat p = finSigmaFinEquiv ⟨eOut (finSigmaFinEquiv.symm p).1,
        eIn (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2⟩ := rfl
    have hR : ((sigmaInnerEquiv eIn).trans (sigmaOuterEquiv mY eOut)) p =
        finSigmaFinEquiv ⟨eOut (finSigmaFinEquiv.symm p).1,
          eIn (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2⟩ :=
      finSigmaFinEquiv.symm.injective (by
        rw [Equiv.trans_apply, finSigmaFinEquiv_symm_sigmaOuter,
          finSigmaFinEquiv_symm_sigmaInner, Equiv.symm_apply_apply])
    exact congrArg Fin.val (hL.trans hR.symm)
  have hM : strictTensorFinMap (fun p ↦ ((finFamEqJoin C).map α).hom.φ p) ≍
      strictTensorFinMap (fun i ↦ strictTensorFinMap (fun j ↦ (α.hom.φ i).hom.φ j)) :=
    (strictTensorFinMap_heq_congr rfl (fun _ ↦ rfl)
      (fun p ↦ evalSigma_eq ZY (finSigmaFinEquiv.symm_apply_apply _))
      (fun p ↦ ((finFamEqJoin C).map α).hom.φ p)
      (fun p ↦ (α.hom.φ (finSigmaFinEquiv.symm p).1).hom.φ (finSigmaFinEquiv.symm p).2)
      (fun _ ↦ heq_of_comp_eqToHom _ _)).trans
      (strictTensorFinMap_sigma_heq mX (fun i j ↦ (α.hom.φ i).hom.φ j))
  have hI : (equivIso (evalSigma ZY ∘ sigmaOuterEquiv mY eOut) (sigmaInnerEquiv eIn)).hom ≍
      strictTensorFinMap (fun i ↦ (equivIso (ZY (eOut i)) (eIn i)).hom) :=
    (equivIso_heq_congr rfl rfl (Y₂ := evalSigma (fun i ↦ ZY (eOut i)))
      (fun p ↦ evalSigma_sigmaOuter mY eOut ZY p) _ _ fun _ ↦ rfl).trans
      (equivIso_sigma_inner_heq eIn (fun i ↦ ZY (eOut i)))
  have hO : (equivIso (evalSigma ZY) (sigmaOuterEquiv mY eOut)).hom ≍
      (equivIso (fun j ↦ strictTensorFin (mY j) (ZY j)) eOut).hom :=
    equivIso_sigma_outer_heq mY eOut ZY
  have hMid1 : strictTensorFin (∑ i, mX i)
      ((evalSigma ZY ∘ sigmaOuterEquiv mY eOut) ∘ sigmaInnerEquiv eIn) =
      strictTensorFin X.obj.len (fun i ↦ strictTensorFin (mX i) (fun j ↦ ZY (eOut i) (eIn i j))) :=
    (strictTensorFin_congr rfl fun p ↦ by
      simp only [Function.comp_apply, evalSigma_sigmaOuter]
      exact evalSigma_eq (fun i ↦ ZY (eOut i)) (finSigmaFinEquiv_symm_sigmaInner eIn p)).trans
      (strictTensorFin_evalSigma mX (fun i j ↦ ZY (eOut i) (eIn i j)))
  have hMid2 : strictTensorFin (∑ i, mY (eOut i)) (evalSigma ZY ∘ sigmaOuterEquiv mY eOut) =
      strictTensorFin X.obj.len (fun i ↦ strictTensorFin (mY (eOut i)) (ZY (eOut i))) :=
    (strictTensorFin_congr rfl fun p ↦ evalSigma_sigmaOuter mY eOut ZY p).trans
      (strictTensorFin_evalSigma (fun i ↦ mY (eOut i)) (fun i ↦ ZY (eOut i)))
  have hIO : (equivIso (evalSigma ZY) eFlat).hom ≍
      strictTensorFinMap (fun i ↦ (equivIso (ZY (eOut i)) (eIn i)).hom) ≫
        (equivIso (fun j ↦ strictTensorFin (mY j) (ZY j)) eOut).hom := by
    have heq_f : (equivIso (evalSigma ZY) eFlat).hom ≍
        (equivIso (evalSigma ZY) ((sigmaInnerEquiv eIn).trans (sigmaOuterEquiv mY eOut))).hom := by
      rw [hFlat]
    refine heq_f.trans ?_
    rw [← equivIso_trans]
    exact heq_comp_of_heq hMid1 hMid2 (strictTensorFin_evalSigma mY ZY) hI hO
  have hMid1' : strictTensorFin (∑ i, mX i) (evalSigma ZY ∘ eFlat) =
      strictTensorFin X.obj.len (fun i ↦ strictTensorFin (mX i) (fun j ↦ ZY (eOut i) (eIn i j))) :=
    (strictTensorFin_congr rfl fun p ↦ by rw [hFlat]; rfl).trans hMid1
  have hR : strictTensorFinMap (fun i ↦ strictTensorFinMap (fun j ↦ (α.hom.φ i).hom.φ j) ≫
        (equivIso (ZY (eOut i)) (eIn i)).hom) ≫
      (equivIso (fun j ↦ strictTensorFin (mY j) (ZY j)) eOut).hom =
      strictTensorFinMap (fun i ↦ strictTensorFinMap (fun j ↦ (α.hom.φ i).hom.φ j)) ≫
        (strictTensorFinMap (fun i ↦ (equivIso (ZY (eOut i)) (eIn i)).hom) ≫
          (equivIso (fun j ↦ strictTensorFin (mY j) (ZY j)) eOut).hom) := by
    erw [strictTensorFinMap_comp, Category.assoc]
  exact (heq_comp_of_heq (strictTensorFin_evalSigma mX ZX) hMid1'
    (strictTensorFin_evalSigma mY ZY) hM hIO).trans (heq_of_eq hR.symm)

/-- Any symmetric strict monoidal category forms a strict `finFamEqMonad`-algebra. -/
@[expose] noncomputable def symStrictMonoidalFinFamEqAlgebra (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory C] [StrictMonoidalCategory C] :
    finFamEqMonad.{v, u}.Algebra where
  A := Cat.of C
  a := (symStrictMonoidalFinFamEqFunctor C).toCatHom
  unit := Cat.Hom.ext (symStrictMonoidalFinFamEqFunctor_unit C)
  assoc := Cat.Hom.ext (symStrictMonoidalFinFamEqFunctor_assoc C)

@[simp] theorem symStrictMonoidalFinFamEqAlgebra_A (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory C] [StrictMonoidalCategory C] :
    (symStrictMonoidalFinFamEqAlgebra C).A = Cat.of C := rfl

@[simp] theorem symStrictMonoidalFinFamEqAlgebra_a (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory C] [StrictMonoidalCategory C] :
    (symStrictMonoidalFinFamEqAlgebra C).a = (symStrictMonoidalFinFamEqFunctor C).toCatHom := rfl

/-! ### Part 3: Example 1601 Strict 2-Algebras for `DtryCat_≅`, `DtryCat`, and `DtryCatOp` -/

/-- Example 1601: any symmetric strict monoidal category carries a strict `dtryCatIsoTwoMonad`
2-algebra structure pulled back along `dtryCatIsoToFinFamEqMonadHom`. -/
@[expose] noncomputable def symStrictMonoidalDtryCatIsoTwoAlgebra (Sym : Type u) [LinearOrder Sym]
    (C : Type u) [Category.{u} C] [MonoidalCategory.{u} C] [SymmetricCategory C]
    [StrictMonoidalCategory C] : TwoAlgebra (dtryCatIsoTwoMonad Sym) :=
  TwoAlgebra.ofMonadHom
    (eqToHom (dtryCatIsoTwoMonad_toMonad Sym) ≫ dtryCatIsoToFinFamEqMonadHom Sym)
    (symStrictMonoidalFinFamEqAlgebra C)

@[simp] theorem symStrictMonoidalDtryCatIsoTwoAlgebra_obj (Sym : Type u) [LinearOrder Sym]
    (C : Type u) [Category.{u} C] [MonoidalCategory.{u} C] [SymmetricCategory C]
    [StrictMonoidalCategory C] :
    (symStrictMonoidalDtryCatIsoTwoAlgebra Sym C).obj = Cat.of C := rfl

/-- Example 1601: any cocartesian strict monoidal category carries a strict `dtryCatTwoMonad`
2-algebra structure pulled back along `dtryCatToFinFamFunEqMonadHom`. -/
@[expose] noncomputable def cocartStrictMonoidalDtryCatTwoAlgebra (Sym : Type u) [LinearOrder Sym]
    (C : Type u) [Category.{u} C] [CocartesianMonoidalCategory.{u} C]
    [StrictMonoidalCategory C] : TwoAlgebra (dtryCatTwoMonad Sym) :=
  TwoAlgebra.ofMonadHom
    (eqToHom (dtryCatTwoMonad_toMonad Sym) ≫ dtryCatToFinFamFunEqMonadHom Sym)
    (cocartStrictMonoidalFinFamFunEqAlgebra C)

@[simp] theorem cocartStrictMonoidalDtryCatTwoAlgebra_obj (Sym : Type u) [LinearOrder Sym]
    (C : Type u) [Category.{u} C] [CocartesianMonoidalCategory.{u} C]
    [StrictMonoidalCategory C] :
    (cocartStrictMonoidalDtryCatTwoAlgebra Sym C).obj = Cat.of C := rfl

/-- Example 1601: any cartesian strict monoidal category carries a strict `dtryCatOpTwoMonad`
2-algebra structure pulled back along `dtryCatOpToFinFamFunEqOpMonadHom`. -/
@[expose] noncomputable def cartStrictMonoidalDtryCatOpTwoAlgebra (Sym : Type u) [LinearOrder Sym]
    (C : Type u) [Category.{u} C] [CartesianMonoidalCategory.{u} C]
    [StrictMonoidalCategory C] : TwoAlgebra (dtryCatOpTwoMonad Sym) :=
  TwoAlgebra.ofMonadHom (dtryCatOpToFinFamFunEqOpMonadHom Sym)
    (cartStrictMonoidalFinFamFunEqOpAlgebra C)

@[simp] theorem cartStrictMonoidalDtryCatOpTwoAlgebra_obj (Sym : Type u) [LinearOrder Sym]
    (C : Type u) [Category.{u} C] [CartesianMonoidalCategory.{u} C]
    [StrictMonoidalCategory C] :
    (cartStrictMonoidalDtryCatOpTwoAlgebra Sym C).obj = Cat.of C := rfl

/-! ### Part 4: Erratum 2 Disproof (Opposite Diagram Direction in `DtryCat((-)^{op})^{op}`) -/

/-- Disproof of the morphism diagram direction drawn for `DtryCat((-)^{op})^{op}`: for the empty
directory `X = op ⟨none⟩` and singleton directory `Y = op ⟨some (FreeTree.pure _)⟩` over
`Sym = ULift Bool` and `C = Discrete (ULift Bool)`, there is no morphism `X ⟶ Y` in
`DtryCatOp Sym C`, whereas the forward-index / backward-morphism diagram type is inhabited; hence
no equivalence exists between `X ⟶ Y` and that diagram type. -/
theorem dtryCatOp_diagram_direction_disproof :
    let Sym := ULift.{0} Bool
    let C := Discrete (ULift.{0} Bool)
    let X : DtryCatOp Sym C := op ⟨none⟩
    let Y : DtryCatOp Sym C := op ⟨some (FreeTree.pure (op (Discrete.mk (ULift.up true))))⟩
    IsEmpty (X ⟶ Y) ∧
      Nonempty (Σ f₀ : (dtryPaths Sym X.unop.toDtry).1 → (dtryPaths Sym Y.unop.toDtry).1,
        ∀ p, (dtryPathVal Y.unop.toDtry (f₀ p)).unop ⟶ (dtryPathVal X.unop.toDtry p).unop) ∧
      IsEmpty ((X ⟶ Y) ≃
        (Σ f₀ : (dtryPaths Sym X.unop.toDtry).1 → (dtryPaths Sym Y.unop.toDtry).1,
          ∀ p, (dtryPathVal Y.unop.toDtry (f₀ p)).unop ⟶ (dtryPathVal X.unop.toDtry p).unop)) := by
  intro Sym C X Y
  have hX_empty : IsEmpty (dtryPaths Sym X.unop.toDtry).1 := ⟨fun ⟨l, hl⟩ ↦ by
    have hmap : dtryEquivPrefixFree Sym Cᵒᵖ (none : Dtry Sym Cᵒᵖ) =
        (prefixFreePFunctor Sym).map Empty.elim (dtryEquivPrefixFree Sym Empty none) :=
      dtryEquivPrefixFree_map (Empty.elim : Empty → Cᵒᵖ) none
    rw [dtryPaths_def, congrArg (fun o : (prefixFreePFunctor Sym).Obj Cᵒᵖ ↦ o.fst.1) hmap] at hl
    exact Empty.elim ((dtryEquivPrefixFree Sym Empty none).snd ⟨l, hl⟩)⟩
  have hY_nonempty : Nonempty (dtryPaths Sym Y.unop.toDtry).1 := by
    let c₀ : Cᵒᵖ := op (Discrete.mk (ULift.up true))
    have hη : dtryEquivPrefixFree Sym Cᵒᵖ Y.unop.toDtry = prefixFreePure c₀ := by
      rw [show Y.unop.toDtry = (dtryMonad Sym).η.app Cᵒᵖ c₀ from
        (dtryMonad_η_app_apply Sym Cᵒᵖ c₀).symm]
      exact dtryEquivPrefixFree_η Sym Cᵒᵖ c₀
    exact ⟨⟨[], by
      rw [dtryPaths_def, congrArg (fun o : (prefixFreePFunctor Sym).Obj Cᵒᵖ ↦ o.fst.1) hη]
      exact Finset.mem_singleton_self []⟩⟩
  have hHomEmpty : IsEmpty (X ⟶ Y) := ⟨fun α ↦
    let ⟨p'⟩ := hY_nonempty; hX_empty.elim ((dtryCatOpHomEquiv X Y α).1 p')⟩
  have hDiagNonempty :
      Nonempty (Σ f₀ : (dtryPaths Sym X.unop.toDtry).1 → (dtryPaths Sym Y.unop.toDtry).1,
        ∀ p, (dtryPathVal Y.unop.toDtry (f₀ p)).unop ⟶ (dtryPathVal X.unop.toDtry p).unop) :=
    ⟨⟨fun p ↦ hX_empty.elim p, fun p ↦ hX_empty.elim p⟩⟩
  refine ⟨hHomEmpty, hDiagNonempty, ⟨fun e ↦ let ⟨w⟩ := hDiagNonempty; hHomEmpty.elim (e.symm w)⟩⟩

/-! ### Part 5: Joint Non-Vacuity Witness -/

private structure BoolLat : Type where val : Bool

private noncomputable instance instCategoryBoolLat : Category.{0} BoolLat where
  Hom a b := PLift (a.val = true → b.val = true)
  id _ := ⟨id⟩
  comp f g := ⟨g.down ∘ f.down⟩

private noncomputable instance instMonoidalCategoryStructBoolLat :
    MonoidalCategoryStruct BoolLat where
  tensorObj a b := ⟨a.val && b.val⟩
  whiskerLeft _ _ _ f := ⟨fun h ↦ Bool.and_eq_true_iff.mpr
    ⟨(Bool.and_eq_true_iff.mp h).1, f.down (Bool.and_eq_true_iff.mp h).2⟩⟩
  whiskerRight f _ := ⟨fun h ↦ Bool.and_eq_true_iff.mpr
    ⟨f.down (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩⟩
  tensorUnit := ⟨true⟩
  associator a b c := eqToIso (congrArg BoolLat.mk (Bool.and_assoc a.val b.val c.val))
  leftUnitor a := eqToIso (congrArg BoolLat.mk (Bool.true_and a.val))
  rightUnitor a := eqToIso (congrArg BoolLat.mk (Bool.and_true a.val))

private noncomputable instance instMonoidalCategoryBoolLat : MonoidalCategory BoolLat := {}

private noncomputable instance instStrictMonoidalCategoryBoolLat :
    StrictMonoidalCategory BoolLat where
  tensor_assoc a b c := congrArg BoolLat.mk (Bool.and_assoc a.val b.val c.val)
  tensor_left_unit a := congrArg BoolLat.mk (Bool.true_and a.val)
  tensor_right_unit a := congrArg BoolLat.mk (Bool.and_true a.val)
  associator_eqToIso _ _ _ := rfl; leftUnitor_eqToIso _ := rfl; rightUnitor_eqToIso _ := rfl

private noncomputable instance instCartesianMonoidalCategoryBoolLat :
    CartesianMonoidalCategory.{0} BoolLat where
  isTerminalTensorUnit := Limits.IsTerminal.ofUniqueHom (fun _ ↦ ⟨fun _ ↦ rfl⟩) fun _ _ ↦ rfl
  fst _ _ := ⟨fun h ↦ (Bool.and_eq_true_iff.mp h).1⟩
  snd _ _ := ⟨fun h ↦ (Bool.and_eq_true_iff.mp h).2⟩
  tensorProductIsBinaryProduct _ _ := Limits.BinaryFan.IsLimit.mk _
    (fun f g ↦ ⟨fun h ↦ Bool.and_eq_true_iff.mpr ⟨f.down h, g.down h⟩⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ _ _ _ ↦ rfl

/-- Joint non-vacuity witness: all three Example 1601 2-algebra constructions
(`symStrictMonoidalDtryCatIsoTwoAlgebra`, `cocartStrictMonoidalDtryCatTwoAlgebra`, and
`cartStrictMonoidalDtryCatOpTwoAlgebra`) are jointly inhabited on concrete nontrivial strict
monoidal categories (`BoolLatᵒᵖ` and `BoolLat`) over `Sym = ULift Bool`. -/
theorem dtryCatAlgebras_nonvacuity :
    let Sym := ULift.{0} Bool
    let _ : LinearOrder Sym := LinearOrder.lift' ULift.down ULift.down_injective
    ∃ (A₁ : TwoAlgebra (dtryCatIsoTwoMonad Sym)) (A₂ : TwoAlgebra (dtryCatTwoMonad Sym))
      (A₃ : TwoAlgebra (dtryCatOpTwoMonad Sym)),
      Nontrivial A₁.obj ∧ Nontrivial A₂.obj ∧ Nontrivial A₃.obj := by
  intro Sym _
  let _ : SymmetricCategory BoolLatᵒᵖ := SymmetricCategory.ofCocartesianMonoidalCategory
  refine ⟨symStrictMonoidalDtryCatIsoTwoAlgebra Sym BoolLatᵒᵖ,
    cocartStrictMonoidalDtryCatTwoAlgebra Sym BoolLatᵒᵖ,
    cartStrictMonoidalDtryCatOpTwoAlgebra Sym BoolLat, ?_, ?_, ?_⟩
  · exact ⟨⟨op ⟨false⟩, op ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg (fun x ↦ x.unop.val) h)⟩⟩
  · exact ⟨⟨op ⟨false⟩, op ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg (fun x ↦ x.unop.val) h)⟩⟩
  · exact ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg BoolLat.val h)⟩⟩

end Papers.arxiv_2504_19389
