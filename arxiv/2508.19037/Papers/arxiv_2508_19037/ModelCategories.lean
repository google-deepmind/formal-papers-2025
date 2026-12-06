module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Miladinović,
   "$G\mathrm{-CGWH}$ spaces and their (homotopy) colimits", arXiv:2508.19037,
   https://arxiv.org/abs/2508.19037. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.DerivedAdjunction
public import PaperLib.CategoryTheory.MorphismProperty.Functorial
public import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant
public import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureFibrant
public import Mathlib.CategoryTheory.Limits.HasLimits
public import TauCeti.Topology.Homotopy.SerreFibration.Basic

import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Model Categories, Homotopy Categories, and Homotopy Colimits

This module formalizes the model-categorical foundations and homotopy-colimit constructions of
Section 2 of `arXiv:2508.19037` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
retracts of morphisms and objects, closed model category axioms, fibrant and cofibrant replacement
functors from functorial factorizations, fibrancy of all topological spaces in Quillen's Serre
fibration structure, equivalences of homotopy categories `Ho(M_c) ≌ Ho(M)` and `Ho(M_f) ≌ Ho(M)`,
total left derived functors `hocolim := 𝕃^tot colim` on diagram categories, and projective
cofibrancy and colimit computation for sequential diagrams `ℕ ⥤ M`.

## Main declarations

- `Papers.arxiv_2508_19037.retract_iff_retractArrow_id`: equivalence between object retracts and
  morphism retracts of identity arrows.
- `Papers.arxiv_2508_19037.fibrantReplacementFunctor`,
  `Papers.arxiv_2508_19037.cofibrantReplacementFunctor`: functorial fibrant and cofibrant
  replacement functors `M ⥤ FibrantObject M` and `M ⥤ CofibrantObject M`.
- `Papers.arxiv_2508_19037.serreFibrations_terminal_from`: every topological space is fibrant
  with respect to `TauCeti.TopCat.serreFibrations`.
- `Papers.arxiv_2508_19037.cofibrantHoEquiv`,
  `Papers.arxiv_2508_19037.fibrantHoEquiv`: equivalences of localized homotopy categories
  `(weakEquivalences (CofibrantObject M)).Localization ≌ (weakEquivalences M).Localization` and
  `(weakEquivalences (FibrantObject M)).Localization ≌ (weakEquivalences M).Localization`.
- `Papers.arxiv_2508_19037.hocolimFunctor`,
  `Papers.arxiv_2508_19037.hocolimFunctor_obj_iso_of_isCofibrant`,
  `Papers.arxiv_2508_19037.isCofibrant_of_nat_cofibration_steps`,
  `Papers.arxiv_2508_19037.hocolimFunctor_nat_obj_iso_colimit`: homotopy colimit functor as a
  total left derived functor and its computation via sequential cofibrant replacements.

## Source correspondence

- `GCGWHspaces.tex`, Section 2 (`Model categories`):
  - Definition 2.1 & Remark 2.2: `CategoryTheory.RetractArrow`, `retract_iff_retractArrow_id`.
  - Definitions 2.3–2.5 & Remark 2.6: `HomotopicalAlgebra.ModelCategory`,
    `HomotopicalAlgebra.IsFibrant`, `HomotopicalAlgebra.IsCofibrant`,
    `fibrantReplacementFunctor`, `cofibrantReplacementFunctor`.
  - Example 2.7: `serreFibrations_terminal_from`.
  - Definition 2.8 & Lemma 2.9: `cofibrantHoEquiv`, `fibrantHoEquiv`.
  - Definition 2.10, Example 2.11, & Example 2.12:
    `hocolimFunctor`, `hocolimFunctor_obj_iso_of_isCofibrant`,
    `isCofibrant_of_nat_cofibration_steps`, `hocolimFunctor_nat_obj_iso_colimit`.

## Formalization Notes

None.
-/

@[expose] public section

universe v v₁ u u₁

open CategoryTheory Category Limits MorphismProperty HomotopicalAlgebra

namespace Papers.arxiv_2508_19037

/-! ### 1. Retracts, Replacement Functors, and Fibrancy of Topological Spaces -/

section Retracts

variable {M : Type u} [Category.{v} M]

/-- An object `A` is a retract of `X` in `M` if and only if `𝟙 A` is a retract of `𝟙 X` in the
arrow category of `M`. -/
theorem retract_iff_retractArrow_id (A X : M) :
    Nonempty (Retract A X) ↔ Nonempty (RetractArrow (𝟙 A) (𝟙 X)) := by
  refine ⟨fun ⟨r⟩ ↦ ⟨⟨Arrow.homMk r.i r.i (by simp), Arrow.homMk r.r r.r (by simp), ?_⟩⟩,
    fun ⟨r⟩ ↦ ⟨⟨r.i.left, r.r.left, ?_⟩⟩⟩
  · ext <;> exact r.retract
  · exact congrArg CommaMorphism.left r.retract

end Retracts

section ReplacementFunctors

variable {M : Type u} [Category.{v} M] [ModelCategory M]

/-- Functorial fibrant replacement functor `M ⥤ FibrantObject M` induced by a functorial
factorization of morphisms into trivial cofibrations followed by fibrations. -/
noncomputable def fibrantReplacementFunctor
    (fac : FunctorialFactorizationData (trivialCofibrations M) (fibrations M)) :
    M ⥤ FibrantObject M where
  obj X :=
    { obj := (fac.factorizationData (terminal.from X)).Z
      property := by
        change IsFibrant (fac.factorizationData (terminal.from X)).Z
        rw [isFibrant_iff_of_isTerminal (fac.factorizationData (terminal.from X)).p
          terminalIsTerminal]
        exact (fibration_iff _).mpr (fac.factorizationData (terminal.from X)).hp }
  map {X Y} f :=
    { hom := fac.Z.map (CategoryTheory.Arrow.homMk f (𝟙 (⊤_ M)) (terminal.hom_ext _ _)) }
  map_id X := by
    ext
    have h : CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (terminal.from X))
        (g := CategoryTheory.Arrow.mk (terminal.from X)) (𝟙 X) (𝟙 (⊤_ M)) (terminal.hom_ext _ _) =
        𝟙 (CategoryTheory.Arrow.mk (terminal.from X)) := by
      ext <;> rfl
    rw [h, fac.Z.map_id]
    rfl
  map_comp {X Y Z} f g := by
    ext
    have h : CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (terminal.from X))
        (g := CategoryTheory.Arrow.mk (terminal.from Z))
        (f ≫ g) (𝟙 (⊤_ M)) (terminal.hom_ext _ _) =
        CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (terminal.from X))
          (g := CategoryTheory.Arrow.mk (terminal.from Y)) f (𝟙 (⊤_ M)) (terminal.hom_ext _ _) ≫
        CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (terminal.from Y))
          (g := CategoryTheory.Arrow.mk (terminal.from Z)) g (𝟙 (⊤_ M)) (terminal.hom_ext _ _) := by
      ext <;> simp
    rw [h, fac.Z.map_comp]
    rfl

/-- Natural trivial cofibration `X ⟶ (fibrantReplacementFunctor fac).obj X` from each object to
its functorial fibrant replacement. -/
noncomputable def fibrantReplacementNatTrans
    (fac : FunctorialFactorizationData (trivialCofibrations M) (fibrations M)) :
    𝟭 M ⟶ fibrantReplacementFunctor fac ⋙ FibrantObject.ι where
  app X := (fac.factorizationData (terminal.from X)).i
  naturality {X Y} f := by
    have h := fac.i.naturality
      (CategoryTheory.Arrow.homMk
        (f := CategoryTheory.Arrow.mk (terminal.from X))
        (g := CategoryTheory.Arrow.mk (terminal.from Y))
        f (𝟙 (⊤_ M)) (terminal.hom_ext _ _))
    dsimp [fibrantReplacementFunctor] at *
    exact h

/-- Every component of `fibrantReplacementNatTrans fac` is a weak equivalence. -/
theorem weakEquivalence_fibrantReplacementNatTrans_app
    (fac : FunctorialFactorizationData (trivialCofibrations M) (fibrations M)) (X : M) :
    WeakEquivalence ((fibrantReplacementNatTrans fac).app X) := by
  have hi := (fac.factorizationData (terminal.from X)).hi
  rw [mem_trivialCofibrations_iff] at hi
  exact hi.2

/-- Functorial cofibrant replacement functor `M ⥤ CofibrantObject M` induced by a functorial
factorization of morphisms into cofibrations followed by trivial fibrations. -/
noncomputable def cofibrantReplacementFunctor
    (fac : FunctorialFactorizationData (cofibrations M) (trivialFibrations M)) :
    M ⥤ CofibrantObject M where
  obj X :=
    { obj := (fac.factorizationData (initial.to X)).Z
      property := by
        change IsCofibrant (fac.factorizationData (initial.to X)).Z
        rw [isCofibrant_iff_of_isInitial (fac.factorizationData (initial.to X)).i initialIsInitial]
        exact (cofibration_iff _).mpr (fac.factorizationData (initial.to X)).hi }
  map {X Y} f :=
    { hom := fac.Z.map (CategoryTheory.Arrow.homMk (𝟙 (⊥_ M)) f (initial.hom_ext _ _)) }
  map_id X := by
    ext
    have h : CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (initial.to X))
        (g := CategoryTheory.Arrow.mk (initial.to X)) (𝟙 (⊥_ M)) (𝟙 X) (initial.hom_ext _ _) =
        𝟙 (CategoryTheory.Arrow.mk (initial.to X)) := by
      ext <;> rfl
    rw [h, fac.Z.map_id]
    rfl
  map_comp {X Y Z} f g := by
    ext
    have h : CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (initial.to X))
        (g := CategoryTheory.Arrow.mk (initial.to Z))
        (𝟙 (⊥_ M)) (f ≫ g) (initial.hom_ext _ _) =
        CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (initial.to X))
          (g := CategoryTheory.Arrow.mk (initial.to Y)) (𝟙 (⊥_ M)) f (initial.hom_ext _ _) ≫
        CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (initial.to Y))
          (g := CategoryTheory.Arrow.mk (initial.to Z)) (𝟙 (⊥_ M)) g (initial.hom_ext _ _) := by
      ext <;> simp
    rw [h, fac.Z.map_comp]
    rfl

/-- Natural trivial fibration `(cofibrantReplacementFunctor fac).obj X ⟶ X` from the functorial
cofibrant replacement to each object. -/
noncomputable def cofibrantReplacementNatTrans
    (fac : FunctorialFactorizationData (cofibrations M) (trivialFibrations M)) :
    cofibrantReplacementFunctor fac ⋙ CofibrantObject.ι ⟶ 𝟭 M where
  app X := (fac.factorizationData (initial.to X)).p
  naturality {X Y} f :=
    fac.p.naturality
      (CategoryTheory.Arrow.homMk
        (f := CategoryTheory.Arrow.mk (initial.to X))
        (g := CategoryTheory.Arrow.mk (initial.to Y))
        (𝟙 (⊥_ M)) f (initial.hom_ext _ _))

/-- Every component of `cofibrantReplacementNatTrans fac` is a weak equivalence. -/
theorem weakEquivalence_cofibrantReplacementNatTrans_app
    (fac : FunctorialFactorizationData (cofibrations M) (trivialFibrations M)) (X : M) :
    WeakEquivalence ((cofibrantReplacementNatTrans fac).app X) := by
  have hp := (fac.factorizationData (initial.to X)).hp
  rw [mem_trivialFibrations_iff] at hp
  exact hp.2

end ReplacementFunctors

section QuillenTopFibrant

/-- Every topological space `X : TopCat.{u}` is fibrant in Quillen's Serre fibration structure:
the terminal morphism `terminal.from X` belongs to `TauCeti.TopCat.serreFibrations`. -/
theorem serreFibrations_terminal_from (X : TopCat.{u}) :
    TauCeti.TopCat.serreFibrations (terminal.from X) := by
  rw [TauCeti.TopCat.mem_serreFibrations_iff_hasLiftingProperty]
  intro n
  refine ⟨fun {f g} sq ↦ ?_⟩
  refine ⟨⟨{
    l := TopCat.ofHom
      ⟨fun p ↦ f p.1, f.hom.continuous.comp continuous_fst⟩
    fac_left := by
      ext x
      rfl
    fac_right := terminal.hom_ext _ _ }⟩⟩

end QuillenTopFibrant

/-! ### 2. Homotopy Categories of Cofibrant and Fibrant Objects -/

section HomotopyCategoryEquivalences

variable (M : Type u) [Category.{v} M] [ModelCategory M]

/-- Canonical localization functor `Ho(M_c) ⥤ Ho(M)` induced by the inclusion
`CofibrantObject.ι : CofibrantObject M ⥤ M`. -/
noncomputable def cofibrantToHoFunctor :
    (weakEquivalences (CofibrantObject M)).Localization ⥤ (weakEquivalences M).Localization :=
  (CofibrantObject.localizerMorphism M).localizedFunctor
    (weakEquivalences (CofibrantObject M)).Q (weakEquivalences M).Q

/-- The inclusion of cofibrant objects induces an equivalence of homotopy categories
`Ho(M_c) ≌ Ho(M)`. -/
noncomputable def cofibrantHoEquiv :
    (weakEquivalences (CofibrantObject M)).Localization ≌ (weakEquivalences M).Localization :=
  have : (cofibrantToHoFunctor M).IsEquivalence :=
    LocalizerMorphism.localizedFunctor_isEquivalence
      (CofibrantObject.localizerMorphism M)
      (weakEquivalences (CofibrantObject M)).Q (weakEquivalences M).Q
  (cofibrantToHoFunctor M).asEquivalence

/-- Canonical localization functor `Ho(M_f) ⥤ Ho(M)` induced by the inclusion
`FibrantObject.ι : FibrantObject M ⥤ M`. -/
noncomputable def fibrantToHoFunctor :
    (weakEquivalences (FibrantObject M)).Localization ⥤ (weakEquivalences M).Localization :=
  (FibrantObject.localizerMorphism M).localizedFunctor
    (weakEquivalences (FibrantObject M)).Q (weakEquivalences M).Q

/-- The inclusion of fibrant objects induces an equivalence of homotopy categories
`Ho(M_f) ≌ Ho(M)`. -/
noncomputable def fibrantHoEquiv :
    (weakEquivalences (FibrantObject M)).Localization ≌ (weakEquivalences M).Localization :=
  have : (fibrantToHoFunctor M).IsEquivalence :=
    LocalizerMorphism.localizedFunctor_isEquivalence
      (FibrantObject.localizerMorphism M)
      (weakEquivalences (FibrantObject M)).Q (weakEquivalences M).Q
  (fibrantToHoFunctor M).asEquivalence

end HomotopyCategoryEquivalences

/-! ### 3. Homotopy Colimits as Total Left Derived Functors -/

section HomotopyColimits

variable {K : Type u₁} [Category.{v₁} K]
variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- When `K ⥤ C` is equipped with a model category structure whose weak equivalences and
fibrations are objectwise, the constant diagram functor `Functor.const K : C ⥤ (K ⥤ C)` is right
Quillen. -/
theorem isRightQuillen_const_of_objectwise
    [ModelCategory (K ⥤ C)]
    (hW : weakEquivalences (K ⥤ C) = (weakEquivalences C).functorCategory K)
    (hF : fibrations (K ⥤ C) = (fibrations C).functorCategory K) :
    (Functor.const K : C ⥤ (K ⥤ C)).IsRightQuillen where
  map_fibration {X Y} f hf := by
    rw [fibration_iff, hF]
    intro k
    exact (fibration_iff f).mp hf
  map_weakEquivalence_of_fibration {X Y} f hf hw := by
    rw [weakEquivalence_iff, hW]
    intro k
    exact (weakEquivalence_iff f).mp hw

/-- When `K ⥤ C` carries a projective model structure (objectwise weak equivalences and
fibrations), `Limits.colim : (K ⥤ C) ⥤ C` is left Quillen. -/
theorem isLeftQuillen_colim_of_objectwise
    [HasColimitsOfShape K C]
    [ModelCategory (K ⥤ C)]
    (hW : weakEquivalences (K ⥤ C) = (weakEquivalences C).functorCategory K)
    (hF : fibrations (K ⥤ C) = (fibrations C).functorCategory K) :
    (Limits.colim : (K ⥤ C) ⥤ C).IsLeftQuillen := by
  have : (Functor.const K : C ⥤ (K ⥤ C)).IsRightQuillen :=
    isRightQuillen_const_of_objectwise hW hF
  have : (Limits.colimConstAdj (J := K) (C := C)).IsQuillen :=
    (Adjunction.isQuillen_iff_isRightQuillen (Limits.colimConstAdj (J := K) (C := C))).mpr
      inferInstance
  exact (Limits.colimConstAdj (J := K) (C := C)).isLeftQuillen

/-- The homotopy colimit functor `hocolim := 𝕃^tot colim : Ho(C^K) ⥤ Ho(C)` defined as the total
left derived functor of `Limits.colim` with respect to a projective model structure on `K ⥤ C`. -/
noncomputable def hocolimFunctor
    [HasColimitsOfShape K C]
    [ModelCategory (K ⥤ C)]
    (hW : weakEquivalences (K ⥤ C) = (weakEquivalences C).functorCategory K)
    (hF : fibrations (K ⥤ C) = (fibrations C).functorCategory K)
    {H₁ : Type*} [Category H₁] {H₂ : Type*} [Category H₂]
    (L₁ : (K ⥤ C) ⥤ H₁) [L₁.IsLocalization (weakEquivalences (K ⥤ C))]
    (L₂ : C ⥤ H₂) [L₂.IsLocalization (weakEquivalences C)] :
    H₁ ⥤ H₂ :=
  have : (Functor.const K : C ⥤ (K ⥤ C)).IsRightQuillen :=
    isRightQuillen_const_of_objectwise hW hF
  have : (Limits.colimConstAdj (J := K) (C := C)).IsQuillen :=
    (Adjunction.isQuillen_iff_isRightQuillen (Limits.colimConstAdj (J := K) (C := C))).mpr
      inferInstance
  (Limits.colimConstAdj (J := K) (C := C)).totalLeftDerived L₁ L₂

/-- For a projectively cofibrant diagram `LX : K ⥤ C` with an objectwise weak equivalence
`w : LX ⟶ X`, `hocolim X` is canonically isomorphic in `Ho(C)` to the localized colimit of `LX`. -/
noncomputable def hocolimFunctor_obj_iso_of_isCofibrant
    [HasColimitsOfShape K C]
    [ModelCategory (K ⥤ C)]
    (hW : weakEquivalences (K ⥤ C) = (weakEquivalences C).functorCategory K)
    (hF : fibrations (K ⥤ C) = (fibrations C).functorCategory K)
    {H₁ : Type*} [Category H₁] {H₂ : Type*} [Category H₂]
    (L₁ : (K ⥤ C) ⥤ H₁) [L₁.IsLocalization (weakEquivalences (K ⥤ C))]
    (L₂ : C ⥤ H₂) [L₂.IsLocalization (weakEquivalences C)]
    {LX X : K ⥤ C} [IsCofibrant LX] (w : LX ⟶ X) [WeakEquivalence w] :
    (hocolimFunctor hW hF L₁ L₂).obj (L₁.obj X) ≅ L₂.obj (Limits.colimit LX) := by
  have : (Functor.const K : C ⥤ (K ⥤ C)).IsRightQuillen :=
    isRightQuillen_const_of_objectwise hW hF
  have : (Limits.colimConstAdj (J := K) (C := C)).IsQuillen :=
    (Adjunction.isQuillen_iff_isRightQuillen (Limits.colimConstAdj (J := K) (C := C))).mpr
      inferInstance
  have : IsIso (L₁.map w) :=
    Localization.inverts L₁ (weakEquivalences (K ⥤ C)) w (mem_weakEquivalences w)
  have hIso :
      IsIso (((Limits.colimConstAdj (J := K) (C := C)).totalLeftDerivedCounit L₁ L₂).app LX) :=
    Adjunction.instIsIsoTotalLeftDerivedCounitApp (Limits.colimConstAdj (J := K) (C := C))
      L₁ L₂ LX
  exact (hocolimFunctor hW hF L₁ L₂).mapIso (asIso (L₁.map w)).symm ≪≫
    @asIso _ _ _ _ (((Limits.colimConstAdj (J := K) (C := C)).totalLeftDerivedCounit L₁ L₂).app LX)
      hIso

end HomotopyColimits

section SequentialCofibrant

variable {C : Type u} [Category.{v} C] [ModelCategory C]

private noncomputable def natLiftStep {CX E F : ℕ ⥤ C} (top : CX ⟶ F) (p : E ⟶ F)
    [IsCofibrant (CX.obj 0)]
    (hstep : ∀ n : ℕ, Cofibration (CX.map (homOfLE (Nat.le_succ n))))
    (hpW : ∀ n : ℕ, WeakEquivalence (p.app n))
    (hpF : ∀ n : ℕ, Fibration (p.app n)) :
    ∀ n : ℕ, { l : CX.obj n ⟶ E.obj n // l ≫ p.app n = top.app n }
  | 0 =>
    have : WeakEquivalence (p.app 0) := hpW 0
    have : Fibration (p.app 0) := hpF 0
    have sq : CommSq (initial.to (E.obj 0)) (initial.to (CX.obj 0)) (p.app 0) (top.app 0) :=
      ⟨initial.hom_ext _ _⟩
    ⟨sq.lift, sq.fac_right⟩
  | n + 1 =>
    let prev := natLiftStep top p hstep hpW hpF n
    let i := CX.map (homOfLE (Nat.le_succ n))
    have : Cofibration i := hstep n
    have : WeakEquivalence (p.app (n + 1)) := hpW (n + 1)
    have : Fibration (p.app (n + 1)) := hpF (n + 1)
    have sq : CommSq (prev.1 ≫ E.map (homOfLE (Nat.le_succ n))) i
        (p.app (n + 1)) (top.app (n + 1)) :=
      ⟨by rw [Category.assoc, p.naturality, ← Category.assoc, prev.2, top.naturality]⟩
    ⟨sq.lift, sq.fac_right⟩

private lemma natLiftStep_succ {CX E F : ℕ ⥤ C} (top : CX ⟶ F) (p : E ⟶ F)
    [IsCofibrant (CX.obj 0)]
    (hstep : ∀ n : ℕ, Cofibration (CX.map (homOfLE (Nat.le_succ n))))
    (hpW : ∀ n : ℕ, WeakEquivalence (p.app n))
    (hpF : ∀ n : ℕ, Fibration (p.app n)) (n : ℕ) :
    CX.map (homOfLE (Nat.le_succ n)) ≫ (natLiftStep top p hstep hpW hpF (n + 1)).1 =
      (natLiftStep top p hstep hpW hpF n).1 ≫ E.map (homOfLE (Nat.le_succ n)) := by
  dsimp [natLiftStep]
  exact CommSq.fac_left _

private lemma natLiftStep_naturality {CX E F : ℕ ⥤ C} (top : CX ⟶ F) (p : E ⟶ F)
    [IsCofibrant (CX.obj 0)]
    (hstep : ∀ n : ℕ, Cofibration (CX.map (homOfLE (Nat.le_succ n))))
    (hpW : ∀ n : ℕ, WeakEquivalence (p.app n))
    (hpF : ∀ n : ℕ, Fibration (p.app n)) {m n : ℕ} (h : m ≤ n) :
    CX.map (homOfLE h) ≫ (natLiftStep top p hstep hpW hpF n).1 =
      (natLiftStep top p hstep hpW hpF m).1 ≫ E.map (homOfLE h) := by
  induction h with
  | refl =>
    have hid : homOfLE (le_refl m) = 𝟙 m := rfl
    rw [hid, CX.map_id, E.map_id, Category.id_comp, Category.comp_id]
  | @step k hk ih =>
    have hcomp : homOfLE (Nat.le_succ_of_le hk) = homOfLE hk ≫ homOfLE (Nat.le_succ k) := rfl
    rw [hcomp, CX.map_comp, E.map_comp, Category.assoc,
      natLiftStep_succ top p hstep hpW hpF k, ← Category.assoc, ih, Category.assoc]

/-- A sequential diagram `CX : ℕ ⥤ C` whose initial object `CX.obj 0` is cofibrant and whose
step maps `CX.obj n ⟶ CX.obj (n + 1)` are cofibrations has the left lifting property against
every objectwise trivial fibration in `ℕ ⥤ C`. -/
theorem hasLiftingProperty_initial_to_of_nat_cofibration_steps
    {CX E F : ℕ ⥤ C} (p : E ⟶ F)
    [IsCofibrant (CX.obj 0)]
    (hstep : ∀ n : ℕ, Cofibration (CX.map (homOfLE (Nat.le_succ n))))
    (hpW : ∀ n : ℕ, WeakEquivalence (p.app n))
    (hpF : ∀ n : ℕ, Fibration (p.app n)) :
    HasLiftingProperty (initial.to CX) p where
  sq_hasLift {top bot} sq := by
    refine ⟨⟨{
      l :=
        { app := fun n ↦ (natLiftStep bot p hstep hpW hpF n).1
          naturality := fun {m n} f ↦ natLiftStep_naturality bot p hstep hpW hpF (leOfHom f) }
      fac_left := initial.hom_ext _ _
      fac_right := by
        ext n
        exact (natLiftStep bot p hstep hpW hpF n).2 }⟩⟩

/-- In any projective model structure on `ℕ ⥤ C` (objectwise weak equivalences and fibrations),
a sequential diagram `CX : ℕ ⥤ C` with cofibrant `CX.obj 0` and cofibration step maps
`CX.obj n ⟶ CX.obj (n + 1)` is projectively cofibrant. -/
theorem isCofibrant_of_nat_cofibration_steps
    [ModelCategory (ℕ ⥤ C)]
    (hW : weakEquivalences (ℕ ⥤ C) = (weakEquivalences C).functorCategory ℕ)
    (hF : fibrations (ℕ ⥤ C) = (fibrations C).functorCategory ℕ)
    (CX : ℕ ⥤ C) [IsCofibrant (CX.obj 0)]
    (hstep : ∀ n : ℕ, Cofibration (CX.map (homOfLE (Nat.le_succ n)))) :
    IsCofibrant CX := by
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro E F p hp
  rw [mem_trivialFibrations_iff] at hp
  have hpF : ∀ n : ℕ, Fibration (p.app n) := fun n ↦ by
    have h1 : fibrations (ℕ ⥤ C) p := (fibration_iff p).mp hp.1
    rw [hF] at h1
    exact (fibration_iff (p.app n)).mpr (h1 n)
  have hpW : ∀ n : ℕ, WeakEquivalence (p.app n) := fun n ↦ by
    have h2 : weakEquivalences (ℕ ⥤ C) p := (weakEquivalence_iff p).mp hp.2
    rw [hW] at h2
    exact (weakEquivalence_iff (p.app n)).mpr (h2 n)
  exact hasLiftingProperty_initial_to_of_nat_cofibration_steps p hstep hpW hpF

/-- For a sequential diagram `X : ℕ ⥤ C` and a sequential cofibrant replacement `CX ⟶ X` with
cofibrant `CX.obj 0`, cofibration steps `CX.obj n ⟶ CX.obj (n + 1)`, and levelwise weak
equivalences `CX.obj n ⟶ X.obj n`, `hocolim X` is isomorphic in `Ho(C)` to `L₂.obj (colimit CX)`. -/
noncomputable def hocolimFunctor_nat_obj_iso_colimit
    [HasColimitsOfShape ℕ C]
    [ModelCategory (ℕ ⥤ C)]
    (hW : weakEquivalences (ℕ ⥤ C) = (weakEquivalences C).functorCategory ℕ)
    (hF : fibrations (ℕ ⥤ C) = (fibrations C).functorCategory ℕ)
    {H₁ : Type*} [Category H₁] {H₂ : Type*} [Category H₂]
    (L₁ : (ℕ ⥤ C) ⥤ H₁) [L₁.IsLocalization (weakEquivalences (ℕ ⥤ C))]
    (L₂ : C ⥤ H₂) [L₂.IsLocalization (weakEquivalences C)]
    {CX X : ℕ ⥤ C} [IsCofibrant (CX.obj 0)]
    (hstep : ∀ n : ℕ, Cofibration (CX.map (homOfLE (Nat.le_succ n))))
    (w : CX ⟶ X) (hw : ∀ n : ℕ, WeakEquivalence (w.app n)) :
    (hocolimFunctor hW hF L₁ L₂).obj (L₁.obj X) ≅ L₂.obj (Limits.colimit CX) := by
  have : IsCofibrant CX := isCofibrant_of_nat_cofibration_steps hW hF CX hstep
  have : WeakEquivalence w := by
    rw [weakEquivalence_iff, hW]
    intro n
    exact (weakEquivalence_iff (w.app n)).mp (hw n)
  exact hocolimFunctor_obj_iso_of_isCofibrant hW hF L₁ L₂ w

end SequentialCofibrant

end Papers.arxiv_2508_19037
