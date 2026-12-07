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

public import Papers.arxiv_2504_19389.FamConstructions
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Monad.Basic

/-!
# Functoriality and Strict Monad Structures on Finite Family Categories

Formalization of Section 3.2 (lines 1442–1459) and Appendix C (line 2534) of Lynch and Lohmayer
(2025, `arXiv:2504.19389v2`): functoriality of the `Fam` constructions on `Cat`, the
pseudomonad associator and unitors on `Fam`, and strict `CategoryTheory.Monad` structures on
`FinFamFunEq`, `FinFamEq`, and `FinFamFunEqOp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite

universe w v u v₁ u₁ v₂ u₂

/-! ### Section 4: Functoriality on `Cat` -/

section Functoriality

variable {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
  {E : Type u₂} [Category.{v₂} E]

/-- Action of `F : C ⥤ D` on `Fam.{w}`. -/
@[expose, simps] def famMap (F : C ⥤ D) : Fam.{w} C ⥤ Fam.{w} D where
  obj X := ⟨X.I, F.obj ∘ X.obj⟩; map α := ⟨α.f, fun i ↦ F.map (α.φ i)⟩

/-- Action of natural transformation `α : F ⟶ G` on `Fam.{w}`. -/
@[expose, simps] def famMapNatTrans {F G : C ⥤ D} (α : F ⟶ G) : famMap.{w} F ⟶ famMap.{w} G where
  app X := ⟨id, fun i ↦ α.app (X.obj i)⟩
  naturality _ _ f := by
    dsimp [famMap]
    exact FormalCoproduct.hom_ext rfl (fun i ↦ by
      dsimp; rw [Category.comp_id]; exact α.naturality (f.φ i))

/-- Action of `F : C ⥤ D` on `FinFam.{w}`. -/
@[expose, simps] def finFamMap (F : C ⥤ D) : FinFam.{w} C ⥤ FinFam.{w} D where
  obj X := ⟨(famMap.{w} F).obj X.obj, X.property⟩
  map α := ObjectProperty.homMk ((famMap.{w} F).map α.hom)

/-- Action of `F : C ⥤ D` on `FinFamIso.{w}`. -/
@[expose, simps] def finFamIsoMap (F : C ⥤ D) : FinFamIso.{w} C ⥤ FinFamIso.{w} D where
  obj X := ⟨(finFamMap.{w} F).obj X.obj⟩; map α := ⟨(finFamMap.{w} F).map α.hom, α.property⟩

/-- Action of `F : C ⥤ D` on `FinFamOrdFun.{w}`. -/
@[expose, simps] def finFamOrdFunMap (F : C ⥤ D) : FinFamOrdFun.{w} C ⥤ FinFamOrdFun.{w} D where
  obj X := ⟨X.I, X.linearOrder, X.finite, F.obj ∘ X.obj⟩
  map α := ⟨α.f, fun i ↦ F.map (α.φ i)⟩

/-- Action of `F : C ⥤ D` on `FinFamOrdIso.{w}`. -/
@[expose, simps] def finFamOrdIsoMap (F : C ⥤ D) : FinFamOrdIso.{w} C ⥤ FinFamOrdIso.{w} D where
  obj X := ⟨(finFamOrdFunMap.{w} F).obj X.obj⟩
  map α := ⟨(finFamOrdFunMap.{w} F).map α.hom, α.property⟩

/-- Action of `F : C ⥤ D` on `FinFamFunEq`. -/
@[expose, simps] def finFamFunEqMap (F : C ⥤ D) : FinFamFunEq C ⥤ FinFamFunEq D where
  obj X := ⟨X.len, F.obj ∘ X.obj⟩; map α := ⟨α.f, fun i ↦ F.map (α.φ i)⟩

/-- Action of `F : C ⥤ D` on `FinFamEq`. -/
@[expose, simps] def finFamEqMap (F : C ⥤ D) : FinFamEq C ⥤ FinFamEq D where
  obj X := ⟨(finFamFunEqMap F).obj X.obj⟩
  map α := ⟨(finFamFunEqMap F).map α.hom, α.property⟩

/-- Extensionality for strict equality of functors into `FinFamFunEq C`. -/
lemma finFamFunEq_functor_ext {A : Type*} [Category A] {C : Type u} [Category.{v} C]
    {F G : A ⥤ FinFamFunEq C} (hobj : ∀ X, F.obj X = G.obj X)
    (hf : ∀ {X Y : A} (α : X ⟶ Y) (p : Fin (F.obj X).len),
      ((F.map α).f p : ℕ) = ((G.map α).f (Fin.cast (congrArg FinFamFunEq.len (hobj X)) p) : ℕ))
    (hφ : ∀ {X Y : A} (α : X ⟶ Y) (p : Fin (F.obj X).len),
      (F.map α).φ p ≍ (G.map α).φ (Fin.cast (congrArg FinFamFunEq.len (hobj X)) p)) :
    F = G :=
  CategoryTheory.Functor.ext hobj fun {X Y} α ↦ FinFamFunEq.hom_hext
    (funext fun p ↦ Fin.ext (by
      simp only [FinFamFunEq.comp_f, Function.comp_apply, FinFamFunEq.eqToHom_f, Fin.val_cast]
      exact hf α p))
    (fun p ↦ by
      rw [FinFamFunEq.comp_φ, FinFamFunEq.comp_φ, FinFamFunEq.eqToHom_φ, FinFamFunEq.eqToHom_φ]
      have hcast : (G.map α).φ (Fin.cast (congrArg FinFamFunEq.len (hobj X)) p) ≍
          (G.map α).φ ((eqToHom (hobj X)).f p) := by
        rw [FinFamFunEq.eqToHom_f]
      exact ((hφ α p).trans hcast).trans
        ((comp_eqToHom_heq _ _).symm.trans (eqToHom_comp_heq _ _).symm))

/-- Strict naturality of `finFamOrdFunToFinFamFunEq` with respect to any functor `F : C ⥤ D`. -/
theorem finFamOrdFunToFinFamFunEq_natural (F : C ⥤ D) :
    finFamOrdFunMap.{w} F ⋙ finFamOrdFunToFinFamFunEq.{w} D =
      finFamOrdFunToFinFamFunEq.{w} C ⋙ finFamFunEqMap F := by
  have hobj : ∀ X : FinFamOrdFun.{w} C,
      (finFamOrdFunMap.{w} F ⋙ finFamOrdFunToFinFamFunEq.{w} D).obj X =
        (finFamOrdFunToFinFamFunEq.{w} C ⋙ finFamFunEqMap F).obj X :=
    fun X ↦ FinFamFunEq.ext' rfl fun _ ↦ rfl
  refine finFamFunEq_functor_ext hobj
    (fun {X Y} α j ↦ ?_)
    (fun {X Y} α j ↦ ?_)
  · have hL := congrArg Fin.val (finFamOrdFunToFinFamFunEq_map_f D
      ((finFamOrdFunMap.{w} F).map α) j)
    let k := Fin.cast (congrArg FinFamFunEq.len (hobj X)) j
    have hR : (((finFamFunEqMap F).map ((finFamOrdFunToFinFamFunEq.{w} C).map α)).f k : ℕ) =
        (((canonicalOrderIsoFin Y.I).symm (α.f (canonicalOrderIsoFin X.I k))) : ℕ) :=
      congrArg Fin.val (finFamOrdFunToFinFamFunEq_map_f C α k)
    have hjk : (j : Fin (Nat.card X.I)) = k := Fin.ext (Fin.val_cast _ j).symm
    have hstep : (((canonicalOrderIsoFin Y.I).symm (α.f (canonicalOrderIsoFin X.I j))) : ℕ) =
        (((canonicalOrderIsoFin Y.I).symm (α.f (canonicalOrderIsoFin X.I k))) : ℕ) := by
      rw [hjk]
    exact hL.trans (hstep.trans hR.symm)
  · have hL := finFamOrdFunToFinFamFunEq_map_φ D ((finFamOrdFunMap.{w} F).map α) j
    let k := Fin.cast (congrArg FinFamFunEq.len (hobj X)) j
    have hR : ((finFamFunEqMap F).map ((finFamOrdFunToFinFamFunEq.{w} C).map α)).φ k =
        F.map (α.φ (canonicalOrderIsoFin X.I k) ≫ eqToHom (congrArg Y.obj
          ((canonicalOrderIsoFin Y.I).apply_symm_apply
            (α.f (canonicalOrderIsoFin X.I k))).symm)) :=
      congrArg F.map (finFamOrdFunToFinFamFunEq_map_φ C α k)
    have hmap : ∀ {x y z : C} (f : x ⟶ y) (h : y = z), F.map (f ≫ eqToHom h) ≍ F.map f := by
      rintro x y _ f rfl; simp
    have hL' : ((finFamOrdFunToFinFamFunEq.{w} D).map ((finFamOrdFunMap.{w} F).map α)).φ j ≍
        F.map (α.φ (canonicalOrderIsoFin X.I j)) := by
      refine (heq_of_eq hL).trans ?_
      change F.map (α.φ (canonicalOrderIsoFin X.I j)) ≫ eqToHom _ ≍
        F.map (α.φ (canonicalOrderIsoFin X.I j))
      exact comp_eqToHom_heq _ _
    have hR' : ((finFamFunEqMap F).map ((finFamOrdFunToFinFamFunEq.{w} C).map α)).φ k ≍
        F.map (α.φ (canonicalOrderIsoFin X.I k)) :=
      (heq_of_eq hR).trans (hmap _ _)
    have hmid : F.map (α.φ (canonicalOrderIsoFin X.I j)) ≍
        F.map (α.φ (canonicalOrderIsoFin X.I k)) := by
      have hjk : (j : Fin (Nat.card X.I)) = k := Fin.ext (Fin.val_cast _ j).symm
      rw [hjk]
    exact (hL'.trans hmid).trans hR'.symm

/-- Strict identity preservation for `famMap`. -/
lemma famMap_id : famMap.{w} (𝟭 C) = 𝟭 (Fam.{w} C) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- Strict composition preservation for `famMap`. -/
lemma famMap_comp (F : C ⥤ D) (G : D ⥤ E) :
    famMap.{w} (F ⋙ G) = famMap.{w} F ⋙ famMap.{w} G :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- Strict identity preservation for `finFamOrdFunMap`. -/
lemma finFamOrdFunMap_id : finFamOrdFunMap.{w} (𝟭 C) = 𝟭 (FinFamOrdFun.{w} C) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- Strict composition preservation for `finFamOrdFunMap`. -/
lemma finFamOrdFunMap_comp (F : C ⥤ D) (G : D ⥤ E) :
    finFamOrdFunMap.{w} (F ⋙ G) = finFamOrdFunMap.{w} F ⋙ finFamOrdFunMap.{w} G :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- Strict identity preservation for `finFamFunEqMap`. -/
lemma finFamFunEqMap_id : finFamFunEqMap (𝟭 C) = 𝟭 (FinFamFunEq C) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- Strict composition preservation for `finFamFunEqMap`. -/
lemma finFamFunEqMap_comp (F : C ⥤ D) (G : D ⥤ E) :
    finFamFunEqMap (F ⋙ G) = finFamFunEqMap F ⋙ finFamFunEqMap G :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

end Functoriality

section CatFunctors

/-- `Fam.{w}` as a functor `Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u}`. -/
@[expose] def famFunctor : Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u} where
  obj C := Cat.of (Fam.{w} C); map F := (famMap.{w} F.toFunctor).toCatHom
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)

/-- `FinFam.{w}` as a functor `Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u}`. -/
@[expose] def finFamFunctor : Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u} where
  obj C := Cat.of (FinFam.{w} C); map F := (finFamMap.{w} F.toFunctor).toCatHom
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)

/-- `FinFamIso.{w}` as a functor `Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u}`. -/
@[expose] def finFamIsoFunctor : Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u} where
  obj C := Cat.of (FinFamIso.{w} C); map F := (finFamIsoMap.{w} F.toFunctor).toCatHom
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)

/-- `FinFamOrdIso.{w}` as a functor `Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u}`. -/
@[expose] def finFamOrdIsoFunctor : Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u} where
  obj C := Cat.of (FinFamOrdIso.{w} C); map F := (finFamOrdIsoMap.{w} F.toFunctor).toCatHom
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)

/-- `FinFamOrdFun.{w}` as a functor `Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u}`. -/
@[expose] def finFamOrdFunFunctor : Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u} where
  obj C := Cat.of (FinFamOrdFun.{w} C); map F := (finFamOrdFunMap.{w} F.toFunctor).toCatHom
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)

/-- `FinFamEq` as an endofunctor `Cat.{v, u} ⥤ Cat.{v, u}`. -/
@[expose] def finFamEqFunctor : Cat.{v, u} ⥤ Cat.{v, u} where
  obj C := Cat.of (FinFamEq C); map F := (finFamEqMap F.toFunctor).toCatHom
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)

/-- `FinFamFunEq` as an endofunctor `Cat.{v, u} ⥤ Cat.{v, u}`. -/
@[expose] def finFamFunEqFunctor : Cat.{v, u} ⥤ Cat.{v, u} where
  obj C := Cat.of (FinFamFunEq C); map F := (finFamFunEqMap F.toFunctor).toCatHom
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)

/-- `FamOp.{w}` as a functor `Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u}`. -/
@[expose] def famOpFunctor : Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u} where
  obj C := Cat.of (FamOp.{w} C); map F := (famMap.{w} F.toFunctor.op).op.toCatHom
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)

/-- `FinFamOp.{w}` as a functor `Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u}`. -/
@[expose] def finFamOpFunctor : Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u} where
  obj C := Cat.of (FinFamOp.{w} C); map F := (finFamMap.{w} F.toFunctor.op).op.toCatHom
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)

/-- `FinFamFunEqOp` as an endofunctor `Cat.{v, u} ⥤ Cat.{v, u}`. -/
@[expose] def finFamFunEqOpFunctor : Cat.{v, u} ⥤ Cat.{v, u} where
  obj C := Cat.of (FinFamFunEqOp C); map F := (finFamFunEqMap F.toFunctor.op).op.toCatHom
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)

/-- Natural transformation `FinFam_> ⟶ FinFam_=` on `Cat.{v, u + 1}`. -/
noncomputable def finFamOrdFunNatTrans :
    finFamOrdFunFunctor.{0, v, u + 1} ⟶ finFamFunEqFunctor.{v, u + 1} where
  app C := (finFamOrdFunToFinFamFunEq.{0} C).toCatHom
  naturality _ _ F := Cat.Hom.ext (finFamOrdFunToFinFamFunEq_natural F.toFunctor)

end CatFunctors

/-! ### Section 5: Pseudomonad Structure on `Fam` and Strict Monads on `Cat` -/

section FamPseudomonad

variable {C : Type u} [Category.{v} C]

/-- Heterogeneous extensionality for morphisms in `Fam.{w} C`. -/
lemma formalCoproduct_hom_hext {X Y : Fam.{w} C} {α β : X ⟶ Y}
    (h₁ : α.f = β.f) (h₂ : ∀ i : X.I, α.φ i ≍ β.φ i) : α = β :=
  FormalCoproduct.hom_ext h₁ (fun i ↦ by
    have := (conj_eqToHom_iff_heq' (β.φ i) (α.φ i) rfl (by rw [h₁])).mpr (h₂ i).symm
    simpa using this.symm)

/-- Flattening functor `Fam.{w} (Fam.{w} C) ⥤ Fam.{w} C` via dependent sums of index types. -/
@[expose, simps] def famJoin : Fam.{w} (Fam.{w} C) ⥤ Fam.{w} C where
  obj X := ⟨(i : X.I) × (X.obj i).I, fun p ↦ (X.obj p.1).obj p.2⟩
  map α := ⟨fun p ↦ ⟨α.f p.1, (α.φ p.1).f p.2⟩, fun p ↦ (α.φ p.1).φ p.2⟩

/-- Left unitor isomorphism for `famJoin` and `famSingle`. -/
def famJoinLeftUnitor : famSingle.{w} (Fam.{w} C) ⋙ famJoin ≅ 𝟭 (Fam.{w} C) :=
  NatIso.ofComponents
    (fun X ↦ FormalCoproduct.isoOfComponents
      { toFun := fun p ↦ p.2, invFun := fun i ↦ ⟨PUnit.unit, i⟩,
        left_inv := fun ⟨⟨⟩, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
      (fun _ ↦ Iso.refl _))
    (fun {X Y} f ↦ formalCoproduct_hom_hext rfl fun ⟨⟨⟩, i⟩ ↦ by
      change f.φ i ≫ 𝟙 _ ≍ 𝟙 _ ≫ f.φ i
      simp)

/-- Right unitor isomorphism for `famJoin` and `famMap famSingle`. -/
def famJoinRightUnitor : famMap.{w} (famSingle.{w} C) ⋙ famJoin ≅ 𝟭 (Fam.{w} C) :=
  NatIso.ofComponents
    (fun X ↦ FormalCoproduct.isoOfComponents (Equiv.sigmaPUnit _) (fun _ ↦ Iso.refl _))
    (fun {X Y} f ↦ formalCoproduct_hom_hext rfl fun ⟨i, ⟨⟩⟩ ↦ by
      change f.φ i ≫ 𝟙 _ ≍ 𝟙 _ ≫ f.φ i
      simp)

/-- Associator isomorphism `famMap famJoin ⋙ famJoin ≅ famJoin ⋙ famJoin` on `Fam`. -/
def famJoinAssociator : famMap.{w} (famJoin (C := C)) ⋙ famJoin ≅ famJoin ⋙ famJoin :=
  NatIso.ofComponents
    (fun T ↦ FormalCoproduct.isoOfComponents
      (Equiv.sigmaAssoc (fun i j ↦ ((T.obj i).obj j).I)).symm (fun _ ↦ Iso.refl _))
    (fun {X Y} f ↦ formalCoproduct_hom_hext rfl fun ⟨i, ⟨j, k⟩⟩ ↦ by
      change ((f.φ i).φ j).φ k ≫ 𝟙 _ ≍ 𝟙 _ ≫ ((f.φ i).φ j).φ k
      simp)

/-- Mac Lane pentagon coherence for `famJoinAssociator` on fourfold nested families. -/
theorem famJoinAssociator_pentagon (Q : Fam.{w} (Fam.{w} (Fam.{w} (Fam.{w} C)))) :
    famJoinAssociator.hom.app ((famMap (famMap (famJoin (C := C)))).obj Q) ≫
      famJoinAssociator.hom.app (famJoin.obj Q) =
    famJoin.map ((famMapNatTrans (famJoinAssociator (C := C).hom)).app Q) ≫
      famJoinAssociator.hom.app ((famMap (famJoin (C := Fam.{w} C))).obj Q) ≫
      famJoin.map (famJoinAssociator.hom.app Q) :=
  formalCoproduct_hom_hext rfl fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ ↦ by
    change 𝟙 _ ≫ 𝟙 _ ≍ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp]; rfl

/-- Concrete triply-nested `Fam.{w} C` family whose two iterated flattenings carry distinct
sigma-associativity index types `(i : I) × (j : J i) × K i j` and `(p : (i : I) × J i) × K p.1 p.2`,
related by `famTripleAssocIso` rather than definitional equality. -/
@[expose] def famTripleSample (I : Type w) (J : I → Type w) (K : (i : I) → J i → Type w)
    (obj : (i : I) → (j : J i) → K i j → C) : Fam.{w} (Fam.{w} (Fam.{w} C)) :=
  ⟨I, fun i ↦ ⟨J i, fun j ↦ ⟨K i j, fun k ↦ obj i j k⟩⟩⟩

/-- Canonical associator isomorphism between the two flattenings of `famTripleSample`. -/
def famTripleAssocIso (I : Type w) (J : I → Type w) (K : (i : I) → J i → Type w)
    (obj : (i : I) → (j : J i) → K i j → C) :
    famJoin.obj ((famMap (famJoin (C := C))).obj (famTripleSample I J K obj)) ≅
      famJoin.obj (famJoin.obj (famTripleSample I J K obj)) :=
  famJoinAssociator.app (famTripleSample I J K obj)

@[simp]
lemma famTripleAssocIso_hom_f (I : Type w) (J : I → Type w) (K : (i : I) → J i → Type w)
    (obj : (i : I) → (j : J i) → K i j → C) (i : I) (j : J i) (k : K i j) :
    (famTripleAssocIso I J K obj).hom.f ⟨i, ⟨j, k⟩⟩ = ⟨⟨i, j⟩, k⟩ := by exact rfl

end FamPseudomonad

section StrictMonads

/-- Reindexing sum identity for nested `Fin`-indexed families. -/
lemma finSigmaFinEquiv_sum_assoc {n : ℕ} (m : Fin n → ℕ) (k : (i : Fin n) → Fin (m i) → ℕ) :
    (∑ i : Fin n, ∑ j : Fin (m i), k i j) =
      ∑ r : Fin (∑ i : Fin n, m i),
        k (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm r).2 := by
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv finSigmaFinEquiv _ _ (fun p ↦ by rw [Equiv.symm_apply_apply])

/-- Lexicographic offset associativity for `finSigmaFinEquiv` on triples `(i, j, l)`. -/
lemma finSigmaFinEquiv_assoc_val {n : ℕ} {m : Fin n → ℕ}
    {k : (i : Fin n) → Fin (m i) → ℕ} (i : Fin n) (j : Fin (m i)) (l : Fin (k i j)) :
    (finSigmaFinEquiv (n := fun a ↦ ∑ b : Fin (m a), k a b) ⟨i, finSigmaFinEquiv ⟨j, l⟩⟩ : ℕ) =
    (finSigmaFinEquiv (n := fun r : Fin (∑ a, m a) ↦
      k (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm r).2)
      ⟨finSigmaFinEquiv ⟨i, j⟩, Fin.cast (by rw [Equiv.symm_apply_apply]) l⟩ : ℕ) := by
  let r : Fin (∑ a, m a) := finSigmaFinEquiv ⟨i, j⟩
  let S : ℕ := ∑ a : Fin i.1, m (Fin.castLE i.2.le a)
  let k' : Fin (∑ a, m a) → ℕ :=
    fun s ↦ k (finSigmaFinEquiv.symm s).1 (finSigmaFinEquiv.symm s).2
  have hr : r.1 = S + j.1 := finSigmaFinEquiv_apply ⟨i, j⟩
  have hprefix : ∑ s : Fin r.1, k' (Fin.castLE r.2.le s) =
      (∑ a : Fin i.1, ∑ b : Fin (m (Fin.castLE i.2.le a)), k (Fin.castLE i.2.le a) b) +
      ∑ b : Fin j.1, k i (Fin.castLE j.2.le b) := by
    let e := finSumFinEquiv.trans (finCongr hr.symm)
    rw [← Fintype.sum_equiv e (fun z ↦ k' (Fin.castLE r.2.le (e z)))
      (fun y ↦ k' (Fin.castLE r.2.le y)) (fun _ ↦ rfl), Fintype.sum_sum_type]
    congr 1
    · let eL := finSigmaFinEquiv (n := fun a : Fin i.1 ↦ m (Fin.castLE i.2.le a))
      rw [← Fintype.sum_equiv eL (fun p ↦ k' (Fin.castLE r.2.le (e (Sum.inl (eL p)))))
        (fun x ↦ k' (Fin.castLE r.2.le (e (Sum.inl x)))) (fun _ ↦ rfl), Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun b _ ↦ ?_))
      have hidx : Fin.castLE r.2.le (e (Sum.inl (eL ⟨a, b⟩))) =
          finSigmaFinEquiv ⟨Fin.castLE i.2.le a, b⟩ := by
        apply Fin.ext; change (eL ⟨a, b⟩ : ℕ) = _
        rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]; rfl
      rw [show k' (Fin.castLE r.2.le (e (Sum.inl (eL ⟨a, b⟩)))) =
        k (Fin.castLE i.2.le a) b by dsimp [k']; rw [hidx, Equiv.symm_apply_apply]]
    · refine Finset.sum_congr rfl (fun b _ ↦ ?_)
      have hidx : Fin.castLE r.2.le (e (Sum.inr b)) =
          finSigmaFinEquiv ⟨i, Fin.castLE j.2.le b⟩ := by
        apply Fin.ext; change S + b.1 = _; rw [finSigmaFinEquiv_apply]; rfl
      rw [show k' (Fin.castLE r.2.le (e (Sum.inr b))) = k i (Fin.castLE j.2.le b) by
        dsimp [k']; rw [hidx, Equiv.symm_apply_apply]]
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  change (∑ a : Fin i.1, ∑ b : Fin (m (Fin.castLE i.2.le a)), k (Fin.castLE i.2.le a) b) +
    ((∑ b : Fin j.1, k i (Fin.castLE j.2.le b)) + l.1) = _
  rw [← add_assoc, ← hprefix]; rfl

/-- Associativity formula for `finSigmaFinEquiv` along `finSigmaFinEquiv_sum_assoc`. -/
lemma finSigmaFinEquiv_assoc_cast {n : ℕ} {m : Fin n → ℕ}
    {k : (i : Fin n) → Fin (m i) → ℕ} (p : Fin (∑ i : Fin n, ∑ j : Fin (m i), k i j)) :
    Fin.cast (finSigmaFinEquiv_sum_assoc m k) p =
      finSigmaFinEquiv ⟨finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm p).1,
        (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).2).1⟩,
        Fin.cast (by rw [Equiv.symm_apply_apply])
          (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).2).2⟩ := by
  set q1 := finSigmaFinEquiv.symm p
  set q2 := finSigmaFinEquiv.symm q1.2
  have hp : p = finSigmaFinEquiv ⟨q1.1, finSigmaFinEquiv ⟨q2.1, q2.2⟩⟩ := by simp [q1, q2]
  exact Fin.ext (by change p.1 = _; rw [← finSigmaFinEquiv_assoc_val q1.1 q2.1 q2.2, ← hp])

/-- Second coordinate of `finSigmaFinEquiv.symm` for a `1`-indexed sum. -/
lemma finSigmaFinEquiv_one_snd {m : ℕ} (p : Fin (∑ _ : Fin 1, m)) :
    ((@finSigmaFinEquiv 1 (fun _ ↦ m)).symm p).2 = Fin.cast (Fin.sum_univ_one _) p :=
  Fin.ext (by
    simpa using (finSigmaFinEquiv_one (n := fun _ : Fin 1 ↦ m)
      ((@finSigmaFinEquiv 1 (fun _ ↦ m)).symm p)).symm)

/-- First coordinate of `finSigmaFinEquiv.symm` for a constant-`1` sum. -/
lemma finSigmaFinEquiv_const_one_fst {m : ℕ} (p : Fin (∑ _ : Fin m, 1)) :
    ((@finSigmaFinEquiv m (fun _ ↦ 1)).symm p).1 = Fin.cast (by simp) p := by
  apply Fin.ext
  have h := finSigmaFinEquiv_apply (n := fun _ : Fin m ↦ 1)
    ((@finSigmaFinEquiv m (fun _ ↦ 1)).symm p)
  have h0 : ((@finSigmaFinEquiv m (fun _ ↦ 1)).symm p).2 = 0 := Fin.ext (by omega)
  simpa [h0] using h.symm

/-- First coordinate of `finSigmaFinEquiv.symm` when every inner length equals `1`. -/
private lemma finSigmaFinEquiv_eq_one_fst {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, n i = 1)
    (p : Fin (∑ i, n i)) :
    ((@finSigmaFinEquiv m n).symm p).1 = Fin.cast (by simp [hn]) p := by
  have hn' : n = fun _ ↦ 1 := funext hn; subst hn'; exact finSigmaFinEquiv_const_one_fst p

private lemma finCast_heq {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : Fin n₁) :
    (Fin.cast h x : Fin n₂) ≍ x := by subst h; rfl

private lemma finSigmaFinEquiv_eq_one_snd {n : ℕ} (hn : n = 1) {m : Fin n → ℕ} (k : ℕ)
    (hk : ∀ i, m i = k) (p : Fin (∑ i, m i)) :
    (finSigmaFinEquiv.symm p).2 = Fin.cast (by subst hn; simp [hk]) p := by
  subst hn
  have hm : m = fun _ ↦ k := funext hk; subst hm
  exact finSigmaFinEquiv_one_snd p

private lemma finSigmaFinEquiv_eq_one_apply {n : ℕ} (hn : n = 1) {m : Fin n → ℕ}
    (i : Fin n) (j : Fin (m i)) : (finSigmaFinEquiv ⟨i, j⟩ : ℕ) = j := by
  subst hn; obtain rfl : i = 0 := Subsingleton.elim i 0
  exact finSigmaFinEquiv_one ⟨0, j⟩

private lemma finSigmaFinEquiv_eq_const_one_apply {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, m i = 1)
    (i : Fin n) (j : Fin (m i)) : (finSigmaFinEquiv ⟨i, j⟩ : ℕ) = i := by
  have hm' : m = fun _ ↦ 1 := funext hm; subst hm'
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp [finSigmaFinEquiv_apply]

/-- Strict multiplication functor `FinFamFunEq (FinFamFunEq C) ⥤ FinFamFunEq C`. -/
@[expose] def finFamFunEqJoin (C : Type u) [Category.{v} C] :
    FinFamFunEq (FinFamFunEq C) ⥤ FinFamFunEq C where
  obj X := ⟨∑ i : Fin X.len, (X.obj i).len,
    fun p ↦ (X.obj (finSigmaFinEquiv.symm p).1).obj (finSigmaFinEquiv.symm p).2⟩
  map α :=
    ⟨fun p ↦ finSigmaFinEquiv ⟨α.f (finSigmaFinEquiv.symm p).1,
        (α.φ (finSigmaFinEquiv.symm p).1).f (finSigmaFinEquiv.symm p).2⟩,
      fun p ↦ ((α.φ (finSigmaFinEquiv.symm p).1).φ (finSigmaFinEquiv.symm p).2) ≫
        eqToHom (by dsimp; rw [finSigmaFinEquiv.symm_apply_apply])⟩
  map_id X := FinFamFunEq.hom_ext (funext fun p ↦ by simp) (fun p ↦ by simp)
  map_comp {X Y Z} α β := FinFamFunEq.hom_hext (funext fun p ↦ by
    dsimp; rw [finSigmaFinEquiv.symm_apply_apply]) (fun p ↦ by
    dsimp
    set q := finSigmaFinEquiv.symm p
    set u : (i : Fin Y.len) × Fin (Y.obj i).len := ⟨α.f q.1, (α.φ q.1).f q.2⟩
    have hmid : finSigmaFinEquiv.symm (finSigmaFinEquiv u) = u :=
      finSigmaFinEquiv.symm_apply_apply u
    have haux : ∀ {v : (i : Fin Y.len) × Fin (Y.obj i).len} (_ : v = u)
        (f₀ : (X.obj q.1).obj q.2 ⟶ (Y.obj u.1).obj u.2)
        {cod₁ cod₂ : C} (hc₁ : (Z.obj (β.f u.1)).obj ((β.φ u.1).f u.2) = cod₁)
        (hc₂ : (Z.obj (β.f v.1)).obj ((β.φ v.1).f v.2) = cod₂)
        (hu₁ : (Y.obj u.1).obj u.2 = (Y.obj v.1).obj v.2),
        (f₀ ≫ (β.φ u.1).φ u.2) ≫ eqToHom hc₁ ≍
          (f₀ ≫ eqToHom hu₁) ≫ ((β.φ v.1).φ v.2 ≫ eqToHom hc₂) := by
      rintro v rfl f₀ cod₁ cod₂ hc₁ hc₂ hu₁; subst hc₁; subst hc₂; simp
    exact haux hmid ((α.φ q.1).φ q.2) _ _ _)

/-- Naturality of `finFamFunEqJoin`. -/
lemma finFamFunEqJoin_natural {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) :
    finFamFunEqMap (finFamFunEqMap F) ⋙ finFamFunEqJoin D =
      finFamFunEqJoin C ⋙ finFamFunEqMap F :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (by
    dsimp [finFamFunEqMap, finFamFunEqJoin]
    exact FinFamFunEq.hom_ext rfl fun _ ↦ by simp [F.map_comp, eqToHom_map])

private lemma finFamFunEq_φ_heq {C : Type u} [Category.{v} C] {X Y : FinFamFunEq C} (α : X ⟶ Y)
    {i j : Fin X.len} (h : i = j) : α.φ i ≍ α.φ j := by subst h; rfl

/-- Left unit law for `finFamFunEqJoin`. -/
lemma finFamFunEqJoin_left_unit (C : Type u) [Category.{v} C] :
    finFamFunEqSingle (FinFamFunEq C) ⋙ finFamFunEqJoin C = 𝟭 (FinFamFunEq C) :=
  finFamFunEq_functor_ext
    (fun Y ↦ by
      dsimp [finFamFunEqJoin]
      have hS : (finFamFunEqSingle (FinFamFunEq C)).obj Y = ⟨1, fun _ ↦ Y⟩ := rfl
      rw [hS]
      refine FinFamFunEq.ext' (Fin.sum_univ_one (fun _ : Fin 1 ↦ Y.len))
        (fun p ↦ by dsimp; rw [finSigmaFinEquiv_one_snd]))
    (fun {Y₁ Y₂} α p ↦
      (finSigmaFinEquiv_eq_one_apply
        (finFamFunEqSingle_obj_len (FinFamFunEq C) Y₂) _ _).trans
        (congrArg (fun x : Fin Y₁.len ↦ (α.f x : ℕ))
          (finSigmaFinEquiv_eq_one_snd
            (m := fun i : Fin ((finFamFunEqSingle (FinFamFunEq C)).obj Y₁).len ↦
              (((finFamFunEqSingle (FinFamFunEq C)).obj Y₁).obj i).len)
            (finFamFunEqSingle_obj_len (FinFamFunEq C) Y₁) Y₁.len (fun _ ↦ rfl) p)))
    (fun {Y₁ Y₂} α p ↦ by
      have hidx := finSigmaFinEquiv_eq_one_snd
        (m := fun i : Fin ((finFamFunEqSingle (FinFamFunEq C)).obj Y₁).len ↦
          (((finFamFunEqSingle (FinFamFunEq C)).obj Y₁).obj i).len)
        (finFamFunEqSingle_obj_len (FinFamFunEq C) Y₁) Y₁.len (fun _ ↦ rfl) p
      exact (comp_eqToHom_heq _ _).trans (finFamFunEq_φ_heq α hidx))

/-- Right unit law for `finFamFunEqJoin`. -/
lemma finFamFunEqJoin_right_unit (C : Type u) [Category.{v} C] :
    finFamFunEqMap (finFamFunEqSingle C) ⋙ finFamFunEqJoin C = 𝟭 (FinFamFunEq C) :=
  finFamFunEq_functor_ext
    (fun Y ↦ by
      dsimp [finFamFunEqMap, finFamFunEqJoin]
      have hS : ∀ x : C, (finFamFunEqSingle C).obj x = ⟨1, fun _ ↦ x⟩ := fun _ ↦ rfl
      refine FinFamFunEq.ext' (by simp [hS]) (fun p ↦ by
        dsimp
        have hidx := finSigmaFinEquiv_eq_one_fst
          (n := fun i : Fin Y.len ↦ ((finFamFunEqSingle C).obj (Y.obj i)).len) (fun _ ↦ rfl) p
        have hval : ∀ {a : Fin Y.len} (b : Fin ((finFamFunEqSingle C).obj (Y.obj a)).len),
            ((finFamFunEqSingle C).obj (Y.obj a)).obj b = Y.obj a := fun _ ↦ rfl
        exact (hval _).trans (congrArg Y.obj hidx)))
    (fun {Y₁ Y₂} α p ↦
      (finSigmaFinEquiv_eq_const_one_apply
        (m := fun i : Fin Y₂.len ↦ ((finFamFunEqSingle C).obj (Y₂.obj i)).len)
        (fun _ ↦ rfl) _ _).trans
        (congrArg (fun x : Fin Y₁.len ↦ (α.f x : ℕ))
          (finSigmaFinEquiv_eq_one_fst
            (n := fun i : Fin Y₁.len ↦ ((finFamFunEqSingle C).obj (Y₁.obj i)).len)
            (fun _ ↦ rfl) p)))
    (fun {Y₁ Y₂} α p ↦ by
      have hidx := finSigmaFinEquiv_eq_one_fst
        (n := fun i : Fin Y₁.len ↦ ((finFamFunEqSingle C).obj (Y₁.obj i)).len) (fun _ ↦ rfl) p
      exact (comp_eqToHom_heq _ _).trans (finFamFunEq_φ_heq α hidx))

lemma finFamFunEqJoin_assoc_φ_heq {C : Type u} [Category.{v} C]
    {Z₁ Z₂ : FinFamFunEq (FinFamFunEq (FinFamFunEq C))} (α : Z₁ ⟶ Z₂)
    {i₁ i₂ : Fin Z₁.len} (hi : i₁ = i₂)
    {j₁ : Fin (Z₁.obj i₁).len} {j₂ : Fin (Z₁.obj i₂).len} (hj : j₁ ≍ j₂)
    {k₁ : Fin ((Z₁.obj i₁).obj j₁).len} {k₂ : Fin ((Z₁.obj i₂).obj j₂).len} (hk : k₁ ≍ k₂) :
    ((α.φ i₁).φ j₁).φ k₁ ≍ ((α.φ i₂).φ j₂).φ k₂ := by
  subst hi; cases hj; cases hk; rfl

private lemma finFamFunEqJoin_assoc_coords {n : ℕ} {m : Fin n → ℕ}
    {k : (i : Fin n) → Fin (m i) → ℕ} (p : Fin (∑ i : Fin n, ∑ j : Fin (m i), k i j)) :
    let q1 := finSigmaFinEquiv.symm p
    let q2 := finSigmaFinEquiv.symm q1.2
    let p' := Fin.cast (finSigmaFinEquiv_sum_assoc m k) p
    let q' := finSigmaFinEquiv.symm p'
    let q'' := finSigmaFinEquiv.symm q'.1
    q''.1 = q1.1 ∧ q''.2 ≍ q2.1 ∧ q'.2 ≍ q2.2 := by
  intro q1 q2 p' q' q''
  have hs : q' = ⟨finSigmaFinEquiv ⟨q1.1, q2.1⟩,
      Fin.cast (by rw [Equiv.symm_apply_apply]) q2.2⟩ := by
    dsimp [q', p']; rw [finSigmaFinEquiv_assoc_cast p, Equiv.symm_apply_apply]
  have hs2 : q'' = ⟨q1.1, q2.1⟩ := by dsimp [q'']; rw [hs, Equiv.symm_apply_apply]
  have hsnd1 : ∀ {a b : (r : Fin (∑ i, m i)) × Fin (k (finSigmaFinEquiv.symm r).1
      (finSigmaFinEquiv.symm r).2)}, a = b → a.2 ≍ b.2 := by rintro a _ rfl; rfl
  have hsnd2 : ∀ {a b : (i : Fin n) × Fin (m i)}, a = b → a.2 ≍ b.2 := by rintro a _ rfl; rfl
  exact ⟨congrArg Sigma.fst hs2, hsnd2 hs2,
    (hsnd1 hs).trans (finCast_heq (by rw [Equiv.symm_apply_apply]) q2.2)⟩

private lemma finFamFunEqJoin_assoc_f_aux {C : Type u} [Category.{v} C]
    {Z₁ Z₂ : FinFamFunEq (FinFamFunEq (FinFamFunEq C))} (α : Z₁ ⟶ Z₂)
    {i₁ i₂ : Fin Z₁.len} (hi : i₁ = i₂)
    {j₁ : Fin (Z₁.obj i₁).len} {j₂ : Fin (Z₁.obj i₂).len} (hj : j₁ ≍ j₂)
    {k₁ : Fin ((Z₁.obj i₁).obj j₁).len} {k₂ : Fin ((Z₁.obj i₂).obj j₂).len} (hk : k₁ ≍ k₂)
    {r : Fin (∑ a : Fin Z₂.len, (Z₂.obj a).len)}
    (hr : r = finSigmaFinEquiv ⟨α.f i₂, (α.φ i₂).f j₂⟩)
    {u₃ : Fin ((Z₂.obj (finSigmaFinEquiv.symm r).1).obj (finSigmaFinEquiv.symm r).2).len}
    (hu₃ : u₃ ≍ (((α.φ i₂).φ j₂).f k₂)) :
    (finSigmaFinEquiv (n := fun a ↦ ∑ b : Fin (Z₂.obj a).len, ((Z₂.obj a).obj b).len)
      ⟨α.f i₁, finSigmaFinEquiv ⟨(α.φ i₁).f j₁, ((α.φ i₁).φ j₁).f k₁⟩⟩ : ℕ) =
    (finSigmaFinEquiv (n := fun s : Fin (∑ a, (Z₂.obj a).len) ↦
        ((Z₂.obj (finSigmaFinEquiv.symm s).1).obj (finSigmaFinEquiv.symm s).2).len)
      ⟨r, u₃⟩ : ℕ) := by
  subst hi; cases hj; cases hk; subst hr
  refine (finSigmaFinEquiv_assoc_val (k := fun i j ↦ ((Z₂.obj i).obj j).len)
    (α.f i₁) ((α.φ i₁).f j₁) (((α.φ i₁).φ j₁).f k₁)).trans ?_
  refine congrArg (fun p : (s : Fin (∑ a, (Z₂.obj a).len)) ×
      Fin ((Z₂.obj (finSigmaFinEquiv.symm s).1).obj (finSigmaFinEquiv.symm s).2).len ↦
        (finSigmaFinEquiv p : ℕ)) ?_
  exact Sigma.ext rfl ((finCast_heq (by rw [Equiv.symm_apply_apply]) _).trans hu₃.symm)

private lemma finFamFunEqJoin_assoc_obj {C : Type u} [Category.{v} C]
    (Z : FinFamFunEq (FinFamFunEq (FinFamFunEq C))) :
    (finFamFunEqMap (finFamFunEqJoin C) ⋙ finFamFunEqJoin C).obj Z =
      (finFamFunEqJoin (FinFamFunEq C) ⋙ finFamFunEqJoin C).obj Z := by
  dsimp [finFamFunEqMap, finFamFunEqJoin]
  refine FinFamFunEq.ext' (finSigmaFinEquiv_sum_assoc (fun i ↦ (Z.obj i).len)
    (fun i j ↦ ((Z.obj i).obj j).len)) (fun p ↦ ?_)
  dsimp
  obtain ⟨h1, h2, h3⟩ := finFamFunEqJoin_assoc_coords
    (m := fun i ↦ (Z.obj i).len) (k := fun i j ↦ ((Z.obj i).obj j).len) p
  have htot : ∀ {i₁ i₂ : Fin Z.len} (_ : i₁ = i₂)
      {j₁ : Fin (Z.obj i₁).len} {j₂ : Fin (Z.obj i₂).len} (_ : j₁ ≍ j₂)
      {k₁ : Fin ((Z.obj i₁).obj j₁).len} {k₂ : Fin ((Z.obj i₂).obj j₂).len} (_ : k₁ ≍ k₂),
      ((Z.obj i₁).obj j₁).obj k₁ = ((Z.obj i₂).obj j₂).obj k₂ := by
    rintro i₁ _ rfl j₁ _ rfl k₁ _ rfl; rfl
  exact htot h1.symm h2.symm h3.symm

private lemma finFamFunEqJoin_assoc_f_step {C : Type u} [Category.{v} C]
    {Z₁ Z₂ : FinFamFunEq (FinFamFunEq (FinFamFunEq C))} (α : Z₁ ⟶ Z₂)
    (hlen : ((finFamFunEqMap (finFamFunEqJoin C) ⋙ finFamFunEqJoin C).obj Z₁).len =
      ((finFamFunEqJoin (FinFamFunEq C) ⋙ finFamFunEqJoin C).obj Z₁).len)
    (p : Fin (∑ i : Fin Z₁.len, ∑ j : Fin (Z₁.obj i).len, ((Z₁.obj i).obj j).len)) :
    (((finFamFunEqMap (finFamFunEqJoin C) ⋙ finFamFunEqJoin C).map α).f p : ℕ) =
      (((finFamFunEqJoin (FinFamFunEq C) ⋙ finFamFunEqJoin C).map α).f
        (Fin.cast hlen p) : ℕ) := by
  let m := fun i ↦ (Z₁.obj i).len
  let k := fun i j ↦ ((Z₁.obj i).obj j).len
  have hcast : Fin.cast hlen p = Fin.cast (finSigmaFinEquiv_sum_assoc m k) p := rfl
  rw [hcast]
  let p' := Fin.cast (finSigmaFinEquiv_sum_assoc m k) p
  let q' := finSigmaFinEquiv.symm p'
  let q'' := finSigmaFinEquiv.symm q'.1
  obtain ⟨h1, h2, h3⟩ := finFamFunEqJoin_assoc_coords (m := m) (k := k) p
  have hcomp_eqToHom : ∀ {A B B' : FinFamFunEq C} (g : A ⟶ B) (hb : B = B')
      (x : Fin A.len), (g ≫ eqToHom hb).f x ≍ g.f x := by
    rintro A B _ g rfl x; simp
  exact finFamFunEqJoin_assoc_f_aux α h1.symm h2.symm h3.symm rfl
    (hcomp_eqToHom ((α.φ q''.1).φ q''.2) _ q'.2)

private lemma finFamFunEq_comp_eqToHom_φ_heq {C : Type u} [Category.{v} C]
    {A B B' : FinFamFunEq C} (g : A ⟶ B) (hb : B = B') (x : Fin A.len) :
    (g ≫ eqToHom hb).φ x ≍ g.φ x := by
  subst hb; simp

private lemma finFamFunEqJoin_assoc_φ_step {C : Type u} [Category.{v} C]
    {Z₁ Z₂ : FinFamFunEq (FinFamFunEq (FinFamFunEq C))} (α : Z₁ ⟶ Z₂)
    (hlen : ((finFamFunEqMap (finFamFunEqJoin C) ⋙ finFamFunEqJoin C).obj Z₁).len =
      ((finFamFunEqJoin (FinFamFunEq C) ⋙ finFamFunEqJoin C).obj Z₁).len)
    (p : Fin (∑ i : Fin Z₁.len, ∑ j : Fin (Z₁.obj i).len, ((Z₁.obj i).obj j).len)) :
    ((finFamFunEqMap (finFamFunEqJoin C) ⋙ finFamFunEqJoin C).map α).φ p ≍
      ((finFamFunEqJoin (FinFamFunEq C) ⋙ finFamFunEqJoin C).map α).φ (Fin.cast hlen p) := by
  let m := fun i ↦ (Z₁.obj i).len
  let k := fun i j ↦ ((Z₁.obj i).obj j).len
  have hcast : Fin.cast hlen p = Fin.cast (finSigmaFinEquiv_sum_assoc m k) p := rfl
  rw [hcast]
  let p' := Fin.cast (finSigmaFinEquiv_sum_assoc m k) p
  let q' := finSigmaFinEquiv.symm p'
  let q'' := finSigmaFinEquiv.symm q'.1
  obtain ⟨h1, h2, h3⟩ := finFamFunEqJoin_assoc_coords (m := m) (k := k) p
  have hlhs : ((finFamFunEqMap (finFamFunEqJoin C) ⋙ finFamFunEqJoin C).map α).φ p ≍
      ((α.φ (finSigmaFinEquiv.symm p).1).φ
        (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).2).1).φ
          (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).2).2 :=
    (comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)
  have hrhs : ((finFamFunEqJoin (FinFamFunEq C) ⋙ finFamFunEqJoin C).map α).φ p' ≍
      ((α.φ q''.1).φ q''.2).φ q'.2 :=
    (comp_eqToHom_heq _ _).trans (finFamFunEq_comp_eqToHom_φ_heq ((α.φ q''.1).φ q''.2) _ q'.2)
  exact hlhs.trans ((finFamFunEqJoin_assoc_φ_heq α h1.symm h2.symm h3.symm).trans hrhs.symm)

/-- Strict associativity law for `finFamFunEqJoin`. -/
lemma finFamFunEqJoin_assoc (C : Type u) [Category.{v} C] :
    finFamFunEqMap (finFamFunEqJoin C) ⋙ finFamFunEqJoin C =
      finFamFunEqJoin (FinFamFunEq C) ⋙ finFamFunEqJoin C :=
  finFamFunEq_functor_ext finFamFunEqJoin_assoc_obj
    (fun α p ↦ finFamFunEqJoin_assoc_f_step α _ p)
    (fun α p ↦ finFamFunEqJoin_assoc_φ_step α _ p)

/-- `FinFamFunEq` is a strict monad on `Cat.{v, u}`. -/
@[expose] def finFamFunEqMonad : Monad Cat.{v, u} where
  toFunctor := finFamFunEqFunctor
  η :=
    { app C := (finFamFunEqSingle C).toCatHom
      naturality _ _ F := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ by
        dsimp [finFamFunEqFunctor, finFamFunEqMap]; exact HEq.rfl) }
  μ :=
    { app C := (finFamFunEqJoin C).toCatHom
      naturality _ _ F := Cat.Hom.ext (finFamFunEqJoin_natural F.toFunctor) }
  assoc C := Cat.Hom.ext (finFamFunEqJoin_assoc C)
  left_unit C := Cat.Hom.ext (finFamFunEqJoin_left_unit C)
  right_unit C := Cat.Hom.ext (finFamFunEqJoin_right_unit C)

/-- Strict multiplication functor `FinFamEq (FinFamEq C) ⥤ FinFamEq C`. -/
@[expose] def finFamEqJoin (C : Type u) [Category.{v} C] : FinFamEq (FinFamEq C) ⥤ FinFamEq C where
  obj X := ⟨(finFamFunEqJoin C).obj ((finFamFunEqMap (finFamEqToFinFamFunEq C)).obj X.obj)⟩
  map {X Y} α :=
    ⟨(finFamFunEqJoin C).map ((finFamFunEqMap (finFamEqToFinFamFunEq C)).map α.hom), by
      classical
      let e1 := Equiv.ofBijective α.hom.f α.property
      let e2 := fun i ↦ Equiv.ofBijective (α.hom.φ i).hom.f (α.hom.φ i).property
      have hfun : ((finFamFunEqJoin C).map
          ((finFamFunEqMap (finFamEqToFinFamFunEq C)).map α.hom)).f =
          (finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongr e1 e2).trans finSigmaFinEquiv)) :=
        funext fun p ↦ rfl
      change Function.Bijective _; rw [hfun]; exact Equiv.bijective _⟩
  map_id X := InducedWideCategory.Hom.ext
    (by simp [(finFamFunEqJoin C).map_id, (finFamFunEqMap _).map_id])
  map_comp α β := InducedWideCategory.Hom.ext
    (by simp [(finFamFunEqJoin C).map_comp, (finFamFunEqMap _).map_comp])

lemma wide_eqToHom_hom {A : Type*} [Category* A] {W : MorphismProperty A}
    [W.IsMultiplicative] {X Y : WideSubcategory W} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg WideSubcategory.obj h) := by subst h; rfl

/-- Faithfulness transfer for strict functor equality into `FinFamEq C`. -/
lemma eq_of_comp_finFamEq {A : Type*} [Category A] {C : Type u} [Category.{v} C]
    {F G : A ⥤ FinFamEq C}
    (h : F ⋙ finFamEqToFinFamFunEq C = G ⋙ finFamEqToFinFamFunEq C) : F = G :=
  CategoryTheory.Functor.hext (fun X ↦ WideSubcategory.ext (CategoryTheory.Functor.congr_obj h X))
    (fun {X Y} f ↦ by
      exact (conj_eqToHom_iff_heq (F.map f) (G.map f)
        (WideSubcategory.ext (CategoryTheory.Functor.congr_obj h X))
        (WideSubcategory.ext (CategoryTheory.Functor.congr_obj h Y))).mp
        (InducedWideCategory.Hom.ext (by
          have he := CategoryTheory.Functor.congr_hom h f
          dsimp [wideSubcategoryInclusion] at he
          rw [WideSubcategory.comp_def, WideSubcategory.comp_def, wide_eqToHom_hom,
            wide_eqToHom_hom]
          exact he)))

private lemma map_comp_eqToHom_heq {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {x y z : C} (f : x ⟶ y) (h : y = z) : F.map (f ≫ eqToHom h) ≍ F.map f := by
  subst h; simp

private lemma finFamEq_comp_eqToHom_φ_heq {C : Type u} [Category.{v} C]
    {A B B' : FinFamEq C} (g : A ⟶ B) (hb : B = B') (x : Fin A.obj.len) :
    ((g ≫ eqToHom hb).hom.φ x) ≍ g.hom.φ x := by
  subst hb; simp

/-- Strict naturality of `finFamEqJoin`. -/
lemma finFamEqJoin_natural {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) :
    finFamEqMap (finFamEqMap F) ⋙ finFamEqJoin D = finFamEqJoin C ⋙ finFamEqMap F :=
  eq_of_comp_finFamEq (by
    have hnat := finFamFunEqJoin_natural F
    have hL : (finFamEqMap (finFamEqMap F) ⋙ finFamEqJoin D) ⋙ finFamEqToFinFamFunEq D =
        (finFamEqToFinFamFunEq (FinFamEq C) ⋙ finFamFunEqMap (finFamEqToFinFamFunEq C)) ⋙
          (finFamFunEqMap (finFamFunEqMap F) ⋙ finFamFunEqJoin D) :=
      finFamFunEq_functor_ext (fun _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦
        (comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _).symm
    have hobjR : ∀ X : FinFamEq (FinFamEq C),
        ((finFamEqJoin C ⋙ finFamEqMap F) ⋙ finFamEqToFinFamFunEq D).obj X =
          ((finFamEqToFinFamFunEq (FinFamEq C) ⋙ finFamFunEqMap (finFamEqToFinFamFunEq C)) ⋙
            (finFamFunEqJoin C ⋙ finFamFunEqMap F)).obj X :=
      fun _ ↦ FinFamFunEq.ext' rfl fun _ ↦ rfl
    have hR : (finFamEqJoin C ⋙ finFamEqMap F) ⋙ finFamEqToFinFamFunEq D =
        (finFamEqToFinFamFunEq (FinFamEq C) ⋙ finFamFunEqMap (finFamEqToFinFamFunEq C)) ⋙
          (finFamFunEqJoin C ⋙ finFamFunEqMap F) := by
      refine finFamFunEq_functor_ext hobjR (fun {X Y} α p ↦ ?_) (fun {X Y} α p ↦ ?_)
      · dsimp only [Functor.comp_map]
        have hp : finSigmaFinEquiv.symm p =
            finSigmaFinEquiv.symm (Fin.cast (congrArg FinFamFunEq.len (hobjR X)) p) :=
          congrArg finSigmaFinEquiv.symm (Fin.ext (Fin.val_cast _ p).symm)
        exact congrArg (fun q : (i : Fin X.obj.len) × Fin (X.obj.obj i).obj.len ↦
          (finSigmaFinEquiv (n := fun i ↦ (Y.obj.obj i).obj.len)
            ⟨α.hom.f q.1, (α.hom.φ q.1).hom.f q.2⟩ : ℕ)) hp
      · dsimp only [Functor.comp_map]
        have h1 : F.map (((finFamFunEqJoin C).map
            ((finFamFunEqMap (finFamEqToFinFamFunEq C)).map α.hom)).φ p) ≍
            F.map ((α.hom.φ (finSigmaFinEquiv.symm p).1).hom.φ (finSigmaFinEquiv.symm p).2) :=
          map_comp_eqToHom_heq F _ _
        let p' := Fin.cast (congrArg FinFamFunEq.len (hobjR X)) p
        have h2 : F.map (((finFamFunEqJoin C).map
            ((finFamFunEqMap (finFamEqToFinFamFunEq C)).map α.hom)).φ p') ≍
            F.map ((α.hom.φ (finSigmaFinEquiv.symm p').1).hom.φ (finSigmaFinEquiv.symm p').2) :=
          map_comp_eqToHom_heq F _ _
        have hmid :
            F.map ((α.hom.φ (finSigmaFinEquiv.symm p).1).hom.φ (finSigmaFinEquiv.symm p).2) ≍
            F.map ((α.hom.φ (finSigmaFinEquiv.symm p').1).hom.φ (finSigmaFinEquiv.symm p').2) := by
          have hp : finSigmaFinEquiv.symm p = finSigmaFinEquiv.symm p' :=
            congrArg finSigmaFinEquiv.symm (Fin.ext (Fin.val_cast _ p).symm)
          rw [hp]
        exact (h1.trans hmid).trans h2.symm
    rw [hL, hR, hnat])

/-- Strict associativity law for `finFamEqJoin`. -/
lemma finFamEqJoin_assoc (C : Type u) [Category.{v} C] :
    finFamEqMap (finFamEqJoin C) ⋙ finFamEqJoin C =
      finFamEqJoin (FinFamEq C) ⋙ finFamEqJoin C :=
  eq_of_comp_finFamEq (by
    have hassoc := finFamFunEqJoin_assoc C
    have hL : (finFamEqMap (finFamEqJoin C) ⋙ finFamEqJoin C) ⋙ finFamEqToFinFamFunEq C =
        (finFamEqToFinFamFunEq _ ⋙ finFamFunEqMap (finFamEqToFinFamFunEq _) ⋙
          finFamFunEqMap (finFamFunEqMap (finFamEqToFinFamFunEq C))) ⋙
          (finFamFunEqMap (finFamFunEqJoin C) ⋙ finFamFunEqJoin C) :=
      finFamFunEq_functor_ext (fun _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦
        ((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)).trans
          ((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)).symm
    have hobjR : ∀ X : FinFamEq (FinFamEq (FinFamEq C)),
        ((finFamEqJoin (FinFamEq C) ⋙ finFamEqJoin C) ⋙ finFamEqToFinFamFunEq C).obj X =
          ((finFamEqToFinFamFunEq (FinFamEq (FinFamEq C)) ⋙
            finFamFunEqMap (finFamEqToFinFamFunEq (FinFamEq C)) ⋙
            finFamFunEqMap (finFamFunEqMap (finFamEqToFinFamFunEq C))) ⋙
            (finFamFunEqJoin (FinFamFunEq C) ⋙ finFamFunEqJoin C)).obj X :=
      fun _ ↦ by
        dsimp [finFamEqJoin, finFamFunEqJoin, finFamEqMap, finFamFunEqMap]
        exact FinFamFunEq.ext' rfl fun _ ↦ rfl
    have hR : (finFamEqJoin (FinFamEq C) ⋙ finFamEqJoin C) ⋙ finFamEqToFinFamFunEq C =
        (finFamEqToFinFamFunEq (FinFamEq (FinFamEq C)) ⋙
          finFamFunEqMap (finFamEqToFinFamFunEq (FinFamEq C)) ⋙
          finFamFunEqMap (finFamFunEqMap (finFamEqToFinFamFunEq C))) ⋙
          (finFamFunEqJoin (FinFamFunEq C) ⋙ finFamFunEqJoin C) := by
      refine finFamFunEq_functor_ext hobjR (fun {X Y} α p ↦ ?_) (fun {X Y} α p ↦ ?_)
      · dsimp only [Functor.comp_map]
        let p' := Fin.cast (congrArg FinFamFunEq.len (hobjR X)) p
        have hq : finSigmaFinEquiv.symm p = finSigmaFinEquiv.symm p' :=
          congrArg finSigmaFinEquiv.symm (Fin.ext (Fin.val_cast _ p).symm)
        have hcongr : ∀ {N : ℕ} {M : Fin N → ℕ} {r₁ r₂ : Fin N} (_ : r₁ = r₂)
            {u₁ : Fin (M r₁)} {u₂ : Fin (M r₂)} (_ : (u₁ : ℕ) = (u₂ : ℕ)),
            (finSigmaFinEquiv ⟨r₁, u₁⟩ : ℕ) = (finSigmaFinEquiv ⟨r₂, u₂⟩ : ℕ) := by
          rintro N M r₁ _ rfl u₁ u₂ hu; obtain rfl : u₁ = u₂ := Fin.ext hu; rfl
        have hcomp_eq : ∀ {A B B' : FinFamEq C} (g : A ⟶ B) (hb : B = B') (x : Fin A.obj.len),
            ((g ≫ eqToHom hb).hom.f x : ℕ) = (g.hom.f x : ℕ) := by
          rintro A B _ g rfl x; simp
        have hcomp_fun : ∀ {A B B' : FinFamFunEq C} (g : A ⟶ B) (hb : B = B') (x : Fin A.len),
            ((g ≫ eqToHom hb).f x : ℕ) = (g.f x : ℕ) := by
          rintro A B _ g rfl x; simp
        have hnat_u : ∀ {u v : (i : Fin (∑ j : Fin X.obj.len, (X.obj.obj j).obj.len)) ×
            Fin ((X.obj.obj (finSigmaFinEquiv.symm i).1).obj.obj
              (finSigmaFinEquiv.symm i).2).obj.len}, u = v →
            (((α.hom.φ (finSigmaFinEquiv.symm u.1).1).hom.φ
              (finSigmaFinEquiv.symm u.1).2).hom.f u.2 : ℕ) =
            (((α.hom.φ (finSigmaFinEquiv.symm v.1).1).hom.φ
              (finSigmaFinEquiv.symm v.1).2).hom.f v.2 : ℕ) := by
          rintro u _ rfl; rfl
        have hr_eq : ∀ {a b : Fin (∑ j : Fin X.obj.len, (X.obj.obj j).obj.len)}, a = b →
            finSigmaFinEquiv (n := fun i ↦ (Y.obj.obj i).obj.len)
              ⟨α.hom.f (finSigmaFinEquiv.symm a).1,
                (α.hom.φ (finSigmaFinEquiv.symm a).1).hom.f (finSigmaFinEquiv.symm a).2⟩ =
            finSigmaFinEquiv (n := fun i ↦ (Y.obj.obj i).obj.len)
              ⟨α.hom.f (finSigmaFinEquiv.symm b).1,
                (α.hom.φ (finSigmaFinEquiv.symm b).1).hom.f (finSigmaFinEquiv.symm b).2⟩ := by
          rintro a _ rfl; rfl
        exact hcongr (hr_eq (congrArg Sigma.fst hq))
          ((hcomp_eq _ _ _).trans ((hnat_u hq).trans (hcomp_fun _ _ _).symm))
      · dsimp only [Functor.comp_map]
        let p' := Fin.cast (congrArg FinFamFunEq.len (hobjR X)) p
        have hq : finSigmaFinEquiv.symm p = finSigmaFinEquiv.symm p' :=
          congrArg finSigmaFinEquiv.symm (Fin.ext (Fin.val_cast _ p).symm)
        have h1 : (((finFamFunEqJoin C).map ((finFamFunEqMap (finFamEqToFinFamFunEq C)).map
            ((finFamEqJoin (FinFamEq C)).map α).hom)).φ p) ≍
            ((α.hom.φ (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).1).1).hom.φ
              (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).1).2).hom.φ
                (finSigmaFinEquiv.symm p).2 :=
          (comp_eqToHom_heq _ _).trans (finFamEq_comp_eqToHom_φ_heq _ _ _)
        have h2 : ((finFamFunEqJoin C).map ((finFamFunEqJoin (FinFamFunEq C)).map
            ((finFamEqToFinFamFunEq (FinFamEq (FinFamEq C)) ⋙
              finFamFunEqMap (finFamEqToFinFamFunEq (FinFamEq C)) ⋙
              finFamFunEqMap (finFamFunEqMap (finFamEqToFinFamFunEq C))).map α))).φ p' ≍
            ((α.hom.φ (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p').1).1).hom.φ
              (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p').1).2).hom.φ
                (finSigmaFinEquiv.symm p').2 :=
          (comp_eqToHom_heq _ _).trans (finFamFunEq_comp_eqToHom_φ_heq _ _ _)
        have hmid :
            ((α.hom.φ (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).1).1).hom.φ
              (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).1).2).hom.φ
                (finSigmaFinEquiv.symm p).2 ≍
            ((α.hom.φ (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p').1).1).hom.φ
              (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p').1).2).hom.φ
                (finSigmaFinEquiv.symm p').2 := by
          have hs : ∀ {u v : (i : Fin (∑ j : Fin X.obj.len, (X.obj.obj j).obj.len)) ×
              Fin ((X.obj.obj (finSigmaFinEquiv.symm i).1).obj.obj
                (finSigmaFinEquiv.symm i).2).obj.len}, u = v →
              ((α.hom.φ (finSigmaFinEquiv.symm u.1).1).hom.φ
                (finSigmaFinEquiv.symm u.1).2).hom.φ u.2 ≍
              ((α.hom.φ (finSigmaFinEquiv.symm v.1).1).hom.φ
                (finSigmaFinEquiv.symm v.1).2).hom.φ v.2 := by
            rintro u _ rfl; rfl
          exact hs hq
        exact (h1.trans hmid).trans h2.symm
    rw [hL, hR, hassoc])

/-- Strict left unit law for `finFamEqJoin`. -/
lemma finFamEqJoin_left_unit (C : Type u) [Category.{v} C] :
    finFamEqSingle (FinFamEq C) ⋙ finFamEqJoin C = 𝟭 (FinFamEq C) :=
  eq_of_comp_finFamEq (by
    have hlu := finFamFunEqJoin_left_unit C
    have hL : (finFamEqSingle (FinFamEq C) ⋙ finFamEqJoin C) ⋙ finFamEqToFinFamFunEq C =
        finFamEqToFinFamFunEq C ⋙ (finFamFunEqSingle (FinFamFunEq C) ⋙ finFamFunEqJoin C) :=
      finFamFunEq_functor_ext (fun _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦
        (comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _).symm
    have hR : 𝟭 (FinFamEq C) ⋙ finFamEqToFinFamFunEq C =
        finFamEqToFinFamFunEq C ⋙ 𝟭 (FinFamFunEq C) := rfl
    rw [hL, hR, hlu])

/-- Strict right unit law for `finFamEqJoin`. -/
lemma finFamEqJoin_right_unit (C : Type u) [Category.{v} C] :
    finFamEqMap (finFamEqSingle C) ⋙ finFamEqJoin C = 𝟭 (FinFamEq C) :=
  eq_of_comp_finFamEq (by
    have hru := finFamFunEqJoin_right_unit C
    have hL : (finFamEqMap (finFamEqSingle C) ⋙ finFamEqJoin C) ⋙ finFamEqToFinFamFunEq C =
        finFamEqToFinFamFunEq C ⋙ (finFamFunEqMap (finFamFunEqSingle C) ⋙ finFamFunEqJoin C) :=
      finFamFunEq_functor_ext (fun _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦
        (comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _).symm
    have hR : 𝟭 (FinFamEq C) ⋙ finFamEqToFinFamFunEq C =
        finFamEqToFinFamFunEq C ⋙ 𝟭 (FinFamFunEq C) := rfl
    rw [hL, hR, hru])

/-- `FinFamEq` is a strict monad on `Cat.{v, u}`. -/
@[expose] def finFamEqMonad : Monad Cat.{v, u} where
  toFunctor := finFamEqFunctor
  η :=
    { app C := (finFamEqSingle C).toCatHom
      naturality _ _ _ := Cat.Hom.ext (eq_of_comp_finFamEq
        (finFamFunEq_functor_ext (fun _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ HEq.rfl)) }
  μ :=
    { app C := (finFamEqJoin C).toCatHom
      naturality _ _ F := Cat.Hom.ext (finFamEqJoin_natural F.toFunctor) }
  assoc C := Cat.Hom.ext (finFamEqJoin_assoc C)
  left_unit C := Cat.Hom.ext (finFamEqJoin_left_unit C)
  right_unit C := Cat.Hom.ext (finFamEqJoin_right_unit C)

/-- Strict monad morphism `finFamEqMonad ⟶ finFamFunEqMonad` forgetting bijectivity. -/
def finFamEqToFinFamFunEqMonadHom : finFamEqMonad.{v, u} ⟶ finFamFunEqMonad.{v, u} where
  app C := (finFamEqToFinFamFunEq C).toCatHom
  naturality _ _ _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  app_η _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  app_μ _ := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)

/-- Rewrapping `(FinFamFunEqOp C)ᵒᵖ ⥤ FinFamFunEq Cᵒᵖ`. -/
@[expose, reducible] def opUnopOpFunctor (C : Type u) [Category.{v} C] :
    (FinFamFunEqOp C)ᵒᵖ ⥤ FinFamFunEq Cᵒᵖ where
  obj X := X.unop.unop
  map f := f.unop.unop

/-- Strict multiplication functor `FinFamFunEqOp (FinFamFunEqOp C) ⥤ FinFamFunEqOp C`. -/
@[expose] def finFamFunEqOpJoin (C : Type u) [Category.{v} C] :
    FinFamFunEqOp (FinFamFunEqOp C) ⥤ FinFamFunEqOp C :=
  (finFamFunEqMap (opUnopOpFunctor C) ⋙ finFamFunEqJoin Cᵒᵖ).op

/-- Naturality of `finFamFunEqOpJoin`. -/
lemma finFamFunEqOpJoin_natural {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) :
    (finFamFunEqMap ((finFamFunEqMap F.op).op).op).op ⋙ finFamFunEqOpJoin D =
      finFamFunEqOpJoin C ⋙ (finFamFunEqMap F.op).op := by
  let U_C := opUnopOpFunctor C
  let U_D := opUnopOpFunctor D
  have hcompat : ((finFamFunEqMap F.op).op).op ⋙ U_D = U_C ⋙ finFamFunEqMap F.op :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  have hinner : finFamFunEqMap ((finFamFunEqMap F.op).op).op ⋙
        (finFamFunEqMap U_D ⋙ finFamFunEqJoin Dᵒᵖ) =
      (finFamFunEqMap U_C ⋙ finFamFunEqJoin Cᵒᵖ) ⋙ finFamFunEqMap F.op := by
    rw [← Functor.assoc, ← finFamFunEqMap_comp, hcompat, finFamFunEqMap_comp, Functor.assoc,
      finFamFunEqJoin_natural F.op, ← Functor.assoc]
  exact (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl).trans
    ((congrArg Functor.op hinner).trans
      (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl))

lemma finFamFunEqOpJoin_assoc (C : Type u) [Category.{v} C] :
    (finFamFunEqMap (finFamFunEqOpJoin C).op).op ⋙ finFamFunEqOpJoin C =
      finFamFunEqOpJoin (FinFamFunEqOp C) ⋙ finFamFunEqOpJoin C := by
  let U₀ := opUnopOpFunctor C
  let U₁ := opUnopOpFunctor (FinFamFunEqOp C)
  have hcompat : (finFamFunEqOpJoin C).op ⋙ U₀ =
      U₁ ⋙ finFamFunEqMap U₀ ⋙ finFamFunEqJoin Cᵒᵖ :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  have hinner :
      finFamFunEqMap (finFamFunEqOpJoin C).op ⋙
          finFamFunEqMap U₀ ⋙ finFamFunEqJoin Cᵒᵖ =
        finFamFunEqMap U₁ ⋙ finFamFunEqJoin (FinFamFunEqOp C)ᵒᵖ ⋙
          finFamFunEqMap U₀ ⋙ finFamFunEqJoin Cᵒᵖ := by
    have h1 : finFamFunEqMap (finFamFunEqOpJoin C).op ⋙ finFamFunEqMap U₀ =
        finFamFunEqMap ((finFamFunEqOpJoin C).op ⋙ U₀) :=
      (finFamFunEqMap_comp _ _).symm
    have h2 : finFamFunEqMap (U₁ ⋙ finFamFunEqMap U₀ ⋙ finFamFunEqJoin Cᵒᵖ) =
        finFamFunEqMap U₁ ⋙ finFamFunEqMap (finFamFunEqMap U₀) ⋙
          finFamFunEqMap (finFamFunEqJoin Cᵒᵖ) := by
      rw [finFamFunEqMap_comp, finFamFunEqMap_comp]
    rw [← Functor.assoc (finFamFunEqMap (finFamFunEqOpJoin C).op), h1, hcompat, h2]
    rw [Functor.assoc, Functor.assoc (finFamFunEqMap (finFamFunEqMap U₀)),
      finFamFunEqJoin_assoc Cᵒᵖ, ← Functor.assoc (finFamFunEqMap (finFamFunEqMap U₀)),
      finFamFunEqJoin_natural U₀, Functor.assoc]
  have hop := congrArg Functor.op hinner
  exact (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl).trans
    (hop.trans (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl))

private lemma eqToHom_unop_finFam {C : Type u} [Category.{v} C]
    {X Y : FinFamFunEqOp C} (h : X = Y) :
    (eqToHom h).unop = eqToHom (congrArg Opposite.unop h.symm) := by subst h; rfl

/-- Extensionality for strict equality of functors into `FinFamFunEqOp C`. -/
lemma finFamFunEqOp_functor_ext {A : Type*} [Category A] {C : Type u} [Category.{v} C]
    {F G : A ⥤ FinFamFunEqOp C} (hobj : ∀ X, F.obj X = G.obj X)
    (hf : ∀ {X Y : A} (α : X ⟶ Y) (p : Fin (F.obj Y).unop.len),
      ((F.map α).unop.f p : ℕ) = ((G.map α).unop.f (Fin.cast
        (congrArg (fun Z : FinFamFunEqOp C ↦ Z.unop.len) (hobj Y)) p) : ℕ))
    (hφ : ∀ {X Y : A} (α : X ⟶ Y) (p : Fin (F.obj Y).unop.len),
      (F.map α).unop.φ p ≍ (G.map α).unop.φ (Fin.cast
        (congrArg (fun Z : FinFamFunEqOp C ↦ Z.unop.len) (hobj Y)) p)) :
    F = G := by
  refine CategoryTheory.Functor.ext hobj fun {X Y} α ↦ Quiver.Hom.unop_inj ?_
  have h1 : (eqToHom (hobj X) ≫ G.map α ≫ eqToHom (hobj Y).symm).unop =
      eqToHom (congrArg Opposite.unop (hobj Y)) ≫ (G.map α).unop ≫
        eqToHom (congrArg Opposite.unop (hobj X).symm) := by
    rw [unop_comp, unop_comp, Category.assoc, eqToHom_unop_finFam, eqToHom_unop_finFam]
  rw [h1]
  refine FinFamFunEq.hom_hext
    (funext fun p ↦ Fin.ext (by
      simp only [FinFamFunEq.comp_f, Function.comp_apply, FinFamFunEq.eqToHom_f, Fin.val_cast]
      exact hf α p))
    (fun p ↦ by
      rw [FinFamFunEq.comp_φ, FinFamFunEq.comp_φ, FinFamFunEq.eqToHom_φ, FinFamFunEq.eqToHom_φ]
      have hcast : (G.map α).unop.φ (Fin.cast
          (congrArg (fun Z : FinFamFunEqOp C ↦ Z.unop.len) (hobj Y)) p) ≍
          (G.map α).unop.φ ((eqToHom (congrArg Opposite.unop (hobj Y))).f p) := by
        rw [FinFamFunEq.eqToHom_f]
      exact ((hφ α p).trans hcast).trans
        ((comp_eqToHom_heq _ _).symm.trans (eqToHom_comp_heq _ _).symm))

/-- Left unit law for `finFamFunEqOpJoin`. -/
lemma finFamFunEqOpJoin_left_unit (C : Type u) [Category.{v} C] :
    finFamFunEqOpSingle (FinFamFunEqOp C) ⋙ finFamFunEqOpJoin C = 𝟭 (FinFamFunEqOp C) :=
  finFamFunEqOp_functor_ext
    (fun Y ↦ by
      dsimp [finFamFunEqOpJoin, finFamFunEqJoin, finFamFunEqMap, opUnopOpFunctor]
      have hS : (finFamFunEqOpSingle (FinFamFunEqOp C)).obj Y = op ⟨1, fun _ ↦ op Y⟩ := rfl
      rw [hS]
      refine congrArg op (FinFamFunEq.ext' (Fin.sum_univ_one (fun _ : Fin 1 ↦ Y.unop.len))
        (fun p ↦ by dsimp; rw [finSigmaFinEquiv_one_snd])))
    (fun {Y₁ Y₂} α p ↦
      (finSigmaFinEquiv_eq_one_apply
        (rfl : ((finFamFunEqOpSingle (FinFamFunEqOp C)).obj Y₁).unop.len = 1) _ _).trans
        (congrArg (fun x : Fin Y₂.unop.len ↦ (α.unop.f x : ℕ))
          (finSigmaFinEquiv_eq_one_snd
            (m := fun i : Fin ((finFamFunEqOpSingle (FinFamFunEqOp C)).obj Y₂).unop.len ↦
              (((finFamFunEqOpSingle (FinFamFunEqOp C)).obj Y₂).unop.obj i).unop.unop.len)
            (rfl : ((finFamFunEqOpSingle (FinFamFunEqOp C)).obj Y₂).unop.len = 1)
            Y₂.unop.len (fun _ ↦ rfl) p)))
    (fun {Y₁ Y₂} α p ↦ by
      have hidx := finSigmaFinEquiv_eq_one_snd
        (m := fun i : Fin ((finFamFunEqOpSingle (FinFamFunEqOp C)).obj Y₂).unop.len ↦
          (((finFamFunEqOpSingle (FinFamFunEqOp C)).obj Y₂).unop.obj i).unop.unop.len)
        (rfl : ((finFamFunEqOpSingle (FinFamFunEqOp C)).obj Y₂).unop.len = 1)
        Y₂.unop.len (fun _ ↦ rfl) p
      exact (comp_eqToHom_heq _ _).trans (finFamFunEq_φ_heq α.unop hidx))

/-- Right unit law for `finFamFunEqOpJoin`. -/
lemma finFamFunEqOpJoin_right_unit (C : Type u) [Category.{v} C] :
    (finFamFunEqMap (finFamFunEqOpSingle C).op).op ⋙ finFamFunEqOpJoin C =
      𝟭 (FinFamFunEqOp C) := by
  have hsingle : (finFamFunEqOpSingle C).op ⋙ opUnopOpFunctor C = finFamFunEqSingle Cᵒᵖ :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  have hinner : finFamFunEqMap (finFamFunEqOpSingle C).op ⋙
        (finFamFunEqMap (opUnopOpFunctor C) ⋙ finFamFunEqJoin Cᵒᵖ) = 𝟭 (FinFamFunEq Cᵒᵖ) := by
    rw [← Functor.assoc, ← finFamFunEqMap_comp, hsingle, finFamFunEqJoin_right_unit Cᵒᵖ]
  exact (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl).trans
    ((congrArg Functor.op hinner).trans
      (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl))

/-- `FinFamFunEqOp` is a strict monad on `Cat.{v, u}`. -/
@[expose] def finFamFunEqOpMonad : Monad Cat.{v, u} where
  toFunctor := finFamFunEqOpFunctor
  η :=
    { app C := (finFamFunEqOpSingle C).toCatHom
      naturality _ _ F := Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ by
        dsimp [finFamFunEqOpFunctor, finFamFunEqMap]; exact HEq.rfl) }
  μ :=
    { app C := (finFamFunEqOpJoin C).toCatHom
      naturality _ _ F := Cat.Hom.ext (finFamFunEqOpJoin_natural F.toFunctor) }
  assoc C := Cat.Hom.ext (finFamFunEqOpJoin_assoc C)
  left_unit C := Cat.Hom.ext (finFamFunEqOpJoin_left_unit C)
  right_unit C := Cat.Hom.ext (finFamFunEqOpJoin_right_unit C)

end StrictMonads

end Papers.arxiv_2504_19389
