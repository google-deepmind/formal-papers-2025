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

public import Papers.arxiv_2504_19389.CartesianMonadLift

/-!
# Strict 2-Functor Embedding `Cat.{u, u} → InternalCategory (Type u)`

Formalization of the strict 2-functor embedding `Cat.{u, u}` into internal categories in `Type u`
needed for Appendix B Corollary 2176 (`directories.tex` lines 2176–2178) from Owen Lynch and
Markus Lohmayer, *"Directories: A Convenient and Well-Behaved Formalism for Hierarchical
Organization in Categorical Systems Theory"* (`arXiv:2504.19389v2`).

## Main declarations

* `catToInternalCategory`, `catToInternalCategory_compGeneralized_apply`: internal category
  `C ← CatMor C → C` in `Type u` associated to `C : Cat.{u, u}`.
* `catHomToInternalFunctor`, `catHom₂ToInternalNatTrans`, `catToInternalCat`: strict 2-functor
  embedding `Cat.{u, u}` into `InternalCategory (Type u)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Bicategory
  ConcreteCategory

universe v u

section CatToInternal

private lemma catMor_id_comp {C : Cat.{u, u}} {x₁ x₂ y₂ : C} (heq : x₁ = x₂) (ψ : x₂ ⟶ y₂) :
    (⟨x₁, y₂, 𝟙 x₁ ≫ eqToHom heq ≫ ψ⟩ : CatMor C) = ⟨x₂, y₂, ψ⟩ := by
  subst heq; simp

private lemma catMor_comp_id {C : Cat.{u, u}} {x₁ y₁ x₂ : C} (heq : y₁ = x₂) (φ : x₁ ⟶ y₁) :
    (⟨x₁, x₂, φ ≫ eqToHom heq ≫ 𝟙 x₂⟩ : CatMor C) = ⟨x₁, y₁, φ⟩ := by
  subst heq; simp

private lemma catMor_assoc_ptwise {C : Cat.{u, u}}
    (m₁ m₂ m₃ : CatMor C) (e₁ : m₁.2.1 = m₂.1) (e₂ : m₂.2.1 = m₃.1) :
    (⟨m₁.1, m₃.2.1,
        (m₁.2.2 ≫ eqToHom e₁ ≫ m₂.2.2) ≫ eqToHom e₂ ≫ m₃.2.2⟩ : CatMor C) =
      ⟨m₁.1, m₃.2.1,
        m₁.2.2 ≫ eqToHom e₁ ≫ (m₂.2.2 ≫ eqToHom e₂ ≫ m₃.2.2)⟩ := by
  rcases m₁ with ⟨x₁, y₁, φ⟩
  rcases m₂ with ⟨x₂, y₂, ψ⟩
  rcases m₃ with ⟨x₃, y₃, χ⟩
  dsimp at e₁ e₂
  subst e₁ e₂
  simp

private lemma catMor_comp_congrL {C : Cat.{u, u}} {a b c d : C}
    (m₁ : CatMor C) (f₁ : a ⟶ b) (g : c ⟶ d) (hc : m₁.2.1 = c) (hm1 : m₁ = ⟨a, b, f₁⟩)
    (e : b = c) :
    (⟨m₁.1, d, m₁.2.2 ≫ eqToHom hc ≫ g⟩ : CatMor C) = ⟨a, d, f₁ ≫ eqToHom e ≫ g⟩ := by
  subst hm1; rfl

private lemma catMor_comp_congrR {C : Cat.{u, u}} {a b c d : C}
    (m₁ : CatMor C) (f : a ⟶ b) (g₁ : c ⟶ d) (hc : b = m₁.1) (hm1 : m₁ = ⟨c, d, g₁⟩)
    (e : b = c) :
    (⟨a, m₁.2.1, f ≫ eqToHom hc ≫ m₁.2.2⟩ : CatMor C) = ⟨a, d, f ≫ eqToHom e ≫ g₁⟩ := by
  subst hm1; rfl

/-- Internal category in `Type u` associated to `C : Cat.{u, u}` with object type `C` and morphism
type `CatMor C`. -/
@[expose] noncomputable def catToInternalCategory (C : Cat.{u, u}) : InternalCategory (Type u) where
  obj := C
  mor := CatMor C
  compDom := Types.PullbackObj (↾CatMor.tgt : CatMor C ⟶ C) (↾CatMor.src : CatMor C ⟶ C)
  src := ↾CatMor.src
  tgt := ↾CatMor.tgt
  idMor := ↾fun X : C ↦ ⟨X, X, 𝟙 X⟩
  fst := ↾fun q ↦ q.1.1
  snd := ↾fun q ↦ q.1.2
  isPullback := catMorIsPullback C
  compMor := ↾fun q ↦ ⟨q.1.1.1, q.1.2.2.1, q.1.1.2.2 ≫ eqToHom q.2 ≫ q.1.2.2.2⟩
  id_src := rfl
  id_tgt := rfl
  comp_src := rfl
  comp_tgt := rfl
  id_comp_mor := by
    let pb := catMorIsPullback C
    let sMap : (C : Type u) ⟶ CatMor C := ↾fun Z : C ↦ ⟨Z, Z, 𝟙 Z⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨X, Y, f⟩
    have hw : (↾CatMor.src ≫ sMap) ≫ ↾CatMor.tgt = 𝟙 (CatMor C) ≫ ↾CatMor.src := rfl
    have hf1 := catMorLift_fst_apply (↾CatMor.src ≫ sMap) (𝟙 (CatMor C)) hw ⟨X, Y, f⟩
    have hf2 := catMorLift_snd_apply (↾CatMor.src ≫ sMap) (𝟙 (CatMor C)) hw ⟨X, Y, f⟩
    rw [types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply] at hf1
    rw [types_id_apply] at hf2
    rcases hq : pb.lift (↾CatMor.src ≫ sMap) (𝟙 (CatMor C)) hw ⟨X, Y, f⟩ with ⟨⟨m₁, m₂⟩, hm⟩
    rw [hq] at hf1 hf2
    change ((pb.lift (↾CatMor.src ≫ sMap) (𝟙 (CatMor C)) hw ≫
        ↾fun q : Types.PullbackObj (↾CatMor.tgt : CatMor C ⟶ C) (↾CatMor.src) ↦
          (⟨q.1.1.1, q.1.2.2.1, q.1.1.2.2 ≫ eqToHom q.2 ≫ q.1.2.2.2⟩ : CatMor C)) ⟨X, Y, f⟩) =
      ⟨X, Y, f⟩
    rw [types_comp_apply, hq, TypeCat.ofHom_apply]
    dsimp at hf1 hf2 hm
    subst hf1 hf2
    exact catMor_id_comp hm f
  comp_id_mor := by
    let pb := catMorIsPullback C
    let sMap : (C : Type u) ⟶ CatMor C := ↾fun Z : C ↦ ⟨Z, Z, 𝟙 Z⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨X, Y, f⟩
    have hw : 𝟙 (CatMor C) ≫ ↾CatMor.tgt = (↾CatMor.tgt ≫ sMap) ≫ ↾CatMor.src := rfl
    have hf1 := catMorLift_fst_apply (𝟙 (CatMor C)) (↾CatMor.tgt ≫ sMap) hw ⟨X, Y, f⟩
    have hf2 := catMorLift_snd_apply (𝟙 (CatMor C)) (↾CatMor.tgt ≫ sMap) hw ⟨X, Y, f⟩
    rw [types_id_apply] at hf1
    rw [types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply] at hf2
    rcases hq : pb.lift (𝟙 (CatMor C)) (↾CatMor.tgt ≫ sMap) hw ⟨X, Y, f⟩ with ⟨⟨m₁, m₂⟩, hm⟩
    rw [hq] at hf1 hf2
    change ((pb.lift (𝟙 (CatMor C)) (↾CatMor.tgt ≫ sMap) hw ≫
        ↾fun q : Types.PullbackObj (↾CatMor.tgt : CatMor C ⟶ C) (↾CatMor.src) ↦
          (⟨q.1.1.1, q.1.2.2.1, q.1.1.2.2 ≫ eqToHom q.2 ≫ q.1.2.2.2⟩ : CatMor C)) ⟨X, Y, f⟩) =
      ⟨X, Y, f⟩
    rw [types_comp_apply, hq, TypeCat.ofHom_apply]
    dsimp at hf1 hf2 hm
    subst hf1 hf2
    exact catMor_comp_id hm f
  assoc_mor {W} f g h hfg hgh := by
    let pb := catMorIsPullback C
    let mMor : Types.PullbackObj (↾CatMor.tgt : CatMor C ⟶ C) (↾CatMor.src) ⟶ CatMor C :=
      ↾fun q ↦ ⟨q.1.1.1, q.1.2.2.1, q.1.1.2.2 ≫ eqToHom q.2 ≫ q.1.2.2.2⟩
    have lift_eval : ∀ (u v : W ⟶ CatMor C)
        (huv : u ≫ (↾CatMor.tgt : CatMor C ⟶ C) = v ≫ ↾CatMor.src) (w : W),
        (pb.lift u v huv ≫ mMor) w =
          ⟨(u w).1, (v w).2.1, (u w).2.2 ≫ eqToHom (catMorCond_apply huv w) ≫ (v w).2.2⟩ := by
      intro u v huv w
      have h1 := catMorLift_fst_apply u v huv w
      have h2 := catMorLift_snd_apply u v huv w
      rw [types_comp_apply, TypeCat.ofHom_apply]
      rcases hq : pb.lift u v huv w with ⟨⟨m₁, m₂⟩, hm⟩
      rw [hq] at h1 h2; dsimp at h1 h2; subst h1 h2; rfl
    have hL_w : (pb.lift f g hfg ≫ mMor) ≫ ↾CatMor.tgt = h ≫ ↾CatMor.src := by
      have hsnd : pb.lift f g hfg ≫ ↾(fun q ↦ q.1.2) = g := IsPullback.lift_snd _ _ _ _
      rw [Category.assoc, show mMor ≫ ↾CatMor.tgt = (↾fun q ↦ q.1.2) ≫ ↾CatMor.tgt from rfl,
        ← Category.assoc, hsnd, hgh]
    have hR_w : f ≫ ↾CatMor.tgt = (pb.lift g h hgh ≫ mMor) ≫ ↾CatMor.src := by
      have hfst : pb.lift g h hgh ≫ ↾(fun q ↦ q.1.1) = g := IsPullback.lift_fst _ _ _ _
      rw [Category.assoc, show mMor ≫ ↾CatMor.src = (↾fun q ↦ q.1.1) ≫ ↾CatMor.src from rfl,
        ← Category.assoc, hfst, hfg]
    apply ConcreteCategory.hom_ext
    intro w
    change (pb.lift (pb.lift f g hfg ≫ mMor) h hL_w ≫ mMor) w =
      (pb.lift f (pb.lift g h hgh ≫ mMor) hR_w ≫ mMor) w
    rw [lift_eval _ h hL_w w, lift_eval f _ hR_w w]
    have hLval := lift_eval f g hfg w
    have hRval := lift_eval g h hgh w
    have e1 : (f w).2.1 = (g w).1 := catMorCond_apply hfg w
    have e2 : (g w).2.1 = (h w).1 := catMorCond_apply hgh w
    have hlhs : (⟨((pb.lift f g hfg ≫ mMor) w).1, (h w).2.1,
        ((pb.lift f g hfg ≫ mMor) w).2.2 ≫ eqToHom (catMorCond_apply hL_w w) ≫ (h w).2.2⟩ :
        CatMor C) =
        ⟨(f w).1, (h w).2.1,
          ((f w).2.2 ≫ eqToHom e1 ≫ (g w).2.2) ≫ eqToHom e2 ≫ (h w).2.2⟩ :=
      catMor_comp_congrL ((pb.lift f g hfg ≫ mMor) w)
        ((f w).2.2 ≫ eqToHom e1 ≫ (g w).2.2) (h w).2.2 (catMorCond_apply hL_w w) hLval e2
    have hrhs : (⟨(f w).1, ((pb.lift g h hgh ≫ mMor) w).2.1,
        (f w).2.2 ≫ eqToHom (catMorCond_apply hR_w w) ≫ ((pb.lift g h hgh ≫ mMor) w).2.2⟩ :
        CatMor C) =
        ⟨(f w).1, (h w).2.1,
          (f w).2.2 ≫ eqToHom e1 ≫ ((g w).2.2 ≫ eqToHom e2 ≫ (h w).2.2)⟩ :=
      catMor_comp_congrR ((pb.lift g h hgh ≫ mMor) w)
        (f w).2.2 ((g w).2.2 ≫ eqToHom e2 ≫ (h w).2.2) (catMorCond_apply hR_w w) hRval e1
    exact hlhs.trans ((catMor_assoc_ptwise (f w) (g w) (h w) e1 e2).trans hrhs.symm)

/-- Evaluation of `(catToInternalCategory C).compGeneralized` at `w : W`. -/
lemma catToInternalCategory_compGeneralized_apply {C : Cat.{u, u}} {W : Type u}
    (u v : W ⟶ (catToInternalCategory C).mor)
    (huv : u ≫ (catToInternalCategory C).tgt = v ≫ (catToInternalCategory C).src) (w : W) :
    (catToInternalCategory C).compGeneralized u v huv w =
      ⟨((u w : CatMor C)).1, ((v w : CatMor C)).2.1,
        ((u w : CatMor C)).2.2 ≫
          eqToHom (catMorCond_apply (u := u) (v := v) huv w) ≫
          ((v w : CatMor C)).2.2⟩ := by
  let u' : W ⟶ CatMor C := u
  let v' : W ⟶ CatMor C := v
  have huv' : u' ≫ (↾CatMor.tgt : CatMor C ⟶ C) = v' ≫ ↾CatMor.src := huv
  rw [InternalCategory.compGeneralized_def, types_comp_apply]
  have h1 := catMorLift_fst_apply u' v' huv' w
  have h2 := catMorLift_snd_apply u' v' huv' w
  rcases hq : (catMorIsPullback C).lift u' v' huv' w with ⟨⟨m₁, m₂⟩, hm⟩
  have hLift : ((catToInternalCategory C).isPullback.lift u v huv w) = ⟨⟨m₁, m₂⟩, hm⟩ := hq
  rw [hLift]
  change (⟨m₁.1, m₂.2.1, m₁.2.2 ≫ eqToHom hm ≫ m₂.2.2⟩ : CatMor C) = _
  rw [hq] at h1 h2; dsimp at h1 h2; subst h1 h2; rfl

/-- Action of a functor `F : C ⟶ D` in `Cat.{u, u}` on `catToInternalCategory`. -/
@[expose] noncomputable def catHomToInternalFunctor {C D : Cat.{u, u}} (F : C ⟶ D) :
    InternalFunctor (catToInternalCategory C) (catToInternalCategory D) where
  obj := (↾(F.toFunctor.obj : C → D) : (catToInternalCategory C).obj ⟶
    (catToInternalCategory D).obj)
  map := (↾fun m : CatMor C ↦
    (⟨F.toFunctor.obj m.1, F.toFunctor.obj m.2.1, F.toFunctor.map m.2.2⟩ : CatMor D) :
    (catToInternalCategory C).mor ⟶ (catToInternalCategory D).mor)
  map_src := rfl
  map_tgt := rfl
  idMor_map := by
    apply ConcreteCategory.hom_ext
    intro (x : C)
    change (⟨F.toFunctor.obj x, F.toFunctor.obj x, F.toFunctor.map (𝟙 x)⟩ : CatMor D) =
      ⟨F.toFunctor.obj x, F.toFunctor.obj x, 𝟙 (F.toFunctor.obj x)⟩
    rw [F.toFunctor.map_id]
  compMor_map := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟨x₁, y₁, φ⟩, ⟨x₂, y₂, ψ⟩⟩, hq⟩
    have heq : y₁ = x₂ := hq; subst heq
    let EC := catToInternalCategory C
    let ED := catToInternalCategory D
    let fmor : EC.mor ⟶ ED.mor :=
      ↾fun m : CatMor C ↦
        (⟨F.toFunctor.obj m.1, F.toFunctor.obj m.2.1, F.toFunctor.map m.2.2⟩ : CatMor D)
    have hcond : (EC.fst ≫ fmor) ≫ ED.tgt = (EC.snd ≫ fmor) ≫ ED.src := by
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨m₁, m₂⟩, hm⟩
      exact congrArg F.toFunctor.obj hm
    let p₀ : EC.compDom :=
      (⟨(⟨x₁, y₁, φ⟩, ⟨y₁, y₂, ψ⟩), rfl⟩ :
        Types.PullbackObj (↾CatMor.tgt : CatMor C ⟶ C) (↾CatMor.src))
    have hcg := catToInternalCategory_compGeneralized_apply (C := D) (W := EC.compDom)
      (EC.fst ≫ fmor) (EC.snd ≫ fmor) hcond p₀
    change (EC.compMor ≫ fmor) p₀ = (ED.compGeneralized (EC.fst ≫ fmor) (EC.snd ≫ fmor) hcond) p₀
    rw [hcg]
    change (⟨F.toFunctor.obj x₁, F.toFunctor.obj y₂, F.toFunctor.map (φ ≫ 𝟙 y₁ ≫ ψ)⟩ : CatMor D) =
      ⟨F.toFunctor.obj x₁, F.toFunctor.obj y₂,
        F.toFunctor.map φ ≫ 𝟙 (F.toFunctor.obj y₁) ≫ F.toFunctor.map ψ⟩
    simp

@[simp]
theorem catHomToInternalFunctor_obj {C D : Cat.{u, u}} (F : C ⟶ D) :
    (catHomToInternalFunctor F).obj =
      (↾(F.toFunctor.obj : C → D) : (catToInternalCategory C).obj ⟶
        (catToInternalCategory D).obj) := rfl

@[simp]
theorem catHomToInternalFunctor_map {C D : Cat.{u, u}} (F : C ⟶ D) :
    (catHomToInternalFunctor F).map =
      (↾fun m : CatMor C ↦
        (⟨F.toFunctor.obj m.1, F.toFunctor.obj m.2.1, F.toFunctor.map m.2.2⟩ : CatMor D) :
        (catToInternalCategory C).mor ⟶ (catToInternalCategory D).mor) := rfl

/-- Action of a 2-cell `α : F ⟶ G` in `Cat.{u, u}` on `catHomToInternalFunctor`. -/
@[expose]
noncomputable def catHom₂ToInternalNatTrans {C D : Cat.{u, u}} {F G : C ⟶ D} (α : F ⟶ G) :
    InternalNatTrans (catHomToInternalFunctor F) (catHomToInternalFunctor G) where
  app := (↾fun X : C ↦ (⟨F.toFunctor.obj X, G.toFunctor.obj X, α.toNatTrans.app X⟩ : CatMor D) :
    (catToInternalCategory C).obj ⟶ (catToInternalCategory D).mor)
  app_src := rfl
  app_tgt := rfl
  naturality := by
    apply ConcreteCategory.hom_ext
    rintro ⟨X, Y, f⟩
    let appF : (catToInternalCategory C).obj ⟶ (catToInternalCategory D).mor :=
      (↾fun Z : C ↦ (⟨F.toFunctor.obj Z, G.toFunctor.obj Z, α.toNatTrans.app Z⟩ : CatMor D) :
        (catToInternalCategory C).obj ⟶ (catToInternalCategory D).mor)
    let u₁ : (catToInternalCategory C).mor ⟶ (catToInternalCategory D).mor :=
      (catToInternalCategory C).src ≫ appF
    let v₁ : (catToInternalCategory C).mor ⟶ (catToInternalCategory D).mor :=
      (catHomToInternalFunctor G).map
    let u₂ : (catToInternalCategory C).mor ⟶ (catToInternalCategory D).mor :=
      (catHomToInternalFunctor F).map
    let v₂ : (catToInternalCategory C).mor ⟶ (catToInternalCategory D).mor :=
      (catToInternalCategory C).tgt ≫ appF
    have h₁ : u₁ ≫ (catToInternalCategory D).tgt = v₁ ≫ (catToInternalCategory D).src := rfl
    have h₂ : u₂ ≫ (catToInternalCategory D).tgt = v₂ ≫ (catToInternalCategory D).src := rfl
    change (catToInternalCategory D).compGeneralized u₁ v₁ h₁ (⟨X, Y, f⟩ : CatMor C) =
      (catToInternalCategory D).compGeneralized u₂ v₂ h₂ (⟨X, Y, f⟩ : CatMor C)
    rw [catToInternalCategory_compGeneralized_apply (C := D) u₁ v₁ h₁ ⟨X, Y, f⟩,
      catToInternalCategory_compGeneralized_apply (C := D) u₂ v₂ h₂ ⟨X, Y, f⟩]
    change (⟨F.toFunctor.obj X, G.toFunctor.obj Y,
        α.toNatTrans.app X ≫ 𝟙 _ ≫ G.toFunctor.map f⟩ : CatMor D) =
      ⟨F.toFunctor.obj X, G.toFunctor.obj Y, F.toFunctor.map f ≫ 𝟙 _ ≫ α.toNatTrans.app Y⟩
    simp [α.toNatTrans.naturality f]

@[simp]
theorem catHom₂ToInternalNatTrans_app {C D : Cat.{u, u}} {F G : C ⟶ D} (α : F ⟶ G) :
    (catHom₂ToInternalNatTrans α).app =
      (↾fun X : C ↦ (⟨F.toFunctor.obj X, G.toFunctor.obj X, α.toNatTrans.app X⟩ : CatMor D) :
        (catToInternalCategory C).obj ⟶ (catToInternalCategory D).mor) := rfl

/-- Strict 2-functor `Cat.{u, u} → InternalCategory (Type u)` sending `C` to `C ← CatMor C → C`. -/
noncomputable def catToInternalCat :
    StrictPseudofunctor Cat.{u, u} (InternalCategory (Type u)) :=
  StrictPseudofunctor.mk''
    { obj C := catToInternalCategory C
      map F := ⟨catHomToInternalFunctor F⟩
      map₂ α := catHom₂ToInternalNatTrans α
      map_id C := InternalFunctorHom.ext (InternalFunctor.ext rfl
        (ConcreteCategory.hom_ext _ _ fun (m : CatMor C) ↦ by
          change (⟨m.1, m.2.1, m.2.2⟩ : CatMor C) = m
          cases m; rfl))
      map_comp {C D E} F G := InternalFunctorHom.ext (InternalFunctor.ext rfl
        (ConcreteCategory.hom_ext _ _ fun (m : CatMor C) ↦ by
          change (⟨G.toFunctor.obj (F.toFunctor.obj m.1),
              G.toFunctor.obj (F.toFunctor.obj m.2.1),
              G.toFunctor.map (F.toFunctor.map m.2.2)⟩ : CatMor E) =
            ⟨G.toFunctor.obj (F.toFunctor.obj m.1),
              G.toFunctor.obj (F.toFunctor.obj m.2.1),
              G.toFunctor.map (F.toFunctor.map m.2.2)⟩
          rfl))
      map₂_id _ := InternalNatTrans.ext (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
      map₂_comp {A B f g h} α β := InternalNatTrans.ext <| ConcreteCategory.hom_ext _ _
        fun (X : (catToInternalCategory A).obj) ↦ by
          have hcond : (catHom₂ToInternalNatTrans α).app ≫ (catToInternalCategory B).tgt =
              (catHom₂ToInternalNatTrans β).app ≫ (catToInternalCategory B).src :=
            ConcreteCategory.hom_ext _ _ fun (_ : (catToInternalCategory A).obj) ↦ rfl
          have hcg := catToInternalCategory_compGeneralized_apply (C := B)
            (W := (catToInternalCategory A).obj)
            (catHom₂ToInternalNatTrans α).app (catHom₂ToInternalNatTrans β).app hcond X
          change (⟨f.toFunctor.obj X, h.toFunctor.obj X, (α ≫ β).toNatTrans.app X⟩ : CatMor B) =
            (catToInternalCategory B).compGeneralized (catHom₂ToInternalNatTrans α).app
              (catHom₂ToInternalNatTrans β).app hcond X
          rw [hcg]
          change (⟨f.toFunctor.obj X, h.toFunctor.obj X, α.toNatTrans.app X ≫ β.toNatTrans.app X⟩ :
              CatMor B) =
            ⟨f.toFunctor.obj X, h.toFunctor.obj X,
              α.toNatTrans.app X ≫ eqToHom rfl ≫ β.toNatTrans.app X⟩
          rw [eqToHom_refl, Category.id_comp]
      map₂_whisker_left {C D E} F {G₁ G₂} α := by
        refine InternalNatTrans.ext ?_
        let wF : catToInternalCategory C ⟶ catToInternalCategory D := ⟨catHomToInternalFunctor F⟩
        let wG₁ : catToInternalCategory D ⟶ catToInternalCategory E :=
          ⟨catHomToInternalFunctor G₁⟩
        let wG₂ : catToInternalCategory D ⟶ catToInternalCategory E :=
          ⟨catHomToInternalFunctor G₂⟩
        let wFG₁ : catToInternalCategory C ⟶ catToInternalCategory E :=
          ⟨catHomToInternalFunctor (F ≫ G₁)⟩
        let wFG₂ : catToInternalCategory C ⟶ catToInternalCategory E :=
          ⟨catHomToInternalFunctor (F ≫ G₂)⟩
        have hL : wFG₁ = wF ≫ wG₁ :=
          InternalFunctorHom.ext (InternalFunctor.ext rfl
            (ConcreteCategory.hom_ext _ _ fun (m : CatMor C) ↦ rfl))
        have hR : wF ≫ wG₂ = wFG₂ :=
          InternalFunctorHom.ext (InternalFunctor.ext rfl
            (ConcreteCategory.hom_ext _ _ fun (m : CatMor C) ↦ rfl))
        let mα : wG₁ ⟶ wG₂ := catHom₂ToInternalNatTrans α
        have hconj := compGeneralized_id_conjR (catToInternalCategory E)
          (u := (wF ◁ mα).app) (s := (eqToHom hL).app) (t := (eqToHom hR).app)
          (ut := by rw [(wF ◁ mα).app_tgt, (eqToHom hR).app_src])
          (sut := by
            rw [(eqToHom hL).app_tgt, InternalCategory.compGeneralized_src, (wF ◁ mα).app_src])
          (by
            rw [InternalNatTrans.hom_eqToHom_app hL]
            change (wF ≫ wG₁).toInternalFunctor.obj ≫ (catToInternalCategory E).idMor = _
            rw [← (wF ◁ mα).app_src, Category.assoc])
          (by rw [InternalNatTrans.hom_eqToHom_app hR, ← (wF ◁ mα).app_tgt, Category.assoc])
        exact hconj.symm
      map₂_whisker_right {C D E p₁ p₂} α q := by
        refine InternalNatTrans.ext ?_
        let wp₁ : catToInternalCategory C ⟶ catToInternalCategory D :=
          ⟨catHomToInternalFunctor p₁⟩
        let wp₂ : catToInternalCategory C ⟶ catToInternalCategory D :=
          ⟨catHomToInternalFunctor p₂⟩
        let wq : catToInternalCategory D ⟶ catToInternalCategory E := ⟨catHomToInternalFunctor q⟩
        let wp₁q : catToInternalCategory C ⟶ catToInternalCategory E :=
          ⟨catHomToInternalFunctor (p₁ ≫ q)⟩
        let wp₂q : catToInternalCategory C ⟶ catToInternalCategory E :=
          ⟨catHomToInternalFunctor (p₂ ≫ q)⟩
        have hL : wp₁q = wp₁ ≫ wq :=
          InternalFunctorHom.ext (InternalFunctor.ext rfl
            (ConcreteCategory.hom_ext _ _ fun (m : CatMor C) ↦ rfl))
        have hR : wp₂ ≫ wq = wp₂q :=
          InternalFunctorHom.ext (InternalFunctor.ext rfl
            (ConcreteCategory.hom_ext _ _ fun (m : CatMor C) ↦ rfl))
        let mα : wp₁ ⟶ wp₂ := catHom₂ToInternalNatTrans α
        have hconj := compGeneralized_id_conjR (catToInternalCategory E)
          (u := (mα ▷ wq).app) (s := (eqToHom hL).app) (t := (eqToHom hR).app)
          (ut := by rw [(mα ▷ wq).app_tgt, (eqToHom hR).app_src])
          (sut := by
            rw [(eqToHom hL).app_tgt, InternalCategory.compGeneralized_src, (mα ▷ wq).app_src])
          (by
            rw [InternalNatTrans.hom_eqToHom_app hL]
            change (wp₁ ≫ wq).toInternalFunctor.obj ≫ (catToInternalCategory E).idMor = _
            rw [← (mα ▷ wq).app_src, Category.assoc])
          (by rw [InternalNatTrans.hom_eqToHom_app hR, ← (mα ▷ wq).app_tgt, Category.assoc])
        exact hconj.symm }

end CatToInternal

end Papers.arxiv_2504_19389
