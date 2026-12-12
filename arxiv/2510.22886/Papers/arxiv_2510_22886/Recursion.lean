/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Values

/-! # Hylomorphisms, initial algebras and terminal recursive coalgebras -/

public section

namespace Papers.arxiv_2510_22886

open CategoryTheory Endofunctor
universe v u w
variable {C : Type u} [Category.{v} C] {F : C ⥤ C}

/-- Definition 3.4. A coalgebra-to-algebra morphism. -/
@[expose] def IsHylo (X : Coalgebra F) (A : Algebra F) (f : X.V ⟶ A.a) : Prop :=
  f = X.str ≫ F.map f ≫ A.str

/-- Definition 3.5 for an arbitrary endofunctor. -/
@[expose] def IsRecursive (X : Coalgebra F) : Prop := ∀ A : Algebra F, ∃! f, IsHylo X A f

theorem hylo_pre {X Y : Coalgebra F} {A : Algebra F} (k : Y ⟶ X) {f : X.V ⟶ A.a}
    (h : IsHylo X A f) : IsHylo Y A (k.f ≫ f) := by
  dsimp [IsHylo] at *
  conv_lhs => rw [h]
  rw [F.map_comp, ← Category.assoc k.f, ← k.h, Category.assoc, Category.assoc]

theorem hylo_post {X : Coalgebra F} {A B : Algebra F} (k : A ⟶ B) {f : X.V ⟶ A.a}
    (h : IsHylo X A f) : IsHylo X B (f ≫ k.f) := by
  dsimp [IsHylo] at *
  conv_lhs => rw [h]
  rw [F.map_comp, Category.assoc, Category.assoc, ← k.h, Category.assoc]

/-- Appendix C.1. The identity is the hylomorphism precisely for a section. -/
theorem hylo_id_iff (a : C) (θ : a ⟶ F.obj a) (α : F.obj a ⟶ a) :
    IsHylo (⟨a, θ⟩ : Coalgebra F) (⟨a, α⟩ : Algebra F) (𝟙 a) ↔ θ ≫ α = 𝟙 a := by
  simp [IsHylo, eq_comm]

/-- Reverse the structure isomorphism of an initial algebra. -/
@[expose] noncomputable def reverseInitial (A : Algebra F) (h : Limits.IsInitial A) : Coalgebra F :=
  letI := Algebra.Initial.str_isIso h
  ⟨A.a, inv A.str⟩

theorem reverseInitial_recursive (A : Algebra F) (h : Limits.IsInitial A) :
    IsRecursive (reverseInitial A h) := by
  let _ := Algebra.Initial.str_isIso h
  intro B
  have prop (f : A.a ⟶ B.a) : IsHylo (reverseInitial A h) B f ↔ F.map f ≫ B.str = A.str ≫ f := by
    dsimp only [IsHylo, reverseInitial]
    rw [← cancel_epi A.str, IsIso.hom_inv_id_assoc]
    exact eq_comm
  refine ⟨(h.to B).f, (prop _).mpr (h.to B).h, fun f hf => ?_⟩
  exact congrArg (fun k : A ⟶ B => k.f) (h.hom_ext (⟨f, (prop f).mp hf⟩ : A ⟶ B) (h.to B))

/-- Proposition 3.7. The reverse initial algebra is terminal amongst recursive coalgebras. -/
noncomputable def reverseInitialTerminal (A : Algebra F) (h : Limits.IsInitial A) :
    Limits.IsTerminal (C := ObjectProperty.FullSubcategory (C := Coalgebra F) IsRecursive)
      (⟨reverseInitial A h, reverseInitial_recursive A h⟩) := by
  letI := Algebra.Initial.str_isIso h
  have prop (X : Coalgebra F) (f : X.V ⟶ A.a) :
      IsHylo X A f ↔ X.str ≫ F.map f = f ≫ inv A.str := by
    rw [← cancel_mono A.str]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact eq_comm
  apply Limits.IsTerminal.ofUniqueHom (fun X => ObjectProperty.homMk
    (⟨(X.property A).exists.choose, (prop _ _).mp (X.property A).exists.choose_spec⟩ :
      X.obj ⟶ reverseInitial A h))
  intro X f
  apply ObjectProperty.hom_ext
  apply Coalgebra.Hom.ext
  exact (X.property A).unique ((prop _ _).mpr f.hom.h) (X.property A).exists.choose_spec

/-- The finite-powerset algebra on hereditarily finite sets. -/
noncomputable abbrev hfAlgebra : Algebra finitePowerset.{u} :=
  ⟨ULift.{u} ℕ, ↾hfOptions.symm⟩

/-- Proposition 3.31, the initial-algebra universal property. -/
noncomputable def hfInitial : Limits.IsInitial hfAlgebra.{u} := by
  classical
  refine Limits.IsInitial.ofUniqueHom (fun A => (⟨↾(hfGame.fold (fun s => A.str s)), ?_⟩ :
    hfAlgebra ⟶ A)) ?_
  · apply ConcreteCategory.hom_ext
    intro (s : Finset (ULift ℕ))
    have e := hfGame.fold_eq (fun s => A.str s) (hfOptions.symm s)
    dsimp only [hfGame] at e
    rw [Equiv.apply_symm_apply] at e
    exact e.symm
  · intro A f
    apply Algebra.Hom.ext
    apply ConcreteCategory.hom_ext
    intro x
    apply congrFun (hfGame.fold_unique (fun s => A.str s) _ ?_) x
    intro z
    have e := ConcreteCategory.congr_hom f.h (hfOptions z)
    -- The structure map of the finite-set algebra decodes a set of options.
    change _ = f.f (hfOptions.symm (hfOptions z)) at e
    rw [Equiv.symm_apply_apply] at e
    exact e.symm

/-- Lemma 3.36. Characterization of all families that respect game morphisms. -/
theorem natural_iff_algebra {B : Type w} (value : (G : Game.{u}) → G.Position → B) :
    (∀ (G H : Game.{u}) (f : GameHom G H) x, value H (f.fn x) = value G x) ↔
    (∃ (A : Type u) (a : Finset A → A) (g : A → B),
      ∀ G x, value G x = g (G.fold a x)) := by
  constructor
  · intro h
    exact ⟨_, hfOptions.symm, value hfGame, fun G x => (h _ _ (collapse G) x).symm⟩
  · rintro ⟨A, a, g, h⟩ G H f x
    exact ((h H _).trans (congrArg g ((algebraValue a).natural f x))).trans (h G x).symm

end Papers.arxiv_2510_22886
