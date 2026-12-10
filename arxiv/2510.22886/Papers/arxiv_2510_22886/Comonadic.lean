/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Images
public import Mathlib.CategoryTheory.Monad.Comonadicity

/-! # Comonadicity of the position functor -/

@[expose] public section

namespace Papers.arxiv_2510_22886

open CategoryTheory Limits
universe u

instance : positions.{u}.ReflectsIsomorphisms where
  reflects {_ _} f hf := (isoOfBijective f ((isIso_iff_bijective _).mp hf)).isIso_hom

instance : HasCoreflexiveEqualizers Game.{u} where
  has_eq {_ _} f g _ := HasLimit.mk (gameEqualizer f g)

/-- A common retraction makes the ordinary set equalizer closed under moves. -/
theorem coreflexive_closed {G H : Game.{u}} (f g : G ⟶ H) [IsCoreflexivePair f g] :
    IsSubgame G {x | f.fn x = g.fn x} := by
  intro x hx y hy
  change f.fn x = g.fn x at hx
  have hm := g.preserve _ _ hy
  rw [← hx] at hm
  obtain ⟨z, _, e⟩ := f.liftMove x _ hm
  let r := commonRetraction f g
  have hf (t) : r.fn (f.fn t) = t :=
    congrArg (fun j : G ⟶ G => j.fn t) (left_comp_retraction f g)
  have hg (t) : r.fn (g.fn t) = t :=
    congrArg (fun j : G ⟶ G => j.fn t) (right_comp_retraction f g)
  have hzy := congrArg r.fn e
  rw [hf, hg] at hzy
  exact hzy ▸ e

instance : Comonad.PreservesLimitOfIsCoreflexivePair positions.{u} where
  out {G H} f g _ := by
    let S : Set G.Position := {x | f.fn x = g.fn x}
    let k : restrictGame G _ (interior_subgame G S) ⟶ G := subgameInclusion _
    have e : k ≫ f = k ≫ g := GameHom.ext (funext (fun x => interior_subset G S x.property))
    apply preservesLimit_of_preserves_limit_cone (gameEqualizer f g).isLimit
    refine (isLimitMapConeForkEquiv positions e).symm ?_
    refine Fork.IsLimit.mk _ (fun s => ↾(fun x => ⟨s.ι x, ?_⟩)) (fun _ => rfl) ?_
    · apply (le_interior (coreflexive_closed f g)).mpr (Set.Subset.rfl)
      exact ConcreteCategory.congr_hom s.condition x
    · intro s m h
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      change (m x).val = s.ι x
      exact types_congr_hom h x

/-- Proposition B.23. Beck's coreflexive equalizer criterion applies to the cofree adjunction. -/
noncomputable abbrev positionsComonadic : ComonadicLeftAdjoint positions.{u} :=
  Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms cofreeAdjunction

end Papers.arxiv_2510_22886
