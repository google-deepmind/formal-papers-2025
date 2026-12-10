/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Cofree
public import Papers.arxiv_2510_22886.Play
public import Mathlib.Data.Finset.Prod

/-! # Monomorphisms, epimorphisms and factorization through the image -/

@[expose] public section

namespace Papers.arxiv_2510_22886

open CategoryTheory
universe u

open Classical in
/-- Synchronize two copies of a game over positions with equal images. -/
noncomputable abbrev pairedGame {G H : Game.{u}} (f : G ⟶ H) : Game.{u} where
  Position := {p : G.Position × G.Position // f.fn p.1 = f.fn p.2}
  options p := ((G.options p.val.1) ×ˢ (G.options p.val.2)).subtype (fun q => f.fn q.1 = f.fn q.2)
  finiteTime := ⟨fun p => G.finiteTime.false ⟨fun n => (p.val n).val.1, fun n =>
    (Finset.mem_product.mp (Finset.mem_subtype.mp (p.property n))).1⟩⟩

theorem paired_move {G H : Game.{u}} (f : G ⟶ H) (p q : (pairedGame f).Position) :
    q ∈ (pairedGame f).options p ↔ q.val.1 ∈ G.options p.val.1 ∧ q.val.2 ∈ G.options p.val.2 := by
  classical
  exact Finset.mem_subtype.trans Finset.mem_product

/-- Projection onto the first of two synchronized positions. -/
noncomputable def pairedLeft {G H : Game.{u}} (f : G ⟶ H) : pairedGame f ⟶ G where
  fn p := p.val.1
  preserve p q h := ((paired_move f p q).mp h).1
  liftMove p x hx := by
    have hi := f.preserve _ _ hx
    rw [p.property] at hi
    obtain ⟨y, hy, e⟩ := f.liftMove p.val.2 _ hi
    exact ⟨⟨(x, y), e.symm⟩, (paired_move f _ _).mpr ⟨hx, hy⟩, rfl⟩

/-- Projection onto the second of two synchronized positions. -/
noncomputable def pairedRight {G H : Game.{u}} (f : G ⟶ H) : pairedGame f ⟶ G where
  fn p := p.val.2
  preserve p q h := ((paired_move f p q).mp h).2
  liftMove p y hy := by
    have hi := f.preserve _ _ hy
    rw [← p.property] at hi
    obtain ⟨x, hx, e⟩ := f.liftMove p.val.1 _ hi
    exact ⟨⟨(x, y), e⟩, (paired_move f _ _).mpr ⟨hx, hy⟩, rfl⟩

/-- Proposition B.18. Monomorphisms are exactly the injective maps. -/
theorem mono_iff_injective {G H : Game.{u}} (f : G ⟶ H) : Mono f ↔ Function.Injective f.fn := by
  constructor
  · intro hm x y e
    have h : pairedLeft f ≫ f = pairedRight f ≫ f := GameHom.ext (funext Subtype.property)
    let p : (pairedGame f).Position := ⟨(x, y), e⟩
    exact congrArg (fun g : pairedGame f ⟶ G => g.fn p) ((cancel_mono f).mp h)
  · intro hi
    exact ⟨fun g k h => GameHom.ext (funext (fun x => hi (congrArg (fun t => t.fn x) h)))⟩

/-- Epimorphisms are exactly the surjective maps. -/
theorem epi_iff_surjective {G H : Game.{u}} (f : G ⟶ H) : Epi f ↔ Function.Surjective f.fn := by
  classical
  constructor
  · intro he
    let a (y : H.Position) : ULift.{u} Bool := ⟨decide (y ∈ Set.range f.fn)⟩
    let b (_ : H.Position) : ULift.{u} Bool := ⟨true⟩
    have h : f ≫ cofreeLift H a = f ≫ cofreeLift H b := by
      apply (cofreeEquiv G _).symm.injective
      apply ConcreteCategory.hom_ext
      intro x
      change (decorate H a (f.fn x)).label = (decorate H b (f.fn x)).label
      simp [a, b]
    have e := (cancel_epi f).mp h
    intro y
    have k := congrArg (fun j : H ⟶ cofreeGame (ULift.{u} Bool) => (j.fn y).val.label.down) e
    change (decorate H a y).label.down = (decorate H b y).label.down at k
    simpa [a, b] using k
  · intro hs
    exact ⟨fun g k h => GameHom.ext (funext (fun y => by
      obtain ⟨x, rfl⟩ := hs y
      exact congrArg (fun t => t.fn x) h))⟩

/-- A bijective game morphism has a game-morphism inverse. -/
noncomputable def isoOfBijective {G H : Game.{u}} (f : G ⟶ H) (hf : Function.Bijective f.fn) :
    G ≅ H := by
  let e := Equiv.ofBijective f.fn hf
  let g : H ⟶ G :=
    { fn := e.symm
      preserve := fun x y h => by
        have hy : y ∈ H.options (f.fn (e.symm x)) := by
          change y ∈ H.options (e (e.symm x))
          rwa [e.apply_symm_apply]
        obtain ⟨z, hz, he⟩ := f.liftMove (e.symm x) y hy
        rwa [e.symm_apply_eq.mpr he.symm]
      liftMove := fun x y h => ⟨e y, by
        have hy := f.preserve _ _ h
        change e y ∈ H.options (e (e.symm x)) at hy
        rwa [e.apply_symm_apply] at hy, e.symm_apply_apply y⟩ }
  exact ⟨f, g, GameHom.ext (funext e.left_inv), GameHom.ext (funext e.right_inv)⟩

/-- The canonical inclusion of the image of a monomorphism, as in B.18(3). -/
noncomputable def monoImageIso {G H : Game.{u}} (f : G ⟶ H) [Mono f] :
    G ≅ restrictGame H _ (range_isSubgame f) :=
  isoOfBijective (restrictRange (range_isSubgame f) f (fun x => Set.mem_range_self x))
    ⟨fun _ _ e => (mono_iff_injective f).mp inferInstance (congrArg Subtype.val e), by
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩⟩

theorem monoImageIso_fac {G H : Game.{u}} (f : G ⟶ H) [Mono f] :
    (monoImageIso f).hom ≫ subgameInclusion (range_isSubgame f) = f := rfl

/-- A morphism factors through its range as a surjection followed by an inclusion. -/
theorem imageFactorization {G H : Game.{u}} (f : G ⟶ H) :
    ∃ (I : Game.{u}) (e : G ⟶ I) (m : I ⟶ H), Epi e ∧ Mono m ∧ e ≫ m = f := by
  let h := range_isSubgame f
  let e := restrictRange h f (fun x => Set.mem_range_self x)
  let m := subgameInclusion h
  refine ⟨_, e, m, (epi_iff_surjective e).mpr ?_, (mono_iff_injective m).mpr Subtype.val_injective,
    rfl⟩
  rintro ⟨y, x, rfl⟩
  exact ⟨x, rfl⟩

end Papers.arxiv_2510_22886
