/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Cofree
public import Mathlib.Data.Finset.Prod

/-! # Monomorphisms, epimorphisms and factorization through the image -/

public section

namespace Papers.arxiv_2510_22886

open CategoryTheory
universe u

open Classical in
/-- Synchronize two copies of a game over positions with equal images. -/
noncomputable abbrev pairedGame {G H : Game.{u}} (f : G ⟶ H) : Game.{u} where
  Position := {p : G.Position × G.Position // f.fn p.fst = f.fn p.snd}
  options p :=
    ((G.options p.val.fst) ×ˢ (G.options p.val.snd)).subtype
      (fun q => f.fn q.fst = f.fn q.snd)
  finiteTime := ⟨fun p => G.finiteTime.false ⟨fun n => (p.val n).val.fst, fun n =>
    (Finset.mem_product.mp (Finset.mem_subtype.mp (p.property n))).left⟩⟩

theorem paired_move {G H : Game.{u}} (f : G ⟶ H) (p q : (pairedGame f).Position) :
    q ∈ (pairedGame f).options p ↔
      q.val.fst ∈ G.options p.val.fst ∧ q.val.snd ∈ G.options p.val.snd := by
  classical
  exact Finset.mem_subtype.trans Finset.mem_product

/-- Projection onto the first of two synchronized positions. -/
noncomputable def pairedLeft {G H : Game.{u}} (f : G ⟶ H) : pairedGame f ⟶ G where
  fn p := p.val.fst
  preserve p q h := ((paired_move f p q).mp h).left
  liftMove p x hx := by
    have hi := f.preserve _ _ hx
    rw [p.property] at hi
    obtain ⟨y, hy, e⟩ := f.liftMove p.val.snd _ hi
    exact ⟨⟨(x, y), e.symm⟩, (paired_move f _ _).mpr ⟨hx, hy⟩, rfl⟩

/-- Projection onto the second of two synchronized positions. -/
noncomputable def pairedRight {G H : Game.{u}} (f : G ⟶ H) : pairedGame f ⟶ G where
  fn p := p.val.snd
  preserve p q h := ((paired_move f p q).mp h).right
  liftMove p y hy := by
    have hi := f.preserve _ _ hy
    rw [← p.property] at hi
    obtain ⟨x, hx, e⟩ := f.liftMove p.val.fst _ hi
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
      -- Under the cofree adjunction the two composites read the labels at the image of x.
      change (decorate H a (f.fn x)).label = (decorate H b (f.fn x)).label
      simp [a, b]
    have e := (cancel_epi f).mp h
    intro y
    have k := congrArg (fun j : H ⟶ cofreeGame (ULift.{u} Bool) => (j.fn y).val.label.down) e
    -- Evaluation at y now compares the root labels of the two decorations.
    change (decorate H a y).label.down = (decorate H b y).label.down at k
    simpa [a, b] using k
  · intro hs
    exact ⟨fun g k h => GameHom.ext (funext (fun y => by
      obtain ⟨x, rfl⟩ := hs y
      exact congrArg (fun t => t.fn x) h))⟩

/-- A bijective game morphism has a game-morphism inverse. -/
@[expose]
noncomputable def isoOfBijective {G H : Game.{u}} (f : G ⟶ H) (hf : Function.Bijective f.fn) :
    G ≅ H := by
  let e := Equiv.ofBijective f.fn hf
  have rightInv (x) : f.fn (e.symm x) = x := e.apply_symm_apply x
  let g : H ⟶ G :=
    { fn := e.symm
      preserve := fun x y h => by
        have hy : y ∈ H.options (f.fn (e.symm x)) := by
          rwa [rightInv x]
        obtain ⟨z, hz, he⟩ := f.liftMove (e.symm x) y hy
        rwa [e.symm_apply_eq.mpr he.symm]
      liftMove := fun x y h => ⟨e y, by
        have hy := f.preserve _ _ h
        rwa [rightInv x] at hy, e.symm_apply_apply y⟩ }
  exact ⟨f, g, GameHom.ext (funext e.left_inv), GameHom.ext (funext e.right_inv)⟩

/-- The canonical inclusion of the image of a monomorphism, as in B.18(3). -/
@[expose]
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
