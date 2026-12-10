/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Images
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs

/-! # The subobject classifier of games -/

@[expose] public section

namespace Papers.arxiv_2510_22886

open CategoryTheory Limits
universe u

/-- The Boolean label at the root of a cofree game position. -/
abbrev rootTruth (x : (cofreeGame (ULift.{u} Bool)).Position) : Bool := x.val.label.down

/-- Rule for a single root in Definition B.24. -/
def truthStep (x : (cofreeGame (ULift.{u} Bool)).Position) : Prop :=
  rootTruth x = true → ∀ y ∈ (cofreeGame _).options x, rootTruth y = true

/-- Impose the truth rule at each accessible position. -/
noncomputable abbrev omegaGame : Game.{u} :=
  restrictGame (cofreeGame (ULift.{u} Bool)) _ (interior_subgame _ {x | truthStep x})

/-- Read the root of a truth-closed tree. -/
abbrev observesTrue (x : omegaGame.{u}.Position) : Prop := rootTruth x.val = true

theorem truth_subgame : IsSubgame omegaGame.{u} {x | observesTrue x} := by
  intro x hx y hy
  exact (interior_subset _ _ x.property) hx y.val ((restrict_move _ _ _).mp hy)

/-- The unique characteristic morphism of a subgame. -/
noncomputable def classifierMap {G : Game.{u}} {S : Set G.Position} (hs : IsSubgame G S) :
    G ⟶ omegaGame.{u} := by
  classical
  let l (x : G.Position) : ULift.{u} Bool := ⟨decide (x ∈ S)⟩
  let f := cofreeLift G l
  refine restrictRange _ f (fun x =>
    (le_interior (range_isSubgame f)).mpr ?_ (Set.mem_range_self x))
  rintro _ ⟨z, rfl⟩
  intro hz t ht
  obtain ⟨y, hy, rfl⟩ := f.liftMove _ _ ht
  change (decorate G l y).label.down = true
  change (decorate G l z).label.down = true at hz
  rw [decorate_label] at hz ⊢
  exact decide_eq_true (hs (of_decide_eq_true hz) hy)

@[simp] theorem classifier_observe {G : Game.{u}} {S : Set G.Position} (hs : IsSubgame G S) (x) :
    observesTrue ((classifierMap hs).fn x) ↔ x ∈ S := by
  classical
  change (decorate G (fun y => (⟨decide (y ∈ S)⟩ : ULift Bool)) x).label.down = true ↔ _
  simp

theorem omega_hom_ext {G : Game.{u}} {f g : G ⟶ omegaGame} (h : ∀ x,
    observesTrue (f.fn x) ↔ observesTrue (g.fn x)) : f = g := by
  let j : omegaGame.{u} ⟶ cofreeGame (ULift Bool) := subgameInclusion _
  have e : f ≫ j = g ≫ j := by
    apply (cofreeEquiv G _).symm.injective
    apply ConcreteCategory.hom_ext
    intro x
    apply ULift.ext
    exact Bool.eq_iff_iff.mpr (h x)
  exact GameHom.ext (funext (fun x => Subtype.ext
    (congrArg (fun k : G ⟶ cofreeGame (ULift Bool) => k.fn x) e)))

/-- The truth arrow labels every position of the terminal game true. -/
noncomputable def gameTruth : hfGame.{u} ⟶ omegaGame.{u} :=
  classifierMap (S := Set.univ) (fun _ _ _ _ => Set.mem_univ _)

theorem observes_gameTruth (x : hfGame.{u}.Position) : observesTrue (gameTruth.fn x) :=
  (classifier_observe _ _).mpr (Set.mem_univ x)

theorem factors_truth_iff {G : Game.{u}} (f : G ⟶ omegaGame) :
    f = hfTerminal.from G ≫ gameTruth ↔ ∀ x, observesTrue (f.fn x) :=
  ⟨fun e _ => e ▸ observes_gameTruth _, fun h =>
    omega_hom_ext (fun x => ⟨fun _ => observes_gameTruth _, fun _ => h x⟩)⟩

/-- A mono is isomorphic to the subgame on its image. -/
noncomputable def monoRangeIso {G H : Game.{u}} (m : G ⟶ H) [Mono m] :
    G ≅ restrictGame H _ (range_isSubgame m) := by
  let e := restrictRange (range_isSubgame m) m (fun x => Set.mem_range_self x)
  have bij : Function.Bijective e.fn := ⟨fun _ _ h =>
    (mono_iff_injective m).mp inferInstance (congrArg Subtype.val h), by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩⟩
  exact isoOfBijective e bij

/-- Existence in the pullback square for a monomorphism. -/
noncomputable def monoRangeLift {G H W : Game.{u}} (m : G ⟶ H) [Mono m] (f : W ⟶ H)
    (hf : ∀ x, f.fn x ∈ Set.range m.fn) : W ⟶ G :=
  restrictRange _ f hf ≫ (monoRangeIso m).inv

theorem monoRangeLift_fac {G H W : Game.{u}} (m : G ⟶ H) [Mono m] (f : W ⟶ H)
    (hf : ∀ x, f.fn x ∈ Set.range m.fn) : monoRangeLift m f hf ≫ m = f := by
  let i := monoRangeIso m
  change (_ ≫ i.inv) ≫ (i.hom ≫ subgameInclusion _) = _
  rw [Category.assoc, i.inv_hom_id_assoc]
  rfl

theorem classifier_pullback {G H : Game.{u}} (m : G ⟶ H) [Mono m] :
    IsPullback m (hfTerminal.from G) (classifierMap (range_isSubgame m)) gameTruth := by
  let χ := classifierMap (range_isSubgame m)
  have w : m ≫ χ = hfTerminal.from G ≫ gameTruth := (factors_truth_iff _).mpr
    (fun x => (classifier_observe (range_isSubgame m) _).mpr (Set.mem_range_self x))
  have labels (s : PullbackCone χ gameTruth) (x : s.pt.Position) : s.fst.fn x ∈ Set.range m.fn := by
    apply (classifier_observe (range_isSubgame m) _).mp
    change observesTrue ((s.fst ≫ χ).fn x)
    rw [s.condition]
    exact observes_gameTruth _
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => monoRangeLift m s.fst (labels s))
    (fun s => monoRangeLift_fac _ _ _) (fun _ => hfTerminal.hom_ext _ _) ?_⟩⟩
  intro s k h _
  exact (cancel_mono m).mp (h.trans (monoRangeLift_fac _ _ _).symm)

theorem classifier_unique {G H : Game.{u}} (m : G ⟶ H) (χ : H ⟶ omegaGame)
    (pb : IsPullback m (hfTerminal.from G) χ gameTruth) :
    χ = classifierMap (range_isSubgame m) := by
  let S := χ.fn ⁻¹' {x | observesTrue x}
  let hs : IsSubgame H S := preimage_isSubgame χ truth_subgame
  let j : restrictGame H S hs ⟶ H := subgameInclusion hs
  have w : j ≫ χ = hfTerminal.from _ ≫ gameTruth := (factors_truth_iff _).mpr (fun x => x.property)
  apply omega_hom_ext
  intro x
  rw [classifier_observe]
  constructor
  · intro hx
    let t : (restrictGame H S hs).Position := ⟨x, hx⟩
    exact ⟨_, congrArg (fun k : restrictGame H S hs ⟶ H => k.fn t) (pb.lift_fst j _ w)⟩
  · rintro ⟨y, rfl⟩
    exact (factors_truth_iff _).mp pb.w y

/-- Proposition B.26. The truth-closed labelled sets classify all monomorphisms. -/
noncomputable def gameClassifier : Subobject.Classifier Game.{u} :=
  Subobject.Classifier.mkOfTerminalΩ₀ _ hfTerminal _ gameTruth
    (fun m _ => classifierMap (range_isSubgame m)) classifier_pullback
    (fun m _ => classifier_unique m)

instance : HasSubobjectClassifier Game.{u} := ⟨⟨gameClassifier⟩⟩

/-- The lifting property in the epi–mono orthogonal factorization of Corollary B.19. -/
theorem epi_mono_orthogonal {A B X Y : Game.{u}} (e : A ⟶ B) [Epi e] (m : X ⟶ Y) [Mono m]
    (a : A ⟶ X) (b : B ⟶ Y) (sq : e ≫ b = a ≫ m) :
    ∃! d : B ⟶ X, e ≫ d = a ∧ d ≫ m = b := by
  have cover (y : B.Position) : b.fn y ∈ Set.range m.fn := by
    obtain ⟨x, rfl⟩ := (epi_iff_surjective e).mp inferInstance y
    exact ⟨a.fn x, congrArg (fun k : A ⟶ Y => k.fn x) sq.symm⟩
  let d := monoRangeLift m b cover
  have h : d ≫ m = b := monoRangeLift_fac m b cover
  exact ⟨d, ⟨(cancel_mono m).mp (by rw [Category.assoc, h, sq]), h⟩,
    fun g hg => (cancel_mono m).mp (hg.2.trans h.symm)⟩

end Papers.arxiv_2510_22886
