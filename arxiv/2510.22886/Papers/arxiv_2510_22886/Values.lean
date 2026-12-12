/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Main
public import Mathlib.Combinatorics.Colex

/-! # Game values and the game of hereditarily finite sets -/

public section

namespace Papers.arxiv_2510_22886

open CategoryTheory
universe u v

/-- Definition 3.17, in components. -/
@[ext] structure GameValue (A : Type v) where
  /-- The value attached to a position of a given game. -/
  eval : (G : Game.{u}) → G.Position → A
  natural : ∀ {G H : Game.{u}} (f : GameHom G H) (x), eval H (f.fn x) = eval G x

open Classical in
/-- The recursion principle specialized to a game. -/
theorem Game.existsUnique_fold (G : Game.{u}) {A : Type v} (a : Finset A → A) :
    ∃! f : G.Position → A, ∀ x, f x = a ((G.options x).image f) :=
  unique_fold_of_wf G.options (wellFounded_iff_isEmpty_descending_chain.mpr G.finiteTime) a

/-- Evaluate an algebra by recursion over the moves. -/
@[expose]
noncomputable def Game.fold (G : Game.{u}) {A : Type v} (a : Finset A → A) : G.Position → A :=
  (G.existsUnique_fold a).exists.choose

open Classical in
theorem Game.fold_eq (G : Game.{u}) {A : Type v} (a : Finset A → A) (x) :
    G.fold a x = a ((G.options x).image (G.fold a)) :=
  (G.existsUnique_fold a).exists.choose_spec x

open Classical in
theorem Game.fold_unique (G : Game.{u}) {A : Type v} (a : Finset A → A) (f : G.Position → A)
    (h : ∀ x, f x = a ((G.options x).image f)) : f = G.fold a :=
  (G.existsUnique_fold a).unique h (G.fold_eq a)

/-- Proposition 3.18: evaluating an algebra gives a natural game value. -/
@[expose] noncomputable def algebraValue {A : Type v} (a : Finset A → A) : GameValue.{u} A where
  eval G := G.fold a
  natural {G H} f x := by
    classical
    apply congrFun (G.fold_unique a (H.fold a ∘ f.fn) ?_) x
    intro t
    change H.fold a (f.fn t) = _
    rw [H.fold_eq, ← f.image_options, Finset.image_image]

open Classical in
/-- Algebra homomorphisms commute with evaluation. -/
theorem fold_fusion {A B : Type v} (a : Finset A → A) (b : Finset B → B) (h : A → B)
    (comm : ∀ s, h (a s) = b (s.image h)) (G : Game.{u}) : h ∘ G.fold a = G.fold b := by
  apply G.fold_unique
  intro x
  change h (G.fold a x) = _
  rw [G.fold_eq, comm, Finset.image_image]

/-- Ackermann coding of hereditarily finite sets, lifted to the universe of positions. -/
@[expose] def hfOptions : ULift.{u} ℕ ≃ Finset (ULift.{u} ℕ) :=
  Equiv.ulift.trans (Finset.equivBitIndices.trans Equiv.ulift.symm.finsetCongr)

/-- An option in the membership game is a set bit of the Ackermann code. -/
theorem mem_hfOptions_iff {x y : ULift.{u} ℕ} :
    y ∈ hfOptions x ↔ y.down ∈ x.down.bitIndices := by
  -- The lifted equivalence maps the finite set of set-bit indices along ULift.up.
  change y ∈ x.down.bitIndices.toFinset.map Equiv.ulift.symm.toEmbedding ↔ _
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h
    exact List.mem_toFinset.mp hi
  · intro h
    exact Finset.mem_map.mpr ⟨y.down, List.mem_toFinset.mpr h, by cases y; rfl⟩

/-- An option has strictly smaller Ackermann code. -/
theorem hfOption_lt {x y : ULift.{u} ℕ} (h : y ∈ hfOptions x) : y.down < x.down :=
  y.down.lt_two_pow_self.trans_le (Nat.two_pow_le_of_mem_bitIndices (mem_hfOptions_iff.mp h))

/-- The finite membership graph of hereditarily finite sets. -/
abbrev hfGame : Game.{u} where
  Position := ULift.{u} ℕ
  options := hfOptions
  finiteTime := (wellFounded_iff_isEmpty_descending_chain (r := fun y x => y ∈ hfOptions x)).mp (by
    apply Subrelation.wf (r := fun y x : ULift.{u} ℕ => y.down < x.down) _ (measure ULift.down).wf
    intro y x hy
    exact hfOption_lt hy)

open Classical in
/-- A graph homomorphism commuting with successor sets, in the sense of Definition 3.12. -/
@[expose]
def ofImage {G H : Game.{u}} (f : G.Position → H.Position)
    (h : ∀ x, (G.options x).image f =
      H.options (f x)) : GameHom G H where
  fn := f
  preserve x y hy := by
    rw [← h]
    exact Finset.mem_image_of_mem f hy
  liftMove x z hz := by
    rw [← h, Finset.mem_image] at hz
    exact hz

/-- The unique recursive collapse map. -/
@[expose] noncomputable def collapse (G : Game.{u}) : GameHom G hfGame.{u} :=
  ofImage (G.fold hfOptions.symm) (fun x => by
    change _ = hfOptions (G.fold hfOptions.symm x)
    rw [G.fold_eq, Equiv.apply_symm_apply])

/-- Proposition 3.31: the membership game is terminal. -/
noncomputable def hfTerminal : Limits.IsTerminal hfGame.{u} :=
  Limits.IsTerminal.ofUniqueHom collapse (fun G f => by
    apply GameHom.ext
    apply G.fold_unique
    intro x
    exact hfOptions.injective (by
      rw [Equiv.apply_symm_apply]
      exact (f.image_options x).symm))

/-- A natural game value is determined by its evaluation on the terminal game. -/
theorem value_eq_terminal {A : Type v} (v : GameValue.{u} A) (G : Game.{u}) (x) :
    v.eval G x = v.eval hfGame ((collapse G).fn x) := (v.natural (collapse G) x).symm

/-- Lemma 3.36 and Remark 3.38. Game values are arbitrary functions on the terminal game. -/
noncomputable def terminalValueEquiv (A : Type v) : GameValue.{u} A ≃ (ℕ → A) where
  toFun v n := v.eval hfGame ⟨n⟩
  invFun f :=
    { eval := fun G x => f ((collapse G).fn x).down
      natural := fun {G H} g x =>
        congrArg (fun k : G ⟶ hfGame => f (k.fn x).down)
          (hfTerminal.hom_ext (g ≫ collapse H) (collapse G)) }
  left_inv v := by
    apply GameValue.ext
    funext G x
    exact v.natural (collapse G) x
  right_inv f := by
    funext n
    exact congrArg (fun k : hfGame ⟶ hfGame => f (k.fn ⟨n⟩).down)
      (hfTerminal.hom_ext (collapse _) (𝟙 _))

end Papers.arxiv_2510_22886
