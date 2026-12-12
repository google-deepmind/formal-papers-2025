/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Closed

/-! # Selective addition and its outcome monoid -/

public section

namespace Papers.arxiv_2510_22886

open CategoryTheory
universe u

open Classical in
/-- Example 4.3. Either player can move in one component or in both. -/
noncomputable abbrev selectiveSum (G H : Game.{u}) : Game.{u} where
  Position := G.Position × H.Position
  options p := (conwaySum G H).options p ∪ ((G.options p.fst) ×ˢ (H.options p.snd))
  finiteTime := (wellFounded_iff_isEmpty_descending_chain (r := fun q p : G.Position × H.Position =>
    q ∈ (conwaySum G H).options p ∪ ((G.options p.fst) ×ˢ (H.options p.snd)))).mp (by
    apply Subrelation.wf _ (measure
      (fun p : G.Position × H.Position => G.height p.fst + H.height p.snd)).wf
    intro q p h
    -- The measure relation compares the sums of the two heights.
    change G.height q.fst + H.height q.snd < G.height p.fst + H.height p.snd
    rcases Finset.mem_union.mp h with h | h
    · rcases (sum_move _ _ _ _).mp h with ⟨hl, e⟩ | ⟨e, hr⟩
      · rw [e]
        exact Nat.add_lt_add_right (G.height_decreases hl) _
      · rw [e]
        exact Nat.add_lt_add_left (H.height_decreases hr) _
    · obtain ⟨hl, hr⟩ := Finset.mem_product.mp h
      exact Nat.add_lt_add_of_lt_of_le (G.height_decreases hl) (H.height_decreases hr).le)

open Classical in
theorem selective_move (G H : Game.{u}) (p q : G.Position × H.Position) :
    q ∈ (selectiveSum G H).options p ↔
      ((q.fst ∈ G.options p.fst ∧ q.snd = p.snd) ∨ (q.fst = p.fst ∧ q.snd ∈ H.options p.snd)) ∨
      (q.fst ∈ G.options p.fst ∧ q.snd ∈ H.options p.snd) :=
  Finset.mem_union.trans (or_congr (sum_move _ _ _ _) Finset.mem_product)

open Classical in
/-- Selective addition on game morphisms. -/
@[expose] def selectiveMap {G G' H H' : Game.{u}} (f : GameHom G G') (g : GameHom H H') :
    GameHom (selectiveSum G H) (selectiveSum G' H') where
  fn p := (f.fn p.fst, g.fn p.snd)
  preserve p q h := by
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_left _ ((conwayMap f g).preserve p q h)
    · obtain ⟨hf, hg⟩ := Finset.mem_product.mp h
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨f.preserve _ _ hf, g.preserve _ _ hg⟩)
  liftMove p q h := by
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨z, hz, rfl⟩ := (conwayMap f g).liftMove p q h
      exact ⟨z, Finset.mem_union_left _ hz, rfl⟩
    · obtain ⟨hf, hg⟩ := Finset.mem_product.mp h
      obtain ⟨x, hx, ex⟩ := f.liftMove _ _ hf
      obtain ⟨y, hy, ey⟩ := g.liftMove _ _ hg
      exact ⟨(x, y), Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hx, hy⟩), Prod.ext ex ey⟩

/-- The monoidal structure for selective addition. -/
noncomputable abbrev selectiveMonoidal : MonoidalCategory Game.{u} where
  tensorObj := selectiveSum
  whiskerLeft G _ _ f := selectiveMap (𝟙 G) f
  whiskerRight f H := selectiveMap f (𝟙 H)
  tensorHom := selectiveMap
  tensorUnit := zeroGame
  associator G H K := moveIso (Equiv.prodAssoc _ _ _) (fun p q => by
    rw [selective_move (selectiveSum G H) K, selective_move G (selectiveSum H K),
      selective_move G H, selective_move H K]
    simp only [Equiv.prodAssoc_apply, Prod.ext_iff]
    tauto)
  leftUnitor G := moveIso (Equiv.punitProd G.Position) (fun p q => by
    rw [selective_move]
    simp [zeroGame])
  rightUnitor G := moveIso (Equiv.prodPUnit G.Position) (fun p q => by
    rw [selective_move]
    simp [zeroGame])
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

attribute [local instance] selectiveMonoidal

/-- Symmetry of selective sum. -/
noncomputable abbrev selectiveSymmetric : SymmetricCategory Game.{u} where
  braiding G H := moveIso (Equiv.prodComm _ _) (fun p q => by
    -- The braiding swaps the two positions of a selective sum.
    change q ∈ (selectiveSum G H).options p ↔ q.swap ∈ (selectiveSum H G).options p.swap
    rw [selective_move G H, selective_move H G]
    simp only [Prod.snd_swap, Prod.fst_swap]
    tauto)
  braiding_naturality_right := by intros; rfl
  braiding_naturality_left := by intros; rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

/-- The position functor carries the component pair to itself. -/
noncomputable abbrev selectiveLax : positions.{u}.LaxMonoidal where
  ε := 𝟙 _
  μ _ _ := 𝟙 _
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl

attribute [local instance] selectiveLax

/-- Closedness of selective addition. -/
noncomputable abbrev selectiveClosed : MonoidalClosed Game.{u} :=
  closedOfProductLift (fun _ => Iso.refl _)

theorem outcome_true_iff (G : Game.{u}) (x) : previousWins.eval G x = true ↔
    ∀ y ∈ G.options x, previousWins.eval G y ≠ true := by
  classical
  dsimp only [previousWins, algebraValue]
  rw [G.fold_eq _ x]
  simp only [decide_eq_true_eq, Finset.mem_image, not_exists, not_and]

theorem exists_winning_move (G : Game.{u}) (x) (h : previousWins.eval G x ≠ true) :
    ∃ y ∈ G.options x, previousWins.eval G y = true := by
  classical
  by_contra! no
  exact h ((outcome_true_iff G x).mpr no)

/-- For selective addition, outcome P means that both components are P. -/
theorem selective_outcome (G H : Game.{u}) (x : G.Position) (y : H.Position) :
    previousWins.eval (selectiveSum G H) (x, y) =
      (previousWins.eval G x && previousWins.eval H y) := by
  classical
  symm
  let p (z : G.Position × H.Position) := previousWins.eval G z.fst && previousWins.eval H z.snd
  apply congrFun ((selectiveSum G H).fold_unique (fun s => decide (true ∉ s)) p ?_) (x, y)
  intro (x, y)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Finset.mem_image, not_exists, not_and]
  simp only [p, Bool.and_eq_true]
  constructor
  · rintro ⟨hx, hy⟩ ⟨a, b⟩ hab ⟨ha, hb⟩
    rcases (selective_move G H (x, y) (a, b)).mp hab with (⟨hm, _⟩ | ⟨_, hm⟩) | ⟨hm, _⟩
    · exact (outcome_true_iff _ _).mp hx _ hm ha
    · exact (outcome_true_iff _ _).mp hy _ hm hb
    · exact (outcome_true_iff _ _).mp hx _ hm ha
  · intro h
    by_cases hx : previousWins.eval G x = true <;> by_cases hy : previousWins.eval H y = true
    · exact ⟨hx, hy⟩
    · obtain ⟨b, hb, hwin⟩ := exists_winning_move _ _ hy
      exact False.elim (h (x, b)
        ((selective_move G H (x, y) (x, b)).mpr (Or.inl (Or.inr ⟨rfl, hb⟩))) ⟨hx, hwin⟩)
    · obtain ⟨a, ha, hwin⟩ := exists_winning_move _ _ hx
      exact False.elim (h (a, y)
        ((selective_move G H (x, y) (a, y)).mpr (Or.inl (Or.inl ⟨ha, rfl⟩))) ⟨hwin, hy⟩)
    · obtain ⟨a, ha, hwa⟩ := exists_winning_move _ _ hx
      obtain ⟨b, hb, hwb⟩ := exists_winning_move _ _ hy
      exact False.elim (h (a, b)
        ((selective_move G H (x, y) (a, b)).mpr (Or.inr ⟨ha, hb⟩)) ⟨hwa, hwb⟩)

/-- The two outcome labels, with conjunction as their product. -/
@[ext] structure SelectiveOutcome where
  /-- True denotes outcome P. -/
  isP : Bool

instance : CommMonoid SelectiveOutcome where
  one := ⟨true⟩
  mul a b := ⟨a.isP && b.isP⟩
  one_mul a := SelectiveOutcome.ext (Bool.true_and _)
  mul_one a := SelectiveOutcome.ext (Bool.and_true _)
  mul_assoc a b c := SelectiveOutcome.ext (Bool.and_assoc ..)
  mul_comm a b := SelectiveOutcome.ext (Bool.and_comm ..)

/-- Outcome itself is an informative and decomposable unital value for selective sum. -/
noncomputable def selectiveDecomposition : Decomposition previousWins.{0} SelectiveOutcome where
  value.eval G x := ⟨previousWins.eval G x⟩
  value.natural f x := congrArg _ (previousWins.natural f x)
  readout := SelectiveOutcome.isP
  informative _ _ := rfl
  decomposable G H x y := SelectiveOutcome.ext (selective_outcome G H x y)

theorem selective_unital : selectiveDecomposition.Unital := by
  apply SelectiveOutcome.ext
  exact (outcome_true_iff zeroGame _).mpr (by simp [zeroGame])

/-- Example 4.15. The selective outcome quotient is the two-element meet monoid. -/
noncomputable def selectiveBoutonEquiv :
    (boutonCon previousWins.{0}).Quotient ≃* SelectiveOutcome := by
  let f := selectiveDecomposition.terminalHom selective_unital
  have rel (x y) : boutonCon previousWins x y ↔ f x = f y := by
    constructor
    · intro h
      apply SelectiveOutcome.ext
      exact (show previousWins.eval hfGame x = previousWins.eval hfGame y by
        simpa using h 1 1)
    · intro e l r
      exact congrArg SelectiveOutcome.isP (show f (l * x * r) = f (l * y * r) by simp [e])
  let c := boutonCon previousWins.{0}
  let q := c.lift f (fun _ _ h => (rel _ _).mp h)
  apply MulEquiv.ofBijective q
  constructor
  · intro a b
    obtain ⟨x, rfl⟩ := c.mk'_surjective a
    obtain ⟨y, rfl⟩ := c.mk'_surjective b
    exact fun h => c.eq.mpr ((rel _ _).mpr h)
  · rintro ⟨p⟩
    let n := if p then 0 else 1
    refine ⟨c.mk' (toMiniature nimHeap n), SelectiveOutcome.ext ?_⟩
    -- The quotient map reads the outcome at the collapsed heap.
    change previousWins.eval hfGame ((collapse nimHeap).fn n) = p
    rw [previousWins.natural, previousWins_eq, grundy_nimHeap]
    cases p <;> rfl

/-- Example 4.11. The recursive option rule for selective addition in the terminal game. -/
theorem selectiveSum_miniature_options (x y z : miniature.{u}) :
    z ∈ hfOptions (x * y) ↔
      ∃ a b : miniature.{u},
        (((a ∈ hfOptions x ∧ b = y) ∨ (a = x ∧ b ∈ hfOptions y)) ∨
        (a ∈ hfOptions x ∧ b ∈ hfOptions y)) ∧ a * b = z := by
  let f := collapse (selectiveSum hfGame.{u} hfGame)
  -- Multiplication in the miniature monoid collapses the selective sum.
  change z ∈ hfGame.options (f.fn (x, y)) ↔ _
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hm, e⟩ := f.liftMove _ _ h
    exact ⟨a, b, (selective_move _ _ _ _).mp hm, e⟩
  · rintro ⟨a, b, hm, rfl⟩
    exact f.preserve _ _ ((selective_move _ _ _ _).mpr hm)

end Papers.arxiv_2510_22886
