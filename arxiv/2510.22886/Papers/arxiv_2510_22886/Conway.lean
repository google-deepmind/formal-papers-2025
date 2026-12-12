/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Play
public import Papers.arxiv_2510_22886.Bouton

/-! # The symmetric monoidal structure of disjunctive sum -/

public section

namespace Papers.arxiv_2510_22886

open CategoryTheory
universe u

/-- A game with one position and no legal moves. -/
abbrev zeroGame : Game.{u} where
  Position := PUnit
  options _ := ∅
  finiteTime := ⟨fun p => Finset.notMem_empty _ (p.property 0)⟩

theorem sum_move (G H : Game.{u}) (p q : G.Position × H.Position) :
    q ∈ (conwaySum G H).options p ↔
      (q.fst ∈ G.options p.fst ∧ q.snd = p.snd) ∨ (q.fst = p.fst ∧ q.snd ∈ H.options p.snd) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp [conwaySum, eq_comm, and_comm]

/-- A bijection preserving and reflecting the one-step move relation is a game isomorphism. -/
@[expose] def moveIso {G H : Game.{u}} (e : G.Position ≃ H.Position)
    (h : ∀ p q, q ∈ G.options p ↔ e q ∈ H.options (e p)) : G ≅ H where
  hom := ⟨e, fun p q => (h p q).mp, fun p y hy => ⟨e.symm y,
    (h p _).mpr (by simpa using hy), e.apply_symm_apply _⟩⟩
  inv := ⟨e.symm, fun p q hq => (h _ _).mpr (by simpa using hq), fun p y hy =>
    ⟨e y, by simpa using (h _ _).mp hy, e.symm_apply_apply _⟩⟩
  hom_inv_id := GameHom.ext (funext e.left_inv)
  inv_hom_id := GameHom.ext (funext e.right_inv)

/-- Disjunctive sum on morphisms. -/
@[expose] def conwayMap {G G' H H' : Game.{u}} (f : GameHom G G') (g : GameHom H H') :
    GameHom (conwaySum G H) (conwaySum G' H') where
  fn p := (f.fn p.fst, g.fn p.snd)
  preserve p q h := (sum_move _ _ _ _).mpr (by
    rcases (sum_move _ _ _ _).mp h with ⟨h, e⟩ | ⟨e, h⟩
    · exact Or.inl ⟨f.preserve _ _ h, congrArg g.fn e⟩
    · exact Or.inr ⟨congrArg f.fn e, g.preserve _ _ h⟩)
  liftMove p q h := by
    obtain ⟨a, b⟩ := q
    rcases (sum_move _ _ _ _).mp h with ⟨h, rfl⟩ | ⟨rfl, h⟩
    · obtain ⟨t, ht, rfl⟩ := f.liftMove _ _ h
      exact ⟨(t, p.snd), (sum_move _ _ _ _).mpr (Or.inl ⟨ht, rfl⟩), rfl⟩
    · obtain ⟨t, ht, rfl⟩ := g.liftMove _ _ h
      exact ⟨(p.fst, t), (sum_move _ _ _ _).mpr (Or.inr ⟨rfl, ht⟩), rfl⟩

/-- Proposition 4.2, the monoidal structure. -/
noncomputable abbrev conwayMonoidal : MonoidalCategory Game.{u} where
  tensorObj := conwaySum
  whiskerLeft G _ _ f := conwayMap (𝟙 G) f
  whiskerRight f H := conwayMap f (𝟙 H)
  tensorHom := conwayMap
  tensorUnit := zeroGame
  associator G H K := moveIso (Equiv.prodAssoc _ _ _) (fun p q => by
    rw [sum_move (conwaySum G H) K, sum_move G (conwaySum H K), sum_move G H, sum_move H K]
    simp only [Equiv.prodAssoc_apply, Prod.ext_iff]
    tauto)
  leftUnitor G := moveIso (Equiv.punitProd G.Position) (fun p q => by
    rw [sum_move]
    simp [zeroGame])
  rightUnitor G := moveIso (Equiv.prodPUnit G.Position) (fun p q => by
    rw [sum_move]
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

attribute [local instance] conwayMonoidal

/-- Proposition 4.2, symmetry of disjunctive sum. -/
noncomputable abbrev conwaySymmetric : SymmetricCategory Game.{u} where
  braiding G H := moveIso (Equiv.prodComm _ _) (fun p q => by
    -- The braiding swaps the two positions of a Conway sum.
    change q ∈ (conwaySum G H).options p ↔ q.swap ∈ (conwaySum H G).options p.swap
    rw [sum_move G H, sum_move H G]
    simp only [Prod.snd_swap, Prod.fst_swap]
    tauto)
  braiding_naturality_right := by intros; rfl
  braiding_naturality_left := by intros; rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

/-- The position functor carries the component pair to itself. -/
noncomputable abbrev conwayLax : positions.{u}.LaxMonoidal where
  ε := 𝟙 _
  μ _ _ := 𝟙 _
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl

end Papers.arxiv_2510_22886
