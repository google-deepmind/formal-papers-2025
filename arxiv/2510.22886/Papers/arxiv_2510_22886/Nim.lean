/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Conway

/-! # Bouton's theorem and the outcome Bouton monoid -/

public section

namespace Papers.arxiv_2510_22886

universe u

attribute [local instance] conwayMonoidal conwayLax

/-- Example 2.12. The game of a fixed number of heaps. -/
noncomputable abbrev manyHeaps : ℕ → Game.{0}
  | 0 => zeroGame
  | n + 1 => conwaySum nimHeap (manyHeaps n)

/-- The position with the specified heap sizes. -/
def heapPosition : (l : List ℕ) → (manyHeaps l.length).Position
  | [] => PUnit.unit
  | n :: l => (n, heapPosition l)

theorem grundy_zeroGame (p : zeroGame.{u}.Position) : grundy.eval zeroGame p = 0 := by
  dsimp only [grundy, algebraValue]
  rw [Game.fold_eq]
  exact mex_eq (by simp [zeroGame]) (by simp)

/-- Theorem 2.9. An arbitrary finite tuple of heaps is P iff its xor is zero. -/
theorem bouton_nim (l : List ℕ) :
    previousWins.eval (manyHeaps l.length) (heapPosition l) = decide (l.foldr Nat.xor 0 = 0) := by
  rw [previousWins_eq]
  suffices grundy.eval (manyHeaps l.length) (heapPosition l) = l.foldr Nat.xor 0 by rw [this]
  induction l with
  | nil => exact grundy_zeroGame _
  | cons n l ih =>
    exact (grundy_conwaySum nimHeap (manyHeaps l.length) n (heapPosition l)).trans
      (congrArg₂ Nat.xor (grundy_nimHeap n) ih)

/-- Natural numbers with bitwise xor as multiplication. -/
@[ext] structure NimNumber where
  /-- The underlying natural number. -/
  heap : ℕ

instance : CommMonoid NimNumber where
  mul a b := ⟨a.heap ^^^ b.heap⟩
  one := ⟨0⟩
  mul_assoc _ _ _ := NimNumber.ext (Nat.xor_assoc ..)
  one_mul _ := NimNumber.ext (Nat.zero_xor _)
  mul_one _ := NimNumber.ext (Nat.xor_zero _)
  mul_comm _ _ := NimNumber.ext (Nat.xor_comm ..)

/-- Grundy values form a decomposition of normal-play outcome. -/
noncomputable def grundyDecomposition : Decomposition previousWins.{0} NimNumber where
  value.eval G x := ⟨grundy.eval G x⟩
  value.natural f x := congrArg NimNumber.mk (grundy.natural f x)
  readout n := decide (n.heap = 0)
  informative G x := (previousWins_eq G x).symm
  decomposable G H x y := NimNumber.ext (grundy_conwaySum G H x y)

theorem grundy_unital : grundyDecomposition.Unital :=
  NimNumber.ext (grundy_zeroGame _)

/-- The Grundy homomorphism out of the miniature monoid. -/
noncomputable abbrev miniatureGrundy := grundyDecomposition.terminalHom grundy_unital

theorem miniatureGrundy_surjective : Function.Surjective miniatureGrundy := by
  intro n
  refine ⟨toMiniature nimHeap n.heap, NimNumber.ext ?_⟩
  exact (grundy.natural (collapse nimHeap) n.heap).trans (grundy_nimHeap _)

/-- Testing a state against a second copy distinguishes unequal Grundy numbers. -/
theorem outcome_context_iff (x y : miniature.{0}) :
    boutonCon previousWins x y ↔ miniatureGrundy x = miniatureGrundy y := by
  have readout (z : miniature.{0}) :
      previousWins.eval hfGame z = decide ((miniatureGrundy z).heap = 0) :=
    previousWins_eq hfGame z
  constructor
  · intro h
    have e := h 1 x
    simp only [one_mul, readout, map_mul] at e
    -- Multiplication of Nim numbers takes the xor of their heap sizes.
    change decide (_ ^^^ _ = 0) = decide (_ ^^^ _ = 0) at e
    have k : (miniatureGrundy y).heap ^^^ (miniatureGrundy x).heap = 0 := by
      simpa [Nat.xor_self] using e.symm
    have u := congrArg (fun n => n ^^^ (miniatureGrundy x).heap) k
    exact NimNumber.ext (by simpa [Nat.xor_assoc] using u.symm)
  · intro h a b
    simp only [readout, map_mul, h]

/-- Proposition 4.14. The canonical quotient for Conway sum and outcome is the xor monoid. -/
noncomputable def boutonNimEquiv : (boutonCon previousWins.{0}).Quotient ≃* NimNumber := by
  let c := boutonCon previousWins.{0}
  let q := c.lift miniatureGrundy (fun x y h => (outcome_context_iff x y).mp h)
  apply MulEquiv.ofBijective q
  constructor
  · intro a b
    obtain ⟨x, rfl⟩ := c.mk'_surjective a
    obtain ⟨y, rfl⟩ := c.mk'_surjective b
    exact fun h => c.eq.mpr ((outcome_context_iff x y).mpr h)
  · intro n
    obtain ⟨x, rfl⟩ := miniatureGrundy_surjective n
    exact ⟨c.mk' x, rfl⟩

/-- The uncorrected v3 comparison already fails for the concrete Conway/outcome pair. -/
theorem conway_noMinimum_v3 (B : Type) [Monoid B] (b : Decomposition previousWins.{0} B) :
    ¬ (∀ (D : Type) [Monoid D] (d : Decomposition previousWins D), Dominates d b) :=
  noMinimumWithoutUnitLaw b Bool.false_ne_true

/-- Example 4.11. The recursive option rule for Conway addition in the terminal game. -/
theorem conwaySum_miniature_options (x y z : miniature.{u}) :
    z ∈ hfOptions (x * y) ↔
      ∃ a b : miniature.{u},
        ((a ∈ hfOptions x ∧ b = y) ∨ (a = x ∧ b ∈ hfOptions y)) ∧ a * b = z := by
  let f := collapse (conwaySum hfGame.{u} hfGame)
  -- Multiplication in the miniature monoid collapses the Conway sum.
  change z ∈ hfGame.options (f.fn (x, y)) ↔ _
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hm, e⟩ := f.liftMove _ _ h
    exact ⟨a, b, (sum_move _ _ _ _).mp hm, e⟩
  · rintro ⟨a, b, hm, rfl⟩
    exact f.preserve _ _ ((sum_move _ _ _ _).mpr hm)

end Papers.arxiv_2510_22886
