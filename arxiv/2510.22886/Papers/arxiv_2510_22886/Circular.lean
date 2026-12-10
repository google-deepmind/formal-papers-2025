/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Selective
public import Mathlib.Order.Interval.Finset.Defs

/-! # The four-heap subgame of circular Nim on six heaps -/

@[expose] public section

namespace Papers.arxiv_2510_22886

open CategoryTheory

/-- Heaps are listed in their cyclic order. -/
abbrev SixHeaps := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- In CN(6,2) all changes are confined to one consecutive pair, including the wraparound. -/
def adjacentChanges : SixHeaps → SixHeaps → Prop
  | (a,b,c,d,e,f), (i,j,k,l,m,n) =>
    (k=c ∧ l=d ∧ m=e ∧ n=f) ∨ (i=a ∧ l=d ∧ m=e ∧ n=f) ∨
    (i=a ∧ j=b ∧ m=e ∧ n=f) ∨ (i=a ∧ j=b ∧ k=c ∧ n=f) ∨
    (i=a ∧ j=b ∧ k=c ∧ l=d) ∨ (j=b ∧ k=c ∧ l=d ∧ m=e)

private def totalStones : SixHeaps → ℕ
  | (a,b,c,d,e,f) => a+b+c+d+e+f

open Classical in
/-- Each legal move decreases heaps, changes the position, and has adjacent support. -/
noncomputable def circularOptions (p : SixHeaps) :=
  (Finset.Iic p).filter (fun q => q ≠ p ∧ adjacentChanges p q)

private theorem circular_move_iff (p q : SixHeaps) :
    q ∈ circularOptions p ↔ q ≤ p ∧ q ≠ p ∧ adjacentChanges p q := by
  classical
  exact Finset.mem_filter.trans (and_congr_left' Finset.mem_Iic)

/-- The circular game on six heaps with at most two consecutive heaps played. -/
noncomputable abbrev circularSix : Game.{0} where
  Position := SixHeaps
  options := circularOptions
  finiteTime :=
    (wellFounded_iff_isEmpty_descending_chain (r := fun q p => q ∈ circularOptions p)).mp (by
    apply Subrelation.wf (r := fun q p => totalStones q < totalStones p) _ (measure _).wf
    rintro ⟨i,j,k,l,m,n⟩ ⟨a,b,c,d,e,f⟩ h
    simp only [circularOptions, Finset.mem_filter, Finset.mem_Iic, Prod.le_def, ne_eq,
      Prod.mk.injEq] at h
    dsimp only [totalStones]
    omega)

/-- The nested sum in the circular Nim example. -/
noncomputable abbrev fourHeapSubgame :=
  conwaySum nimHeap (selectiveSum nimHeap (conwaySum nimHeap nimHeap))

/-- Insert empty heaps at sites two and six. -/
def insertZeros : fourHeapSubgame.Position → SixHeaps
  | (a,d,c,e) => (a,0,c,d,e,0)

theorem insert_move (p q : fourHeapSubgame.Position) :
    insertZeros q ∈ circularSix.options (insertZeros p) ↔ q ∈ fourHeapSubgame.options p := by
  obtain ⟨a,d,c,e⟩ := p
  obtain ⟨i,l,k,m⟩ := q
  change _ ∈ circularOptions _ ↔ _
  rw [circular_move_iff, sum_move, selective_move, sum_move]
  simp only [insertZeros, Prod.le_def, ne_eq, Prod.mk.injEq, adjacentChanges,
    nimHeap, Finset.mem_range]
  simp only [le_refl, and_true, true_and]
  omega

/-- Section 5.4.2 embeds the four ordered heaps into their places in the circle. -/
noncomputable def circularSubgame : fourHeapSubgame ⟶ circularSix where
  fn := insertZeros
  preserve p q := (insert_move p q).mpr
  liftMove p q h := by
    classical
    obtain ⟨a,d,c,e⟩ := p
    obtain ⟨i,j,k,l,m,n⟩ := q
    have hle := Finset.mem_Iic.mp (Finset.mem_filter.mp h).1
    obtain ⟨_, h₂, _, _, _, h₆⟩ := hle
    have e₂ : j = 0 := Nat.le_zero.mp h₂
    have e₆ : n = 0 := Nat.le_zero.mp h₆
    subst j n
    exact ⟨(i,l,k,m), (insert_move _ _).mp h, rfl⟩

instance : Mono circularSubgame := by
  apply (mono_iff_injective _).mpr
  rintro ⟨a,d,c,e⟩ ⟨i,l,k,m⟩ h
  simpa [circularSubgame, insertZeros, and_comm, and_left_comm] using h

end Papers.arxiv_2510_22886
