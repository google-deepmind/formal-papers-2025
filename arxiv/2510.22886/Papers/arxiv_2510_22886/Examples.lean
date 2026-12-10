/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Selective

/-! # Examples of natural game values and adjoints to the nim move map -/

@[expose] public section

namespace Papers.arxiv_2510_22886

universe u

/-- The least upper bound of the successors incremented by one; the empty bound is zero. -/
def xem (s : Finset ℕ) : ℕ := s.sup Nat.succ

theorem xem_range : GaloisConnection xem Finset.range := by
  intro s n
  exact Finset.sup_le_iff.trans (by
    simp only [Finset.subset_iff, Finset.mem_range, Nat.succ_le_iff])

theorem xem_range_eq (n : ℕ) : xem (Finset.range n) = n := by
  apply le_antisymm ((xem_range _ _).mpr le_rfl)
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact Finset.le_sup (f := Nat.succ) (Finset.mem_range.mpr n.lt_succ_self)

/-- Example 3.21. The game has ended precisely at a position without followers. -/
noncomputable abbrev ended : GameValue.{u} Bool := algebraValue (fun s => decide (s = ∅))

theorem ended_iff (G : Game.{u}) (x) : ended.eval G x = true ↔ G.options x = ∅ := by
  have e := G.fold_eq (fun s : Finset Bool => decide (s = ∅)) x
  change G.fold (fun s : Finset Bool => decide (s = ∅)) x = true ↔ _
  rw [e]
  simp

/-- Example 3.22. Recurrence for the length of the longest play. -/
noncomputable abbrev birthday : GameValue.{u} ℕ := algebraValue xem

/-- Example 3.23. Terminal positions have outcome N in misère play. -/
noncomputable abbrev miserePrevious : GameValue.{u} Bool :=
  algebraValue (fun s => decide (s = {false}))

/-- Example 3.24. Even numbers encode P, odd numbers encode N. -/
def remotenessStep (s : Finset ℕ) : ℕ :=
  if h : (s.filter (fun n => n % 2 = 0)).Nonempty then
    (s.filter (fun n => n % 2 = 0)).min' h + 1
  else xem s

/-- Remoteness counts moves under fastest wins and slowest losses. -/
noncomputable abbrev remoteness : GameValue.{u} ℕ := algebraValue remotenessStep

theorem remotenessStep_singleton (n : ℕ) : remotenessStep {n} = n + 1 := by
  unfold remotenessStep
  split
  · rename_i h
    exact congrArg (· + 1) (Finset.mem_singleton.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1)
  · simp [xem]

/-- Example 2.7. Exactly one petal may be removed. -/
abbrev petals : Game.{0} where
  Position := ℕ
  options
    | 0 => ∅
    | n + 1 => {n}
  finiteTime := (wellFounded_iff_isEmpty_descending_chain (r := fun y x : ℕ =>
    y ∈ (match x with | 0 => ∅ | n + 1 => {n} : Finset ℕ))).1 (by
    apply Subrelation.wf (r := (· < ·)) _ Nat.lt_wfRel.wf
    intro y x h
    cases x <;> simp_all)

theorem remoteness_petals (n : ℕ) : remoteness.eval petals n = n := by
  symm
  apply congrFun (petals.fold_unique remotenessStep id ?_) n
  intro k
  cases k with
  | zero => simp [petals, remotenessStep, xem]
  | succ n => simpa [petals] using (remotenessStep_singleton n).symm

theorem outcome_petals (n : ℕ) : previousWins.eval petals n = decide (n % 2 = 0) := by
  symm
  apply congrFun (petals.fold_unique (fun s => decide (true ∉ s))
    (fun n => decide (n % 2 = 0)) ?_) n
  intro k
  cases k with
  | zero => simp [petals]
  | succ n =>
    apply Bool.eq_iff_iff.mpr
    simp [petals]
    omega

theorem birthday_heap (n : ℕ) : birthday.eval nimHeap n = n := by
  symm
  apply congrFun (nimHeap.fold_unique xem id ?_) n
  intro k
  let _ : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
  rw [Finset.image_id]
  exact (xem_range_eq k).symm

/-- Example 2.5. The legal moves subtract one, two or three. -/
def subtractionMoves (n : ℕ) : Finset ℕ := (Finset.range n).filter (fun m => n ≤ m + 3)

/-- Subtraction nim with subtraction set {1, 2, 3}. -/
abbrev subtractionGame : Game.{0} where
  Position := ℕ
  options := subtractionMoves
  finiteTime := (wellFounded_iff_isEmpty_descending_chain
    (r := fun y x => y ∈ subtractionMoves x)).1
    (Subrelation.wf (fun h => Finset.mem_range.mp (Finset.mem_filter.mp h).1) Nat.lt_wfRel.wf)

theorem subtraction_mod_four (k : ℕ) :
    k % 4 = 0 ↔ ∀ m ∈ subtractionMoves k, m % 4 ≠ 0 := by
  simp only [subtractionMoves, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hk m hm
    omega
  · intro h
    by_contra! hk
    apply h (k - k % 4) <;> omega

/-- Previous-player wins exactly at multiples of four. -/
theorem subtraction_outcome (n : ℕ) :
    previousWins.eval subtractionGame n = decide (n % 4 = 0) := by
  symm
  apply congrFun (subtractionGame.fold_unique (fun s => decide (true ∉ s))
    (fun n : ℕ => decide (n % 4 = 0)) ?_) n
  intro k
  change ℕ at k
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hk
    apply decide_eq_true
    intro hm
    let _ : DecidableEq Bool := fun a b => Classical.propDecidable (a = b)
    obtain ⟨m, hm, e⟩ := Finset.mem_image.mp hm
    exact (subtraction_mod_four k).mp (of_decide_eq_true hk) m hm (of_decide_eq_true e)
  · intro h
    apply decide_eq_true
    apply (subtraction_mod_four k).mpr
    intro m hm e
    apply of_decide_eq_true h
    let _ : DecidableEq Bool := fun a b => Classical.propDecidable (a = b)
    exact Finset.mem_image.mpr ⟨m, hm, decide_eq_true e⟩

/-- Every move strictly lowers the birthday. -/
theorem birthday_move {G : Game.{u}} {x y} (h : y ∈ G.options x) :
    birthday.eval G y < birthday.eval G x := by
  classical
  let _ : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
  change G.fold xem y < G.fold xem x
  rw [G.fold_eq xem x]
  exact Finset.le_sup (f := Nat.succ) (Finset.mem_image_of_mem (G.fold xem) h)

/-- Remark B.17. Reachability between game positions is antisymmetric. -/
theorem reach_antisymmetric (G : Game.{u}) {x y} (h : Reach G x y) (k : Reach G y x) : x = y := by
  have weak {s t} (p : Reach G s t) : s = t ∨ birthday.eval G t < birthday.eval G s := by
    induction p with
    | refl => exact Or.inl rfl
    | tail _ move ih =>
      exact Or.inr (lt_of_lt_of_le (birthday_move move)
        (ih.elim (fun e => le_of_eq (congrArg (birthday.eval G) e.symm)) Nat.le_of_lt))
  exact (weak h).elim id (fun a => (weak k).elim Eq.symm (fun b => False.elim (Nat.lt_asymm a b)))

/-- The von Neumann recursion for the collapse of a single heap (Example 3.35). -/
theorem collapse_heap_options (n : ℕ) :
    hfOptions ((collapse nimHeap).fn n) =
      (Finset.range n).image (collapse nimHeap).fn := by
  ext x
  simp only [Finset.mem_image]
  exact ⟨(collapse nimHeap).liftMove n x, fun ⟨y, hy, e⟩ =>
    e ▸ (collapse nimHeap).preserve n y hy⟩

/-- Example 2.6. Binary-exponent Nim has precisely these five moves at 10000. -/
theorem binary_heap_10000 : (hfOptions.{0} ⟨10000⟩) =
    {⟨4⟩, ⟨8⟩, ⟨9⟩, ⟨10⟩, ⟨13⟩} := by decide

private def binaryOutcome : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, n => n.bitIndices.all (fun i => !(binaryOutcome k i))

private theorem binaryOutcome_correct (k n : ℕ) (h : n < k) :
    binaryOutcome k n = previousWins.eval hfGame.{0} ⟨n⟩ := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    apply Bool.eq_iff_iff.mpr
    rw [outcome_true_iff]
    simp only [binaryOutcome, List.all_eq_true, Bool.not_eq_true']
    constructor
    · intro ha i hi he
      change i ∈ n.bitIndices.toFinset.map Equiv.ulift.symm.toEmbedding at hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      have hj' := List.mem_toFinset.mp hj
      have hjn := j.lt_two_pow_self.trans_le (Nat.two_pow_le_of_mem_bitIndices hj')
      have eq := ih j (by omega)
      simpa [ha j hj'] using eq.trans he
    · intro ha i hi
      have hin := i.lt_two_pow_self.trans_le (Nat.two_pow_le_of_mem_bitIndices hi)
      rw [ih i (by omega)]
      apply Bool.eq_false_iff.mpr
      apply ha
      exact Finset.mem_map.mpr ⟨i, List.mem_toFinset.mpr hi, rfl⟩

/-- At 10000, precisely moves to 8 and 10 leave a previous-player winning position. -/
theorem binary_winning_moves (y : ULift.{0} ℕ) :
    y ∈ hfOptions ⟨10000⟩ ∧ previousWins.eval hfGame y = true ↔ y.down = 8 ∨ y.down = 10 := by
  obtain ⟨n⟩ := y
  rw [binary_heap_10000]
  simp only [Finset.mem_insert, Finset.mem_singleton, ULift.ext_iff]
  constructor
  · rintro ⟨h, e⟩
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl |
        rw [← binaryOutcome_correct _ _ (Nat.lt_succ_self _)] at e; contradiction
  · rintro (rfl | rfl) <;> constructor <;>
      first | decide | rw [← binaryOutcome_correct _ _ (Nat.lt_succ_self _)]; decide

/-- Remark 3.38 counts the finite-powerset algebra structures on the Booleans. -/
theorem boolean_algebra_count : Fintype.card (Finset Bool → Bool) = 16 := by decide

end Papers.arxiv_2510_22886
