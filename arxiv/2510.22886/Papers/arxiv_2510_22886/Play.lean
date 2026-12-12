/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Values
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Conway addition, Grundy numbers and the nim-sum rule -/

public section

namespace Papers.arxiv_2510_22886

universe u

theorem exists_missing (s : Finset ℕ) : ∃ n, n ∉ s :=
  ⟨s.sup id + 1, fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)⟩

/-- Definition 2.13. The least excluded natural number. -/
noncomputable def mex (s : Finset ℕ) : ℕ := Nat.find (exists_missing s)

theorem mex_notMem (s : Finset ℕ) : mex s ∉ s := Nat.find_spec (exists_missing s)

theorem mem_of_lt_mex {s : Finset ℕ} {n : ℕ} (h : n < mex s) : n ∈ s :=
  by_contra fun hn => (Nat.not_le_of_lt h) (Nat.find_min' (exists_missing s) hn)

theorem mex_eq {s : Finset ℕ} {n : ℕ} (hn : n ∉ s) (hlt : ∀ k < n, k ∈ s) : mex s = n :=
  le_antisymm (Nat.find_min' (exists_missing s) hn)
    (le_of_not_gt fun h => mex_notMem s (hlt _ h))

/-- Proposition C.2. The range of a heap is left adjoint to mex. -/
theorem range_mex : GaloisConnection Finset.range mex := by
  intro n s
  constructor
  · intro h
    exact le_of_not_gt fun k => mex_notMem s (h (Finset.mem_range.mpr k))
  · intro h k hk
    exact mem_of_lt_mex ((Finset.mem_range.mp hk).trans_le h)

@[simp] theorem mex_range (n : ℕ) : mex (Finset.range n) = n :=
  mex_eq (by simp) (fun _ h => Finset.mem_range.mpr h)

/-- Definition 2.14 and Example 3.20. -/
noncomputable abbrev grundy : GameValue.{u} ℕ := algebraValue mex

/-- Definition 2.2. True denotes a previous-player winning state. -/
noncomputable abbrev previousWins : GameValue.{u} Bool :=
  algebraValue (fun s => decide (true ∉ s))

/-- Proposition 2.15. Grundy zero is exactly outcome P. -/
theorem previousWins_eq (G : Game.{u}) (x) :
    previousWins.eval G x = decide (grundy.eval G x = 0) := by
  classical
  symm
  apply congrFun (fold_fusion mex (fun s => decide (true ∉ s)) (fun n => decide (n = 0)) ?_ G) x
  intro s
  have h : mex s = 0 ↔ 0 ∉ s :=
    ⟨fun e => e ▸ mex_notMem s, fun hn => mex_eq hn (by simp)⟩
  simp [h, Finset.mem_image]

/-- A strictly decreasing natural-number measure for moves. -/
@[expose] noncomputable def Game.height (G : Game.{u}) : G.Position → ℕ :=
  G.fold fun s => s.sup id + 1

theorem Game.height_decreases (G : Game.{u}) {x y} (h : y ∈ G.options x) :
    G.height y < G.height x := by
  classical
  let _ : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
  change G.height y < G.fold _ x
  rw [Game.fold_eq]
  apply Nat.lt_succ_of_le
  apply Finset.le_sup (b := G.height y) (f := id)
  exact Finset.mem_image.mpr ⟨y, h, rfl⟩

open Classical in
/-- Definition 2.10. A move in a disjunctive sum changes exactly one component. -/
noncomputable abbrev conwaySum (G H : Game.{u}) : Game.{u} where
  Position := G.Position × H.Position
  options p := ((G.options p.1).image (fun t => (t, p.2))) ∪
    ((H.options p.2).image (fun t => (p.1, t)))
  finiteTime := (wellFounded_iff_isEmpty_descending_chain (r := fun q p : G.Position × H.Position =>
    q ∈ ((G.options p.1).image (fun t => (t, p.2))) ∪
      ((H.options p.2).image (fun t => (p.1, t))))).mp (by
    apply Subrelation.wf _ (measure
      (fun p : G.Position × H.Position => G.height p.1 + H.height p.2)).wf
    intro y x hy
    rcases Finset.mem_union.mp hy with hl | hr
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hl
      exact Nat.add_lt_add_right (G.height_decreases hz) _
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
      exact Nat.add_lt_add_left (H.height_decreases hz) _)

/-- The mex identity underlying the nim-sum rule. -/
theorem mex_xor (s t : Finset ℕ) :
    mex ((s.image (fun i => i ^^^ mex t)) ∪ (t.image (fun j => mex s ^^^ j))) =
      mex s ^^^ mex t := by
  apply mex_eq
  · intro h
    rcases Finset.mem_union.mp h with hl | hr
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hl
      have e := congrArg (fun n => n ^^^ mex t) he
      simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at e
      exact mex_notMem s (e ▸ hi)
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hr
      have e := congrArg (fun n => mex s ^^^ n) he
      simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at e
      exact mex_notMem t (e ▸ hj)
  · intro k hk
    rcases Nat.lt_xor_cases hk with hl | hr
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨_, mem_of_lt_mex hl, by simp [Nat.xor_assoc]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_, mem_of_lt_mex hr, by rw [Nat.xor_comm (mex s), Nat.xor_assoc]; simp⟩)

/-- Theorem 2.17. The Grundy number of a Conway sum is the bitwise xor. -/
theorem grundy_conwaySum (G H : Game.{u}) (x : G.Position) (y : H.Position) :
    grundy.eval (conwaySum G H) (x, y) = grundy.eval G x ^^^ grundy.eval H y := by
  classical
  symm
  apply congrFun ((conwaySum G H).fold_unique mex
    (fun p => G.fold mex p.1 ^^^ H.fold mex p.2) ?_) (x, y)
  intro (x, y)
  let _ : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
  change G.fold mex x ^^^ H.fold mex y =
    mex (Finset.image _ ((_ ∪ _) : Finset (G.Position × H.Position)))
  rw [Finset.image_union, Finset.image_image, Finset.image_image]
  have h := (mex_xor ((G.options x).image (G.fold mex)) ((H.options y).image (H.fold mex))).symm
  simp only [Finset.image_image, ← Game.fold_eq] at h
  refine h.trans (congrArg mex ?_)
  ext n
  simp only [Finset.mem_union, Finset.mem_image, Function.comp_apply]

/-- One-heap nim, with every smaller heap as a legal move. -/
abbrev nimHeap : Game.{0} where
  Position := ℕ
  options := Finset.range
  finiteTime := wellFounded_iff_isEmpty_descending_chain.1
    (Subrelation.wf (fun h => Finset.mem_range.mp h) Nat.lt_wfRel.wf)

@[simp] theorem grundy_nimHeap (n : ℕ) : grundy.eval nimHeap n = n := by
  symm
  apply congrFun (nimHeap.fold_unique mex id ?_) n
  intro k
  let _ : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
  rw [Finset.image_id]
  exact (mex_range k).symm

end Papers.arxiv_2510_22886
