module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Whiting, "Boundary measurements of
   positive networks on a cylinder of maximal rank 2 and 3", arXiv:2503.19275,
   https://arxiv.org/abs/2503.19275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Bounds.Defs
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal Rank 3 Positive Cylinder Matrices and Reduction to Square Matrices

Formalization of Section 5 of David Whiting, *Boundary measurements of
positive networks on a cylinder of maximal rank 2 and 3*, `arXiv:2503.19275`.

## Main declarations

- Minor positivity predicates: `HasNonnegMinorOfSize`, `HasNonnegThreeMinors`,
  `HasPosMaximalThreeMinors`, `HasNonnegOddMinors`, together with `hasNonnegThreeMinors_fin3_iff`,
  `hasNonnegOddMinors_fin3_iff`, and invariance/preservation under cyclic column shifts, monotone
  column reindexing (`succAbove`, `predAbove`), nonnegative column rescaling, and adjacent sums.
- Consecutive and general triple independence (`Lemma 5.1`, `Lemma 5.2`, `Corollary 5.3`):
  `col_rem`, `col_rem_of_no_zero_col`, `zeroColCounterexample`,
  `exists_zeroCol_counterexample_col_rem`, `col_indep`,
  `hasPosMaximalThreeMinors_of_consecutive_linearIndependent`, `cor_3x3_pos_induction`,
  and `exists_fin3_fin4_no_same_width_posThreeMinors_cone`.

## Formalization notes

- `Lemma 5.1` omits a non-vanishing neighbor column hypothesis (satisfied
  when the matrix has no zero columns); `zeroColCounterexample` exhibits a nonnegative `3 × 4`
  matrix of rank `3` with nonnegative `3 × 3` minors and linearly dependent consecutive columns
  `(v_0, v_1, v_2) = (0, e_0, e_1)` where `v_1` is not a linear combination of `v_0` and `v_2`.
- `Corollary 5.3` states that `M` can be constructed from a `3 × n`
  matrix `M'` of the same width `n` with strictly positive `3 × 3` minors;
  `exists_fin3_fin4_no_same_width_posThreeMinors_cone` shows that `M = [e_0 | e_0 | e_1 | e_2]`
  has no such same-width generator `M' : 3 × 4`.
-/

public section

namespace Papers.arxiv_2503_19275

/-! ### Minor Predicates and Preservation Laws -/

/-- Every `k × k` order-preserving minor of `M` is nonnegative. -/
@[expose]
def HasNonnegMinorOfSize {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), 0 ≤ (M.submatrix r c).det

theorem hasNonnegMinorOfSize_def {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) :
    HasNonnegMinorOfSize k M ↔
      ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), 0 ≤ (M.submatrix r c).det :=
  Iff.rfl

@[simp, grind =]
theorem hasNonnegMinorOfSize_iff {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) :
    HasNonnegMinorOfSize k M ↔
      ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), 0 ≤ (M.submatrix r c).det :=
  Iff.rfl

/-- Every `3 × 3` order-preserving minor of `M` is nonnegative. -/
@[expose]
def HasNonnegThreeMinors {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  HasNonnegMinorOfSize 3 M

theorem hasNonnegThreeMinors_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    HasNonnegThreeMinors M ↔ HasNonnegMinorOfSize 3 M :=
  Iff.rfl

@[simp, grind =]
theorem hasNonnegThreeMinors_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    HasNonnegThreeMinors M ↔
      ∀ (r : Fin 3 ↪o Fin m) (c : Fin 3 ↪o Fin n), 0 ≤ (M.submatrix r c).det :=
  Iff.rfl

/-- Every maximal (`3 × 3`) order-preserving minor of a `3 × n` matrix `M` is strictly positive. -/
@[expose]
def HasPosMaximalThreeMinors {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ) : Prop :=
  ∀ c : Fin 3 ↪o Fin n, 0 < (M.submatrix id c).det

theorem hasPosMaximalThreeMinors_def {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ) :
    HasPosMaximalThreeMinors M ↔ ∀ c : Fin 3 ↪o Fin n, 0 < (M.submatrix id c).det :=
  Iff.rfl

@[simp, grind =]
theorem hasPosMaximalThreeMinors_iff {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ) :
    HasPosMaximalThreeMinors M ↔ ∀ c : Fin 3 ↪o Fin n, 0 < (M.submatrix id c).det :=
  Iff.rfl

/-- Every odd-sized (`k × k`, `Odd k`) order-preserving minor of `M` is nonnegative. -/
@[expose]
def HasNonnegOddMinors {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ k : ℕ, Odd k → HasNonnegMinorOfSize k M

theorem hasNonnegOddMinors_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    HasNonnegOddMinors M ↔ ∀ k : ℕ, Odd k → HasNonnegMinorOfSize k M :=
  Iff.rfl

@[simp, grind =]
theorem hasNonnegOddMinors_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    HasNonnegOddMinors M ↔
      ∀ k : ℕ, Odd k → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), 0 ≤ (M.submatrix r c).det :=
  Iff.rfl

theorem orderEmb_fin3_eq_id (r : Fin 3 ↪o Fin 3) : (r : Fin 3 → Fin 3) = id := by
  have h01 : r 0 < r 1 := r.strictMono (by decide)
  have h12 : r 1 < r 2 := r.strictMono (by decide)
  have hr2 : (r 2 : ℕ) < 3 := (r 2).isLt
  have hr0 : (r 0 : ℕ) = 0 := by omega
  have hr1 : (r 1 : ℕ) = 1 := by omega
  have hr2' : (r 2 : ℕ) = 2 := by omega
  ext i
  fin_cases i <;> simp [hr0, hr1, hr2']

/-- For a `3 × n` real matrix, having nonnegative `3 × 3` minors reduces to checking maximal
minors on all rows. -/
theorem hasNonnegThreeMinors_fin3_iff {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ) :
    HasNonnegThreeMinors M ↔ ∀ c : Fin 3 ↪o Fin n, 0 ≤ (M.submatrix id c).det := by
  refine ⟨fun h c ↦ h (RelEmbedding.refl (· ≤ ·)) c, fun h r c ↦ ?_⟩
  rw [show (r : Fin 3 → Fin 3) = id from orderEmb_fin3_eq_id r]
  exact h c

/-- For a `3 × n` real matrix, having nonnegative odd-dimensional minors holds if and only if all
entries and all `3 × 3` minors are nonnegative. -/
theorem hasNonnegOddMinors_fin3_iff {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ) :
    HasNonnegOddMinors M ↔ (∀ r c, 0 ≤ M r c) ∧ HasNonnegThreeMinors M := by
  refine ⟨fun h ↦ ⟨fun r c ↦ ?_, h 3 (by decide)⟩, fun ⟨h1, h3⟩ k hk r c ↦ ?_⟩
  · let r0 : Fin 1 ↪o Fin 3 := OrderEmbedding.ofStrictMono (fun _ ↦ r) fun _ _ hlt ↦ by omega
    let c0 : Fin 1 ↪o Fin n := OrderEmbedding.ofStrictMono (fun _ ↦ c) fun _ _ hlt ↦ by omega
    have hm := h 1 (by decide) r0 c0
    have hm' : 0 ≤ (M.submatrix (fun _ : Fin 1 ↦ r) (fun _ : Fin 1 ↦ c)).det := hm
    simpa [Matrix.det_unique] using hm'
  · have hcard : k ≤ 3 := by
      simpa using Fintype.card_le_of_injective r r.injective
    rcases hk with ⟨t, rfl⟩
    have ht : t = 0 ∨ t = 1 := by omega
    rcases ht with rfl | rfl
    · simpa [Matrix.det_unique] using h1 (r 0) (c 0)
    · exact h3 r c

/-- Positive maximal `3 × 3` minors imply nonnegative `3 × 3` minors. -/
theorem hasNonnegThreeMinors_of_hasPosMaximalThreeMinors {n : ℕ}
    {M : Matrix (Fin 3) (Fin n) ℝ} (h : HasPosMaximalThreeMinors M) :
    HasNonnegThreeMinors M :=
  (hasNonnegThreeMinors_fin3_iff M).2 fun c ↦ (h c).le

/-- Positive maximal `3 × 3` minors on `Fin (n + 3)` force full rank `3`. -/
theorem rank_eq_three_of_hasPosMaximalThreeMinors {n : ℕ}
    {M : Matrix (Fin 3) (Fin (n + 3)) ℝ} (h : HasPosMaximalThreeMinors M) :
    M.rank = 3 := by
  refine le_antisymm (by simpa using M.rank_le_card_height) ?_
  let c : Fin 3 ↪o Fin (n + 3) :=
    OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.1, by omega⟩) fun a b hab ↦ hab
  have hdet : (M.submatrix id c).det ≠ 0 := (h c).ne'
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2
    ⟨(RelEmbedding.refl (· ≤ ·) : Fin 3 ↪o Fin 3).toEmbedding, c.toEmbedding, hdet⟩

/-- The `3 × 3` identity matrix has strictly positive maximal `3 × 3` minors. -/
theorem hasPosMaximalThreeMinors_one :
    HasPosMaximalThreeMinors (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro c
  have hc : (c : Fin 3 → Fin 3) = id := orderEmb_fin3_eq_id c
  simp [hc]

/-- The `3 × 3` identity matrix has nonnegative `3 × 3` minors. -/
theorem hasNonnegThreeMinors_one :
    HasNonnegThreeMinors (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  hasNonnegThreeMinors_of_hasPosMaximalThreeMinors hasPosMaximalThreeMinors_one

private lemma sign_finRotate_three : Equiv.Perm.sign (finRotate 3) = 1 := by
  decide

theorem finRotate_submatrix_det {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin 3 ↪o Fin m) (c : Fin 3 ↪o Fin n) :
    ∃ c' : Fin 3 ↪o Fin n,
      ((M.submatrix id (finRotate n)).submatrix r c).det = (M.submatrix r c').det := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 (c 0)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let f := finRotate (k + 1)
  have hlt0 : c 0 < c 1 := c.strictMono (by decide)
  have hlt1 : c 1 < c 2 := c.strictMono (by decide)
  by_cases hc2 : c 2 = Fin.last k
  · have hc0ne : c 0 ≠ Fin.last k := (hlt0.trans (hc2 ▸ hlt1)).ne
    have hc1ne : c 1 ≠ Fin.last k := (hc2 ▸ hlt1).ne
    have hf20 : f (c 2) < f (c 0) := by
      dsimp only [f]
      rw [hc2, finRotate_last, Fin.lt_def, coe_finRotate_of_ne_last hc0ne]
      simp
    have hf01 : f (c 0) < f (c 1) := by
      dsimp only [f]
      rw [Fin.lt_def, coe_finRotate_of_ne_last hc0ne, coe_finRotate_of_ne_last hc1ne]
      have h01 : (c 0 : ℕ) < (c 1 : ℕ) := hlt0
      omega
    let c' : Fin 3 ↪o Fin (k + 1) :=
      OrderEmbedding.ofStrictMono (fun i ↦ f (c ((finRotate 3).symm i))) fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> dsimp
        all_goals first
          | exact absurd hab (by decide)
          | exact hf20
          | exact hf20.trans hf01
          | exact hf01
    refine ⟨c', ?_⟩
    have hmat : ((M.submatrix id f).submatrix r c) =
        (M.submatrix r c').submatrix id (finRotate 3) := by
      ext i j
      simp [c', Matrix.submatrix_apply]
    rw [hmat, Matrix.det_permute', sign_finRotate_three]
    simp
  · have hc0ne : c 0 ≠ Fin.last k := ((hlt0.trans hlt1).trans_le (Fin.le_last _)).ne
    have hc1ne : c 1 ≠ Fin.last k := (hlt1.trans_le (Fin.le_last _)).ne
    have hf01 : f (c 0) < f (c 1) := by
      dsimp only [f]
      rw [Fin.lt_def, coe_finRotate_of_ne_last hc0ne, coe_finRotate_of_ne_last hc1ne]
      have h01 : (c 0 : ℕ) < (c 1 : ℕ) := hlt0
      omega
    have hf12 : f (c 1) < f (c 2) := by
      dsimp only [f]
      rw [Fin.lt_def, coe_finRotate_of_ne_last hc1ne, coe_finRotate_of_ne_last hc2]
      have h12 : (c 1 : ℕ) < (c 2 : ℕ) := hlt1
      omega
    let c' : Fin 3 ↪o Fin (k + 1) := OrderEmbedding.ofStrictMono (fun i ↦ f (c i))
      fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> dsimp
        all_goals first
          | exact absurd hab (by decide)
          | exact hf01
          | exact hf01.trans hf12
          | exact hf12
    refine ⟨c', ?_⟩
    congr 1

theorem finRotate_symm_eq_finCycle_last (k : ℕ) :
    (finRotate (k + 1)).symm = finCycle (Fin.last k) := by
  ext i
  rw [finRotate_symm_apply, finCycle_apply]
  have hlast : Fin.last k = (-1 : Fin (k + 1)) := by
    rw [← Fin.neg_last, neg_neg]
  rw [hlast, sub_eq_add_neg]

/-- Cyclic column shift `finRotate n` preserves `HasNonnegThreeMinors` in any row count. -/
theorem hasNonnegThreeMinors_submatrix_finRotate {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (h : HasNonnegThreeMinors M) :
    HasNonnegThreeMinors (M.submatrix id (finRotate n)) := by
  intro r c
  obtain ⟨c', hc'⟩ := finRotate_submatrix_det M r c
  rw [hc']
  exact h r c'

theorem submatrix_finRotate_iterate {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    M.submatrix id ((finRotate n)^[t]) =
      ((fun A : Matrix (Fin m) (Fin n) ℝ ↦ A.submatrix id (finRotate n))^[t] M) := by
  induction t generalizing M with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_one, Function.iterate_succ', Function.iterate_succ_apply,
      ← ih (M.submatrix id (finRotate n)), Matrix.submatrix_submatrix, Function.comp_id]

theorem hasNonnegThreeMinors_submatrix_finCycle {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (h : HasNonnegThreeMinors M) (k : Fin n) :
    HasNonnegThreeMinors (M.submatrix id (finCycle k)) := by
  rw [finCycle_eq_finRotate_iterate, submatrix_finRotate_iterate]
  induction k.1 with
  | zero => simpa using h
  | succ t ih =>
    rw [Nat.add_one, Function.iterate_succ_apply']
    exact hasNonnegThreeMinors_submatrix_finRotate ih

/-- Cyclic column shift `(finRotate n).symm` preserves `HasNonnegThreeMinors` in any row count. -/
theorem hasNonnegThreeMinors_submatrix_finRotate_symm {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (h : HasNonnegThreeMinors M) :
    HasNonnegThreeMinors (M.submatrix id (finRotate n).symm) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [finRotate_symm_eq_finCycle_last]
  exact hasNonnegThreeMinors_submatrix_finCycle h (Fin.last k)

/-- Invariance of `HasNonnegThreeMinors` under cyclic column shift `(finRotate n).symm`. -/
theorem hasNonnegThreeMinors_submatrix_finRotate_symm_iff {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) :
    HasNonnegThreeMinors (M.submatrix id (finRotate n).symm) ↔ HasNonnegThreeMinors M := by
  refine ⟨fun h ↦ ?_, hasNonnegThreeMinors_submatrix_finRotate_symm⟩
  have hinv : M = (M.submatrix id (finRotate n).symm).submatrix id (finRotate n) := by
    rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Function.comp_id, Matrix.submatrix_id_id]
  rw [hinv]
  exact hasNonnegThreeMinors_submatrix_finRotate h

/-- Invariance of `HasNonnegThreeMinors` under cyclic column shift `finRotate n`. -/
theorem hasNonnegThreeMinors_submatrix_finRotate_iff {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) :
    HasNonnegThreeMinors (M.submatrix id (finRotate n)) ↔ HasNonnegThreeMinors M := by
  refine ⟨fun h ↦ ?_, hasNonnegThreeMinors_submatrix_finRotate⟩
  have hinv : M = (M.submatrix id (finRotate n)).submatrix id (finRotate n).symm := by
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Function.comp_id, Matrix.submatrix_id_id]
  rw [hinv]
  exact hasNonnegThreeMinors_submatrix_finRotate_symm h

/-- Invariance of `HasNonnegThreeMinors` under any cyclic column shift `finCycle k`. -/
theorem hasNonnegThreeMinors_submatrix_finCycle_iff {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    HasNonnegThreeMinors (M.submatrix id (finCycle k)) ↔ HasNonnegThreeMinors M := by
  have : NeZero n := k.neZero
  refine ⟨fun h ↦ ?_, fun h ↦ hasNonnegThreeMinors_submatrix_finCycle h k⟩
  have hinv : M = (M.submatrix id (finCycle k)).submatrix id (finCycle (-k)) := by
    rw [Matrix.submatrix_submatrix, Function.comp_id]
    have heq : (finCycle k ∘ finCycle (-k) : Fin n → Fin n) = id := by
      ext i
      simp [finCycle_apply]
    rw [heq, Matrix.submatrix_id_id]
  rw [hinv]
  exact hasNonnegThreeMinors_submatrix_finCycle h (-k)

theorem hasPosMaximalThreeMinors_submatrix_finRotate {n : ℕ}
    {M : Matrix (Fin 3) (Fin n) ℝ} (h : HasPosMaximalThreeMinors M) :
    HasPosMaximalThreeMinors (M.submatrix id (finRotate n)) := by
  intro c
  obtain ⟨c', hc'⟩ := finRotate_submatrix_det M (RelEmbedding.refl (· ≤ ·)) c
  simpa using hc' ▸ h c'

theorem hasPosMaximalThreeMinors_submatrix_finCycle {n : ℕ}
    {M : Matrix (Fin 3) (Fin n) ℝ} (h : HasPosMaximalThreeMinors M) (k : Fin n) :
    HasPosMaximalThreeMinors (M.submatrix id (finCycle k)) := by
  rw [finCycle_eq_finRotate_iterate, submatrix_finRotate_iterate]
  induction k.1 with
  | zero => simpa using h
  | succ t ih =>
    rw [Nat.add_one, Function.iterate_succ_apply']
    exact hasPosMaximalThreeMinors_submatrix_finRotate ih

/-- Invariance of `HasPosMaximalThreeMinors` under cyclic shift `(finRotate n).symm`. -/
theorem hasPosMaximalThreeMinors_submatrix_finRotate_symm_iff {n : ℕ}
    (M : Matrix (Fin 3) (Fin n) ℝ) :
    HasPosMaximalThreeMinors (M.submatrix id (finRotate n).symm) ↔
      HasPosMaximalThreeMinors M := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hinv : M = (M.submatrix id (finRotate n).symm).submatrix id (finRotate n) := by
      rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Function.comp_id,
        Matrix.submatrix_id_id]
    rw [hinv]
    exact hasPosMaximalThreeMinors_submatrix_finRotate h
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [finRotate_symm_eq_finCycle_last]
    exact hasPosMaximalThreeMinors_submatrix_finCycle h (Fin.last k)

/-- Invariance of `HasPosMaximalThreeMinors` under cyclic shift `finRotate n`. -/
theorem hasPosMaximalThreeMinors_submatrix_finRotate_iff {n : ℕ}
    (M : Matrix (Fin 3) (Fin n) ℝ) :
    HasPosMaximalThreeMinors (M.submatrix id (finRotate n)) ↔ HasPosMaximalThreeMinors M := by
  have h := hasPosMaximalThreeMinors_submatrix_finRotate_symm_iff (M.submatrix id (finRotate n))
  have hinv : (M.submatrix id (finRotate n)).submatrix id (finRotate n).symm = M := by
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Function.comp_id, Matrix.submatrix_id_id]
  rw [hinv] at h
  exact h.symm

/-- Invariance of `HasPosMaximalThreeMinors` under any cyclic column shift `finCycle k`. -/
theorem hasPosMaximalThreeMinors_submatrix_finCycle_iff {n : ℕ}
    (M : Matrix (Fin 3) (Fin n) ℝ) (k : Fin n) :
    HasPosMaximalThreeMinors (M.submatrix id (finCycle k)) ↔ HasPosMaximalThreeMinors M := by
  have : NeZero n := k.neZero
  refine ⟨fun h ↦ ?_, fun h ↦ hasPosMaximalThreeMinors_submatrix_finCycle h k⟩
  have hinv : M = (M.submatrix id (finCycle k)).submatrix id (finCycle (-k)) := by
    rw [Matrix.submatrix_submatrix, Function.comp_id]
    have heq : (finCycle k ∘ finCycle (-k) : Fin n → Fin n) = id := by
      ext i
      simp [finCycle_apply]
    rw [heq, Matrix.submatrix_id_id]
  rw [hinv]
  exact hasPosMaximalThreeMinors_submatrix_finCycle h (-k)

/-- Weakly monotone column reindexing preserves `HasNonnegThreeMinors`. -/
theorem hasNonnegThreeMinors_submatrix_monotone {m n k : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : HasNonnegThreeMinors M)
    {f : Fin k → Fin n} (hf : Monotone f) :
    HasNonnegThreeMinors (M.submatrix id f) := by
  intro r c
  by_cases hinj : Function.Injective (f ∘ c)
  · have hstrict : StrictMono (f ∘ c) := (hf.comp c.monotone).strictMono_of_injective hinj
    let c' : Fin 3 ↪o Fin n := OrderEmbedding.ofStrictMono (f ∘ c) hstrict
    simpa [c', Matrix.submatrix_submatrix] using hM r c'
  · rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    have hzero : ((M.submatrix id f).submatrix r c).det = 0 :=
      Matrix.det_zero_of_column_eq hne fun i ↦ by
        simp only [Matrix.submatrix_apply, id_eq]
        exact congrArg (M (r i)) hab
    rw [hzero]

/-- Deleting any column via `Fin.succAbove` preserves `HasNonnegThreeMinors`. -/
theorem hasNonnegThreeMinors_submatrix_succAbove {m n : ℕ}
    {M : Matrix (Fin m) (Fin (n + 1)) ℝ} (hM : HasNonnegThreeMinors M) (i : Fin (n + 1)) :
    HasNonnegThreeMinors (M.submatrix id i.succAbove) :=
  hasNonnegThreeMinors_submatrix_monotone hM i.strictMono_succAbove.monotone

/-- Duplicating any column via `Fin.predAbove` preserves `HasNonnegThreeMinors`. -/
theorem hasNonnegThreeMinors_submatrix_predAbove {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : HasNonnegThreeMinors M) (i : Fin n) :
    HasNonnegThreeMinors (M.submatrix id i.predAbove) := by
  refine hasNonnegThreeMinors_submatrix_monotone hM fun a b hab ↦ ?_
  by_cases ha : a ≤ i.castSucc <;> by_cases hb : b ≤ i.castSucc
  · rw [Fin.predAbove_of_le_castSucc _ _ ha, Fin.predAbove_of_le_castSucc _ _ hb]
    exact hab
  · rw [Fin.predAbove_of_le_castSucc _ _ ha, Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge hb)]
    rw [Fin.le_def, Fin.coe_castPred, Fin.val_pred]
    have hbi : (i.castSucc : Fin (n + 1)) < b := lt_of_not_ge hb
    have ha' : (a : ℕ) ≤ (i : ℕ) := ha
    have hb' : (i : ℕ) < (b : ℕ) := hbi
    omega
  · exact absurd (hab.trans hb) ha
  · rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge ha),
      Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge hb)]
    exact Nat.sub_le_sub_right hab 1

/-- Nonnegative rescaling of a single column preserves `HasNonnegThreeMinors`. -/
theorem hasNonnegThreeMinors_updateCol_smul {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : HasNonnegThreeMinors M) (i : Fin n)
    {a : ℝ} (ha : 0 ≤ a) :
    HasNonnegThreeMinors (M.updateCol i fun r ↦ a * M r i) := by
  intro r c
  by_cases hi : ∃ p : Fin 3, c p = i
  · obtain ⟨p, rfl⟩ := hi
    have hmat : (M.updateCol (c p) fun k ↦ a * M k (c p)).submatrix r c =
        (M.submatrix r c).updateCol p (a • (fun k ↦ M (r k) (c p))) := by
      ext x y
      by_cases hy : y = p
      · rcases hy with rfl
        simp
      · have hcy : c y ≠ c p := fun h ↦ hy (c.injective h)
        simp [Matrix.updateCol_ne hcy, Matrix.updateCol_ne hy]
    rw [hmat, Matrix.det_updateCol_smul]
    have hupdate : (M.submatrix r c).updateCol p (fun k ↦ M (r k) (c p)) = M.submatrix r c := by
      ext x y
      by_cases hy : y = p
      · rcases hy with rfl; simp
      · simp [Matrix.updateCol_ne hy]
    rw [hupdate]
    exact mul_nonneg ha (hM r c)
  · have hmat : (M.updateCol i fun k ↦ a * M k i).submatrix r c = M.submatrix r c := by
      ext x y
      have hne : c y ≠ i := fun h ↦ hi ⟨y, h⟩
      simp [Matrix.updateCol_ne hne]
    rw [hmat]
    exact hM r c

/-- Adding a nonnegative multiple of column `i.succ` to column `i.castSucc` preserves
`HasNonnegThreeMinors`. -/
theorem hasNonnegThreeMinors_updateCol_add_smul_succ {m n : ℕ}
    {M : Matrix (Fin m) (Fin (n + 1)) ℝ} (hM : HasNonnegThreeMinors M) (i : Fin n)
    {a : ℝ} (ha : 0 ≤ a) :
    HasNonnegThreeMinors (M.updateCol i.castSucc fun r ↦ M r i.castSucc + a * M r i.succ) := by
  intro r c
  by_cases hi : ∃ p : Fin 3, c p = i.castSucc
  · obtain ⟨p, hp⟩ := hi
    have hmat : (M.updateCol i.castSucc fun r' ↦ M r' i.castSucc + a * M r' i.succ).submatrix r c =
        (M.submatrix r c).updateCol p
          ((fun k ↦ M (r k) i.castSucc) + a • (fun k ↦ M (r k) i.succ)) := by
      ext x y
      by_cases hy : y = p
      · rcases hy with rfl; simp [hp]
      · have hne : c y ≠ i.castSucc := fun h ↦ hy (c.injective (h.trans hp.symm))
        simp [Matrix.updateCol_ne hne, Matrix.updateCol_ne hy]
    rw [hmat, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
    have hfirst : (M.submatrix r c).updateCol p (fun k ↦ M (r k) i.castSucc) = M.submatrix r c := by
      ext x y
      by_cases hy : y = p
      · rcases hy with rfl; simp [hp]
      · simp [Matrix.updateCol_ne hy]
    rw [hfirst]
    by_cases hs : ∃ q : Fin 3, c q = i.succ
    · obtain ⟨q, hq⟩ := hs
      have hpq : p ≠ q := fun h ↦ (Fin.castSucc_lt_succ (i := i)).ne (hp.symm.trans (h ▸ hq))
      have hzero : ((M.submatrix r c).updateCol p fun k ↦ M (r k) i.succ).det = 0 :=
        Matrix.det_zero_of_column_eq hpq fun x ↦ by
          rw [Matrix.updateCol_self, Matrix.updateCol_ne hpq.symm]
          simp [hq]
      rw [hzero, mul_zero, add_zero]
      exact hM r c
    · have hstrict : StrictMono (Function.update c p i.succ) := by
        intro x y hxy
        by_cases hx : x = p
        · rcases hx with rfl
          have hcy : i.castSucc < c y := hp ▸ c.strictMono hxy
          have hle : i.succ ≤ c y := Fin.castSucc_lt_iff_succ_le.mp hcy
          have hne : i.succ ≠ c y := fun h ↦ hs ⟨y, h.symm⟩
          have hyne : y ≠ x := hxy.ne'
          rw [Function.update_self, Function.update_of_ne hyne]
          exact lt_of_le_of_ne hle hne
        · by_cases hy : y = p
          · rcases hy with rfl
            have hcx : c x < i.castSucc := hp ▸ c.strictMono hxy
            rw [Function.update_of_ne hx, Function.update_self]
            exact hcx.trans (Fin.castSucc_lt_succ (i := i))
          · rw [Function.update_of_ne hx, Function.update_of_ne hy]
            exact c.strictMono hxy
      let c' : Fin 3 ↪o Fin (n + 1) :=
        OrderEmbedding.ofStrictMono (Function.update c p i.succ) hstrict
      have hsecond : ((M.submatrix r c).updateCol p fun k ↦ M (r k) i.succ) =
          M.submatrix r c' := by
        ext x y
        by_cases hy : y = p
        · rcases hy with rfl; simp [c']
        · simp [c', Matrix.updateCol_ne hy, Function.update_of_ne hy]
      rw [hsecond]
      exact add_nonneg (hM r c) (mul_nonneg ha (hM r c'))
  · have hmat : (M.updateCol i.castSucc fun r' ↦ M r' i.castSucc + a * M r' i.succ).submatrix r c =
        M.submatrix r c := by
      ext x y
      have hne : c y ≠ i.castSucc := fun h ↦ hi ⟨y, h⟩
      simp [Matrix.updateCol_ne hne]
    rw [hmat]
    exact hM r c

/-- Joining two adjacent columns `v_{i.castSucc} + v_{i.succ}` preserves `HasNonnegThreeMinors`. -/
theorem hasNonnegThreeMinors_colJoin {m n : ℕ}
    {M : Matrix (Fin m) (Fin (n + 1)) ℝ} (hM : HasNonnegThreeMinors M) (i : Fin n) :
    HasNonnegThreeMinors
      ((M.submatrix id i.succ.succAbove).updateCol i fun r ↦ M r i.castSucc + M r i.succ) := by
  have h1 := hasNonnegThreeMinors_updateCol_add_smul_succ hM i zero_le_one
  have h2 := hasNonnegThreeMinors_submatrix_succAbove h1 i.succ
  have heq : ((M.updateCol i.castSucc fun r ↦ M r i.castSucc + 1 * M r i.succ).submatrix
      id i.succ.succAbove) =
      ((M.submatrix id i.succ.succAbove).updateCol i fun r ↦ M r i.castSucc + M r i.succ) := by
    ext r j
    by_cases hj : j = i
    · rcases hj with rfl
      have hsub : (Fin.succ j).succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := j))
      simp [hsub]
    · have hne : (Fin.succ i).succAbove j ≠ i.castSucc := by
        intro h
        have hsub : (Fin.succ i).succAbove i = i.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := i))
        exact hj ((Fin.succ i).succAbove_right_injective (h.trans hsub.symm))
      simp [Matrix.updateCol_ne hj, Matrix.updateCol_ne hne]
  rwa [heq] at h2

/-! ### Helper Lemmas on Rank, Submatrices, and Order Embeddings -/

theorem rank_submatrix_equiv_right {m n o : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (e : Fin o ≃ Fin n) : (M.submatrix id e).rank = M.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le M id e) ?_
  have hinv : M = (M.submatrix id e).submatrix id e.symm := by
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Function.comp_id, Matrix.submatrix_id_id]
  conv_lhs => rw [hinv]
  exact Matrix.rank_submatrix_le _ id e.symm

theorem rank_submatrix_succAbove_of_col_mem_span {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    (hmem : M.col i ∈ Submodule.span ℝ (Set.range (M.submatrix id i.succAbove).col)) :
    (M.submatrix id i.succAbove).rank = M.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  have hspan : Submodule.span ℝ (Set.range (M.submatrix id i.succAbove).col) =
      Submodule.span ℝ (Set.range M.col) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨i.succAbove j, rfl⟩
    · rintro _ ⟨j, rfl⟩
      by_cases hj : j = i
      · rcases hj with rfl
        exact hmem
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        exact Submodule.subset_span ⟨k, rfl⟩
  rw [hspan]

theorem exists_orderEmb_det_ne_zero_of_linearIndependent {m : ℕ}
    (A : Matrix (Fin m) (Fin 3) ℝ) (hli : LinearIndependent ℝ A.col) :
    ∃ r : Fin 3 ↪o Fin m, (A.submatrix r id).det ≠ 0 := by
  have hrank : 3 ≤ A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    change 3 ≤ Set.finrank ℝ (Set.range A.col)
    rw [← linearIndependent_iff_card_eq_finrank_span.1 hli]
    simp
  obtain ⟨r0, c0, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.1 hrank
  let s : Finset (Fin m) := Finset.univ.image r0
  have hs : s.card = 3 := by
    rw [Finset.card_image_of_injective _ r0.injective, Finset.card_fin]
  let r : Fin 3 ↪o Fin m := s.orderEmbOfFin hs
  have hrange : ∀ i : Fin 3, r0 i ∈ Set.range r := by
    intro i
    have him : r0 i ∈ (s : Set (Fin m)) := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rwa [← Finset.range_orderEmbOfFin s hs] at him
  choose σf hσf using hrange
  have hσinj : Function.Injective σf := by
    intro a b hab
    exact r0.injective ((hσf a).symm.trans ((congrArg r hab).trans (hσf b)))
  let σ : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective σf ((Fintype.bijective_iff_injective_and_card σf).2 ⟨hσinj, rfl⟩)
  let τ : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective c0 ((Fintype.bijective_iff_injective_and_card c0).2 ⟨c0.injective, rfl⟩)
  have hmat : A.submatrix r0 c0 = ((A.submatrix r id).submatrix id τ).submatrix σ id := by
    ext x y
    simp [σ, τ, hσf x]
  refine ⟨r, fun hz ↦ hdet ?_⟩
  rw [hmat, Matrix.det_permute, Matrix.det_permute', hz]
  simp

theorem linearIndependent_pair_nonneg_col_dep {m : ℕ} (u v : Fin m → ℝ)
    (hu : ∀ r, 0 ≤ u r) (hv : ∀ r, 0 ≤ v r) (hu0 : u ≠ 0)
    (hdep : ¬ LinearIndependent ℝ ![u, v]) :
    ∃ a ≥ 0, ∀ r, v r = a * u r := by
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hsum, i, hci⟩ := hdep
  have h01 : c 0 • u + c 1 • v = 0 := by
    simpa [Fin.sum_univ_two] using hsum
  have hc1 : c 1 ≠ 0 := by
    intro h1
    have hc0 : c 0 ≠ 0 := by
      fin_cases i
      · exact hci
      · exact absurd h1 hci
    have hz : c 0 • u = 0 := by simpa [h1] using h01
    exact hu0 ((smul_eq_zero_iff_right hc0).1 hz)
  refine ⟨-(c 0 / c 1), ?_, fun r ↦ ?_⟩
  · have hr0 : ∃ r, u r ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (funext h)
    obtain ⟨r, hr⟩ := hr0
    have hur : 0 < u r := lt_of_le_of_ne (hu r) hr.symm
    have hvr : v r = -(c 0 / c 1) * u r := by
      have hrow := congrFun h01 r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
      field_simp [hc1]
      linarith
    have hnonneg : 0 ≤ -(c 0 / c 1) * u r := hvr ▸ hv r
    exact nonneg_of_mul_nonneg_left hnonneg hur
  · have hrow := congrFun h01 r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
    field_simp [hc1]
    linarith

/-- Strict order embedding `Fin 3 ↪o Fin n` selecting the three indices `a < b < c`. -/
@[expose]
def orderEmbFin3 {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![a, b, c] fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> dsimp
    all_goals first
      | exact absurd hxy (by decide)
      | exact hab
      | exact hab.trans hbc
      | exact hbc

/-- Definitional unfolding of `orderEmbFin3`. -/
theorem orderEmbFin3_def {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    orderEmbFin3 hab hbc =
      OrderEmbedding.ofStrictMono ![a, b, c] (fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;> dsimp
        all_goals first
          | exact absurd hxy (by decide)
          | exact hab
          | exact hab.trans hbc
          | exact hbc) := rfl

theorem exists_rowEmb_det_pos_of_linearIndependent {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (h3 : HasNonnegThreeMinors M)
    {c : Fin 3 ↪o Fin n} (hli : LinearIndependent ℝ (fun j r ↦ M r (c j))) :
    ∃ r : Fin 3 ↪o Fin m, 0 < (M.submatrix r c).det := by
  obtain ⟨r, hr⟩ := exists_orderEmb_det_ne_zero_of_linearIndependent (M.submatrix id c) hli
  exact ⟨r, lt_of_le_of_ne (h3 r c) hr.symm⟩

theorem dep_triple_eq_comb {m : ℕ} (u v w : Fin m → ℝ)
    (huv : LinearIndependent ℝ ![u, v]) (hdep : ¬ LinearIndependent ℝ ![u, v, w]) :
    ∃ a b : ℝ, w = a • u + b • v := by
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hsum, idx, hidx⟩ := hdep
  have hsum' : c 0 • u + c 1 • v + c 2 • w = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  have hc2 : c 2 ≠ 0 := by
    intro h2
    have hli := Fintype.linearIndependent_iff.1 huv ![c 0, c 1] (by
      simpa [Fin.sum_univ_two, h2] using hsum')
    fin_cases idx
    · exact hidx (hli 0)
    · exact hidx (hli 1)
    · exact hidx h2
  refine ⟨-(c 0 / c 2), -(c 1 / c 2), funext fun r ↦ ?_⟩
  have hr := congrFun hsum' r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
  field_simp [hc2]
  linarith


end Papers.arxiv_2503_19275
