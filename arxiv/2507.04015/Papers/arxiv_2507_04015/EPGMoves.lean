module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.MarkovLukacs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interlacing EPG Moves and Batch Layer Constructors

Converts any unbalanced time-independent point game (`exists_tipg`) into a finite explicit point
game (`exists_epg`) on a single strictly increasing positive grid `T : Fin (2 * k) → ℝ` (`k ≥ 2`),
where every step is a pure Case 1 or Case 2 interlacing move (`InterlacingMove`).

The construction uses:
1. Positive shift `+ δ₀` of the TIPG grid and Markov–Lukács decomposition (`ebm_decompose_case12`)
   of every shifted row and column into Case 1 + Case 2 moves.
2. Catalyst creation via a 3-point Möbius split (`Case 1`, `m = 2`) and uniform distribution over
   `T × T` via 1-to-1 raises (`Case 1`, `m = 1`).
3. `K` scaled iterations of the decomposed TIPG keeping all intermediate weights strictly positive.
4. Waste collection to `(M_top, M_top)` via 1-to-1 raises and a 4-step `O(√σ)` final merge
   combining two raises (`Case 1`, `m = 1`) and two 2-to-1 merges (`Case 2`, `n = 1`).
-/

namespace Papers.arxiv_2507_04015

open scoped BigOperators
open Polynomial

public section

/-! ### Part 1: Interlacing Moves and Valid EPG Sequences -/

/-- Value of an optional grid index (`none` represents the `0` dummy coordinate). -/
@[expose] def optVal {M : ℕ} (T : Fin M → ℝ) : Option (Fin M) → ℝ
  | none => 0
  | some r => T r

lemma optVal_none {M : ℕ} (T : Fin M → ℝ) : optVal T none = 0 := rfl

lemma optVal_some {M : ℕ} (T : Fin M → ℝ) (r : Fin M) : optVal T (some r) = T r := rfl

/-- A pure 1D interlacing move (Case 1 or Case 2) on a grid of size `M`. -/
inductive InterlacingMove (M : ℕ) where
  | case1 (m : ℕ) (aIdx : Fin m → Option (Fin M)) (bIdx : Fin m → Fin M) (poly : Polynomial ℝ)
  | case2 (n : ℕ) (aIdx : Fin (n + 1) → Option (Fin M)) (bIdx : Fin n → Fin M) (poly : Polynomial ℝ)

/-- Nodal product `P_a(i) = ∏_{l ≠ i} (a_l - a_i)`. -/
@[expose] noncomputable def prodA {m : ℕ} (a : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∏ l ∈ (Finset.univ : Finset (Fin m)).erase i, (a l - a i)

lemma prodA_eq {m : ℕ} (a : Fin m → ℝ) (i : Fin m) :
    prodA a i = ∏ l ∈ (Finset.univ : Finset (Fin m)).erase i, (a l - a i) := rfl

/-- Cross product `Q_a(i) = ∏_j (b_j - a_i)`. -/
@[expose] noncomputable def crossA {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∏ j : Fin n, (b j - a i)

lemma crossA_eq {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (i : Fin m) :
    crossA a b i = ∏ j : Fin n, (b j - a i) := rfl

/-- Cross product `Q_b(j) = ∏_i (b_j - a_i)`. -/
@[expose] noncomputable def crossB {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∏ i : Fin m, (b j - a i)

lemma crossB_eq {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (j : Fin n) :
    crossB a b j = ∏ i : Fin m, (b j - a i) := rfl

/-- Nodal product `P_b(j) = ∏_{l ≠ j} (b_j - b_l)`. -/
@[expose] noncomputable def prodB {n : ℕ} (b : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∏ l ∈ (Finset.univ : Finset (Fin n)).erase j, (b j - b l)

lemma prodB_eq {n : ℕ} (b : Fin n → ℝ) (j : Fin n) :
    prodB b j = ∏ l ∈ (Finset.univ : Finset (Fin n)).erase j, (b j - b l) := rfl

/-- Validity predicate for an interlacing move on grid `T`: strictly interlacing coordinates,
polynomial degree bound, and vanishing at `0` whenever `none` (`0`) is present at `aIdx 0`. -/
@[expose] def IsValidMove {M : ℕ} (T : Fin M → ℝ) : InterlacingMove M → Prop
  | .case1 m aIdx bIdx poly =>
      1 ≤ m ∧
      (∀ i : Fin m, optVal T (aIdx i) < T (bIdx i)) ∧
      (∀ (i : ℕ) (hi : i + 1 < m), T (bIdx ⟨i, by omega⟩) < optVal T (aIdx ⟨i + 1, hi⟩)) ∧
      (∀ i : Fin m, i.1 ≠ 0 → (aIdx i).isSome) ∧
      (∀ h : 0 < m, aIdx ⟨0, h⟩ = none → poly.eval 0 = 0) ∧
      poly.natDegree ≤ m - 1
  | .case2 n aIdx bIdx poly =>
      1 ≤ n ∧
      (∀ j : Fin n, optVal T (aIdx j.castSucc) < T (bIdx j)) ∧
      (∀ j : Fin n, T (bIdx j) < optVal T (aIdx j.succ)) ∧
      (∀ i : Fin (n + 1), i.1 ≠ 0 → (aIdx i).isSome) ∧
      (aIdx 0 = none → poly.eval 0 = 0) ∧
      poly.natDegree ≤ n - 1

/-- Removed weights `p_i` at `aIdx i` for a Case 1 move. -/
@[expose] noncomputable def case1P {M m : ℕ} (T : Fin M → ℝ) (aIdx : Fin m → Option (Fin M))
    (bIdx : Fin m → Fin M) (poly : Polynomial ℝ) (i : Fin m) : ℝ :=
  (poly.eval (-optVal T (aIdx i))) ^ 2 /
    (prodA (optVal T ∘ aIdx) i * crossA (optVal T ∘ aIdx) (T ∘ bIdx) i)

lemma case1P_eq {M m : ℕ} (T : Fin M → ℝ) (aIdx : Fin m → Option (Fin M))
    (bIdx : Fin m → Fin M) (poly : Polynomial ℝ) (i : Fin m) :
    case1P T aIdx bIdx poly i =
      (poly.eval (-optVal T (aIdx i))) ^ 2 /
        (prodA (optVal T ∘ aIdx) i * crossA (optVal T ∘ aIdx) (T ∘ bIdx) i) := rfl

/-- Added weights `q_j` at `bIdx j` for a Case 1 move. -/
@[expose] noncomputable def case1Q {M m : ℕ} (T : Fin M → ℝ) (aIdx : Fin m → Option (Fin M))
    (bIdx : Fin m → Fin M) (poly : Polynomial ℝ) (j : Fin m) : ℝ :=
  (poly.eval (-T (bIdx j))) ^ 2 /
    (crossB (optVal T ∘ aIdx) (T ∘ bIdx) j * prodB (T ∘ bIdx) j)

/-- Removed weights `p_i` at `aIdx i` for a Case 2 move. -/
@[expose] noncomputable def case2P {M n : ℕ} (T : Fin M → ℝ) (aIdx : Fin (n + 1) → Option (Fin M))
    (bIdx : Fin n → Fin M) (poly : Polynomial ℝ) (i : Fin (n + 1)) : ℝ :=
  (poly.eval (-optVal T (aIdx i))) ^ 2 /
    (prodA (optVal T ∘ aIdx) i * crossA (optVal T ∘ aIdx) (T ∘ bIdx) i)

lemma case2P_eq {M n : ℕ} (T : Fin M → ℝ) (aIdx : Fin (n + 1) → Option (Fin M))
    (bIdx : Fin n → Fin M) (poly : Polynomial ℝ) (i : Fin (n + 1)) :
    case2P T aIdx bIdx poly i =
      (poly.eval (-optVal T (aIdx i))) ^ 2 /
        (prodA (optVal T ∘ aIdx) i * crossA (optVal T ∘ aIdx) (T ∘ bIdx) i) := rfl

/-- Added weights `q_j` at `bIdx j` for a Case 2 move. -/
@[expose] noncomputable def case2Q {M n : ℕ} (T : Fin M → ℝ) (aIdx : Fin (n + 1) → Option (Fin M))
    (bIdx : Fin n → Fin M) (poly : Polynomial ℝ) (j : Fin n) : ℝ :=
  (poly.eval (-T (bIdx j))) ^ 2 /
    (-(crossB (optVal T ∘ aIdx) (T ∘ bIdx) j * prodB (T ∘ bIdx) j))

/-- Net 1D mass change `moveDelta1D T mv r` at grid coordinate `r : Fin M`. -/
@[expose] noncomputable def moveDelta1D {M : ℕ} (T : Fin M → ℝ) : InterlacingMove M → Fin M → ℝ
  | .case1 _ aIdx bIdx poly, r =>
      (∑ j, if bIdx j = r then case1Q T aIdx bIdx poly j else 0) -
      (∑ i, if aIdx i = some r then case1P T aIdx bIdx poly i else 0)
  | .case2 _ aIdx bIdx poly, r =>
      (∑ j, if bIdx j = r then case2Q T aIdx bIdx poly j else 0) -
      (∑ i, if aIdx i = some r then case2P T aIdx bIdx poly i else 0)

lemma moveDelta1D_case1 {M m : ℕ} (T : Fin M → ℝ) (aIdx : Fin m → Option (Fin M))
    (bIdx : Fin m → Fin M) (poly : Polynomial ℝ) (r : Fin M) :
    moveDelta1D T (.case1 m aIdx bIdx poly) r =
      (∑ j, if bIdx j = r then case1Q T aIdx bIdx poly j else 0) -
      (∑ i, if aIdx i = some r then case1P T aIdx bIdx poly i else 0) := rfl

lemma moveDelta1D_case2 {M n : ℕ} (T : Fin M → ℝ) (aIdx : Fin (n + 1) → Option (Fin M))
    (bIdx : Fin n → Fin M) (poly : Polynomial ℝ) (r : Fin M) :
    moveDelta1D T (.case2 n aIdx bIdx poly) r =
      (∑ j, if bIdx j = r then case2Q T aIdx bIdx poly j else 0) -
      (∑ i, if aIdx i = some r then case2P T aIdx bIdx poly i else 0) := rfl

/-- A 2D EPG step: a horizontal (`isHoriz = true`) or vertical (`isHoriz = false`) interlacing move
on a fixed line `line : Fin M`. -/
structure EPGStep (M : ℕ) where
  /-- Whether the move acts horizontally (`true`) or vertically (`false`). -/
  isHoriz : Bool
  /-- Fixed coordinate line on which the 1D interlacing move acts. -/
  line : Fin M
  /-- The underlying 1D interlacing move. -/
  move : InterlacingMove M

/-- Net 2D mass change `stepDelta T s i j`. -/
@[expose] noncomputable def stepDelta {M : ℕ} (T : Fin M → ℝ) (s : EPGStep M)
    (i j : Fin M) : ℝ :=
  if s.isHoriz then
    if j = s.line then moveDelta1D T s.move i else 0
  else
    if i = s.line then moveDelta1D T s.move j else 0

lemma stepDelta_eq {M : ℕ} (T : Fin M → ℝ) (s : EPGStep M) (i j : Fin M) :
    stepDelta T s i j =
      if s.isHoriz then
        if j = s.line then moveDelta1D T s.move i else 0
      else
        if i = s.line then moveDelta1D T s.move j else 0 := rfl

lemma stepDelta_horiz {M : ℕ} (T : Fin M → ℝ) (s : EPGStep M) (h : s.isHoriz = true)
    (i j : Fin M) :
    stepDelta T s i j = if j = s.line then moveDelta1D T s.move i else 0 := by
  have hs : s.isHoriz = true := h
  simp only [stepDelta, hs, ite_true]

lemma stepDelta_vert {M : ℕ} (T : Fin M → ℝ) (s : EPGStep M) (h : s.isHoriz = false)
    (i j : Fin M) :
    stepDelta T s i j = if i = s.line then moveDelta1D T s.move j else 0 := by
  have hs : s.isHoriz = false := h
  simp only [stepDelta, hs, Bool.false_eq_true, ite_false]

/-- Apply a list of EPG steps sequentially to a 2D distribution `μ`. -/
@[expose] noncomputable def applySteps {M : ℕ} (T : Fin M → ℝ)
    (μ : Fin M → Fin M → ℝ) (steps : List (EPGStep M)) : Fin M → Fin M → ℝ :=
  steps.foldl (fun cur s i j => cur i j + stepDelta T s i j) μ

/-- Validity of a sequence of EPG steps starting from `μ`: every step is a valid interlacing move
and every intermediate 2D distribution remains nonnegative everywhere. -/
@[expose] def ValidEPGSteps {M : ℕ} (T : Fin M → ℝ) :
    (Fin M → Fin M → ℝ) → List (EPGStep M) → Prop
  | _, [] => True
  | μ, s :: rest =>
      IsValidMove T s.move ∧
      (∀ i j, 0 ≤ μ i j + stepDelta T s i j) ∧
      ValidEPGSteps T (fun i j => μ i j + stepDelta T s i j) rest

/-- Initial distribution `(1 - z) δ_{(iδ, i1)} + z δ_{(i1, iδ)}`. -/
@[expose] def initDist {M : ℕ} (z : ℝ) (iδ i1 : Fin M) (i j : Fin M) : ℝ :=
  (if i = iδ ∧ j = i1 then 1 - z else 0) + (if i = i1 ∧ j = iδ then z else 0)

lemma initDist_apply {M : ℕ} (z : ℝ) (iδ i1 i j : Fin M) :
    initDist z iδ i1 i j =
      (if i = iδ ∧ j = i1 then 1 - z else 0) + (if i = i1 ∧ j = iδ then z else 0) := rfl

/-- Single point mass `δ_{(ix, iy)}`. -/
@[expose] def pointDist {M : ℕ} (ix iy : Fin M) (i j : Fin M) : ℝ :=
  if i = ix ∧ j = iy then 1 else 0

lemma pointDist_apply {M : ℕ} (ix iy i j : Fin M) :
    pointDist ix iy i j = if i = ix ∧ j = iy then 1 else 0 := rfl

lemma applySteps_nil {M : ℕ} (T : Fin M → ℝ) (μ : Fin M → Fin M → ℝ) :
    applySteps T μ [] = μ := rfl

lemma applySteps_cons {M : ℕ} (T : Fin M → ℝ) (μ : Fin M → Fin M → ℝ)
    (s : EPGStep M) (rest : List (EPGStep M)) :
    applySteps T μ (s :: rest) = applySteps T (fun i j => μ i j + stepDelta T s i j) rest := rfl

lemma applySteps_append {M : ℕ} (T : Fin M → ℝ) (μ : Fin M → Fin M → ℝ)
    (s₁ s₂ : List (EPGStep M)) :
    applySteps T μ (s₁ ++ s₂) = applySteps T (applySteps T μ s₁) s₂ := by
  unfold applySteps
  exact List.foldl_append

lemma validEPGSteps_append {M : ℕ} {T : Fin M → ℝ} {μ : Fin M → Fin M → ℝ}
    {s₁ s₂ : List (EPGStep M)}
    (h1 : ValidEPGSteps T μ s₁) (h2 : ValidEPGSteps T (applySteps T μ s₁) s₂) :
    ValidEPGSteps T μ (s₁ ++ s₂) := by
  induction s₁ generalizing μ with
  | nil => simpa [applySteps_nil] using h2
  | cons s rest ih =>
    exact ⟨h1.1, h1.2.1, ih h1.2.2 h2⟩

/-! ### Part 2: Elementary Interlacing Move Constructors (Raise, Möbius Split, Merge, EBM) -/

/-- 1-to-1 raise move (`a → b` with `T a < T b`) of weight `w ≥ 0` (`Case 1`, `m = 1`). -/
@[expose] noncomputable def raiseMove {M : ℕ} (T : Fin M → ℝ) (a b : Fin M) (w : ℝ) :
    InterlacingMove M :=
  .case1 1 (fun _ => some a) (fun _ => b) (C (Real.sqrt (w * (T b - T a))))

lemma raiseMove_valid {M : ℕ} {T : Fin M → ℝ} {a b : Fin M} (hab : T a < T b) (w : ℝ) :
    IsValidMove T (raiseMove T a b w) := by
  refine ⟨le_rfl, fun i => by fin_cases i; exact hab, fun i hi => by omega,
    fun i hi => by fin_cases i; exact (hi rfl).elim,
    fun _ h => by simp only [reduceCtorEq] at h, by simp⟩

lemma raiseMove_delta {M : ℕ} {T : Fin M → ℝ} {a b : Fin M}
    (hab : T a < T b) {w : ℝ} (hw : 0 ≤ w) (r : Fin M) :
    moveDelta1D T (raiseMove T a b w) r = (if b = r then w else 0) - (if a = r then w else 0) := by
  have hba : 0 < T b - T a := sub_pos.mpr hab
  have hsq : Real.sqrt (w * (T b - T a)) ^ 2 = w * (T b - T a) :=
    Real.sq_sqrt (mul_nonneg hw hba.le)
  have her : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  unfold moveDelta1D raiseMove case1P case1Q prodA crossA crossB prodB optVal
  simp only [Fin.sum_univ_one, Fin.prod_univ_one, her, Finset.prod_empty, Function.comp_apply,
    eval_C, one_mul, mul_one, Option.some.injEq, hsq, mul_div_cancel_right₀ _ hba.ne']

/-- 3-point Möbius split (`b → {a, c}` with `0 < T a < T b < T c`) of weight `w ≥ 0`
(`Case 1`, `m = 2`, `aIdx = [none, some b]`, `bIdx = [a, c]`). -/
@[expose] noncomputable def mobiusSplitMove {M : ℕ} (T : Fin M → ℝ) (a b c : Fin M) (w : ℝ) :
    InterlacingMove M :=
  let c0 : ℝ := Real.sqrt (w * (T b - T a) * (T c - T b) / T b)
  .case1 2 ![none, some b] ![a, c] (C c0 * X)

lemma mobiusSplitMove_valid {M : ℕ} {T : Fin M → ℝ} {a b c : Fin M}
    (ha0 : 0 < T a) (hab : T a < T b) (hbc : T b < T c) (w : ℝ) :
    IsValidMove T (mobiusSplitMove T a b c w) := by
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [optVal, ha0, hbc]
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [mobiusSplitMove, optVal] using hab
  · intro i hi; fin_cases i
    · exact (hi rfl).elim
    · simp
  · intro _ _; simp
  · exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X])

lemma mobiusSplitMove_delta {M : ℕ} {T : Fin M → ℝ} {a b c : Fin M}
    (ha0 : 0 < T a) (hab : T a < T b) (hbc : T b < T c) {w : ℝ} (hw : 0 ≤ w) (r : Fin M) :
    let pa : ℝ := T a * (T c - T b) / (T b * (T c - T a))
    moveDelta1D T (mobiusSplitMove T a b c w) r =
      (if a = r then pa * w else 0) +
      (if c = r then (1 - pa) * w else 0) -
      (if b = r then w else 0) := by
  intro pa
  have hb0 : 0 < T b := lt_trans ha0 hab
  have hc0 : 0 < T c := lt_trans hb0 hbc
  have hba : 0 < T b - T a := sub_pos.mpr hab
  have hcb : 0 < T c - T b := sub_pos.mpr hbc
  have hca : 0 < T c - T a := sub_pos.mpr (lt_trans hab hbc)
  let c0 : ℝ := Real.sqrt (w * (T b - T a) * (T c - T b) / T b)
  have hc0_sq : c0 ^ 2 = w * (T b - T a) * (T c - T b) / T b :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg hw hba.le) hcb.le) hb0.le)
  have hp1 : case1P T ![none, some b] ![a, c] (C c0 * X) 1 = w := by
    have her : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    unfold case1P prodA crossA optVal
    rw [her, Finset.prod_singleton, Fin.prod_univ_two]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_mul, eval_C, eval_X, mul_pow, neg_sq, hc0_sq]
    have h1 : T b ≠ 0 := hb0.ne'
    have h2 : T a - T b ≠ 0 := sub_ne_zero.mpr hab.ne
    have h3 : T c - T b ≠ 0 := hcb.ne'
    have h4 : 0 - T b ≠ 0 := by linarith
    field_simp [h1, h2, h3, h4]; ring
  have hq0 : case1Q T ![none, some b] ![a, c] (C c0 * X) 0 = pa * w := by
    have her : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    unfold case1Q crossB prodB optVal
    rw [her, Finset.prod_singleton, Fin.prod_univ_two]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_mul, eval_C, eval_X, mul_pow, neg_sq, hc0_sq]
    dsimp only [pa]
    have h1 : T a ≠ 0 := ha0.ne'
    have h2 : T b ≠ 0 := hb0.ne'
    have h3 : T a - T b ≠ 0 := sub_ne_zero.mpr hab.ne
    have h4 : T a - T c ≠ 0 := sub_ne_zero.mpr (lt_trans hab hbc).ne
    have h5 : T c - T a ≠ 0 := hca.ne'
    have h6 : T a - 0 ≠ 0 := by linarith
    field_simp [h1, h2, h3, h4, h5, h6]; ring
  have hq1 : case1Q T ![none, some b] ![a, c] (C c0 * X) 1 = (1 - pa) * w := by
    have her : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    unfold case1Q crossB prodB optVal
    rw [her, Finset.prod_singleton, Fin.prod_univ_two]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_mul, eval_C, eval_X, mul_pow, neg_sq, hc0_sq]
    dsimp only [pa]
    have h1 : T c ≠ 0 := hc0.ne'
    have h2 : T b ≠ 0 := hb0.ne'
    have h3 : T c - T b ≠ 0 := hcb.ne'
    have h4 : T c - T a ≠ 0 := hca.ne'
    have h5 : T c - 0 ≠ 0 := by linarith
    field_simp [h1, h2, h3, h4, h5]; ring
  unfold moveDelta1D mobiusSplitMove
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    reduceCtorEq, ite_false, zero_add, Option.some.injEq]
  change (if a = r then case1Q T ![none, some b] ![a, c] (C c0 * X) 0 else 0) +
      (if c = r then case1Q T ![none, some b] ![a, c] (C c0 * X) 1 else 0) -
      (if b = r then case1P T ![none, some b] ![a, c] (C c0 * X) 1 else 0) = _
  rw [hq0, hq1, hp1]

/-- 3-point 2-to-1 merge (`{a, c} → b` with `T a < T b < T c`, `T b = (wa T a + wc T c)/(wa + wc)`)
(`Case 2`, `n = 1`, `aIdx = [some a, some c]`, `bIdx = [b]`). -/
@[expose] noncomputable def mergeMove {M : ℕ} (T : Fin M → ℝ) (a b c : Fin M) (w : ℝ) :
    InterlacingMove M :=
  .case2 1 ![some a, some c] (fun _ => b) (C (Real.sqrt (w * (T b - T a) * (T c - T b))))

lemma mergeMove_valid {M : ℕ} {T : Fin M → ℝ} {a b c : Fin M}
    (hab : T a < T b) (hbc : T b < T c) (w : ℝ) :
    IsValidMove T (mergeMove T a b c w) := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j; simpa [mergeMove, optVal] using hab
  · intro j; fin_cases j; simpa [mergeMove, optVal] using hbc
  · intro i hi; fin_cases i
    · exact (hi rfl).elim
    · simp
  · intro h; cases h
  · simp

lemma mergeMove_delta {M : ℕ} {T : Fin M → ℝ} {a b c : Fin M}
    (hab : T a < T b) (hbc : T b < T c) {wa wc : ℝ} (hwa : 0 ≤ wa) (hwc : 0 ≤ wc)
    (hmean : (wa + wc) * T b = wa * T a + wc * T c) (r : Fin M) :
    moveDelta1D T (mergeMove T a b c (wa + wc)) r =
      (if b = r then wa + wc else 0) - (if a = r then wa else 0) - (if c = r then wc else 0) := by
  have hba : 0 < T b - T a := sub_pos.mpr hab
  have hcb : 0 < T c - T b := sub_pos.mpr hbc
  have hca : 0 < T c - T a := sub_pos.mpr (lt_trans hab hbc)
  have hw : 0 ≤ wa + wc := add_nonneg hwa hwc
  let c0 : ℝ := Real.sqrt ((wa + wc) * (T b - T a) * (T c - T b))
  have hc0_sq : c0 ^ 2 = (wa + wc) * (T b - T a) * (T c - T b) :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hw hba.le) hcb.le)
  have hwa_eq : (wa + wc) * (T c - T b) = wa * (T c - T a) := by linarith
  have hwc_eq : (wa + wc) * (T b - T a) = wc * (T c - T a) := by linarith
  have hp0 : case2P T ![some a, some c] (fun _ => b) (C c0) 0 = wa := by
    have her : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    unfold case2P prodA crossA optVal
    rw [her, Finset.prod_singleton, Fin.prod_univ_one]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, eval_C, hc0_sq]
    have h1 : T c - T a ≠ 0 := hca.ne'
    have h2 : T b - T a ≠ 0 := hba.ne'
    field_simp [h1, h2]; linarith
  have hp1 : case2P T ![some a, some c] (fun _ => b) (C c0) 1 = wc := by
    have her : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    unfold case2P prodA crossA optVal
    rw [her, Finset.prod_singleton, Fin.prod_univ_one]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, eval_C, hc0_sq]
    have hprod_eq : (T a - T c) * (T b - T c) = (T c - T a) * (T c - T b) := by ring
    rw [hprod_eq]
    have h1' : T c - T a ≠ 0 := hca.ne'
    have h2' : T c - T b ≠ 0 := hcb.ne'
    field_simp [h1', h2']; linarith
  have hq0 : case2Q T ![some a, some c] (fun _ => b) (C c0) 0 = wa + wc := by
    have her : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
    unfold case2Q crossB prodB optVal
    rw [her, Finset.prod_empty, Fin.prod_univ_two]
    simp only [mul_one, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_C, hc0_sq]
    have h1 : T b - T a ≠ 0 := hba.ne'
    have h2 : T b - T c ≠ 0 := sub_ne_zero.mpr hbc.ne
    field_simp [h1, h2]; ring
  unfold moveDelta1D mergeMove
  dsimp only
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  change (if b = r then case2Q T ![some a, some c] (fun _ => b) (C c0) 0 else 0) -
      ((if some a = some r then case2P T ![some a, some c] (fun _ => b) (C c0) 0 else 0) +
       (if some c = some r then case2P T ![some a, some c] (fun _ => b) (C c0) 1 else 0)) = _
  simp only [Option.some.injEq]
  rw [hq0, hp0, hp1]; ring

/-- Case 1 half-step from Markov–Lukács polynomial `A` on the full `2k`-point grid `T`. -/
@[expose] def fullCase1Move {k : ℕ} (A : Polynomial ℝ) : InterlacingMove (2 * k) :=
  .case1 k (fun i => some (evenIdx i)) oddIdx A

/-- Case 2 half-step from Markov–Lukács polynomial `B` on the full `2k`-point grid `T`. -/
@[expose] noncomputable def fullCase2Move {k : ℕ} (B : Polynomial ℝ) : InterlacingMove (2 * k) :=
  .case2 k (Fin.cases none (fun i => some (oddIdx i))) evenIdx (X * B)

lemma fullCase1Move_valid {k : ℕ} (hk : 2 ≤ k) {T : Fin (2 * k) → ℝ}
    (hT : StrictMono T) {A : Polynomial ℝ} (hA : A.natDegree ≤ k - 1) :
    IsValidMove T (fullCase1Move A) := by
  refine ⟨by omega, fun i => hT (show evenIdx i < oddIdx i by change 2 * i.1 < 2 * i.1 + 1; omega),
    fun i hi => hT (show oddIdx ⟨i, by omega⟩ < evenIdx ⟨i + 1, hi⟩ by
      change 2 * i + 1 < 2 * (i + 1); omega),
    fun _ _ => rfl, fun _ h => by simp only [reduceCtorEq] at h, hA⟩

lemma fullCase2Move_valid {k : ℕ} (hk : 2 ≤ k) {T : Fin (2 * k) → ℝ}
    (hT : StrictMono T) (hT0 : ∀ r, 0 < T r) {B : Polynomial ℝ} (hB : B.natDegree ≤ k - 2) :
    IsValidMove T (fullCase2Move B) := by
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.1 = 0
    · have hj0 : j.castSucc = 0 := Fin.ext hj
      rw [hj0]
      simpa [fullCase2Move, optVal] using hT0 (evenIdx j)
    · let j' : Fin k := ⟨j.1 - 1, by omega⟩
      have hjs : j.castSucc = j'.succ := Fin.ext (by dsimp only [j']; simp; omega)
      rw [hjs]
      simpa [fullCase2Move, optVal] using
        hT (show oddIdx j' < evenIdx j by change 2 * (j.1 - 1) + 1 < 2 * j.1; omega)
  · intro j
    simpa [fullCase2Move, optVal] using
      hT (show evenIdx j < oddIdx j by change 2 * j.1 < 2 * j.1 + 1; omega)
  · intro i hi
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i' => simp
  · intro _; simp
  · by_cases hB0 : B = 0
    · simp [hB0]
    · rw [natDegree_mul X_ne_zero hB0, natDegree_X]; omega

/-- Splitting a product over `Fin (2 * k)` into even and odd indices. -/
lemma prod_fin_two_mul {k : ℕ} (g : Fin (2 * k) → ℝ) :
    ∏ r : Fin (2 * k), g r = (∏ i : Fin k, g (evenIdx i)) * (∏ j : Fin k, g (oddIdx j)) := by
  classical
  let E : Finset (Fin (2 * k)) := Finset.univ.image evenIdx
  let O : Finset (Fin (2 * k)) := Finset.univ.image oddIdx
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro r hrE hrO
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hrE
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hrO
    have := congr_arg Fin.val hj
    dsimp [evenIdx_val, oddIdx_val] at this
    omega
  have hunion : E ∪ O = Finset.univ := by
    ext r
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, E, O, Finset.mem_image, true_and]
    by_cases hpar : r.1 % 2 = 0
    · left; exact ⟨⟨r.1 / 2, by omega⟩, Fin.ext (by dsimp [evenIdx_val]; omega)⟩
    · right; exact ⟨⟨r.1 / 2, by omega⟩, Fin.ext (by dsimp [oddIdx_val]; omega)⟩
  rw [← hunion, Finset.prod_union hdisj, Finset.prod_image, Finset.prod_image]
  · intro a _ b _ hab
    exact Fin.ext (by have := congr_arg Fin.val hab; dsimp [oddIdx_val] at this; omega)
  · intro a _ b _ hab
    exact Fin.ext (by have := congr_arg Fin.val hab; dsimp [evenIdx_val] at this; omega)

lemma fullCase1Move_delta {k : ℕ} {T : Fin (2 * k) → ℝ} (hT : StrictMono T)
    (A : Polynomial ℝ) (r : Fin (2 * k)) :
    moveDelta1D T (fullCase1Move A) r = -(A.eval (-T r)) ^ 2 / gridDenom T r := by
  classical
  have hPaQa : ∀ i : Fin k,
      prodA (optVal T ∘ (fun l : Fin k => some (evenIdx l))) i *
        crossA (optVal T ∘ (fun l : Fin k => some (evenIdx l))) (T ∘ oddIdx) i =
      gridDenom T (evenIdx i) := by
    intro i
    rw [gridDenom_eq]; unfold prodA crossA optVal
    have hsplit := prod_fin_two_mul
      (fun s : Fin (2 * k) => if s = evenIdx i then (1 : ℝ) else T s - T (evenIdx i))
    have hLHS : ∏ s : Fin (2 * k),
        (if s = evenIdx i then (1 : ℝ) else T s - T (evenIdx i)) =
        ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase (evenIdx i), (T s - T (evenIdx i)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (evenIdx i))]
      simp only [↓reduceIte, one_mul]
      refine Finset.prod_congr rfl (fun s hs => by simp [(Finset.mem_erase.mp hs).1])
    have hE : ∏ l : Fin k,
        (if evenIdx l = evenIdx i then (1 : ℝ) else T (evenIdx l) - T (evenIdx i)) =
        ∏ l ∈ (Finset.univ : Finset (Fin k)).erase i, (T (evenIdx l) - T (evenIdx i)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, one_mul]
      refine Finset.prod_congr rfl (fun l hl => ?_)
      have hne : evenIdx l ≠ evenIdx i := fun h =>
        (Finset.mem_erase.mp hl).1
          (Fin.ext (by have := congr_arg Fin.val h; dsimp [evenIdx_val] at this; omega))
      simp [hne]
    have hO : ∏ j : Fin k,
        (if oddIdx j = evenIdx i then (1 : ℝ) else T (oddIdx j) - T (evenIdx i)) =
        ∏ j : Fin k, (T (oddIdx j) - T (evenIdx i)) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have hne : oddIdx j ≠ evenIdx i := fun h => by
        have := congr_arg Fin.val h; dsimp [oddIdx_val, evenIdx_val] at this; omega
      simp [hne]
    rw [hLHS, hE, hO] at hsplit
    simpa [Function.comp_apply] using hsplit.symm
  have hQbPb : ∀ j : Fin k,
      crossB (optVal T ∘ (fun l : Fin k => some (evenIdx l))) (T ∘ oddIdx) j *
        prodB (T ∘ oddIdx) j =
      -gridDenom T (oddIdx j) := by
    intro j
    rw [gridDenom_eq]; unfold crossB prodB optVal
    have hsplit := prod_fin_two_mul
      (fun s : Fin (2 * k) => if s = oddIdx j then (1 : ℝ) else T (oddIdx j) - T s)
    have hLHS : ∏ s : Fin (2 * k),
        (if s = oddIdx j then (1 : ℝ) else T (oddIdx j) - T s) =
        -∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase (oddIdx j), (T s - T (oddIdx j)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (oddIdx j))]
      simp only [↓reduceIte, one_mul]
      have hcon : ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase (oddIdx j),
            (if s = oddIdx j then (1 : ℝ) else T (oddIdx j) - T s) =
          ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase (oddIdx j),
            (-1 : ℝ) * (T s - T (oddIdx j)) :=
        Finset.prod_congr rfl
          (fun s hs => by simp only [(Finset.mem_erase.mp hs).1, ite_false]; ring)
      rw [hcon, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hodd : (-1 : ℝ) ^ (2 * k - 1) = -1 := by
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 j)
        have : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
        rw [this, pow_succ, pow_mul]; norm_num
      rw [hodd]; ring
    have hE : ∏ i : Fin k,
        (if evenIdx i = oddIdx j then (1 : ℝ) else T (oddIdx j) - T (evenIdx i)) =
        ∏ i : Fin k, (T (oddIdx j) - T (evenIdx i)) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hne : evenIdx i ≠ oddIdx j := fun h => by
        have := congr_arg Fin.val h; dsimp [evenIdx_val, oddIdx_val] at this; omega
      simp [hne]
    have hO : ∏ l : Fin k, (if oddIdx l = oddIdx j then (1 : ℝ) else T (oddIdx j) - T (oddIdx l)) =
        ∏ l ∈ (Finset.univ : Finset (Fin k)).erase j, (T (oddIdx j) - T (oddIdx l)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, one_mul]
      refine Finset.prod_congr rfl (fun l hl => ?_)
      have hne : oddIdx l ≠ oddIdx j := fun h =>
        (Finset.mem_erase.mp hl).1
          (Fin.ext (by have := congr_arg Fin.val h; dsimp [oddIdx_val] at this; omega))
      simp [hne]
    rw [hLHS, hE, hO] at hsplit
    simpa [Function.comp_apply] using hsplit.symm
  unfold moveDelta1D fullCase1Move
  change (∑ j : Fin k,
      if oddIdx j = r then case1Q T (fun i => some (evenIdx i)) oddIdx A j else 0) -
    (∑ i : Fin k,
      if some (evenIdx i) = some r then case1P T (fun l => some (evenIdx l)) oddIdx A i else 0) = _
  by_cases hpar : r.1 % 2 = 0
  · let i0 : Fin k := ⟨r.1 / 2, by omega⟩
    have hr : r = evenIdx i0 := Fin.ext (by dsimp [evenIdx_val, i0]; omega)
    rw [hr]
    have hsumQ : ∑ j : Fin k, (if oddIdx j = evenIdx i0 then
        case1Q T (fun i => some (evenIdx i)) oddIdx A j else 0) = 0 :=
      Finset.sum_eq_zero (fun j _ => by
        have hne : oddIdx j ≠ evenIdx i0 := fun h => by
          have := congr_arg Fin.val h; dsimp [oddIdx_val, evenIdx_val] at this; omega
        simp [hne])
    have hsumP : ∑ i : Fin k, (if some (evenIdx i) = some (evenIdx i0) then
        case1P T (fun l => some (evenIdx l)) oddIdx A i else 0) =
        case1P T (fun l => some (evenIdx l)) oddIdx A i0 := by
      rw [Finset.sum_eq_single i0]
      · simp
      · intro i _ hine
        have hne : evenIdx i ≠ evenIdx i0 := fun h =>
          hine (Fin.ext (by have := congr_arg Fin.val h; dsimp [evenIdx_val] at this; omega))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ i0)).elim
    rw [hsumQ, hsumP, zero_sub]
    unfold case1P
    rw [hPaQa i0]
    simp [optVal, neg_div]
  · let j0 : Fin k := ⟨r.1 / 2, by omega⟩
    have hr : r = oddIdx j0 := Fin.ext (by dsimp [oddIdx_val, j0]; omega)
    rw [hr]
    have hsumP : ∑ i : Fin k, (if some (evenIdx i) = some (oddIdx j0) then
        case1P T (fun l => some (evenIdx l)) oddIdx A i else 0) = 0 :=
      Finset.sum_eq_zero (fun i _ => by
        have hne : evenIdx i ≠ oddIdx j0 := fun h => by
          have := congr_arg Fin.val h; dsimp [evenIdx_val, oddIdx_val] at this; omega
        simp [hne])
    have hsumQ : ∑ j : Fin k, (if oddIdx j = oddIdx j0 then
        case1Q T (fun l => some (evenIdx l)) oddIdx A j else 0) =
        case1Q T (fun l => some (evenIdx l)) oddIdx A j0 := by
      rw [Finset.sum_eq_single j0]
      · simp
      · intro j _ hjne
        have hne : oddIdx j ≠ oddIdx j0 := fun h =>
          hjne (Fin.ext (by have := congr_arg Fin.val h; dsimp [oddIdx_val] at this; omega))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ j0)).elim
    rw [hsumQ, hsumP, sub_zero]
    unfold case1Q
    rw [hQbPb j0, div_neg, neg_div]

lemma fullCase2Move_delta {k : ℕ} {T : Fin (2 * k) → ℝ} (hT : StrictMono T)
    (hT0 : ∀ r, 0 < T r) (B : Polynomial ℝ) (r : Fin (2 * k)) :
    moveDelta1D T (fullCase2Move B) r = T r * (B.eval (-T r)) ^ 2 / gridDenom T r := by
  classical
  let aIdx : Fin (k + 1) → Option (Fin (2 * k)) := Fin.cases none (fun i => some (oddIdx i))
  have hPaQa : ∀ i : Fin k,
      prodA (optVal T ∘ aIdx) i.succ * crossA (optVal T ∘ aIdx) (T ∘ evenIdx) i.succ =
      -T (oddIdx i) * gridDenom T (oddIdx i) := by
    intro i
    rw [gridDenom_eq]; unfold prodA crossA
    have hsplit := prod_fin_two_mul
      (fun s : Fin (2 * k) => if s = oddIdx i then (1 : ℝ) else T s - T (oddIdx i))
    have hLHS : ∏ s : Fin (2 * k),
        (if s = oddIdx i then (1 : ℝ) else T s - T (oddIdx i)) =
        ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase (oddIdx i), (T s - T (oddIdx i)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (oddIdx i))]
      simp only [↓reduceIte, one_mul]
      refine Finset.prod_congr rfl (fun s hs => by simp [(Finset.mem_erase.mp hs).1])
    have hE : ∏ j : Fin k,
        (if evenIdx j = oddIdx i then (1 : ℝ) else T (evenIdx j) - T (oddIdx i)) =
        ∏ j : Fin k, (T (evenIdx j) - T (oddIdx i)) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have hne : evenIdx j ≠ oddIdx i := fun h => by
        have := congr_arg Fin.val h; dsimp [evenIdx_val, oddIdx_val] at this; omega
      simp [hne]
    have hO : ∏ l : Fin k, (if oddIdx l = oddIdx i then (1 : ℝ) else T (oddIdx l) - T (oddIdx i)) =
        ∏ l ∈ (Finset.univ : Finset (Fin k)).erase i, (T (oddIdx l) - T (oddIdx i)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, one_mul]
      refine Finset.prod_congr rfl (fun l hl => ?_)
      have hne : oddIdx l ≠ oddIdx i := fun h =>
        (Finset.mem_erase.mp hl).1
          (Fin.ext (by have := congr_arg Fin.val h; dsimp [oddIdx_val] at this; omega))
      simp [hne]
    rw [hLHS, hE, hO] at hsplit
    have hP0 : ∏ l ∈ (Finset.univ : Finset (Fin (k + 1))).erase i.succ,
          ((optVal T ∘ aIdx) l - (optVal T ∘ aIdx) i.succ) =
        (-T (oddIdx i)) *
          ∏ l ∈ (Finset.univ : Finset (Fin k)).erase i, (T (oddIdx l) - T (oddIdx i)) := by
      have h0mem : (0 : Fin (k + 1)) ∈ (Finset.univ : Finset (Fin (k + 1))).erase i.succ :=
        Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i |>.symm, Finset.mem_univ 0⟩
      rw [← Finset.mul_prod_erase _ _ h0mem]
      have hval0 : (optVal T ∘ aIdx) 0 - (optVal T ∘ aIdx) i.succ = -T (oddIdx i) := by
        simp [aIdx, optVal]
      rw [hval0]
      congr 1
      have hbij : ((Finset.univ : Finset (Fin (k + 1))).erase i.succ).erase 0 =
          ((Finset.univ : Finset (Fin k)).erase i).image Fin.succ := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
        cases x using Fin.cases with
        | zero => simp
        | succ x' =>
          constructor
          · intro ⟨_, hne⟩; exact ⟨x', fun h => hne (congr_arg Fin.succ h), rfl⟩
          · rintro ⟨y, hy, hyeq⟩
            exact ⟨Fin.succ_ne_zero x', fun h => hy (Fin.succ_inj.mp (hyeq.trans h))⟩
      rw [hbij, Finset.prod_image (fun _ _ _ _ h => Fin.succ_inj.mp h)]
      refine Finset.prod_congr rfl (fun l _ => by simp [aIdx, optVal])
    rw [hP0]
    have hC0 : ∏ j : Fin k, ((T ∘ evenIdx) j - (optVal T ∘ aIdx) i.succ) =
        ∏ j : Fin k, (T (evenIdx j) - T (oddIdx i)) :=
      Finset.prod_congr rfl (fun j _ => by simp [aIdx, optVal])
    rw [hC0]
    calc (-T (oddIdx i) * ∏ l ∈ Finset.univ.erase i, (T (oddIdx l) - T (oddIdx i))) *
          ∏ j : Fin k, (T (evenIdx j) - T (oddIdx i))
        = -T (oddIdx i) * ((∏ j : Fin k, (T (evenIdx j) - T (oddIdx i))) *
            ∏ l ∈ Finset.univ.erase i, (T (oddIdx l) - T (oddIdx i))) := by ring
      _ = -T (oddIdx i) * ∏ s ∈ Finset.univ.erase (oddIdx i), (T s - T (oddIdx i)) := by
          rw [← hsplit]
  have hQbPb : ∀ j : Fin k,
      -(crossB (optVal T ∘ aIdx) (T ∘ evenIdx) j * prodB (T ∘ evenIdx) j) =
      T (evenIdx j) * gridDenom T (evenIdx j) := by
    intro j
    rw [gridDenom_eq]; unfold crossB prodB
    have hsplit := prod_fin_two_mul
      (fun s : Fin (2 * k) => if s = evenIdx j then (1 : ℝ) else T (evenIdx j) - T s)
    have hLHS : ∏ s : Fin (2 * k),
        (if s = evenIdx j then (1 : ℝ) else T (evenIdx j) - T s) =
        -∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase (evenIdx j), (T s - T (evenIdx j)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (evenIdx j))]
      simp only [↓reduceIte, one_mul]
      have hcon : ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase (evenIdx j),
            (if s = evenIdx j then (1 : ℝ) else T (evenIdx j) - T s) =
          ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase (evenIdx j),
            (-1 : ℝ) * (T s - T (evenIdx j)) :=
        Finset.prod_congr rfl
          (fun s hs => by simp only [(Finset.mem_erase.mp hs).1, ite_false]; ring)
      rw [hcon, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hodd : (-1 : ℝ) ^ (2 * k - 1) = -1 := by
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 j)
        have : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
        rw [this, pow_succ, pow_mul]; norm_num
      rw [hodd]; ring
    have hE : ∏ l : Fin k,
        (if evenIdx l = evenIdx j then (1 : ℝ) else T (evenIdx j) - T (evenIdx l)) =
        ∏ l ∈ (Finset.univ : Finset (Fin k)).erase j, (T (evenIdx j) - T (evenIdx l)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, one_mul]
      refine Finset.prod_congr rfl (fun l hl => ?_)
      have hne : evenIdx l ≠ evenIdx j := fun h =>
        (Finset.mem_erase.mp hl).1
          (Fin.ext (by have := congr_arg Fin.val h; dsimp [evenIdx_val] at this; omega))
      simp [hne]
    have hO : ∏ i : Fin k,
        (if oddIdx i = evenIdx j then (1 : ℝ) else T (evenIdx j) - T (oddIdx i)) =
        ∏ i : Fin k, (T (evenIdx j) - T (oddIdx i)) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hne : oddIdx i ≠ evenIdx j := fun h => by
        have := congr_arg Fin.val h; dsimp [oddIdx_val, evenIdx_val] at this; omega
      simp [hne]
    rw [hLHS, hE, hO] at hsplit
    have hC0 : ∏ i : Fin (k + 1), ((T ∘ evenIdx) j - (optVal T ∘ aIdx) i) =
        T (evenIdx j) * ∏ i : Fin k, (T (evenIdx j) - T (oddIdx i)) := by
      rw [Fin.prod_univ_succ]
      simp [aIdx, optVal]
    rw [hC0]
    have hP0 : ∏ l ∈ (Finset.univ : Finset (Fin k)).erase j, ((T ∘ evenIdx) j - (T ∘ evenIdx) l) =
        ∏ l ∈ (Finset.univ : Finset (Fin k)).erase j, (T (evenIdx j) - T (evenIdx l)) := rfl
    rw [hP0]
    calc -(T (evenIdx j) * (∏ i : Fin k, (T (evenIdx j) - T (oddIdx i))) *
          ∏ l ∈ Finset.univ.erase j, (T (evenIdx j) - T (evenIdx l)))
        = T (evenIdx j) * (-((∏ l ∈ Finset.univ.erase j, (T (evenIdx j) - T (evenIdx l))) *
            ∏ i : Fin k, (T (evenIdx j) - T (oddIdx i)))) := by ring
      _ = T (evenIdx j) * ∏ s ∈ Finset.univ.erase (evenIdx j), (T s - T (evenIdx j)) := by
          rw [← hsplit, neg_neg]
  unfold moveDelta1D fullCase2Move
  change (∑ j : Fin k, if evenIdx j = r then case2Q T aIdx evenIdx (X * B) j else 0) -
    (∑ i : Fin (k + 1), if aIdx i = some r then case2P T aIdx evenIdx (X * B) i else 0) = _
  by_cases hpar : r.1 % 2 = 0
  · let j0 : Fin k := ⟨r.1 / 2, by omega⟩
    have hr : r = evenIdx j0 := Fin.ext (by dsimp [evenIdx_val, j0]; omega)
    rw [hr]
    have hsumP : ∑ i : Fin (k + 1),
        (if aIdx i = some (evenIdx j0) then case2P T aIdx evenIdx (X * B) i else 0) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      cases i using Fin.cases with
      | zero => simp [aIdx]
      | succ i' =>
        have hne : oddIdx i' ≠ evenIdx j0 := fun h => by
          have := congr_arg Fin.val h; dsimp [oddIdx_val, evenIdx_val] at this; omega
        simp [aIdx, hne]
    have hsumQ : ∑ j : Fin k,
        (if evenIdx j = evenIdx j0 then case2Q T aIdx evenIdx (X * B) j else 0) =
        case2Q T aIdx evenIdx (X * B) j0 := by
      rw [Finset.sum_eq_single j0]
      · simp
      · intro j _ hjne
        have hne : evenIdx j ≠ evenIdx j0 := fun h =>
          hjne (Fin.ext (by have := congr_arg Fin.val h; dsimp [evenIdx_val] at this; omega))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ j0)).elim
    rw [hsumQ, hsumP, sub_zero]
    unfold case2Q
    rw [hQbPb j0, eval_mul, eval_X, mul_pow, neg_sq]
    have hneT : T (evenIdx j0) ≠ 0 := (hT0 _).ne'
    have hneD : gridDenom T (evenIdx j0) ≠ 0 := gridDenom_ne_zero hT _
    field_simp
  · let i0 : Fin k := ⟨r.1 / 2, by omega⟩
    have hr : r = oddIdx i0 := Fin.ext (by dsimp [oddIdx_val, i0]; omega)
    rw [hr]
    have hsumQ : ∑ j : Fin k,
        (if evenIdx j = oddIdx i0 then case2Q T aIdx evenIdx (X * B) j else 0) = 0 :=
      Finset.sum_eq_zero (fun j _ => by
        have hne : evenIdx j ≠ oddIdx i0 := fun h => by
          have := congr_arg Fin.val h; dsimp [evenIdx_val, oddIdx_val] at this; omega
        simp [hne])
    have hsumP : ∑ i : Fin (k + 1),
        (if aIdx i = some (oddIdx i0) then case2P T aIdx evenIdx (X * B) i else 0) =
        case2P T aIdx evenIdx (X * B) i0.succ := by
      rw [Finset.sum_eq_single i0.succ]
      · simp [aIdx]
      · intro i _ hine
        cases i using Fin.cases with
        | zero => simp [aIdx]
        | succ i' =>
          have hne : oddIdx i' ≠ oddIdx i0 := fun h =>
            hine (congr_arg Fin.succ (Fin.ext
              (by have := congr_arg Fin.val h; dsimp [oddIdx_val] at this; omega)))
          simp [aIdx, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsumQ, hsumP, zero_sub]
    unfold case2P
    rw [hPaQa i0]
    simp only [aIdx, Fin.cases_succ, optVal, eval_mul, eval_X, mul_pow, neg_sq]
    have hneT : T (oddIdx i0) ≠ 0 := (hT0 _).ne'
    have hneD : gridDenom T (oddIdx i0) ≠ 0 := gridDenom_ne_zero hT _
    field_simp

/-! ### Part 3: Batch List Builders (Raises & Scaled TIPG Iterations) -/

/-- Raises mass `w i ≥ 0` from `(i, j)` to `(target, j)` for each `i` in `idxs` (horizontal)
or from `(j, i)` to `(j, target)` (vertical), assuming `T i < T target`. -/
@[expose] noncomputable def batchRaises {M : ℕ} (T : Fin M → ℝ) (isHoriz : Bool)
    (line target : Fin M)
    (w : Fin M → ℝ) (idxs : List (Fin M)) : List (EPGStep M) :=
  idxs.map (fun src => ⟨isHoriz, line, raiseMove T src target (w src)⟩)

lemma batchRaises_valid_and_apply {M : ℕ} {T : Fin M → ℝ}
    (isHoriz : Bool) (line target : Fin M) (w : Fin M → ℝ)
    (hw : ∀ r, 0 ≤ w r) (idxs : List (Fin M)) (hnodup : idxs.Nodup)
    (hlt : ∀ r ∈ idxs, T r < T target)
    (μ : Fin M → Fin M → ℝ) (hμ0 : ∀ i j, 0 ≤ μ i j)
    (hμ_ge : ∀ r ∈ idxs, w r ≤ if isHoriz then μ r line else μ line r) :
    ValidEPGSteps T μ (batchRaises T isHoriz line target w idxs) ∧
    applySteps T μ (batchRaises T isHoriz line target w idxs) =
      fun i j =>
        μ i j +
          if isHoriz then
            if j = line then
              (if i = target then (idxs.map w).sum else 0) - (if i ∈ idxs then w i else 0)
            else 0
          else
            if i = line then
              (if j = target then (idxs.map w).sum else 0) - (if j ∈ idxs then w j else 0)
            else 0 := by
  induction idxs generalizing μ with
  | nil =>
    refine ⟨trivial, ?_⟩
    ext i j; simp [batchRaises, applySteps_nil]
  | cons src rest ih =>
    have ⟨hsrc_not_in, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    have hsrc_lt : T src < T target := hlt src (List.mem_cons_self ..)
    have hsrc_ne : src ≠ target := fun h => by subst h; exact lt_irrefl _ hsrc_lt
    let s0 : EPGStep M := ⟨isHoriz, line, raiseMove T src target (w src)⟩
    let μ1 : Fin M → Fin M → ℝ := fun i j => μ i j + stepDelta T s0 i j
    have hδ0 : ∀ i j, stepDelta T s0 i j =
        if isHoriz then
          if j = line then (if target = i then w src else 0) - (if src = i then w src else 0)
          else 0
        else
          if i = line then (if target = j then w src else 0) - (if src = j then w src else 0)
          else 0 := by
      intro i j
      unfold stepDelta
      dsimp only [s0]
      cases isHoriz <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · by_cases hi : i = line <;> simp [hi, raiseMove_delta hsrc_lt (hw src)]
      · by_cases hj : j = line <;> simp [hj, raiseMove_delta hsrc_lt (hw src)]
    have hμ1_nonneg : ∀ i j, 0 ≤ μ1 i j := by
      intro i j
      dsimp only [μ1]
      rw [hδ0 i j]
      have hge := hμ_ge src (List.mem_cons_self ..)
      cases isHoriz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hge ⊢
      · by_cases hi : i = line
        · subst hi
          by_cases h1 : target = j <;> by_cases h2 : src = j
          · exact (hsrc_ne (h2.trans h1.symm)).elim
          · simp [h1, h2]; linarith [hμ0 i j, hw src]
          · subst h2; simp [h1]; linarith
          · simp [h1, h2, hμ0 i j]
        · simp [hi, hμ0 i j]
      · by_cases hj : j = line
        · subst hj
          by_cases h1 : target = i <;> by_cases h2 : src = i
          · exact (hsrc_ne (h2.trans h1.symm)).elim
          · simp [h1, h2]; linarith [hμ0 i j, hw src]
          · subst h2; simp [h1]; linarith
          · simp [h1, h2, hμ0 i j]
        · simp [hj, hμ0 i j]
    have hμ1_ge : ∀ r ∈ rest, w r ≤ if isHoriz then μ1 r line else μ1 line r := by
      intro r hr
      have hr_ne_src : src ≠ r := fun h => hsrc_not_in (h ▸ hr)
      have hr_lt : T r < T target := hlt r (List.mem_cons_of_mem _ hr)
      have hr_ne_tgt : target ≠ r := fun h => by subst h; exact lt_irrefl _ hr_lt
      have hge := hμ_ge r (List.mem_cons_of_mem _ hr)
      dsimp only [μ1]
      cases isHoriz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hge ⊢ <;>
        rw [hδ0] <;> simp [hr_ne_src, hr_ne_tgt, hge]
    obtain ⟨hval_rest, happ_rest⟩ := ih hrest_nodup
      (fun r hr => hlt r (List.mem_cons_of_mem _ hr)) μ1 hμ1_nonneg hμ1_ge
    refine ⟨⟨raiseMove_valid hsrc_lt (w src), hμ1_nonneg, hval_rest⟩, ?_⟩
    change applySteps T μ1 (batchRaises T isHoriz line target w rest) = _
    rw [happ_rest]
    ext i j
    dsimp only [μ1]
    rw [hδ0 i j]
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    cases isHoriz <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases hi : i = line
      · subst hi
        by_cases hjt : j = target
        · rw [hjt]
          have hnot_rest : target ∉ rest := fun h =>
            lt_irrefl _ (hlt target (List.mem_cons_of_mem _ h))
          simp [hsrc_ne, hsrc_ne.symm, hnot_rest]; ring
        · have hne' : target ≠ j := Ne.symm hjt
          by_cases hjs : j = src
          · rw [hjs]; simp [hsrc_ne, hsrc_ne.symm, hsrc_not_in]
          · have hns' : src ≠ j := Ne.symm hjs
            simp [hjt, hne', hjs, hns']
      · simp [hi]
    · by_cases hj : j = line
      · subst hj
        by_cases hit : i = target
        · rw [hit]
          have hnot_rest : target ∉ rest := fun h =>
            lt_irrefl _ (hlt target (List.mem_cons_of_mem _ h))
          simp [hsrc_ne, hsrc_ne.symm, hnot_rest]; ring
        · have hne' : target ≠ i := Ne.symm hit
          by_cases his : i = src
          · rw [his]; simp [hsrc_ne, hsrc_ne.symm, hsrc_not_in]
          · have hns' : src ≠ i := Ne.symm his
            simp [hit, hne', his, hns']
      · simp [hj]

/-- Applies one full horizontal or vertical EBM layer (a list of lines, each decomposed into
Case 1 + Case 2 scaled by `scale ≥ 0`). -/
@[expose] noncomputable def scaledEBMLayer {k : ℕ} (isHoriz : Bool) (scale : ℝ)
    (As Bs : Fin (2 * k) → Polynomial ℝ) (lines : List (Fin (2 * k))) : List (EPGStep (2 * k)) :=
  lines.flatMap (fun ln =>
    [⟨isHoriz, ln, fullCase1Move (C (Real.sqrt scale) * As ln)⟩,
     ⟨isHoriz, ln, fullCase2Move (C (Real.sqrt scale) * Bs ln)⟩])

lemma scaledEBMLayer_valid_and_apply {k : ℕ} (hk : 2 ≤ k) {T : Fin (2 * k) → ℝ}
    (hT : StrictMono T) (hT0 : ∀ r, 0 < T r) (isHoriz : Bool) {scale : ℝ} (hscale : 0 ≤ scale)
    (As Bs : Fin (2 * k) → Polynomial ℝ)
    (hAdeg : ∀ ln, (As ln).natDegree ≤ k - 1) (hBdeg : ∀ ln, (Bs ln).natDegree ≤ k - 2)
    (F : Fin (2 * k) → Fin (2 * k) → ℝ)
    (hF_decomp : ∀ ln r, F ln r =
      -((As ln).eval (-T r)) ^ 2 / gridDenom T r +
        T r * ((Bs ln).eval (-T r)) ^ 2 / gridDenom T r)
    (lines : List (Fin (2 * k))) (hnodup : lines.Nodup)
    (μ : Fin (2 * k) → Fin (2 * k) → ℝ) (hμ0 : ∀ i j, 0 ≤ μ i j)
    (hμ_buf : ∀ ln ∈ lines, ∀ r : Fin (2 * k),
      scale * |((As ln).eval (-T r)) ^ 2 / gridDenom T r| +
        scale * |T r * ((Bs ln).eval (-T r)) ^ 2 / gridDenom T r| ≤
        if isHoriz then μ r ln else μ ln r) :
    ValidEPGSteps T μ (scaledEBMLayer isHoriz scale As Bs lines) ∧
    applySteps T μ (scaledEBMLayer isHoriz scale As Bs lines) =
      fun i j =>
        μ i j +
          if isHoriz then
            if j ∈ lines then scale * F j i else 0
          else
            if i ∈ lines then scale * F i j else 0 := by
  have hsq : Real.sqrt scale ^ 2 = scale := Real.sq_sqrt hscale
  induction lines generalizing μ with
  | nil =>
    refine ⟨trivial, ?_⟩
    ext i j; simp [scaledEBMLayer, applySteps_nil]
  | cons ln rest ih =>
    have ⟨hln_not_in, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    let s1 : EPGStep (2 * k) := ⟨isHoriz, ln, fullCase1Move (C (Real.sqrt scale) * As ln)⟩
    let s2 : EPGStep (2 * k) := ⟨isHoriz, ln, fullCase2Move (C (Real.sqrt scale) * Bs ln)⟩
    let μ1 : Fin (2 * k) → Fin (2 * k) → ℝ := fun i j => μ i j + stepDelta T s1 i j
    let μ2 : Fin (2 * k) → Fin (2 * k) → ℝ := fun i j => μ1 i j + stepDelta T s2 i j
    have hd1 : ∀ r, moveDelta1D T s1.move r =
        scale * (-((As ln).eval (-T r)) ^ 2 / gridDenom T r) := by
      intro r
      dsimp only [s1]
      rw [fullCase1Move_delta hT, eval_mul, eval_C, mul_pow, hsq]
      ring
    have hd2 : ∀ r, moveDelta1D T s2.move r =
        scale * (T r * ((Bs ln).eval (-T r)) ^ 2 / gridDenom T r) := by
      intro r
      dsimp only [s2]
      rw [fullCase2Move_delta hT hT0, eval_mul, eval_C, mul_pow, hsq]
      ring
    have hμ1_nonneg : ∀ i j, 0 ≤ μ1 i j := by
      intro i j
      dsimp only [μ1, stepDelta]
      change 0 ≤ μ i j + if isHoriz then if j = ln then moveDelta1D T s1.move i else 0
        else if i = ln then moveDelta1D T s1.move j else 0
      cases isHoriz <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · by_cases hi : i = ln
        · subst hi
          have hb := hμ_buf i (List.mem_cons_self ..) j
          simp only [Bool.false_eq_true, ↓reduceIte] at hb
          simp only [ite_true, hd1 j]
          have h1 := mul_le_mul_of_nonneg_left
            (le_abs_self (((As i).eval (-T j)) ^ 2 / gridDenom T j)) hscale
          have h2 : 0 ≤ scale * |T j * ((Bs i).eval (-T j)) ^ 2 / gridDenom T j| :=
            mul_nonneg hscale (abs_nonneg _)
          have hrew : scale * (-((As i).eval (-T j)) ^ 2 / gridDenom T j) =
              -(scale * (((As i).eval (-T j)) ^ 2 / gridDenom T j)) := by ring
          linarith
        · simp [hi, hμ0 i j]
      · by_cases hj : j = ln
        · subst hj
          have hb := hμ_buf j (List.mem_cons_self ..) i
          simp only [↓reduceIte] at hb
          simp only [ite_true, hd1 i]
          have h1 := mul_le_mul_of_nonneg_left
            (le_abs_self (((As j).eval (-T i)) ^ 2 / gridDenom T i)) hscale
          have h2 : 0 ≤ scale * |T i * ((Bs j).eval (-T i)) ^ 2 / gridDenom T i| :=
            mul_nonneg hscale (abs_nonneg _)
          have hrew : scale * (-((As j).eval (-T i)) ^ 2 / gridDenom T i) =
              -(scale * (((As j).eval (-T i)) ^ 2 / gridDenom T i)) := by ring
          linarith
        · simp [hj, hμ0 i j]
    have hμ2_eq : ∀ i j, μ2 i j = μ i j +
        if isHoriz then (if j = ln then scale * F ln i else 0)
        else (if i = ln then scale * F ln j else 0) := by
      intro i j
      dsimp only [μ2, μ1, stepDelta]
      change μ i j + (if isHoriz then if j = ln then moveDelta1D T s1.move i else 0
          else if i = ln then moveDelta1D T s1.move j else 0) +
        (if isHoriz then if j = ln then moveDelta1D T s2.move i else 0
          else if i = ln then moveDelta1D T s2.move j else 0) = _
      cases isHoriz <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · by_cases hi : i = ln
        · subst hi; simp only [ite_true, hd1 j, hd2 j, hF_decomp i j]; ring
        · simp [hi]
      · by_cases hj : j = ln
        · subst hj; simp only [ite_true, hd1 i, hd2 i, hF_decomp j i]; ring
        · simp [hj]
    have hμ2_nonneg : ∀ i j, 0 ≤ μ2 i j := by
      intro i j
      rw [hμ2_eq i j]
      cases isHoriz <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · by_cases hi : i = ln
        · subst hi
          have hb := hμ_buf i (List.mem_cons_self ..) j
          simp only [Bool.false_eq_true, ↓reduceIte] at hb
          simp only [ite_true, hF_decomp i j]
          have h1 := mul_le_mul_of_nonneg_left
            (le_abs_self (((As i).eval (-T j)) ^ 2 / gridDenom T j)) hscale
          have h2 := mul_le_mul_of_nonneg_left
            (neg_abs_le (T j * ((Bs i).eval (-T j)) ^ 2 / gridDenom T j)) hscale
          have hrew : scale * (-((As i).eval (-T j)) ^ 2 / gridDenom T j +
              T j * ((Bs i).eval (-T j)) ^ 2 / gridDenom T j) =
              -(scale * (((As i).eval (-T j)) ^ 2 / gridDenom T j)) +
              scale * (T j * ((Bs i).eval (-T j)) ^ 2 / gridDenom T j) := by ring
          have hneg : scale * -|T j * ((Bs i).eval (-T j)) ^ 2 / gridDenom T j| =
              -(scale * |T j * ((Bs i).eval (-T j)) ^ 2 / gridDenom T j|) := by ring
          linarith
        · simp [hi, hμ0 i j]
      · by_cases hj : j = ln
        · subst hj
          have hb := hμ_buf j (List.mem_cons_self ..) i
          simp only [↓reduceIte] at hb
          simp only [ite_true, hF_decomp j i]
          have h1 := mul_le_mul_of_nonneg_left
            (le_abs_self (((As j).eval (-T i)) ^ 2 / gridDenom T i)) hscale
          have h2 := mul_le_mul_of_nonneg_left
            (neg_abs_le (T i * ((Bs j).eval (-T i)) ^ 2 / gridDenom T i)) hscale
          have hrew : scale * (-((As j).eval (-T i)) ^ 2 / gridDenom T i +
              T i * ((Bs j).eval (-T i)) ^ 2 / gridDenom T i) =
              -(scale * (((As j).eval (-T i)) ^ 2 / gridDenom T i)) +
              scale * (T i * ((Bs j).eval (-T i)) ^ 2 / gridDenom T i) := by ring
          have hneg : scale * -|T i * ((Bs j).eval (-T i)) ^ 2 / gridDenom T i| =
              -(scale * |T i * ((Bs j).eval (-T i)) ^ 2 / gridDenom T i|) := by ring
          linarith
        · simp [hj, hμ0 i j]
    have hμ2_buf : ∀ ln' ∈ rest, ∀ r : Fin (2 * k),
        scale * |((As ln').eval (-T r)) ^ 2 / gridDenom T r| +
          scale * |T r * ((Bs ln').eval (-T r)) ^ 2 / gridDenom T r| ≤
          if isHoriz then μ2 r ln' else μ2 ln' r := by
      intro ln' hln' r
      have hne : ln' ≠ ln := fun h => hln_not_in (h ▸ hln')
      have hb := hμ_buf ln' (List.mem_cons_of_mem _ hln') r
      cases isHoriz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;>
        rw [hμ2_eq] <;> simp [hne, hb]
    obtain ⟨hval_rest, happ_rest⟩ := ih hrest_nodup μ2 hμ2_nonneg hμ2_buf
    have hv1 : IsValidMove T s1.move :=
      fullCase1Move_valid hk hT (le_trans (natDegree_C_mul_le _ _) (hAdeg ln))
    have hv2 : IsValidMove T s2.move :=
      fullCase2Move_valid hk hT hT0 (le_trans (natDegree_C_mul_le _ _) (hBdeg ln))
    have hflat : scaledEBMLayer isHoriz scale As Bs (ln :: rest) =
        s1 :: s2 :: scaledEBMLayer isHoriz scale As Bs rest := rfl
    rw [hflat]
    refine ⟨⟨hv1, hμ1_nonneg, hv2, hμ2_nonneg, hval_rest⟩, ?_⟩
    rw [applySteps_cons, applySteps_cons]
    change applySteps T μ2 (scaledEBMLayer isHoriz scale As Bs rest) = _
    rw [happ_rest]
    ext i j
    rw [hμ2_eq i j]
    cases isHoriz <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
    · by_cases hi : i = ln
      · subst hi; simp [hln_not_in]
      · simp [hi]
    · by_cases hj : j = ln
      · subst hj; simp [hln_not_in]
      · simp [hj]

end

end Papers.arxiv_2507_04015
