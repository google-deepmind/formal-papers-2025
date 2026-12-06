module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Gennian Ge, "On the Maximum Size of
   Codes Under the Damerau-Levenshtein Metric", arXiv:2507.04806 (v1),
   https://arxiv.org/abs/2507.04806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04806.FrameworkAndRuns

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error Balls and Lower Bounds for Deletions and Asymmetric Transpositions

This module formalizes $0$-right shifts, $0$-left shifts, the asymmetric error ball
$\mathcal{B}_s^{t^+, t^-}(\mathbf{x})$, and Lemma VII.1 (`\label{lem_asyballsize}`,
lines 923–953) of Section VII (`\label{sec_boundasy}`) of Zuo Ye and Gennian Ge, "On the
Maximum Size of Codes Under the Damerau-Levenshtein Metric" (`arXiv:2507.04806v1`), under
standard Lean axioms.

## Main declarations

- **Asymmetric transpositions ($0$-right shifts $01 \to 10$ and $0$-left shifts $10 \to 01$)
  and error balls $\mathcal{B}_s^{t^+, t^-}(\mathbf{x})$**:
  `CanZeroRightShift0`, `zeroRightShift0`, `zeroRightShiftSphere1`, `zeroRightShiftSphere`,
  `zeroRightShiftBall`, `CanZeroLeftShift0`, `zeroLeftShift0`, `zeroLeftShiftSphere1`,
  `zeroLeftShiftSphere`, `zeroLeftShiftBall`, `HasAsyDelTransSeq`, `asyDelTransSphere`,
  `asyDelTransBall`, `IsAsyDelTransCode`.
- **Ball-size lower bound (Lemma VII.1)**:
  `lem_asyballsize_binom`, `lem_asyballsize`.

## Source correspondence

- Section VII (`\label{sec_boundasy}`, lines 923–953):
  - $0$-right shifts ($01 \to 10$) and $0$-left shifts ($10 \to 01$), and
    $\mathcal{B}_s^{t^+, t^-}(\mathbf{x})$ (lines 925–927): `CanZeroRightShift0`,
    `zeroRightShift0`, `CanZeroLeftShift0`, `zeroLeftShift0`, `HasAsyDelTransSeq`,
    `asyDelTransBall`, `IsAsyDelTransCode`.
  - Lemma VII.1 (`\label{lem_asyballsize}`, lines 928–936): `lem_asyballsize_binom`,
    `lem_asyballsize`.
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806

/-! ### Section 1: $0$-Right Shifts, $0$-Left Shifts, and $\mathcal{B}_s^{t^+, t^-}(\mathbf{x})$ -/

/-- A $0$-right shift ($01 \to 10$) is enabled at 0-indexed position $i$ in a binary word
$\mathbf{x}$ if $i + 1 < |\mathbf{x}|$, $x_i = 0$, and $x_{i+1} = 1$. -/
def CanZeroRightShift0 (x : List (Fin 2)) (i : ℕ) : Prop :=
  i + 1 < x.length ∧ x[i]? = some 0 ∧ x[i + 1]? = some 1

instance (x : List (Fin 2)) : DecidablePred (CanZeroRightShift0 x) := fun i ↦
  inferInstanceAs (Decidable (i + 1 < x.length ∧ x[i]? = some 0 ∧ x[i + 1]? = some 1))

/-- Apply a $0$-right shift at 0-indexed position $i$ of $\mathbf{x}$. -/
def zeroRightShift0 (x : List (Fin 2)) (i : ℕ) : List (Fin 2) :=
  transpose0 x i

/-- Single $0$-right-shift sphere: all words obtained from $\mathbf{x}$ by one $0$-right shift
($01 \to 10$). -/
def zeroRightShiftSphere1 (x : List (Fin 2)) : Finset (List (Fin 2)) :=
  ((Finset.range (x.length - 1)).filter (CanZeroRightShift0 x)).image (zeroRightShift0 x)

/-- Definitional unfolding of `zeroRightShiftSphere1`. -/
theorem zeroRightShiftSphere1_def (x : List (Fin 2)) :
    zeroRightShiftSphere1 x =
      ((Finset.range (x.length - 1)).filter (CanZeroRightShift0 x)).image (zeroRightShift0 x) :=
  rfl

@[simp, grind =]
theorem mem_zeroRightShiftSphere1 {x y : List (Fin 2)} :
    y ∈ zeroRightShiftSphere1 x ↔ ∃ i, CanZeroRightShift0 x i ∧ y = zeroRightShift0 x i := by
  simp only [zeroRightShiftSphere1, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨_, hval⟩, rfl⟩; exact ⟨i, hval, rfl⟩
  · rintro ⟨i, hval, rfl⟩; exact ⟨i, ⟨by have := hval.1; omega, hval⟩, rfl⟩

theorem canTranspose0_of_canZeroRightShift0 {x : List (Fin 2)} {i : ℕ}
    (h : CanZeroRightShift0 x i) : CanTranspose0 x i := by
  rcases h with ⟨hlt, h0, h1⟩
  have hx0 : x[i]'(by omega) = 0 :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h0)
  have hx1 : x[i + 1]'hlt = 1 :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans h1)
  refine ⟨hlt, ?_⟩; rw [hx0, hx1]; decide

theorem zeroRightShiftSphere1_subset_transSphere1 (x : List (Fin 2)) :
    zeroRightShiftSphere1 x ⊆ transSphere1 x := by
  intro y hy; rcases mem_zeroRightShiftSphere1.mp hy with ⟨i, hi, rfl⟩
  exact mem_transSphere1_iff.mpr ⟨i, canTranspose0_of_canZeroRightShift0 hi, rfl⟩

/-- The $t^+$-step $0$-right-shift sphere. -/
def zeroRightShiftSphere : ℕ → List (Fin 2) → Finset (List (Fin 2))
  | 0, x => {x}
  | tPlus + 1, x => (zeroRightShiftSphere tPlus x).biUnion zeroRightShiftSphere1

/-- The $t^+$-step $0$-right-shift ball (at most $t^+$ $0$-right shifts). -/
def zeroRightShiftBall (tPlus : ℕ) (x : List (Fin 2)) : Finset (List (Fin 2)) :=
  (Finset.range (tPlus + 1)).biUnion (fun i ↦ zeroRightShiftSphere i x)

/-- A $0$-left shift ($10 \to 01$) is enabled at 0-indexed position $i$ in a binary word
$\mathbf{x}$ if $i + 1 < |\mathbf{x}|$, $x_i = 1$, and $x_{i+1} = 0$. -/
def CanZeroLeftShift0 (x : List (Fin 2)) (i : ℕ) : Prop :=
  i + 1 < x.length ∧ x[i]? = some 1 ∧ x[i + 1]? = some 0

instance (x : List (Fin 2)) : DecidablePred (CanZeroLeftShift0 x) := fun i ↦
  inferInstanceAs (Decidable (i + 1 < x.length ∧ x[i]? = some 1 ∧ x[i + 1]? = some 0))

/-- Apply a $0$-left shift at 0-indexed position $i$ of $\mathbf{x}$. -/
def zeroLeftShift0 (x : List (Fin 2)) (i : ℕ) : List (Fin 2) :=
  transpose0 x i

/-- Single $0$-left-shift sphere: all words obtained from $\mathbf{x}$ by one $0$-left shift
($10 \to 01$). -/
def zeroLeftShiftSphere1 (x : List (Fin 2)) : Finset (List (Fin 2)) :=
  ((Finset.range (x.length - 1)).filter (CanZeroLeftShift0 x)).image (zeroLeftShift0 x)

/-- Definitional unfolding of `zeroLeftShiftSphere1`. -/
theorem zeroLeftShiftSphere1_def (x : List (Fin 2)) :
    zeroLeftShiftSphere1 x =
      ((Finset.range (x.length - 1)).filter (CanZeroLeftShift0 x)).image (zeroLeftShift0 x) :=
  rfl

@[simp, grind =]
theorem mem_zeroLeftShiftSphere1 {x y : List (Fin 2)} :
    y ∈ zeroLeftShiftSphere1 x ↔ ∃ i, CanZeroLeftShift0 x i ∧ y = zeroLeftShift0 x i := by
  simp only [zeroLeftShiftSphere1, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨_, hval⟩, rfl⟩; exact ⟨i, hval, rfl⟩
  · rintro ⟨i, hval, rfl⟩; exact ⟨i, ⟨by have := hval.1; omega, hval⟩, rfl⟩

theorem canTranspose0_of_canZeroLeftShift0 {x : List (Fin 2)} {i : ℕ}
    (h : CanZeroLeftShift0 x i) : CanTranspose0 x i := by
  rcases h with ⟨hlt, h1, h0⟩
  have hx1 : x[i]'(by omega) = 1 :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h1)
  have hx0 : x[i + 1]'hlt = 0 :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans h0)
  refine ⟨hlt, ?_⟩; rw [hx1, hx0]; decide

theorem zeroLeftShiftSphere1_subset_transSphere1 (x : List (Fin 2)) :
    zeroLeftShiftSphere1 x ⊆ transSphere1 x := by
  intro y hy; rcases mem_zeroLeftShiftSphere1.mp hy with ⟨i, hi, rfl⟩
  exact mem_transSphere1_iff.mpr ⟨i, canTranspose0_of_canZeroLeftShift0 hi, rfl⟩

/-- The $t^-$-step $0$-left-shift sphere. -/
def zeroLeftShiftSphere : ℕ → List (Fin 2) → Finset (List (Fin 2))
  | 0, x => {x}
  | tMinus + 1, x => (zeroLeftShiftSphere tMinus x).biUnion zeroLeftShiftSphere1

/-- The $t^-$-step $0$-left-shift ball (at most $t^-$ $0$-left shifts). -/
def zeroLeftShiftBall (tMinus : ℕ) (x : List (Fin 2)) : Finset (List (Fin 2)) :=
  (Finset.range (tMinus + 1)).biUnion (fun i ↦ zeroLeftShiftSphere i x)

/-- `HasAsyDelTransSeq s tPlus tMinus x y` holds if $\mathbf{y}$ is obtained from $\mathbf{x}$
by an arbitrary interleaved sequence of $s$ deletions, $t^+$ $0$-right shifts, and $t^-$ $0$-left
shifts. -/
inductive HasAsyDelTransSeq :
    ℕ → ℕ → ℕ → List (Fin 2) → List (Fin 2) → Prop
  | refl (x : List (Fin 2)) : HasAsyDelTransSeq 0 0 0 x x
  | del {s tPlus tMinus : ℕ} {x y z : List (Fin 2)} :
      HasAsyDelTransSeq s tPlus tMinus x y → z ∈ delBall 1 y →
      HasAsyDelTransSeq (s + 1) tPlus tMinus x z
  | rightShift {s tPlus tMinus : ℕ} {x y z : List (Fin 2)} :
      HasAsyDelTransSeq s tPlus tMinus x y → z ∈ zeroRightShiftSphere1 y →
      HasAsyDelTransSeq s (tPlus + 1) tMinus x z
  | leftShift {s tPlus tMinus : ℕ} {x y z : List (Fin 2)} :
      HasAsyDelTransSeq s tPlus tMinus x y → z ∈ zeroLeftShiftSphere1 y →
      HasAsyDelTransSeq s tPlus (tMinus + 1) x z

/-- The finset of binary words obtained from $\mathbf{x}$ by an arbitrary interleaved sequence of
$s$ deletions, $t^+$ $0$-right shifts, and $t^-$ $0$-left shifts. -/
def asyDelTransSphere : ℕ → ℕ → ℕ → List (Fin 2) → Finset (List (Fin 2))
  | 0, 0, 0, x => {x}
  | s + 1, 0, 0, x => (asyDelTransSphere s 0 0 x).biUnion (delBall 1)
  | 0, tPlus + 1, 0, x => (asyDelTransSphere 0 tPlus 0 x).biUnion zeroRightShiftSphere1
  | 0, 0, tMinus + 1, x => (asyDelTransSphere 0 0 tMinus x).biUnion zeroLeftShiftSphere1
  | s + 1, tPlus + 1, 0, x =>
      (asyDelTransSphere s (tPlus + 1) 0 x).biUnion (delBall 1) ∪
        (asyDelTransSphere (s + 1) tPlus 0 x).biUnion zeroRightShiftSphere1
  | s + 1, 0, tMinus + 1, x =>
      (asyDelTransSphere s 0 (tMinus + 1) x).biUnion (delBall 1) ∪
        (asyDelTransSphere (s + 1) 0 tMinus x).biUnion zeroLeftShiftSphere1
  | 0, tPlus + 1, tMinus + 1, x =>
      (asyDelTransSphere 0 tPlus (tMinus + 1) x).biUnion zeroRightShiftSphere1 ∪
        (asyDelTransSphere 0 (tPlus + 1) tMinus x).biUnion zeroLeftShiftSphere1
  | s + 1, tPlus + 1, tMinus + 1, x =>
      (asyDelTransSphere s (tPlus + 1) (tMinus + 1) x).biUnion (delBall 1) ∪
        (asyDelTransSphere (s + 1) tPlus (tMinus + 1) x).biUnion zeroRightShiftSphere1 ∪
        (asyDelTransSphere (s + 1) (tPlus + 1) tMinus x).biUnion zeroLeftShiftSphere1

@[simp, grind =]
theorem mem_asyDelTransSphere {s tPlus tMinus : ℕ} {x y : List (Fin 2)} :
    y ∈ asyDelTransSphere s tPlus tMinus x ↔ HasAsyDelTransSeq s tPlus tMinus x y := by
  have hmpr : ∀ {s tPlus tMinus : ℕ} {x y : List (Fin 2)},
      HasAsyDelTransSeq s tPlus tMinus x y → y ∈ asyDelTransSphere s tPlus tMinus x := by
    intro s tPlus tMinus x y h
    induction h with
    | refl x => simp [asyDelTransSphere]
    | @del s tPlus tMinus x y z _ hyz ih =>
      rcases tPlus with _ | tPlus <;> rcases tMinus with _ | tMinus <;>
        simp only [asyDelTransSphere, Finset.mem_union, Finset.mem_biUnion]
      exacts [⟨y, ih, hyz⟩, Or.inl ⟨y, ih, hyz⟩, Or.inl ⟨y, ih, hyz⟩, Or.inl (Or.inl ⟨y, ih, hyz⟩)]
    | @rightShift s tPlus tMinus x y z _ hyz ih =>
      rcases s with _ | s <;> rcases tMinus with _ | tMinus <;>
        simp only [asyDelTransSphere, Finset.mem_union, Finset.mem_biUnion]
      exacts [⟨y, ih, hyz⟩, Or.inl ⟨y, ih, hyz⟩, Or.inr ⟨y, ih, hyz⟩, Or.inl (Or.inr ⟨y, ih, hyz⟩)]
    | @leftShift s tPlus tMinus x y z _ hyz ih =>
      rcases s with _ | s <;> rcases tPlus with _ | tPlus <;>
        simp only [asyDelTransSphere, Finset.mem_union, Finset.mem_biUnion]
      exacts [⟨y, ih, hyz⟩, Or.inr ⟨y, ih, hyz⟩, Or.inr ⟨y, ih, hyz⟩, Or.inr ⟨y, ih, hyz⟩]
  have hmp : ∀ {k s tPlus tMinus : ℕ} {x y : List (Fin 2)},
      s + tPlus + tMinus = k →
      y ∈ asyDelTransSphere s tPlus tMinus x → HasAsyDelTransSeq s tPlus tMinus x y := by
    intro k; induction k with
    | zero =>
      intro s tPlus tMinus x y hk hy
      have h1 : s = 0 := by omega
      have h2 : tPlus = 0 := by omega
      have h3 : tMinus = 0 := by omega
      subst h1 h2 h3; simp only [asyDelTransSphere, Finset.mem_singleton] at hy; subst hy
      exact HasAsyDelTransSeq.refl y
    | succ k ih =>
      intro s tPlus tMinus x y hk hy
      rcases s with _ | s <;> rcases tPlus with _ | tPlus <;> rcases tMinus with _ | tMinus
      · omega
      · simp only [asyDelTransSphere, Finset.mem_biUnion] at hy; rcases hy with ⟨z, hz, hzy⟩
        exact HasAsyDelTransSeq.leftShift (ih (by omega) hz) hzy
      · simp only [asyDelTransSphere, Finset.mem_biUnion] at hy; rcases hy with ⟨z, hz, hzy⟩
        exact HasAsyDelTransSeq.rightShift (ih (by omega) hz) hzy
      · simp only [asyDelTransSphere, Finset.mem_union, Finset.mem_biUnion] at hy
        rcases hy with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
        · exact HasAsyDelTransSeq.rightShift (ih (by omega) hz) hzy
        · exact HasAsyDelTransSeq.leftShift (ih (by omega) hz) hzy
      · simp only [asyDelTransSphere, Finset.mem_biUnion] at hy; rcases hy with ⟨z, hz, hzy⟩
        exact HasAsyDelTransSeq.del (ih (by omega) hz) hzy
      · simp only [asyDelTransSphere, Finset.mem_union, Finset.mem_biUnion] at hy
        rcases hy with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
        · exact HasAsyDelTransSeq.del (ih (by omega) hz) hzy
        · exact HasAsyDelTransSeq.leftShift (ih (by omega) hz) hzy
      · simp only [asyDelTransSphere, Finset.mem_union, Finset.mem_biUnion] at hy
        rcases hy with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
        · exact HasAsyDelTransSeq.del (ih (by omega) hz) hzy
        · exact HasAsyDelTransSeq.rightShift (ih (by omega) hz) hzy
      · simp only [asyDelTransSphere, Finset.mem_union, Finset.mem_biUnion] at hy
        rcases hy with (⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩) | ⟨z, hz, hzy⟩
        · exact HasAsyDelTransSeq.del (ih (by omega) hz) hzy
        · exact HasAsyDelTransSeq.rightShift (ih (by omega) hz) hzy
        · exact HasAsyDelTransSeq.leftShift (ih (by omega) hz) hzy
  exact ⟨hmp rfl, hmpr⟩

/-- The asymmetric error ball $\mathcal{B}_s^{t^+, t^-}(\mathbf{x})$ of all binary sequences
obtained from $\mathbf{x}$ by $s$ deletions, at most $t^+$ $0$-right shifts, and at most $t^-$
$0$-left shifts. -/
def asyDelTransBall (s tPlus tMinus : ℕ) (x : List (Fin 2)) : Finset (List (Fin 2)) :=
  ((Finset.range (tPlus + 1)) ×ˢ (Finset.range (tMinus + 1))).biUnion fun p ↦
    asyDelTransSphere s p.1 p.2 x

/-- Definitional unfolding of `asyDelTransBall`. -/
theorem asyDelTransBall_def (s tPlus tMinus : ℕ) (x : List (Fin 2)) :
    asyDelTransBall s tPlus tMinus x =
      ((Finset.range (tPlus + 1)) ×ˢ (Finset.range (tMinus + 1))).biUnion fun p ↦
        asyDelTransSphere s p.1 p.2 x := rfl

@[simp, grind =]
theorem mem_asyDelTransBall {s tPlus tMinus : ℕ} {x y : List (Fin 2)} :
    y ∈ asyDelTransBall s tPlus tMinus x ↔
      ∃ tPlus' ≤ tPlus, ∃ tMinus' ≤ tMinus, HasAsyDelTransSeq s tPlus' tMinus' x y := by
  simp only [asyDelTransBall, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, mem_asyDelTransSphere, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- A binary code $\mathcal{C} \subseteq \{0, 1\}^n$ corrects $s$ deletions, at most $t^+$
$0$-right shifts, and at most $t^-$ $0$-left shifts if
$\mathcal{B}_s^{t^+, t^-}(\mathbf{x}) \cap \mathcal{B}_s^{t^+, t^-}(\mathbf{y}) = \emptyset$
for all distinct $\mathbf{x}, \mathbf{y} \in \mathcal{C}$. -/
def IsAsyDelTransCode (s tPlus tMinus : ℕ) (C : Finset (List (Fin 2))) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
    Disjoint (asyDelTransBall s tPlus tMinus x) (asyDelTransBall s tPlus tMinus y)

/-- Definitional unfolding of `IsAsyDelTransCode`. -/
theorem isAsyDelTransCode_def (s tPlus tMinus : ℕ) (C : Finset (List (Fin 2))) :
    IsAsyDelTransCode s tPlus tMinus C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        Disjoint (asyDelTransBall s tPlus tMinus x) (asyDelTransBall s tPlus tMinus y) :=
  Iff.rfl

theorem isAsyDelTransCode_iff_isChannelCode (s tPlus tMinus : ℕ) (C : Finset (List (Fin 2))) :
    IsAsyDelTransCode s tPlus tMinus C ↔ IsChannelCode (asyDelTransBall s tPlus tMinus) C :=
  Iff.rfl

/-! #### Structural properties of `asyDelTransBall` -/

private theorem transpose0_append_left (u : List (Fin 2)) {v : List (Fin 2)} {i : ℕ}
    (hlt : i + 1 < v.length) :
    u ++ transpose0 v i = transpose0 (u ++ v) (u.length + i) := by
  rcases transpose0_eq_split v hlt with ⟨_, htv⟩
  have htake : (u ++ v).take (u.length + i) = u ++ v.take i := by
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hdrop : (u ++ v).drop (u.length + i + 2) = v.drop (i + 2) := by
    rw [List.drop_append, List.drop_of_length_le (by omega),
      show u.length + i + 2 - u.length = i + 2 by omega]; simp
  have hg0 : (u ++ v)[u.length + i]'(by simp; omega) = v[i] := by
    rw [List.getElem_append_right (Nat.le_add_right u.length i)]; simp
  have hg1 : (u ++ v)[u.length + i + 1]'(by simp; omega) = v[i + 1] := by
    rw [List.getElem_append_right (by omega)]; congr 1; omega
  rcases transpose0_eq_split (u ++ v) (by simp; omega : u.length + i + 1 < (u ++ v).length) with
    ⟨_, htu⟩
  rw [htu, htake, hdrop, hg0, hg1, htv, List.append_assoc]

private theorem zeroRightShiftSphere1_append_left (u : List (Fin 2)) {v y : List (Fin 2)}
    (hy : y ∈ zeroRightShiftSphere1 v) : u ++ y ∈ zeroRightShiftSphere1 (u ++ v) := by
  rcases mem_zeroRightShiftSphere1.mp hy with ⟨i, ⟨hlt, h0, h1⟩, rfl⟩
  refine mem_zeroRightShiftSphere1.mpr ⟨u.length + i, ⟨by simp; omega, ?_, ?_⟩,
    transpose0_append_left u hlt⟩
  · rw [List.getElem?_append_right (Nat.le_add_right u.length i)]; simpa using h0
  · rw [List.getElem?_append_right (by omega)]; simpa [Nat.add_assoc] using h1

private theorem zeroLeftShiftSphere1_append_left (u : List (Fin 2)) {v y : List (Fin 2)}
    (hy : y ∈ zeroLeftShiftSphere1 v) : u ++ y ∈ zeroLeftShiftSphere1 (u ++ v) := by
  rcases mem_zeroLeftShiftSphere1.mp hy with ⟨i, ⟨hlt, h1, h0⟩, rfl⟩
  refine mem_zeroLeftShiftSphere1.mpr ⟨u.length + i, ⟨by simp; omega, ?_, ?_⟩,
    transpose0_append_left u hlt⟩
  · rw [List.getElem?_append_right (Nat.le_add_right u.length i)]; simpa using h1
  · rw [List.getElem?_append_right (by omega)]; simpa [Nat.add_assoc] using h0

private theorem delBall1_append_right_asy (v : List (Fin 2)) {u y : List (Fin 2)}
    (hy : y ∈ delBall 1 u) : y ++ v ∈ delBall 1 (u ++ v) := by
  rcases mem_delBall.mp hy with ⟨hsub, _⟩
  exact mem_delBall.mpr ⟨hsub.append (List.Sublist.refl v), by simp; omega⟩

theorem append_mem_asyDelTransBall {s tPlus tMinus : ℕ}
    {u u' v v' : List (Fin 2)}
    (hu : u' ∈ delBall s u) (hv : v' ∈ asyDelTransBall 0 tPlus tMinus v) :
    u' ++ v' ∈ asyDelTransBall s tPlus tMinus (u ++ v) := by
  rcases mem_asyDelTransBall.mp hv with ⟨tPlus', htPlus, tMinus', htMinus, hseq⟩
  rw [mem_asyDelTransBall]; refine ⟨tPlus', htPlus, tMinus', htMinus, ?_⟩
  clear hv htPlus htMinus
  have hdel : HasAsyDelTransSeq s 0 0 (u ++ v) (u' ++ v) := by
    induction s generalizing u' with
    | zero =>
      simp only [delBall_zero, Finset.mem_singleton] at hu; subst hu; exact HasAsyDelTransSeq.refl _
    | succ s ih =>
      rw [delBall_add] at hu; rcases Finset.mem_biUnion.mp hu with ⟨w, hw, hu'w⟩
      exact HasAsyDelTransSeq.del (ih hw) (delBall1_append_right_asy v hu'w)
  suffices ∀ {s₀ tP tM : ℕ} {w w' : List (Fin 2)},
      HasAsyDelTransSeq s₀ tP tM w w' → s₀ = 0 → w = v →
      HasAsyDelTransSeq s tP tM (u ++ v) (u' ++ w') from
    this hseq rfl rfl
  intro s₀ tP tM w w' hs'
  induction hs' with
  | refl _ => rintro _ rfl; exact hdel
  | del _ _ _ => rintro ⟨⟩ _
  | rightShift _ hzy ih =>
    rintro rfl rfl
    exact HasAsyDelTransSeq.rightShift (ih rfl rfl) (zeroRightShiftSphere1_append_left u' hzy)
  | leftShift _ hzy ih =>
    rintro rfl rfl
    exact HasAsyDelTransSeq.leftShift (ih rfl rfl) (zeroLeftShiftSphere1_append_left u' hzy)

theorem length_eq_of_mem_asyDelTransBall {s tPlus tMinus : ℕ} {x y : List (Fin 2)}
    (h : y ∈ asyDelTransBall s tPlus tMinus x) : y.length + s = x.length := by
  rcases mem_asyDelTransBall.mp h with ⟨_, htP, _, htM, hseq⟩; clear h htP htM
  induction hseq with
  | refl _ => rfl
  | del _ hzy ih => have h1 := (mem_delBall.mp hzy).2; omega
  | rightShift _ hzy ih =>
    have h1 := length_eq_of_mem_transSphere1 (zeroRightShiftSphere1_subset_transSphere1 _ hzy)
    omega
  | leftShift _ hzy ih =>
    have h1 := length_eq_of_mem_transSphere1 (zeroLeftShiftSphere1_subset_transSphere1 _ hzy)
    omega

theorem asyDelTransBall_subset_wordsOfLength {s tPlus tMinus n : ℕ} {x : List (Fin 2)}
    (hx : x.length = n) (hs : s ≤ n) :
    asyDelTransBall s tPlus tMinus x ⊆ wordsOfLength 2 (n - s) := by
  intro y hy; rw [mem_wordsOfLength]; have := length_eq_of_mem_asyDelTransBall hy; omega

theorem runCount_le_of_mem_asyDelTransBall {s tPlus tMinus : ℕ} {x y : List (Fin 2)}
    (h : y ∈ asyDelTransBall s tPlus tMinus x) :
    runCount y ≤ runCount x + 2 * tPlus + 2 * tMinus := by
  rcases mem_asyDelTransBall.mp h with ⟨tPlus', htPlus, tMinus', htMinus, hseq⟩
  have hrec : runCount y ≤ runCount x + 2 * tPlus' + 2 * tMinus' := by
    clear h htPlus htMinus
    induction hseq with
    | refl _ => omega
    | del _ hzy ih => have h1 := runCount_le_of_mem_delBall_one hzy; omega
    | rightShift _ hzy ih =>
      have h1 := runCount_le_add_two_of_mem_transSphere1
        (zeroRightShiftSphere1_subset_transSphere1 _ hzy); omega
    | leftShift _ hzy ih =>
      have h1 := runCount_le_add_two_of_mem_transSphere1
        (zeroLeftShiftSphere1_subset_transSphere1 _ hzy); omega
  omega

/-! #### Section 2: Lemma VII.1 (`\label{lem_asyballsize}`) -/

private theorem choose_pow_le_real_asy {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ((m : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose m k : ℝ) := by
  have hnat : m ^ k ≤ k ^ k * Nat.choose m k := by
    have hfact : k.factorial * m ^ k ≤ k.factorial * (k ^ k * Nat.choose m k) := by
      have hprod1 : k.factorial * m ^ k = ∏ j ∈ Finset.range k, ((k - j) * m) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]; congr 1
        have hrefl := Finset.prod_range_reflect (fun j ↦ j + 1) k
        rw [Finset.prod_range_add_one_eq_factorial] at hrefl; rw [← hrefl]
        exact Finset.prod_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; omega
      have hprod2 : k ^ k * m.descFactorial k = ∏ j ∈ Finset.range k, (k * (m - j)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          Nat.descFactorial_eq_prod_range]
      rw [hprod1, Nat.mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose, hprod2]
      refine Finset.prod_le_prod fun j hj ↦ ?_
      have hjlt := Finset.mem_range.mp hj
      have hkj : k * j ≤ j * m := by rw [Nat.mul_comm j m]; exact Nat.mul_le_mul_right j hkm
      calc (k - j) * m = k * m - j * m := Nat.sub_mul k j m
        _ ≤ k * m - k * j := Nat.sub_le_sub_left hkj (k * m)
        _ = k * (m - j) := (Nat.mul_sub k m j).symm
    exact Nat.le_of_mul_le_mul_left hfact (Nat.factorial_pos k)
  have hreal : (m : ℝ) ^ k ≤ (k : ℝ) ^ k * (Nat.choose m k : ℝ) := by exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  rw [div_pow, div_le_iff₀ hk_pos]; linarith

private theorem pow_sub_div_le_choose_asy {a b c k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hab : b + c * k ≤ a) (ham : a ≤ b + c * m) :
    (((a : ℝ) - (b : ℝ)) / ((c : ℝ) * (k : ℝ))) ^ k ≤ (Nat.choose m k : ℝ) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · simp [zero_pow (by omega : k ≠ 0)]
  · have hab_r : (b : ℝ) + (c : ℝ) * (k : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab
    have ham_r : (a : ℝ) ≤ (b : ℝ) + (c : ℝ) * (m : ℝ) := by exact_mod_cast ham
    have hck_pos : (0 : ℝ) < (c : ℝ) * (k : ℝ) := mul_pos (Nat.cast_pos.mpr hc_pos) (by positivity)
    have hnn : 0 ≤ ((a : ℝ) - (b : ℝ)) / ((c : ℝ) * (k : ℝ)) :=
      div_nonneg (by linarith) (le_of_lt hck_pos)
    have hdiv : ((a : ℝ) - (b : ℝ)) / ((c : ℝ) * (k : ℝ)) ≤ (m : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ hck_pos (by positivity)]; nlinarith
    exact (pow_le_pow_left₀ hnn hdiv k).trans (choose_pow_le_real_asy hk hkm)

private theorem runs_mem_ne_nil {α : Type*} [DecidableEq α] (x : List α) {r : List α}
    (hr : r ∈ runs x) : r ≠ [] := by
  induction x using List.twoStepInduction with
  | nil => simp at hr
  | singleton a =>
    simp only [runs_singleton, List.mem_singleton] at hr; subst hr; simp
  | cons_cons a b t _ ih =>
    rw [runs_cons_cons] at hr; split_ifs at hr with hab
    · rcases List.exists_cons_of_ne_nil (by simp : runs (b :: t) ≠ []) with ⟨r₀, rs, hrs⟩
      rw [hrs] at hr; simp only [List.mem_cons] at hr
      rcases hr with rfl | hr'
      · simp
      · exact ih b (by rw [hrs]; exact List.mem_cons_of_mem r₀ hr')
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr'
      · simp
      · exact ih b hr'

private theorem delRun_zero_append_ne_append_of_runCount_eq_two {α : Type*} [DecidableEq α]
    {u₁ : List α} (hr : runCount u₁ = 2) (y₂ y₂' : List α) :
    delRun u₁ 0 ++ y₂ ≠ u₁ ++ y₂' := by
  induction u₁ using List.twoStepInduction with
  | nil => simp at hr
  | singleton a => simp at hr
  | cons_cons a b t _ ih =>
    by_cases hab : a = b
    · subst hab
      simp only [delRun_cons_zero, List.cons_append, ne_eq, List.cons.injEq, true_and]
      have h1 := ih a (by simpa using hr)
      simpa only [delRun_cons_zero, List.cons_append] using h1
    · simp only [delRun_cons_zero, List.cons_append, ne_eq, List.cons.injEq, not_and]
      intro hba; exact False.elim (hab hba.symm)

private theorem runCount_take_flatten_asy {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk : k ≤ runCount x) : runCount (((runs x).take k).flatten) = k := by
  induction x using List.twoStepInduction generalizing k with
  | nil => simp only [runCount_nil, nonpos_iff_eq_zero] at hk; subst hk; rfl
  | singleton a => simp only [runCount_singleton] at hk; interval_cases k <;> rfl
  | cons_cons a b t _ ih =>
    by_cases hab : a = b
    · subst hab; have hk' : k ≤ runCount (a :: t) := by simpa using hk
      rcases List.exists_cons_of_ne_nil (by simp : runs (a :: t) ≠ []) with ⟨r, rs, hrs⟩
      have hruns : runs (a :: a :: t) = (a :: r) :: rs := by simp [hrs]
      cases k with
      | zero => rfl
      | succ k =>
        rw [hruns, List.take_succ_cons, List.flatten_cons, List.cons_append]
        have hrec := ih a (k := k + 1) hk'; rw [hrs, List.take_succ_cons, List.flatten_cons] at hrec
        cases r with
        | nil => exact False.elim (runs_mem_ne_nil (a :: t) (hrs ▸ List.mem_cons_self) rfl)
        | cons c cs =>
          have hflat : ((c :: cs) :: rs).flatten = a :: t := by rw [← hrs, flatten_runs]
          simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
          rcases hflat with ⟨rfl, _⟩
          simp only [List.cons_append, runCount_cons_cons, ↓reduceIte] at hrec ⊢; exact hrec
    · have hk' : k ≤ runCount (b :: t) + 1 := by simpa [hab] using hk
      have hruns : runs (a :: b :: t) = [a] :: runs (b :: t) := by simp [hab]
      cases k with
      | zero => rfl
      | succ k =>
        rw [hruns, List.take_succ_cons, List.flatten_cons, List.singleton_append]
        have hrec := ih b (k := k) (by omega)
        cases k with
        | zero => rfl
        | succ k =>
          rcases List.exists_cons_of_ne_nil (by simp : runs (b :: t) ≠ []) with ⟨r, rs, hrs⟩
          cases r with
          | nil => exact False.elim (runs_mem_ne_nil (b :: t) (hrs ▸ List.mem_cons_self) rfl)
          | cons c cs =>
            have hflat : ((c :: cs) :: rs).flatten = b :: t := by rw [← hrs, flatten_runs]
            simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
            rcases hflat with ⟨rfl, _⟩
            rw [hrs, List.take_succ_cons, List.flatten_cons, List.cons_append] at hrec ⊢
            simp only [runCount_cons_cons, hab, ↓reduceIte, hrec]

private theorem runCount_drop_flatten_asy {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk : k ≤ runCount x) : runCount (((runs x).drop k).flatten) = runCount x - k := by
  induction x using List.twoStepInduction generalizing k with
  | nil => simp only [runCount_nil, nonpos_iff_eq_zero] at hk; subst hk; rfl
  | singleton a => simp only [runCount_singleton] at hk; interval_cases k <;> rfl
  | cons_cons a b t _ ih =>
    by_cases hab : a = b
    · subst hab; have hk' : k ≤ runCount (a :: t) := by simpa using hk
      rcases List.exists_cons_of_ne_nil (by simp : runs (a :: t) ≠ []) with ⟨r, rs, hrs⟩
      have hruns : runs (a :: a :: t) = (a :: r) :: rs := by simp [hrs]
      cases k with
      | zero => rw [List.drop_zero, flatten_runs]; simp
      | succ k =>
        rw [hruns, List.drop_succ_cons]; have hrec := ih a (k := k + 1) hk'
        rw [hrs, List.drop_succ_cons] at hrec; simpa using hrec
    · have hk' : k ≤ runCount (b :: t) + 1 := by simpa [hab] using hk
      have hruns : runs (a :: b :: t) = [a] :: runs (b :: t) := by simp [hab]
      cases k with
      | zero => rw [List.drop_zero, flatten_runs]; simp
      | succ k =>
        rw [hruns, List.drop_succ_cons]; have hrec := ih b (k := k) (by omega)
        have hrc : runCount (a :: b :: t) = runCount (b :: t) + 1 := by simp [hab]
        rw [hrc, hrec]; omega

private theorem runs_take_one_props {α : Type*} [DecidableEq α] (u : List α) :
    (∀ {c d : α}, c ∈ ((runs u).take 1).flatten → d ∈ ((runs u).take 1).flatten → c = d) ∧
    (∀ {c : α}, u.head? = some c → c ∈ ((runs u).take 1).flatten) ∧
    (2 ≤ runCount u → ∀ {c d : α},
      c ∈ ((runs u).take 1).flatten → d ∈ (((runs u).drop 1).take 1).flatten → c ≠ d) := by
  induction u using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b t _ ih =>
    by_cases hab : a = b
    · subst hab
      rcases List.exists_cons_of_ne_nil (by simp : runs (a :: t) ≠ []) with ⟨r, rs, hrs⟩
      have hruns : runs (a :: a :: t) = (a :: r) :: rs := by simp [hrs]
      have ht1 : ((runs (a :: a :: t)).take 1).flatten = a :: ((runs (a :: t)).take 1).flatten := by
        rw [hruns, hrs]; simp
      have hd1 : ((runs (a :: a :: t)).drop 1).take 1 = ((runs (a :: t)).drop 1).take 1 := by
        rw [hruns, hrs]; simp
      have hrc : runCount (a :: a :: t) = runCount (a :: t) := by simp
      rcases ih a with ⟨ih1, ih2, ih3⟩
      have ha_mem : a ∈ ((runs (a :: t)).take 1).flatten := ih2 rfl
      refine ⟨?_, ?_, ?_⟩
      · intro c d hc hd; rw [ht1, List.mem_cons] at hc hd
        rcases hc with rfl | hc <;> rcases hd with rfl | hd
        · rfl
        · exact ih1 ha_mem hd
        · exact ih1 hc ha_mem
        · exact ih1 hc hd
      · intro c hc; simp only [List.head?_cons, Option.some.injEq] at hc
        subst hc; rw [ht1]; exact List.mem_cons_self
      · intro h2 c d hc hd; rw [ht1, List.mem_cons] at hc; rw [hd1] at hd
        rcases hc with rfl | hc
        · exact ih3 (by omega) ha_mem hd
        · exact ih3 (by omega) hc hd
    · have hruns : runs (a :: b :: t) = [a] :: runs (b :: t) := by simp [hab]
      have ht1 : ((runs (a :: b :: t)).take 1).flatten = [a] := by rw [hruns]; simp
      have hd1 : (((runs (a :: b :: t)).drop 1).take 1).flatten =
          ((runs (b :: t)).take 1).flatten := by rw [hruns]; simp
      rcases ih b with ⟨ih1, ih2, _⟩
      have hb_mem : b ∈ ((runs (b :: t)).take 1).flatten := ih2 rfl
      refine ⟨?_, ?_, ?_⟩
      · intro c d hc hd; rw [ht1, List.mem_singleton] at hc hd; exact hc.trans hd.symm
      · intro c hc; simp only [List.head?_cons, Option.some.injEq] at hc
        subst hc; rw [ht1]; exact List.mem_singleton.mpr rfl
      · intro _ c d hc hd; rw [ht1, List.mem_singleton] at hc; rw [hd1] at hd
        subst hc; intro hcd; subst hcd; exact hab (ih1 hb_mem hd).symm

private theorem runCount_le_length_asy {α : Type*} [DecidableEq α] (u : List α) :
    runCount u ≤ u.length := by
  induction u using List.twoStepInduction with
  | nil | singleton _ => simp
  | cons_cons a b t _ ih =>
    rw [runCount_cons_cons]; have := ih b; split_ifs <;> simp at this ⊢ <;> omega

private theorem sum_choose_le_card_delBall_asy {α : Type*} [DecidableEq α] (u : List α) {s : ℕ}
    (hs : s ≤ runCount u) :
    ∑ i ∈ Finset.range (s + 1), Nat.choose (runCount u - s) i ≤ #(delBall s u) := by
  induction hr_eq : runCount u using Nat.strong_induction_on generalizing u s with
  | ind m ih =>
    cases s with
    | zero => simp
    | succ s =>
      by_cases hsr : s + 1 = runCount u
      · have hsub0 : m - (s + 1) = 0 := by omega
        rw [hsub0, Finset.sum_range_succ' _ (s + 1)]
        simp only [Nat.choose_zero_right, Nat.choose_zero_succ, Finset.sum_const_zero, zero_add]
        have hlen_ge : s + 1 ≤ u.length := hsr.trans_le (runCount_le_length_asy u)
        exact Finset.one_le_card.mpr ⟨u.take (u.length - (s + 1)),
          mem_delBall.mpr ⟨List.take_sublist _ _, by simp; omega⟩⟩
      · have hr0 : runCount (((runs u).take 1).flatten) = 1 :=
          runCount_take_flatten_asy u (by omega)
        have hr1 : runCount (((runs u).drop 1).flatten) = runCount u - 1 :=
          runCount_drop_flatten_asy u (by omega)
        have hr2 : runCount (((runs u).drop 2).flatten) = runCount u - 2 :=
          runCount_drop_flatten_asy u (by omega)
        have hu_split1 : u = ((runs u).take 1).flatten ++ ((runs u).drop 1).flatten := by
          conv_lhs => rw [← flatten_runs u, ← List.take_append_drop 1 (runs u), List.flatten_append]
        have hdrop1 : ((runs u).drop 1).flatten =
            (((runs u).drop 1).take 1).flatten ++ ((runs u).drop 2).flatten := by
          conv_lhs =>
            rw [← List.take_append_drop 1 ((runs u).drop 1), List.drop_drop, List.flatten_append]
        rcases runs_take_one_props u with ⟨hR0_const, _, hR0_ne_R1⟩
        have hR0_ne : ((runs u).take 1).flatten ≠ [] := (runCount_pos_iff _).mp (by omega)
        have hdrop_pos : 1 ≤ ((runs u).drop 1).length := by
          simp only [List.length_drop, ← runCount_def]; omega
        have hR1_ne : (((runs u).drop 1).take 1).flatten ≠ [] := by
          intro hnil
          have hd_len : ((runs u).drop 1).length = 0 := by
            cases hd : (runs u).drop 1 with
            | nil => rfl
            | cons r rs =>
              have hmem : r ∈ runs u := List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
              rw [hd, List.take_succ_cons, List.flatten_cons, List.append_eq_nil_iff] at hnil
              exact False.elim (runs_mem_ne_nil u hmem hnil.1)
          omega
        generalize hR0 : ((runs u).take 1).flatten = R0 at hr0 hu_split1 hR0_const hR0_ne_R1 hR0_ne
        generalize hR1 : (((runs u).drop 1).take 1).flatten = R1 at hdrop1 hR0_ne_R1 hR1_ne
        generalize hu₁ : ((runs u).drop 1).flatten = u₁ at hr1 hu_split1 hdrop1
        generalize hu₂ : ((runs u).drop 2).flatten = u₂ at hr2 hdrop1
        rcases List.exists_cons_of_ne_nil hR0_ne with ⟨a, R0', rfl⟩
        have hR1_pos : 0 < R1.length := List.length_pos_of_ne_nil hR1_ne
        let F₁ := (delBall (s + 1) u₁).image (fun y ↦ (a :: R0') ++ y)
        let F₂ := (delBall s u₂).image (fun z ↦ (R0' ++ R1) ++ z)
        have hdisj : Disjoint F₁ F₂ := by
          rw [Finset.disjoint_left]; intro w hw₁ hw₂
          rcases Finset.mem_image.mp hw₁ with ⟨y, _, rfl⟩
          rcases Finset.mem_image.mp hw₂ with ⟨z, _, hEq⟩
          have hidx : R0'.length < ((a :: R0') ++ y).length := by simp
          have hg1 : ((a :: R0') ++ y)[R0'.length]'hidx = a := by
            rw [List.getElem_append_left (by simp)]
            exact hR0_const (List.getElem_mem (by simp)) List.mem_cons_self
          have hg2 : ((R0' ++ R1) ++ z)[R0'.length]'(by rw [hEq]; exact hidx) = R1[0]'hR1_pos := by
            simp only [List.append_assoc, List.getElem_append_right (le_rfl), Nat.sub_self,
              List.getElem_append_left hR1_pos]
          have hcongr := congrArg (fun l : List α ↦ l[R0'.length]?) hEq
          rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem (by rw [hEq]; exact hidx),
            hg1, hg2, Option.some.injEq] at hcongr
          exact hR0_ne_R1 (by omega) List.mem_cons_self (hcongr ▸ List.getElem_mem hR1_pos) rfl
        have hF₁_sub : F₁ ⊆ delBall (s + 1) u := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
          rcases mem_delBall.mp hy with ⟨hsub, hlen⟩
          rw [mem_delBall, hu_split1]
          exact ⟨(List.Sublist.refl (a :: R0')).append hsub, by simp; omega⟩
        have hF₂_sub : F₂ ⊆ delBall (s + 1) u := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
          rcases mem_delBall.mp hz with ⟨hsub, hlen⟩
          rw [mem_delBall, hu_split1, hdrop1, ← List.append_assoc]
          exact ⟨((List.sublist_cons_self a R0').append (List.Sublist.refl R1)).append hsub,
            by simp; omega⟩
        have hcard1 : #F₁ = #(delBall (s + 1) u₁) :=
          Finset.card_image_of_injective _ (fun _ _ h ↦ (List.append_right_inj _).mp h)
        have hcard2 : #F₂ = #(delBall s u₂) :=
          Finset.card_image_of_injective _ (fun _ _ h ↦ (List.append_right_inj _).mp h)
        have hcard_union : #(delBall (s + 1) u₁) + #(delBall s u₂) ≤ #(delBall (s + 1) u) := by
          rw [← hcard1, ← hcard2, ← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset hF₁_sub hF₂_sub)
        have ih₁ : ∑ i ∈ Finset.range (s + 2), Nat.choose (runCount u₁ - (s + 1)) i ≤
            #(delBall (s + 1) u₁) := ih (runCount u₁) (by omega) u₁ (s := s + 1) (by omega) rfl
        have ih₂ : ∑ i ∈ Finset.range (s + 1), Nat.choose (runCount u₂ - s) i ≤
            #(delBall s u₂) := ih (runCount u₂) (by omega) u₂ (s := s) (by omega) rfl
        have hpascal : ∑ i ∈ Finset.range (s + 2), Nat.choose (runCount u - (s + 1)) i =
            (∑ i ∈ Finset.range (s + 2), Nat.choose (runCount u₁ - (s + 1)) i) +
              ∑ i ∈ Finset.range (s + 1), Nat.choose (runCount u₂ - s) i := by
          let M := (runCount u - (s + 1)) - 1
          have heq1 : runCount u₁ - (s + 1) = M := by dsimp only [M]; omega
          have heq2 : runCount u₂ - s = M := by dsimp only [M]; omega
          have hM1 : runCount u - (s + 1) = M + 1 := by dsimp only [M]; omega
          rw [heq1, heq2, hM1, Finset.sum_range_succ' (fun i ↦ Nat.choose (M + 1) i) (s + 1),
            Finset.sum_range_succ' (fun i ↦ Nat.choose M i) (s + 1)]
          simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.succ_eq_add_one,
            Finset.sum_add_distrib]
          omega
        calc ∑ i ∈ Finset.range (s + 1 + 1), Nat.choose (m - (s + 1)) i
            = ∑ i ∈ Finset.range (s + 2), Nat.choose (runCount u - (s + 1)) i := by rw [hr_eq]
          _ = (∑ i ∈ Finset.range (s + 2), Nat.choose (runCount u₁ - (s + 1)) i) +
                ∑ i ∈ Finset.range (s + 1), Nat.choose (runCount u₂ - s) i := hpascal
          _ ≤ #(delBall (s + 1) u₁) + #(delBall s u₂) := Nat.add_le_add ih₁ ih₂
          _ ≤ #(delBall (s + 1) u) := hcard_union

/-! #### Run boundaries and alternating $0$-right / $0$-left shift positions -/

private def runEndPos (v : List (Fin 2)) (i : ℕ) : ℕ :=
  (((runs v).take (i + 1)).flatten).length - 1

private theorem runEndPos_zero_shift (b : Fin 2) (l : List (Fin 2)) (hrc : 1 < runCount (b :: l)) :
    (b = 0 → CanZeroRightShift0 (b :: l) (runEndPos (b :: l) 0)) ∧
    (b = 1 → CanZeroLeftShift0 (b :: l) (runEndPos (b :: l) 0)) := by
  induction l with
  | nil => simp at hrc
  | cons d ds ih =>
    by_cases hbd : b = d
    · subst hbd
      rcases List.exists_cons_of_ne_nil (by simp : runs (b :: ds) ≠ []) with ⟨r, rs, hrs⟩
      have hruns : runs (b :: b :: ds) = (b :: r) :: rs := by simp [hrs]
      have hpos : 1 ≤ (((runs (b :: ds)).take 1).flatten).length := by
        cases r with
        | nil => exact False.elim (runs_mem_ne_nil (b :: ds) (hrs ▸ List.mem_cons_self) rfl)
        | cons c cs => rw [hrs]; simp
      have hend0 : runEndPos (b :: b :: ds) 0 = runEndPos (b :: ds) 0 + 1 := by
        dsimp only [runEndPos]; rw [hruns, hrs]
        rw [hrs] at hpos
        simp only [List.take_succ_cons, List.take_zero, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.length_cons] at hpos ⊢
        omega
      have hrc' : 1 < runCount (b :: ds) := by simpa using hrc
      rcases ih hrc' with ⟨ihR, ihL⟩
      refine ⟨fun hb0 ↦ ?_, fun hb1 ↦ ?_⟩
      · rw [hend0]; simpa [CanZeroRightShift0] using ihR hb0
      · rw [hend0]; simpa [CanZeroLeftShift0] using ihL hb1
    · have hruns : runs (b :: d :: ds) = [b] :: runs (d :: ds) := by simp [hbd]
      have hend0 : runEndPos (b :: d :: ds) 0 = 0 := by dsimp only [runEndPos]; rw [hruns]; simp
      rw [hend0]
      refine ⟨fun hb0 ↦ ?_, fun hb1 ↦ ?_⟩
      · subst hb0; fin_cases d <;> simp [CanZeroRightShift0] at hbd ⊢
      · subst hb1; fin_cases d <;> simp [CanZeroLeftShift0] at hbd ⊢

private theorem runEndPos_shift_valid (v : List (Fin 2)) :
    (∀ {i : ℕ}, i + 1 < runCount v →
      CanZeroRightShift0 v (runEndPos v i) ∨ CanZeroLeftShift0 v (runEndPos v i)) ∧
    (∀ {i : ℕ}, i + 2 < runCount v →
      (CanZeroRightShift0 v (runEndPos v i) ↔ CanZeroLeftShift0 v (runEndPos v (i + 1)))) ∧
    (∀ {i₁ i₂ : ℕ}, i₁ < i₂ → i₂ + 1 < runCount v →
      runEndPos v i₁ + (i₂ - i₁) ≤ runEndPos v i₂) := by
  induction v using List.twoStepInduction with
  | nil => refine ⟨fun h ↦ by simp at h, fun h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | singleton a => refine ⟨fun h ↦ by simp at h, fun h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | cons_cons a b t _ ih =>
    by_cases hab : a = b
    · subst hab
      rcases List.exists_cons_of_ne_nil (by simp : runs (a :: t) ≠ []) with ⟨r, rs, hrs⟩
      have hruns : runs (a :: a :: t) = (a :: r) :: rs := by simp [hrs]
      have hrc : runCount (a :: a :: t) = runCount (a :: t) := by simp
      have hpos_len : ∀ k : ℕ, 1 ≤ (((runs (a :: t)).take (k + 1)).flatten).length := by
        intro k
        cases r with
        | nil => exact False.elim (runs_mem_ne_nil (a :: t) (hrs ▸ List.mem_cons_self) rfl)
        | cons c cs =>
          rw [hrs, List.take_succ_cons, List.flatten_cons, List.cons_append, List.length_cons]
          omega
      have hend_eq : ∀ k : ℕ, runEndPos (a :: a :: t) k = runEndPos (a :: t) k + 1 := by
        intro k; dsimp only [runEndPos]
        rw [hruns, hrs, List.take_succ_cons, List.flatten_cons, List.cons_append, List.length_cons,
          List.take_succ_cons, List.flatten_cons]
        have hlen := hpos_len k
        rw [hrs, List.take_succ_cons, List.flatten_cons] at hlen
        omega
      have hshift_R : ∀ k : ℕ,
          CanZeroRightShift0 (a :: a :: t) (runEndPos (a :: a :: t) k) ↔
            CanZeroRightShift0 (a :: t) (runEndPos (a :: t) k) := fun k ↦ by
        rw [hend_eq k]; simp [CanZeroRightShift0]
      have hshift_L : ∀ k : ℕ,
          CanZeroLeftShift0 (a :: a :: t) (runEndPos (a :: a :: t) k) ↔
            CanZeroLeftShift0 (a :: t) (runEndPos (a :: t) k) := fun k ↦ by
        rw [hend_eq k]; simp [CanZeroLeftShift0]
      rcases ih a with ⟨ih1, ih2, ih3⟩
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_, fun {i₁ i₂} hlt hi ↦ ?_⟩
      · rw [hshift_R, hshift_L]; exact ih1 (by omega)
      · rw [hshift_R, hshift_L]; exact ih2 (by omega)
      · rw [hend_eq i₁, hend_eq i₂]; have := ih3 hlt (by omega); omega
    · have hruns : runs (a :: b :: t) = [a] :: runs (b :: t) := by simp [hab]
      have hrc : runCount (a :: b :: t) = runCount (b :: t) + 1 := by simp [hab]
      have hend0 : runEndPos (a :: b :: t) 0 = 0 := by dsimp only [runEndPos]; rw [hruns]; simp
      have hend_succ : ∀ k : ℕ, runEndPos (a :: b :: t) (k + 1) = runEndPos (b :: t) k + 1 := by
        intro k; dsimp only [runEndPos]
        rw [hruns, List.take_succ_cons, List.flatten_cons, List.singleton_append, List.length_cons]
        rcases List.exists_cons_of_ne_nil (by simp : runs (b :: t) ≠ []) with ⟨r, rs, hrs⟩
        cases r with
        | nil => exact False.elim (runs_mem_ne_nil (b :: t) (hrs ▸ List.mem_cons_self) rfl)
        | cons c cs =>
          rw [hrs, List.take_succ_cons, List.flatten_cons, List.cons_append, List.length_cons]
          omega
      have hshift_R : ∀ k : ℕ,
          CanZeroRightShift0 (a :: b :: t) (runEndPos (a :: b :: t) (k + 1)) ↔
            CanZeroRightShift0 (b :: t) (runEndPos (b :: t) k) := fun k ↦ by
        rw [hend_succ k]; simp [CanZeroRightShift0]
      have hshift_L : ∀ k : ℕ,
          CanZeroLeftShift0 (a :: b :: t) (runEndPos (a :: b :: t) (k + 1)) ↔
            CanZeroLeftShift0 (b :: t) (runEndPos (b :: t) k) := fun k ↦ by
        rw [hend_succ k]; simp [CanZeroLeftShift0]
      rcases ih b with ⟨ih1, ih2, ih3⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i hi; cases i with
        | zero =>
          rw [hend0]; simp only [CanZeroRightShift0, CanZeroLeftShift0, List.length_cons,
            Nat.zero_add, Nat.lt_add_left_iff_pos, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.some.injEq]
          fin_cases a <;> fin_cases b <;> simp at hab ⊢
        | succ k => rw [hshift_R, hshift_L]; exact ih1 (by omega)
      · intro i hi; cases i with
        | zero =>
          rcases runEndPos_zero_shift b t (by omega) with ⟨hbR, hbL⟩
          rw [hend0, hshift_L 0]
          fin_cases a <;> fin_cases b <;> simp at hab
          · have hL := hbL rfl
            simp only [CanZeroRightShift0, List.length_cons, Nat.zero_add,
              Nat.lt_add_left_iff_pos, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.some.injEq, hL]
            simp
          · have hR := hbR rfl
            simp only [CanZeroRightShift0, CanZeroLeftShift0, List.length_cons, Nat.zero_add,
              Nat.lt_add_left_iff_pos, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.some.injEq] at hR ⊢
            rw [hR.2.1]; simp
        | succ k => rw [hshift_R, hshift_L]; exact ih2 (by omega)
      · intro i₁ i₂ hlt hi; cases i₁ with
        | zero =>
          cases i₂ with
          | zero => omega
          | succ k₂ =>
            rw [hend0, hend_succ k₂]; cases k₂ with
            | zero => simp
            | succ k₂' => have := ih3 (i₁ := 0) (i₂ := k₂' + 1) (by omega) (by omega); omega
        | succ k₁ =>
          cases i₂ with
          | zero => omega
          | succ k₂ =>
            rw [hend_succ k₁, hend_succ k₂]
            have := ih3 (i₁ := k₁) (i₂ := k₂) (by omega) (by omega); omega

private theorem length_foldl_transpose0_asy (x : List (Fin 2)) (ks : List ℕ) :
    (ks.foldl transpose0 x).length = x.length := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih => exact (ih _).trans (length_transpose0 x k)

private theorem getElem_simulTranspose_of_notMem_asy (x : List (Fin 2)) (ks : List ℕ) {j : ℕ}
    (hj : j < x.length) (hnot : ∀ k ∈ ks, j ≠ k ∧ j ≠ k + 1) :
    (ks.foldl transpose0 x)[j]'(by rw [length_foldl_transpose0_asy]; exact hj) = x[j] := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    have hk := hnot k List.mem_cons_self; simp only [List.foldl_cons] at ih ⊢
    rw [ih (transpose0 x k) (by simp [hj]) fun k' hk' ↦ hnot k' (List.mem_cons_of_mem k hk'),
      getElem_transpose0_of_ne x k hj hk.1 hk.2]

private theorem getElem_simulTranspose_of_mem_left_asy (x : List (Fin 2)) (ks : List ℕ)
    (hpw : ks.Pairwise (fun a b ↦ a + 2 ≤ b)) (hval : ∀ k ∈ ks, CanTranspose0 x k)
    {k : ℕ} (hk : k ∈ ks) :
    (ks.foldl transpose0 x)[k]'(by
      rw [length_foldl_transpose0_asy]; have := (hval k hk).1; omega) = x[k + 1]'(hval k hk).1 := by
  induction ks generalizing x with
  | nil => cases hk
  | cons k₀ ks ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hk₀_all, hpw'⟩
    have hval' : ∀ j ∈ ks, CanTranspose0 (transpose0 x k₀) j := fun j hj ↦
      canTranspose0_transpose0_of_disjoint (Or.inl (hk₀_all j hj))
        (hval j (List.mem_cons_of_mem k₀ hj))
    simp only [List.foldl_cons]; rcases List.mem_cons.mp hk with (rfl | hk')
    · have hkt := (hval k List.mem_cons_self).1
      exact (getElem_simulTranspose_of_notMem_asy (transpose0 x k) ks (by simp; omega)
        fun j hj ↦ by have := hk₀_all j hj; omega).trans (getElem_transpose0_left x hkt)
    · have hk_lt := (hval k hk).1; have := hk₀_all k hk'
      exact (ih (transpose0 x k₀) hpw' hval' hk').trans
        (getElem_transpose0_of_ne x k₀ (by omega) (by omega) (by omega))

private theorem finset_sort_pairwise_gap_asy {P : Finset ℕ}
    (hgap : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ < p₂ → p₁ + 2 ≤ p₂) :
    (P.sort (· ≤ ·)).Pairwise (fun a b ↦ a + 2 ≤ b) := by
  have hnodup := Finset.sort_nodup P (· ≤ ·)
  have hsorted := Finset.pairwise_sort P (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hsorted ⊢
  intro i j hi hj hij
  have hle := hsorted i j hi hj hij
  have hne : (P.sort (· ≤ ·))[i] ≠ (P.sort (· ≤ ·))[j] :=
    (List.Nodup.getElem_inj_iff hnodup).not.mpr (by omega)
  exact hgap _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)) _
    ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)) (by omega)

private theorem simulTranspose_sort_injOn_asy {x : List (Fin 2)} {P₁ P₂ : Finset ℕ}
    (hgap₁ : ∀ p₁ ∈ P₁, ∀ p₂ ∈ P₁, p₁ < p₂ → p₁ + 2 ≤ p₂)
    (hval₁ : ∀ p ∈ P₁, CanTranspose0 x p)
    (hgap₂ : ∀ p₁ ∈ P₂, ∀ p₂ ∈ P₂, p₁ < p₂ → p₁ + 2 ≤ p₂)
    (hval₂ : ∀ p ∈ P₂, CanTranspose0 x p)
    (hEq : (P₁.sort (· ≤ ·)).foldl transpose0 x = (P₂.sort (· ≤ ·)).foldl transpose0 x) :
    P₁ = P₂ := by
  have hpw₁ := finset_sort_pairwise_gap_asy hgap₁
  have hpw₂ := finset_sort_pairwise_gap_asy hgap₂
  have hv₁ : ∀ k ∈ P₁.sort (· ≤ ·), CanTranspose0 x k :=
    fun k hk ↦ hval₁ k ((Finset.mem_sort (· ≤ ·)).mp hk)
  have hv₂ : ∀ k ∈ P₂.sort (· ≤ ·), CanTranspose0 x k :=
    fun k hk ↦ hval₂ k ((Finset.mem_sort (· ≤ ·)).mp hk)
  have hmem_iff : ∀ m : ℕ, m ∈ P₁ ↔ m ∈ P₂ := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      have half : ∀ {Q₁ Q₂ : Finset ℕ},
          (Q₁.sort (· ≤ ·)).Pairwise (fun a b ↦ a + 2 ≤ b) →
          (∀ k ∈ Q₁.sort (· ≤ ·), CanTranspose0 x k) →
          (Q₁.sort (· ≤ ·)).foldl transpose0 x = (Q₂.sort (· ≤ ·)).foldl transpose0 x →
          (∀ {l}, l < m → (l ∈ Q₁ ↔ l ∈ Q₂)) → m ∈ Q₁ → m ∈ Q₂ := by
        intro Q₁ Q₂ hpwQ₁ hvQ₁ hEqQ hih hmQ₁
        by_contra hnotQ₂
        have hm_s₁ : m ∈ Q₁.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hmQ₁
        have hm_val := hvQ₁ m hm_s₁
        have hm_len : m < x.length := by have := hm_val.1; omega
        have hneq1 : ((Q₁.sort (· ≤ ·)).foldl transpose0 x)[m]'(by
            rw [length_foldl_transpose0_asy]; exact hm_len) ≠ x[m]'hm_len := by
          rw [getElem_simulTranspose_of_mem_left_asy x _ hpwQ₁ hvQ₁ hm_s₁]; exact hm_val.2.symm
        have hneq2 : ((Q₂.sort (· ≤ ·)).foldl transpose0 x)[m]'(by
            rw [length_foldl_transpose0_asy]; exact hm_len) ≠ x[m]'hm_len :=
          fun hs ↦ hneq1 (by simp only [hEqQ]; exact hs)
        have hex : ¬∀ l ∈ Q₂.sort (· ≤ ·), m ≠ l ∧ m ≠ l + 1 := fun hall ↦
          hneq2 (getElem_simulTranspose_of_notMem_asy x _ hm_len hall)
        push Not at hex; rcases hex with ⟨l, hl_s₂, hrel⟩
        have hlQ₂ : l ∈ Q₂ := (Finset.mem_sort (· ≤ ·)).mp hl_s₂
        have hml1 : m = l + 1 :=
          if hml : m = l then False.elim (hnotQ₂ (hml ▸ hlQ₂)) else hrel hml
        have hl_s₁ : l ∈ Q₁.sort (· ≤ ·) :=
          (Finset.mem_sort (· ≤ ·)).mpr ((hih (l := l) (by omega)).mpr hlQ₂)
        have hgap := List.pairwise_iff_getElem.mp hpwQ₁
        rcases List.getElem_of_mem hl_s₁ with ⟨i, hi, rfl⟩
        rcases List.getElem_of_mem hm_s₁ with ⟨j, hj, rfl⟩
        rcases lt_trichotomy i j with hij | rfl | hji
        · have := hgap i j hi hj hij; omega
        · omega
        · have := hgap j i hj hi hji; omega
      exact ⟨half hpw₁ hv₁ hEq (fun hl ↦ ih _ hl),
        half hpw₂ hv₂ hEq.symm (fun hl ↦ (ih _ hl).symm)⟩
  exact Finset.ext hmem_iff

private theorem choose_le_card_powersetCard_union_asy {S : Finset ℕ} {N k : ℕ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hS : N - 1 ≤ #S) :
    Nat.choose N k ≤ #(S.powersetCard k ∪ S.powersetCard (k - 1)) := by
  have hdisj : Disjoint (S.powersetCard k) (S.powersetCard (k - 1)) := by
    rw [Finset.disjoint_left]; intro A h1 h2
    have := (Finset.mem_powersetCard.mp h1).2
    have := (Finset.mem_powersetCard.mp h2).2; omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_powersetCard]
  have h1 := Nat.choose_le_choose k hS
  have h2 := Nat.choose_le_choose (k - 1) hS
  have hpas : Nat.choose N k = Nat.choose (N - 1) k + Nat.choose (N - 1) (k - 1) := by
    have hN_eq : N = (N - 1) + 1 := by omega
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hN_eq, hk_eq]
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hk_eq]; omega
  omega

private theorem card_asyDelTransBall_zero_ge (v : List (Fin 2)) {tPlus tMinus : ℕ}
    (htPlus : 4 * tPlus ≤ runCount v) :
    Nat.choose (runCount v / 2) tPlus * Nat.choose (runCount v / 2 - 2 * tPlus) tMinus ≤
      #(asyDelTransBall 0 tPlus tMinus v) := by
  let M : ℕ := runCount v / 2
  have h2tPlus : 2 * tPlus ≤ M := by omega
  let R0 : Finset ℕ :=
    (Finset.range (runCount v - 1)).filter (fun i ↦ CanZeroRightShift0 v (runEndPos v i))
  let L0 : Finset ℕ :=
    (Finset.range (runCount v - 1)).filter (fun i ↦ CanZeroLeftShift0 v (runEndPos v i))
  rcases runEndPos_shift_valid v with ⟨hRL, halt, hsp⟩
  have hdisj_RL : Disjoint R0 L0 := by
    rw [Finset.disjoint_left]; intro i hiR hiL
    have hR := (Finset.mem_filter.mp hiR).2; have hL := (Finset.mem_filter.mp hiL).2
    dsimp only [CanZeroLeftShift0] at hL; rw [hR.2.1] at hL; simp at hL
  have hM1_le_R0 : M - 1 ≤ #R0 := by
    let f : ℕ → ℕ := fun k ↦ if 2 * k ∈ R0 then 2 * k else 2 * k + 1
    have hf_mem : ∀ k ∈ Finset.range (M - 1), f k ∈ R0 := by
      intro k hk; have hk_lt : k < M - 1 := Finset.mem_range.mp hk
      dsimp only [f]; split_ifs with h2k
      · exact h2k
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have hnotR : ¬CanZeroRightShift0 v (runEndPos v (2 * k)) := fun hR ↦
          h2k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hR⟩)
        exact (hRL (i := 2 * k + 1) (by omega)).resolve_right fun hL1 ↦
          hnotR ((halt (i := 2 * k) (by omega)).mpr hL1)
    have hf_inj : Set.InjOn f (Finset.range (M - 1) : Set ℕ) := by
      intro k₁ _ k₂ _ hEq; dsimp only [f] at hEq; split_ifs at hEq <;> omega
    calc M - 1 = #((Finset.range (M - 1)).image f) := by
            rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]
      _ ≤ #R0 := Finset.card_le_card fun i hi ↦ by
            rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩; exact hf_mem k hk
  have hM1_le_L0 : M - 1 ≤ #L0 := by
    let f : ℕ → ℕ := fun k ↦ if 2 * k ∈ L0 then 2 * k else 2 * k + 1
    have hf_mem : ∀ k ∈ Finset.range (M - 1), f k ∈ L0 := by
      intro k hk; have hk_lt : k < M - 1 := Finset.mem_range.mp hk
      dsimp only [f]; split_ifs with h2k
      · exact h2k
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have hnotL : ¬CanZeroLeftShift0 v (runEndPos v (2 * k)) := fun hL ↦
          h2k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hL⟩)
        exact (halt (i := 2 * k) (by omega)).mp ((hRL (i := 2 * k) (by omega)).resolve_right hnotL)
    have hf_inj : Set.InjOn f (Finset.range (M - 1) : Set ℕ) := by
      intro k₁ _ k₂ _ hEq; dsimp only [f] at hEq; split_ifs at hEq <;> omega
    calc M - 1 = #((Finset.range (M - 1)).image f) := by
            rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]
      _ ≤ #L0 := Finset.card_le_card fun i hi ↦ by
            rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩; exact hf_mem k hk
  let A_choices : Finset (Finset ℕ) :=
    if tPlus = 0 then {∅}
    else R0.powersetCard tPlus ∪ R0.powersetCard (tPlus - 1)
  have hcard_A : Nat.choose M tPlus ≤ #A_choices := by
    dsimp only [A_choices]; split_ifs with ht0
    · subst ht0; simp
    · exact choose_le_card_powersetCard_union_asy (by omega) (by omega) hM1_le_R0
  let forbid : Finset ℕ → Finset ℕ := fun A ↦ A.image (· + 1) ∪ A.image (fun i ↦ i - 1)
  let B_choices : Finset ℕ → Finset (Finset ℕ) := fun A ↦
    if tMinus = 0 then {∅}
    else (L0 \ forbid A).powersetCard tMinus ∪ (L0 \ forbid A).powersetCard (tMinus - 1)
  have hcard_B : ∀ A ∈ A_choices, Nat.choose (M - 2 * tPlus) tMinus ≤ #(B_choices A) := by
    intro A hA
    have hA_card : #A ≤ tPlus := by
      dsimp only [A_choices] at hA; split_ifs at hA with ht0
      · simp only [Finset.mem_singleton] at hA; subst hA; simp
      · rcases Finset.mem_union.mp hA with (hA1 | hA2)
        · exact le_of_eq (Finset.mem_powersetCard.mp hA1).2
        · have := (Finset.mem_powersetCard.mp hA2).2; omega
    have hforbid_le : #(forbid A) ≤ 2 * tPlus := by
      dsimp only [forbid]
      calc #(A.image (· + 1) ∪ A.image (fun i ↦ i - 1))
          ≤ #(A.image (· + 1)) + #(A.image (fun i ↦ i - 1)) := Finset.card_union_le _ _
        _ ≤ #A + #A := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 2 * tPlus := by omega
    have hdiff_ge : M - 1 - 2 * tPlus ≤ #(L0 \ forbid A) := by
      have := Finset.le_card_sdiff (forbid A) L0; omega
    dsimp only [B_choices]; split_ifs with ht0
    · subst ht0; simp
    · by_cases hM_lt : M - 2 * tPlus < tMinus
      · rw [Nat.choose_eq_zero_of_lt hM_lt]; exact Nat.zero_le _
      · have heq_sub : M - 2 * tPlus - 1 = M - 1 - 2 * tPlus := by omega
        exact choose_le_card_powersetCard_union_asy (by omega) (by omega) (heq_sub ▸ hdiff_ge)
  let pairs : Finset (Finset ℕ × Finset ℕ) :=
    A_choices.biUnion fun A ↦ (B_choices A).image fun B ↦ (A, B)
  have hcard_pairs :
      Nat.choose M tPlus * Nat.choose (M - 2 * tPlus) tMinus ≤ #pairs := by
    rw [Finset.card_biUnion]
    · calc Nat.choose M tPlus * Nat.choose (M - 2 * tPlus) tMinus
          ≤ #A_choices * Nat.choose (M - 2 * tPlus) tMinus := Nat.mul_le_mul_right _ hcard_A
        _ = ∑ _A ∈ A_choices, Nat.choose (M - 2 * tPlus) tMinus := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ A ∈ A_choices, #((B_choices A).image fun B ↦ (A, B)) := by
              refine Finset.sum_le_sum fun A hA ↦ ?_
              rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
              exact hcard_B A hA
    · intro A₁ _ A₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  let mkPos : Finset ℕ × Finset ℕ → Finset ℕ := fun p ↦ (p.1 ∪ p.2).image (runEndPos v)
  let eval : Finset ℕ × Finset ℕ → List (Fin 2) := fun p ↦
    ((mkPos p).sort (· ≤ ·)).foldl transpose0 v
  have hpair_props : ∀ p ∈ pairs,
      p.1 ⊆ R0 ∧ p.2 ⊆ L0 ∧ #p.1 ≤ tPlus ∧ #p.2 ≤ tMinus ∧ Disjoint p.1 p.2 ∧
      (∀ i ∈ p.1 ∪ p.2, ∀ j ∈ p.1 ∪ p.2, i < j → i + 2 ≤ j) := by
    rintro ⟨A, B⟩ hp
    rcases Finset.mem_biUnion.mp hp with ⟨A', hA', hp'⟩
    rcases Finset.mem_image.mp hp' with ⟨B', hB', hEq⟩; cases hEq
    have hA_sub : A ⊆ R0 ∧ #A ≤ tPlus := by
      dsimp only [A_choices] at hA'; split_ifs at hA' with ht0
      · simp only [Finset.mem_singleton] at hA'; subst hA'; exact ⟨Finset.empty_subset _, by simp⟩
      · rcases Finset.mem_union.mp hA' with (h1 | h2)
        · rcases Finset.mem_powersetCard.mp h1 with ⟨hs, hc⟩; exact ⟨hs, by omega⟩
        · rcases Finset.mem_powersetCard.mp h2 with ⟨hs, hc⟩; exact ⟨hs, by omega⟩
    have hB_sub : B ⊆ L0 \ forbid A ∧ #B ≤ tMinus := by
      dsimp only [B_choices] at hB'; split_ifs at hB' with ht0
      · simp only [Finset.mem_singleton] at hB'; subst hB'; exact ⟨Finset.empty_subset _, by simp⟩
      · rcases Finset.mem_union.mp hB' with (h1 | h2)
        · rcases Finset.mem_powersetCard.mp h1 with ⟨hs, hc⟩; exact ⟨hs, by omega⟩
        · rcases Finset.mem_powersetCard.mp h2 with ⟨hs, hc⟩; exact ⟨hs, by omega⟩
    have hB_L0 : B ⊆ L0 := hB_sub.1.trans Finset.sdiff_subset
    refine ⟨hA_sub.1, hB_L0, hA_sub.2, hB_sub.2, hdisj_RL.mono hA_sub.1 hB_L0, ?_⟩
    intro i hi j hj hij; by_contra hlt2
    have hji1 : j = i + 1 := by omega
    subst hji1
    rcases Finset.mem_union.mp hi with (hiA | hiB) <;>
      rcases Finset.mem_union.mp hj with (hjA | hjB)
    · have hiR := (Finset.mem_filter.mp (hA_sub.1 hiA)).2
      have hjR := (Finset.mem_filter.mp (hA_sub.1 hjA)).2
      have hlt_v : i + 2 < runCount v := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp (hA_sub.1 hjA)).1; omega
      have hL := (halt hlt_v).mp hiR; dsimp only [CanZeroLeftShift0] at hL
      rw [hjR.2.1] at hL; simp at hL
    · exact (Finset.mem_sdiff.mp (hB_sub.1 hjB)).2
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiA))
    · exact (Finset.mem_sdiff.mp (hB_sub.1 hiB)).2
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i + 1, hjA, by omega⟩))
    · have hiL := (Finset.mem_filter.mp (hB_L0 hiB)).2
      have hjL := (Finset.mem_filter.mp (hB_L0 hjB)).2
      have hlt_v : i + 2 < runCount v := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp (hB_L0 hjB)).1; omega
      have hR := (halt hlt_v).mpr hjL; dsimp only [CanZeroRightShift0] at hR
      rw [hiL.2.1] at hR; simp at hR
  have hpos_props : ∀ p ∈ pairs,
      (∀ q₁ ∈ mkPos p, ∀ q₂ ∈ mkPos p, q₁ < q₂ → q₁ + 2 ≤ q₂) ∧
      (∀ q ∈ mkPos p, CanTranspose0 v q) := by
    intro p hp; rcases hpair_props p hp with ⟨hA, hB, _, _, _, hgap⟩; refine ⟨?_, ?_⟩
    · intro q₁ hq₁ q₂ hq₂ hlt
      rcases Finset.mem_image.mp hq₁ with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨i₂, hi₂, rfl⟩
      have hi₁_lt : i₁ + 1 < runCount v := by
        rcases Finset.mem_union.mp hi₁ with (h | h)
        · have := Finset.mem_range.mp (Finset.mem_filter.mp (hA h)).1; omega
        · have := Finset.mem_range.mp (Finset.mem_filter.mp (hB h)).1; omega
      have hi₂_lt : i₂ + 1 < runCount v := by
        rcases Finset.mem_union.mp hi₂ with (h | h)
        · have := Finset.mem_range.mp (Finset.mem_filter.mp (hA h)).1; omega
        · have := Finset.mem_range.mp (Finset.mem_filter.mp (hB h)).1; omega
      have hi₁_lt : i₁ < i₂ := by
        by_contra hge; rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with (rfl | hgt)
        · omega
        · have := hsp (i₁ := i₂) (i₂ := i₁) hgt hi₁_lt; omega
      have h2 := hgap i₁ hi₁ i₂ hi₂ hi₁_lt; have := hsp hi₁_lt hi₂_lt; omega
    · intro q hq; rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
      rcases Finset.mem_union.mp hi with (hiA | hiB)
      · exact canTranspose0_of_canZeroRightShift0 (Finset.mem_filter.mp (hA hiA)).2
      · exact canTranspose0_of_canZeroLeftShift0 (Finset.mem_filter.mp (hB hiB)).2
  have heval_inj : Set.InjOn eval (pairs : Set _) := by
    rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ hEq
    rcases hpair_props (A₁, B₁) hp₁ with ⟨hA₁, hB₁, _, _, _, _⟩
    rcases hpair_props (A₂, B₂) hp₂ with ⟨hA₂, hB₂, _, _, _, _⟩
    rcases hpos_props (A₁, B₁) hp₁ with ⟨hg₁, hv₁⟩
    rcases hpos_props (A₂, B₂) hp₂ with ⟨hg₂, hv₂⟩
    have hpos_eq : mkPos (A₁, B₁) = mkPos (A₂, B₂) :=
      simulTranspose_sort_injOn_asy hg₁ hv₁ hg₂ hv₂ hEq
    have hunion_sub : ∀ {A_a B_a A_b B_b : Finset ℕ},
        A_a ⊆ R0 → B_a ⊆ L0 → A_b ⊆ R0 → B_b ⊆ L0 →
        mkPos (A_a, B_a) = mkPos (A_b, B_b) → A_a ∪ B_a ⊆ A_b ∪ B_b := by
      intro A_a B_a A_b B_b hAa hBa hAb hBb hpe i hi
      have hmem : runEndPos v i ∈ mkPos (A_b, B_b) := hpe ▸ Finset.mem_image_of_mem _ hi
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hEnd⟩
      have hi_lt : i + 1 < runCount v := by
        rcases Finset.mem_union.mp hi with (h | h)
        · have := Finset.mem_range.mp (Finset.mem_filter.mp (hAa h)).1; omega
        · have := Finset.mem_range.mp (Finset.mem_filter.mp (hBa h)).1; omega
      have hj_lt : j + 1 < runCount v := by
        rcases Finset.mem_union.mp hj with (h | h)
        · have := Finset.mem_range.mp (Finset.mem_filter.mp (hAb h)).1; omega
        · have := Finset.mem_range.mp (Finset.mem_filter.mp (hBb h)).1; omega
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have := hsp hlt hj_lt; omega
      · exact hj
      · have := hsp hgt hi_lt; omega
    have hunion_eq : A₁ ∪ B₁ = A₂ ∪ B₂ :=
      Finset.Subset.antisymm (hunion_sub hA₁ hB₁ hA₂ hB₂ hpos_eq)
        (hunion_sub hA₂ hB₂ hA₁ hB₁ hpos_eq.symm)
    have hA_eq : A₁ = A₂ := by
      ext i
      exact ⟨fun hi ↦ (Finset.mem_union.mp (hunion_eq ▸ Finset.mem_union_left _ hi)).resolve_right
          (fun h ↦ Finset.disjoint_left.mp hdisj_RL (hA₁ hi) (hB₂ h)),
        fun hi ↦ (Finset.mem_union.mp (hunion_eq.symm ▸ Finset.mem_union_left _ hi)).resolve_right
          (fun h ↦ Finset.disjoint_left.mp hdisj_RL (hA₂ hi) (hB₁ h))⟩
    have hB_eq : B₁ = B₂ := by
      ext i
      exact ⟨fun hi ↦ (Finset.mem_union.mp (hunion_eq ▸ Finset.mem_union_right _ hi)).resolve_left
          (fun h ↦ Finset.disjoint_left.mp hdisj_RL (hA₂ h) (hB₁ hi)),
        fun hi ↦ (Finset.mem_union.mp (hunion_eq.symm ▸ Finset.mem_union_right _ hi)).resolve_left
          (fun h ↦ Finset.disjoint_left.mp hdisj_RL (hA₁ h) (hB₂ hi))⟩
    exact Prod.ext hA_eq hB_eq
  have heval_mem : ∀ p ∈ pairs, eval p ∈ asyDelTransBall 0 tPlus tMinus v := by
    rintro ⟨A, B⟩ hp
    rcases hpair_props (A, B) hp with ⟨hA, hB, hAc, hBc, hdisjAB, _⟩
    dsimp only at hA hB hAc hBc hdisjAB
    rcases hpos_props (A, B) hp with ⟨hgap_pos, _⟩
    let ks := (mkPos (A, B)).sort (· ≤ ·)
    have hpw : ks.Pairwise (fun a b ↦ a + 2 ≤ b) := finset_sort_pairwise_gap_asy hgap_pos
    have hkind : ∀ k ∈ ks, CanZeroRightShift0 v k ∨ CanZeroLeftShift0 v k := by
      intro k hk; rcases Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hk) with ⟨i, hi, rfl⟩
      rcases Finset.mem_union.mp hi with (hiA | hiB)
      · exact Or.inl (Finset.mem_filter.mp (hA hiA)).2
      · exact Or.inr (Finset.mem_filter.mp (hB hiB)).2
    have hseq_aux : ∀ ls : List ℕ,
        ls.Pairwise (fun a b ↦ a + 2 ≤ b) →
        (∀ k ∈ ls, CanZeroRightShift0 v k ∨ CanZeroLeftShift0 v k) →
        HasAsyDelTransSeq 0
          (ls.countP (fun k ↦ decide (CanZeroRightShift0 v k)))
          (ls.countP (fun k ↦ decide (CanZeroLeftShift0 v k)))
          v (ls.foldl transpose0 v) := by
      intro ls; induction ls using List.reverseRecOn with
      | nil => intro _ _; exact HasAsyDelTransSeq.refl v
      | append_singleton ls k ih =>
        intro hpw_l hkind_l
        have hrec := ih (hpw_l.sublist (List.sublist_append_left _ _))
          (fun j hj ↦ hkind_l j (List.mem_append_left _ hj))
        have hk_gap : ∀ j ∈ ls, j + 2 ≤ k := fun j hj ↦
          (List.pairwise_append.mp hpw_l).2.2 j hj k List.mem_cons_self
        have hk_kind := hkind_l k (List.mem_append_right _ List.mem_cons_self)
        have hlen_fold := length_foldl_transpose0_asy v ls
        have hagree0 : ∀ hk_lt : k < v.length,
            (ls.foldl transpose0 v)[k]'(by omega) = v[k]'hk_lt := fun hk_lt ↦
          getElem_simulTranspose_of_notMem_asy v ls hk_lt fun j hj ↦ by have := hk_gap j hj; omega
        have hagree1 : ∀ hk_lt : k + 1 < v.length,
            (ls.foldl transpose0 v)[k + 1]'(by omega) = v[k + 1]'hk_lt := fun hk_lt ↦
          getElem_simulTranspose_of_notMem_asy v ls hk_lt fun j hj ↦ by have := hk_gap j hj; omega
        rw [List.foldl_concat, List.countP_append, List.countP_append]
        rcases hk_kind with (hkR | hkL)
        · have hk_lt := hkR.1
          have hnotL : ¬CanZeroLeftShift0 v k := fun hL ↦ by
            dsimp only [CanZeroLeftShift0] at hL; rw [hkR.2.1] at hL; simp at hL
          simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, hkR, hnotL,
            ↓reduceIte, zero_add]
          refine HasAsyDelTransSeq.rightShift hrec
            (mem_zeroRightShiftSphere1.mpr ⟨k, ⟨by omega, ?_, ?_⟩, rfl⟩)
          · have h0 := hkR.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
            rw [List.getElem?_eq_getElem (by omega), hagree0 (by omega)]; exact h0
          · have h1 := hkR.2.2; rw [List.getElem?_eq_getElem hk_lt] at h1
            rw [List.getElem?_eq_getElem (by omega), hagree1 hk_lt]; exact h1
        · have hk_lt := hkL.1
          have hnotR : ¬CanZeroRightShift0 v k := fun hR ↦ by
            dsimp only [CanZeroRightShift0] at hR; rw [hkL.2.1] at hR; simp at hR
          simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, hkL, hnotR,
            ↓reduceIte, zero_add]
          refine HasAsyDelTransSeq.leftShift hrec
            (mem_zeroLeftShiftSphere1.mpr ⟨k, ⟨by omega, ?_, ?_⟩, rfl⟩)
          · have h0 := hkL.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
            rw [List.getElem?_eq_getElem (by omega), hagree0 (by omega)]; exact h0
          · have h1 := hkL.2.2; rw [List.getElem?_eq_getElem hk_lt] at h1
            rw [List.getElem?_eq_getElem (by omega), hagree1 hk_lt]; exact h1
    have hcard_ks : ks.length = #A + #B := by
      dsimp only [ks]; rw [Finset.length_sort]
      have hinj_end : Set.InjOn (runEndPos v) ((A ∪ B : Finset ℕ) : Set ℕ) := by
        intro i₁ hi₁ i₂ hi₂ hEq
        have hi₁_lt : i₁ + 1 < runCount v := by
          rcases Finset.mem_union.mp hi₁ with (h | h)
          · have := Finset.mem_range.mp (Finset.mem_filter.mp (hA h)).1; omega
          · have := Finset.mem_range.mp (Finset.mem_filter.mp (hB h)).1; omega
        have hi₂_lt : i₂ + 1 < runCount v := by
          rcases Finset.mem_union.mp hi₂ with (h | h)
          · have := Finset.mem_range.mp (Finset.mem_filter.mp (hA h)).1; omega
          · have := Finset.mem_range.mp (Finset.mem_filter.mp (hB h)).1; omega
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · have := hsp hlt hi₂_lt; omega
        · rfl
        · have := hsp hgt hi₁_lt; omega
      rw [Finset.card_image_of_injOn hinj_end, Finset.card_union_of_disjoint hdisjAB]
    have hsum_count :
        ks.countP (fun k ↦ decide (CanZeroRightShift0 v k)) +
          ks.countP (fun k ↦ decide (CanZeroLeftShift0 v k)) = ks.length := by
      revert hkind
      induction ks with
      | nil => intro _; simp
      | cons k ks' ihk =>
        intro hkind; have h0 := hkind k List.mem_cons_self
        have ih' := ihk (fun j hj ↦ hkind j (List.mem_cons_of_mem k hj))
        simp only [List.countP_cons, decide_eq_true_eq, List.length_cons]
        rcases h0 with (hR | hL)
        · have hnotL : ¬CanZeroLeftShift0 v k := fun hL ↦ by
            dsimp only [CanZeroLeftShift0] at hL; rw [hR.2.1] at hL; simp at hL
          simp only [hR, hnotL, ↓reduceIte]; omega
        · have hnotR : ¬CanZeroRightShift0 v k := fun hR ↦ by
            dsimp only [CanZeroRightShift0] at hR; rw [hL.2.1] at hR; simp at hR
          simp only [hL, hnotR, ↓reduceIte]; omega
    have hR_le : ks.countP (fun k ↦ decide (CanZeroRightShift0 v k)) ≤ #A := by
      have hsub_R : (ks.filter (fun k ↦ decide (CanZeroRightShift0 v k))).toFinset ⊆
          A.image (runEndPos v) := by
        intro k hk; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hk
        rcases Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hk.1) with ⟨i, hi, rfl⟩
        rcases Finset.mem_union.mp hi with (hiA | hiB)
        · exact Finset.mem_image_of_mem _ hiA
        · have hL := (Finset.mem_filter.mp (hB hiB)).2; have hR := hk.2
          dsimp only [CanZeroLeftShift0] at hL; rw [hR.2.1] at hL; simp at hL
      have hnodup_f := (Finset.sort_nodup (mkPos (A, B)) (· ≤ ·)).filter
        (fun k ↦ decide (CanZeroRightShift0 v k))
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup_f]
      exact (Finset.card_le_card hsub_R).trans Finset.card_image_le
    have hL_le : ks.countP (fun k ↦ decide (CanZeroLeftShift0 v k)) ≤ #B := by
      have hsub_L : (ks.filter (fun k ↦ decide (CanZeroLeftShift0 v k))).toFinset ⊆
          B.image (runEndPos v) := by
        intro k hk; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hk
        rcases Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hk.1) with ⟨i, hi, rfl⟩
        rcases Finset.mem_union.mp hi with (hiA | hiB)
        · have hR := (Finset.mem_filter.mp (hA hiA)).2; have hL := hk.2
          dsimp only [CanZeroLeftShift0] at hL; rw [hR.2.1] at hL; simp at hL
        · exact Finset.mem_image_of_mem _ hiB
      have hnodup_f := (Finset.sort_nodup (mkPos (A, B)) (· ≤ ·)).filter
        (fun k ↦ decide (CanZeroLeftShift0 v k))
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup_f]
      exact (Finset.card_le_card hsub_L).trans Finset.card_image_le
    rw [mem_asyDelTransBall]
    exact ⟨_, by omega, _, by omega, hseq_aux ks hpw hkind⟩
  calc Nat.choose (runCount v / 2) tPlus * Nat.choose (runCount v / 2 - 2 * tPlus) tMinus
      ≤ #pairs := hcard_pairs
    _ = #(pairs.image eval) := (Finset.card_image_of_injOn heval_inj).symm
    _ ≤ #(asyDelTransBall 0 tPlus tMinus v) := by
          refine Finset.card_le_card fun y hy ↦ ?_
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩; exact heval_mem p hp

/-- Lemma VII.1 (`\label{lem_asyballsize}`, binomial lower bound): for a binary sequence
$\mathbf{x}$ with $r(\mathbf{x}) \ge \max\{4s + 1, 8t^+ + 2\}$ and $r_1 = \lfloor r/2 \rfloor$,
$|\mathcal{B}_s^{t^+, t^-}(\mathbf{x})| \ge
\left(\sum_{i=0}^{s} \binom{r_1 - s}{i}\right)
\binom{\lfloor \lceil r/2 \rceil / 2 \rfloor}{t^+}
\binom{\lfloor \lceil r/2 \rceil / 2 \rfloor - 2t^+}{t^-}$. -/
theorem lem_asyballsize_binom {s tPlus tMinus : ℕ} (x : List (Fin 2))
    (hr : max (4 * s + 1) (8 * tPlus + 2) ≤ runCount x) :
    (∑ i ∈ Finset.range (s + 1), Nat.choose (runCount x / 2 - s) i) *
        Nat.choose (((runCount x + 1) / 2) / 2) tPlus *
        Nat.choose (((runCount x + 1) / 2) / 2 - 2 * tPlus) tMinus ≤
      #(asyDelTransBall s tPlus tMinus x) := by
  let r₁ := runCount x / 2
  let u := ((runs x).take r₁).flatten
  let v := ((runs x).drop r₁).flatten
  have hx_uv : x = u ++ v := by
    dsimp only [u, v]; rw [← List.flatten_append, List.take_append_drop, flatten_runs]
  have hrc_u : runCount u = r₁ := runCount_take_flatten_asy x (by omega)
  have hrc_v : runCount v = runCount x - r₁ := runCount_drop_flatten_asy x (by omega)
  have hv_eq : runCount v / 2 = ((runCount x + 1) / 2) / 2 := by
    have hv_rc : runCount v = (runCount x + 1) / 2 := by omega
    rw [hv_rc]
  have hu_ge : ∑ i ∈ Finset.range (s + 1), Nat.choose (r₁ - s) i ≤ #(delBall s u) := by
    have h := sum_choose_le_card_delBall_asy u (s := s) (by have := le_of_max_le_left hr; omega)
    rwa [hrc_u] at h
  have hv_ge :
      Nat.choose (((runCount x + 1) / 2) / 2) tPlus *
          Nat.choose (((runCount x + 1) / 2) / 2 - 2 * tPlus) tMinus ≤
        #(asyDelTransBall 0 tPlus tMinus v) := by
    rw [← hv_eq]; exact card_asyDelTransBall_zero_ge v (by have := le_of_max_le_right hr; omega)
  let S := (delBall s u ×ˢ asyDelTransBall 0 tPlus tMinus v).image (fun p ↦ p.1 ++ p.2)
  have hS_inj : Set.InjOn (fun p : List (Fin 2) × List (Fin 2) ↦ p.1 ++ p.2)
      ↑(delBall s u ×ˢ asyDelTransBall 0 tPlus tMinus v) := by
    rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hEq
    rcases Finset.mem_product.mp hp₁ with ⟨hu₁, _⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hu₂, _⟩
    have hlen₁ := (mem_delBall.mp hu₁).2; have hlen₂ := (mem_delBall.mp hu₂).2
    rcases List.append_inj hEq (by omega) with ⟨rfl, rfl⟩; rfl
  have hS_sub : S ⊆ asyDelTransBall s tPlus tMinus x := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨⟨u', v'⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hu', hv'⟩
    rw [hx_uv]; exact append_mem_asyDelTransBall hu' hv'
  calc (∑ i ∈ Finset.range (s + 1), Nat.choose (runCount x / 2 - s) i) *
        Nat.choose (((runCount x + 1) / 2) / 2) tPlus *
        Nat.choose (((runCount x + 1) / 2) / 2 - 2 * tPlus) tMinus
      = (∑ i ∈ Finset.range (s + 1), Nat.choose (r₁ - s) i) *
          (Nat.choose (((runCount x + 1) / 2) / 2) tPlus *
            Nat.choose (((runCount x + 1) / 2) / 2 - 2 * tPlus) tMinus) := by
          dsimp only [r₁]; ring
    _ ≤ #(delBall s u) * #(asyDelTransBall 0 tPlus tMinus v) := Nat.mul_le_mul hu_ge hv_ge
    _ = #(delBall s u ×ˢ asyDelTransBall 0 tPlus tMinus v) := (Finset.card_product _ _).symm
    _ = #S := (Finset.card_image_of_injOn hS_inj).symm
    _ ≤ #(asyDelTransBall s tPlus tMinus x) := Finset.card_le_card hS_sub

/-- Lemma VII.1 (`\label{lem_asyballsize}`, real lower bound): for a binary sequence
$\mathbf{x}$ with $r(\mathbf{x}) \ge \max\{4s + 1, 8t^+ + 2\}$,
$|\mathcal{B}_s^{t^+, t^-}(\mathbf{x})| \ge
\left(\frac{r - 1 - 2s}{2s}\right)^s
\left(\frac{r - 2}{4t^+}\right)^{t^+}
\left(\frac{r - 2 - 8t^+}{4t^-}\right)^{t^-}$. -/
theorem lem_asyballsize {s tPlus tMinus : ℕ} (x : List (Fin 2))
    (hr : max (4 * s + 1) (8 * tPlus + 2) ≤ runCount x) :
    (((runCount x : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s *
      (((runCount x : ℝ) - 2) / (4 * (tPlus : ℝ))) ^ tPlus *
      (((runCount x : ℝ) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ))) ^ tMinus ≤
      (#(asyDelTransBall s tPlus tMinus x) : ℝ) := by
  have hr_s : 4 * s + 1 ≤ runCount x := le_of_max_le_left hr
  have hr_t : 8 * tPlus + 2 ≤ runCount x := le_of_max_le_right hr
  let m₁ := runCount x / 2 - s
  let m₂ := ((runCount x + 1) / 2) / 2
  have hf1 :
      (((runCount x : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s ≤
        ((∑ i ∈ Finset.range (s + 1), Nat.choose (runCount x / 2 - s) i : ℕ) : ℝ) := by
    cases s with
    | zero => simp
    | succ s' =>
      set s := s' + 1
      have hterm :
          (Nat.choose m₁ s : ℝ) ≤
            ((∑ i ∈ Finset.range (s + 1), Nat.choose (runCount x / 2 - s) i : ℕ) : ℝ) := by
        exact_mod_cast Finset.single_le_sum (f := fun i ↦ Nat.choose (runCount x / 2 - s) i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self s))
      have hpow := pow_sub_div_le_choose_asy (a := runCount x) (b := 1 + 2 * s) (c := 2)
        (k := s) (m := m₁) (by omega) (by dsimp only [m₁]; omega) (by omega)
        (by dsimp only [m₁]; omega)
      have hsub : ((runCount x : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ)) =
          ((runCount x : ℝ) - ((1 + 2 * s : ℕ) : ℝ)) / ((2 : ℕ) * (s : ℝ)) := by push_cast; ring
      rw [hsub]; exact hpow.trans hterm
  have hf2 :
      (((runCount x : ℝ) - 2) / (4 * (tPlus : ℝ))) ^ tPlus ≤ (Nat.choose m₂ tPlus : ℝ) := by
    cases tPlus with
    | zero => simp
    | succ tPlus' =>
      set tPlus := tPlus' + 1
      have hpow := pow_sub_div_le_choose_asy (a := runCount x) (b := 2) (c := 4)
        (k := tPlus) (m := m₂) (by omega) (by dsimp only [m₂]; omega) (by omega)
        (by dsimp only [m₂]; omega)
      have hsub : ((runCount x : ℝ) - 2) / (4 * (tPlus : ℝ)) =
          ((runCount x : ℝ) - ((2 : ℕ) : ℝ)) / ((4 : ℕ) * (tPlus : ℝ)) := by push_cast; ring
      rw [hsub]; exact hpow
  have hnn1 : 0 ≤ (((runCount x : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s := by
    cases s with
    | zero => simp
    | succ s' =>
      have : (4 * (s' + 1) + 1 : ℝ) ≤ (runCount x : ℝ) := by exact_mod_cast hr_s
      exact pow_nonneg (div_nonneg (by push_cast; linarith) (by positivity)) _
  have hnn2 : 0 ≤ (((runCount x : ℝ) - 2) / (4 * (tPlus : ℝ))) ^ tPlus := by
    cases tPlus with
    | zero => simp
    | succ tPlus' =>
      have : (8 * (tPlus' + 1) + 2 : ℝ) ≤ (runCount x : ℝ) := by exact_mod_cast hr_t
      exact pow_nonneg (div_nonneg (by linarith) (by positivity)) _
  have h12 := mul_le_mul hf1 hf2 hnn2 (Nat.cast_nonneg _)
  by_cases htM : tMinus ≤ m₂ - 2 * tPlus
  · have hf3 :
        (((runCount x : ℝ) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ))) ^ tMinus ≤
          (Nat.choose (m₂ - 2 * tPlus) tMinus : ℝ) := by
      cases tMinus with
      | zero => simp
      | succ tMinus' =>
        by_cases hdom : 2 + 8 * tPlus + 4 * (tMinus' + 1) ≤ runCount x
        · have hpow := pow_sub_div_le_choose_asy (a := runCount x) (b := 2 + 8 * tPlus) (c := 4)
            (k := tMinus' + 1) (m := m₂ - 2 * tPlus) (by omega) htM hdom
            (by dsimp only [m₂]; omega)
          have hsub :
              ((runCount x : ℝ) - 2 - 8 * (tPlus : ℝ)) / (4 * ((tMinus' + 1 : ℕ) : ℝ)) =
                ((runCount x : ℝ) - ((2 + 8 * tPlus : ℕ) : ℝ)) /
                  ((4 : ℕ) * ((tMinus' + 1 : ℕ) : ℝ)) := by
            push_cast; ring
          rw [hsub]; exact hpow
        · have hbase_le :
              ((runCount x : ℝ) - 2 - 8 * (tPlus : ℝ)) / (4 * ((tMinus' + 1 : ℕ) : ℝ)) ≤ 1 := by
            have hreal : (runCount x : ℝ) ≤ 2 + 8 * (tPlus : ℝ) + 4 * ((tMinus' + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show runCount x ≤ 2 + 8 * tPlus + 4 * (tMinus' + 1) by omega)
            rw [div_le_one (by positivity)]; linarith
          have hnn :
              0 ≤ ((runCount x : ℝ) - 2 - 8 * (tPlus : ℝ)) / (4 * ((tMinus' + 1 : ℕ) : ℝ)) := by
            have : (8 * tPlus + 2 : ℝ) ≤ (runCount x : ℝ) := by exact_mod_cast hr_t
            exact div_nonneg (by linarith) (by positivity)
          have hchoose_ge : (1 : ℝ) ≤ (Nat.choose (m₂ - 2 * tPlus) (tMinus' + 1) : ℝ) := by
            exact_mod_cast Nat.choose_pos htM
          exact (pow_le_one₀ hnn hbase_le).trans hchoose_ge
    have hnn3 : 0 ≤ (((runCount x : ℝ) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ))) ^ tMinus := by
      cases tMinus with
      | zero => simp
      | succ tMinus' =>
        have : (8 * tPlus + 2 : ℝ) ≤ (runCount x : ℝ) := by exact_mod_cast hr_t
        exact pow_nonneg (div_nonneg (by linarith) (by positivity)) _
    have hprod_real :
        ((∑ i ∈ Finset.range (s + 1), Nat.choose (runCount x / 2 - s) i : ℕ) : ℝ) *
          (Nat.choose m₂ tPlus : ℝ) * (Nat.choose (m₂ - 2 * tPlus) tMinus : ℝ) ≤
          (#(asyDelTransBall s tPlus tMinus x) : ℝ) := by
      have hcast : (((∑ i ∈ Finset.range (s + 1), Nat.choose (runCount x / 2 - s) i) *
          Nat.choose m₂ tPlus * Nat.choose (m₂ - 2 * tPlus) tMinus : ℕ) : ℝ) ≤
          (#(asyDelTransBall s tPlus tMinus x) : ℝ) := by
        exact_mod_cast lem_asyballsize_binom (tMinus := tMinus) x hr
      rwa [Nat.cast_mul, Nat.cast_mul] at hcast
    exact (mul_le_mul h12 hf3 hnn3 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans
      hprod_real
  · have htM_pos : 1 ≤ tMinus := by omega
    have hle_one :
        (((runCount x : ℝ) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ))) ^ tMinus ≤ 1 := by
      have hbase_le : ((runCount x : ℝ) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ)) ≤ 1 := by
        have hreal : (runCount x : ℝ) ≤ 2 + 8 * (tPlus : ℝ) + 4 * (tMinus : ℝ) := by
          exact_mod_cast (show runCount x ≤ 2 + 8 * tPlus + 4 * tMinus by
            dsimp only [m₂] at htM; omega)
        rw [div_le_one (by positivity)]; linarith
      have hnn : 0 ≤ ((runCount x : ℝ) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ)) := by
        have : (8 * tPlus + 2 : ℝ) ≤ (runCount x : ℝ) := by exact_mod_cast hr_t
        exact div_nonneg (by linarith) (by positivity)
      exact pow_le_one₀ hnn hbase_le
    have hsub0 : asyDelTransBall s tPlus 0 x ⊆ asyDelTransBall s tPlus tMinus x := by
      intro y hy; rcases mem_asyDelTransBall.mp hy with ⟨tp, htp, tm, htm, hseq⟩
      exact mem_asyDelTransBall.mpr ⟨tp, htp, tm, by omega, hseq⟩
    have hbin0 : ((∑ i ∈ Finset.range (s + 1), Nat.choose (runCount x / 2 - s) i : ℕ) : ℝ) *
        (Nat.choose m₂ tPlus : ℝ) ≤ (#(asyDelTransBall s tPlus tMinus x) : ℝ) := by
      have h := lem_asyballsize_binom (tMinus := 0) x hr
      simp only [Nat.choose_zero_right, Nat.mul_one] at h
      exact_mod_cast h.trans (Finset.card_le_card hsub0)
    calc (((runCount x : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s *
          (((runCount x : ℝ) - 2) / (4 * (tPlus : ℝ))) ^ tPlus *
          (((runCount x : ℝ) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ))) ^ tMinus
        ≤ (((runCount x : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s *
            (((runCount x : ℝ) - 2) / (4 * (tPlus : ℝ))) ^ tPlus * 1 :=
            mul_le_mul_of_nonneg_left hle_one (mul_nonneg hnn1 hnn2)
      _ ≤ ((∑ i ∈ Finset.range (s + 1), Nat.choose (runCount x / 2 - s) i : ℕ) : ℝ) *
            (Nat.choose m₂ tPlus : ℝ) := by simpa only [mul_one] using h12
      _ ≤ (#(asyDelTransBall s tPlus tMinus x) : ℝ) := hbin0

end Papers.arxiv_2507_04806
