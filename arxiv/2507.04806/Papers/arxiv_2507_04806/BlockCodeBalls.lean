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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2507_04806.MultiDelMultiTransBall

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Deletion and Adjacent Block-Transposition Balls and Array Decomposition

This module formalizes the block error-ball definitions, Definition V.1 (`\label{dfn_blockcode}`),
and the $b \times (n/b)$ array decomposition leading to Equation (19)
(`\label{eq_blockupperbound1}`) in Section V (`\label{sec_boundblock}`, lines 762–820) of Zuo Ye
and Gennian Ge, "On the Maximum Size of Codes Under the Damerau-Levenshtein Metric"
(`arXiv:2507.04806v1`), under standard Lean axioms.

## Main declarations

- **Block deletions, block transpositions, $(s,t,b)$-error balls, and Definition V.1**:
  `blockDel1`, `blockDelSphere`, `blockDelBall`, `blockTranspose0`, `blockTransSphere1`,
  `blockTransSphere`, `blockTransBall`, `HasBlockDelTransSeq`, `blockDelTransSphere`,
  `blockDelTransBall`, `IsBlockDelTransCode`.
- **Array decomposition $A(\mathbf{x})$, row-consistent subset `colDelTransMatrices`, and
  Equation (19) (`\label{eq_blockupperbound1}`)**:
  `wordToRows`, `rowsToWord`, `colDelTransMatrices` (the row-consistent subset
  $\{y \in \mathcal{B}_{s,t}^b(\mathbf{x}) \mid \forall i,\,
  y_i \in \mathcal{B}_{s,t}(A(\mathbf{x})_i)\}$ containing $\mathcal{A}(\mathbf{x})$),
  `card_delTransBall_row_le_card_blockDelTransBall`, `row_card_delTransBall_real_ge`,
  `eq_blockupperbound1`.

## Source correspondence

- Section V (`\label{sec_boundblock}`, lines 762–820):
  - $b$-block deletions and $b$-adjacent block transpositions: `blockDel1`, `blockDelSphere`,
    `blockDelBall`, `blockTranspose0`, `blockTransSphere1`, `blockTransSphere`, `blockTransBall`.
  - $(s,t,b)$-error ball $\mathcal{B}_{s,t}^b(\mathbf{x})$: `blockDelTransBall`.
  - Definition V.1 (`\label{dfn_blockcode}`, line 776): `IsBlockDelTransCode`.
  - Array decomposition $A(\mathbf{x})$ and Equation (19) (`\label{eq_blockupperbound1}`,
    lines 793–820): `wordToRows`, `rowsToWord`, `colDelTransMatrices` (the row-consistent subset
    $\{y \in \mathcal{B}_{s,t}^b(\mathbf{x}) \mid \forall i,\,
    y_i \in \mathcal{B}_{s,t}(A(\mathbf{x})_i)\}$ containing $\mathcal{A}(\mathbf{x})$),
    `card_delTransBall_row_le_card_blockDelTransBall`, `eq_blockupperbound1`.
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806
/-! ### Section 1: $b$-Block Deletions, $b$-Block Transpositions, and Definition V.1 -/

/-- Single $b$-block deletion sphere: all words obtained from $\mathbf{x}$ by deleting one
contiguous substring of length $b$. -/
def blockDel1 {α : Type*} [DecidableEq α] (b : ℕ) (x : List α) : Finset (List α) :=
  ((Finset.range (x.length + 1 - b)).filter (fun i ↦ i + b ≤ x.length)).image
    (fun i ↦ x.take i ++ x.drop (i + b))

/-- Definitional unfolding of `blockDel1`. -/
theorem blockDel1_def {α : Type*} [DecidableEq α] (b : ℕ) (x : List α) :
    blockDel1 b x =
      ((Finset.range (x.length + 1 - b)).filter (fun i ↦ i + b ≤ x.length)).image
        (fun i ↦ x.take i ++ x.drop (i + b)) := rfl

@[simp, grind =]
theorem mem_blockDel1_iff {α : Type*} [DecidableEq α] {b : ℕ} {x y : List α} :
    y ∈ blockDel1 b x ↔ ∃ i, i + b ≤ x.length ∧ y = x.take i ++ x.drop (i + b) := by
  simp only [blockDel1, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨i, ⟨_, hi⟩, h⟩ ↦ ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ ↦ ⟨i, ⟨by omega, hi⟩, h.symm⟩⟩

theorem length_eq_of_mem_blockDel1 {α : Type*} [DecidableEq α] {b : ℕ} {x y : List α}
    (h : y ∈ blockDel1 b x) : y.length + b = x.length := by
  rcases mem_blockDel1_iff.mp h with ⟨i, hi, rfl⟩
  simp only [List.length_append, List.length_take, List.length_drop]; omega

/-- $s$ $b$-block deletions sphere: words obtained from $\mathbf{x}$ by deleting $s$
non-overlapping substrings of length $b$. -/
def blockDelSphere {α : Type*} [DecidableEq α] : ℕ → ℕ → List α → Finset (List α)
  | 0, _, x => {x}
  | s + 1, b, x => (blockDelSphere s b x).biUnion (blockDel1 b)

/-- Definitional unfolding of `blockDelSphere`. -/
theorem blockDelSphere_def {α : Type*} [DecidableEq α] (s b : ℕ) (x : List α) :
    blockDelSphere s b x = match s with
      | 0 => {x}
      | m + 1 => (blockDelSphere m b x).biUnion (blockDel1 b) := by cases s <;> rfl

@[simp, grind =]
theorem blockDelSphere_zero {α : Type*} [DecidableEq α] (b : ℕ) (x : List α) :
    blockDelSphere 0 b x = {x} := rfl

@[simp, grind =]
theorem blockDelSphere_succ {α : Type*} [DecidableEq α] (s b : ℕ) (x : List α) :
    blockDelSphere (s + 1) b x = (blockDelSphere s b x).biUnion (blockDel1 b) := rfl

/-- The $s$ $b$-block deletion ball $\mathcal{D}_s^b(\mathbf{x})$ centered at $\mathbf{x}$. -/
def blockDelBall {α : Type*} [DecidableEq α] (s b : ℕ) (x : List α) : Finset (List α) :=
  blockDelSphere s b x

/-- Definitional unfolding of `blockDelBall`. -/
theorem blockDelBall_def {α : Type*} [DecidableEq α] (s b : ℕ) (x : List α) :
    blockDelBall s b x = blockDelSphere s b x := rfl

@[simp, grind =]
theorem blockDelBall_zero {α : Type*} [DecidableEq α] (b : ℕ) (x : List α) :
    blockDelBall 0 b x = {x} := rfl

@[simp, grind =]
theorem blockDelBall_succ {α : Type*} [DecidableEq α] (s b : ℕ) (x : List α) :
    blockDelBall (s + 1) b x = (blockDelBall s b x).biUnion (blockDel1 b) := rfl

theorem blockDelSphere_add {α : Type*} [DecidableEq α] (s₁ s₂ b : ℕ) (x : List α) :
    blockDelSphere (s₁ + s₂) b x = (blockDelSphere s₁ b x).biUnion (blockDelSphere s₂ b) := by
  induction s₂ with
  | zero => ext y; simp
  | succ s₂ ih =>
    rw [Nat.add_succ, blockDelSphere_succ, ih]; ext y
    simp only [Finset.mem_biUnion, blockDelSphere_succ]; tauto

theorem length_eq_of_mem_blockDelSphere {α : Type*} [DecidableEq α] {s b : ℕ} {x y : List α}
    (h : y ∈ blockDelSphere s b x) : y.length + s * b = x.length := by
  induction s generalizing y with
  | zero => simp only [blockDelSphere_zero, Finset.mem_singleton] at h; rw [h]; omega
  | succ s ih =>
    rcases Finset.mem_biUnion.mp h with ⟨z, hz, hyz⟩
    have h1 := length_eq_of_mem_blockDel1 hyz; have h2 := ih hz
    have hmul : (s + 1) * b = s * b + b := Nat.succ_mul s b; omega

/-- 0-indexed $b$-adjacent block transposition swapping the two adjacent substrings
$\mathbf{x}[i \dots i + b - 1]$ and $\mathbf{x}[i + b \dots i + 2b - 1]$ when
$i + 2b \le |\mathbf{x}|$ (and returning $\mathbf{x}$ otherwise). -/
def blockTranspose0 {α : Type*} (b : ℕ) (x : List α) (i : ℕ) : List α :=
  if i + 2 * b ≤ x.length then
    x.take i ++ (x.drop (i + b)).take b ++ (x.drop i).take b ++ x.drop (i + 2 * b)
  else x

/-- Definitional unfolding of `blockTranspose0`. -/
theorem blockTranspose0_def {α : Type*} (b : ℕ) (x : List α) (i : ℕ) :
    blockTranspose0 b x i =
      if i + 2 * b ≤ x.length then
        x.take i ++ (x.drop (i + b)).take b ++ (x.drop i).take b ++ x.drop (i + 2 * b)
      else x := rfl

@[simp, grind =]
theorem length_blockTranspose0 {α : Type*} (b : ℕ) (x : List α) (i : ℕ) :
    (blockTranspose0 b x i).length = x.length := by
  unfold blockTranspose0; split_ifs with h
  · simp only [List.length_append, List.length_take, List.length_drop]; omega
  · rfl

/-- Single $b$-adjacent block transposition sphere: all sequences $\mathbf{z} \ne \mathbf{x}$
obtained from $\mathbf{x}$ by swapping two adjacent substrings of length $b$. -/
def blockTransSphere1 {α : Type*} [DecidableEq α] (b : ℕ) (x : List α) : Finset (List α) :=
  (((Finset.range (x.length + 1 - 2 * b)).filter (fun i ↦ i + 2 * b ≤ x.length)).image
    (blockTranspose0 b x)).erase x

/-- Definitional unfolding of `blockTransSphere1`. -/
theorem blockTransSphere1_def {α : Type*} [DecidableEq α] (b : ℕ) (x : List α) :
    blockTransSphere1 b x =
      (((Finset.range (x.length + 1 - 2 * b)).filter (fun i ↦ i + 2 * b ≤ x.length)).image
        (blockTranspose0 b x)).erase x := rfl

theorem mem_blockTransSphere1_iff {α : Type*} [DecidableEq α] {b : ℕ} {x y : List α} :
    y ∈ blockTransSphere1 b x ↔
      y ≠ x ∧ ∃ i, i + 2 * b ≤ x.length ∧ y = blockTranspose0 b x i := by
  simp only [blockTransSphere1, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range]
  exact ⟨fun ⟨hne, i, ⟨_, hi⟩, h⟩ ↦ ⟨hne, i, hi, h.symm⟩,
    fun ⟨hne, i, hi, h⟩ ↦ ⟨hne, i, ⟨by omega, hi⟩, h.symm⟩⟩

theorem length_eq_of_mem_blockTransSphere1 {α : Type*} [DecidableEq α] {b : ℕ} {x y : List α}
    (h : y ∈ blockTransSphere1 b x) : y.length = x.length := by
  rcases (mem_blockTransSphere1_iff.mp h).2 with ⟨i, _, rfl⟩
  exact length_blockTranspose0 b x i

/-- The $t$ $b$-adjacent block transposition sphere $\mathcal{T}_t^b(\mathbf{x})$. -/
def blockTransSphere {α : Type*} [DecidableEq α] : ℕ → ℕ → List α → Finset (List α)
  | 0, _, x => {x}
  | t + 1, b, x => (blockTransSphere t b x).biUnion (blockTransSphere1 b)

/-- Definitional unfolding of `blockTransSphere`. -/
theorem blockTransSphere_def {α : Type*} [DecidableEq α] (t b : ℕ) (x : List α) :
    blockTransSphere t b x = match t with
      | 0 => {x}
      | m + 1 => (blockTransSphere m b x).biUnion (blockTransSphere1 b) := by cases t <;> rfl

@[simp, grind =]
theorem blockTransSphere_zero {α : Type*} [DecidableEq α] (b : ℕ) (x : List α) :
    blockTransSphere 0 b x = {x} := rfl

@[simp, grind =]
theorem blockTransSphere_succ {α : Type*} [DecidableEq α] (t b : ℕ) (x : List α) :
    blockTransSphere (t + 1) b x = (blockTransSphere t b x).biUnion (blockTransSphere1 b) := rfl

theorem blockTransSphere_add {α : Type*} [DecidableEq α] (t₁ t₂ b : ℕ) (x : List α) :
    blockTransSphere (t₁ + t₂) b x = (blockTransSphere t₁ b x).biUnion (blockTransSphere t₂ b) := by
  induction t₂ with
  | zero => ext y; simp
  | succ t₂ ih =>
    rw [Nat.add_succ, blockTransSphere_succ, ih]; ext y
    simp only [Finset.mem_biUnion, blockTransSphere_succ]; tauto

/-- The $t$ $b$-adjacent block transposition ball $\mathcal{T}_{\le t}^b(\mathbf{x})$. -/
def blockTransBall {α : Type*} [DecidableEq α] (t b : ℕ) (x : List α) : Finset (List α) :=
  (Finset.range (t + 1)).biUnion (fun i ↦ blockTransSphere i b x)

/-- Definitional unfolding of `blockTransBall`. -/
theorem blockTransBall_def {α : Type*} [DecidableEq α] (t b : ℕ) (x : List α) :
    blockTransBall t b x = (Finset.range (t + 1)).biUnion (fun i ↦ blockTransSphere i b x) := rfl

@[simp, grind =]
theorem mem_blockTransBall {α : Type*} [DecidableEq α] {t b : ℕ} {x y : List α} :
    y ∈ blockTransBall t b x ↔ ∃ i ≤ t, y ∈ blockTransSphere i b x := by
  simp only [blockTransBall, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]

theorem self_mem_blockTransBall {α : Type*} [DecidableEq α] (t b : ℕ) (x : List α) :
    x ∈ blockTransBall t b x := mem_blockTransBall.mpr ⟨0, Nat.zero_le t, by simp⟩

/-- `HasBlockDelTransSeq b s t x y` holds if $\mathbf{y}$ is obtained from $\mathbf{x}$ by an
arbitrary interleaved sequence of $s$ $b$-block deletions and $t$ $b$-adjacent block
transpositions. -/
inductive HasBlockDelTransSeq {α : Type*} [DecidableEq α] (b : ℕ) :
    ℕ → ℕ → List α → List α → Prop
  | refl (x : List α) : HasBlockDelTransSeq b 0 0 x x
  | del {s t : ℕ} {x y z : List α} :
      HasBlockDelTransSeq b s t x y → z ∈ blockDel1 b y → HasBlockDelTransSeq b (s + 1) t x z
  | trans {s t : ℕ} {x y z : List α} :
      HasBlockDelTransSeq b s t x y → z ∈ blockTransSphere1 b y →
      HasBlockDelTransSeq b s (t + 1) x z

/-- The finset of words obtained from $\mathbf{x}$ by an arbitrary interleaved sequence of $s$
$b$-block deletions and $t$ $b$-adjacent block transpositions. -/
def blockDelTransSphere {α : Type*} [DecidableEq α] : ℕ → ℕ → ℕ → List α → Finset (List α)
  | 0, 0, _, x => {x}
  | s + 1, 0, b, x => (blockDelTransSphere s 0 b x).biUnion (blockDel1 b)
  | 0, t + 1, b, x => (blockDelTransSphere 0 t b x).biUnion (blockTransSphere1 b)
  | s + 1, t + 1, b, x =>
      (blockDelTransSphere s (t + 1) b x).biUnion (blockDel1 b) ∪
        (blockDelTransSphere (s + 1) t b x).biUnion (blockTransSphere1 b)

@[simp, grind =]
theorem mem_blockDelTransSphere {α : Type*} [DecidableEq α] {s t b : ℕ} {x y : List α} :
    y ∈ blockDelTransSphere s t b x ↔ HasBlockDelTransSeq b s t x y := by
  induction hp : s + t generalizing s t y with
  | zero =>
    have hs : s = 0 := by omega
    have ht : t = 0 := by omega
    subst hs ht; simp only [blockDelTransSphere, Finset.mem_singleton]
    exact ⟨fun h ↦ h ▸ HasBlockDelTransSeq.refl y, fun h ↦ by cases h; rfl⟩
  | succ k ih =>
    cases s with
    | zero =>
      cases t with
      | zero => omega
      | succ t =>
        simp only [blockDelTransSphere, Finset.mem_biUnion]
        exact ⟨fun ⟨z, hz, hy⟩ ↦ HasBlockDelTransSeq.trans ((ih (by omega)).mp hz) hy,
          fun h ↦ by cases h with | trans hseq hy => exact ⟨_, (ih (by omega)).mpr hseq, hy⟩⟩
    | succ s =>
      cases t with
      | zero =>
        simp only [blockDelTransSphere, Finset.mem_biUnion]
        exact ⟨fun ⟨z, hz, hy⟩ ↦ HasBlockDelTransSeq.del ((ih (by omega)).mp hz) hy,
          fun h ↦ by cases h with | del hseq hy => exact ⟨_, (ih (by omega)).mpr hseq, hy⟩⟩
      | succ t =>
        simp only [blockDelTransSphere, Finset.mem_union, Finset.mem_biUnion]
        constructor
        · rintro (⟨z, hz, hy⟩ | ⟨z, hz, hy⟩)
          · exact HasBlockDelTransSeq.del ((ih (by omega)).mp hz) hy
          · exact HasBlockDelTransSeq.trans ((ih (by omega)).mp hz) hy
        · intro h; cases h with
          | del hseq hy => exact Or.inl ⟨_, (ih (by omega)).mpr hseq, hy⟩
          | trans hseq hy => exact Or.inr ⟨_, (ih (by omega)).mpr hseq, hy⟩

/-- The $(s, t, b)$-error ball $\mathcal{B}_{s,t}^b(\mathbf{x})$ of all sequences obtained from
$\mathbf{x}$ by $s$ $b$-block deletions and at most $t$ $b$-adjacent block transpositions. -/
def blockDelTransBall {α : Type*} [DecidableEq α] (s t b : ℕ) (x : List α) : Finset (List α) :=
  (Finset.range (t + 1)).biUnion (fun t' ↦ blockDelTransSphere s t' b x)

/-- Definitional unfolding of `blockDelTransBall`. -/
theorem blockDelTransBall_def {α : Type*} [DecidableEq α] (s t b : ℕ) (x : List α) :
    blockDelTransBall s t b x =
      (Finset.range (t + 1)).biUnion (fun t' ↦ blockDelTransSphere s t' b x) := rfl

@[simp, grind =]
theorem mem_blockDelTransBall {α : Type*} [DecidableEq α] {s t b : ℕ} {x y : List α} :
    y ∈ blockDelTransBall s t b x ↔ ∃ t' ≤ t, HasBlockDelTransSeq b s t' x y := by
  simp [blockDelTransBall]

theorem length_eq_of_mem_blockDelTransBall {α : Type*} [DecidableEq α] {s t b : ℕ} {x y : List α}
    (h : y ∈ blockDelTransBall s t b x) : y.length + s * b = x.length := by
  rcases mem_blockDelTransBall.mp h with ⟨t', -, hseq⟩; clear h
  induction hseq with
  | refl _ => simp
  | @del s₀ t₀ x₀ y₀ z₀ _ hzy ih =>
    have h1 := length_eq_of_mem_blockDel1 hzy
    have hmul : (s₀ + 1) * b = s₀ * b + b := Nat.succ_mul s₀ b
    omega
  | @trans s₀ t₀ x₀ y₀ z₀ _ hzy ih =>
    have h1 := length_eq_of_mem_blockTransSphere1 hzy; omega

theorem blockDelTransBall_subset_wordsOfLength {q s t b n : ℕ} {x : List (Fin q)}
    (hx : x.length = n) (hsb : s * b ≤ n) :
    blockDelTransBall s t b x ⊆ wordsOfLength q (n - s * b) := by
  intro y hy; rw [mem_wordsOfLength]; have hlen := length_eq_of_mem_blockDelTransBall hy; omega

theorem blockDel1_append_right {α : Type*} [DecidableEq α] {b : ℕ} {u y : List α}
    (w : List α) (hy : y ∈ blockDel1 b u) : y ++ w ∈ blockDel1 b (u ++ w) := by
  rcases mem_blockDel1_iff.mp hy with ⟨i, hi, rfl⟩; rw [mem_blockDel1_iff]
  refine ⟨i, by simp; omega, ?_⟩
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length hi,
    List.append_assoc]

theorem blockTransSphere1_append_right {α : Type*} [DecidableEq α] {b : ℕ} {u y : List α}
    (w : List α) (hy : y ∈ blockTransSphere1 b u) :
    y ++ w ∈ blockTransSphere1 b (u ++ w) := by
  rcases mem_blockTransSphere1_iff.mp hy with ⟨hne, i, hi, rfl⟩; rw [mem_blockTransSphere1_iff]
  refine ⟨fun hEq ↦ hne ((List.append_left_inj w).mp hEq), i, by simp; omega, ?_⟩
  unfold blockTranspose0
  have hi' : i + 2 * b ≤ (u ++ w).length := by simp; omega
  simp only [hi, hi', ↓reduceIte]
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega), List.drop_append_of_le_length hi]
  simp [List.append_assoc]

theorem append_right_mem_blockDelTransBall {α : Type*} [DecidableEq α] {s t b : ℕ}
    {u y : List α} (w : List α) (hy : y ∈ blockDelTransBall s t b u) :
    y ++ w ∈ blockDelTransBall s t b (u ++ w) := by
  rcases mem_blockDelTransBall.mp hy with ⟨t', ht', hseq⟩; clear hy
  have hseq' : HasBlockDelTransSeq b s t' (u ++ w) (y ++ w) := by
    clear ht'
    induction hseq with
    | refl x₀ => exact HasBlockDelTransSeq.refl (x₀ ++ w)
    | del _ hzy ih => exact HasBlockDelTransSeq.del ih (blockDel1_append_right w hzy)
    | trans _ hzy ih => exact HasBlockDelTransSeq.trans ih (blockTransSphere1_append_right w hzy)
  exact mem_blockDelTransBall.mpr ⟨t', ht', hseq'⟩

/-- Definition V.1 (`\label{dfn_blockcode}`): a code $\mathcal{C} \subseteq \Sigma_q^n$ is an
$(s, t, b)$-block-deletion-transposition correcting code if
$\mathcal{B}_{s,t}^b(\mathbf{x}) \cap \mathcal{B}_{s,t}^b(\mathbf{y}) = \emptyset$ for any two
distinct codewords $\mathbf{x}, \mathbf{y} \in \mathcal{C}$. -/
def IsBlockDelTransCode {α : Type*} [DecidableEq α] (s t b : ℕ) (C : Finset (List α)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (blockDelTransBall s t b x) (blockDelTransBall s t b y)

/-- Definitional unfolding of `IsBlockDelTransCode`. -/
theorem isBlockDelTransCode_def {α : Type*} [DecidableEq α] (s t b : ℕ) (C : Finset (List α)) :
    IsBlockDelTransCode s t b C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (blockDelTransBall s t b x) (blockDelTransBall s t b y) :=
  Iff.rfl

theorem isBlockDelTransCode_iff_isChannelCode {α : Type*} [DecidableEq α]
    (s t b : ℕ) (C : Finset (List α)) :
    IsBlockDelTransCode s t b C ↔ IsChannelCode (blockDelTransBall s t b) C := Iff.rfl

theorem isBlockDelTransCode_subset {α : Type*} [DecidableEq α] {s t b : ℕ}
    {C₁ C₂ : Finset (List α)} (hsub : C₁ ⊆ C₂) (hC₂ : IsBlockDelTransCode s t b C₂) :
    IsBlockDelTransCode s t b C₁ :=
  fun x hx y hy hne ↦ hC₂ x (hsub hx) y (hsub hy) hne

/-! ### Section 2: $b \times (n/b)$ Array Decomposition $A(\mathbf{x})$ and Equation (19) -/

/-- The $b \times k$ array $A(\mathbf{x})$ (represented by its $b$ rows of length $k$)
associated with a word $\mathbf{x}$ of length $n = b k$, where entry $(i, j)$ is $x_{jb + i}$. -/
def wordToRows {α : Type*} (b k : ℕ) (x : List α) (i : Fin b) : List α :=
  (List.range k).filterMap fun j ↦ x[j * b + i.val]?

/-- Definitional unfolding of `wordToRows`. -/
theorem wordToRows_def {α : Type*} (b k : ℕ) (x : List α) (i : Fin b) :
    wordToRows b k x i = (List.range k).filterMap fun j ↦ x[j * b + i.val]? := rfl

/-- Flatten a $b \times k$ row-family $R : \mathrm{Fin}\ b \to \mathrm{List}\ \alpha$ column by
column back into a word of length $b k$. -/
def rowsToWord {α : Type*} (b k : ℕ) (R : Fin b → List α) : List α :=
  (List.range k).flatMap fun j ↦ (List.finRange b).filterMap fun i ↦ (R i)[j]?

/-- Definitional unfolding of `rowsToWord`. -/
theorem rowsToWord_def {α : Type*} (b k : ℕ) (R : Fin b → List α) :
    rowsToWord b k R =
      (List.range k).flatMap fun j ↦ (List.finRange b).filterMap fun i ↦ (R i)[j]? := rfl

private theorem filterMap_getElem?_range {α : Type*} (x : List α) (f : ℕ → ℕ) (k : ℕ)
    (hf : ∀ j < k, f j < x.length) :
    ((List.range k).filterMap fun j ↦ x[f j]?) =
      (List.finRange k).map fun j : Fin k ↦ x[f j.val]'(hf j.val j.isLt) := by
  induction k generalizing f with
  | zero =>
    rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, List.filterMap_cons, List.finRange_succ, List.map_cons]
    have h0 : f 0 < x.length := hf 0 (Nat.zero_lt_succ k)
    simp only [List.getElem?_eq_getElem h0, List.filterMap_map]
    congr 1
    have ih' := ih (fun j ↦ f (j + 1)) (fun j hj ↦ hf (j + 1) (Nat.succ_lt_succ hj))
    simpa [Function.comp_def, List.map_map] using ih'

theorem length_wordToRows {α : Type*} {b k : ℕ} {x : List α} (hx : x.length = b * k)
    (i : Fin b) : (wordToRows b k x i).length = k := by
  have hlt : ∀ j < k, j * b + i.val < x.length := by
    intro j hj
    have h1 : (j + 1) * b ≤ k * b := Nat.mul_le_mul_right b hj
    have h2 : (j + 1) * b = j * b + b := Nat.succ_mul j b
    have h3 : k * b = b * k := Nat.mul_comm k b
    omega
  rw [wordToRows_def, filterMap_getElem?_range x (fun j ↦ j * b + i.val) k hlt]
  simp

theorem getElem_wordToRows {α : Type*} {b k : ℕ} {x : List α} (hx : x.length = b * k)
    (i : Fin b) {j : ℕ} (hj : j < k) :
    (wordToRows b k x i)[j]'(by rw [length_wordToRows hx i]; exact hj) =
      x[j * b + i.val]'(by
        have h1 : (j + 1) * b ≤ k * b := Nat.mul_le_mul_right b hj
        have h2 : (j + 1) * b = j * b + b := Nat.succ_mul j b
        have h3 : k * b = b * k := Nat.mul_comm k b
        omega) := by
  have hlt : ∀ m < k, m * b + i.val < x.length := by
    intro m hm
    have h1 : (m + 1) * b ≤ k * b := Nat.mul_le_mul_right b hm
    have h2 : (m + 1) * b = m * b + b := Nat.succ_mul m b
    have h3 : k * b = b * k := Nat.mul_comm k b
    omega
  simp only [wordToRows_def, filterMap_getElem?_range x (fun m ↦ m * b + i.val) k hlt,
    List.getElem_map, List.getElem_finRange]
  rfl

private theorem filterMap_finRange_getElem? {α : Type*} {b : ℕ} (g : Fin b → List α)
    (j : ℕ) (hj : ∀ i : Fin b, j < (g i).length) :
    ((List.finRange b).filterMap fun i ↦ (g i)[j]?) =
      (List.finRange b).map fun i : Fin b ↦ (g i)[j]'(hj i) := by
  induction b with
  | zero =>
    rfl
  | succ b ih =>
    rw [List.finRange_succ, List.filterMap_cons, List.map_cons]
    have h0 : j < (g 0).length := hj 0
    simp only [List.getElem?_eq_getElem h0, List.filterMap_map]
    congr 1
    have ih' := ih (fun i : Fin b ↦ g i.succ) (fun i ↦ hj i.succ)
    simpa [Function.comp_def, List.map_map] using ih'

theorem length_rowsToWord {α : Type*} {b k : ℕ} {R : Fin b → List α}
    (hR : ∀ i : Fin b, (R i).length = k) :
    (rowsToWord b k R).length = b * k := by
  rw [rowsToWord_def, List.length_flatMap]
  have hmap :
      ((List.range k).map fun j ↦ ((List.finRange b).filterMap fun i ↦ (R i)[j]?).length) =
        List.replicate k b := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      have hjR : ∀ i : Fin b, j < (R i).length := fun i ↦ by rw [hR i]; exact hj1
      simp [filterMap_finRange_getElem? R j hjR]
  rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

private theorem getElem_flatten_of_len {α : Type*} {L : List (List α)} {b : ℕ}
    (hlen : ∀ l ∈ L, l.length = b) {c r : ℕ} (hc : c < L.length) (hr : r < b)
    (hidx : c * b + r < L.flatten.length) :
    L.flatten[c * b + r]'hidx =
      (L[c]'hc)[r]'(by rw [hlen L[c] (List.getElem_mem hc)]; exact hr) := by
  induction L generalizing c with
  | nil => simp at hc
  | cons hd tl ih =>
    have hhd : hd.length = b := hlen hd List.mem_cons_self
    cases c with
    | zero =>
      simp only [List.flatten_cons, zero_mul, zero_add, List.getElem_cons_zero]
      exact List.getElem_append_left (by omega)
    | succ c =>
      have hc' : c < tl.length := Nat.succ_lt_succ_iff.mp hc
      have hidx' : c * b + r < tl.flatten.length := by
        simp only [List.flatten_cons, List.length_append, hhd] at hidx
        have h1 : (c + 1) * b = c * b + b := Nat.succ_mul c b
        omega
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by
        have h1 : (c + 1) * b = c * b + b := Nat.succ_mul c b
        omega)]
      have hsub : (c + 1) * b + r - hd.length = c * b + r := by
        have h1 : (c + 1) * b = c * b + b := Nat.succ_mul c b
        omega
      simp only [hsub]
      exact ih (fun l hl ↦ hlen l (List.mem_cons_of_mem hd hl)) hc' hidx'

theorem rowsToWord_wordToRows {α : Type*} {b k : ℕ} {x : List α} (hx : x.length = b * k) :
    rowsToWord b k (wordToRows b k x) = x := by
  apply List.ext_getElem
  · rw [length_rowsToWord (length_wordToRows hx), hx]
  · intro idx h1 h2
    have hb : 0 < b := by
      by_contra hb0
      simp only [not_lt, Nat.le_zero] at hb0
      subst hb0
      simp at hx
      simp [hx] at h2
    have hidx : idx < b * k := by omega
    have hcol : idx / b < k := Nat.div_lt_of_lt_mul hidx
    have hrow : idx % b < b := Nat.mod_lt idx hb
    let i : Fin b := ⟨idx % b, hrow⟩
    let j : ℕ := idx / b
    have hjb_comm : j * b = b * j := Nat.mul_comm j b
    have hjR : ∀ m : Fin b, j < (wordToRows b k x m).length := fun m ↦ by
      rw [length_wordToRows hx m]
      exact hcol
    have hflat_eq :
        rowsToWord b k (wordToRows b k x) =
          ((List.finRange k).map fun c : Fin k ↦
            (List.finRange b).map fun r : Fin b ↦
              (wordToRows b k x r)[c.val]'(hjR r |> fun _ ↦ by
                rw [length_wordToRows hx r]; exact c.isLt)).flatten := by
      rw [rowsToWord_def, List.flatMap_def]
      congr 1
      apply List.ext_getElem
      · simp
      · intro c hc1 hc2
        simp only [List.length_map, List.length_range] at hc1
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
        exact filterMap_finRange_getElem? (wordToRows b k x) c fun r ↦ by
          rw [length_wordToRows hx r]
          exact hc1
    have hget_inner :
        (rowsToWord b k (wordToRows b k x))[idx]'h1 =
          (wordToRows b k x i)[j]'(hjR i) := by
      have hidx_eq : j * b + i.val = idx := by
        dsimp only [i, j] at hjb_comm ⊢
        have := Nat.div_add_mod idx b
        omega
      have h1' :
          (((List.finRange k).map fun c : Fin k ↦
            (List.finRange b).map fun r : Fin b ↦
              (wordToRows b k x r)[c.val]'(by rw [length_wordToRows hx r]; exact c.isLt)).flatten)[
                j * b + i.val]'(by
                  rw [← hflat_eq, hidx_eq]
                  exact h1) =
            (wordToRows b k x i)[j]'(hjR i) := by
        have hlen_each :
            ∀ l ∈ (List.finRange k).map (fun c : Fin k ↦
              (List.finRange b).map fun r : Fin b ↦
                (wordToRows b k x r)[c.val]'(by rw [length_wordToRows hx r]; exact c.isLt)),
              l.length = b := by
          intro l hl
          rcases List.mem_map.mp hl with ⟨c, _, rfl⟩
          simp
        rw [getElem_flatten_of_len hlen_each
          (by simp only [List.length_map, List.length_finRange]; exact hcol) hrow]
        simp [i, j]
      have hcongr :
          (rowsToWord b k (wordToRows b k x))[idx]'h1 =
            (((List.finRange k).map fun c : Fin k ↦
              (List.finRange b).map fun r : Fin b ↦
                (wordToRows b k x r)[c.val]'(by
                  rw [length_wordToRows hx r]; exact c.isLt)).flatten)[
                  j * b + i.val]'(by
                    rw [← hflat_eq, hidx_eq]
                    exact h1) := by
        congr 1
        exact hidx_eq.symm
      exact hcongr.trans h1'
    rw [hget_inner, getElem_wordToRows hx i hcol]
    congr 1
    dsimp only [i, j] at hjb_comm ⊢
    have := Nat.div_add_mod idx b
    omega

theorem wordToRows_rowsToWord {α : Type*} {b k : ℕ} {R : Fin b → List α}
    (hR : ∀ i : Fin b, (R i).length = k) :
    wordToRows b k (rowsToWord b k R) = R := by
  funext i
  have hlen : (rowsToWord b k R).length = b * k := length_rowsToWord hR
  apply List.ext_getElem
  · rw [length_wordToRows hlen i, hR i]
  · intro j hj1 hj2
    rw [length_wordToRows hlen i] at hj1
    rw [getElem_wordToRows hlen i hj1]
    have hjR : ∀ m : Fin b, j < (R m).length := fun m ↦ by rw [hR m]; exact hj1
    have hflat_eq :
        rowsToWord b k R =
          ((List.finRange k).map fun c : Fin k ↦
            (List.finRange b).map fun r : Fin b ↦
              (R r)[c.val]'(by rw [hR r]; exact c.isLt)).flatten := by
      rw [rowsToWord_def, List.flatMap_def]
      congr 1
      apply List.ext_getElem
      · simp
      · intro c hc1 hc2
        simp only [List.length_map, List.length_range] at hc1
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
        exact filterMap_finRange_getElem? R c fun r ↦ by rw [hR r]; exact hc1
    have hlen_each :
        ∀ l ∈ (List.finRange k).map (fun c : Fin k ↦
          (List.finRange b).map fun r : Fin b ↦
            (R r)[c.val]'(by rw [hR r]; exact c.isLt)),
          l.length = b := by
      intro l hl
      rcases List.mem_map.mp hl with ⟨c, _, rfl⟩
      simp
    have hget :
        (((List.finRange k).map fun c : Fin k ↦
          (List.finRange b).map fun r : Fin b ↦
            (R r)[c.val]'(by rw [hR r]; exact c.isLt)).flatten)[j * b + i.val]'(by
              rw [← hflat_eq, hlen]
              have h1 : (j + 1) * b ≤ k * b := Nat.mul_le_mul_right b hj1
              have h2 : (j + 1) * b = j * b + b := Nat.succ_mul j b
              have h3 : k * b = b * k := Nat.mul_comm k b
              omega) = (R i)[j]'hj2 := by
      rw [getElem_flatten_of_len hlen_each
        (by simp only [List.length_map, List.length_finRange]; exact hj1) i.isLt]
      simp
    have hcongr :
        (rowsToWord b k R)[j * b + i.val]'(by
          have h1 : (j + 1) * b ≤ k * b := Nat.mul_le_mul_right b hj1
          have h2 : (j + 1) * b = j * b + b := Nat.succ_mul j b
          have h3 : k * b = b * k := Nat.mul_comm k b
          omega) =
        (((List.finRange k).map fun c : Fin k ↦
          (List.finRange b).map fun r : Fin b ↦
            (R r)[c.val]'(by rw [hR r]; exact c.isLt)).flatten)[j * b + i.val]'(by
              rw [← hflat_eq, hlen]
              have h1 : (j + 1) * b ≤ k * b := Nat.mul_le_mul_right b hj1
              have h2 : (j + 1) * b = j * b + b := Nat.succ_mul j b
              have h3 : k * b = b * k := Nat.mul_comm k b
              omega) := by
      congr 1
    exact hcongr.trans hget

private theorem rowsToWord_eraseIdx {α : Type*} {b k : ℕ} {R : Fin b → List α}
    (hR : ∀ i : Fin b, (R i).length = k + 1) {c : ℕ} (hc : c < k + 1) :
    rowsToWord b k (fun i ↦ (R i).eraseIdx c) =
      (rowsToWord b (k + 1) R).take (c * b) ++ (rowsToWord b (k + 1) R).drop (c * b + b) := by
  have hR' : ∀ i : Fin b, ((R i).eraseIdx c).length = k := fun i ↦ by
    rw [List.length_eraseIdx_of_lt (by rw [hR i]; exact hc), hR i]
    omega
  have hlen_orig : (rowsToWord b (k + 1) R).length = b * (k + 1) := length_rowsToWord hR
  have hcb : c * b + b ≤ b * (k + 1) := by
    have h1 : (c + 1) * b ≤ (k + 1) * b := Nat.mul_le_mul_right b hc
    have h2 : (c + 1) * b = c * b + b := Nat.succ_mul c b
    have h3 : (k + 1) * b = b * (k + 1) := Nat.mul_comm (k + 1) b
    omega
  apply List.ext_getElem
  · rw [length_rowsToWord hR']
    simp only [List.length_append, List.length_take, List.length_drop, hlen_orig]
    have hmul : b * (k + 1) = b * k + b := Nat.mul_succ b k
    omega
  · intro idx h1 h2
    have hb : 0 < b := by
      by_contra hb0
      simp only [not_lt, Nat.le_zero] at hb0
      subst hb0
      rw [length_rowsToWord hR'] at h1
      simp at h1
    have hidx_bk : idx < b * k := by rwa [length_rowsToWord hR'] at h1
    let i : Fin b := ⟨idx % b, Nat.mod_lt idx hb⟩
    let j : ℕ := idx / b
    have hjb_comm : j * b = b * j := Nat.mul_comm j b
    have hj_lt : j < k := Nat.div_lt_of_lt_mul hidx_bk
    have hidx_eq : j * b + i.val = idx := by
      dsimp only [i, j] at hjb_comm ⊢
      have := Nat.div_add_mod idx b
      omega
    have hL :
        (rowsToWord b k (fun m ↦ (R m).eraseIdx c))[idx]'h1 =
          ((R i).eraseIdx c)[j]'(by rw [hR' i]; exact hj_lt) := by
      have hrow := getElem_wordToRows (length_rowsToWord hR') i hj_lt
      simp only [wordToRows_rowsToWord hR'] at hrow
      have hcongr :
          (rowsToWord b k (fun m ↦ (R m).eraseIdx c))[idx]'h1 =
            (rowsToWord b k (fun m ↦ (R m).eraseIdx c))[j * b + i.val]'(by
              rw [length_rowsToWord hR']; omega) := by
        congr 1
        exact hidx_eq.symm
      exact hcongr.trans hrow.symm
    rw [hL]
    by_cases hjc : j < c
    · have hidx_cb : idx < c * b := by
        have h1' : (j + 1) * b ≤ c * b := Nat.mul_le_mul_right b hjc
        have h2' : (j + 1) * b = j * b + b := Nat.succ_mul j b
        omega
      rw [List.getElem_append_left (by simp [hlen_orig]; omega), List.getElem_take]
      simp only [List.getElem_eraseIdx, hjc, dite_true]
      have hrow := getElem_wordToRows hlen_orig i (by omega : j < k + 1)
      simp only [wordToRows_rowsToWord hR] at hrow
      rw [hrow]
      congr 1
    · have hidx_ge : c * b ≤ idx := by
        have h1' : c * b ≤ j * b := Nat.mul_le_mul_right b (by omega)
        omega
      rw [List.getElem_append_right (by simp [hlen_orig]; omega), List.getElem_drop]
      simp only [List.getElem_eraseIdx, hjc, dite_false,
        List.length_take, hlen_orig, Nat.min_eq_left (by omega : c * b ≤ b * (k + 1))]
      have hrow := getElem_wordToRows hlen_orig i (by omega : j + 1 < k + 1)
      simp only [wordToRows_rowsToWord hR] at hrow
      rw [hrow]
      congr 1
      have : (j + 1) * b = j * b + b := Nat.succ_mul j b
      omega

private theorem rowsToWord_transpose0 {α : Type*} {b k : ℕ} {R : Fin b → List α}
    (hR : ∀ i : Fin b, (R i).length = k) {c : ℕ} (hc : c + 1 < k) :
    rowsToWord b k (fun i ↦ transpose0 (R i) c) =
      blockTranspose0 b (rowsToWord b k R) (c * b) := by
  have hR' : ∀ i : Fin b, (transpose0 (R i) c).length = k := fun i ↦ by
    rw [length_transpose0, hR i]
  have hlen_orig : (rowsToWord b k R).length = b * k := length_rowsToWord hR
  have hcb2 : c * b + 2 * b ≤ b * k := by
    have h1 : (c + 2) * b ≤ k * b := Nat.mul_le_mul_right b hc
    have h2 : (c + 2) * b = c * b + 2 * b := by ring
    have h3 : k * b = b * k := Nat.mul_comm k b
    omega
  apply List.ext_getElem
  · rw [length_rowsToWord hR', length_blockTranspose0, hlen_orig]
  · intro idx h1 h2
    have hb : 0 < b := by
      by_contra hb0
      simp only [not_lt, Nat.le_zero] at hb0
      subst hb0
      rw [length_rowsToWord hR'] at h1
      simp at h1
    have hidx_bk : idx < b * k := by rwa [length_rowsToWord hR'] at h1
    let i : Fin b := ⟨idx % b, Nat.mod_lt idx hb⟩
    let j : ℕ := idx / b
    have hjb_comm : j * b = b * j := Nat.mul_comm j b
    have hj_lt : j < k := Nat.div_lt_of_lt_mul hidx_bk
    have hidx_eq : j * b + i.val = idx := by
      dsimp only [i, j] at hjb_comm ⊢
      have := Nat.div_add_mod idx b
      omega
    have hL :
        (rowsToWord b k (fun m ↦ transpose0 (R m) c))[idx]'h1 =
          (transpose0 (R i) c)[j]'(by rw [hR' i]; exact hj_lt) := by
      have hrow := getElem_wordToRows (length_rowsToWord hR') i hj_lt
      simp only [wordToRows_rowsToWord hR'] at hrow
      have hcongr :
          (rowsToWord b k (fun m ↦ transpose0 (R m) c))[idx]'h1 =
            (rowsToWord b k (fun m ↦ transpose0 (R m) c))[j * b + i.val]'(by
              rw [length_rowsToWord hR']; omega) := by
        congr 1
        exact hidx_eq.symm
      exact hcongr.trans hrow.symm
    have hci : c + 1 < (R i).length := by rw [hR i]; exact hc
    rw [hL]
    unfold blockTranspose0
    simp only [hlen_orig, hcb2, ↓reduceIte]
    have hget_orig : ∀ {m : ℕ} (hm : m < k),
        (rowsToWord b k R)[m * b + i.val]'(by
          have h1' : (m + 1) * b ≤ k * b := Nat.mul_le_mul_right b hm
          have h2' : (m + 1) * b = m * b + b := Nat.succ_mul m b
          have h3' : k * b = b * k := Nat.mul_comm k b
          omega) = (R i)[m]'(by rw [hR i]; exact hm) := by
      intro m hm
      have hrow := getElem_wordToRows hlen_orig i hm
      simp only [wordToRows_rowsToWord hR] at hrow
      exact hrow.symm
    by_cases hjc : j < c
    · have hidx_cb : idx < c * b := by
        have h1' : (j + 1) * b ≤ c * b := Nat.mul_le_mul_right b hjc
        have h2' : (j + 1) * b = j * b + b := Nat.succ_mul j b
        omega
      rw [getElem_transpose0_of_ne (R i) c (by rw [hR i]; exact hj_lt) (by omega) (by omega),
        List.getElem_append_left (by simp [hlen_orig]; omega),
        List.getElem_append_left (by simp [hlen_orig]; omega),
        List.getElem_append_left (by simp [hlen_orig]; omega),
        List.getElem_take]
      have hcongr :
          (rowsToWord b k R)[idx]'(by omega) =
            (rowsToWord b k R)[j * b + i.val]'(by omega) := by
        congr 1
        exact hidx_eq.symm
      exact (hcongr.trans (hget_orig hj_lt)).symm
    · by_cases hjc0 : j = c
      · have hj_eq : j = c := hjc0
        simp only [hj_eq] at hidx_eq ⊢
        have hc1b : (c + 1) * b = c * b + b := Nat.succ_mul c b
        rw [getElem_transpose0_left (R i) hci,
          List.getElem_append_left (by simp [hlen_orig]; omega),
          List.getElem_append_left (by simp [hlen_orig]; omega),
          List.getElem_append_right (by simp [hlen_orig]; omega)]
        simp only [List.length_take, hlen_orig, Nat.min_eq_left (by omega : c * b ≤ b * k)]
        rw [List.getElem_take, List.getElem_drop]
        have hcongr :
            (rowsToWord b k R)[c * b + b + (idx - c * b)]'(by omega) =
              (rowsToWord b k R)[(c + 1) * b + i.val]'(by omega) := by
          congr 1
          omega
        exact (hcongr.trans (hget_orig hc)).symm
      · by_cases hjc1 : j = c + 1
        · have hj_eq1 : j = c + 1 := hjc1
          simp only [hj_eq1] at hidx_eq ⊢
          have hc1b : (c + 1) * b = c * b + b := Nat.succ_mul c b
          have hc2b : (c + 2) * b = c * b + 2 * b := by ring
          have hidx_lo : c * b + b ≤ idx := by omega
          have hidx_hi : idx < c * b + 2 * b := by omega
          rw [getElem_transpose0_right (R i) hci,
            List.getElem_append_left (by simp [hlen_orig]; omega),
            List.getElem_append_right (by simp [hlen_orig]; omega)]
          simp only [List.length_append, List.length_take, List.length_drop, hlen_orig,
            Nat.min_eq_left (by omega : c * b ≤ b * k),
            Nat.min_eq_left (by omega : b ≤ b * k - (c * b + b))]
          rw [List.getElem_take, List.getElem_drop]
          have hcongr :
              (rowsToWord b k R)[c * b + (idx - (c * b + b))]'(by omega) =
                (rowsToWord b k R)[c * b + i.val]'(by omega) := by
            congr 1
            omega
          exact (hcongr.trans (hget_orig (by omega))).symm
        · have hidx_ge2 : c * b + 2 * b ≤ idx := by
            have h1' : (c + 2) * b ≤ j * b := Nat.mul_le_mul_right b (by omega)
            have h2' : (c + 2) * b = c * b + 2 * b := by ring
            omega
          rw [getElem_transpose0_of_ne (R i) c (by rw [hR i]; exact hj_lt) (by omega) (by omega),
            List.getElem_append_right (by simp [hlen_orig]; omega)]
          simp only [List.length_append, List.length_take, List.length_drop, hlen_orig,
            Nat.min_eq_left (by omega : c * b ≤ b * k),
            Nat.min_eq_left (by omega : b ≤ b * k - (c * b + b)),
            Nat.min_eq_left (by omega : b ≤ b * k - c * b)]
          rw [List.getElem_drop]
          have hcongr :
              (rowsToWord b k R)[c * b + 2 * b + (idx - (c * b + b + b))]'(by omega) =
                (rowsToWord b k R)[j * b + i.val]'(by omega) := by
            congr 1
            omega
          exact (hcongr.trans (hget_orig hj_lt)).symm

/-- The row-consistent subset
$\{y \in \mathcal{B}_{s,t}^b(\mathbf{x}) \mid \forall i,\,
y_i \in \mathcal{B}_{s,t}(A(\mathbf{x})_i)\}$
(realized as words in `blockDelTransBall s t b x` obtained via `rowsToWord` from
`Fintype.piFinset` of the row balls `delTransBall s t (wordToRows b k x i)`), which contains
$\mathcal{A}(\mathbf{x})$. -/
def colDelTransMatrices {α : Type*} [DecidableEq α] (s t b k : ℕ) (x : List α) :
    Finset (List α) :=
  ((Fintype.piFinset fun i : Fin b ↦ delTransBall s t (wordToRows b k x i)).image
    (rowsToWord b (k - s))).filter (fun y ↦ y ∈ blockDelTransBall s t b x)

/-- Every row ball $\mathcal{B}_{s,t}(A(\mathbf{x})_i)$ has cardinality at most
`#(colDelTransMatrices s t b k x) ≤ #(blockDelTransBall s t b x)` when $|\mathbf{x}| = b k$,
where `colDelTransMatrices s t b k x` is the row-consistent subset containing
$\mathcal{A}(\mathbf{x})$. -/
theorem card_delTransBall_row_le_card_blockDelTransBall {α : Type*} [DecidableEq α]
    {s t b k : ℕ} {x : List α} (hx : x.length = b * k) (hsk : s ≤ k) (i₀ : Fin b) :
    #(delTransBall s t (wordToRows b k x i₀)) ≤ #(colDelTransMatrices s t b k x) ∧
      #(colDelTransMatrices s t b k x) ≤ #(blockDelTransBall s t b x) := by
  have hsub_A : colDelTransMatrices s t b k x ⊆ blockDelTransBall s t b x :=
    fun _ hy ↦ (Finset.mem_filter.mp hy).2
  refine ⟨?_, Finset.card_le_card hsub_A⟩
  have hsurj :
      delTransBall s t (wordToRows b k x i₀) ⊆
        (colDelTransMatrices s t b k x).image (fun y ↦ wordToRows b (k - s) y i₀) := by
    intro y₀ hy₀
    rcases mem_delTransBall.mp hy₀ with ⟨t', ht', hseq⟩
    suffices hstep : ∀ {s₁ t₁ : ℕ} {u_start u₀ : List α}, HasDelTransSeq s₁ t₁ u_start u₀ →
        u_start = wordToRows b k x i₀ →
        s₁ ≤ k →
        ∃ R : Fin b → List α, (∀ i : Fin b, (R i).length = k - s₁) ∧
          (∀ i : Fin b, R i ∈ delTransBall s₁ t₁ (wordToRows b k x i)) ∧
          R i₀ = u₀ ∧
          rowsToWord b (k - s₁) R ∈ blockDelTransBall s₁ t₁ b x by
      rcases hstep hseq rfl hsk with ⟨R, hRlen, hRball, hRi₀, hy_mem⟩
      have hy_mem_t : rowsToWord b (k - s) R ∈ blockDelTransBall s t b x := by
        rcases mem_blockDelTransBall.mp hy_mem with ⟨t'', ht'', hseq_b⟩
        exact mem_blockDelTransBall.mpr ⟨t'', le_trans ht'' ht', hseq_b⟩
      have hRball_t : ∀ i : Fin b, R i ∈ delTransBall s t (wordToRows b k x i) := by
        intro i
        rcases mem_delTransBall.mp (hRball i) with ⟨t'', ht'', hseq_i⟩
        exact mem_delTransBall.mpr ⟨t'', le_trans ht'' ht', hseq_i⟩
      refine Finset.mem_image.mpr ⟨rowsToWord b (k - s) R, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨R, Fintype.mem_piFinset.mpr hRball_t, rfl⟩, hy_mem_t⟩
      · rw [wordToRows_rowsToWord hRlen, hRi₀]
    intro s₁ t₁ u_start u₀ hseq₁ hu_start hs₁k
    induction hseq₁ with
    | refl _ =>
      subst hu_start
      refine ⟨wordToRows b k x, fun i ↦ by rw [length_wordToRows hx i]; omega,
        fun i ↦ mem_delTransBall.mpr ⟨0, le_rfl, HasDelTransSeq.refl _⟩, rfl, ?_⟩
      rw [Nat.sub_zero, rowsToWord_wordToRows hx]
      exact mem_blockDelTransBall.mpr ⟨0, le_rfl, HasBlockDelTransSeq.refl x⟩
    | @del s₂ t₂ _ y₂ z₂ _ hzy ih =>
      rcases ih hu_start (by omega) with ⟨R, hRlen, hRball, hRi₀, hy_mem⟩
      rcases mem_delBall_one_iff_exists_eraseIdx.mp hzy with ⟨c, hc_lt, rfl⟩
      rw [← hRi₀, hRlen i₀] at hc_lt
      have hk_pos : 1 ≤ k - s₂ := by omega
      have hsub_eq : k - (s₂ + 1) = (k - s₂) - 1 := by omega
      let R' : Fin b → List α := fun i ↦ (R i).eraseIdx c
      have hR'len : ∀ i : Fin b, (R' i).length = k - (s₂ + 1) := fun i ↦ by
        dsimp only [R']
        rw [List.length_eraseIdx_of_lt (by rw [hRlen i]; exact hc_lt), hRlen i]
        omega
      refine ⟨R', hR'len, fun i ↦ ?_, ?_, ?_⟩
      · rcases mem_delTransBall.mp (hRball i) with ⟨t₃, ht₃, hseq_i⟩
        refine mem_delTransBall.mpr ⟨t₃, ht₃, HasDelTransSeq.del hseq_i ?_⟩
        exact mem_delBall_one_iff_exists_eraseIdx.mpr
          ⟨c, by rw [hRlen i]; exact hc_lt, rfl⟩
      · dsimp only [R']
        rw [hRi₀]
      · rcases mem_blockDelTransBall.mp hy_mem with ⟨t₃, ht₃, hseq_b⟩
        refine mem_blockDelTransBall.mpr ⟨t₃, ht₃, HasBlockDelTransSeq.del hseq_b ?_⟩
        have hRlen' : ∀ i : Fin b, (R i).length = (k - (s₂ + 1)) + 1 := fun i ↦ by
          rw [hRlen i]; omega
        rw [rowsToWord_eraseIdx hRlen' (by omega)]
        rw [mem_blockDel1_iff]
        refine ⟨c * b, ?_, ?_⟩
        · rw [length_rowsToWord hRlen]
          have h1 : (c + 1) * b ≤ (k - s₂) * b := Nat.mul_le_mul_right b (by omega)
          have h2 : (c + 1) * b = c * b + b := Nat.succ_mul c b
          have h3 : (k - s₂) * b = b * (k - s₂) := Nat.mul_comm _ b
          omega
        · have hk_sub : k - (s₂ + 1) + 1 = k - s₂ := by omega
          rw [hk_sub]
    | @trans s₂ t₂ _ y₂ z₂ _ hzy ih =>
      rcases ih hu_start hs₁k with ⟨R, hRlen, hRball, hRi₀, hy_mem⟩
      rcases mem_transSphere1_iff.mp hzy with ⟨c, hcan, rfl⟩
      have hc1 : c + 1 < k - s₂ := by
        have := hcan.1
        rw [← hRi₀, hRlen i₀] at this
        exact this
      let R' : Fin b → List α := fun i ↦ transpose0 (R i) c
      have hR'len : ∀ i : Fin b, (R' i).length = k - s₂ := fun i ↦ by
        dsimp only [R']
        rw [length_transpose0, hRlen i]
      refine ⟨R', hR'len, fun i ↦ ?_, ?_, ?_⟩
      · rcases mem_delTransBall.mp (hRball i) with ⟨t₃, ht₃, hseq_i⟩
        by_cases hcan_i : CanTranspose0 (R i) c
        · refine mem_delTransBall.mpr ⟨t₃ + 1, Nat.add_le_add_right ht₃ 1,
            HasDelTransSeq.trans hseq_i ?_⟩
          exact mem_transSphere1_iff.mpr ⟨c, hcan_i, rfl⟩
        · have hR'_eq : R' i = R i := by
            dsimp only [R']
            rw [canTranspose0_def] at hcan_i
            push Not at hcan_i
            have hlt_i : c + 1 < (R i).length := by rw [hRlen i]; exact hc1
            have hEq_elem := hcan_i hlt_i
            rcases transpose0_eq_split (R i) hlt_i with ⟨hx_sp, htx_sp⟩
            rw [htx_sp]; conv_rhs => rw [hx_sp]
            rw [hEq_elem]
          rw [hR'_eq]
          exact mem_delTransBall.mpr ⟨t₃, by omega, hseq_i⟩
      · dsimp only [R']
        rw [hRi₀]
      · rcases mem_blockDelTransBall.mp hy_mem with ⟨t₃, ht₃, hseq_b⟩
        have htr_eq : rowsToWord b (k - s₂) R' =
            blockTranspose0 b (rowsToWord b (k - s₂) R) (c * b) :=
          rowsToWord_transpose0 hRlen hc1
        by_cases hsame : rowsToWord b (k - s₂) R' = rowsToWord b (k - s₂) R
        · rw [hsame]
          exact mem_blockDelTransBall.mpr ⟨t₃, by omega, hseq_b⟩
        · refine mem_blockDelTransBall.mpr ⟨t₃ + 1, Nat.add_le_add_right ht₃ 1,
            HasBlockDelTransSeq.trans hseq_b ?_⟩
          rw [htr_eq, mem_blockTransSphere1_iff]
          refine ⟨by rwa [← htr_eq], c * b, ?_, rfl⟩
          rw [length_rowsToWord hRlen]
          have h1 : (c + 2) * b ≤ (k - s₂) * b := Nat.mul_le_mul_right b hc1
          have h2 : (c + 2) * b = c * b + 2 * b := by ring
          have h3 : (k - s₂) * b = b * (k - s₂) := Nat.mul_comm _ b
          omega
  exact (Finset.card_le_card hsurj).trans Finset.card_image_le

/-! #### Row ball lower bound for Equation (19) -/

/-- Theorem III.4 real lower bound on a single row: if $s, t \ge 1$ and
$r(\mathbf{u}) \ge \max\{4s + 1, 4t + 2\}$, then
$\left(\frac{r(\mathbf{u}) - 1 - 2s}{2s}\right)^s \left(\frac{r(\mathbf{u}) - 2}{4t}\right)^t \le
|\mathcal{B}_{s,t}(\mathbf{u})|$. -/
theorem row_card_delTransBall_real_ge {α : Type*} [DecidableEq α] (u : List α)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hr : max (4 * s + 1) (4 * t + 2) ≤ runCount u) :
    (((runCount u : ℝ) - 1 - 2 * s) / (2 * s)) ^ s *
      (((runCount u : ℝ) - 2) / (4 * t)) ^ t ≤ #(delTransBall s t u) :=
  card_delTransBall_real_ge u hs ht hr

/-- Equation (19) (`\label{eq_blockupperbound1}`): for $|\mathbf{x}| = b k$ and any row $i$ with
$r(A(\mathbf{x})_i) \ge \max\{4s + 1, 4t + 2\}$,
$|\mathcal{B}_{s,t}^b(\mathbf{x})| \ge |\mathcal{A}(\mathbf{x})| \ge
|\mathcal{B}_{s,t}(A(\mathbf{x})_i)| \ge
\left(\frac{r(A(\mathbf{x})_i) - 1 - 2s}{2s}\right)^s
\left(\frac{r(A(\mathbf{x})_i) - 2}{4t}\right)^t$. -/
theorem eq_blockupperbound1 {α : Type*} [DecidableEq α] {s t b k : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hsk : s ≤ k) {x : List α} (hx : x.length = b * k)
    (i : Fin b) (hr : max (4 * s + 1) (4 * t + 2) ≤ runCount (wordToRows b k x i)) :
    (((runCount (wordToRows b k x i) : ℝ) - 1 - 2 * s) / (2 * s)) ^ s *
      (((runCount (wordToRows b k x i) : ℝ) - 2) / (4 * t)) ^ t ≤
      #(blockDelTransBall s t b x) := by
  have hrow := row_card_delTransBall_real_ge (wordToRows b k x i) hs ht hr
  have ⟨h1, h2⟩ := card_delTransBall_row_le_card_blockDelTransBall (s := s) (t := t) hx hsk i
  have h12 : (#(delTransBall s t (wordToRows b k x i)) : ℝ) ≤ #(blockDelTransBall s t b x) := by
    exact_mod_cast h1.trans h2
  exact hrow.trans h12

end Papers.arxiv_2507_04806
