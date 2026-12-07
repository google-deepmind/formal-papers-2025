module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Chunming Tang, Cuiling Fan,
   "Capacity-Achieving Codes for Noisy Insertion Channels", arXiv:2509.24161 (v2),
   https://arxiv.org/abs/2509.24161v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2509_24161.ComponentCodes

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Burst-Correcting and Final Capacity-Achieving Codes for Noisy Insertion Channels

This module formalizes the $2 \times (n/2)$ array decomposition, run-length limited (RLL)
irreducible code bounds, length-2 burst-insertion-correcting codes, and the final noisy
insertion code construction of Section 3 of Liu, Tang, and Fan, *Capacity-Achieving Codes for Noisy
Insertion Channels* (`arXiv:2509.24161v2`):
1. **Codeword array $A_2(x)$**: row extraction `evenSubseq` ($A_2(x)_1$) and `oddSubseq`
   ($A_2(x)_2$), interleaving reconstruction `interleave`, and splitting a $2$-burst insertion into
   adjacent-position single point insertions (`array_split_of_isTwoBurstInsertion`).
2. **Run-length limited (RLL) irreducible sets**: `headRunLen`, `maxRunLength`, `IsRll`,
   `rllWords` ($S_n(R)$), `irrRllWords` ($S_n^{\mathrm{Irr}}(R)$), and the counting lower bound
   $|S_n^{\mathrm{Irr}}(3\log_q n + 2)| \ge q(q-2)^{n-1}(1 - \frac{1}{2(q-2)\sqrt{n}})$
   (`card_irrRllWords_ge`).
3. **$2$-burst-insertion-correcting codes (`codeCB`, $C_{B(h,w,e,f,g)}(n)$)**: construction
   combining $S_n^{\mathrm{Irr}}(3\log_q n + 2)$, $C_{T(h,w)}(n/2)$, and
   $SVT_{(e,f,g)}(n/2, \lfloor 3\log_q n + 3\rfloor, q)$, unique $2$-burst insertion recovery
   (`codeCB_corrects_twoBurstInsertion`), size lower bound (`exists_card_codeCB_ge`), and
   redundancy bound (`redundancy_codeCB_le`).
4. **Final noisy insertion-correcting codes (`codeCF`, $\mathcal{C}_{F(a,b,d,h,w,e,f,g)}(n)$)**:
   intersection $C_{(a,b)}(n) \cap C_{T(a,d)}(n) \cap C_{B(h,w,e,f,g)}(n)$, proof of
   `IsNoisyInsCode` (`codeCF_isNoisyInsCode`), and pigeonhole size lower bound
   (`exists_card_codeCF_ge`).

## Main declarations

* `Papers.arxiv_2509_24161.evenSubseq`, `Papers.arxiv_2509_24161.oddSubseq`,
  `Papers.arxiv_2509_24161.interleave`,
  `Papers.arxiv_2509_24161.array_split_of_isTwoBurstInsertion`: $2 \times (n/2)$ codeword array
  operations and $2$-burst insertion decomposition.
* `Papers.arxiv_2509_24161.headRunLen`, `Papers.arxiv_2509_24161.maxRunLength`,
  `Papers.arxiv_2509_24161.IsRll`, `Papers.arxiv_2509_24161.rllWords`,
  `Papers.arxiv_2509_24161.irrRllWords`, `Papers.arxiv_2509_24161.card_irrRllWords_ge`: RLL
  constraint, sets $S_n(R)$ and $S_n^{\mathrm{Irr}}(R)$, and the lower bound for
  $S_n^{\mathrm{Irr}}(3\log_q n + 2)$.
* `Papers.arxiv_2509_24161.codeCB`,
  `Papers.arxiv_2509_24161.codeCB_corrects_twoBurstInsertion`,
  `Papers.arxiv_2509_24161.exists_card_codeCB_ge`,
  `Papers.arxiv_2509_24161.redundancy_codeCB_le`: Construction 4 code $C_{B(h,w,e,f,g)}(n)$,
  $2$-burst insertion correction, size lower bound, and redundancy bound.
* `Papers.arxiv_2509_24161.codeCF`, `Papers.arxiv_2509_24161.codeCF_isNoisyInsCode`,
  `Papers.arxiv_2509_24161.exists_card_codeCF_ge`: final code construction
  $\mathcal{C}_{F(a,b,d,h,w,e,f,g)}(n)$, noisy insertion-correction proof, and size lower bound.

## Source correspondence

* `Capacity-Achieving_Codes_for_Noisy_Insertion_Channels_20260311164203.tex` (`arXiv:2509.24161v2`):
  * Section 3, array $A_2(x)$ (lines 397–402): `evenSubseq`, `oddSubseq`, `interleave`,
    `array_split_of_isTwoBurstInsertion`.
  * Section 3, Definition 7 (line 403) and Lemma 3 (line 412): `maxRunLength`, `IsRll`,
    `rllWords`, `irrRllWords`, `card_irrRllWords_ge`.
  * Section 3, Construction 4 (`\label{Irr burst}`, line 439), Lemma 4 (line 449), Corollary 5
    (`\label{C_{B}}`, line 453), and Remark 6 (lines 460–464): `codeCB`,
    `codeCB_corrects_twoBurstInsertion`, `exists_card_codeCB_ge`, `redundancy_codeCB_le`.
  * Section 3, Construction 5 (`\label{final construction}`, line 467) and Theorem 7
    (`\label{main thm}`, line 487): `codeCF`, `codeCF_isNoisyInsCode`, `exists_card_codeCF_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_24161

/-! ### Codeword array $A_2(x)$ (`evenSubseq`, `oddSubseq`, `interleave`) -/

/-- The first row $A_2(x)_1$ of the $2 \times (n/2)$ codeword array, extracting elements at
0-based even indices $0, 2, 4, \dots$ (1-based odd positions $x_1, x_3, \dots, x_{n-1}$). -/
def evenSubseq {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: xs => a :: evenSubseq xs

/-- The second row $A_2(x)_2$ of the $2 \times (n/2)$ codeword array, extracting elements at
0-based odd indices $1, 3, 5, \dots$ (1-based even positions $x_2, x_4, \dots, x_n$). -/
def oddSubseq {α : Type*} : List α → List α
  | [] => []
  | [_] => []
  | _ :: b :: xs => b :: oddSubseq xs

/-- Column-by-column interleaving reconstructing a sequence from the two rows of its
$2 \times (n/2)$ codeword array. -/
def interleave {α : Type*} : List α → List α → List α
  | [], v => v
  | a :: us, [] => a :: us
  | a :: us, b :: vs => a :: b :: interleave us vs

@[simp, grind =]
theorem evenSubseq_nil {α : Type*} : evenSubseq ([] : List α) = [] := rfl

@[simp, grind =]
theorem evenSubseq_singleton {α : Type*} (a : α) : evenSubseq [a] = [a] := rfl

@[simp, grind =]
theorem evenSubseq_cons_cons {α : Type*} (a b : α) (xs : List α) :
    evenSubseq (a :: b :: xs) = a :: evenSubseq xs := rfl

@[simp, grind =]
theorem oddSubseq_nil {α : Type*} : oddSubseq ([] : List α) = [] := rfl

@[simp, grind =]
theorem oddSubseq_singleton {α : Type*} (a : α) : oddSubseq [a] = [] := rfl

@[simp, grind =]
theorem oddSubseq_cons_cons {α : Type*} (a b : α) (xs : List α) :
    oddSubseq (a :: b :: xs) = b :: oddSubseq xs := rfl

private lemma evenSubseq_oddSubseq_cons {α : Type*} (xs : List α) :
    (∀ a : α, evenSubseq (a :: xs) = a :: oddSubseq xs) ∧
      (∀ a : α, oddSubseq (a :: xs) = evenSubseq xs) := by
  induction xs using List.twoStepInduction with
  | nil => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | singleton _ => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | cons_cons b c ys ih =>
    exact ⟨fun a ↦ congrArg (a :: ·) (ih.1 c), fun _ ↦ congrArg (b :: ·) (ih.2 c)⟩

@[simp, grind =]
theorem evenSubseq_cons {α : Type*} (a : α) (xs : List α) :
    evenSubseq (a :: xs) = a :: oddSubseq xs := (evenSubseq_oddSubseq_cons xs).1 a

@[simp, grind =]
theorem oddSubseq_cons {α : Type*} (a : α) (xs : List α) :
    oddSubseq (a :: xs) = evenSubseq xs := (evenSubseq_oddSubseq_cons xs).2 a

@[simp, grind =]
theorem interleave_nil_left {α : Type*} (v : List α) : interleave [] v = v := rfl

@[simp, grind =]
theorem interleave_cons_nil {α : Type*} (a : α) (us : List α) :
    interleave (a :: us) [] = a :: us := rfl

@[simp, grind =]
theorem interleave_cons_cons {α : Type*} (a : α) (us : List α) (b : α) (vs : List α) :
    interleave (a :: us) (b :: vs) = a :: b :: interleave us vs := rfl

/-- Interleaving the two rows $A_2(x)_1$ and $A_2(x)_2$ recovers $x$. -/
@[simp, grind =]
theorem interleave_evenSubseq_oddSubseq {α : Type*} (x : List α) :
    interleave (evenSubseq x) (oddSubseq x) = x := by
  match x with
  | [] | [_] => rfl
  | a :: b :: xs =>
    simp only [evenSubseq_cons_cons, oddSubseq_cons_cons, interleave_cons_cons,
      interleave_evenSubseq_oddSubseq xs]

/-- Two sequences with equal first and second rows in $A_2(\cdot)$ are equal. -/
theorem eq_of_evenSubseq_eq_of_oddSubseq_eq {α : Type*} {x y : List α}
    (he : evenSubseq x = evenSubseq y) (ho : oddSubseq x = oddSubseq y) : x = y := by
  rw [← interleave_evenSubseq_oddSubseq x, ← interleave_evenSubseq_oddSubseq y, he, ho]

@[simp, grind =]
theorem length_evenSubseq {α : Type*} (x : List α) :
    (evenSubseq x).length = (x.length + 1) / 2 := by
  match x with
  | [] | [_] => simp
  | a :: b :: xs => simp only [evenSubseq_cons_cons, List.length_cons, length_evenSubseq xs]; omega

@[simp, grind =]
theorem length_oddSubseq {α : Type*} (x : List α) :
    (oddSubseq x).length = x.length / 2 := by
  match x with
  | [] | [_] => simp
  | a :: b :: xs => simp only [oddSubseq_cons_cons, List.length_cons, length_oddSubseq xs]; omega

theorem length_interleave {α : Type*} (u v : List α) :
    (interleave u v).length = u.length + v.length := by
  match u, v with
  | [], _ | _ :: _, [] => simp
  | a :: us, b :: vs =>
    simp only [interleave_cons_cons, List.length_cons, length_interleave us vs]; omega

theorem evenSubseq_interleave {α : Type*} {u v : List α}
    (h : u.length = v.length ∨ u.length = v.length + 1) :
    evenSubseq (interleave u v) = u := by
  match u, v with
  | [], [] | [_], [] => rfl
  | [], _ :: _ | _ :: _ :: _, [] => simp only [List.length_nil, List.length_cons] at h; omega
  | a :: us, b :: vs =>
    simp only [interleave_cons_cons, evenSubseq_cons_cons, List.cons.injEq, true_and]
    exact evenSubseq_interleave (by simpa using h)

theorem oddSubseq_interleave {α : Type*} {u v : List α}
    (h : u.length = v.length ∨ u.length = v.length + 1) :
    oddSubseq (interleave u v) = v := by
  match u, v with
  | [], [] | [_], [] => rfl
  | [], _ :: _ | _ :: _ :: _, [] => simp only [List.length_nil, List.length_cons] at h; omega
  | a :: us, b :: vs =>
    simp only [interleave_cons_cons, oddSubseq_cons_cons, List.cons.injEq, true_and]
    exact oddSubseq_interleave (by simpa using h)

private lemma evenSubseq_drop {α : Type*} (x : List α) (i : ℕ) :
    (evenSubseq x).drop i = evenSubseq (x.drop (2 * i)) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    match x with
    | [] => simp
    | [a] =>
      have h1 : [a].drop (2 * (i + 1)) = [] := List.drop_of_length_le (by simp; omega)
      have h2 : (evenSubseq [a]).drop (i + 1) = [] := List.drop_of_length_le (by simp)
      rw [h1, h2]; rfl
    | a :: b :: xs =>
      have hdrop : (a :: b :: xs).drop (2 * (i + 1)) = xs.drop (2 * i) := by
        rw [show 2 * (i + 1) = 2 * i + 2 by omega]; rfl
      rw [hdrop, evenSubseq_cons_cons, List.drop_succ_cons, ih xs]

private lemma evenSubseq_take_two_mul_sub_one {α : Type*} (z : List α) {L : ℕ} (hL : 1 ≤ L) :
    evenSubseq (z.take (2 * L - 1)) = (evenSubseq z).take L := by
  induction L generalizing z with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => cases z with | nil => simp | cons a zs => simp [evenSubseq_cons]
    | succ k =>
      match z with
      | [] => simp
      | [a] => rw [List.take_of_length_le (by simp; omega)]; simp
      | a :: b :: zs =>
        rw [show 2 * (k + 2) - 1 = (2 * (k + 1) - 1) + 2 by omega, List.take_succ_cons,
          evenSubseq_cons_cons]
        exact congrArg (a :: ·) (ih zs (by omega))

/-- Splitting a 2-burst insertion into two single-symbol point insertions on the rows
$A_2(x)_1$ and $A_2(x)_2$, whose insertion indices $p_1$ and $p_2$ satisfy either $p_2 = p_1$ or
$p_2 + 1 = p_1$. -/
theorem array_split_of_isTwoBurstInsertion {q : ℕ} {x y : List (Fin q)}
    (h : IsTwoBurstInsertion x y) :
    ∃ (p₁ s₁ : List (Fin q)) (d₁ : Fin q) (p₂ s₂ : List (Fin q)) (d₂ : Fin q),
      evenSubseq x = p₁ ++ s₁ ∧ evenSubseq y = p₁ ++ [d₁] ++ s₁ ∧
      oddSubseq x = p₂ ++ s₂ ∧ oddSubseq y = p₂ ++ [d₂] ++ s₂ ∧
      (p₂.length = p₁.length ∨ p₂.length + 1 = p₁.length) := by
  rcases h with ⟨u, w, c₁, c₂, rfl, rfl⟩
  induction u using List.twoStepInduction with
  | nil => refine ⟨[], evenSubseq w, c₁, [], oddSubseq w, c₂, ?_⟩; simp
  | singleton a => refine ⟨[a], oddSubseq w, c₂, [], evenSubseq w, c₁, ?_⟩; simp
  | cons_cons a b us ih =>
    obtain ⟨p₁, s₁, d₁, p₂, s₂, d₂, hx₁, hy₁, hx₂, hy₂, hlen⟩ := ih
    refine ⟨a :: p₁, s₁, d₁, b :: p₂, s₂, d₂,
      by simpa [List.cons_append] using congrArg (a :: ·) hx₁,
      by simpa [List.cons_append] using congrArg (a :: ·) hy₁,
      by simpa [List.cons_append] using congrArg (b :: ·) hx₂,
      by simpa [List.cons_append] using congrArg (b :: ·) hy₂, by simp; omega⟩

/-! ### Run-length limited (RLL) constraint and sets $S_n(R)$, $S_n^{\mathrm{Irr}}(R)$ -/

/-- Length of the initial contiguous run of `a` in `a :: xs`. -/
def headRunLen {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 1
  | b :: xs => if b = a then headRunLen a xs + 1 else 1

/-- Maximum run length (length of the longest contiguous constant sublist) of a list. -/
def maxRunLength {α : Type*} [DecidableEq α] : List α → ℕ
  | [] => 0
  | a :: xs => max (headRunLen a xs) (maxRunLength xs)

@[simp, grind =]
theorem maxRunLength_nil {α : Type*} [DecidableEq α] : maxRunLength ([] : List α) = 0 := rfl

@[simp, grind =]
theorem maxRunLength_cons {α : Type*} [DecidableEq α] (a : α) (xs : List α) :
    maxRunLength (a :: xs) = max (headRunLen a xs) (maxRunLength xs) := rfl

private lemma replicate_headRunLen_prefix {α : Type*} [DecidableEq α] (a : α) (xs : List α) :
    List.replicate (headRunLen a xs) a <+: a :: xs := by
  induction xs with
  | nil => simp [headRunLen]
  | cons b ys ih =>
    simp only [headRunLen]
    split_ifs with h
    · subst h
      rw [List.replicate_succ]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩
    · simp

private lemma headRunLen_le_of_replicate_prefix {α : Type*} [DecidableEq α]
    {a c : α} {xs : List α} {k : ℕ} (hk : 1 ≤ k) (hp : List.replicate k c <+: a :: xs) :
    k ≤ headRunLen a xs := by
  induction xs generalizing k with
  | nil =>
    have hlen := List.IsPrefix.length_le hp
    simp only [List.length_replicate, List.length_singleton] at hlen
    exact hlen
  | cons b ys ih =>
    rcases hp with ⟨t, ht⟩
    cases k with
    | zero => omega
    | succ m =>
      rw [List.replicate_succ, List.cons_append, List.cons.injEq] at ht
      rcases ht with ⟨rfl, ht'⟩
      cases m with
      | zero =>
        simp only [headRunLen]
        split_ifs <;> omega
      | succ m' =>
        have hba : b = c := by
          rw [List.replicate_succ, List.cons_append, List.cons.injEq] at ht'
          exact ht'.1.symm
        simp only [headRunLen, hba, ↓reduceIte]
        have hp' : List.replicate (m' + 1) c <+: c :: ys := ⟨t, by simpa [hba] using ht'⟩
        have ih' := ih (by omega) hp'
        omega

private lemma le_maxRunLength_of_replicate_infix {α : Type*} [DecidableEq α]
    {c : α} {k : ℕ} {x : List α} (h : List.replicate k c <:+: x) :
    k ≤ maxRunLength x := by
  induction x with
  | nil =>
    have hlen := h.length_le
    simp only [List.length_replicate, List.length_nil] at hlen
    omega
  | cons a xs ih =>
    by_cases hk : k = 0
    · omega
    · rcases h with ⟨u, w, huw⟩
      cases u with
      | nil =>
        have hp : List.replicate k c <+: a :: xs := ⟨w, by simpa using huw⟩
        exact (headRunLen_le_of_replicate_prefix (by omega) hp).trans (le_max_left _ _)
      | cons u₀ us =>
        have hxs : List.replicate k c <:+: xs := by
          refine ⟨us, w, ?_⟩
          simp only [List.cons_append, List.append_assoc, List.cons.injEq] at huw
          simpa [List.append_assoc] using huw.2
        exact (ih hxs).trans (le_max_right _ _)

private lemma exists_replicate_infix_of_le_maxRunLength {α : Type*} [DecidableEq α]
    {x : List α} {L : ℕ} (hL : 1 ≤ L) (hle : L ≤ maxRunLength x) :
    ∃ c : α, List.replicate L c <:+: x := by
  induction x with
  | nil =>
    simp only [maxRunLength_nil] at hle
    omega
  | cons a xs ih =>
    simp only [maxRunLength_cons] at hle
    rcases le_max_iff.mp hle with hhead | htail
    · refine ⟨a, ?_⟩
      rcases replicate_headRunLen_prefix a xs with ⟨t, ht⟩
      have hsplit : headRunLen a xs = L + (headRunLen a xs - L) := by omega
      rw [hsplit, List.replicate_add, List.append_assoc] at ht
      exact ⟨[], List.replicate (headRunLen a xs - L) a ++ t, by simpa using ht⟩
    · obtain ⟨c, ⟨u, w, huw⟩⟩ := ih htail
      exact ⟨c, a :: u, w,
        by simpa [List.cons_append, List.append_assoc] using congrArg (a :: ·) huw⟩

private lemma maxRunLength_le_length {α : Type*} [DecidableEq α] (x : List α) :
    maxRunLength x ≤ x.length := by
  induction x with
  | nil => simp
  | cons a xs ih =>
    simp only [maxRunLength_cons, List.length_cons, max_le_iff]
    refine ⟨?_, by omega⟩
    have hpre := (replicate_headRunLen_prefix a xs).length_le
    simpa using hpre

/-- Run-length limited constraint: a sequence $x$ satisfies the $R$-RLL constraint if its
longest contiguous run of identical symbols has length at most $R$. -/
def IsRll {α : Type*} [DecidableEq α] (R : ℝ) (x : List α) : Prop :=
  (maxRunLength x : ℝ) ≤ R

@[simp, grind =]
theorem isRll_iff {α : Type*} [DecidableEq α] (R : ℝ) (x : List α) :
    IsRll R x ↔ (maxRunLength x : ℝ) ≤ R :=
  Iff.rfl

noncomputable instance instDecidableIsRll {α : Type*} [DecidableEq α] (R : ℝ) (x : List α) :
    Decidable (IsRll R x) :=
  inferInstanceAs (Decidable ((maxRunLength x : ℝ) ≤ R))

theorem isRll_iff_forall_replicate {α : Type*} [DecidableEq α] {R : ℝ} (hR : 0 ≤ R)
    (x : List α) :
    IsRll R x ↔ ∀ (c : α) (k : ℕ), List.replicate k c <:+: x → (k : ℝ) ≤ R := by
  constructor
  · intro hx c k hk
    have hk_le : (k : ℝ) ≤ (maxRunLength x : ℝ) := by
      exact_mod_cast le_maxRunLength_of_replicate_infix hk
    exact hk_le.trans hx
  · intro h
    by_cases hm : maxRunLength x = 0
    · simpa [IsRll, hm] using hR
    · obtain ⟨c, hc⟩ := exists_replicate_infix_of_le_maxRunLength (Nat.pos_of_ne_zero hm) le_rfl
      exact h c (maxRunLength x) hc

/-- The set $S_n(R)$ of $R$-RLL sequences of length $n$ over $\mathbb{Z}_q$. -/
noncomputable def rllWords (q n : ℕ) (R : ℝ) : Finset (List (Fin q)) :=
  (wordsOfLength q n).filter (IsRll R)

theorem rllWords_def (q n : ℕ) (R : ℝ) :
    rllWords q n R = (wordsOfLength q n).filter (IsRll R) :=
  rfl

@[simp, grind =]
theorem mem_rllWords {q n : ℕ} {R : ℝ} {x : List (Fin q)} :
    x ∈ rllWords q n R ↔ x.length = n ∧ IsRll R x := by
  simp [rllWords]

/-- The set $S_n^{\mathrm{Irr}}(R)$ of irreducible sequences $x \in \mathrm{Irr}(n)$ whose
first array row $A_2(x)_1$ lies in $S_{n/2}(R)$. -/
noncomputable def irrRllWords (q n : ℕ) (R : ℝ) : Finset (List (Fin q)) :=
  (irrWords q n).filter fun x ↦ evenSubseq x ∈ rllWords q (n / 2) R

theorem irrRllWords_def (q n : ℕ) (R : ℝ) :
    irrRllWords q n R =
      (irrWords q n).filter fun x ↦ evenSubseq x ∈ rllWords q (n / 2) R :=
  rfl

@[simp, grind =]
theorem mem_irrRllWords {q n : ℕ} {R : ℝ} {x : List (Fin q)} :
    x ∈ irrRllWords q n R ↔
      x.length = n ∧ IsIrreducible x ∧
        (evenSubseq x).length = n / 2 ∧ IsRll R (evenSubseq x) := by
  simp [irrRllWords, and_assoc]

/-! ### Counting bound for $S_n^{\mathrm{Irr}}(3\log_q n + 2)$ -/

private lemma isIrreducible_drop {q : ℕ} {x : List (Fin q)} (hx : IsIrreducible x) (k : ℕ) :
    IsIrreducible (x.drop k) := by
  rw [isIrreducible_iff_forall_adj] at hx ⊢
  intro i hi
  have hlen : k + i + 1 < x.length := by simp only [List.length_drop] at hi; omega
  simpa [List.getElem_drop, Nat.add_assoc] using hx (k + i) hlen

private lemma isIrreducible_take {q : ℕ} {x : List (Fin q)} (hx : IsIrreducible x) (k : ℕ) :
    IsIrreducible (x.take k) := by
  rw [isIrreducible_iff_forall_adj] at hx ⊢
  intro i hi
  have hlen : i + 1 < x.length := by simp only [List.length_take] at hi; omega
  simpa [List.getElem_take] using hx i hlen

private lemma isIrreducible_cons_of_append_getLast {q : ℕ} (z : List (Fin q)) (c : Fin q)
    (s : List (Fin q)) (hz : z.getLast? = some c) (hirr : IsIrreducible (z ++ s)) :
    IsIrreducible (c :: s) := by
  induction z with
  | nil => simp at hz
  | cons a zs ih =>
    cases zs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hz
      subst hz; simpa using hirr
    | cons b zs' =>
      simp only [List.cons_append, isIrreducible_cons_cons] at hirr
      exact ih (by simpa using hz) hirr.2

private lemma oddSubseq_not_isSameOrCompl_of_evenSubseq_const {q : ℕ} (c : Fin q) :
    ∀ (z : List (Fin q)), IsIrreducible z → (∀ a ∈ evenSubseq z, a = c) →
      ∀ b ∈ oddSubseq z, ¬ IsSameOrCompl c b
  | [], _, _, _, hb' | [_], _, _, _, hb' => by simp at hb'
  | a :: b :: zs, hirr, heven, b', hb' => by
    rw [isIrreducible_cons_cons] at hirr
    have ha : a = c := heven a (by simp)
    have heven' : ∀ x ∈ evenSubseq zs, x = c := fun x hx ↦ heven x (by simp [hx])
    have hirr_zs : IsIrreducible zs := by
      cases zs with
      | nil => exact isIrreducible_nil q
      | cons _ _ => rw [isIrreducible_cons_cons] at hirr; exact hirr.2.2
    simp only [oddSubseq_cons_cons, List.mem_cons] at hb'
    rcases hb' with rfl | hb'
    · simpa [ha] using hirr.1
    · exact oddSubseq_not_isSameOrCompl_of_evenSubseq_const c zs hirr_zs heven' b' hb'

private lemma head?_evenSubseq {α : Type*} : ∀ (x : List α), (evenSubseq x).head? = x.head?
  | [] | [_] | _ :: _ :: _ => rfl

private def nonComplWords (q : ℕ) (c : Fin q) (k : ℕ) : Finset (List (Fin q)) :=
  (wordsOfLength q k).filter fun m ↦ ∀ b ∈ m, ¬ IsSameOrCompl c b

private lemma mem_nonComplWords {q : ℕ} {c : Fin q} {k : ℕ} {m : List (Fin q)} :
    m ∈ nonComplWords q c k ↔ m.length = k ∧ ∀ b ∈ m, ¬ IsSameOrCompl c b := by
  simp [nonComplWords]

private lemma card_nonComplWords {q : ℕ} (hq : Even q) (c : Fin q) (k : ℕ) :
    (nonComplWords q c k).card = (q - 2) ^ k := by
  induction k with
  | zero =>
    have h0 : nonComplWords q c 0 = {[]} := by
      ext m; simp only [mem_nonComplWords, List.length_eq_zero_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, by rintro rfl; simp⟩
    simp [h0]
  | succ k ih =>
    let choices := (Finset.univ : Finset (Fin q)).filter fun b ↦ ¬ IsSameOrCompl c b
    have hmap : nonComplWords q c (k + 1) =
        (choices ×ˢ nonComplWords q c k).image fun p ↦ p.1 :: p.2 := by
      ext m
      simp only [mem_nonComplWords, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, choices]
      constructor
      · rintro ⟨hlen, hall⟩
        cases m with
        | nil => simp at hlen
        | cons b ms =>
          exact ⟨(b, ms), ⟨hall b List.mem_cons_self, by simpa using hlen,
            fun x hx ↦ hall x (List.mem_cons_of_mem b hx)⟩, rfl⟩
      · rintro ⟨⟨b, ms⟩, ⟨hb, hlen, hms⟩, rfl⟩
        refine ⟨by simp [hlen], fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx; exacts [hb, hms x hx]
    rw [hmap, Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
      simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2),
      Finset.card_product, card_filter_not_isSameOrCompl hq c, ih, pow_succ']

private def irrFromHead (q : ℕ) (c : Fin q) (r : ℕ) : Finset (List (Fin q)) :=
  (wordsOfLength q r).filter fun s ↦ IsIrreducible (c :: s)

private lemma mem_irrFromHead {q : ℕ} {c : Fin q} {r : ℕ} {s : List (Fin q)} :
    s ∈ irrFromHead q c r ↔ s.length = r ∧ IsIrreducible (c :: s) := by simp [irrFromHead]

private lemma card_irrFromHead {q : ℕ} (hq : Even q) (r : ℕ) (c : Fin q) :
    (irrFromHead q c r).card = (q - 2) ^ r := by
  induction r generalizing c with
  | zero =>
    have h0 : irrFromHead q c 0 = {[]} := by
      ext s; simp only [mem_irrFromHead, List.length_eq_zero_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, by rintro rfl; exact ⟨rfl, isIrreducible_singleton c⟩⟩
    simp [h0]
  | succ r ih =>
    let choices := (Finset.univ : Finset (Fin q)).filter fun b ↦ ¬ IsSameOrCompl c b
    let fiber (b : Fin q) := (irrFromHead q b r).image (b :: ·)
    have hbi : irrFromHead q c (r + 1) = choices.biUnion fiber := by
      ext s
      simp only [mem_irrFromHead, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image, choices, fiber]
      constructor
      · rintro ⟨hlen, hirr⟩
        cases s with
        | nil => simp at hlen
        | cons b ss =>
          rw [isIrreducible_cons_cons] at hirr
          exact ⟨b, hirr.1, ss, ⟨by simpa using hlen, hirr.2⟩, rfl⟩
      · rintro ⟨b, hcb, ss, ⟨hlen, hirr⟩, rfl⟩
        exact ⟨by simp [hlen], (isIrreducible_cons_cons c b ss).mpr ⟨hcb, hirr⟩⟩
    have hdisj : Set.PairwiseDisjoint (choices : Set (Fin q)) fiber := by
      intro b₁ _ b₂ _ hne
      change Disjoint (fiber b₁) (fiber b₂)
      rw [Finset.disjoint_left]
      rintro s hs₁ hs₂
      simp only [fiber, Finset.mem_image] at hs₁ hs₂
      rcases hs₁ with ⟨_, _, rfl⟩; rcases hs₂ with ⟨_, _, hEq⟩
      simp only [List.cons.injEq] at hEq; exact hne hEq.1.symm
    rw [hbi, Finset.card_biUnion hdisj]
    have hfiber : ∀ b ∈ choices, (fiber b).card = (q - 2) ^ r := fun b _ ↦ by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h), ih b]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
      card_filter_not_isSameOrCompl hq c, pow_succ']

private lemma drop_take_getElem_of_head? {α : Type*} {x : List α} {k m : ℕ}
    (hk : k < x.length) (hm : 1 ≤ m) {c : α}
    (hhead : ((x.drop k).take m).head? = some c) : x[k]'hk = c := by
  cases hd : x.drop k with
  | nil =>
    have hlen := congrArg List.length hd
    simp only [List.length_drop, List.length_nil] at hlen; omega
  | cons a xs =>
    cases m with
    | zero => omega
    | succ m' =>
      have ha : a = x[k]'hk := by
        have hh := congrArg List.head? hd
        rw [List.head?_drop, List.getElem?_eq_getElem hk] at hh
        exact Option.some.inj (by simpa using hh.symm)
      rw [hd, List.take_succ_cons, List.head?_cons, ha] at hhead
      exact Option.some.inj hhead

private lemma eq_take_append_drop_take_drop {α : Type*} (x : List α) (a b : ℕ) :
    x = x.take a ++ (x.drop a).take b ++ x.drop (a + b) := by
  have h1 := List.take_append_drop a x
  have h2 := List.take_append_drop b (x.drop a)
  have h3 : (x.drop a).drop b = x.drop (a + b) := List.drop_drop
  calc x = x.take a ++ x.drop a := h1.symm
    _ = x.take a ++ ((x.drop a).take b ++ x.drop (a + b)) := by rw [← h3, h2]
    _ = x.take a ++ (x.drop a).take b ++ x.drop (a + b) := (List.append_assoc _ _ _).symm

private def badAt (q n L i : ℕ) : Finset (List (Fin q)) :=
  (irrWords q n).filter fun x ↦
    ∃ c : Fin q, ((evenSubseq x).drop i).take L = List.replicate L c

private lemma card_badAt_le {q n L i : ℕ} (hq : Even q) (hn : Even n) (hL : 2 ≤ L)
    (hi : i + L ≤ n / 2) :
    (badAt q n L i).card ≤ q * (q - 2) ^ (n - L) := by
  let target :=
    (irrWords q (2 * i + 1)).sigma fun p ↦
      match p.getLast? with
      | none => (∅ : Finset (List (Fin q) × List (Fin q)))
      | some c => nonComplWords q c (L - 1) ×ˢ irrFromHead q c (n - (2 * i + 2 * L - 1))
  let f : List (Fin q) → (p : List (Fin q)) × (List (Fin q) × List (Fin q)) :=
    fun x ↦ ⟨x.take (2 * i + 1),
      (oddSubseq ((x.drop (2 * i)).take (2 * L - 1)), x.drop (2 * i + 2 * L - 1))⟩
  have h2n : 2 * i + (2 * L - 1) ≤ n := by
    rcases hn with ⟨k, rfl⟩
    omega
  have hmem : ∀ x ∈ badAt q n L i, f x ∈ target := by
    intro x hx
    simp only [badAt, Finset.mem_filter, mem_irrWords] at hx
    rcases hx with ⟨⟨hx_len, hx_irr⟩, ⟨c, hc⟩⟩
    have hp_mem : x.take (2 * i + 1) ∈ irrWords q (2 * i + 1) :=
      mem_irrWords.mpr ⟨by simp [hx_len]; omega, isIrreducible_take hx_irr (2 * i + 1)⟩
    let z := (x.drop (2 * i)).take (2 * L - 1)
    have hz_len : z.length = 2 * L - 1 := by rw [List.length_take, List.length_drop, hx_len]; omega
    have hz_irr : IsIrreducible z := isIrreducible_take (isIrreducible_drop hx_irr (2 * i)) _
    have hz_even : evenSubseq z = List.replicate L c := by
      rw [show z = (x.drop (2 * i)).take (2 * L - 1) from rfl,
        evenSubseq_take_two_mul_sub_one _ (by omega), ← evenSubseq_drop, hc]
    have hz_head : z.head? = some c := by
      rw [← head?_evenSubseq z, hz_even]
      cases L with | zero => omega | succ _ => simp [List.replicate_succ]
    have hx_2i : x[2 * i]'(by omega) = c := drop_take_getElem_of_head? (by omega) (by omega) hz_head
    have hp_last : (x.take (2 * i + 1)).getLast? = some c := by
      have hne : x.take (2 * i + 1) ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_take, hx_len, List.length_nil] at hlen
        omega
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, List.getElem_take]
      have hmin : (x.take (2 * i + 1)).length - 1 = 2 * i := by
        rw [List.length_take, hx_len]; omega
      simp only [hmin, hx_2i]
    have hm_mem : oddSubseq z ∈ nonComplWords q c (L - 1) := by
      rw [mem_nonComplWords]
      exact ⟨by simp [hz_len]; omega, oddSubseq_not_isSameOrCompl_of_evenSubseq_const c z hz_irr
        (fun a ha ↦ by rw [hz_even] at ha; exact List.eq_of_mem_replicate ha)⟩
    have hz_last : z.getLast? = some c := by
      have hdrop_ev : (evenSubseq z).drop (L - 1) = [c] := by
        rw [hz_even, show L = (L - 1) + 1 by omega, List.replicate_add]; simp
      have hdrop_z : z.drop (2 * (L - 1)) = [c] := by
        have hlen_drop : (z.drop (2 * (L - 1))).length = 1 := by simp [hz_len]; omega
        have hev_drop : evenSubseq (z.drop (2 * (L - 1))) = [c] := by
          rw [← evenSubseq_drop, hdrop_ev]
        cases hdz : z.drop (2 * (L - 1)) with
        | nil => simp [hdz] at hlen_drop
        | cons a ws =>
          cases ws with
          | nil => rw [hdz] at hev_drop; simpa using hev_drop
          | cons _ _ => simp [hdz] at hlen_drop
      have hne : z ≠ [] := by intro hnil; rw [hnil] at hz_len; simp at hz_len; omega
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      have hget : z[2 * (L - 1)]'(by omega) = c := by
        have h0 := congrArg List.head? hdrop_z
        rw [List.head?_drop, List.getElem?_eq_getElem (by omega)] at h0
        exact Option.some.inj (by simpa using h0)
      simpa [show z.length - 1 = 2 * (L - 1) by omega] using hget
    have hs_mem : x.drop (2 * i + 2 * L - 1) ∈ irrFromHead q c (n - (2 * i + 2 * L - 1)) := by
      rw [mem_irrFromHead]
      refine ⟨by simp [hx_len], ?_⟩
      have hsplit : x.drop (2 * i) = z ++ x.drop (2 * i + 2 * L - 1) := by
        have hdrop_eq : (x.drop (2 * i)).drop (2 * L - 1) = x.drop (2 * i + 2 * L - 1) := by
          rw [List.drop_drop]; congr 1; omega
        conv_lhs => rw [← List.take_append_drop (2 * L - 1) (x.drop (2 * i)), hdrop_eq]
      have hirr_drop : IsIrreducible (z ++ x.drop (2 * i + 2 * L - 1)) := by
        rw [← hsplit]; exact isIrreducible_drop hx_irr (2 * i)
      exact isIrreducible_cons_of_append_getLast z c _ hz_last hirr_drop
    rw [Finset.mem_sigma]
    refine ⟨hp_mem, ?_⟩
    rw [hp_last]
    exact Finset.mem_product.mpr ⟨hm_mem, hs_mem⟩
  have hinj : Set.InjOn f (badAt q n L i : Set (List (Fin q))) := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    simp only [Finset.mem_coe, badAt, Finset.mem_filter, mem_irrWords] at hx₁ hx₂
    rcases hx₁ with ⟨⟨hx₁_len, _⟩, ⟨c₁, hc₁⟩⟩
    rcases hx₂ with ⟨⟨hx₂_len, _⟩, ⟨c₂, hc₂⟩⟩
    have hp_eq : x₁.take (2 * i + 1) = x₂.take (2 * i + 1) := by
      simpa [f] using congrArg Sigma.fst hfeq
    have hsnd :
        (oddSubseq ((x₁.drop (2 * i)).take (2 * L - 1)), x₁.drop (2 * i + 2 * L - 1)) =
          (oddSubseq ((x₂.drop (2 * i)).take (2 * L - 1)), x₂.drop (2 * i + 2 * L - 1)) :=
      eq_of_heq (by simpa [f, hp_eq] using congrArg (fun p ↦ p.2) hfeq)
    have hc_eq : c₁ = c₂ := by
      have hz₁_ev : evenSubseq ((x₁.drop (2 * i)).take (2 * L - 1)) = List.replicate L c₁ := by
        rw [evenSubseq_take_two_mul_sub_one _ (by omega), ← evenSubseq_drop, hc₁]
      have hz₂_ev : evenSubseq ((x₂.drop (2 * i)).take (2 * L - 1)) = List.replicate L c₂ := by
        rw [evenSubseq_take_two_mul_sub_one _ (by omega), ← evenSubseq_drop, hc₂]
      have hhead₁ : ((x₁.drop (2 * i)).take (2 * L - 1)).head? = some c₁ := by
        rw [← head?_evenSubseq, hz₁_ev]
        cases L with | zero => omega | succ _ => simp [List.replicate_succ]
      have hhead₂ : ((x₂.drop (2 * i)).take (2 * L - 1)).head? = some c₂ := by
        rw [← head?_evenSubseq, hz₂_ev]
        cases L with | zero => omega | succ _ => simp [List.replicate_succ]
      have h2i₁ : x₁[2 * i]'(by omega) = c₁ :=
        drop_take_getElem_of_head? (by omega) (by omega) hhead₁
      have h2i₂ : x₂[2 * i]'(by omega) = c₂ :=
        drop_take_getElem_of_head? (by omega) (by omega) hhead₂
      have htake_get := congrArg (fun l ↦ l[2 * i]?) hp_eq
      simp only [List.getElem?_take, show 2 * i < 2 * i + 1 by omega, ↓reduceIte,
        List.getElem?_eq_getElem (by omega : 2 * i < x₁.length),
        List.getElem?_eq_getElem (by omega : 2 * i < x₂.length)] at htake_get
      rw [h2i₁, h2i₂] at htake_get
      exact Option.some.inj htake_get
    have hz_eq : (x₁.drop (2 * i)).take (2 * L - 1) = (x₂.drop (2 * i)).take (2 * L - 1) := by
      apply eq_of_evenSubseq_eq_of_oddSubseq_eq
      · rw [evenSubseq_take_two_mul_sub_one _ (by omega), ← evenSubseq_drop, hc₁,
          evenSubseq_take_two_mul_sub_one _ (by omega), ← evenSubseq_drop, hc₂, hc_eq]
      · exact (Prod.ext_iff.mp hsnd).1
    have hpre_eq : x₁.take (2 * i) = x₂.take (2 * i) := by
      have htake := congrArg (List.take (2 * i)) hp_eq
      simpa [List.take_take, Nat.min_eq_left (by omega : 2 * i ≤ 2 * i + 1)] using htake
    have hsuf_eq : x₁.drop (2 * i + 2 * L - 1) = x₂.drop (2 * i + 2 * L - 1) :=
      (Prod.ext_iff.mp hsnd).2
    have hadd : 2 * i + (2 * L - 1) = 2 * i + 2 * L - 1 := by omega
    have hrecon₁ := eq_take_append_drop_take_drop x₁ (2 * i) (2 * L - 1)
    have hrecon₂ := eq_take_append_drop_take_drop x₂ (2 * i) (2 * L - 1)
    rw [hadd] at hrecon₁ hrecon₂
    rw [hrecon₁, hrecon₂, hpre_eq, hz_eq, hsuf_eq]
  have hcard_le : (badAt q n L i).card ≤ target.card :=
    Finset.card_le_card_of_injOn f (fun x hx ↦ hmem x hx) hinj
  have htarget_card :
      target.card =
        (irrWords q (2 * i + 1)).card *
          ((q - 2) ^ (L - 1) * (q - 2) ^ (n - (2 * i + 2 * L - 1))) := by
    rw [Finset.card_sigma]
    have hterm :
        ∀ p ∈ irrWords q (2 * i + 1),
          (match p.getLast? with
          | none => (∅ : Finset (List (Fin q) × List (Fin q)))
          | some c =>
            nonComplWords q c (L - 1) ×ˢ irrFromHead q c (n - (2 * i + 2 * L - 1))).card =
          (q - 2) ^ (L - 1) * (q - 2) ^ (n - (2 * i + 2 * L - 1)) := by
      intro p hp
      rw [mem_irrWords] at hp
      have hne : p ≠ [] := by intro hnil; rw [hnil] at hp; simp at hp
      rw [List.getLast?_eq_some_getLast hne]
      simp [Finset.card_product, card_nonComplWords hq, card_irrFromHead hq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [htarget_card, card_irrWords hq (by omega)] at hcard_le
  have hexp : (2 * i + 1 - 1) + ((L - 1) + (n - (2 * i + 2 * L - 1))) = n - L := by omega
  have hpow :
      q * (q - 2) ^ (2 * i + 1 - 1) *
          ((q - 2) ^ (L - 1) * (q - 2) ^ (n - (2 * i + 2 * L - 1))) =
        q * (q - 2) ^ (n - L) := by
    rw [mul_assoc q, ← pow_add, ← pow_add, hexp]
  rwa [hpow] at hcard_le

/-- Lower bound on the cardinality of $S_n^{\mathrm{Irr}}(3\log_q n + 2)$: for even $q \ge 4$
and even $n \ge 2$,
$$|S_n^{\mathrm{Irr}}(3\log_q n + 2)| \ge q(q-2)^{n-1}\left(1 - \frac{1}{2(q-2)\sqrt{n}}\right).$$
-/
theorem card_irrRllWords_ge {q n : ℕ} (hq : Even q) (hq4 : 4 ≤ q)
    (hn : Even n) (hn2 : 2 ≤ n) :
    ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1)) *
        (1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt n)) ≤
      ((irrRllWords q n (3 * Real.logb q n + 2)).card : ℝ) := by
  let R : ℝ := 3 * Real.logb q n + 2
  let L : ℕ := Nat.floor R + 1
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_nonneg : 0 ≤ Real.logb q n := Real.logb_nonneg hq_gt_one hn_ge_one
  have hR_ge_two : 2 ≤ R := by
    dsimp [R]
    linarith
  have hL_ge_three : 3 ≤ L := by
    have hfl : 2 ≤ Nat.floor R := Nat.le_floor hR_ge_two
    omega
  have hq2_real : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    linarith
  have hq2_ge_one : (1 : ℝ) ≤ (q : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    linarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have herr_nonneg : 0 ≤ 1 / (2 * ((q : ℝ) - 2) * Real.sqrt n) := by positivity
  by_cases hLn : n / 2 < L
  · have heq : irrRllWords q n R = irrWords q n := by
      ext x
      simp only [mem_irrRllWords, mem_irrWords]
      constructor
      · rintro ⟨hx_len, hx_irr, _⟩
        exact ⟨hx_len, hx_irr⟩
      · rintro ⟨hx_len, hx_irr⟩
        have hev_len : (evenSubseq x).length = n / 2 := by
          rcases hn with ⟨k, rfl⟩
          simp [hx_len]
          omega
        refine ⟨hx_len, hx_irr, hev_len, ?_⟩
        rw [isRll_iff]
        have hmax_le : maxRunLength (evenSubseq x) ≤ Nat.floor R := by
          have := maxRunLength_le_length (evenSubseq x)
          omega
        have hfl_le : (Nat.floor R : ℝ) ≤ R := Nat.floor_le (by linarith)
        exact le_trans (by exact_mod_cast hmax_le) hfl_le
    rw [heq, card_irrWords hq (by omega), Nat.cast_mul, Nat.cast_pow, hq2_real]
    have hbase_nonneg : 0 ≤ (q : ℝ) * ((q : ℝ) - 2) ^ (n - 1) := by positivity
    nlinarith
  · have hLn_le : L ≤ n / 2 := by omega
    have hdiff_sub :
        irrWords q n \ irrRllWords q n R ⊆
          (Finset.Iio (n / 2 - L + 1)).biUnion (badAt q n L) := by
      intro x hx
      rw [Finset.mem_sdiff, mem_irrWords, mem_irrRllWords] at hx
      rcases hx with ⟨⟨hx_len, hx_irr⟩, hnot⟩
      have hev_len : (evenSubseq x).length = n / 2 := by
        rcases hn with ⟨k, rfl⟩
        simp [hx_len]
        omega
      have hnot_rll : ¬ IsRll R (evenSubseq x) := fun hrll ↦
        hnot ⟨hx_len, hx_irr, hev_len, hrll⟩
      rw [isRll_iff, not_le] at hnot_rll
      have hL_le_max : L ≤ maxRunLength (evenSubseq x) := by
        have hfl_lt : Nat.floor R < maxRunLength (evenSubseq x) :=
          (Nat.floor_lt (by linarith)).mpr hnot_rll
        omega
      obtain ⟨c, u, w, huw⟩ := exists_replicate_infix_of_le_maxRunLength (by omega) hL_le_max
      have hi_lt : u.length < n / 2 - L + 1 := by
        have hlen := congrArg List.length huw.symm
        simp only [List.length_append, List.length_replicate, hev_len] at hlen
        omega
      rw [Finset.mem_biUnion]
      refine ⟨u.length, Finset.mem_Iio.mpr hi_lt, ?_⟩
      simp only [badAt, Finset.mem_filter, mem_irrWords]
      refine ⟨⟨hx_len, hx_irr⟩, c, ?_⟩
      rw [← huw, List.append_assoc, List.drop_left, List.take_left' (by simp)]
    have hbad_card :
        (irrWords q n \ irrRllWords q n R).card ≤ (n / 2) * (q * (q - 2) ^ (n - L)) := by
      have h1 : (irrWords q n \ irrRllWords q n R).card ≤
          ((Finset.Iio (n / 2 - L + 1)).biUnion (badAt q n L)).card :=
        Finset.card_le_card hdiff_sub
      have h2 : ((Finset.Iio (n / 2 - L + 1)).biUnion (badAt q n L)).card ≤
          ∑ i ∈ Finset.Iio (n / 2 - L + 1), (badAt q n L i).card :=
        Finset.card_biUnion_le
      have h3 : ∑ i ∈ Finset.Iio (n / 2 - L + 1), (badAt q n L i).card ≤
          ∑ _i ∈ Finset.Iio (n / 2 - L + 1), q * (q - 2) ^ (n - L) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_Iio] at hi
        exact card_badAt_le hq hn (by omega) (by omega)
      rw [Finset.sum_const, Nat.card_Iio, smul_eq_mul] at h3
      have h4 : (n / 2 - L + 1) * (q * (q - 2) ^ (n - L)) ≤
          (n / 2) * (q * (q - 2) ^ (n - L)) :=
        Nat.mul_le_mul_right _ (by omega)
      exact h1.trans (h2.trans (h3.trans h4))
    have hcard_real :
        ((irrWords q n).card : ℝ) - ((n / 2 : ℕ) : ℝ) * ((q : ℝ) * ((q : ℝ) - 2) ^ (n - L)) ≤
          ((irrRllWords q n R).card : ℝ) := by
      have hbad_real :
          ((irrWords q n \ irrRllWords q n R).card : ℝ) ≤
            ((n / 2 : ℕ) : ℝ) * ((q : ℝ) * ((q : ℝ) - 2) ^ (n - L)) := by
        have hcast : ((n / 2 * (q * (q - 2) ^ (n - L)) : ℕ) : ℝ) =
            ((n / 2 : ℕ) : ℝ) * ((q : ℝ) * ((q : ℝ) - 2) ^ (n - L)) := by
          push_cast [hq2_real]; ring
        rw [← hcast]; exact_mod_cast hbad_card
      have hcard_eq : (irrRllWords q n R).card + (irrWords q n \ irrRllWords q n R).card =
          (irrWords q n).card := by
        rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have heq_real : ((irrRllWords q n R).card : ℝ) +
          ((irrWords q n \ irrRllWords q n R).card : ℝ) = ((irrWords q n).card : ℝ) := by
        exact_mod_cast hcard_eq
      linarith
    have hirr_real : ((irrWords q n).card : ℝ) = (q : ℝ) * ((q : ℝ) - 2) ^ (n - 1) := by
      rw [card_irrWords hq (by omega)]; push_cast [hq2_real]; rfl
    have hpow_split :
        ((q : ℝ) - 2) ^ (n - 1) = ((q : ℝ) - 2) ^ (n - L) * ((q : ℝ) - 2) ^ (L - 1) := by
      rw [← pow_add]; congr 1; omega
    have hquad : (q : ℝ) ≤ ((q : ℝ) - 2) ^ 2 := by
      have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
      nlinarith
    have hlog_cmp : Real.log (q : ℝ) ≤ 2 * Real.log ((q : ℝ) - 2) := by
      have h1 := Real.log_le_log (by positivity) hquad
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt_one
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge_one
    have hexp_cmp :
        (3 / 2 : ℝ) * Real.log (n : ℝ) ≤ (3 * Real.logb q n) * Real.log ((q : ℝ) - 2) := by
      rw [Real.logb, show (3 * (Real.log (n : ℝ) / Real.log (q : ℝ))) * Real.log ((q : ℝ) - 2) =
        (3 * Real.log (n : ℝ)) * (Real.log ((q : ℝ) - 2) / Real.log (q : ℝ)) by ring]
      have hdiv : (1 / 2 : ℝ) ≤ Real.log ((q : ℝ) - 2) / Real.log (q : ℝ) := by
        rw [le_div_iff₀ hlogq_pos]; linarith
      nlinarith
    have hrpow_cmp : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ ((q : ℝ) - 2) ^ (3 * Real.logb q n) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hq2_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hrpow_L : ((q : ℝ) - 2) ^ (3 * Real.logb q n + 1) ≤ ((q : ℝ) - 2) ^ (L - 1) := by
      have hL1_gt : 3 * Real.logb q n + 1 < ((L - 1 : ℕ) : ℝ) := by
        have hlt : R < (L : ℝ) := by dsimp [L]; push_cast; exact Nat.lt_floor_add_one R
        have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        dsimp [R] at hlt; linarith
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq2_ge_one hL1_gt.le
    have hnsqrt : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hdenom_le : ((q : ℝ) - 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ ((q : ℝ) - 2) ^ (L - 1) := by
      calc ((q : ℝ) - 2) * ((n : ℝ) * Real.sqrt (n : ℝ))
          = ((q : ℝ) - 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [hnsqrt]
        _ ≤ ((q : ℝ) - 2) * ((q : ℝ) - 2) ^ (3 * Real.logb q n) :=
            mul_le_mul_of_nonneg_left hrpow_cmp hq2_pos.le
        _ = ((q : ℝ) - 2) ^ (3 * Real.logb q n + 1) := by
            rw [Real.rpow_add hq2_pos, Real.rpow_one, mul_comm]
        _ ≤ ((q : ℝ) - 2) ^ (L - 1) := hrpow_L
    have hn_half_real : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
      rcases hn with ⟨k, rfl⟩; simp only [show (k + k) / 2 = k by omega, Nat.cast_add]; ring
    have hpowL_pos : 0 < ((q : ℝ) - 2) ^ (L - 1) := pow_pos hq2_pos _
    have hfrac_le :
        ((n / 2 : ℕ) : ℝ) / ((q : ℝ) - 2) ^ (L - 1) ≤
          1 / (2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ)) := by
      rw [hn_half_real, div_le_div_iff₀ hpowL_pos (by positivity)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      calc ((n : ℝ) / 2) * (2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ))
          = ((q : ℝ) - 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ ≤ 1 * ((q : ℝ) - 2) ^ (L - 1) := by linarith [hdenom_le]
    have hmain_factor :
        ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1)) *
            (1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ))) ≤
          ((irrWords q n).card : ℝ) -
            ((n / 2 : ℕ) : ℝ) * ((q : ℝ) * ((q : ℝ) - 2) ^ (n - L)) := by
      rw [hirr_real]
      have hrew : ((n / 2 : ℕ) : ℝ) * ((q : ℝ) * ((q : ℝ) - 2) ^ (n - L)) =
          ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1)) *
            (((n / 2 : ℕ) : ℝ) / ((q : ℝ) - 2) ^ (L - 1)) := by
        rw [hpow_split]; field_simp [hpowL_pos.ne']
      rw [hrew, show (q : ℝ) * ((q : ℝ) - 2) ^ (n - 1) -
            (q : ℝ) * ((q : ℝ) - 2) ^ (n - 1) *
              (((n / 2 : ℕ) : ℝ) / ((q : ℝ) - 2) ^ (L - 1)) =
          (q : ℝ) * ((q : ℝ) - 2) ^ (n - 1) *
            (1 - ((n / 2 : ℕ) : ℝ) / ((q : ℝ) - 2) ^ (L - 1)) by ring]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hfrac_le 1) (by positivity)
    exact hmain_factor.trans hcard_real

/-! ### Construction 4 ($C_{B(h,w,e,f,g)}(n)$), Lemma 4, Corollary 5, and Remark 6 -/

private lemma replicate_of_append_singleton_eq_cons {α : Type*} :
    ∀ {m : List α} {d₁ d₂ : α},
      m ++ [d₂] = d₁ :: m → m = List.replicate m.length d₁ ∧ d₂ = d₁
  | [], _, _, h => by simp only [List.nil_append, List.cons.injEq, and_true] at h; exact ⟨rfl, h⟩
  | a :: ms, d₁, d₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    obtain ⟨hm, hd⟩ := replicate_of_append_singleton_eq_cons htail
    refine ⟨?_, hd⟩
    conv_lhs => rw [hm]
    simp [List.replicate_succ]

private lemma pointInsertion_eq_split {α : Type*} {p₁ s₁ p₂ s₂ : List α} {d₁ d₂ : α}
    (hy : p₁ ++ [d₁] ++ s₁ = p₂ ++ [d₂] ++ s₂) (hlt : p₁.length < p₂.length) :
    p₂ = p₁ ++ [d₁] ++ p₂.drop (p₁.length + 1) ∧
      s₁ = p₂.drop (p₁.length + 1) ++ [d₂] ++ s₂ := by
  have hp₂ : p₂ = p₁ ++ [d₁] ++ p₂.drop (p₁.length + 1) := by
    have htake := congrArg (List.take p₂.length) hy
    have htake_rhs : List.take p₂.length (p₂ ++ [d₂] ++ s₂) = p₂ := by
      rw [List.append_assoc, List.take_left]
    have htake_lhs :
        List.take p₂.length (p₁ ++ [d₁] ++ s₁) =
          p₁ ++ [d₁] ++ List.take (p₂.length - (p₁.length + 1)) s₁ := by
      rw [List.append_assoc, List.take_append, List.take_of_length_le hlt.le,
        show p₂.length - p₁.length = (p₂.length - (p₁.length + 1)) + 1 by omega,
        List.singleton_append, List.take_succ_cons]
      simp [List.append_assoc]
    rw [htake_lhs, htake_rhs] at htake
    have hdrop := congrArg (List.drop (p₁.length + 1)) htake
    have hdl :
        List.drop (p₁.length + 1)
            (p₁ ++ [d₁] ++ List.take (p₂.length - (p₁.length + 1)) s₁) =
          List.take (p₂.length - (p₁.length + 1)) s₁ := by
      rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega),
        show p₁.length + 1 - p₁.length = 1 by omega, List.nil_append, List.singleton_append,
        List.drop_succ_cons, List.drop_zero]
    rw [hdl] at hdrop
    rw [hdrop] at htake
    exact htake.symm
  have hs₁ : s₁ = p₂.drop (p₁.length + 1) ++ [d₂] ++ s₂ := by
    have h2 : p₁ ++ [d₁] ++ s₁ = p₁ ++ [d₁] ++ (p₂.drop (p₁.length + 1) ++ [d₂] ++ s₂) := by
      calc p₁ ++ [d₁] ++ s₁ = p₂ ++ [d₂] ++ s₂ := hy
        _ = (p₁ ++ [d₁] ++ p₂.drop (p₁.length + 1)) ++ [d₂] ++ s₂ := by rw [← hp₂]
        _ = p₁ ++ [d₁] ++ (p₂.drop (p₁.length + 1) ++ [d₂] ++ s₂) := by simp
    exact List.append_cancel_left h2
  exact ⟨hp₂, hs₁⟩

private lemma length_diff_le_maxRunLength_of_pointInsertion_eq {q : ℕ}
    {p₁ s₁ p₂ s₂ : List (Fin q)} {d₁ d₂ : Fin q}
    (hy : p₁ ++ [d₁] ++ s₁ = p₂ ++ [d₂] ++ s₂) (hr : p₁ ++ s₁ = p₂ ++ s₂) :
    p₁.length ≤ p₂.length + maxRunLength (p₁ ++ s₁) ∧
      p₂.length ≤ p₁.length + maxRunLength (p₁ ++ s₁) := by
  have aux_lt :
      ∀ {a₁ b₁ a₂ b₂ : List (Fin q)} {e₁ e₂ : Fin q},
        a₁ ++ [e₁] ++ b₁ = a₂ ++ [e₂] ++ b₂ → a₁ ++ b₁ = a₂ ++ b₂ →
        a₁.length < a₂.length → a₂.length - a₁.length ≤ maxRunLength (a₁ ++ b₁) := by
    intro a₁ b₁ a₂ b₂ e₁ e₂ hy' hr' hlt
    obtain ⟨ha₂, hb₁⟩ := pointInsertion_eq_split hy' hlt
    let m := a₂.drop (a₁.length + 1)
    have hmid_eq : m ++ [e₂] = e₁ :: m := by
      have hr2 : a₁ ++ ((m ++ [e₂]) ++ b₂) = a₁ ++ (([e₁] ++ m) ++ b₂) := by
        calc a₁ ++ ((m ++ [e₂]) ++ b₂) = a₁ ++ b₁ := by dsimp [m]; rw [hb₁]
          _ = a₂ ++ b₂ := hr'
          _ = a₁ ++ (([e₁] ++ m) ++ b₂) := by
              conv_lhs => rw [ha₂]
              simp [m, List.append_assoc]
      exact List.append_cancel_right (List.append_cancel_left hr2)
    obtain ⟨hm_rep, _⟩ := replicate_of_append_singleton_eq_cons hmid_eq
    have hinf : List.replicate (m.length + 1) e₁ <:+: a₁ ++ b₁ := by
      refine ⟨a₁, b₂, ?_⟩
      have hrep : [e₁] ++ m = List.replicate (m.length + 1) e₁ := by
        rw [List.singleton_append, List.replicate_succ, ← hm_rep]
      rw [hr', ha₂, List.append_assoc a₁ [e₁] m, hrep, List.append_assoc]
    have hle := le_maxRunLength_of_replicate_infix hinf
    have hmlen : m.length + 1 = a₂.length - a₁.length := by simp only [m, List.length_drop]; omega
    omega
  rcases lt_trichotomy p₁.length p₂.length with hlt | heq | hgt
  · have h := aux_lt hy hr hlt; omega
  · omega
  · have h := aux_lt hy.symm hr.symm hgt; rw [← hr] at h; omega

private lemma floor_three_logb_add_three (q n : ℕ) :
    Nat.floor (3 * Real.logb (q : ℝ) (n : ℝ) + 3) =
      Nat.floor (3 * Real.logb (q : ℝ) (n : ℝ) + 2) + 1 := by
  have hlog : 0 ≤ Real.logb (q : ℝ) (n : ℝ) := by
    by_cases hq : q ≤ 1
    · have hlogq : Real.log (q : ℝ) = 0 := by interval_cases q <;> simp
      simp [Real.logb, hlogq]
    · by_cases hn : n = 0
      · simp [hn, Real.logb]
      · exact Real.logb_nonneg (by exact_mod_cast (by omega : 1 < q))
          (by exact_mod_cast (by omega : 1 ≤ n))
  rw [show 3 * Real.logb (q : ℝ) (n : ℝ) + 3 = (3 * Real.logb (q : ℝ) (n : ℝ) + 2) + 1 by ring]
  exact Nat.floor_add_one (by linarith)

/-- The length-$2$ burst-insertion-correcting code $C_{B(h,w,e,f,g)}(n)$, consisting of
irreducible RLL sequences $x \in S_n^{\mathrm{Irr}}(3\log_q n + 2)$ whose first array row
$A_2(x)_1$ lies in $C_{T(h,w)}(n/2)$ and whose second array row $A_2(x)_2$ lies in
$SVT_{(e,f,g)}(n/2, \lfloor 3\log_q n + 3\rfloor, q)$. -/
noncomputable def codeCB (q n h w e f g : ℕ) : Finset (List (Fin q)) :=
  (irrRllWords q n (3 * Real.logb q n + 2)).filter fun x ↦
    evenSubseq x ∈ codeCT q (n / 2) h w ∧
      oddSubseq x ∈ codeSVT q (n / 2) (Nat.floor (3 * Real.logb q n + 3)) e f g

theorem codeCB_def (q n h w e f g : ℕ) :
    codeCB q n h w e f g =
      (irrRllWords q n (3 * Real.logb q n + 2)).filter fun x ↦
        evenSubseq x ∈ codeCT q (n / 2) h w ∧
          oddSubseq x ∈ codeSVT q (n / 2) (Nat.floor (3 * Real.logb q n + 3)) e f g := rfl

@[simp, grind =]
theorem mem_codeCB {q n h w e f g : ℕ} {x : List (Fin q)} :
    x ∈ codeCB q n h w e f g ↔
      x ∈ irrRllWords q n (3 * Real.logb q n + 2) ∧
        evenSubseq x ∈ codeCT q (n / 2) h w ∧
        oddSubseq x ∈ codeSVT q (n / 2) (Nat.floor (3 * Real.logb q n + 3)) e f g := by
  simp [codeCB]

private lemma svt_eq_of_pointInsertion_lt {q m P e f g : ℕ}
    {u₁ u₂ y p₁ s₁ p₂ s₂ : List (Fin q)} {d₁ d₂ : Fin q}
    (hu₁ : u₁ ∈ codeSVT q m P e f g) (hu₂ : u₂ ∈ codeSVT q m P e f g)
    (h₁ : u₁ = p₁ ++ s₁) (hy₁ : y = p₁ ++ [d₁] ++ s₁)
    (h₂ : u₂ = p₂ ++ s₂) (hy₂ : y = p₂ ++ [d₂] ++ s₂)
    (hlt : p₁.length < p₂.length) (hdist : p₂.length - p₁.length ≤ P) :
    u₁ = u₂ := by
  obtain ⟨hp₂, hs₁⟩ := pointInsertion_eq_split (hy₁.symm.trans hy₂) hlt
  let r := p₂.drop (p₁.length + 1)
  change p₂ = p₁ ++ [d₁] ++ r at hp₂
  change s₁ = r ++ [d₂] ++ s₂ at hs₁
  have herase : u₁.eraseIdx (p₁.length + r.length) = u₂.eraseIdx p₁.length := by
    rw [h₁, hs₁, h₂, hp₂]
    have he1 : (p₁ ++ (r ++ [d₂] ++ s₂)).eraseIdx (p₁.length + r.length) = p₁ ++ r ++ s₂ := by
      rw [show p₁ ++ (r ++ [d₂] ++ s₂) = (p₁ ++ r) ++ (d₂ :: s₂) by simp,
        show p₁.length + r.length = (p₁ ++ r).length by simp,
        List.eraseIdx_append_of_length_le le_rfl]; simp
    have he2 : ((p₁ ++ [d₁] ++ r) ++ s₂).eraseIdx p₁.length = p₁ ++ r ++ s₂ := by
      rw [show (p₁ ++ [d₁] ++ r) ++ s₂ = p₁ ++ (d₁ :: (r ++ s₂)) by simp,
        List.eraseIdx_append_of_length_le le_rfl]; simp
    rw [he1, he2]
  have hr_len : r.length = p₂.length - (p₁.length + 1) := List.length_drop
  have hk₁ : p₁.length + r.length < u₁.length := by
    rw [h₁, hs₁]; simp only [List.length_append, List.length_singleton]; omega
  have hk₂ : p₁.length < u₂.length := by
    rw [h₂, hp₂]; simp only [List.length_append, List.length_singleton]; omega
  exact (isPBoundedSingleDelCode_codeSVT q m P e f g).2 u₁ hu₁ u₂ hu₂
    p₁.length (p₁.length + r.length) p₁.length
    (Nat.le_add_right _ _) (by omega) le_rfl (by omega) hk₁ hk₂ herase

/-- The code $C_{B(h,w,e,f,g)}(n)$ uniquely corrects any single burst insertion of length $2$. -/
theorem codeCB_corrects_twoBurstInsertion {q n h w e f g : ℕ}
    {x₁ x₂ y : List (Fin q)}
    (hx₁ : x₁ ∈ codeCB q n h w e f g) (hx₂ : x₂ ∈ codeCB q n h w e f g)
    (hy₁ : IsTwoBurstInsertion x₁ y) (hy₂ : IsTwoBurstInsertion x₂ y) :
    x₁ = x₂ := by
  rw [mem_codeCB] at hx₁ hx₂
  rcases hx₁ with ⟨hx₁_rll, hx₁_ev, hx₁_od⟩
  rcases hx₂ with ⟨_, hx₂_ev, hx₂_od⟩
  obtain ⟨p₁, s₁, d₁, p₂, s₂, d₂, hx₁e, hy₁e, hx₁o, hy₁o, hp_rel₁⟩ :=
    array_split_of_isTwoBurstInsertion hy₁
  obtain ⟨p'₁, s'₁, d'₁, p'₂, s'₂, d'₂, hx₂e, hy₂e, hx₂o, hy₂o, hp_rel₂⟩ :=
    array_split_of_isTwoBurstInsertion hy₂
  have hev_eq : evenSubseq x₁ = evenSubseq x₂ :=
    codeCT_corrects_pointInsertion hx₁_ev hx₂_ev ⟨p₁, s₁, d₁, hx₁e, hy₁e⟩
      ⟨p'₁, s'₁, d'₁, hx₂e, hy₂e⟩
  have hmax_le : maxRunLength (p₁ ++ s₁) ≤ Nat.floor (3 * Real.logb (q : ℝ) (n : ℝ) + 2) := by
    rw [← hx₁e]; exact Nat.le_floor (mem_irrRllWords.mp hx₁_rll).2.2.2
  have hdiff₁ := length_diff_le_maxRunLength_of_pointInsertion_eq (hy₁e.symm.trans hy₂e)
    (by rw [← hx₁e, ← hx₂e, hev_eq])
  have hP := floor_three_logb_add_three q n
  have hdiff₂ :
      p₂.length ≤ p'₂.length + Nat.floor (3 * Real.logb (q : ℝ) (n : ℝ) + 3) ∧
        p'₂.length ≤ p₂.length + Nat.floor (3 * Real.logb (q : ℝ) (n : ℝ) + 3) := by omega
  have hod_eq : oddSubseq x₁ = oddSubseq x₂ := by
    rcases lt_trichotomy p₂.length p'₂.length with hlt | heq | hgt
    · exact svt_eq_of_pointInsertion_lt hx₁_od hx₂_od hx₁o hy₁o hx₂o hy₂o hlt (by omega)
    · have hy₂_eq : p₂ ++ [d₂] ++ s₂ = p'₂ ++ [d'₂] ++ s'₂ := hy₁o.symm.trans hy₂o
      have hp_eq : p₂ = p'₂ := by
        have htake := congrArg (List.take p₂.length) hy₂_eq
        simp only [List.append_assoc, List.take_left] at htake
        conv_rhs at htake => rw [heq, List.take_left]
        exact htake
      subst hp_eq
      have hy₂_eq' : p₂ ++ ([d₂] ++ s₂) = p₂ ++ ([d'₂] ++ s'₂) := by
        simpa [List.append_assoc] using hy₂_eq
      have hc := List.append_cancel_left hy₂_eq'
      simp only [List.singleton_append, List.cons.injEq] at hc
      rw [hx₁o, hx₂o, hc.2]
    · exact (svt_eq_of_pointInsertion_lt hx₂_od hx₁_od hx₂o hy₂o hx₁o hy₁o hgt (by omega)).symm
  exact eq_of_evenSubseq_eq_of_oddSubseq_eq hev_eq hod_eq

private lemma exists_card_mul_le_of_le_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℕ) {N : ℕ} (hN : N ≤ ∑ t ∈ s, f t) :
    ∃ t ∈ s, N ≤ s.card * f t := by
  have hsum : ∑ _t ∈ s, N ≤ ∑ t ∈ s, s.card * f t := by
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ hN
  exact Finset.exists_le_of_sum_le hs hsum

private lemma err_factor_ge_three_quarters {q n : ℕ} (hq4 : 4 ≤ q) (hn2 : 2 ≤ n) :
    (3 : ℝ) / 4 ≤ 1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ)) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    linarith
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  have h1 : (4 : ℝ) ≤ 2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ) := by nlinarith
  have h2 : 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ)) ≤ (1 : ℝ) / 4 :=
    one_div_le_one_div_of_le (by norm_num) h1
  linarith

/-- Existence of a burst-insertion-correcting code $C_{B(h,w,e,f,g)}(n)$ achieving the
pigeonhole size lower bound
$$\frac{q(q-2)^{n-1}}{2(3\log_q n + 4)q^2 n}\left(1 - \frac{1}{2(q-2)\sqrt{n}}\right).$$
-/
theorem exists_card_codeCB_ge {q n : ℕ} (hq : Even q) (hq4 : 4 ≤ q)
    (hn : Even n) (hn2 : 2 ≤ n) :
    ∃ h < 2 * q, ∃ w < n / 2, ∃ e ≤ Nat.floor (3 * Real.logb q n + 3),
      ∃ f < q, ∃ g < 2,
        ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1)) /
            (2 * (3 * Real.logb q n + 4) * (q : ℝ) ^ 2 * (n : ℝ)) *
            (1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt n)) ≤
          ((codeCB q n h w e f g).card : ℝ) := by
  let P : ℕ := Nat.floor (3 * Real.logb (q : ℝ) (n : ℝ) + 3)
  let idxSet :=
    Finset.Iio (2 * q) ×ˢ Finset.Iio (n / 2) ×ˢ Finset.Iio (P + 1) ×ˢ
      Finset.Iio q ×ˢ Finset.Iio 2
  have hne : idxSet.Nonempty := ⟨(0, 0, 0, 0, 0), by
    simp only [idxSet, Finset.mem_product, Finset.mem_Iio]; omega⟩
  have hidx_card : idxSet.card = 2 * (P + 1) * q ^ 2 * n := by
    have hn_even : 2 * (n / 2) = n := by rcases hn with ⟨k, rfl⟩; omega
    simp only [idxSet, Finset.card_product, Nat.card_Iio]
    calc (2 * q) * ((n / 2) * ((P + 1) * (q * 2)))
        = 2 * (P + 1) * (q * q) * (2 * (n / 2)) := by ring
      _ = 2 * (P + 1) * q ^ 2 * n := by rw [hn_even, sq]
  have hcover :
      irrRllWords q n (3 * Real.logb q n + 2) ⊆
        idxSet.biUnion fun t ↦ codeCB q n t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
    intro x hx
    have hx_len : x.length = n := (mem_irrRllWords.mp hx).1
    have hev_len : (evenSubseq x).length = n / 2 := by rcases hn with ⟨k, rfl⟩; simp [hx_len]; omega
    have hod_len : (oddSubseq x).length = n / 2 := by simp [hx_len]
    rw [Finset.mem_biUnion]
    refine ⟨(weightSum (evenSubseq x) % (2 * q), vtBetaSyndrome (evenSubseq x) % (n / 2),
      svtPosSyndrome (oddSubseq x) % (P + 1), weightSum (oddSubseq x) % q,
      svtParitySyndrome (oddSubseq x) % 2), ?_, ?_⟩
    · simp only [idxSet, Finset.mem_product, Finset.mem_Iio]
      exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
        Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
    · rw [mem_codeCB, mem_codeCT, mem_codeSVT]
      refine ⟨hx, ⟨hev_len, ?_, ?_⟩, ⟨hod_len, ?_, ?_, ?_⟩⟩ <;> simp [P]
  obtain ⟨⟨h, w, e, f, g⟩, ht_mem, hle_nat⟩ :=
    exists_card_mul_le_of_le_sum hne
      (fun t ↦ (codeCB q n t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).card)
      ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
  rw [hidx_card] at hle_nat
  simp only [idxSet, Finset.mem_product, Finset.mem_Iio] at ht_mem
  rcases ht_mem with ⟨hh, hw, he, hf, hg⟩
  refine ⟨h, hh, w, hw, e, by omega, f, hf, g, hg, ?_⟩
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_nn : 0 ≤ Real.logb (q : ℝ) (n : ℝ) := Real.logb_nonneg hq_gt_one hn_ge_one
  have hP_le : ((P + 1 : ℕ) : ℝ) ≤ 3 * Real.logb (q : ℝ) (n : ℝ) + 4 := by
    have hfl : (P : ℝ) ≤ 3 * Real.logb (q : ℝ) (n : ℝ) + 3 := Nat.floor_le (by linarith)
    push_cast; linarith
  have hden_pos : 0 < 2 * ((P + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 * (n : ℝ) := by positivity
  have hle_real :
      ((irrRllWords q n (3 * Real.logb q n + 2)).card : ℝ) /
          (2 * ((P + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 * (n : ℝ)) ≤
        ((codeCB q n h w e f g).card : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    have hcast :
        ((2 * (P + 1) * q ^ 2 * n * (codeCB q n h w e f g).card : ℕ) : ℝ) =
          ((codeCB q n h w e f g).card : ℝ) * (2 * ((P + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 * (n : ℝ)) := by
      push_cast; ring
    rw [← hcast]
    exact_mod_cast hle_nat
  have hfac_nn : 0 ≤ 1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ)) :=
    le_trans (by norm_num) (err_factor_ge_three_quarters hq4 hn2)
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    linarith
  have hnum_nonneg :
      0 ≤ ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1)) *
        (1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ))) := by positivity
  have hden_cmp :
      2 * ((P + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 * (n : ℝ) ≤
        2 * (3 * Real.logb (q : ℝ) (n : ℝ) + 4) * (q : ℝ) ^ 2 * (n : ℝ) := by
    have hqn_nn : 0 ≤ 2 * (q : ℝ) ^ 2 * (n : ℝ) := by positivity
    nlinarith
  have hrll_le := div_le_div_of_nonneg_right (card_irrRllWords_ge hq hq4 hn hn2) hden_pos.le
  have hdiv_cmp := div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_cmp
  have hmul_div :
      ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1)) /
          (2 * (3 * Real.logb q n + 4) * (q : ℝ) ^ 2 * (n : ℝ)) *
          (1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt n)) =
        ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1)) *
            (1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ))) /
          (2 * (3 * Real.logb (q : ℝ) (n : ℝ) + 4) * (q : ℝ) ^ 2 * (n : ℝ)) := by ring
  rw [hmul_div]
  exact hdiv_cmp.trans (hrll_le.trans hle_real)

/-- Logarithmic redundancy bound for $C_{B(h,w,e,f,g)}(n)$ within $\mathrm{Irr}(n)$:
there exist valid parameters $(h,w,e,f,g)$ with redundancy
$\log_q |\mathrm{Irr}(n)| - \log_q |C_B| \le \log_q n + \log_q(3\log_q n + 4) + 3$. -/
theorem redundancy_codeCB_le {q n : ℕ} (hq : Even q) (hq4 : 4 ≤ q)
    (hn : Even n) (hn2 : 2 ≤ n) :
    ∃ h < 2 * q, ∃ w < n / 2, ∃ e ≤ Nat.floor (3 * Real.logb q n + 3),
      ∃ f < q, ∃ g < 2,
        Real.logb q ((irrWords q n).card : ℝ) - Real.logb q ((codeCB q n h w e f g).card : ℝ) ≤
          Real.logb q n + Real.logb q (3 * Real.logb q n + 4) + 3 := by
  obtain ⟨h, hh, w, hw, e, he, f, hf, g, hg, hcard⟩ := exists_card_codeCB_ge hq hq4 hn hn2
  refine ⟨h, hh, w, hw, e, he, f, hf, g, hg, ?_⟩
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hq4_real : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hq2_real : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have herr_ge := err_factor_ge_three_quarters hq4 hn2
  have hlog_nn : 0 ≤ Real.logb (q : ℝ) (n : ℝ) := Real.logb_nonneg hq_gt_one hn_ge_one
  have hL_pos : 0 < 3 * Real.logb (q : ℝ) (n : ℝ) + 4 := by linarith
  have hirr_real : ((irrWords q n).card : ℝ) = (q : ℝ) * ((q : ℝ) - 2) ^ (n - 1) := by
    rw [card_irrWords hq (by omega)]; push_cast [hq2_real]; rfl
  have hirr_pos : 0 < ((irrWords q n).card : ℝ) := by rw [hirr_real]; positivity
  have hcb_lb :
      ((irrWords q n).card : ℝ) / ((q : ℝ) ^ 3 * (n : ℝ) * (3 * Real.logb q n + 4)) ≤
        ((codeCB q n h w e f g).card : ℝ) := by
    have h83 : (8 : ℝ) / 3 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by nlinarith
    have hden_le :
        2 * (3 * Real.logb q n + 4) * (q : ℝ) ^ 2 * (n : ℝ) * ((4 : ℝ) / 3) ≤
          (q : ℝ) ^ 3 * (n : ℝ) * (3 * Real.logb q n + 4) := by
      have hprod_nn : 0 ≤ (n : ℝ) * (3 * Real.logb q n + 4) := by positivity
      calc 2 * (3 * Real.logb q n + 4) * (q : ℝ) ^ 2 * (n : ℝ) * ((4 : ℝ) / 3)
          = ((8 : ℝ) / 3 * (q : ℝ) ^ 2) * ((n : ℝ) * (3 * Real.logb q n + 4)) := by ring
        _ ≤ (q : ℝ) ^ 3 * ((n : ℝ) * (3 * Real.logb q n + 4)) :=
            mul_le_mul_of_nonneg_right h83 hprod_nn
        _ = (q : ℝ) ^ 3 * (n : ℝ) * (3 * Real.logb q n + 4) := by ring
    have h1 :
        ((irrWords q n).card : ℝ) / ((q : ℝ) ^ 3 * (n : ℝ) * (3 * Real.logb q n + 4)) ≤
          ((irrWords q n).card : ℝ) /
            (2 * (3 * Real.logb q n + 4) * (q : ℝ) ^ 2 * (n : ℝ)) * ((3 : ℝ) / 4) := by
      rw [show ((irrWords q n).card : ℝ) /
            (2 * (3 * Real.logb q n + 4) * (q : ℝ) ^ 2 * (n : ℝ)) * ((3 : ℝ) / 4) =
          ((irrWords q n).card : ℝ) /
            (2 * (3 * Real.logb q n + 4) * (q : ℝ) ^ 2 * (n : ℝ) * ((4 : ℝ) / 3)) by field_simp]
      exact div_le_div_of_nonneg_left hirr_pos.le (by positivity) hden_le
    have h2 :
        ((irrWords q n).card : ℝ) /
            (2 * (3 * Real.logb q n + 4) * (q : ℝ) ^ 2 * (n : ℝ)) * ((3 : ℝ) / 4) ≤
          ((irrWords q n).card : ℝ) /
            (2 * (3 * Real.logb q n + 4) * (q : ℝ) ^ 2 * (n : ℝ)) *
            (1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt (n : ℝ))) :=
      mul_le_mul_of_nonneg_left herr_ge (by positivity)
    rw [← hirr_real] at hcard
    exact h1.trans (h2.trans hcard)
  have hlb_pos :
      0 < ((irrWords q n).card : ℝ) / ((q : ℝ) ^ 3 * (n : ℝ) * (3 * Real.logb q n + 4)) := by
    positivity
  have hlog_le := Real.logb_le_logb_of_le hq_gt_one hlb_pos hcb_lb
  have hlog_expand :
      Real.logb q (((irrWords q n).card : ℝ) / ((q : ℝ) ^ 3 * (n : ℝ) * (3 * Real.logb q n + 4))) =
        Real.logb q ((irrWords q n).card : ℝ) -
          (3 + Real.logb q n + Real.logb q (3 * Real.logb q n + 4)) := by
    rw [Real.logb_div hirr_pos.ne' (by positivity), Real.logb_mul (by positivity) hL_pos.ne',
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one hq_gt_one]
    norm_num
  linarith

/-! ### Construction 5 ($\mathcal{C}_{F(a,b,d,h,w,e,f,g)}(n)$) and Theorem 7 -/

/-- Additive decomposition of the symbol weight sum across the two rows of $A_2(x)$. -/
theorem weightSum_eq_evenSubseq_add_oddSubseq {q : ℕ} (x : List (Fin q)) :
    weightSum x = weightSum (evenSubseq x) + weightSum (oddSubseq x) := by
  induction x using List.twoStepInduction with
  | nil | singleton _ => simp
  | cons_cons a b xs ih =>
    simp only [weightSum_cons, evenSubseq_cons_cons, oddSubseq_cons_cons]; omega

/-- The final capacity-achieving noisy insertion-correcting code
$\mathcal{C}_{F(a,b,d,h,w,e,f,g)}(n) = C_{(a,b)}(n) \cap C_{T(a,d)}(n) \cap C_{B(h,w,e,f,g)}(n)$. -/
noncomputable def codeCF (q n a b d h w e f g : ℕ) : Finset (List (Fin q)) :=
  codeCab q n a b ∩ codeCT q n a d ∩ codeCB q n h w e f g

theorem codeCF_def (q n a b d h w e f g : ℕ) :
    codeCF q n a b d h w e f g = codeCab q n a b ∩ codeCT q n a d ∩ codeCB q n h w e f g := rfl

@[simp, grind =]
theorem mem_codeCF {q n a b d h w e f g : ℕ} {x : List (Fin q)} :
    x ∈ codeCF q n a b d h w e f g ↔
      x ∈ codeCab q n a b ∧ x ∈ codeCT q n a d ∧ x ∈ codeCB q n h w e f g := by
  simp [codeCF, and_assoc]

/-- The final code $\mathcal{C}_{F(a,b,d,h,w,e,f,g)}(n)$ corrects any number of complement
insertions, any number of $1$-tandem duplications, and up to one random insertion. -/
theorem codeCF_isNoisyInsCode {q n a b d h w e f g : ℕ} (hq : Even q) :
    IsNoisyInsCode n (codeCF q n a b d h w e f g) := by
  refine ⟨fun x hx ↦ mem_wordsOfLength.mpr (mem_codeCab.mp (mem_codeCF.mp hx).1).1, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hne
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_codeCF] at hx₁ hx₂
  rcases hx₁ with ⟨hx₁_cab, hx₁_ct, hx₁_cb⟩
  rcases hx₂ with ⟨hx₂_cab, hx₂_ct, hx₂_cb⟩
  have hx₁_irr : x₁ ∈ irrWords q n := Finset.filter_subset _ _ (mem_codeCB.mp hx₁_cb).1
  have hx₂_irr : x₂ ∈ irrWords q n := Finset.filter_subset _ _ (mem_codeCB.mp hx₂_cb).1
  have hx₁_len : x₁.length = n := (mem_irrWords.mp hx₁_irr).1
  have hx₂_len : x₂.length = n := (mem_irrWords.mp hx₂_irr).1
  have hc₁ := signature_mem_noisyDescendantCone_cases hx₁_irr hy₁
  have hc₂ := signature_mem_noisyDescendantCone_cases hx₂_irr hy₂
  apply hne
  have hlen_case : ∀ (x : List (Fin q)) (hx : x.length = n),
      (signature y = x ∨ IsComplPointSub x (signature y)) ∨
        IsPointInsertion x (signature y) ∨ IsTwoBurstInsertion x (signature y) →
      ((signature y = x ∨ IsComplPointSub x (signature y)) ∧ (signature y).length = n) ∨
        (IsPointInsertion x (signature y) ∧ (signature y).length = n + 1) ∨
        (IsTwoBurstInsertion x (signature y) ∧ (signature y).length = n + 2) := by
    rintro x hx ((h | h) | h | h)
    · exact Or.inl ⟨Or.inl h, by rw [h, hx]⟩
    · exact Or.inl ⟨Or.inr h, by rw [h.length_eq, hx]⟩
    · exact Or.inr (Or.inl ⟨h, by rw [h.length_eq, hx]⟩)
    · exact Or.inr (Or.inr ⟨h, by rw [h.length_eq, hx]⟩)
  rcases hlen_case x₁ hx₁_len (by tauto) with ⟨h1, l1⟩ | ⟨h1, l1⟩ | ⟨h1, l1⟩ <;>
    rcases hlen_case x₂ hx₂_len (by tauto) with ⟨h2, l2⟩ | ⟨h2, l2⟩ | ⟨h2, l2⟩
  all_goals first
    | exact codeCab_unique_of_eq_or_complPointSub hq hx₁_cab hx₂_cab h1 h2
    | exact codeCT_corrects_pointInsertion hx₁_ct hx₂_ct h1 h2
    | exact codeCB_corrects_twoBurstInsertion hx₁_cb hx₂_cb h1 h2
    | omega

/-- Existence of a final noisy insertion-correcting code $\mathcal{C}_{F(a,b,d,h,w,e,f,g)}(n)$
with size at least
$$\frac{q(q-2)^{n-1}}{4(3\log_q n + 4)q^3 n^3}\left(1 - \frac{1}{2(q-2)\sqrt{n}}\right).$$
-/
theorem exists_card_codeCF_ge {q n : ℕ} (hq : Even q) (hq4 : 4 ≤ q)
    (hn : Even n) (hn2 : 2 ≤ n) :
    ∃ a < 2 * q, ∃ b < q * n, ∃ d < n, ∃ h < 2 * q, ∃ w < n / 2,
      ∃ e ≤ Nat.floor (3 * Real.logb q n + 3), ∃ f < q, ∃ g < 2,
        ((q : ℝ) * ((q : ℝ) - 2) ^ (n - 1)) /
            (4 * (3 * Real.logb q n + 4) * (q : ℝ) ^ 3 * (n : ℝ) ^ 3) *
            (1 - 1 / (2 * ((q : ℝ) - 2) * Real.sqrt n)) ≤
          ((codeCF q n a b d h w e f g).card : ℝ) := by
  obtain ⟨h, hh, w, hw, e, he, f, hf, g, hg, hcb_card⟩ :=
    exists_card_codeCB_ge hq hq4 hn hn2
  let aSet : Finset ℕ := {(h + f) % q, (h + f) % q + q}
  let idxSet := aSet ×ˢ Finset.Iio (q * n) ×ˢ Finset.Iio n
  have hne : idxSet.Nonempty := ⟨((h + f) % q, 0, 0), by
    simp only [idxSet, aSet, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Iio, true_or, true_and]
    exact ⟨by positivity, by omega⟩⟩
  have hidx_le : idxSet.card ≤ 2 * (q * n * n) := by
    simp only [idxSet, Finset.card_product, Nat.card_Iio]
    simpa [mul_assoc] using Nat.mul_le_mul_right (q * n * n) (Finset.card_le_two : aSet.card ≤ 2)
  have hcover :
      codeCB q n h w e f g ⊆
        idxSet.biUnion fun t ↦ codeCF q n t.1 t.2.1 t.2.2 h w e f g := by
    intro x hx
    have hx_cb := mem_codeCB.mp hx
    have hx_len : x.length = n := (mem_irrRllWords.mp hx_cb.1).1
    have hsum_mod : weightSum x % q = (h + f) % q := by
      rw [weightSum_eq_evenSubseq_add_oddSubseq, Nat.add_mod,
        weightSum_mod_q_of_mem_codeCT hx_cb.2.1, (mem_codeSVT.mp hx_cb.2.2).2.2.1, ← Nat.add_mod]
    let a₀ := weightSum x % (2 * q)
    have ha₀_mod : a₀ % q = (h + f) % q := by
      rw [← hsum_mod, ← Nat.mod_mod_of_dvd (weightSum x) (⟨2, by ring⟩ : q ∣ 2 * q)]
    have ha₀_mem : a₀ ∈ aSet := by
      simp only [aSet, Finset.mem_insert, Finset.mem_singleton]
      by_cases hlt : a₀ < q
      · left; rw [← Nat.mod_eq_of_lt hlt, ha₀_mod]
      · right
        have ha₀_lt : a₀ < 2 * q := Nat.mod_lt _ (by omega)
        have hsub : (a₀ - q) % q = (h + f) % q := by
          have : a₀ = (a₀ - q) + q := by omega
          rwa [this, Nat.add_mod_right] at ha₀_mod
        rw [Nat.mod_eq_of_lt (by omega)] at hsub; omega
    rw [Finset.mem_biUnion]
    refine ⟨(a₀, posWeightSum x % (q * n), vtBetaSyndrome x % n), ?_, ?_⟩
    · simp only [idxSet, Finset.mem_product, Finset.mem_Iio]
      exact ⟨ha₀_mem, Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by omega)⟩
    · rw [mem_codeCF, mem_codeCab, mem_codeCT]
      refine ⟨⟨hx_len, ?_, ?_⟩, ⟨hx_len, ?_, ?_⟩, hx⟩ <;> simp [a₀]
  obtain ⟨⟨a, b, d⟩, ht_mem, hle_nat⟩ :=
    exists_card_mul_le_of_le_sum hne
      (fun t ↦ (codeCF q n t.1 t.2.1 t.2.2 h w e f g).card)
      ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
  have hle_big :
      (codeCB q n h w e f g).card ≤ 2 * q * n ^ 2 * (codeCF q n a b d h w e f g).card := by
    refine hle_nat.trans ((Nat.mul_le_mul_right _ hidx_le).trans_eq ?_); ring
  simp only [idxSet, aSet, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_Iio] at ht_mem
  rcases ht_mem with ⟨ha_mem, hb, hd⟩
  have ha : a < 2 * q := by
    rcases ha_mem with rfl | rfl
    · exact (Nat.mod_lt _ (by omega)).trans (by omega)
    · have : (h + f) % q < q := Nat.mod_lt _ (by omega); omega
  refine ⟨a, ha, b, hb, d, hd, h, hh, w, hw, e, he, f, hf, g, hg, ?_⟩
  have hden_pos : (0 : ℝ) < 2 * (q : ℝ) * (n : ℝ) ^ 2 := by positivity
  have hle_real :
      ((codeCB q n h w e f g).card : ℝ) / (2 * (q : ℝ) * (n : ℝ) ^ 2) ≤
        ((codeCF q n a b d h w e f g).card : ℝ) := by
    rw [div_le_iff₀ hden_pos, show ((codeCF q n a b d h w e f g).card : ℝ) *
      (2 * (q : ℝ) * (n : ℝ) ^ 2) = ((2 * q * n ^ 2 *
        (codeCF q n a b d h w e f g).card : ℕ) : ℝ) by push_cast; ring]
    exact_mod_cast hle_big
  have hdiv_cb := div_le_div_of_nonneg_right hcb_card hden_pos.le
  refine le_trans (le_of_eq ?_) (hdiv_cb.trans hle_real)
  have hlog_nn : 0 ≤ Real.logb (q : ℝ) (n : ℝ) := Real.logb_nonneg
    (by exact_mod_cast (by omega : 1 < q)) (by exact_mod_cast (by omega : 1 ≤ n))
  have hL_ne : 3 * Real.logb (q : ℝ) (n : ℝ) + 4 ≠ 0 := by linarith
  field_simp [hL_ne]; ring

end Papers.arxiv_2509_24161
