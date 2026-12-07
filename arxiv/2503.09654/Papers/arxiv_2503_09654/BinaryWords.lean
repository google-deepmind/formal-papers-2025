module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Mackey, "Revisiting products and
   powers of $(m,p)$ and $(m,\infty)$-isometries", arXiv:2503.09654,
   https://arxiv.org/abs/2503.09654v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2503_09654.Defs
public import Papers.arxiv_2503_09654.InftySequences

import Mathlib.Tactic.FinCases

/-!
# Binary $(m,\infty)$-Words, Interleaving, and Fibonacci/Tribonacci Counting

Formalization of the binary sequence interleaving, finite $(m,\infty)$-word, Fibonacci, and
Tribonacci counting results of Sections 5.1–5.2 of Michael Mackey's
*Revisiting products and powers of $(m,p)$ and $(m,\infty)$-isometries* (`arXiv:2503.09654v2`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2503_09654.HasNoConsecZeros`: predicate for binary words containing no `k`
  consecutive zeros (`hasNoConsecZeros_def`, `hasNoConsecZeros_iff`, decidability).
* `Papers.arxiv_2503_09654.interleave`, `Papers.arxiv_2503_09654.evenSublist`,
  `Papers.arxiv_2503_09654.oddSublist`: interleaving and even/odd index sublists, with
  `isMInftySeq_odd_binary_iff`, `isMInftySeq_three_binary_iff`,
  `isFiniteMInftyWord_odd_iff_noConsecZeros`, `isFiniteMInftyWord_three_iff_noConsecZeros`,
  `hasNoConsecZeros_interleave_to_isFiniteMInftyWord`, and
  `exists_isMInftySeq_extension_iff_noConsecZeros`.
* `Papers.arxiv_2503_09654.noConsecZerosSuccEquiv`,
  `Papers.arxiv_2503_09654.card_noConsecZeros_two`,
  `Papers.arxiv_2503_09654.tribonacciG`,
  `Papers.arxiv_2503_09654.card_noConsecZeros_three`: Fibonacci and Tribonacci word counts.
* `Papers.arxiv_2503_09654.interleaveNoConsecZerosEquiv`,
  `Papers.arxiv_2503_09654.card_finiteThreeInfty_even`,
  `Papers.arxiv_2503_09654.card_finiteThreeInfty_odd`,
  `Papers.arxiv_2503_09654.card_finiteThreeInfty_four_add`,
  `Papers.arxiv_2503_09654.card_finiteThreeInfty_four`,
  `Papers.arxiv_2503_09654.card_finiteThreeInfty_five`,
  `Papers.arxiv_2503_09654.card_finiteFiveInfty_even`: exact word counts for finite
  `(3, ∞)`-words (`F_n^2`, `F_n F_{n-1}`, `9`, `15`, and `(4 + k)`-bit words) and even-length
  `(5, ∞)`-words (`G_n^2`).
* `Papers.arxiv_2503_09654.maxIndicator`,
  `Papers.arxiv_2503_09654.isMInftySeq_iff_maxIndicator`: binary maximum-indicator reduction for
  bounded real `(m, ∞)`-sequences attaining their upper bound.

## Source correspondence

* `main.tex` (Section 5.1, lines 623–627 and 725–730;
  Section 5.2, lines 832–853):
  binary maximum-indicator reduction, interleaving characterization of `(3, ∞)` and `(2m - 1, ∞)`
  binary sequences and finite words, Fibonacci counts for `(3, ∞)` words (`9`, `15`, and `k`-step
  counts), and Tribonacci counts `G_n^2`.

## Formalization Notes

* On `main.tex` line 851, the count `G_n^2` of `2n`-bit binary words interleaved from `3`-zero-free
  subsequences is stated for `(3, ∞)`-sequences rather than `(5, ∞)`-sequences (`2 * 3 - 1 = 5`);
  see `card_finiteFiveInfty_even` and `Errata.lean`.
-/

public section

namespace Papers.arxiv_2503_09654

/-! ### Binary interleaving and Fibonacci / Tribonacci counting -/

section InterleavingAndCounting

/-- A finite binary word `w : List (Fin 2)` contains no `k` consecutive zeros (`1 ≤ k`) when
every contiguous subword of length `k` contains at least one `1`. -/
def HasNoConsecZeros (k : ℕ) (w : List (Fin 2)) : Prop :=
  1 ≤ k ∧ ∀ i : ℕ, i + k ≤ w.length →
    ∃ j < k, ∃ hj : i + j < w.length, w[i + j] = 1

/-- Definitional unfolding equation for `HasNoConsecZeros`. -/
theorem hasNoConsecZeros_def :
    HasNoConsecZeros = fun k (w : List (Fin 2)) ↦
      1 ≤ k ∧ ∀ i : ℕ, i + k ≤ w.length →
        ∃ j < k, ∃ hj : i + j < w.length, w[i + j] = 1 := by
  rfl

/-- Characterization of `HasNoConsecZeros`. -/
@[simp, grind =]
theorem hasNoConsecZeros_iff {k : ℕ} {w : List (Fin 2)} :
    HasNoConsecZeros k w ↔
      1 ≤ k ∧ ∀ i : ℕ, i + k ≤ w.length →
        ∃ j < k, ∃ hj : i + j < w.length, w[i + j] = 1 := by
  rfl

/-- Decidability of `HasNoConsecZeros k w`. -/
instance instDecidableHasNoConsecZeros (k : ℕ) (w : List (Fin 2)) :
    Decidable (HasNoConsecZeros k w) :=
  decidable_of_iff
    (1 ≤ k ∧ ∀ i : Fin (w.length + 1 - k), ∃ j : Fin k, w[i.1 + j.1]? = some 1)
    (by
      rw [hasNoConsecZeros_iff]
      refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
      · obtain ⟨j, hj⟩ := h ⟨i, by omega⟩
        rw [List.getElem?_eq_some_iff] at hj
        exact ⟨j.1, j.2, hj.1, hj.2⟩
      · obtain ⟨j, hjk, hjlen, hval⟩ := h i.1 (by omega)
        exact ⟨⟨j, hjk⟩, List.getElem?_eq_some_iff.mpr ⟨hjlen, hval⟩⟩)

/-- Decidability of `IsFiniteMInftyWord m w`. -/
instance instDecidableIsFiniteMInftyWord (m : ℕ) (w : List (Fin 2)) :
    Decidable (IsFiniteMInftyWord m w) :=
  decidable_of_iff
    ((decide (1 ≤ m) &&
      (List.range (w.length - m)).all fun r ↦
        ((List.range w.length).all fun k ↦
          !decide (r ≤ k ∧ k ≤ r + m ∧ k % 2 = 0 ∧ w[k]? = some 1) ||
            (List.range w.length).any fun j ↦
              decide (r ≤ j ∧ j ≤ r + m ∧ j % 2 = 1 ∧ w[j]? = some 1)) &&
        ((List.range w.length).all fun j ↦
          !decide (r ≤ j ∧ j ≤ r + m ∧ j % 2 = 1 ∧ w[j]? = some 1) ||
            (List.range w.length).any fun k ↦
              decide (r ≤ k ∧ k ≤ r + m ∧ k % 2 = 0 ∧ w[k]? = some 1))) = true)
    (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
        isFiniteMInftyWord_iff]
      refine and_congr_right fun _ ↦ ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := h r (by omega)
        refine ⟨fun k hrk hkm hke hk hkval ↦ ?_, fun j hrj hjm hjo hj hjval ↦ ?_⟩
        · rcases h1 k hk with hneg | ⟨j, _, hrj, hjm, hjo, hjval⟩
          · exact False.elim (hneg ⟨hrk, hkm, Nat.even_iff.mp hke,
              List.getElem?_eq_some_iff.mpr ⟨hk, hkval⟩⟩)
          · obtain ⟨hj, hjv⟩ := List.getElem?_eq_some_iff.mp hjval
            exact ⟨j, hrj, hjm, Nat.odd_iff.mpr hjo, hj, hjv⟩
        · rcases h2 j hj with hneg | ⟨k, _, hrk, hkm, hke, hkval⟩
          · exact False.elim (hneg ⟨hrj, hjm, Nat.odd_iff.mp hjo,
              List.getElem?_eq_some_iff.mpr ⟨hj, hjval⟩⟩)
          · obtain ⟨hk, hkv⟩ := List.getElem?_eq_some_iff.mp hkval
            exact ⟨k, hrk, hkm, Nat.even_iff.mpr hke, hk, hkv⟩
      · obtain ⟨h1, h2⟩ := h r (by omega)
        refine ⟨fun k _ ↦ ?_, fun j _ ↦ ?_⟩
        · by_cases hcond : r ≤ k ∧ k ≤ r + m ∧ k % 2 = 0 ∧ w[k]? = some 1
          · right
            obtain ⟨hrk, hkm, hke, hkval⟩ := hcond
            obtain ⟨hk, hkv⟩ := List.getElem?_eq_some_iff.mp hkval
            obtain ⟨j, hrj, hjm, hjo, hj, hjv⟩ :=
              h1 k hrk hkm (Nat.even_iff.mpr hke) hk hkv
            exact ⟨j, hj, hrj, hjm, Nat.odd_iff.mp hjo,
              List.getElem?_eq_some_iff.mpr ⟨hj, hjv⟩⟩
          · exact Or.inl hcond
        · by_cases hcond : r ≤ j ∧ j ≤ r + m ∧ j % 2 = 1 ∧ w[j]? = some 1
          · right
            obtain ⟨hrj, hjm, hjo, hjval⟩ := hcond
            obtain ⟨hj, hjv⟩ := List.getElem?_eq_some_iff.mp hjval
            obtain ⟨k, hrk, hkm, hke, hk, hkv⟩ :=
              h2 j hrj hjm (Nat.odd_iff.mpr hjo) hj hjv
            exact ⟨k, hk, hrk, hkm, Nat.even_iff.mp hke,
              List.getElem?_eq_some_iff.mpr ⟨hk, hkv⟩⟩
          · exact Or.inl hcond)

private lemma mem_one_iff_exists_getElem (w : List (Fin 2)) :
    (1 : Fin 2) ∈ w ↔ ∃ i : ℕ, ∃ hi : i < w.length, w[i] = 1 :=
  List.mem_iff_getElem

/-- The empty binary word has no `k` consecutive zeros whenever `1 ≤ k`. -/
theorem hasNoConsecZeros_nil {k : ℕ} : HasNoConsecZeros k [] ↔ 1 ≤ k := by
  simp only [hasNoConsecZeros_iff, List.length_nil, and_iff_left_iff_imp]
  intro hk i hi
  omega

/-- Any binary word strictly shorter than `k` (`1 ≤ k`) trivially contains no `k` consecutive
zeros. -/
theorem hasNoConsecZeros_of_length_lt {k : ℕ} (hk : 1 ≤ k) {w : List (Fin 2)}
    (hlen : w.length < k) :
    HasNoConsecZeros k w := by
  rw [hasNoConsecZeros_iff]
  exact ⟨hk, fun i hi ↦ False.elim (by omega)⟩

/-- Characterization of `HasNoConsecZeros 2 w` on adjacent entries `w[i]` and `w[i + 1]`. -/
theorem hasNoConsecZeros_two_iff {w : List (Fin 2)} :
    HasNoConsecZeros 2 w ↔ ∀ i : ℕ, (hi : i + 1 < w.length) → w[i] = 1 ∨ w[i + 1] = 1 := by
  rw [hasNoConsecZeros_iff]
  constructor
  · rintro ⟨_, h⟩ i hi
    obtain ⟨j, hj, _, hval⟩ := h i (by omega)
    rcases j with _ | _ | _
    · left; simpa using hval
    · right; exact hval
    · omega
  · intro h
    refine ⟨by omega, fun i hi ↦ ?_⟩
    rcases h i (by omega) with h0 | h1
    · exact ⟨0, by omega, by omega, by simpa using h0⟩
    · exact ⟨1, by omega, by omega, h1⟩

/-- Characterization of `HasNoConsecZeros 3 w` on triples `w[i], w[i + 1], w[i + 2]`. -/
theorem hasNoConsecZeros_three_iff {w : List (Fin 2)} :
    HasNoConsecZeros 3 w ↔
      ∀ i : ℕ, (hi : i + 2 < w.length) → w[i] = 1 ∨ w[i + 1] = 1 ∨ w[i + 2] = 1 := by
  rw [hasNoConsecZeros_iff]
  constructor
  · rintro ⟨_, h⟩ i hi
    obtain ⟨j, hj, _, hval⟩ := h i (by omega)
    rcases j with _ | _ | _ | _
    · left; simpa using hval
    · right; left; exact hval
    · right; right; exact hval
    · omega
  · intro h
    refine ⟨by omega, fun i hi ↦ ?_⟩
    rcases h i (by omega) with h0 | h1 | h2
    · exact ⟨0, by omega, by omega, by simpa using h0⟩
    · exact ⟨1, by omega, by omega, h1⟩
    · exact ⟨2, by omega, by omega, h2⟩

/-- Dropping a prefix preserves `HasNoConsecZeros k`. -/
theorem HasNoConsecZeros.drop {k : ℕ} {w : List (Fin 2)} (hw : HasNoConsecZeros k w) (d : ℕ) :
    HasNoConsecZeros k (w.drop d) := by
  rw [hasNoConsecZeros_iff] at hw ⊢
  refine ⟨hw.1, fun i hi ↦ ?_⟩
  rw [List.length_drop] at hi
  obtain ⟨j, hj, hjlen, hval⟩ := hw.2 (d + i) (by omega)
  refine ⟨j, hj, by rw [List.length_drop]; omega, ?_⟩
  rw [List.getElem_drop]
  simpa [Nat.add_assoc] using hval

/-- Prepending `t < k` zeros followed by `1` preserves `HasNoConsecZeros k`. -/
theorem hasNoConsecZeros_replicate_zero_append_cons_one {k t : ℕ} (ht : t < k)
    {u : List (Fin 2)} :
    HasNoConsecZeros k (List.replicate t (0 : Fin 2) ++ 1 :: u) ↔ HasNoConsecZeros k u := by
  rw [hasNoConsecZeros_iff, hasNoConsecZeros_iff]
  refine and_congr_right fun _ ↦ ?_
  have hlen : (List.replicate t (0 : Fin 2) ++ 1 :: u).length = t + 1 + u.length := by
    simp [List.length_append, List.length_replicate, Nat.add_assoc, Nat.add_comm]
  constructor
  · intro h i hi
    obtain ⟨j, hj, hjlen, hval⟩ := h (t + 1 + i) (by rw [hlen]; omega)
    have hij : i + j < u.length := by rw [hlen] at hjlen; omega
    refine ⟨j, hj, hij, ?_⟩
    rw [List.getElem_append_right (by simp; omega)] at hval
    have hidx : t + 1 + i + j - t = (i + j) + 1 := by omega
    simp only [List.length_replicate, hidx, List.getElem_cons_succ] at hval
    exact hval
  · intro h i hi
    by_cases hit : i ≤ t
    · refine ⟨t - i, by omega, by rw [hlen]; omega, ?_⟩
      have hidx : i + (t - i) = t := Nat.add_sub_of_le hit
      simp [hidx]
    · obtain ⟨j, hj, hjlen, hval⟩ := h (i - (t + 1)) (by rw [hlen] at hi; omega)
      refine ⟨j, hj, by rw [hlen]; omega, ?_⟩
      rw [List.getElem_append_right (by simp; omega)]
      have hidx : i + j - t = (i - (t + 1) + j) + 1 := by omega
      simp only [List.length_replicate, hidx, List.getElem_cons_succ]
      exact hval

/-- Interleaving of two lists `u` (placed at even indices) and `v` (placed at odd indices),
used when `v.length ≤ u.length ≤ v.length + 1`. -/
def interleave {α : Type*} : List α → List α → List α
  | [], _ => []
  | a :: _, [] => [a]
  | a :: u, b :: v => a :: b :: interleave u v

/-- Sublist of elements at even indices (`0, 2, 4, ...`). -/
def evenSublist {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evenSublist t

/-- Sublist of elements at odd indices (`1, 3, 5, ...`). -/
def oddSublist {α : Type*} : List α → List α
  | [] => []
  | [_] => []
  | _ :: b :: t => b :: oddSublist t

/-- Interleaving with empty left list returns `[]`. -/
@[simp, grind =]
theorem interleave_nil_left {α : Type*} (v : List α) : interleave [] v = [] := by
  cases v <;> rfl

/-- Interleaving a nonempty list with `[]` retains only the head element. -/
@[simp, grind =]
theorem interleave_cons_nil {α : Type*} (a : α) (u : List α) :
    interleave (a :: u) [] = [a] := by
  rfl

/-- Cons reduction for `interleave`. -/
@[simp, grind =]
theorem interleave_cons_cons {α : Type*} (a b : α) (u v : List α) :
    interleave (a :: u) (b :: v) = a :: b :: interleave u v := by
  rfl

/-- `evenSublist [] = []`. -/
@[simp, grind =]
theorem evenSublist_nil {α : Type*} : evenSublist ([] : List α) = [] := by rfl

/-- `evenSublist [a] = [a]`. -/
@[simp, grind =]
theorem evenSublist_singleton {α : Type*} (a : α) : evenSublist [a] = [a] := by rfl

/-- Cons-pair reduction for `evenSublist`. -/
@[simp, grind =]
theorem evenSublist_cons_cons {α : Type*} (a b : α) (t : List α) :
    evenSublist (a :: b :: t) = a :: evenSublist t := by
  rfl

/-- `oddSublist [] = []`. -/
@[simp, grind =]
theorem oddSublist_nil {α : Type*} : oddSublist ([] : List α) = [] := by rfl

/-- `oddSublist [a] = []`. -/
@[simp, grind =]
theorem oddSublist_singleton {α : Type*} (a : α) : oddSublist [a] = [] := by rfl

/-- Cons-pair reduction for `oddSublist`. -/
@[simp, grind =]
theorem oddSublist_cons_cons {α : Type*} (a b : α) (t : List α) :
    oddSublist (a :: b :: t) = b :: oddSublist t := by
  rfl

/-- Length of `evenSublist w` is `(w.length + 1) / 2`. -/
@[simp]
theorem evenSublist_length {α : Type*} (w : List α) :
    (evenSublist w).length = (w.length + 1) / 2 := by
  match w with
  | [] => simp
  | [_] => simp
  | _ :: _ :: t =>
    simp only [evenSublist_cons_cons, List.length_cons, evenSublist_length t]
    omega

/-- Length of `oddSublist w` is `w.length / 2`. -/
@[simp]
theorem oddSublist_length {α : Type*} (w : List α) :
    (oddSublist w).length = w.length / 2 := by
  match w with
  | [] => simp
  | [_] => simp
  | _ :: _ :: t =>
    simp only [oddSublist_cons_cons, List.length_cons, oddSublist_length t]
    omega

/-- Element `k` of `evenSublist w` equals `w[2 * k]`. -/
theorem evenSublist_getElem {α : Type*} (w : List α) (k : ℕ) (hk : 2 * k < w.length) :
    (evenSublist w)[k]'(by rw [evenSublist_length]; omega) = w[2 * k]'hk := by
  match w, k with
  | [], _ => simp at hk
  | [a], 0 => simp
  | [a], k + 1 => simp at hk
  | a :: b :: t, 0 => simp
  | a :: b :: t, k + 1 =>
    simp only [evenSublist_cons_cons, List.getElem_cons_succ]
    have ht : 2 * k < t.length := by simp at hk; omega
    simpa [Nat.mul_add, Nat.add_assoc] using evenSublist_getElem t k ht

/-- Element `k` of `oddSublist w` equals `w[2 * k + 1]`. -/
theorem oddSublist_getElem {α : Type*} (w : List α) (k : ℕ) (hk : 2 * k + 1 < w.length) :
    (oddSublist w)[k]'(by rw [oddSublist_length]; omega) = w[2 * k + 1]'hk := by
  match w, k with
  | [], _ => simp at hk
  | [_], _ => simp at hk
  | a :: b :: t, 0 => simp
  | a :: b :: t, k + 1 =>
    simp only [oddSublist_cons_cons, List.getElem_cons_succ]
    have ht : 2 * k + 1 < t.length := by simp at hk; omega
    simpa [Nat.mul_add, Nat.add_assoc] using oddSublist_getElem t k ht

/-- Reconstructing a list by interleaving its even and odd sublists. -/
@[simp]
theorem interleave_evenSublist_oddSublist {α : Type*} (w : List α) :
    interleave (evenSublist w) (oddSublist w) = w := by
  match w with
  | [] => rfl
  | [_] => rfl
  | a :: b :: t =>
    simp [interleave_cons_cons, evenSublist_cons_cons, oddSublist_cons_cons,
      interleave_evenSublist_oddSublist t]

/-- Length of `interleave u v` when `v.length ≤ u.length ≤ v.length + 1`. -/
theorem interleave_length {α : Type*} {u v : List α} (h1 : v.length ≤ u.length)
    (h2 : u.length ≤ v.length + 1) :
    (interleave u v).length = u.length + v.length := by
  match u, v with
  | [], [] => simp
  | [], _ :: _ => simp at h1
  | [a], [] => simp
  | _ :: _ :: _, [] => simp at h2
  | a :: u', b :: v' =>
    simp only [interleave_cons_cons, List.length_cons]
    have ih := interleave_length (u := u') (v := v') (by simp at h1; omega) (by simp at h2; omega)
    omega

/-- Left projection `evenSublist (interleave u v) = u` under compatible lengths. -/
theorem evenSublist_interleave {α : Type*} {u v : List α} (h1 : v.length ≤ u.length)
    (h2 : u.length ≤ v.length + 1) :
    evenSublist (interleave u v) = u := by
  match u, v with
  | [], [] => rfl
  | [], _ :: _ => simp at h1
  | [a], [] => rfl
  | _ :: _ :: _, [] => simp at h2
  | a :: u', b :: v' =>
    simp only [interleave_cons_cons, evenSublist_cons_cons]
    rw [evenSublist_interleave (by simp at h1; omega) (by simp at h2; omega)]

/-- Right projection `oddSublist (interleave u v) = v` under compatible lengths. -/
theorem oddSublist_interleave {α : Type*} {u v : List α} (h1 : v.length ≤ u.length)
    (h2 : u.length ≤ v.length + 1) :
    oddSublist (interleave u v) = v := by
  match u, v with
  | [], [] => rfl
  | [], _ :: _ => simp at h1
  | [a], [] => rfl
  | _ :: _ :: _, [] => simp at h2
  | a :: u', b :: v' =>
    simp only [interleave_cons_cons, oddSublist_cons_cons]
    rw [oddSublist_interleave (by simp at h1; omega) (by simp at h2; omega)]

private lemma even_indices_in_window (r m : ℕ) (hm : 1 ≤ m) :
    ∃ n : ℕ, ∀ j < m, 2 * (n + j) ∈ Finset.Icc r (r + (2 * m - 1)) := by
  refine ⟨(r + 1) / 2, fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private lemma odd_indices_in_window (r m : ℕ) (hm : 1 ≤ m) :
    ∃ n : ℕ, ∀ j < m, 2 * (n + j) + 1 ∈ Finset.Icc r (r + (2 * m - 1)) := by
  refine ⟨r / 2, fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- For any `m ≥ 1`, an infinite binary sequence `a : ℕ → Fin 2` containing at least one `1` is a
`(2 * m - 1, ∞)`-sequence if and only if neither its even-indexed subsequence nor its odd-indexed
subsequence contains `m` consecutive zeros. -/
theorem isMInftySeq_odd_binary_iff {m : ℕ} (hm : 1 ≤ m) {a : ℕ → Fin 2}
    (hone : ∃ n : ℕ, a n = 1) :
    IsMInftySeq (2 * m - 1) (fun n ↦ ((a n : ℕ) : ℝ)) ↔
      (∀ n : ℕ, ∃ j < m, a (2 * (n + j)) = 1) ∧
      (∀ n : ℕ, ∃ j < m, a (2 * (n + j) + 1) = 1) := by
  constructor
  · intro ha
    obtain ⟨n₀, hn₀⟩ := hone
    have hm' : 1 ≤ 2 * m - 1 := by omega
    have hmax : evenWindowMax (fun n ↦ ((a n : ℕ) : ℝ)) 0 (2 * m - 1) hm' = 1 := by
      apply le_antisymm
      · rw [evenWindowMax_le_iff]
        intro k _ _
        have : (a k : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (a k).isLt
        exact_mod_cast this
      · have hle := ha.le_windowMax_zero hm' n₀
        simpa [hn₀] using hle
    constructor
    · intro n
      obtain ⟨k₁, hk₁, _, _, hke₁, _, hk₁eq, _⟩ := ha.attains_twice hm' (2 * n)
      rw [hmax] at hk₁eq
      rw [Finset.mem_Icc] at hk₁
      rcases hke₁ with ⟨t, ht⟩
      refine ⟨t - n, by omega, ?_⟩
      have hkt : k₁ = 2 * (n + (t - n)) := by omega
      rw [← hkt]
      exact Fin.ext (by exact_mod_cast hk₁eq)
    · intro n
      obtain ⟨_, _, k₂, hk₂, _, hko₂, _, hk₂eq⟩ := ha.attains_twice hm' (2 * n)
      rw [hmax] at hk₂eq
      rw [Finset.mem_Icc] at hk₂
      rcases hko₂ with ⟨t, ht⟩
      refine ⟨t - n, by omega, ?_⟩
      have hkt : k₂ = 2 * (n + (t - n)) + 1 := by omega
      rw [← hkt]
      exact Fin.ext (by exact_mod_cast hk₂eq)
  · rintro ⟨heven, hodd⟩
    rw [isMInftySeq_iff]
    refine ⟨by omega, fun r ↦ ?_⟩
    obtain ⟨ne, hne⟩ := even_indices_in_window r m hm
    obtain ⟨no, hno⟩ := odd_indices_in_window r m hm
    obtain ⟨je, hje, hae⟩ := heven ne
    obtain ⟨jo, hjo, hao⟩ := hodd no
    have hle1 : ∀ t : ℕ, ((a t : ℕ) : ℝ) ≤ 1 := fun t ↦ by
      have : (a t : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (a t).isLt
      exact_mod_cast this
    constructor
    · intro k _ _
      refine ⟨2 * (no + jo) + 1, hno jo hjo, ⟨no + jo, by omega⟩, ?_⟩
      simpa [hao] using hle1 k
    · intro j _ _
      refine ⟨2 * (ne + je), hne je hje, ⟨ne + je, by omega⟩, ?_⟩
      simpa [hae] using hle1 j

/-- A binary sequence `a : ℕ → Fin 2` with at least one `1` is a `(3, ∞)`-sequence if and only
if neither its even-indexed nor its odd-indexed subsequence has two consecutive zeros. -/
theorem isMInftySeq_three_binary_iff {a : ℕ → Fin 2} (hone : ∃ n : ℕ, a n = 1) :
    IsMInftySeq 3 (fun n ↦ ((a n : ℕ) : ℝ)) ↔
      (∀ n : ℕ, a (2 * n) = 1 ∨ a (2 * (n + 1)) = 1) ∧
      (∀ n : ℕ, a (2 * n + 1) = 1 ∨ a (2 * (n + 1) + 1) = 1) := by
  have h := isMInftySeq_odd_binary_iff (m := 2) (by omega) hone
  rw [show 2 * 2 - 1 = 3 by rfl] at h
  refine h.trans (and_congr ?_ ?_)
  · refine forall_congr' fun n ↦ ⟨fun ⟨j, hj, hval⟩ ↦ ?_, fun h01 ↦ ?_⟩
    · rcases j with _ | _ | _
      · left; simpa using hval
      · right; simpa using hval
      · omega
    · rcases h01 with h0 | h1
      · exact ⟨0, by omega, by simpa using h0⟩
      · exact ⟨1, by omega, h1⟩
  · refine forall_congr' fun n ↦ ⟨fun ⟨j, hj, hval⟩ ↦ ?_, fun h01 ↦ ?_⟩
    · rcases j with _ | _ | _
      · left; simpa using hval
      · right; simpa using hval
      · omega
    · rcases h01 with h0 | h1
      · exact ⟨0, by omega, by simpa using h0⟩
      · exact ⟨1, by omega, h1⟩

/-- Monotonicity of finite `(m, ∞)`-words in `m`: every finite `(m, ∞)`-word is a finite
`(m + 1, ∞)`-word. -/
theorem IsFiniteMInftyWord.succ {m : ℕ} {w : List (Fin 2)} (hw : IsFiniteMInftyWord m w) :
    IsFiniteMInftyWord (m + 1) w := by
  rw [isFiniteMInftyWord_iff] at hw ⊢
  refine ⟨by omega, fun r hr ↦ ⟨fun k hrk hkm hke hk hkval ↦ ?_, fun j hrj hjm hjo hj hjval ↦ ?_⟩⟩
  · by_cases hkm' : k ≤ r + m
    · obtain ⟨j, hrj, hjm, hjo, hj, hjval⟩ := (hw.2 r (by omega)).1 k hrk hkm' hke hk hkval
      exact ⟨j, hrj, by omega, hjo, hj, hjval⟩
    · have hk_eq : k = r + (m + 1) := by omega
      obtain ⟨j, hrj, hjm, hjo, hj, hjval⟩ :=
        (hw.2 (r + 1) (by omega)).1 k (by omega) (by omega) hke hk hkval
      exact ⟨j, by omega, by omega, hjo, hj, hjval⟩
  · by_cases hjm' : j ≤ r + m
    · obtain ⟨k, hrk, hkm, hke, hk, hkval⟩ := (hw.2 r (by omega)).2 j hrj hjm' hjo hj hjval
      exact ⟨k, hrk, by omega, hke, hk, hkval⟩
    · have hj_eq : j = r + (m + 1) := by omega
      obtain ⟨k, hrk, hkm, hke, hk, hkval⟩ :=
        (hw.2 (r + 1) (by omega)).2 j (by omega) (by omega) hjo hj hjval
      exact ⟨k, by omega, by omega, hke, hk, hkval⟩

private lemma finiteMInftyWord_window_has_one {m : ℕ} (hm : 1 ≤ m) {w : List (Fin 2)}
    (hw : IsFiniteMInftyWord (2 * m - 1) w) (hone : (1 : Fin 2) ∈ w)
    (r : ℕ) (hr : r + (2 * m - 1) < w.length) :
    (∃ k : ℕ, r ≤ k ∧ k ≤ r + (2 * m - 1) ∧ Even k ∧ ∃ hk : k < w.length, w[k] = 1) ∧
    (∃ j : ℕ, r ≤ j ∧ j ≤ r + (2 * m - 1) ∧ Odd j ∧ ∃ hj : j < w.length, w[j] = 1) := by
  have hwin : ∀ s : ℕ, s + (2 * m - 1) < w.length →
      (∃ i : ℕ, s ≤ i ∧ i ≤ s + (2 * m - 1) ∧ ∃ hi : i < w.length, w[i] = 1) →
      (∃ k : ℕ, s ≤ k ∧ k ≤ s + (2 * m - 1) ∧ Even k ∧ ∃ hk : k < w.length, w[k] = 1) ∧
      (∃ j : ℕ, s ≤ j ∧ j ≤ s + (2 * m - 1) ∧ Odd j ∧ ∃ hj : j < w.length, w[j] = 1) := by
    intro s hs ⟨i, hsi, his, hi, hval⟩
    have hspec := (isFiniteMInftyWord_iff.mp hw).2 s hs
    rcases Nat.even_or_odd i with hie | hio
    · obtain ⟨j, hsj, hjs, hjo, hj, hjval⟩ := hspec.1 i hsi his hie hi hval
      exact ⟨⟨i, hsi, his, hie, hi, hval⟩, ⟨j, hsj, hjs, hjo, hj, hjval⟩⟩
    · obtain ⟨k, hsk, hks, hke, hk, hkval⟩ := hspec.2 i hsi his hio hi hval
      exact ⟨⟨k, hsk, hks, hke, hk, hkval⟩, ⟨i, hsi, his, hio, hi, hval⟩⟩
  have hstep_right : ∀ s : ℕ, s + 1 + (2 * m - 1) < w.length →
      (∃ i : ℕ, s ≤ i ∧ i ≤ s + (2 * m - 1) ∧ ∃ hi : i < w.length, w[i] = 1) →
      (∃ i : ℕ, s + 1 ≤ i ∧ i ≤ s + 1 + (2 * m - 1) ∧ ∃ hi : i < w.length, w[i] = 1) := by
    intro s hs hex
    obtain ⟨⟨k, hsk, hks, hke, hk, hkval⟩, ⟨j, hsj, hjs, hjo, hj, hjval⟩⟩ := hwin s (by omega) hex
    by_cases hks' : s + 1 ≤ k
    · exact ⟨k, hks', by omega, hk, hkval⟩
    · have hj_ne : j ≠ s := by
        intro h
        have : Even j := h ▸ (show k = s by omega) ▸ hke
        exact Nat.not_odd_iff_even.mpr this hjo
      exact ⟨j, by omega, by omega, hj, hjval⟩
  have hstep_left : ∀ s : ℕ, s + 1 + (2 * m - 1) < w.length →
      (∃ i : ℕ, s + 1 ≤ i ∧ i ≤ s + 1 + (2 * m - 1) ∧ ∃ hi : i < w.length, w[i] = 1) →
      (∃ i : ℕ, s ≤ i ∧ i ≤ s + (2 * m - 1) ∧ ∃ hi : i < w.length, w[i] = 1) := by
    intro s hs hex
    obtain ⟨⟨k, hsk, hks, hke, hk, hkval⟩, ⟨j, hsj, hjs, hjo, hj, hjval⟩⟩ := hwin (s + 1) hs hex
    by_cases hks' : k ≤ s + (2 * m - 1)
    · exact ⟨k, by omega, hks', hk, hkval⟩
    · have hj_ne : j ≠ s + 1 + (2 * m - 1) := by
        intro h
        have : Even j := h ▸ (show k = s + 1 + (2 * m - 1) by omega) ▸ hke
        exact Nat.not_odd_iff_even.mpr this hjo
      exact ⟨j, by omega, by omega, hj, hjval⟩
  have hprop : ∀ s₁ s₂ : ℕ, s₁ + (2 * m - 1) < w.length → s₂ + (2 * m - 1) < w.length →
      (∃ i : ℕ, s₁ ≤ i ∧ i ≤ s₁ + (2 * m - 1) ∧ ∃ hi : i < w.length, w[i] = 1) →
      (∃ i : ℕ, s₂ ≤ i ∧ i ≤ s₂ + (2 * m - 1) ∧ ∃ hi : i < w.length, w[i] = 1) := by
    intro s₁ s₂ hs₁ hs₂ hex
    rcases le_total s₁ s₂ with hle | hle
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => simpa using hex
      | succ d ih =>
        have hs₂' : s₁ + d + 1 + (2 * m - 1) < w.length := by omega
        exact hstep_right (s₁ + d) hs₂' (ih (by omega))
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => simpa using hex
      | succ d ih =>
        have hs₁' : s₂ + d + 1 + (2 * m - 1) < w.length := by omega
        have hex' : ∃ i : ℕ, s₂ + d + 1 ≤ i ∧ i ≤ s₂ + d + 1 + (2 * m - 1) ∧
            ∃ hi : i < w.length, w[i] = 1 := by
          simpa [Nat.add_assoc] using hex
        exact ih (by omega) (hstep_left (s₂ + d) hs₁' hex')
  obtain ⟨i₀, hi₀, hi₀val⟩ := (mem_one_iff_exists_getElem w).mp hone
  let s₀ : ℕ := min i₀ (w.length - 2 * m)
  have hs₀_len : s₀ + (2 * m - 1) < w.length := by omega
  have hs₀_hex : ∃ i : ℕ, s₀ ≤ i ∧ i ≤ s₀ + (2 * m - 1) ∧ ∃ hi : i < w.length, w[i] = 1 :=
    ⟨i₀, by omega, by omega, hi₀, hi₀val⟩
  exact hwin r hr (hprop s₀ r hs₀_len hr hs₀_hex)

/-- For `2 * m ≤ w.length` (`1 ≤ m`), a finite binary word `w` is a finite `(2 * m - 1, ∞)`-word
containing at least one `1` if and only if both `evenSublist w` and `oddSublist w` contain no `m`
consecutive zeros. -/
theorem isFiniteMInftyWord_odd_iff_noConsecZeros {m : ℕ} (hm : 1 ≤ m) {w : List (Fin 2)}
    (hlen : 2 * m ≤ w.length) :
    (IsFiniteMInftyWord (2 * m - 1) w ∧ (1 : Fin 2) ∈ w) ↔
      HasNoConsecZeros m (evenSublist w) ∧ HasNoConsecZeros m (oddSublist w) := by
  constructor
  · rintro ⟨hw, hone⟩
    refine ⟨?_, ?_⟩
    · rw [hasNoConsecZeros_iff]
      refine ⟨hm, fun i hi ↦ ?_⟩
      rw [evenSublist_length] at hi
      have h2m : 2 * i + 2 * m - 2 < w.length := by omega
      by_cases hright : 2 * i + (2 * m - 1) < w.length
      · obtain ⟨⟨k, hrk, hkm, hke, hk, hkval⟩, _⟩ :=
          finiteMInftyWord_window_has_one hm hw hone (2 * i) hright
        rcases hke with ⟨t, ht⟩
        refine ⟨t - i, by omega, by rw [evenSublist_length]; omega, ?_⟩
        rw [evenSublist_getElem w (i + (t - i)) (by omega)]
        have hkt : 2 * (i + (t - i)) = k := by omega
        simpa [hkt] using hkval
      · have hi_pos : 1 ≤ i := by omega
        have hleft : (2 * i - 1) + (2 * m - 1) < w.length := by omega
        obtain ⟨⟨k, hrk, hkm, hke, hk, hkval⟩, _⟩ :=
          finiteMInftyWord_window_has_one hm hw hone (2 * i - 1) hleft
        rcases hke with ⟨t, ht⟩
        refine ⟨t - i, by omega, by rw [evenSublist_length]; omega, ?_⟩
        rw [evenSublist_getElem w (i + (t - i)) (by omega)]
        have hkt : 2 * (i + (t - i)) = k := by omega
        simpa [hkt] using hkval
    · rw [hasNoConsecZeros_iff]
      refine ⟨hm, fun i hi ↦ ?_⟩
      rw [oddSublist_length] at hi
      have hright : 2 * i + (2 * m - 1) < w.length := by omega
      obtain ⟨_, ⟨j, hrj, hjm, hjo, hj, hjval⟩⟩ :=
        finiteMInftyWord_window_has_one hm hw hone (2 * i) hright
      rcases hjo with ⟨t, ht⟩
      refine ⟨t - i, by omega, by rw [oddSublist_length]; omega, ?_⟩
      rw [oddSublist_getElem w (i + (t - i)) (by omega)]
      have hjt : 2 * (i + (t - i)) + 1 = j := by omega
      simpa [hjt] using hjval
  · rintro ⟨heven, hodd⟩
    rw [hasNoConsecZeros_iff] at heven hodd
    have hwin : ∀ r : ℕ, r + (2 * m - 1) < w.length →
        (∃ k : ℕ, r ≤ k ∧ k ≤ r + (2 * m - 1) ∧ Even k ∧ ∃ hk : k < w.length, w[k] = 1) ∧
        (∃ j : ℕ, r ≤ j ∧ j ≤ r + (2 * m - 1) ∧ Odd j ∧ ∃ hj : j < w.length, w[j] = 1) := by
      intro r hr
      constructor
      · have he := heven.2 ((r + 1) / 2) (by rw [evenSublist_length]; omega)
        obtain ⟨j, hj, hjlen, hjval⟩ := he
        rw [evenSublist_getElem w ((r + 1) / 2 + j) (by rw [evenSublist_length] at hjlen; omega)]
          at hjval
        exact ⟨2 * ((r + 1) / 2 + j), by omega, by omega, ⟨(r + 1) / 2 + j, by omega⟩,
          by omega, hjval⟩
      · have ho := hodd.2 (r / 2) (by rw [oddSublist_length]; omega)
        obtain ⟨j, hj, hjlen, hjval⟩ := ho
        rw [oddSublist_getElem w (r / 2 + j) (by rw [oddSublist_length] at hjlen; omega)] at hjval
        exact ⟨2 * (r / 2 + j) + 1, by omega, by omega, ⟨r / 2 + j, by omega⟩,
          by omega, hjval⟩
    constructor
    · rw [isFiniteMInftyWord_iff]
      refine ⟨by omega, fun r hr ↦ ?_⟩
      obtain ⟨he, ho⟩ := hwin r hr
      exact ⟨fun _ _ _ _ _ _ ↦ ho, fun _ _ _ _ _ _ ↦ he⟩
    · obtain ⟨⟨k, _, _, _, hk, hkval⟩, _⟩ := hwin 0 (by omega)
      exact (mem_one_iff_exists_getElem w).mpr ⟨k, hk, hkval⟩

/-- For `4 ≤ w.length`, `w` is a finite `(3, ∞)`-word with at least one `1` if and only if
neither `evenSublist w` nor `oddSublist w` contains two consecutive zeros. -/
theorem isFiniteMInftyWord_three_iff_noConsecZeros {w : List (Fin 2)} (hlen : 4 ≤ w.length) :
    (IsFiniteMInftyWord 3 w ∧ (1 : Fin 2) ∈ w) ↔
      HasNoConsecZeros 2 (evenSublist w) ∧ HasNoConsecZeros 2 (oddSublist w) := by
  simpa using isFiniteMInftyWord_odd_iff_noConsecZeros (m := 2) (by omega) hlen

/-- Interleaving any two `m`-consecutive-zero-free words of compatible lengths (`v.length ≤
u.length ≤ v.length + 1`) yields both a finite `(2 * m - 1, ∞)`-word and a finite
`(2 * m, ∞)`-word. -/
theorem hasNoConsecZeros_interleave_to_isFiniteMInftyWord {m : ℕ} {u v : List (Fin 2)}
    (hu : HasNoConsecZeros m u) (hv : HasNoConsecZeros m v)
    (h1 : v.length ≤ u.length) (h2 : u.length ≤ v.length + 1) :
    IsFiniteMInftyWord (2 * m - 1) (interleave u v) ∧
      IsFiniteMInftyWord (2 * m) (interleave u v) := by
  have hm : 1 ≤ m := hu.1
  have hodd : IsFiniteMInftyWord (2 * m - 1) (interleave u v) := by
    by_cases hlen : 2 * m ≤ (interleave u v).length
    · have hsub : HasNoConsecZeros m (evenSublist (interleave u v)) ∧
          HasNoConsecZeros m (oddSublist (interleave u v)) := by
        rw [evenSublist_interleave h1 h2, oddSublist_interleave h1 h2]
        exact ⟨hu, hv⟩
      exact ((isFiniteMInftyWord_odd_iff_noConsecZeros hm hlen).mpr hsub).1
    · rw [isFiniteMInftyWord_iff]
      exact ⟨by omega, fun r hr ↦ False.elim (by omega)⟩
  refine ⟨hodd, ?_⟩
  rw [show 2 * m = (2 * m - 1) + 1 by omega]
  exact hodd.succ

/-- A finite binary word `w` (of arbitrary length) extends to an infinite `(2 * m - 1, ∞)`
binary sequence containing `1` if and only if `evenSublist w` and `oddSublist w` both have no `m`
consecutive zeros. -/
theorem exists_isMInftySeq_extension_iff_noConsecZeros {m : ℕ} (hm : 1 ≤ m) (w : List (Fin 2)) :
    (∃ a : ℕ → Fin 2, IsMInftySeq (2 * m - 1) (fun n ↦ ((a n : ℕ) : ℝ)) ∧
      (∃ n : ℕ, a n = 1) ∧ ∀ (i : ℕ) (hi : i < w.length), a i = w[i]) ↔
      HasNoConsecZeros m (evenSublist w) ∧ HasNoConsecZeros m (oddSublist w) := by
  constructor
  · rintro ⟨a, ha, hone, hpref⟩
    have ha' := (isMInftySeq_odd_binary_iff hm hone).mp ha
    rw [hasNoConsecZeros_iff, hasNoConsecZeros_iff]
    refine ⟨⟨hm, fun i hi ↦ ?_⟩, ⟨hm, fun i hi ↦ ?_⟩⟩
    · rw [evenSublist_length] at hi
      obtain ⟨j, hj, hval⟩ := ha'.1 i
      refine ⟨j, hj, by rw [evenSublist_length]; omega, ?_⟩
      have hlen : 2 * (i + j) < w.length := by omega
      rw [evenSublist_getElem w (i + j) hlen, ← hpref (2 * (i + j)) hlen]
      exact hval
    · rw [oddSublist_length] at hi
      obtain ⟨j, hj, hval⟩ := ha'.2 i
      refine ⟨j, hj, by rw [oddSublist_length]; omega, ?_⟩
      have hlen : 2 * (i + j) + 1 < w.length := by omega
      rw [oddSublist_getElem w (i + j) hlen, ← hpref (2 * (i + j) + 1) hlen]
      exact hval
  · rintro ⟨heven, hodd⟩
    let a : ℕ → Fin 2 := fun n ↦ if h : n < w.length then w[n] else 1
    refine ⟨a, ?_, ⟨w.length, by simp [a]⟩, fun i hi ↦ by simp [a, hi]⟩
    rw [isMInftySeq_odd_binary_iff hm ⟨w.length, by simp [a]⟩]
    rw [hasNoConsecZeros_iff] at heven hodd
    constructor
    · intro n
      by_cases htail : w.length ≤ 2 * (n + (m - 1))
      · refine ⟨m - 1, by omega, ?_⟩
        simp [a, show ¬ 2 * (n + (m - 1)) < w.length by omega]
      · obtain ⟨j, hj, hjlen, hval⟩ :=
          heven.2 n (by rw [evenSublist_length]; omega)
        refine ⟨j, hj, ?_⟩
        have hlen : 2 * (n + j) < w.length := by rw [evenSublist_length] at hjlen; omega
        rw [evenSublist_getElem w (n + j) hlen] at hval
        simpa [a, hlen] using hval
    · intro n
      by_cases htail : w.length ≤ 2 * (n + (m - 1)) + 1
      · refine ⟨m - 1, by omega, ?_⟩
        simp [a, show ¬ 2 * (n + (m - 1)) + 1 < w.length by omega]
      · obtain ⟨j, hj, hjlen, hval⟩ :=
          hodd.2 n (by rw [oddSublist_length]; omega)
        refine ⟨j, hj, ?_⟩
        have hlen : 2 * (n + j) + 1 < w.length := by rw [oddSublist_length] at hjlen; omega
        rw [oddSublist_getElem w (n + j) hlen] at hval
        simpa [a, hlen] using hval

private def firstOneIdx : List (Fin 2) → ℕ
  | [] => 0
  | x :: l => if x = 1 then 0 else firstOneIdx l + 1

private lemma firstOneIdx_lt_of_exists {k : ℕ} {l : List (Fin 2)}
    (h : ∃ j < k, ∃ hj : j < l.length, l[j] = 1) :
    firstOneIdx l < k ∧ firstOneIdx l < l.length := by
  induction l generalizing k with
  | nil =>
    obtain ⟨_, _, hj, _⟩ := h
    simp at hj
  | cons x t ih =>
    by_cases hx : x = 1
    · simp only [firstOneIdx, hx, ↓reduceIte, List.length_cons]
      obtain ⟨j, hjk, _⟩ := h
      exact ⟨by omega, by omega⟩
    · simp only [firstOneIdx, hx, ↓reduceIte, List.length_cons]
      obtain ⟨j, hjk, hjlen, hjval⟩ := h
      rcases j with _ | j
      · exfalso; exact hx (by simpa using hjval)
      · have ih_res :=
          ih (k := k - 1) ⟨j, by omega, by simp at hjlen; omega, by simpa using hjval⟩
        exact ⟨by omega, by omega⟩

private lemma firstOneIdx_getElem {l : List (Fin 2)} (h : firstOneIdx l < l.length) :
    l[firstOneIdx l]'h = 1 := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    by_cases hx : x = 1
    · simp [firstOneIdx, hx]
    · simp only [firstOneIdx, hx, ↓reduceIte, List.length_cons] at h ⊢
      exact ih (by omega)

private lemma eq_replicate_zero_append_cons_one {l : List (Fin 2)}
    (h : firstOneIdx l < l.length) :
    l = List.replicate (firstOneIdx l) (0 : Fin 2) ++ 1 :: l.drop (firstOneIdx l + 1) := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    by_cases hx : x = 1
    · simp [firstOneIdx, hx]
    · have hx0 : x = 0 := by fin_cases x <;> simp_all
      simp only [firstOneIdx, hx, ↓reduceIte, List.length_cons] at h ⊢
      rw [List.replicate_succ, List.cons_append, hx0, List.drop_succ_cons]
      congr 1
      exact ih (by omega)

private lemma firstOneIdx_replicate_zero_append_cons_one (t : ℕ) (u : List (Fin 2)) :
    firstOneIdx (List.replicate t (0 : Fin 2) ++ 1 :: u) = t := by
  induction t with
  | zero => simp [firstOneIdx]
  | succ t ih => simp [List.replicate_succ, firstOneIdx, ih]

private lemma sigma_noConsecZeros_ext {k m : ℕ}
    {p q : Σ t : Fin k, { u : List.Vector (Fin 2) (m - (t.1 + 1)) // HasNoConsecZeros k u.1 }}
    (ht : p.1 = q.1) (hu : p.2.1.1 = q.2.1.1) : p = q := by
  rcases p with ⟨t₁, ⟨⟨u₁, hu₁⟩, hc₁⟩⟩
  rcases q with ⟨t₂, ⟨⟨u₂, hu₂⟩, hc₂⟩⟩
  dsimp at ht hu
  subst ht
  subst hu
  rfl

private def vectorNoConsecZerosCast {k a b : ℕ} (hab : a = b) :
    { w : List.Vector (Fin 2) a // HasNoConsecZeros k w.1 } ≃
      { w : List.Vector (Fin 2) b // HasNoConsecZeros k w.1 } where
  toFun w := ⟨⟨w.1.1, hab ▸ w.1.2⟩, w.2⟩
  invFun w := ⟨⟨w.1.1, hab.symm ▸ w.1.2⟩, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def vectorFiniteMInftyCast {m a b : ℕ} (hab : a = b) :
    { w : List.Vector (Fin 2) a // IsFiniteMInftyWord m w.1 ∧ (1 : Fin 2) ∈ w.1 } ≃
      { w : List.Vector (Fin 2) b // IsFiniteMInftyWord m w.1 ∧ (1 : Fin 2) ∈ w.1 } where
  toFun w := ⟨⟨w.1.1, hab ▸ w.1.2⟩, w.2⟩
  invFun w := ⟨⟨w.1.1, hab.symm ▸ w.1.2⟩, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Prefix decomposition equivalence for `k`-consecutive-zero-free words of length `n + k`,
partitioning by the position `t : Fin k` of the first `1`. -/
def noConsecZerosSuccEquiv (k n : ℕ) :
    { w : List.Vector (Fin 2) (n + k) // HasNoConsecZeros k w.1 } ≃
      Σ t : Fin k, { u : List.Vector (Fin 2) (n + k - (t.1 + 1)) // HasNoConsecZeros k u.1 } where
  toFun w :=
    have hex : ∃ j < k, ∃ hj : j < w.1.1.length, w.1.1[j] = 1 := by
      have hw := (hasNoConsecZeros_iff.mp w.2).2 0 (by simp [w.1.2])
      simpa using hw
    have hlt := firstOneIdx_lt_of_exists hex
    let t : Fin k := ⟨firstOneIdx w.1.1, hlt.1⟩
    let ulist : List (Fin 2) := w.1.1.drop (t.1 + 1)
    have hulen : ulist.length = n + k - (t.1 + 1) := by
      simp [ulist, w.1.2]
    ⟨t, ⟨⟨ulist, hulen⟩, w.2.drop (t.1 + 1)⟩⟩
  invFun p :=
    let t := p.1
    let u := p.2
    let wlist : List (Fin 2) := List.replicate t.1 (0 : Fin 2) ++ 1 :: u.1.1
    have hwlen : wlist.length = n + k := by
      simp [wlist, List.length_append, List.length_replicate, u.1.2]
      omega
    ⟨⟨wlist, hwlen⟩, (hasNoConsecZeros_replicate_zero_append_cons_one t.2).mpr u.2⟩
  left_inv w := by
    ext1
    apply Subtype.ext
    have hex : ∃ j < k, ∃ hj : j < w.1.1.length, w.1.1[j] = 1 := by
      have hw := (hasNoConsecZeros_iff.mp w.2).2 0 (by simp [w.1.2])
      simpa using hw
    exact (eq_replicate_zero_append_cons_one (firstOneIdx_lt_of_exists hex).2).symm
  right_inv p := by
    rcases p with ⟨t, ⟨⟨u, hu⟩, huc⟩⟩
    have ht_eq : firstOneIdx (List.replicate t.1 (0 : Fin 2) ++ 1 :: u) = t.1 :=
      firstOneIdx_replicate_zero_append_cons_one t.1 u
    refine sigma_noConsecZeros_ext (Fin.ext ht_eq) ?_
    dsimp only
    rw [ht_eq]
    have hsplit : List.replicate t.1 (0 : Fin 2) ++ 1 :: u =
        (List.replicate t.1 (0 : Fin 2) ++ [1]) ++ u := by simp
    rw [hsplit, List.drop_left' (by simp)]

/-- Cardinality of `2`-consecutive-zero-free binary words of length `n` equals `Nat.fib (n + 2)`
(matching `F_{-1} = F_0 = 1, F_1 = 2, F_2 = 3, ...`). -/
theorem card_noConsecZeros_two (n : ℕ) :
    Fintype.card { w : List.Vector (Fin 2) n // HasNoConsecZeros 2 w.1 } = Nat.fib (n + 2) := by
  have hrec : ∀ m : ℕ,
      Fintype.card { w : List.Vector (Fin 2) (m + 2) // HasNoConsecZeros 2 w.1 } =
        Fintype.card { w : List.Vector (Fin 2) (m + 1) // HasNoConsecZeros 2 w.1 } +
          Fintype.card { w : List.Vector (Fin 2) m // HasNoConsecZeros 2 w.1 } := by
    intro m
    rw [Fintype.card_congr (noConsecZerosSuccEquiv 2 m), Fintype.card_sigma, Fin.sum_univ_two]
    exact congrArg₂ (· + ·)
      (Fintype.card_congr (vectorNoConsecZerosCast (by simp)))
      (Fintype.card_congr (vectorNoConsecZerosCast (by simp)))
  have hbase0 : Fintype.card { w : List.Vector (Fin 2) 0 // HasNoConsecZeros 2 w.1 } =
      Nat.fib 2 := by
    have heq : { w : List.Vector (Fin 2) 0 // HasNoConsecZeros 2 w.1 } ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨List.Vector.nil, by simp [List.Vector.nil]⟩
        left_inv := fun ⟨⟨l, hl⟩, _⟩ ↦ by
          ext1; apply Subtype.ext; cases l with | nil => rfl | cons _ _ => simp at hl
        right_inv := fun () ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_unit, Nat.fib_two]
  have hbase1 : Fintype.card { w : List.Vector (Fin 2) 1 // HasNoConsecZeros 2 w.1 } =
      Nat.fib 3 := by
    have hpred : ∀ w : List.Vector (Fin 2) 1, HasNoConsecZeros 2 w.1 :=
      fun w ↦ hasNoConsecZeros_of_length_lt (by omega) (by rw [w.2]; omega)
    have heq : { w : List.Vector (Fin 2) 1 // HasNoConsecZeros 2 w.1 } ≃ Fin 2 :=
      { toFun := fun w ↦ w.1.1[0]'(by rw [w.1.2]; omega)
        invFun := fun b ↦ ⟨⟨[b], rfl⟩, hpred ⟨[b], rfl⟩⟩
        left_inv := fun ⟨⟨l, hl⟩, _⟩ ↦ by
          ext1; apply Subtype.ext
          match l with
          | [x] => rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_fin]
    norm_num [Nat.fib_add_two]
  have hboth : ∀ m : ℕ,
      Fintype.card { w : List.Vector (Fin 2) m // HasNoConsecZeros 2 w.1 } = Nat.fib (m + 2) ∧
      Fintype.card { w : List.Vector (Fin 2) (m + 1) // HasNoConsecZeros 2 w.1 } =
        Nat.fib (m + 3) := by
    intro m
    induction m with
    | zero => exact ⟨hbase0, hbase1⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec m, ih.2, ih.1, add_comm]
      have hfib : Nat.fib (m + 2) + Nat.fib (m + 3) = Nat.fib (m + 4) :=
        (Nat.fib_add_two (n := m + 2)).symm
      rw [hfib]
  exact (hboth n).1

/-- The Tribonacci sequence `G_n` counting `n`-bit binary words without `3` consecutive zeros:
`G 0 = 1`, `G 1 = 2`, `G 2 = 4`, and `G (n + 3) = G (n + 2) + G (n + 1) + G n`. -/
def tribonacciG : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | n + 3 => tribonacciG (n + 2) + tribonacciG (n + 1) + tribonacciG n

/-- Base value `tribonacciG 0 = 1`. -/
@[simp]
theorem tribonacciG_zero : tribonacciG 0 = 1 := by rfl

/-- Base value `tribonacciG 1 = 2`. -/
@[simp]
theorem tribonacciG_one : tribonacciG 1 = 2 := by rfl

/-- Base value `tribonacciG 2 = 4`. -/
@[simp]
theorem tribonacciG_two : tribonacciG 2 = 4 := by rfl

/-- Three-term Tribonacci recurrence `G (n + 3) = G (n + 2) + G (n + 1) + G n`. -/
theorem tribonacciG_add_three (n : ℕ) :
    tribonacciG (n + 3) = tribonacciG (n + 2) + tribonacciG (n + 1) + tribonacciG n := by
  rfl

/-- Cardinality of `3`-consecutive-zero-free binary words of length `n` equals `tribonacciG n`. -/
theorem card_noConsecZeros_three (n : ℕ) :
    Fintype.card { w : List.Vector (Fin 2) n // HasNoConsecZeros 3 w.1 } = tribonacciG n := by
  have hrec : ∀ m : ℕ,
      Fintype.card { w : List.Vector (Fin 2) (m + 3) // HasNoConsecZeros 3 w.1 } =
        Fintype.card { w : List.Vector (Fin 2) (m + 2) // HasNoConsecZeros 3 w.1 } +
          Fintype.card { w : List.Vector (Fin 2) (m + 1) // HasNoConsecZeros 3 w.1 } +
          Fintype.card { w : List.Vector (Fin 2) m // HasNoConsecZeros 3 w.1 } := by
    intro m
    rw [Fintype.card_congr (noConsecZerosSuccEquiv 3 m), Fintype.card_sigma, Fin.sum_univ_three]
    have h0 := Fintype.card_congr (vectorNoConsecZerosCast (k := 3)
      (show m + 3 - ((0 : Fin 3).1 + 1) = m + 2 by simp))
    have h1 := Fintype.card_congr (vectorNoConsecZerosCast (k := 3)
      (show m + 3 - ((1 : Fin 3).1 + 1) = m + 1 by simp))
    have h2 := Fintype.card_congr (vectorNoConsecZerosCast (k := 3)
      (show m + 3 - ((2 : Fin 3).1 + 1) = m by simp))
    rw [h0, h1, h2]
  have hbase0 : Fintype.card { w : List.Vector (Fin 2) 0 // HasNoConsecZeros 3 w.1 } =
      tribonacciG 0 := by
    have heq : { w : List.Vector (Fin 2) 0 // HasNoConsecZeros 3 w.1 } ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨List.Vector.nil, by simp [List.Vector.nil]⟩
        left_inv := fun ⟨⟨l, hl⟩, _⟩ ↦ by
          ext1; apply Subtype.ext; cases l with | nil => rfl | cons _ _ => simp at hl
        right_inv := fun () ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_unit, tribonacciG_zero]
  have hbase1 : Fintype.card { w : List.Vector (Fin 2) 1 // HasNoConsecZeros 3 w.1 } =
      tribonacciG 1 := by
    have hpred : ∀ w : List.Vector (Fin 2) 1, HasNoConsecZeros 3 w.1 :=
      fun w ↦ hasNoConsecZeros_of_length_lt (by omega) (by rw [w.2]; omega)
    have heq : { w : List.Vector (Fin 2) 1 // HasNoConsecZeros 3 w.1 } ≃ Fin 2 :=
      { toFun := fun w ↦ w.1.1[0]'(by rw [w.1.2]; omega)
        invFun := fun b ↦ ⟨⟨[b], rfl⟩, hpred ⟨[b], rfl⟩⟩
        left_inv := fun ⟨⟨l, hl⟩, _⟩ ↦ by
          ext1; apply Subtype.ext
          match l with
          | [x] => rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_fin, tribonacciG_one]
  have hbase2 : Fintype.card { w : List.Vector (Fin 2) 2 // HasNoConsecZeros 3 w.1 } =
      tribonacciG 2 := by
    have hpred : ∀ w : List.Vector (Fin 2) 2, HasNoConsecZeros 3 w.1 :=
      fun w ↦ hasNoConsecZeros_of_length_lt (by omega) (by rw [w.2]; omega)
    have heq : { w : List.Vector (Fin 2) 2 // HasNoConsecZeros 3 w.1 } ≃ Fin 2 × Fin 2 :=
      { toFun := fun w ↦ (w.1.1[0]'(by rw [w.1.2]; omega), w.1.1[1]'(by rw [w.1.2]; omega))
        invFun := fun p ↦ ⟨⟨[p.1, p.2], rfl⟩, hpred ⟨[p.1, p.2], rfl⟩⟩
        left_inv := fun ⟨⟨l, hl⟩, _⟩ ↦ by
          ext1; apply Subtype.ext
          match l with
          | [x, y] => rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_fin, tribonacciG_two]
  have htriple : ∀ m : ℕ,
      Fintype.card { w : List.Vector (Fin 2) m // HasNoConsecZeros 3 w.1 } = tribonacciG m ∧
      Fintype.card { w : List.Vector (Fin 2) (m + 1) // HasNoConsecZeros 3 w.1 } =
        tribonacciG (m + 1) ∧
      Fintype.card { w : List.Vector (Fin 2) (m + 2) // HasNoConsecZeros 3 w.1 } =
        tribonacciG (m + 2) := by
    intro m
    induction m with
    | zero => exact ⟨hbase0, hbase1, hbase2⟩
    | succ m ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      rw [hrec m, ih.2.2, ih.2.1, ih.1, tribonacciG_add_three]
  exact (htriple n).1

/-- Equivalence between length-`(a + b)` interleaved words (`b ≤ a ≤ b + 1`) whose even and
odd sublists have no `m` consecutive zeros and pairs of `m`-consecutive-zero-free words of
lengths `a` and `b`. -/
def interleaveNoConsecZerosEquiv {m a b : ℕ} (h1 : b ≤ a) (h2 : a ≤ b + 1) :
    { w : List.Vector (Fin 2) (a + b) //
        HasNoConsecZeros m (evenSublist w.1) ∧ HasNoConsecZeros m (oddSublist w.1) } ≃
      { u : List.Vector (Fin 2) a // HasNoConsecZeros m u.1 } ×
      { v : List.Vector (Fin 2) b // HasNoConsecZeros m v.1 } where
  toFun w :=
    have hel : (evenSublist w.1.1).length = a := by
      rw [evenSublist_length, w.1.2]; omega
    have hol : (oddSublist w.1.1).length = b := by
      rw [oddSublist_length, w.1.2]; omega
    (⟨⟨evenSublist w.1.1, hel⟩, w.2.1⟩, ⟨⟨oddSublist w.1.1, hol⟩, w.2.2⟩)
  invFun p :=
    have h1' : p.2.1.1.length ≤ p.1.1.1.length := by rw [p.1.1.2, p.2.1.2]; exact h1
    have h2' : p.1.1.1.length ≤ p.2.1.1.length + 1 := by rw [p.1.1.2, p.2.1.2]; exact h2
    have hlen : (interleave p.1.1.1 p.2.1.1).length = a + b := by
      rw [interleave_length h1' h2', p.1.1.2, p.2.1.2]
    ⟨⟨interleave p.1.1.1 p.2.1.1, hlen⟩,
      by rw [evenSublist_interleave h1' h2']; exact p.1.2,
      by rw [oddSublist_interleave h1' h2']; exact p.2.2⟩
  left_inv w := by
    ext1; apply Subtype.ext
    exact interleave_evenSublist_oddSublist w.1.1
  right_inv p := by
    rcases p with ⟨⟨⟨u, hu⟩, huc⟩, ⟨⟨v, hv⟩, hvc⟩⟩
    have h1' : v.length ≤ u.length := by rw [hu, hv]; exact h1
    have h2' : u.length ≤ v.length + 1 := by rw [hu, hv]; exact h2
    ext <;> simp [evenSublist_interleave h1' h2', oddSublist_interleave h1' h2']

/-- The number of `2 * n`-bit interleavings of two `2`-consecutive-zero-free words is
`(Nat.fib (n + 2)) ^ 2`. -/
theorem card_interleave_noConsecZeros_two_even (n : ℕ) :
    Fintype.card { w : List.Vector (Fin 2) (2 * n) //
        HasNoConsecZeros 2 (evenSublist w.1) ∧ HasNoConsecZeros 2 (oddSublist w.1) } =
      (Nat.fib (n + 2)) ^ 2 := by
  have heq := interleaveNoConsecZerosEquiv (m := 2) (a := n) (b := n) le_rfl (by omega)
  rw [show n + n = 2 * n by omega] at heq
  rw [Fintype.card_congr heq, Fintype.card_prod, card_noConsecZeros_two, sq]

/-- For `2 ≤ n`, the number of `2 * n`-bit finite `(3, ∞)`-words containing `1` is
`(Nat.fib (n + 2)) ^ 2`. -/
theorem card_finiteThreeInfty_even {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card { w : List.Vector (Fin 2) (2 * n) //
        IsFiniteMInftyWord 3 w.1 ∧ (1 : Fin 2) ∈ w.1 } =
      (Nat.fib (n + 2)) ^ 2 := by
  have heq : { w : List.Vector (Fin 2) (2 * n) //
      IsFiniteMInftyWord 3 w.1 ∧ (1 : Fin 2) ∈ w.1 } ≃
      { w : List.Vector (Fin 2) (2 * n) //
        HasNoConsecZeros 2 (evenSublist w.1) ∧ HasNoConsecZeros 2 (oddSublist w.1) } :=
    Equiv.subtypeEquivRight fun w ↦
      isFiniteMInftyWord_three_iff_noConsecZeros (by rw [w.2]; omega)
  rw [Fintype.card_congr heq, card_interleave_noConsecZeros_two_even]

/-- The number of `(2 * n - 1)`-bit interleavings (`1 ≤ n`) of `2`-consecutive-zero-free words
is `Nat.fib (n + 2) * Nat.fib (n + 1)`. -/
theorem card_interleave_noConsecZeros_two_odd {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card { w : List.Vector (Fin 2) (2 * n - 1) //
        HasNoConsecZeros 2 (evenSublist w.1) ∧ HasNoConsecZeros 2 (oddSublist w.1) } =
      Nat.fib (n + 2) * Nat.fib (n + 1) := by
  have heq := interleaveNoConsecZerosEquiv (m := 2) (a := n) (b := n - 1) (by omega) (by omega)
  rw [show n + (n - 1) = 2 * n - 1 by omega] at heq
  rw [Fintype.card_congr heq, Fintype.card_prod, card_noConsecZeros_two n,
    card_noConsecZeros_two (n - 1), show n - 1 + 2 = n + 1 by omega]

/-- For `3 ≤ n`, the number of `(2 * n - 1)`-bit finite `(3, ∞)`-words containing `1` is
`Nat.fib (n + 2) * Nat.fib (n + 1)`. -/
theorem card_finiteThreeInfty_odd {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card { w : List.Vector (Fin 2) (2 * n - 1) //
        IsFiniteMInftyWord 3 w.1 ∧ (1 : Fin 2) ∈ w.1 } =
      Nat.fib (n + 2) * Nat.fib (n + 1) := by
  have heq : { w : List.Vector (Fin 2) (2 * n - 1) //
      IsFiniteMInftyWord 3 w.1 ∧ (1 : Fin 2) ∈ w.1 } ≃
      { w : List.Vector (Fin 2) (2 * n - 1) //
        HasNoConsecZeros 2 (evenSublist w.1) ∧ HasNoConsecZeros 2 (oddSublist w.1) } :=
    Equiv.subtypeEquivRight fun w ↦
      isFiniteMInftyWord_three_iff_noConsecZeros (by rw [w.2]; omega)
  rw [Fintype.card_congr heq, card_interleave_noConsecZeros_two_odd (by omega)]

/-- For every `k : ℕ`, the number of `(4 + k)`-bit finite `(3, ∞)`-words containing `1`
(equivalently, paths of length `k` in the `(3, ∞)` transition graph) equals
`Nat.fib ((k + 1) / 2 + 4) * Nat.fib (k / 2 + 4)`. -/
theorem card_finiteThreeInfty_four_add (k : ℕ) :
    Fintype.card { w : List.Vector (Fin 2) (4 + k) //
        IsFiniteMInftyWord 3 w.1 ∧ (1 : Fin 2) ∈ w.1 } =
      Nat.fib ((k + 1) / 2 + 4) * Nat.fib (k / 2 + 4) := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hk1 : (t + t + 1) / 2 + 4 = t + 4 := by omega
    have hk2 : (t + t) / 2 + 4 = t + 4 := by omega
    rw [hk1, hk2]
    have hcard := card_finiteThreeInfty_even (n := t + 2) (by omega)
    rw [show t + 2 + 2 = t + 4 by omega, sq] at hcard
    exact (Fintype.card_congr (vectorFiniteMInftyCast (by omega))).trans hcard
  · have hk1 : (2 * t + 1 + 1) / 2 + 4 = t + 5 := by omega
    have hk2 : (2 * t + 1) / 2 + 4 = t + 4 := by omega
    rw [hk1, hk2]
    have hcard := card_finiteThreeInfty_odd (n := t + 3) (by omega)
    rw [show t + 3 + 2 = t + 5 by omega, show t + 3 + 1 = t + 4 by omega] at hcard
    exact (Fintype.card_congr (vectorFiniteMInftyCast (by omega))).trans hcard

/-- There are `9 = F_2^2` finite `4`-bit `(3, ∞)`-words containing `1` (the `9` vertices of the
`(3, ∞)` transition graph). -/
theorem card_finiteThreeInfty_four :
    Fintype.card { w : List.Vector (Fin 2) 4 //
        IsFiniteMInftyWord 3 w.1 ∧ (1 : Fin 2) ∈ w.1 } = 9 := by
  have h := card_finiteThreeInfty_four_add 0
  norm_num [Nat.fib_add_two] at h
  exact h

/-- There are `15 = F_3 * F_2` finite `5`-bit `(3, ∞)`-words containing `1` (the `15` edges of
the `(3, ∞)` transition graph). -/
theorem card_finiteThreeInfty_five :
    Fintype.card { w : List.Vector (Fin 2) 5 //
        IsFiniteMInftyWord 3 w.1 ∧ (1 : Fin 2) ∈ w.1 } = 15 := by
  have h := card_finiteThreeInfty_four_add 1
  norm_num [Nat.fib_add_two] at h
  exact h

/-- The number of `2 * n`-bit interleavings of two `3`-consecutive-zero-free binary words is
`(tribonacciG n) ^ 2`. -/
theorem card_interleave_noConsecZeros_three_even (n : ℕ) :
    Fintype.card { w : List.Vector (Fin 2) (2 * n) //
        HasNoConsecZeros 3 (evenSublist w.1) ∧ HasNoConsecZeros 3 (oddSublist w.1) } =
      (tribonacciG n) ^ 2 := by
  have heq := interleaveNoConsecZerosEquiv (m := 3) (a := n) (b := n) le_rfl (by omega)
  rw [show n + n = 2 * n by omega] at heq
  rw [Fintype.card_congr heq, Fintype.card_prod, card_noConsecZeros_three, sq]

/-- For `3 ≤ n`, the number of `2 * n`-bit finite `(5, ∞)`-words containing `1` is
`(tribonacciG n) ^ 2`. -/
theorem card_finiteFiveInfty_even {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card { w : List.Vector (Fin 2) (2 * n) //
        IsFiniteMInftyWord 5 w.1 ∧ (1 : Fin 2) ∈ w.1 } =
      (tribonacciG n) ^ 2 := by
  have heq : { w : List.Vector (Fin 2) (2 * n) //
      IsFiniteMInftyWord 5 w.1 ∧ (1 : Fin 2) ∈ w.1 } ≃
      { w : List.Vector (Fin 2) (2 * n) //
        HasNoConsecZeros 3 (evenSublist w.1) ∧ HasNoConsecZeros 3 (oddSublist w.1) } :=
    Equiv.subtypeEquivRight fun w ↦
      isFiniteMInftyWord_odd_iff_noConsecZeros (m := 3) (by omega) (by rw [w.2]; omega)
  rw [Fintype.card_congr heq, card_interleave_noConsecZeros_three_even]

/-- Binary maximum-indicator sequence (`1` where `a n = M`, `0` otherwise), recording
maximum-attainment positions of a real sequence `a : ℕ → ℝ`. -/
noncomputable def maxIndicator (M : ℝ) (a : ℕ → ℝ) (n : ℕ) : Fin 2 := by
  classical exact if a n = M then 1 else 0

/-- `maxIndicator M a n` equals `1` iff `a n = M`. -/
@[simp]
theorem maxIndicator_eq_one_iff {M : ℝ} {a : ℕ → ℝ} {n : ℕ} :
    maxIndicator M a n = 1 ↔ a n = M := by
  classical simp [maxIndicator]

/-- `maxIndicator M a n` equals `0` iff `a n ≠ M`. -/
@[simp]
theorem maxIndicator_eq_zero_iff {M : ℝ} {a : ℕ → ℝ} {n : ℕ} :
    maxIndicator M a n = 0 ↔ a n ≠ M := by
  classical simp [maxIndicator]

/-- **Binary reduction of `(m, ∞)`-sequences**: for any real sequence `a : ℕ → ℝ` bounded above by
`M` and attaining `M`, `a` is an `(m, ∞)`-sequence if and only if its binary maximum-indicator
sequence `maxIndicator M a` is a binary `(m, ∞)`-sequence. -/
theorem isMInftySeq_iff_maxIndicator {m : ℕ} {a : ℕ → ℝ} {M : ℝ}
    (hle : ∀ n : ℕ, a n ≤ M) (hatt : ∃ n : ℕ, a n = M) :
    IsMInftySeq m a ↔ IsMInftySeq m (fun n ↦ ((maxIndicator M a n : ℕ) : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := hatt
  constructor
  · intro ha
    have hm : 1 ≤ m := ha.one_le
    have hmax : evenWindowMax a 0 m hm = M := by
      refine le_antisymm ?_ (by rw [← hn₀]; exact ha.le_windowMax_zero hm n₀)
      rw [evenWindowMax_le_iff]
      exact fun k _ _ ↦ hle k
    rw [isMInftySeq_iff]
    refine ⟨hm, fun r ↦ ?_⟩
    obtain ⟨k₁, hk₁, k₂, hk₂, hke₁, hko₂, hk₁eq, hk₂eq⟩ := ha.attains_twice hm r
    rw [hmax] at hk₁eq hk₂eq
    have hb₁ : maxIndicator M a k₁ = 1 := maxIndicator_eq_one_iff.mpr hk₁eq
    have hb₂ : maxIndicator M a k₂ = 1 := maxIndicator_eq_one_iff.mpr hk₂eq
    have hle1 : ∀ t : ℕ, ((maxIndicator M a t : ℕ) : ℝ) ≤ 1 := fun t ↦ by
      exact_mod_cast Nat.lt_succ_iff.mp (maxIndicator M a t).isLt
    exact ⟨fun k _ _ ↦ ⟨k₂, hk₂, hko₂, by simpa [hb₂] using hle1 k⟩,
      fun j _ _ ↦ ⟨k₁, hk₁, hke₁, by simpa [hb₁] using hle1 j⟩⟩
  · intro hb
    have hm : 1 ≤ m := hb.one_le
    have hb₀ : maxIndicator M a n₀ = 1 := maxIndicator_eq_one_iff.mpr hn₀
    have hmax : evenWindowMax (fun n ↦ ((maxIndicator M a n : ℕ) : ℝ)) 0 m hm = 1 := by
      refine le_antisymm ?_ (by simpa [hb₀] using hb.le_windowMax_zero hm n₀)
      rw [evenWindowMax_le_iff]
      exact fun k _ _ ↦ by exact_mod_cast Nat.lt_succ_iff.mp (maxIndicator M a k).isLt
    rw [isMInftySeq_iff]
    refine ⟨hm, fun r ↦ ?_⟩
    obtain ⟨k₁, hk₁, k₂, hk₂, hke₁, hko₂, hk₁eq, hk₂eq⟩ := hb.attains_twice hm r
    rw [hmax] at hk₁eq hk₂eq
    have ha₁ : a k₁ = M :=
      maxIndicator_eq_one_iff.mp (Fin.ext (by exact_mod_cast hk₁eq))
    have ha₂ : a k₂ = M :=
      maxIndicator_eq_one_iff.mp (Fin.ext (by exact_mod_cast hk₂eq))
    exact ⟨fun k _ _ ↦ ⟨k₂, hk₂, hko₂, by rw [ha₂]; exact hle k⟩,
      fun j _ _ ↦ ⟨k₁, hk₁, hke₁, by rw [ha₁]; exact hle j⟩⟩

end InterleavingAndCounting

end Papers.arxiv_2503_09654
