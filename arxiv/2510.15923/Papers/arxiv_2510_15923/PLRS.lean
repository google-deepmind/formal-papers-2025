module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive Linear Recurrence Sequences and Generalized Zeckendorf Decompositions

This module formalizes Positive Linear Recurrence Sequences (PLRS), legal coefficient words,
generalized Zeckendorf uniqueness and existence (`isLegalPLRSWord_and_plrsWordVal_eq_iff`), and
the realization of the shifted `k`-bonacci sequence `{x_{n+1}}_{n ≥ 1}` as a PLRS of signature
`(1, …, 1)` in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2510.15923».PLRSSignature`: signature `σ = (c₁, …, c_L)` of a PLRS with positive
  recurrence order `L`, leading positivity `0 < c₁`, and trailing positivity `0 < c_L`.
* `Papers.«arxiv-2510.15923».plrsSeq`: the 1-indexed PLRS `{H_n}_{n ≥ 1}` associated to `σ`,
  together with positivity (`plrsSeq_pos`), monotonicity (`monotone_plrsSeq`), and exact strict
  monotonicity criterion (`strictMonoOn_plrsSeq_iff`).
* `Papers.«arxiv-2510.15923».IsLegalPLRSWord`, `Papers.«arxiv-2510.15923».plrsWordVal`,
  `Papers.«arxiv-2510.15923».plrsGreedy`: legal coefficient words, represented values, the
  generalized Zeckendorf decomposition algorithm, and Kologlu et al.'s existence and uniqueness
  theorem (`isLegalPLRSWord_and_plrsWordVal_eq_iff`).
* `Papers.«arxiv-2510.15923».kbonacciSignature`,
  `Papers.«arxiv-2510.15923».eq_plrsSeq_kbonacciSignature_of_rec`,
  `Papers.«arxiv-2510.15923».isLegalPLRSWord_kbonacciSignature_iff`: realization of the shifted
  `k`-bonacci sequence `{x_{n+1}}_{n ≥ 1}` as a PLRS of signature `(1, …, 1)` and characterization
  of its legal words as `{0, 1}`-words starting with `1` with no `k` consecutive `1`s.

## Source correspondence

* Definition 3.3: `PLRSSignature`, `plrsSeq`, `plrsWordVal`, `IsLegalPLRSWord`,
  `isLegalPLRSWord_iff`.
* Remark 3.4: `kbonacciSignature`, `eq_plrsSeq_kbonacciSignature_of_rec`,
  `isLegalPLRSWord_kbonacciSignature_iff`.
* Definition 3.13 & Kologlu et al. [Theorem 1.3] (line 912): `plrsGreedy`,
  `isLegalPLRSWord_and_plrsWordVal_eq_iff`.
-/

public section

namespace Papers.arxiv_2510_15923

/-! ### Section 1: PLRS Signatures and Sequences -/

/-- Signature `σ = (c₁, …, c_L)` of a Positive Linear Recurrence Sequence, consisting of a
positive recurrence order `length` and nonnegative integer coefficients `coeffs` whose first and
last entries are positive. -/
structure PLRSSignature where
  /-- Order `L` of the linear recurrence. -/
  length : ℕ
  /-- Recurrence coefficients `(c₁, …, c_L)` indexed on `Fin length`: `coeffs ⟨i, _⟩ = c_{i+1}`. -/
  coeffs : Fin length → ℕ
  /-- The recurrence order is positive (`0 < L`). -/
  length_pos : 0 < length
  /-- The leading coefficient `c₁` is positive. -/
  head_pos : 0 < coeffs ⟨0, length_pos⟩
  /-- The trailing coefficient `c_L` is positive. -/
  last_pos : 0 < coeffs ⟨length - 1, Nat.sub_lt length_pos Nat.one_pos⟩

@[ext (iff := false)]
theorem PLRSSignature.ext {σ₁ σ₂ : PLRSSignature} (hlen : σ₁.length = σ₂.length)
    (hcoeffs : ∀ (i : ℕ) (hi : i < σ₁.length),
      σ₁.coeffs ⟨i, hi⟩ = σ₂.coeffs ⟨i, hlen ▸ hi⟩) : σ₁ = σ₂ := by
  cases σ₁ with | mk l₁ c₁ hp₁ hh₁ hl₁ =>
  cases σ₂ with | mk l₂ c₂ hp₂ hh₂ hl₂ =>
  dsimp only at hlen hcoeffs
  subst hlen
  congr
  funext ⟨i, hi⟩
  exact hcoeffs i hi

/-- A PLRS signature is non-degenerate if `2 ≤ L` or `2 ≤ c₁`, ruling out the constant sequence
`H_n = 1` arising from `L = 1, c₁ = 1`. -/
def PLRSSignature.IsNonDegenerate (σ : PLRSSignature) : Prop :=
  2 ≤ σ.length ∨ 2 ≤ σ.coeffs ⟨0, σ.length_pos⟩

@[simp, grind =]
theorem PLRSSignature.isNonDegenerate_iff (σ : PLRSSignature) :
    σ.IsNonDegenerate ↔ 2 ≤ σ.length ∨ 2 ≤ σ.coeffs ⟨0, σ.length_pos⟩ :=
  Iff.rfl

theorem PLRSSignature.isNonDegenerate_of_two_le_length {σ : PLRSSignature}
    (h : 2 ≤ σ.length) : σ.IsNonDegenerate :=
  Or.inl h

/-- The `k`-bonacci PLRS signature `(1, …, 1)` of length `k ≥ 1`. -/
def kbonacciSignature (k : ℕ) (hk : 1 ≤ k) : PLRSSignature where
  length := k
  coeffs := fun _ ↦ 1
  length_pos := hk
  head_pos := Nat.one_pos
  last_pos := Nat.one_pos

@[simp, grind =]
theorem kbonacciSignature_length (k : ℕ) (hk : 1 ≤ k) :
    (kbonacciSignature k hk).length = k := by rfl

@[simp, grind =]
theorem kbonacciSignature_coeffs (k : ℕ) (hk : 1 ≤ k) (i : Fin (kbonacciSignature k hk).length) :
    (kbonacciSignature k hk).coeffs i = 1 := by rfl

/-- Totalized lookup `c_{i+1}` returning `0` for `i ≥ σ.length`. -/
def coeffAt (σ : PLRSSignature) (i : ℕ) : ℕ :=
  if h : i < σ.length then σ.coeffs ⟨i, h⟩ else 0

theorem coeffAt_of_lt (σ : PLRSSignature) {i : ℕ} (hi : i < σ.length) :
    coeffAt σ i = σ.coeffs ⟨i, hi⟩ :=
  dite_eq_left hi

theorem coeffAt_anti {σ : PLRSSignature} (hanti : Antitone σ.coeffs) {i j : ℕ}
    (hij : i ≤ j) (hj : j < σ.length) :
    coeffAt σ j ≤ coeffAt σ i := by
  have hi : i < σ.length := lt_of_le_of_lt hij hj
  rw [coeffAt_of_lt σ hj, coeffAt_of_lt σ hi]
  exact hanti hij

/-- The 1-indexed Positive Linear Recurrence Sequence `plrsSeq σ` (`H_0 = 0`, `H_1 = 1`,
`H_{n+1} = c₁ H_n + ⋯ + c_n H_1 + 1` for `1 ≤ n < L`, and
`H_{n+1} = c₁ H_n + ⋯ + c_L H_{n+1-L}` for `n ≥ L`). -/
def plrsSeq (σ : PLRSSignature) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let m := n + 1
    if h : m < σ.length then
      (∑ i ∈ Finset.range m, coeffAt σ i * plrsSeq σ (m - i)) + 1
    else
      ∑ i ∈ Finset.range σ.length, coeffAt σ i * plrsSeq σ (m - i)
termination_by k => k
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.sub_le _ _)
  · exact Nat.lt_succ_of_le (Nat.sub_le _ _)

@[simp, grind =]
theorem plrsSeq_zero (σ : PLRSSignature) : plrsSeq σ 0 = 0 := by
  rw [plrsSeq]

@[simp, grind =]
theorem plrsSeq_one (σ : PLRSSignature) : plrsSeq σ 1 = 1 := by
  rw [plrsSeq]

theorem sum_fin_eq_sum_range {n : ℕ} (f : Fin n → ℕ) (g : ℕ → ℕ)
    (h : ∀ i : Fin n, f i = g i.1) : ∑ i : Fin n, f i = ∑ i ∈ Finset.range n, g i := by
  have h1 : (∑ i : Fin n, f i) = ∑ i : Fin n, g i.1 := Finset.sum_congr rfl fun i _ ↦ h i
  rw [h1, Fin.sum_univ_eq_sum_range]

theorem plrsSeq_succ_range_of_lt (σ : PLRSSignature) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n < σ.length) :
    plrsSeq σ (n + 1) = (∑ i ∈ Finset.range n, coeffAt σ i * plrsSeq σ (n - i)) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [plrsSeq]
  exact dite_eq_left hn

theorem plrsSeq_succ_range_of_le (σ : PLRSSignature) {n : ℕ} (hn : σ.length ≤ n) :
    plrsSeq σ (n + 1) = ∑ i ∈ Finset.range σ.length, coeffAt σ i * plrsSeq σ (n - i) := by
  have hn1 : 1 ≤ n := le_trans σ.length_pos hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [plrsSeq]
  exact dite_eq_right (Nat.not_lt.mpr hn)

/-- Initial-condition recurrence for `plrsSeq σ (n + 1)` when `1 ≤ n < σ.length`. -/
theorem plrsSeq_succ_of_lt (σ : PLRSSignature) {n : ℕ} (hn1 : 1 ≤ n) (hn : n < σ.length) :
    plrsSeq σ (n + 1) =
      (∑ i : Fin n, σ.coeffs ⟨i.1, Nat.lt_trans i.2 hn⟩ * plrsSeq σ (n - i.1)) + 1 := by
  rw [plrsSeq_succ_range_of_lt σ hn1 hn]
  congr 1
  exact (sum_fin_eq_sum_range _ _ fun i ↦ by rw [coeffAt_of_lt σ (Nat.lt_trans i.2 hn)]).symm

/-- Main linear recurrence for `plrsSeq σ (n + 1)` when `σ.length ≤ n`. -/
theorem plrsSeq_succ_of_le (σ : PLRSSignature) {n : ℕ} (hn : σ.length ≤ n) :
    plrsSeq σ (n + 1) = ∑ i : Fin σ.length, σ.coeffs i * plrsSeq σ (n - i.1) := by
  rw [plrsSeq_succ_range_of_le σ hn]
  exact (sum_fin_eq_sum_range _ _ fun i ↦ by rw [coeffAt_of_lt σ i.2]).symm

/-- Every term `H_n` of a PLRS with `1 ≤ n` is positive. -/
theorem plrsSeq_pos (σ : PLRSSignature) {n : ℕ} (hn : 1 ≤ n) : 0 < plrsSeq σ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have ihm : 0 < plrsSeq σ m := ih m (Nat.lt_succ_self m) hm1
      by_cases hlt : m < σ.length
      · rw [plrsSeq_succ_range_of_lt σ hm1 hlt]
        exact Nat.succ_pos _
      · rw [plrsSeq_succ_range_of_le σ (Nat.not_lt.mp hlt)]
        have hle : coeffAt σ 0 * plrsSeq σ (m - 0) ≤
            ∑ i ∈ Finset.range σ.length, coeffAt σ i * plrsSeq σ (m - i) :=
          Finset.single_le_sum (f := fun i ↦ coeffAt σ i * plrsSeq σ (m - i))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr σ.length_pos)
        rw [Nat.sub_zero, coeffAt_of_lt σ σ.length_pos] at hle
        exact lt_of_lt_of_le (Nat.mul_pos σ.head_pos ihm) hle

/-- Every PLRS is weakly increasing on `ℕ`. -/
theorem monotone_plrsSeq (σ : PLRSSignature) : Monotone (plrsSeq σ) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp
  · by_cases hlt : n < σ.length
    · rw [plrsSeq_succ_range_of_lt σ hn1 hlt]
      have hle : coeffAt σ 0 * plrsSeq σ (n - 0) ≤
          ∑ i ∈ Finset.range n, coeffAt σ i * plrsSeq σ (n - i) :=
        Finset.single_le_sum (f := fun i ↦ coeffAt σ i * plrsSeq σ (n - i))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hn1)
      rw [Nat.sub_zero, coeffAt_of_lt σ σ.length_pos] at hle
      have hc : plrsSeq σ n ≤ σ.coeffs ⟨0, σ.length_pos⟩ * plrsSeq σ n :=
        Nat.le_mul_of_pos_left _ σ.head_pos
      omega
    · rw [plrsSeq_succ_range_of_le σ (Nat.not_lt.mp hlt)]
      have hle : coeffAt σ 0 * plrsSeq σ (n - 0) ≤
          ∑ i ∈ Finset.range σ.length, coeffAt σ i * plrsSeq σ (n - i) :=
        Finset.single_le_sum (f := fun i ↦ coeffAt σ i * plrsSeq σ (n - i))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr σ.length_pos)
      rw [Nat.sub_zero, coeffAt_of_lt σ σ.length_pos] at hle
      exact le_trans (Nat.le_mul_of_pos_left _ σ.head_pos) hle

private theorem plrsSeq_lt_succ_of_isNonDegenerate {σ : PLRSSignature}
    (hnd : σ.IsNonDegenerate) {n : ℕ} (hn : 1 ≤ n) :
    plrsSeq σ n < plrsSeq σ (n + 1) := by
  by_cases hlt : n < σ.length
  · rw [plrsSeq_succ_range_of_lt σ hn hlt]
    have hle : coeffAt σ 0 * plrsSeq σ (n - 0) ≤
        ∑ i ∈ Finset.range n, coeffAt σ i * plrsSeq σ (n - i) :=
      Finset.single_le_sum (f := fun i ↦ coeffAt σ i * plrsSeq σ (n - i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hn)
    rw [Nat.sub_zero, coeffAt_of_lt σ σ.length_pos] at hle
    have hc : plrsSeq σ n ≤ σ.coeffs ⟨0, σ.length_pos⟩ * plrsSeq σ n :=
      Nat.le_mul_of_pos_left _ σ.head_pos
    omega
  · have hge : σ.length ≤ n := Nat.not_lt.mp hlt
    rw [plrsSeq_succ_range_of_le σ hge]
    rcases hnd with hL | hc1
    · have hne : (0 : ℕ) ≠ σ.length - 1 := by omega
      have hadd : coeffAt σ 0 * plrsSeq σ (n - 0) +
          coeffAt σ (σ.length - 1) * plrsSeq σ (n - (σ.length - 1)) ≤
          ∑ i ∈ Finset.range σ.length, coeffAt σ i * plrsSeq σ (n - i) :=
        Finset.add_le_sum (f := fun i ↦ coeffAt σ i * plrsSeq σ (n - i))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr σ.length_pos)
          (Finset.mem_range.mpr (Nat.sub_lt σ.length_pos Nat.one_pos)) hne
      rw [Nat.sub_zero, coeffAt_of_lt σ σ.length_pos,
        coeffAt_of_lt σ (Nat.sub_lt σ.length_pos Nat.one_pos)] at hadd
      have h1 : plrsSeq σ n ≤ σ.coeffs ⟨0, σ.length_pos⟩ * plrsSeq σ n :=
        Nat.le_mul_of_pos_left _ σ.head_pos
      have hpos : 0 < σ.coeffs ⟨σ.length - 1, Nat.sub_lt σ.length_pos Nat.one_pos⟩ *
          plrsSeq σ (n - (σ.length - 1)) :=
        Nat.mul_pos σ.last_pos (plrsSeq_pos σ (by omega))
      omega
    · have hle : coeffAt σ 0 * plrsSeq σ (n - 0) ≤
          ∑ i ∈ Finset.range σ.length, coeffAt σ i * plrsSeq σ (n - i) :=
        Finset.single_le_sum (f := fun i ↦ coeffAt σ i * plrsSeq σ (n - i))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr σ.length_pos)
      rw [Nat.sub_zero, coeffAt_of_lt σ σ.length_pos] at hle
      have h2 : 2 * plrsSeq σ n ≤ σ.coeffs ⟨0, σ.length_pos⟩ * plrsSeq σ n :=
        Nat.mul_le_mul_right _ hc1
      have hpos : 0 < plrsSeq σ n := plrsSeq_pos σ hn
      omega

/-- A PLRS `plrsSeq σ` is strictly increasing on `{n | 1 ≤ n}` if and only if `σ` is
non-degenerate (`2 ≤ σ.length ∨ 2 ≤ c₁`). -/
theorem strictMonoOn_plrsSeq_iff (σ : PLRSSignature) :
    StrictMonoOn (plrsSeq σ) (Set.Ici 1) ↔ σ.IsNonDegenerate := by
  constructor
  · intro hmono
    by_contra hnd
    rw [PLRSSignature.isNonDegenerate_iff, not_or, not_le, not_le] at hnd
    have hL : σ.length = 1 := by have := σ.length_pos; omega
    have hc : σ.coeffs ⟨0, σ.length_pos⟩ = 1 := by have := σ.head_pos; omega
    have h2 : plrsSeq σ 2 = 1 := by
      rw [plrsSeq_succ_range_of_le σ (by omega : σ.length ≤ 1), hL, Finset.range_one,
        Finset.sum_singleton, Nat.sub_zero, coeffAt_of_lt σ σ.length_pos, hc]
      simp
    have hlt := hmono (by simp : (1 : ℕ) ∈ Set.Ici 1) (by simp : (2 : ℕ) ∈ Set.Ici 1) (by omega)
    rw [plrsSeq_one, h2] at hlt
    exact Nat.lt_irrefl 1 hlt
  · intro hnd a ha b hb hab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have hd : 0 < d := by omega
    clear hab hb
    induction d with
    | zero => omega
    | succ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · simpa using plrsSeq_lt_succ_of_isNonDegenerate hnd ha
      · exact lt_trans (ih hdpos)
          (plrsSeq_lt_succ_of_isNonDegenerate hnd (by simp only [Set.mem_Ici] at ha; omega))

theorem le_plrsSeq_of_isNonDegenerate {σ : PLRSSignature} (hnd : σ.IsNonDegenerate)
    {n : ℕ} (hn : 1 ≤ n) : n ≤ plrsSeq σ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    have hlt := plrsSeq_lt_succ_of_isNonDegenerate hnd hk1
    have ih' := ih hk1
    omega

/-! ### Section 2: Legal Words and Generalized Zeckendorf Uniqueness & Existence -/

/-- Value `∑_{i=1}^m a_i H_{m+1-i}` represented by a coefficient word `a = [a₁, …, a_m]` with
respect to `plrsSeq σ`. -/
def plrsWordVal (σ : PLRSSignature) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * plrsSeq σ (xs.length + 1) + plrsWordVal σ xs

@[simp, grind =]
theorem plrsWordVal_nil (σ : PLRSSignature) : plrsWordVal σ [] = 0 := by rfl

@[simp, grind =]
theorem plrsWordVal_cons (σ : PLRSSignature) (x : ℕ) (xs : List ℕ) :
    plrsWordVal σ (x :: xs) = x * plrsSeq σ (xs.length + 1) + plrsWordVal σ xs := by rfl

@[grind =]
theorem plrsWordVal_zero_cons (σ : PLRSSignature) (xs : List ℕ) :
    plrsWordVal σ (0 :: xs) = plrsWordVal σ xs := by
  simp

theorem plrsWordVal_append (σ : PLRSSignature) (u v : List ℕ) :
    plrsWordVal σ (u ++ v) =
      (∑ i ∈ Finset.range u.length, u[i]?.getD 0 * plrsSeq σ (u.length + v.length - i)) +
        plrsWordVal σ v := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, plrsWordVal_cons, ih, List.length_cons, List.length_append,
      Finset.sum_range_succ']
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
    have hsub : ∀ i, xs.length + 1 + v.length - (i + 1) = xs.length + v.length - i := by omega
    simp only [hsub, Nat.sub_zero]
    ac_rfl

/-- Sum formula `∑_{i=0}^{m-1} a[i] * H_{m - i}` for `plrsWordVal σ a`. -/
theorem plrsWordVal_eq_sum_fin (σ : PLRSSignature) (a : List ℕ) :
    plrsWordVal σ a = ∑ i : Fin a.length, a[i] * plrsSeq σ (a.length - i.1) := by
  have h := plrsWordVal_append σ a []
  rw [List.append_nil, plrsWordVal_nil, Nat.add_zero, List.length_nil, Nat.add_zero] at h
  rw [h]
  symm
  exact sum_fin_eq_sum_range (fun i : Fin a.length ↦ a[i] * plrsSeq σ (a.length - i.1))
    (fun i ↦ a[i]?.getD 0 * plrsSeq σ (a.length - i))
    fun i ↦ by rw [List.getElem?_eq_getElem i.2, Option.getD_some]; rfl

theorem plrsWordVal_eq_sum_range (σ : PLRSSignature) (a : List ℕ) :
    plrsWordVal σ a = ∑ i ∈ Finset.range a.length, a[i]?.getD 0 * plrsSeq σ (a.length - i) := by
  have h := plrsWordVal_append σ a []
  simpa using h

@[simp]
theorem plrsWordVal_replicate_zero_append (σ : PLRSSignature) (ℓ : ℕ) (b : List ℕ) :
    plrsWordVal σ (List.replicate ℓ 0 ++ b) = plrsWordVal σ b := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => simp [List.replicate_succ, ih]

/-- Legal PLRS decomposition words: the empty word `[]` (representing `0`), a full initial prefix
`[c₁, …, c_m]` of length `1 ≤ m < L`, or a block `[c₁, …, c_s, q]` with `q < c_{s+1}` (and `0 < q`
when `s = 0`) followed by `ℓ` zeros and a legal suffix `b`. -/
inductive IsLegalPLRSWord (σ : PLRSSignature) : List ℕ → Prop where
  | nil : IsLegalPLRSWord σ []
  | full (m : ℕ) (hm_pos : 0 < m) (hm_lt : m < σ.length) :
      IsLegalPLRSWord σ (List.ofFn fun i : Fin m ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hm_lt⟩)
  | block (s : ℕ) (hs : s < σ.length) (q : ℕ) (hq_lt : q < σ.coeffs ⟨s, hs⟩)
      (hq_pos : s = 0 → 0 < q) (ℓ : ℕ) {b : List ℕ} (hb : IsLegalPLRSWord σ b) :
      IsLegalPLRSWord σ
        ((List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs⟩) ++
          [q] ++ List.replicate ℓ 0 ++ b)

/-- Every nonempty legal PLRS word starts with a positive leading coefficient. -/
theorem IsLegalPLRSWord.head_pos {σ : PLRSSignature} {a : List ℕ}
    (ha : IsLegalPLRSWord σ a) (hne : a ≠ []) :
    0 < a[0]'(List.length_pos_iff.mpr hne) := by
  cases ha with
  | nil => exact absurd rfl hne
  | full m hm_pos hm_lt =>
    simpa using σ.head_pos
  | block s hs q hq_lt hq_pos ℓ hb =>
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simpa using hq_pos rfl
    · simp only [List.append_assoc, List.getElem_append_left, List.length_ofFn, hs_pos,
        List.getElem_ofFn]
      exact σ.head_pos

/-- Equivalence between `IsLegalPLRSWord σ a` and the indexed characterization of legal
decompositions. -/
theorem isLegalPLRSWord_iff (σ : PLRSSignature) (a : List ℕ) :
    IsLegalPLRSWord σ a ↔
      a = [] ∨
      (∃ hne : a ≠ [], 0 < a[0]'(List.length_pos_iff.mpr hne) ∧
        ((∃ hlt : a.length < σ.length,
            ∀ i : Fin a.length, a[i] = σ.coeffs ⟨i.1, Nat.lt_trans i.2 hlt⟩) ∨
          ∃ (s : ℕ) (hs_a : s < a.length) (hs_σ : s < σ.length),
            (∀ (i : ℕ) (hi : i < s),
              a[i]'(Nat.lt_trans hi hs_a) = σ.coeffs ⟨i, Nat.lt_trans hi hs_σ⟩) ∧
            a[s]'hs_a < σ.coeffs ⟨s, hs_σ⟩ ∧
            ∃ (ℓ : ℕ) (_ : s + 1 + ℓ ≤ a.length),
              (∀ (j : ℕ) (_ : j < ℓ), a[s + 1 + j]'(by omega) = 0) ∧
              IsLegalPLRSWord σ (a.drop (s + 1 + ℓ)))) := by
  constructor
  · intro ha
    rcases ha with _ | ⟨m, hm_pos, hm_lt⟩ | ⟨s, hs, q, hq_lt, hq_pos, ℓ, hb⟩
    · exact Or.inl rfl
    · right
      have hne : (List.ofFn fun i : Fin m ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hm_lt⟩) ≠ [] := by
        simp [Nat.pos_iff_ne_zero.mp hm_pos]
      refine ⟨hne, IsLegalPLRSWord.head_pos (IsLegalPLRSWord.full m hm_pos hm_lt) hne, Or.inl ?_⟩
      refine ⟨by simpa using hm_lt, fun i ↦ ?_⟩
      simp
    · right
      rename_i b
      let w := (List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs⟩) ++
        [q] ++ List.replicate ℓ 0 ++ b
      have hw_len : w.length = s + 1 + ℓ + b.length := by simp [w]; omega
      have hne : w ≠ [] := List.length_pos_iff.mp (by omega)
      refine ⟨hne, IsLegalPLRSWord.head_pos (IsLegalPLRSWord.block s hs q hq_lt hq_pos ℓ hb) hne,
        Or.inr ?_⟩
      have hsa : s < w.length := by rw [hw_len]; omega
      refine ⟨s, hsa, hs, ?_, ?_, ℓ, by rw [hw_len]; omega, ?_, ?_⟩
      · intro i hi
        have hlen_p : i < (List.ofFn fun j : Fin s ↦ σ.coeffs ⟨j.1, Nat.lt_trans j.2 hs⟩).length :=
          by simpa using hi
        simp only [List.append_assoc, List.getElem_append_left hlen_p, List.getElem_ofFn]
      · have h2 : w[s]'hsa = q := by simp [w, List.append_assoc]
        exact h2.symm ▸ hq_lt
      · intro j hj
        let pref := (List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs⟩) ++ [q]
        have hp : pref.length = s + 1 := by simp [pref]
        have heq_list : w = pref ++ (List.replicate ℓ 0 ++ b) := by
          simp [w, pref, List.append_assoc]
        have hcongr : w[s + 1 + j]'(by rw [hw_len]; omega) =
            (pref ++ (List.replicate ℓ 0 ++ b))[s + 1 + j]'(by rw [← heq_list, hw_len]; omega) :=
          List.getElem_of_eq heq_list (by rw [hw_len]; omega)
        rw [hcongr, List.getElem_append_right (by omega),
          List.getElem_append_left (by simp [hp, hj]), List.getElem_replicate]
      · let pref := (List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs⟩) ++
          [q] ++ List.replicate ℓ 0
        have hp : pref.length = s + 1 + ℓ := by simp [pref]; omega
        have heq_list : w = pref ++ b := by simp [w, pref, List.append_assoc]
        have hdrop : w.drop (s + 1 + ℓ) = b := by rw [heq_list]; exact List.drop_left' hp
        exact hdrop.symm ▸ hb
  · rintro (rfl | ⟨hne, hhead, ⟨hlt, hall⟩ | ⟨s, hs_a, hs_σ, hpre, hlt, ℓ, hℓ, hzeros, htail⟩⟩)
    · exact IsLegalPLRSWord.nil
    · have ha_eq : a = List.ofFn fun i : Fin a.length ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hlt⟩ :=
        List.ext_getElem (by simp) fun i hi _ ↦ by simpa using hall ⟨i, hi⟩
      rw [ha_eq]
      exact IsLegalPLRSWord.full a.length (List.length_pos_iff.mpr hne) hlt
    · have hpos : s = 0 → 0 < a[s]'hs_a := by
        rintro rfl
        exact hhead
      have ha_eq : a =
          (List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs_σ⟩) ++
            [a[s]'hs_a] ++ List.replicate ℓ 0 ++ a.drop (s + 1 + ℓ) := by
        refine List.ext_getElem (by simp; omega) fun idx hidx₁ hidx₂ ↦ ?_
        by_cases h1 : idx < s
        · simp [List.append_assoc, List.getElem_append_left, h1, hpre idx h1]
        · by_cases h2 : idx = s
          · subst h2
            simp [List.append_assoc]
          · by_cases h3 : idx < s + 1 + ℓ
            · obtain ⟨j, hj, rfl⟩ : ∃ j < ℓ, idx = s + 1 + j := ⟨idx - (s + 1), by omega, by omega⟩
              let pref := (List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs_σ⟩) ++
                [a[s]'hs_a]
              have hp : pref.length = s + 1 := by simp [pref]
              have heq_l : (List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs_σ⟩) ++
                  [a[s]'hs_a] ++ List.replicate ℓ 0 ++ a.drop (s + 1 + ℓ) =
                  pref ++ (List.replicate ℓ 0 ++ a.drop (s + 1 + ℓ)) := by
                simp [pref, List.append_assoc]
              have hcongr :
                  ((List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs_σ⟩) ++
                    [a[s]'hs_a] ++ List.replicate ℓ 0 ++ a.drop (s + 1 + ℓ))[s + 1 + j]'hidx₂ =
                  (pref ++ (List.replicate ℓ 0 ++ a.drop (s + 1 + ℓ)))[s + 1 + j]'(heq_l ▸ hidx₂) :=
                List.getElem_of_eq heq_l hidx₂
              rw [hcongr, List.getElem_append_right (by omega),
                List.getElem_append_left (by simp [hp, hj]), List.getElem_replicate]
              exact hzeros j hj
            · let pref := (List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs_σ⟩) ++
                [a[s]'hs_a] ++ List.replicate ℓ 0
              have hp : pref.length = s + 1 + ℓ := by simp [pref]; omega
              have hcongr :
                  ((List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs_σ⟩) ++
                    [a[s]'hs_a] ++ List.replicate ℓ 0 ++ a.drop (s + 1 + ℓ))[idx]'hidx₂ =
                  (pref ++ a.drop (s + 1 + ℓ))[idx]'hidx₂ := rfl
              rw [hcongr, List.getElem_append_right (by omega), List.getElem_drop]
              simp only [hp, show s + 1 + ℓ + (idx - (s + 1 + ℓ)) = idx by omega]
      rw [ha_eq]
      exact IsLegalPLRSWord.block s hs_σ (a[s]'hs_a) hlt hpos ℓ htail

private theorem plrsWordVal_block_eq (σ : PLRSSignature) (s : ℕ) (hs : s < σ.length)
    (q ℓ : ℕ) (b : List ℕ) :
    plrsWordVal σ
      ((List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs⟩) ++
        [q] ++ List.replicate ℓ 0 ++ b) =
      (∑ i ∈ Finset.range s, coeffAt σ i * plrsSeq σ (s + 1 + ℓ + b.length - i)) +
        q * plrsSeq σ (ℓ + b.length + 1) + plrsWordVal σ b := by
  let pref := List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs⟩
  let rest := [q] ++ List.replicate ℓ 0 ++ b
  have h1 : pref ++ [q] ++ List.replicate ℓ 0 ++ b = pref ++ rest := by simp [pref, rest]
  rw [h1, plrsWordVal_append]
  have hrest_len : rest.length = 1 + ℓ + b.length := by simp [rest]; omega
  have hrest_val : plrsWordVal σ rest = q * plrsSeq σ (ℓ + b.length + 1) + plrsWordVal σ b := by
    simp [rest, plrsWordVal_cons, plrsWordVal_replicate_zero_append]
  rw [hrest_val]
  have hpref_len : pref.length = s := List.length_ofFn
  rw [hpref_len, hrest_len]
  have hsum : ∑ i ∈ Finset.range s, pref[i]?.getD 0 * plrsSeq σ (s + (1 + ℓ + b.length) - i) =
      ∑ i ∈ Finset.range s, coeffAt σ i * plrsSeq σ (s + 1 + ℓ + b.length - i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hget : pref[i]?.getD 0 = coeffAt σ i := by
      rw [List.getElem?_eq_getElem (by simpa [pref] using hi), Option.getD_some]
      simp [pref, coeffAt_of_lt σ (Nat.lt_trans hi hs)]
    rw [hget]
    congr 2
    omega
  rw [hsum]
  ring

private theorem range_prefix_le_plrsSeq_succ (σ : PLRSSignature) {m k : ℕ}
    (hm1 : 1 ≤ m) (hk_m : k ≤ m) (hk_σ : k ≤ σ.length) :
    ∑ i ∈ Finset.range k, coeffAt σ i * plrsSeq σ (m - i) ≤ plrsSeq σ (m + 1) := by
  by_cases hlt : m < σ.length
  · rw [plrsSeq_succ_range_of_lt σ hm1 hlt]
    have hsub : ∑ i ∈ Finset.range k, coeffAt σ i * plrsSeq σ (m - i) ≤
        ∑ i ∈ Finset.range m, coeffAt σ i * plrsSeq σ (m - i) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hk_m)
    omega
  · rw [plrsSeq_succ_range_of_le σ (Nat.not_lt.mp hlt)]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hk_σ)

/-- Every legal PLRS word `a` of length `m` has represented value strictly less than `H_{m+1}`. -/
theorem IsLegalPLRSWord.plrsWordVal_lt {σ : PLRSSignature} {a : List ℕ}
    (ha : IsLegalPLRSWord σ a) : plrsWordVal σ a < plrsSeq σ (a.length + 1) := by
  induction ha with
  | nil => simp
  | full m hm_pos hm_lt =>
    rw [plrsWordVal_eq_sum_range, List.length_ofFn, plrsSeq_succ_range_of_lt σ hm_pos hm_lt]
    have hsum : (∑ i ∈ Finset.range m,
        (List.ofFn fun i : Fin m ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hm_lt⟩)[i]?.getD 0 *
          plrsSeq σ (m - i)) =
        ∑ i ∈ Finset.range m, coeffAt σ i * plrsSeq σ (m - i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [List.getElem?_eq_getElem (by simp [hi]), Option.getD_some, List.getElem_ofFn,
        coeffAt_of_lt σ (Nat.lt_trans hi hm_lt)]
    rw [hsum]
    omega
  | block s hs q hq_lt hq_pos ℓ hb ih =>
    rename_i b
    let m := s + 1 + ℓ + b.length
    have hlen : ((List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs⟩) ++
        [q] ++ List.replicate ℓ 0 ++ b).length = m := by simp [m]; omega
    rw [hlen, plrsWordVal_block_eq σ s hs]
    have hb_le : plrsSeq σ (b.length + 1) ≤ plrsSeq σ (ℓ + b.length + 1) :=
      monotone_plrsSeq σ (by omega)
    have h1 : q * plrsSeq σ (ℓ + b.length + 1) + plrsWordVal σ b <
        coeffAt σ s * plrsSeq σ (ℓ + b.length + 1) := by
      have hq1 : q + 1 ≤ coeffAt σ s := by rw [coeffAt_of_lt σ hs]; exact hq_lt
      calc
        q * plrsSeq σ (ℓ + b.length + 1) + plrsWordVal σ b
          < q * plrsSeq σ (ℓ + b.length + 1) + plrsSeq σ (ℓ + b.length + 1) := by omega
        _ = (q + 1) * plrsSeq σ (ℓ + b.length + 1) := by ring
        _ ≤ coeffAt σ s * plrsSeq σ (ℓ + b.length + 1) := Nat.mul_le_mul_right _ hq1
    have htop : (∑ i ∈ Finset.range s, coeffAt σ i * plrsSeq σ (m - i)) +
        coeffAt σ s * plrsSeq σ (ℓ + b.length + 1) =
        ∑ i ∈ Finset.range (s + 1), coeffAt σ i * plrsSeq σ (m - i) := by
      rw [Finset.sum_range_succ, show m - s = ℓ + b.length + 1 by omega]
    have hbound := range_prefix_le_plrsSeq_succ σ (m := m) (k := s + 1) (by omega) (by omega) hs
    change (∑ i ∈ Finset.range s, coeffAt σ i * plrsSeq σ (m - i)) +
        q * plrsSeq σ (ℓ + b.length + 1) + plrsWordVal σ b < plrsSeq σ (m + 1)
    omega

/-- Every nonempty legal PLRS word `a` of length `m` has represented value at least `H_m`. -/
theorem IsLegalPLRSWord.plrsSeq_le_plrsWordVal {σ : PLRSSignature} {a : List ℕ}
    (ha : IsLegalPLRSWord σ a) (hne : a ≠ []) :
    plrsSeq σ a.length ≤ plrsWordVal σ a := by
  have hpos := ha.head_pos hne
  match a with
  | [] => exact absurd rfl hne
  | x :: xs =>
    rw [plrsWordVal_cons, List.length_cons]
    have hx : 1 ≤ x := hpos
    exact le_trans (Nat.le_mul_of_pos_left _ hx) (Nat.le_add_right _ _)

/-- **Uniqueness of legal PLRS decompositions**: two legal PLRS words with the same represented
value are equal. -/
theorem IsLegalPLRSWord.eq_of_plrsWordVal_eq {σ : PLRSSignature} {a₁ a₂ : List ℕ}
    (h₁ : IsLegalPLRSWord σ a₁) (h₂ : IsLegalPLRSWord σ a₂)
    (hval : plrsWordVal σ a₁ = plrsWordVal σ a₂) : a₁ = a₂ := by
  have hlen_eq : ∀ {u v : List ℕ}, IsLegalPLRSWord σ u → IsLegalPLRSWord σ v →
      plrsWordVal σ u = plrsWordVal σ v → u.length = v.length := by
    intro u v hu hv huv
    by_cases hu0 : u = []
    · subst hu0
      by_contra hv0
      have hv_ne : v ≠ [] := List.length_pos_iff.mp (Nat.pos_of_ne_zero (Ne.symm hv0))
      have hpos : 0 < plrsSeq σ v.length := plrsSeq_pos σ (List.length_pos_iff.mpr hv_ne)
      have hle := hv.plrsSeq_le_plrsWordVal hv_ne
      rw [← huv, plrsWordVal_nil] at hle
      omega
    · by_cases hv0 : v = []
      · subst hv0
        have hpos : 0 < plrsSeq σ u.length := plrsSeq_pos σ (List.length_pos_iff.mpr hu0)
        have hle := hu.plrsSeq_le_plrsWordVal hu0
        rw [huv, plrsWordVal_nil] at hle
        omega
      · rcases lt_trichotomy u.length v.length with hlt | heq | hgt
        · have hlt1 := hu.plrsWordVal_lt
          have hmon : plrsSeq σ (u.length + 1) ≤ plrsSeq σ v.length := monotone_plrsSeq σ hlt
          have hle2 := hv.plrsSeq_le_plrsWordVal hv0
          omega
        · exact heq
        · have hlt2 := hv.plrsWordVal_lt
          have hmon : plrsSeq σ (v.length + 1) ≤ plrsSeq σ u.length := monotone_plrsSeq σ hgt
          have hle1 := hu.plrsSeq_le_plrsWordVal hu0
          omega
  have full_val : ∀ {m : ℕ} (hm : m < σ.length),
      plrsWordVal σ (List.ofFn fun i : Fin m ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hm⟩) =
        ∑ i ∈ Finset.range m, coeffAt σ i * plrsSeq σ (m - i) := by
    intro m hm
    rw [plrsWordVal_eq_sum_range, List.length_ofFn]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [List.getElem?_eq_getElem (by simp [hi]), Option.getD_some, List.getElem_ofFn,
      coeffAt_of_lt σ (Nat.lt_trans hi hm)]
  induction h₁ generalizing a₂ with
  | nil =>
    have h0 := hlen_eq IsLegalPLRSWord.nil h₂ hval
    exact (List.length_eq_zero_iff.mp h0.symm).symm
  | full m hm_pos hm_lt =>
    have hlen := hlen_eq (IsLegalPLRSWord.full m hm_pos hm_lt) h₂ hval
    rw [List.length_ofFn] at hlen
    cases h₂ with
    | nil => simp at hlen; omega
    | full m₂ hm₂_pos hm₂_lt =>
      rw [List.length_ofFn] at hlen
      subst hlen
      rfl
    | block s hs q hq_lt hq_pos ℓ hb =>
      rename_i b
      have hm_eq : m = s + 1 + ℓ + b.length := by simp at hlen; omega
      rw [full_val hm_lt, plrsWordVal_block_eq σ s hs] at hval
      have hsum_m : ∑ i ∈ Finset.range s, coeffAt σ i * plrsSeq σ (s + 1 + ℓ + b.length - i) =
          ∑ i ∈ Finset.range s, coeffAt σ i * plrsSeq σ (m - i) := by rw [hm_eq]
      rw [hsum_m] at hval
      have hb_lt : plrsWordVal σ b < plrsSeq σ (ℓ + b.length + 1) :=
        lt_of_lt_of_le hb.plrsWordVal_lt (monotone_plrsSeq σ (by omega))
      have hq1 : q + 1 ≤ coeffAt σ s := by rw [coeffAt_of_lt σ hs]; exact hq_lt
      have hstrict : (∑ i ∈ Finset.range s, coeffAt σ i * plrsSeq σ (m - i)) +
          q * plrsSeq σ (ℓ + b.length + 1) + plrsWordVal σ b <
          ∑ i ∈ Finset.range (s + 1), coeffAt σ i * plrsSeq σ (m - i) := by
        rw [Finset.sum_range_succ, show m - s = ℓ + b.length + 1 by omega]
        have hmul : (q + 1) * plrsSeq σ (ℓ + b.length + 1) ≤
            coeffAt σ s * plrsSeq σ (ℓ + b.length + 1) := Nat.mul_le_mul_right _ hq1
        nlinarith
      have hsub : ∑ i ∈ Finset.range (s + 1), coeffAt σ i * plrsSeq σ (m - i) ≤
          ∑ i ∈ Finset.range m, coeffAt σ i * plrsSeq σ (m - i) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega
  | block s₁ hs₁ q₁ hq₁_lt hq₁_pos ℓ₁ hb₁ ih =>
    rename_i b₁
    have hlen := hlen_eq (IsLegalPLRSWord.block s₁ hs₁ q₁ hq₁_lt hq₁_pos ℓ₁ hb₁) h₂ hval
    have hw₁_len :
        ((List.ofFn fun i : Fin s₁ ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs₁⟩) ++
          [q₁] ++ List.replicate ℓ₁ 0 ++ b₁).length = s₁ + 1 + ℓ₁ + b₁.length := by
      simp; omega
    cases h₂ with
    | nil =>
      rw [hw₁_len, List.length_nil] at hlen
      omega
    | full m₂ hm₂_pos hm₂_lt =>
      rw [List.length_ofFn, hw₁_len] at hlen
      rw [plrsWordVal_block_eq σ s₁ hs₁, full_val hm₂_lt, hlen] at hval
      have hb₁_lt : plrsWordVal σ b₁ < plrsSeq σ (ℓ₁ + b₁.length + 1) :=
        lt_of_lt_of_le hb₁.plrsWordVal_lt (monotone_plrsSeq σ (by omega))
      have hq₁1 : q₁ + 1 ≤ coeffAt σ s₁ := by rw [coeffAt_of_lt σ hs₁]; exact hq₁_lt
      have hstrict : (∑ i ∈ Finset.range s₁, coeffAt σ i * plrsSeq σ (m₂ - i)) +
          q₁ * plrsSeq σ (ℓ₁ + b₁.length + 1) + plrsWordVal σ b₁ <
          ∑ i ∈ Finset.range (s₁ + 1), coeffAt σ i * plrsSeq σ (m₂ - i) := by
        rw [Finset.sum_range_succ, show m₂ - s₁ = ℓ₁ + b₁.length + 1 by omega]
        have hmul : (q₁ + 1) * plrsSeq σ (ℓ₁ + b₁.length + 1) ≤
            coeffAt σ s₁ * plrsSeq σ (ℓ₁ + b₁.length + 1) := Nat.mul_le_mul_right _ hq₁1
        nlinarith
      have hsub : ∑ i ∈ Finset.range (s₁ + 1), coeffAt σ i * plrsSeq σ (m₂ - i) ≤
          ∑ i ∈ Finset.range m₂, coeffAt σ i * plrsSeq σ (m₂ - i) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega
    | block s₂ hs₂ q₂ hq₂_lt hq₂_pos ℓ₂ hb₂ =>
      rename_i b₂
      let m := s₁ + 1 + ℓ₁ + b₁.length
      have hw₂_len :
          ((List.ofFn fun i : Fin s₂ ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs₂⟩) ++
            [q₂] ++ List.replicate ℓ₂ 0 ++ b₂).length = s₂ + 1 + ℓ₂ + b₂.length := by
        simp; omega
      have hm₂ : s₂ + 1 + ℓ₂ + b₂.length = m := by rw [hw₁_len, hw₂_len] at hlen; omega
      rw [plrsWordVal_block_eq σ s₁ hs₁, plrsWordVal_block_eq σ s₂ hs₂] at hval
      change (∑ i ∈ Finset.range s₁, coeffAt σ i * plrsSeq σ (m - i)) +
          q₁ * plrsSeq σ (ℓ₁ + b₁.length + 1) + plrsWordVal σ b₁ =
        (∑ i ∈ Finset.range s₂, coeffAt σ i * plrsSeq σ ((s₂ + 1 + ℓ₂ + b₂.length) - i)) +
          q₂ * plrsSeq σ (ℓ₂ + b₂.length + 1) + plrsWordVal σ b₂ at hval
      rw [hm₂] at hval
      have hb₁_lt : plrsWordVal σ b₁ < plrsSeq σ (ℓ₁ + b₁.length + 1) :=
        lt_of_lt_of_le hb₁.plrsWordVal_lt (monotone_plrsSeq σ (by omega))
      have hb₂_lt : plrsWordVal σ b₂ < plrsSeq σ (ℓ₂ + b₂.length + 1) :=
        lt_of_lt_of_le hb₂.plrsWordVal_lt (monotone_plrsSeq σ (by omega))
      have hs_eq : s₁ = s₂ := by
        rcases lt_trichotomy s₁ s₂ with hlt_s | heq_s | hgt_s
        · have hq₁1 : q₁ + 1 ≤ coeffAt σ s₁ := by rw [coeffAt_of_lt σ hs₁]; exact hq₁_lt
          have hlhs_lt : (∑ i ∈ Finset.range s₁, coeffAt σ i * plrsSeq σ (m - i)) +
              q₁ * plrsSeq σ (ℓ₁ + b₁.length + 1) + plrsWordVal σ b₁ <
              ∑ i ∈ Finset.range (s₁ + 1), coeffAt σ i * plrsSeq σ (m - i) := by
            rw [Finset.sum_range_succ, show m - s₁ = ℓ₁ + b₁.length + 1 by omega]
            have hmul : (q₁ + 1) * plrsSeq σ (ℓ₁ + b₁.length + 1) ≤
                coeffAt σ s₁ * plrsSeq σ (ℓ₁ + b₁.length + 1) := Nat.mul_le_mul_right _ hq₁1
            nlinarith
          have hrhs_ge : ∑ i ∈ Finset.range (s₁ + 1), coeffAt σ i * plrsSeq σ (m - i) ≤
              ∑ i ∈ Finset.range s₂, coeffAt σ i * plrsSeq σ (m - i) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hlt_s)
          omega
        · exact heq_s
        · have hq₂1 : q₂ + 1 ≤ coeffAt σ s₂ := by rw [coeffAt_of_lt σ hs₂]; exact hq₂_lt
          have hrhs_lt : (∑ i ∈ Finset.range s₂, coeffAt σ i * plrsSeq σ (m - i)) +
              q₂ * plrsSeq σ (ℓ₂ + b₂.length + 1) + plrsWordVal σ b₂ <
              ∑ i ∈ Finset.range (s₂ + 1), coeffAt σ i * plrsSeq σ (m - i) := by
            rw [Finset.sum_range_succ, show m - s₂ = ℓ₂ + b₂.length + 1 by omega]
            have hmul : (q₂ + 1) * plrsSeq σ (ℓ₂ + b₂.length + 1) ≤
                coeffAt σ s₂ * plrsSeq σ (ℓ₂ + b₂.length + 1) := Nat.mul_le_mul_right _ hq₂1
            nlinarith
          have hlhs_ge : ∑ i ∈ Finset.range (s₂ + 1), coeffAt σ i * plrsSeq σ (m - i) ≤
              ∑ i ∈ Finset.range s₁, coeffAt σ i * plrsSeq σ (m - i) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hgt_s)
          omega
      subst hs_eq
      have hrem_len : ℓ₁ + b₁.length = ℓ₂ + b₂.length := by omega
      rw [← hrem_len] at hval hb₂_lt
      have hqr : q₁ * plrsSeq σ (ℓ₁ + b₁.length + 1) + plrsWordVal σ b₁ =
          q₂ * plrsSeq σ (ℓ₁ + b₁.length + 1) + plrsWordVal σ b₂ := by omega
      have hq_eq : q₁ = q₂ := by
        rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
        · have : (q₁ + 1) * plrsSeq σ (ℓ₁ + b₁.length + 1) ≤
              q₂ * plrsSeq σ (ℓ₁ + b₁.length + 1) := Nat.mul_le_mul_right _ hlt
          nlinarith
        · exact heq
        · have : (q₂ + 1) * plrsSeq σ (ℓ₁ + b₁.length + 1) ≤
              q₁ * plrsSeq σ (ℓ₁ + b₁.length + 1) := Nat.mul_le_mul_right _ hgt
          nlinarith
      subst hq_eq
      have hb_val : plrsWordVal σ b₁ = plrsWordVal σ b₂ := by omega
      have hb_eq : b₁ = b₂ := ih hb₂ hb_val
      subst hb_eq
      have hℓ_eq : ℓ₁ = ℓ₂ := by omega
      subst hℓ_eq
      rfl

/-- Auxiliary block decomposition loop scanning `s` from `0` to `min σ.length m`. -/
def plrsBlockLoop (σ : PLRSSignature) (m N : ℕ)
    (recDecomp : (m' : ℕ) → m' < m → ℕ → List ℕ) (s : ℕ) : List ℕ :=
  if hs : s < min σ.length m then
    let hs_σ : s < σ.length := lt_of_lt_of_le hs (Nat.min_le_left _ _)
    let hs_m : s < m := lt_of_lt_of_le hs (Nat.min_le_right _ _)
    let P := ∑ i ∈ Finset.range s, coeffAt σ i * plrsSeq σ (m - i)
    let step := σ.coeffs ⟨s, hs_σ⟩ * plrsSeq σ (m - s)
    if N < P + step then
      let q := (N - P) / plrsSeq σ (m - s)
      let r := (N - P) % plrsSeq σ (m - s)
      let b := recDecomp (m - s - 1) (by omega) r
      let ℓ := (m - s - 1) - b.length
      (List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs_σ⟩) ++
        [q] ++ List.replicate ℓ 0 ++ b
    else
      plrsBlockLoop σ m N recDecomp (s + 1)
  else if hm_lt : m < σ.length then
    List.ofFn fun i : Fin m ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hm_lt⟩
  else
    []
termination_by min σ.length m - s

/-- Constructive generalized Zeckendorf decomposition of `N < plrsSeq σ (m + 1)` into a legal word
of length at most `m`. -/
def plrsDecompBounded (σ : PLRSSignature) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m' + 1, N =>
    let m := m' + 1
    if N < plrsSeq σ m then
      plrsDecompBounded σ m' N
    else
      plrsBlockLoop σ m N (fun k _ r ↦ plrsDecompBounded σ k r) 0

private theorem plrsDecompBounded_spec (σ : PLRSSignature) (m : ℕ) :
    ∀ {N : ℕ}, N < plrsSeq σ (m + 1) →
      IsLegalPLRSWord σ (plrsDecompBounded σ m N) ∧
        plrsWordVal σ (plrsDecompBounded σ m N) = N ∧
        (plrsDecompBounded σ m N).length ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro N hN
    rcases m with _ | m'
    · simp only [Nat.zero_add, plrsSeq_one, Nat.lt_one_iff] at hN
      subst hN
      simp [plrsDecompBounded, IsLegalPLRSWord.nil]
    · let m := m' + 1
      rw [plrsDecompBounded]
      split_ifs with hlt_m
      · obtain ⟨hleg, hval, hlen⟩ := ih m' (Nat.lt_succ_self m') hlt_m
        exact ⟨hleg, hval, by omega⟩
      · have hm_le_N : plrsSeq σ m ≤ N := Nat.not_lt.mp hlt_m
        have hm1 : 1 ≤ m := by omega
        have hloop : ∀ (s : ℕ), s ≤ min σ.length m →
            ∑ i ∈ Finset.range s, coeffAt σ i * plrsSeq σ (m - i) ≤ N →
            let w := plrsBlockLoop σ m N (fun k _ r ↦ plrsDecompBounded σ k r) s
            IsLegalPLRSWord σ w ∧ plrsWordVal σ w = N ∧ w.length = m := by
          intro s hs_le hP_le
          induction hrem : min σ.length m - s generalizing s with
          | zero =>
            have hs_eq : s = min σ.length m := by omega
            subst hs_eq
            rw [plrsBlockLoop, dite_eq_right (Nat.lt_irrefl _)]
            by_cases hm_lt : m < σ.length
            · rw [dite_eq_left hm_lt]
              have hmin : min σ.length m = m := Nat.min_eq_right (le_of_lt hm_lt)
              rw [hmin] at hP_le
              have hsucc := plrsSeq_succ_range_of_lt σ hm1 hm_lt
              have hN_eq : N = ∑ i ∈ Finset.range m, coeffAt σ i * plrsSeq σ (m - i) := by
                change N < plrsSeq σ (m + 1) at hN
                omega
              refine ⟨IsLegalPLRSWord.full m hm1 hm_lt, ?_, List.length_ofFn⟩
              rw [plrsWordVal_eq_sum_range, List.length_ofFn, hN_eq]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              have hi_len : i < (List.ofFn fun i : Fin m ↦
                  σ.coeffs ⟨i.1, Nat.lt_trans i.2 hm_lt⟩).length := by
                simpa [List.length_ofFn] using hi
              rw [List.getElem?_eq_getElem hi_len, Option.getD_some, List.getElem_ofFn,
                coeffAt_of_lt σ (Nat.lt_trans hi hm_lt)]
            · have hm_ge : σ.length ≤ m := Nat.not_lt.mp hm_lt
              have hmin : min σ.length m = σ.length := Nat.min_eq_left hm_ge
              rw [hmin, ← plrsSeq_succ_range_of_le σ hm_ge] at hP_le
              change N < plrsSeq σ (m + 1) at hN
              omega
          | succ d ih_loop =>
            have hs_lt : s < min σ.length m := by omega
            have hs_σ : s < σ.length := lt_of_lt_of_le hs_lt (Nat.min_le_left _ _)
            have hs_m : s < m := lt_of_lt_of_le hs_lt (Nat.min_le_right _ _)
            rw [plrsBlockLoop, dite_eq_left hs_lt]
            dsimp only
            by_cases hN_step :
                N < (∑ i ∈ Finset.range s, coeffAt σ i * plrsSeq σ (m - i)) +
                  σ.coeffs ⟨s, hs_σ⟩ * plrsSeq σ (m - s)
            · rw [ite_eq_left hN_step]
              let P := ∑ i ∈ Finset.range s, coeffAt σ i * plrsSeq σ (m - i)
              let step := σ.coeffs ⟨s, hs_σ⟩ * plrsSeq σ (m - s)
              let Hms := plrsSeq σ (m - s)
              have hHms_pos : 0 < Hms := plrsSeq_pos σ (by omega)
              let q := (N - P) / Hms
              let r := (N - P) % Hms
              have hr_lt : r < plrsSeq σ ((m - s - 1) + 1) := by
                have hms : (m - s - 1) + 1 = m - s := by omega
                rw [hms]
                exact Nat.mod_lt _ hHms_pos
              obtain ⟨hb_leg, hb_val, hb_len⟩ := ih (m - s - 1) (by omega) hr_lt
              let b := plrsDecompBounded σ (m - s - 1) r
              let ℓ := (m - s - 1) - b.length
              have hb_len' : b.length ≤ m - s - 1 := hb_len
              have hq_lt : q < σ.coeffs ⟨s, hs_σ⟩ := by
                refine (Nat.div_lt_iff_lt_mul hHms_pos).mpr ?_
                have : N - P < step := by change N < P + step at hN_step; omega
                simpa [step, Hms] using this
              have hq_pos : s = 0 → 0 < q := by
                rintro rfl
                have hP0 : P = 0 := by simp [P]
                refine Nat.div_pos ?_ hHms_pos
                simpa [hP0, Hms] using hm_le_N
              refine ⟨IsLegalPLRSWord.block s hs_σ q hq_lt hq_pos ℓ hb_leg, ?_, ?_⟩
              · rw [plrsWordVal_block_eq σ s hs_σ, hb_val]
                have hlen1 : s + 1 + ℓ + b.length = m := by omega
                have hlen2 : ℓ + b.length + 1 = m - s := by omega
                rw [hlen1, hlen2]
                have hdiv : q * Hms + r = N - P := by
                  simpa [q, r, Hms, mul_comm] using Nat.div_add_mod (N - P) Hms
                change P + q * Hms + r = N
                omega
              · simp only [List.length_append, List.length_ofFn, List.length_singleton,
                  List.length_replicate]
                change s + 1 + ℓ + b.length = m
                omega
            · rw [ite_eq_right hN_step]
              have hnext : ∑ i ∈ Finset.range (s + 1), coeffAt σ i * plrsSeq σ (m - i) ≤ N := by
                rw [Finset.sum_range_succ, coeffAt_of_lt σ hs_σ]
                exact Nat.not_lt.mp hN_step
              exact ih_loop (s + 1) (by omega) hnext (by omega)
        obtain ⟨hleg, hval, hlen⟩ := hloop 0 (Nat.zero_le _) (by simp)
        exact ⟨hleg, hval, le_of_eq hlen⟩

/-- Generalized Zeckendorf greedy decomposition associated to a PLRS `σ`. -/
def plrsGreedy (σ : PLRSSignature) (N : ℕ) : List ℕ :=
  plrsDecompBounded σ N N

@[simp, grind =]
theorem plrsGreedy_zero (σ : PLRSSignature) : plrsGreedy σ 0 = [] := by
  simp [plrsGreedy, plrsDecompBounded]

theorem isLegalPLRSWord_plrsGreedy {σ : PLRSSignature} (hnd : σ.IsNonDegenerate) (N : ℕ) :
    IsLegalPLRSWord σ (plrsGreedy σ N) := by
  have hlt : N < plrsSeq σ (N + 1) := by
    have := le_plrsSeq_of_isNonDegenerate hnd (n := N + 1) (by omega)
    omega
  exact (plrsDecompBounded_spec σ N hlt).1

theorem plrsWordVal_plrsGreedy {σ : PLRSSignature} (hnd : σ.IsNonDegenerate) (N : ℕ) :
    plrsWordVal σ (plrsGreedy σ N) = N := by
  have hlt : N < plrsSeq σ (N + 1) := by
    have := le_plrsSeq_of_isNonDegenerate hnd (n := N + 1) (by omega)
    omega
  exact (plrsDecompBounded_spec σ N hlt).2.1

/-- **Generalized Zeckendorf Theorem for PLRSs** (Kologlu et al.): for every non-degenerate PLRS
`σ` and every natural number `N`, `plrsGreedy σ N` is the unique legal PLRS word whose represented
value equals `N`. -/
theorem isLegalPLRSWord_and_plrsWordVal_eq_iff {σ : PLRSSignature} (hnd : σ.IsNonDegenerate)
    {a : List ℕ} {N : ℕ} :
    IsLegalPLRSWord σ a ∧ plrsWordVal σ a = N ↔ a = plrsGreedy σ N := by
  constructor
  · rintro ⟨ha, rfl⟩
    exact ha.eq_of_plrsWordVal_eq (isLegalPLRSWord_plrsGreedy hnd _)
      (plrsWordVal_plrsGreedy hnd _).symm
  · rintro rfl
    exact ⟨isLegalPLRSWord_plrsGreedy hnd N, plrsWordVal_plrsGreedy hnd N⟩

/-- The maximum value represented by a legal PLRS word of length at most `m` is `H_{m+1} - 1`, and
this bound is attained by `plrsDecompBounded σ m (plrsSeq σ (m + 1) - 1)`. -/
theorem exists_isLegalPLRSWord_max_val_of_length_le (σ : PLRSSignature) (m : ℕ) :
    (∀ a : List ℕ, IsLegalPLRSWord σ a → a.length ≤ m →
      plrsWordVal σ a ≤ plrsSeq σ (m + 1) - 1) ∧
    ∃ a : List ℕ, IsLegalPLRSWord σ a ∧ a.length ≤ m ∧
      plrsWordVal σ a = plrsSeq σ (m + 1) - 1 := by
  refine ⟨fun a ha hlen ↦ ?_, ?_⟩
  · have hlt := ha.plrsWordVal_lt
    have hmon := monotone_plrsSeq σ (Nat.add_le_add_right hlen 1)
    omega
  · have hpos : 0 < plrsSeq σ (m + 1) := plrsSeq_pos σ (by omega)
    have hlt : plrsSeq σ (m + 1) - 1 < plrsSeq σ (m + 1) := by omega
    obtain ⟨hleg, hval, hlen⟩ := plrsDecompBounded_spec σ m hlt
    exact ⟨plrsDecompBounded σ m (plrsSeq σ (m + 1) - 1), hleg, hlen, hval⟩

/-! ### Section 3: Specialization to the `k`-bonacci PLRS -/

theorem isNonDegenerate_kbonacciSignature {k : ℕ} (hk : 2 ≤ k) :
    (kbonacciSignature k (by omega)).IsNonDegenerate :=
  PLRSSignature.isNonDegenerate_of_two_le_length hk

theorem antitone_kbonacciSignature (k : ℕ) (hk : 1 ≤ k) :
    Antitone (kbonacciSignature k hk).coeffs :=
  fun _ _ _ ↦ le_rfl

/-- Any integer sequence `x : ℤ → ℤ` satisfying the `k`-bonacci initial conditions
`x j = 0` for `-k + 2 ≤ j ≤ 0`, `x 1 = 1`, and `x n = ∑ i : Fin k, x (n - (i + 1))` agrees with
`plrsSeq (kbonacciSignature k hk)` via `x (n + 1) = plrsSeq (kbonacciSignature k hk) n` for all
`1 ≤ n`. -/
theorem eq_plrsSeq_kbonacciSignature_of_rec {k : ℕ} (hk : 1 ≤ k) (x : ℤ → ℤ)
    (hinit : ∀ j : ℤ, -(k : ℤ) + 2 ≤ j → j ≤ 0 → x j = 0)
    (hone : x 1 = 1)
    (hrec : ∀ n : ℤ, x n = ∑ i : Fin k, x (n - ((i.1 : ℤ) + 1))) :
    ∀ {n : ℕ}, 1 ≤ n → x ((n : ℤ) + 1) = (plrsSeq (kbonacciSignature k hk) n : ℤ) := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · change x 2 = (plrsSeq (kbonacciSignature k hk) 1 : ℤ)
      rw [hrec 2, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ x (2 - ((i : ℤ) + 1))),
        Finset.range_eq_Ico]
      have hunion : Finset.Ico 0 k = Finset.Ico 0 1 ∪ Finset.Ico 1 k :=
        (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le 1) hk).symm
      have hdisj : Disjoint (Finset.Ico 0 1) (Finset.Ico 1 k) := by
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        rw [Finset.mem_Ico] at hi₁ hi₂
        omega
      rw [hunion, Finset.sum_union hdisj]
      have h0 : ∑ i ∈ Finset.Ico 1 k, x ((2 : ℤ) - ((i : ℤ) + 1)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        exact hinit _ (by omega) (by omega)
      simp [hone, h0]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm1 : 1 ≤ m := by omega
      rw [hrec (((m + 1 : ℕ) : ℤ) + 1),
        Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ x (((m + 1 : ℕ) : ℤ) + 1 - ((i : ℤ) + 1)))]
      by_cases hlt : m < k
      · rw [plrsSeq_succ_range_of_lt (kbonacciSignature k hk) hm1 hlt]
        conv_rhs => rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum]
        have hsum_k : (∑ i ∈ Finset.range m,
            ((coeffAt (kbonacciSignature k hk) i *
              plrsSeq (kbonacciSignature k hk) (m - i) : ℕ) : ℤ)) =
            ∑ i ∈ Finset.range m, (plrsSeq (kbonacciSignature k hk) (m - i) : ℤ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [coeffAt_of_lt _ (Nat.lt_trans hi hlt), kbonacciSignature_coeffs, one_mul]
        rw [hsum_k]
        have hzero : ∑ i ∈ Finset.Ico (m + 1) k,
            x (((m + 1 : ℕ) : ℤ) + 1 - ((i : ℤ) + 1)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          exact hinit _ (by omega) (by omega)
        have hdisj : Disjoint (Finset.Ico 0 (m + 1)) (Finset.Ico (m + 1) k) := by
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          rw [Finset.mem_Ico] at hi₁ hi₂
          omega
        rw [Finset.range_eq_Ico]
        have hunion : Finset.Ico 0 k = Finset.Ico 0 (m + 1) ∪ Finset.Ico (m + 1) k :=
          (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega : m + 1 ≤ k)).symm
        rw [hunion, Finset.sum_union hdisj, hzero, add_zero, ← Finset.range_eq_Ico,
          Finset.sum_range_succ]
        have hlast : x (((m + 1 : ℕ) : ℤ) + 1 - ((m : ℤ) + 1)) = 1 := by
          have : (((m + 1 : ℕ) : ℤ) + 1 - ((m : ℤ) + 1)) = 1 := by push_cast; ring
          rw [this, hone]
        rw [hlast]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hidx : (((m + 1 : ℕ) : ℤ) + 1 - ((i : ℤ) + 1)) = ((m - i : ℕ) : ℤ) + 1 := by
          push_cast [le_of_lt hi]
          ring
        rw [hidx, ih (m - i) (by omega) (by omega)]
      · have hge : k ≤ m := Nat.not_lt.mp hlt
        rw [plrsSeq_succ_range_of_le (kbonacciSignature k hk) hge, Nat.cast_sum]
        have hsum_k : (∑ i ∈ Finset.range (kbonacciSignature k hk).length,
            ((coeffAt (kbonacciSignature k hk) i *
              plrsSeq (kbonacciSignature k hk) (m - i) : ℕ) : ℤ)) =
            ∑ i ∈ Finset.range k, (plrsSeq (kbonacciSignature k hk) (m - i) : ℤ) := by
          rw [kbonacciSignature_length]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [coeffAt_of_lt _ hi, kbonacciSignature_coeffs, one_mul]
        rw [hsum_k]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hidx : (((m + 1 : ℕ) : ℤ) + 1 - ((i : ℤ) + 1)) = ((m - i : ℕ) : ℤ) + 1 := by
          push_cast [le_trans (le_of_lt hi) hge]
          ring
        rw [hidx, ih (m - i) (by omega) (by omega)]

/-- Predicate stating that a word `a : List ℕ` contains no block of `k` consecutive `1`s. -/
def HasNoKConsecOnes (k : ℕ) (a : List ℕ) : Prop :=
  ∀ i : ℕ, (hi : i + k ≤ a.length) →
    ∃ j : Fin k, a[i + j.1]'(lt_of_lt_of_le (Nat.add_lt_add_left j.2 i) hi) ≠ 1

@[simp, grind =]
theorem hasNoKConsecOnes_iff (k : ℕ) (a : List ℕ) :
    HasNoKConsecOnes k a ↔
      ∀ i : ℕ, (hi : i + k ≤ a.length) →
        ∃ j : Fin k, a[i + j.1]'(lt_of_lt_of_le (Nat.add_lt_add_left j.2 i) hi) ≠ 1 :=
  Iff.rfl

private theorem split_leading_zeros (u : List ℕ) :
    ∃ (ℓ : ℕ) (b : List ℕ), u = List.replicate ℓ 0 ++ b ∧
      (b = [] ∨ ∃ hne : b ≠ [], b[0]'(List.length_pos_iff.mpr hne) ≠ 0) := by
  induction u with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons x xs ih =>
    by_cases hx0 : x = 0
    · subst hx0
      obtain ⟨ℓ, b, hxs, hb⟩ := ih
      exact ⟨ℓ + 1, b, by simp [List.replicate_succ, hxs], hb⟩
    · exact ⟨0, x :: xs, rfl, Or.inr ⟨List.cons_ne_nil x xs, hx0⟩⟩

private theorem find_first_ne_one (a : List ℕ) :
    (∀ i : Fin a.length, a[i] = 1) ∨
      ∃ (s : ℕ) (hs : s < a.length),
        (∀ (i : ℕ) (hi : i < s), a[i]'(Nat.lt_trans hi hs) = 1) ∧ a[s]'hs ≠ 1 := by
  induction a with
  | nil => exact Or.inl fun i ↦ Fin.elim0 i
  | cons x xs ih =>
    by_cases hx1 : x = 1
    · subst hx1
      rcases ih with hall | ⟨s, hs, hpre, hne⟩
      · left
        intro ⟨i, hi⟩
        rcases i with _ | i
        · rfl
        · exact hall ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      · right
        refine ⟨s + 1, Nat.succ_lt_succ hs, ?_, hne⟩
        intro i hi
        rcases i with _ | i
        · rfl
        · exact hpre i (Nat.lt_of_succ_lt_succ hi)
    · exact Or.inr ⟨0, Nat.succ_pos _, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), hx1⟩

/-- Legal words of `kbonacciSignature k hk` are precisely `[]` and nonempty `{0, 1}`-words starting
with `1` that contain no `k` consecutive `1`s. -/
theorem isLegalPLRSWord_kbonacciSignature_iff {k : ℕ} (hk : 1 ≤ k) (a : List ℕ) :
    IsLegalPLRSWord (kbonacciSignature k hk) a ↔
      a = [] ∨
      (∃ hne : a ≠ [], a[0]'(List.length_pos_iff.mpr hne) = 1 ∧
        (∀ x ∈ a, x ≤ 1) ∧ HasNoKConsecOnes k a) := by
  constructor
  · intro ha
    induction ha with
    | nil => exact Or.inl rfl
    | full m hm_pos hm_lt =>
      right
      have hne : (List.ofFn fun i : Fin m ↦
          (kbonacciSignature k hk).coeffs ⟨i.1, Nat.lt_trans i.2 hm_lt⟩) ≠ [] := by
        simp [Nat.pos_iff_ne_zero.mp hm_pos]
      have hm_lt_k : m < k := by simpa using hm_lt
      refine ⟨hne, ?_, ?_, ?_⟩
      · simp only [List.getElem_ofFn]; exact kbonacciSignature_coeffs k hk _
      · intro x hx
        rw [List.mem_ofFn] at hx
        rcases hx with ⟨i, rfl⟩
        rw [kbonacciSignature_coeffs]
      · intro i hi
        rw [List.length_ofFn] at hi
        omega
    | block s hs q hq_lt hq_pos ℓ hb ih =>
      rename_i b
      have hs_k : s < k := by simpa using hs
      have hq0 : q = 0 := by
        have h1 : (kbonacciSignature k hk).coeffs ⟨s, hs⟩ = 1 := kbonacciSignature_coeffs k hk _
        omega
      subst hq0
      have hs_pos : 0 < s := by
        by_contra h0
        have := hq_pos (by omega)
        omega
      let w := (List.ofFn fun i : Fin s ↦
          (kbonacciSignature k hk).coeffs ⟨i.1, Nat.lt_trans i.2 hs⟩) ++
        [0] ++ List.replicate ℓ 0 ++ b
      have hw_len : w.length = s + 1 + ℓ + b.length := by simp [w]; omega
      have hne : w ≠ [] := List.length_pos_iff.mp (by omega)
      right
      refine ⟨hne, ?_, ?_, ?_⟩
      · have hlen0 : 0 < (List.ofFn fun i : Fin s ↦
            (kbonacciSignature k hk).coeffs ⟨i.1, Nat.lt_trans i.2 hs⟩).length := by
          simpa using hs_pos
        simp only [List.append_assoc, List.getElem_append_left hlen0, List.getElem_ofFn]
        exact kbonacciSignature_coeffs k hk _
      · intro x hx
        simp only [List.mem_append, List.mem_ofFn, List.mem_singleton, List.mem_replicate] at hx
        rcases hx with ((⟨i, rfl⟩ | rfl) | ⟨_, rfl⟩) | hxb
        · rw [kbonacciSignature_coeffs]
        · exact Nat.zero_le 1
        · exact Nat.zero_le 1
        · rcases ih with rfl | ⟨_, _, hle_b, _⟩
          · simp at hxb
          · exact hle_b x hxb
      · intro i hi
        have hi_w : i + k ≤ w.length := hi
        by_cases his : i ≤ s
        · refine ⟨⟨s - i, by omega⟩, ?_⟩
          have hidx : i + (s - i) = s := by omega
          have hws : w[i + (s - i)]'(by rw [hw_len]; omega) = 0 := by
            simp [hidx, w, List.append_assoc]
          rw [hws]
          decide
        · by_cases hiℓ : i < s + 1 + ℓ
          · refine ⟨⟨0, hk⟩, ?_⟩
            let pref := (List.ofFn fun i : Fin s ↦
                (kbonacciSignature k hk).coeffs ⟨i.1, Nat.lt_trans i.2 hs⟩) ++ [0]
            have hp : pref.length = s + 1 := by simp [pref]
            have hw_eq : w = pref ++ (List.replicate ℓ 0 ++ b) := by
              simp [w, pref, List.append_assoc]
            have hw0 : w[i + 0]'(by rw [hw_len]; omega) = 0 := by
              have hc : w[i + 0]'(by rw [hw_len]; omega) =
                  (pref ++ (List.replicate ℓ 0 ++ b))[i]'(by rw [← hw_eq, hw_len]; omega) :=
                List.getElem_of_eq hw_eq (by rw [hw_len]; omega)
              rw [hc, List.getElem_append_right (by omega),
                List.getElem_append_left (by simp [hp]; omega), List.getElem_replicate]
            intro h1
            exact absurd (hw0.symm.trans h1) (by decide)
          · rcases ih with rfl | ⟨_, _, _, hno_b⟩
            · rw [hw_len, List.length_nil] at hi_w; omega
            · obtain ⟨j, hj⟩ := hno_b (i - (s + 1 + ℓ)) (by rw [hw_len] at hi_w; omega)
              refine ⟨j, ?_⟩
              let pref := (List.ofFn fun i : Fin s ↦
                  (kbonacciSignature k hk).coeffs ⟨i.1, Nat.lt_trans i.2 hs⟩) ++
                [0] ++ List.replicate ℓ 0
              have hp : pref.length = s + 1 + ℓ := by simp [pref]; omega
              have hw_eq : w = pref ++ b := by simp [w, pref, List.append_assoc]
              have hget : w[i + j.1]'(by rw [hw_len]; omega) =
                  b[i - (s + 1 + ℓ) + j.1]'(by rw [hw_len] at hi_w; omega) := by
                have hc : w[i + j.1]'(by rw [hw_len]; omega) =
                    (pref ++ b)[i + j.1]'(by rw [← hw_eq, hw_len]; omega) :=
                  List.getElem_of_eq hw_eq (by rw [hw_len]; omega)
                rw [hc, List.getElem_append_right (by omega)]
                simp only [hp]
                congr 1
                omega
              exact hget ▸ hj
  · suffices h : ∀ (n : ℕ) (a : List ℕ), a.length = n →
        (a = [] ∨
          (∃ hne : a ≠ [], a[0]'(List.length_pos_iff.mpr hne) = 1 ∧
            (∀ x ∈ a, x ≤ 1) ∧ HasNoKConsecOnes k a)) →
        IsLegalPLRSWord (kbonacciSignature k hk) a from h a.length a rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a hlen hcond
      rcases hcond with rfl | ⟨hne, hhead, hle, hno⟩
      · exact IsLegalPLRSWord.nil
      · rcases find_first_ne_one a with hall | ⟨s, hs, hpre, hs_ne⟩
        · have hlt_k : a.length < k := by
            by_contra hge
            obtain ⟨j, hj⟩ := hno 0 (by omega)
            have hj0 : a[0 + j.1]'(by omega) = 1 := by
              simpa [Nat.zero_add] using hall ⟨j.1, by omega⟩
            exact hj hj0
          have ha_eq : a = List.ofFn fun i : Fin a.length ↦
              (kbonacciSignature k hk).coeffs ⟨i.1, Nat.lt_trans i.2 hlt_k⟩ :=
            List.ext_getElem (by simp) fun i hi _ ↦ by
              rw [List.getElem_ofFn, kbonacciSignature_coeffs]
              exact hall ⟨i, hi⟩
          rw [ha_eq]
          exact IsLegalPLRSWord.full a.length (List.length_pos_iff.mpr hne) hlt_k
        · have hs_pos : 0 < s := by
            by_contra h0
            have hs0 : s = 0 := by omega
            subst hs0
            exact hs_ne hhead
          have hs_lt_k : s < k := by
            by_contra hge
            obtain ⟨j, hj⟩ := hno 0 (by omega)
            have hj0 : a[0 + j.1]'(by omega) = 1 := by
              simpa [Nat.zero_add] using hpre j.1 (by omega)
            exact hj hj0
          have has0 : a[s]'hs = 0 := by
            have h1 := hle (a[s]'hs) (List.getElem_mem hs)
            omega
          obtain ⟨ℓ, b, hdrop, hb_head⟩ := split_leading_zeros (a.drop (s + 1))
          have hdrop_len : (a.drop (s + 1)).length = ℓ + b.length := by
            rw [hdrop, List.length_append, List.length_replicate]
          have ha_split : a =
              (List.ofFn fun i : Fin s ↦
                (kbonacciSignature k hk).coeffs ⟨i.1, Nat.lt_trans i.2 hs_lt_k⟩) ++
                [0] ++ List.replicate ℓ 0 ++ b := by
            have htake : a.take (s + 1) =
                (List.ofFn fun i : Fin s ↦
                  (kbonacciSignature k hk).coeffs ⟨i.1, Nat.lt_trans i.2 hs_lt_k⟩) ++ [0] := by
              refine List.ext_getElem (by simp; omega) fun idx hidx₁ hidx₂ ↦ ?_
              by_cases hlt_s : idx < s
              · simp only [List.getElem_take]
                rw [List.getElem_append_left (by simpa [List.length_ofFn] using hlt_s),
                  List.getElem_ofFn, hpre idx hlt_s]
                exact (kbonacciSignature_coeffs k hk _).symm
              · have hidx_eq : idx = s := by simp at hidx₁; omega
                subst hidx_eq
                simp [has0]
            conv_lhs => rw [← List.take_append_drop (s + 1) a]
            rw [htake, hdrop]
            simp [List.append_assoc]
          have hb_leg : IsLegalPLRSWord (kbonacciSignature k hk) b := by
            rcases hb_head with rfl | ⟨hb_ne, hb0_ne⟩
            · exact IsLegalPLRSWord.nil
            · refine ih b.length (by simp at hdrop_len; omega) b rfl (Or.inr ?_)
              have hb_mem : ∀ x ∈ b, x ∈ a := by
                intro x hx
                rw [ha_split]
                simp [hx]
              have hb0_le : b[0]'(List.length_pos_iff.mpr hb_ne) ≤ 1 :=
                hle _ (hb_mem _ (List.getElem_mem _))
              refine ⟨hb_ne, by omega, fun x hx ↦ hle x (hb_mem x hx), ?_⟩
              intro i hi
              obtain ⟨j, hj⟩ := hno (s + 1 + ℓ + i) (by simp at hdrop_len; omega)
              refine ⟨j, ?_⟩
              let pref := (List.ofFn fun i : Fin s ↦
                  (kbonacciSignature k hk).coeffs ⟨i.1, Nat.lt_trans i.2 hs_lt_k⟩) ++
                [0] ++ List.replicate ℓ 0
              have hp : pref.length = s + 1 + ℓ := by simp [pref]; omega
              have ha_pref : a = pref ++ b := by
                simpa [pref, List.append_assoc] using ha_split
              have hget : a[s + 1 + ℓ + i + j.1]'(by simp at hdrop_len; omega) =
                  b[i + j.1]'(by omega) := by
                have hc : a[s + 1 + ℓ + i + j.1]'(by simp at hdrop_len; omega) =
                    (pref ++ b)[s + 1 + ℓ + i + j.1]'(by
                      rw [← ha_pref]; simp at hdrop_len; omega) :=
                  List.getElem_of_eq ha_pref (by simp at hdrop_len; omega)
                rw [hc, List.getElem_append_right (by omega)]
                simp only [hp]
                congr 1
                omega
              exact hget ▸ hj
          rw [ha_split]
          exact IsLegalPLRSWord.block s hs_lt_k 0 Nat.one_pos (fun h0 ↦ absurd h0 (by omega))
            ℓ hb_leg

end Papers.arxiv_2510_15923
