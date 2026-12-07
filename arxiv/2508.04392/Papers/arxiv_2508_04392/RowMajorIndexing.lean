module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lunji Song, Zilan Cheng, Juan Diego
   Toscano, Li-Lian Wang, "Explicit Construction of Approximate Kolmogorov Superpositions with
   C2 Smoothness", arXiv:2508.04392, https://arxiv.org/abs/2508.04392. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04392.HypercubeGeometry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row-Major Multi-Index Bijections and Carry Arithmetic

Formalization of the row-major ordering bijections on both the full `(N + 1)^d` hypercube grid
`[-1, N - 1]^d` and the active non-degenerate hypercube grid `(activeIndexSet N q)^d` from Section
3.2 of *Explicit Construction of Approximate Kolmogorov Superpositions with C2 Smoothness*
(`arXiv:2508.04392v2`) under standard Lean axioms.

## Main declarations

* `rowMajorTuple`, `rowMajorIndex`: explicit row-major bijection between `Fin ((N + 1) ^ d)` and
  `[-1, N - 1]^d` where coordinate `0` (`j_1`) varies fastest.
* `rowMajorIndex_lt`, `rowMajorTuple_rowMajorIndex`, `rowMajorIndex_rowMajorTuple`: two-sided
  bijection identities, plus endpoint and same-row neighbor formulas
  `rowMajorIndex_update_zero_add_one` and `rowMajorIndex_update_zero_sub_one`.
* `activeGridBase`, `activeGridOffset`, `activeRowMajorTuple`: active-grid row-major enumeration
  for `(activeIndexSet N q)^d`.
* `exists_rowMajor_carry`, `exists_activeRowMajor_carry`: coordinate carry decomposition between
  consecutive row-major indices `k` and `k + 1`.

## Source correspondence

* Eq. (3.7), Eqs. (3.11)–(3.12), Section 3.2 row-major ordering:
  `rowMajorTuple`, `rowMajorIndex`, `activeRowMajorTuple`, `exists_rowMajor_carry`,
  `exists_activeRowMajor_carry`.

## Formalization Notes

None for row-major indexing.
-/

public section

namespace Papers.arxiv_2508_04392

open Set

/-! ### Base-`M` digit expansion helpers -/

private lemma div_pow_succ (M k : ℕ) {d : ℕ} (p : Fin d) :
    k / M ^ (p.succ : ℕ) = (k / M) / M ^ p.1 := by
  rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]

private lemma exists_digit_carry :
    ∀ {d : ℕ} {M k : ℕ}, 1 ≤ M → k + 1 < M ^ d →
      ∃ p : Fin d,
        (k / M ^ p.1) % M + 1 < M ∧
          (∀ m : Fin d, m < p →
            (k / M ^ m.1) % M = M - 1 ∧ ((k + 1) / M ^ m.1) % M = 0) ∧
          ((k + 1) / M ^ p.1) % M = (k / M ^ p.1) % M + 1 ∧
          ∀ l : Fin d, p < l → ((k + 1) / M ^ l.1) % M = (k / M ^ l.1) % M
  | 0, M, k, _, hk => by simp at hk
  | d + 1, M, k, hM, hk => by
    have hmod : k % M < M := Nat.mod_lt k hM
    have hdm := Nat.div_add_mod k M
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hmod) with hlt | heq
    · have hdiv_eq : (k + 1) / M = k / M := by
        have hk_decomp : k + 1 = M * (k / M) + (k % M + 1) := by linarith
        rw [hk_decomp, Nat.mul_add_div hM, Nat.div_eq_of_lt hlt, add_zero]
      have hmod_eq : (k + 1) % M = k % M + 1 := by
        have hk_decomp : k + 1 = (k % M + 1) + M * (k / M) := by linarith
        rw [hk_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      refine ⟨0, ?_, ?_, ?_, ?_⟩
      · simpa using hlt
      · intro m hm
        exact absurd hm (Fin.not_lt_zero m)
      · simpa using hmod_eq
      · intro l hl
        rcases Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp hl) with ⟨p', rfl⟩
        rw [div_pow_succ, div_pow_succ, hdiv_eq]
    · have hk1 : k + 1 = M * (k / M + 1) := by
        have h1 : k % M + 1 = M := heq
        nlinarith
      have hdiv_eq : (k + 1) / M = k / M + 1 := by
        rw [hk1, Nat.mul_div_right _ hM]
      have hmod_eq : (k + 1) % M = 0 := by
        rw [hk1, Nat.mul_mod_right]
      have hk_div : k / M + 1 < M ^ d := by
        rw [pow_succ', hk1] at hk
        exact (Nat.mul_lt_mul_left hM).mp hk
      rcases exists_digit_carry hM hk_div with ⟨p', hp'_lt, hp'_low, hp'_eq, hp'_hi⟩
      refine ⟨p'.succ, ?_, ?_, ?_, ?_⟩
      · rw [div_pow_succ]
        exact hp'_lt
      · intro m hm
        refine Fin.cases ?_ (fun m' hm' ↦ ?_) m hm
        · intro _
          simp only [Fin.val_zero, pow_zero, Nat.div_one]
          exact ⟨by omega, hmod_eq⟩
        · rw [Fin.succ_lt_succ_iff] at hm'
          rw [div_pow_succ, div_pow_succ, hdiv_eq]
          exact hp'_low m' hm'
      · rw [div_pow_succ, div_pow_succ, hdiv_eq]
        exact hp'_eq
      · intro l hl
        have hl_ne : l ≠ 0 := by
          intro h0
          rw [h0] at hl
          exact Fin.not_lt_zero _ hl
        rcases Fin.exists_succ_eq.mpr hl_ne with ⟨l', rfl⟩
        rw [Fin.succ_lt_succ_iff] at hl
        rw [div_pow_succ, div_pow_succ, hdiv_eq]
        exact hp'_hi l' hl

private lemma sum_digits_eq :
    ∀ {d : ℕ} (M k : ℕ), 1 ≤ M → k < M ^ d →
      (∑ p : Fin d, ((k / M ^ p.1) % M) * M ^ p.1) = k
  | 0, M, k, _, hk => by
    simp only [pow_zero, Nat.lt_one_iff] at hk
    simp [hk]
  | d + 1, M, k, hM, hk => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one]
    have hdiv_lt : k / M < M ^ d := by
      rw [Nat.div_lt_iff_lt_mul hM, mul_comm, ← pow_succ']
      exact hk
    have htail :
        (∑ i : Fin d, ((k / M ^ (i.succ : ℕ)) % M) * M ^ (i.succ : ℕ)) =
          M * ∑ i : Fin d, (((k / M) / M ^ i.1) % M) * M ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow_succ, Fin.val_succ, pow_succ']
      ring
    rw [htail, sum_digits_eq M (k / M) hM hdiv_lt, add_comm]
    exact Nat.div_add_mod k M

private lemma digits_of_sum :
    ∀ {d : ℕ} (M : ℕ) (u : Fin d → ℕ), 1 ≤ M → (∀ p, u p < M) →
      (∑ p : Fin d, u p * M ^ p.1) < M ^ d ∧
        ∀ q : Fin d, ((∑ p : Fin d, u p * M ^ p.1) / M ^ q.1) % M = u q
  | 0, M, u, _, _ => ⟨by simp, fun q ↦ Fin.elim0 q⟩
  | d + 1, M, u, hM, hu => by
    rcases digits_of_sum M (fun i : Fin d ↦ u i.succ) hM (fun i ↦ hu i.succ) with
      ⟨hsum_lt, hdig⟩
    let S : ℕ := ∑ i : Fin d, u i.succ * M ^ i.1
    have hexpr : (∑ p : Fin (d + 1), u p * M ^ p.1) = u 0 + M * S := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ']
      ring
    have hu0 : u 0 < M := hu 0
    refine ⟨?_, fun q ↦ ?_⟩
    · rw [hexpr, pow_succ']
      have : S + 1 ≤ M ^ d := Nat.succ_le_of_lt hsum_lt
      nlinarith
    · rw [hexpr]
      refine Fin.cases ?_ (fun i ↦ ?_) q
      · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hu0]
      · rw [div_pow_succ, add_comm (u 0), Nat.mul_add_div hM, Nat.div_eq_of_lt hu0, add_zero]
        exact hdig i

/-! ### Full-grid row-major indexing on `[-1, N - 1]^d` -/

/-- Row-major multi-index `j^{(k)} ∈ {-1, …, N - 1}^d` for `k : Fin ((N + 1) ^ d)` (`p = 0` varies
fastest). -/
@[nolint defsWithUnderscore]
def rowMajorTuple (d N : ℕ) (k : Fin ((N + 1) ^ d)) (p : Fin d) : ℤ :=
  (((k.1 / (N + 1) ^ p.1) % (N + 1) : ℕ) : ℤ) - 1

theorem rowMajorTuple_def (d N : ℕ) :
    rowMajorTuple d N = fun k p ↦ (((k.1 / (N + 1) ^ p.1) % (N + 1) : ℕ) : ℤ) - 1 := by rfl

@[simp]
theorem rowMajorTuple_apply (d N : ℕ) (k : Fin ((N + 1) ^ d)) (p : Fin d) :
    rowMajorTuple d N k p = (((k.1 / (N + 1) ^ p.1) % (N + 1) : ℕ) : ℤ) - 1 := by rfl

/-- Row-major linear index in `{0, …, (N + 1)^d - 1}` of a tuple `j : Fin d → ℤ`. -/
@[nolint defsWithUnderscore]
def rowMajorIndex (d N : ℕ) (j : Fin d → ℤ) : ℕ :=
  ∑ p : Fin d, (j p + 1).toNat * (N + 1) ^ p.1

theorem rowMajorIndex_def (d N : ℕ) :
    rowMajorIndex d N = fun j ↦ ∑ p : Fin d, (j p + 1).toNat * (N + 1) ^ p.1 := by rfl

@[simp]
theorem rowMajorIndex_apply (d N : ℕ) (j : Fin d → ℤ) :
    rowMajorIndex d N j = ∑ p : Fin d, (j p + 1).toNat * (N + 1) ^ p.1 := by rfl

/-- Every coordinate of `rowMajorTuple d N k` lies in `[-1, N - 1]`. -/
theorem rowMajorTuple_mem_Icc (d N : ℕ) (k : Fin ((N + 1) ^ d)) (p : Fin d) :
    rowMajorTuple d N k p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1) := by
  rw [rowMajorTuple_apply, mem_Icc]
  have hlt : (k.1 / (N + 1) ^ p.1) % (N + 1) < N + 1 := Nat.mod_lt _ (Nat.succ_pos N)
  omega

/-- First row-major multi-index is `(-1, …, -1)`. -/
theorem rowMajorTuple_zero (d N : ℕ) (p : Fin d) :
    rowMajorTuple d N ⟨0, pow_pos (Nat.succ_pos N) d⟩ p = -1 := by
  simp [rowMajorTuple_apply]

/-- Last row-major multi-index is `(N - 1, …, N - 1)`. -/
theorem rowMajorTuple_last (d N : ℕ) (p : Fin d) :
    rowMajorTuple d N ⟨(N + 1) ^ d - 1, Nat.sub_lt (pow_pos (Nat.succ_pos N) d) Nat.one_pos⟩ p =
      (N : ℤ) - 1 := by
  let u : Fin d → ℕ := fun _ ↦ N
  have hsum : (∑ q : Fin d, u q * (N + 1) ^ q.1) = (N + 1) ^ d - 1 := by
    have hid : ∀ m : ℕ, (∑ i ∈ Finset.range m, N * (N + 1) ^ i) + 1 = (N + 1) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        nlinarith
    have hfin : (∑ q : Fin d, N * (N + 1) ^ q.1) = ∑ i ∈ Finset.range d, N * (N + 1) ^ i :=
      Fin.sum_univ_eq_sum_range (fun i ↦ N * (N + 1) ^ i) d
    have := hid d
    dsimp [u]
    omega
  have hdig := (digits_of_sum (N + 1) u (by omega) (fun _ ↦ Nat.lt_succ_self N)).2 p
  rw [hsum] at hdig
  rw [rowMajorTuple_apply]
  dsimp only
  rw [hdig]

/-- Upper bound `rowMajorIndex d N j < (N + 1) ^ d` for `j ∈ [-1, N - 1]^d`. -/
theorem rowMajorIndex_lt {d N : ℕ} {j : Fin d → ℤ}
    (hj : ∀ p, j p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) :
    rowMajorIndex d N j < (N + 1) ^ d := by
  rw [rowMajorIndex_apply]
  exact (digits_of_sum (N + 1) (fun p ↦ (j p + 1).toNat) (by omega)
    (fun p ↦ by have := hj p; rw [mem_Icc] at this; omega)).1

/-- Right-inverse identity `rowMajorTuple d N ⟨rowMajorIndex d N j, _⟩ = j`. -/
theorem rowMajorTuple_rowMajorIndex {d N : ℕ} {j : Fin d → ℤ}
    (hj : ∀ p, j p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) :
    rowMajorTuple d N ⟨rowMajorIndex d N j, rowMajorIndex_lt hj⟩ = j := by
  have hu : ∀ p : Fin d, (j p + 1).toNat < N + 1 := fun p ↦ by
    have := hj p; rw [mem_Icc] at this; omega
  have hdig := (digits_of_sum (N + 1) (fun p ↦ (j p + 1).toNat) (by omega) hu).2
  ext p
  rw [rowMajorTuple_apply]
  dsimp only
  rw [rowMajorIndex_apply, hdig p]
  have hp := hj p
  rw [mem_Icc] at hp
  omega

/-- Left-inverse identity `rowMajorIndex d N (rowMajorTuple d N k) = k`. -/
theorem rowMajorIndex_rowMajorTuple (d N : ℕ) (k : Fin ((N + 1) ^ d)) :
    rowMajorIndex d N (rowMajorTuple d N k) = k.1 := by
  rw [rowMajorIndex_apply]
  have hcongr : ∀ p : Fin d,
      (rowMajorTuple d N k p + 1).toNat = (k.1 / (N + 1) ^ p.1) % (N + 1) := fun p ↦ by
    rw [rowMajorTuple_apply]
    omega
  simp_rw [hcongr]
  exact sum_digits_eq (N + 1) k.1 (by omega) k.isLt

/-- Incrementing `j 0` within the same row (`-1 ≤ j 0`) increments `rowMajorIndex` by `1`. -/
theorem rowMajorIndex_update_zero_add_one {d N : ℕ} (hd : 0 < d) {j : Fin d → ℤ}
    (hj0 : -1 ≤ j ⟨0, hd⟩) :
    rowMajorIndex d N (Function.update j ⟨0, hd⟩ (j ⟨0, hd⟩ + 1)) = rowMajorIndex d N j + 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd) with ⟨d', rfl⟩
  have hj0' : -1 ≤ j 0 := hj0
  rw [rowMajorIndex_apply, rowMajorIndex_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : Function.update j (0 : Fin (d' + 1)) (j 0 + 1) 0 = j 0 + 1 :=
    Function.update_self _ _ _
  have htail : ∀ i : Fin d',
      Function.update j (0 : Fin (d' + 1)) (j 0 + 1) i.succ = j i.succ :=
    fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
  change (Function.update j (0 : Fin (d' + 1)) (j 0 + 1) 0 + 1).toNat *
      (N + 1) ^ (0 : Fin (d' + 1)).1 +
      (∑ i : Fin d', (Function.update j (0 : Fin (d' + 1)) (j 0 + 1) i.succ + 1).toNat *
        (N + 1) ^ (i.succ : ℕ)) =
      (j 0 + 1).toNat * (N + 1) ^ (0 : Fin (d' + 1)).1 +
        (∑ i : Fin d', (j i.succ + 1).toNat * (N + 1) ^ (i.succ : ℕ)) + 1
  simp_rw [h0, htail, Fin.val_zero, pow_zero, mul_one]
  omega

/-- Decrementing `j 0` within the same row (`0 ≤ j 0`) decrements `rowMajorIndex` by `1`. -/
theorem rowMajorIndex_update_zero_sub_one {d N : ℕ} (hd : 0 < d) {j : Fin d → ℤ}
    (hj0 : 0 ≤ j ⟨0, hd⟩) :
    rowMajorIndex d N (Function.update j ⟨0, hd⟩ (j ⟨0, hd⟩ - 1)) + 1 = rowMajorIndex d N j := by
  have h := rowMajorIndex_update_zero_add_one (N := N) hd
    (j := Function.update j ⟨0, hd⟩ (j ⟨0, hd⟩ - 1)) (by simp; omega)
  simp only [Function.update_self, sub_add_cancel, Function.update_idem, Function.update_eq_self]
    at h
  exact h.symm

/-- Carry decomposition between `rowMajorTuple d N k` and `rowMajorTuple d N (k + 1)`. -/
theorem exists_rowMajor_carry {d N k : ℕ} (hk : k + 1 < (N + 1) ^ d) :
    ∃ p : Fin d,
      rowMajorTuple d N ⟨k, by omega⟩ p ≤ (N : ℤ) - 2 ∧
        (∀ m : Fin d, m < p →
          rowMajorTuple d N ⟨k, by omega⟩ m = (N : ℤ) - 1 ∧
            rowMajorTuple d N ⟨k + 1, hk⟩ m = -1) ∧
        rowMajorTuple d N ⟨k + 1, hk⟩ p = rowMajorTuple d N ⟨k, by omega⟩ p + 1 ∧
        ∀ l : Fin d, p < l →
          rowMajorTuple d N ⟨k + 1, hk⟩ l = rowMajorTuple d N ⟨k, by omega⟩ l := by
  rcases exists_digit_carry (M := N + 1) (by omega) hk with ⟨p, hp_lt, hp_low, hp_eq, hp_hi⟩
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · rw [rowMajorTuple_apply]; dsimp only; omega
  · intro m hm
    rcases hp_low m hm with ⟨hm1, hm2⟩
    simp only [rowMajorTuple_apply, hm1, hm2]
    exact ⟨by omega, by omega⟩
  · simp only [rowMajorTuple_apply, hp_eq]
    push_cast; ring
  · intro l hl
    simp only [rowMajorTuple_apply, hp_hi l hl]

/-! ### Active-grid row-major indexing on `(activeIndexSet N q)^d` -/

/-- Active 1D cardinality per coordinate (`N` for `q = 1` or `q = N`, `N + 1` otherwise). -/
@[nolint defsWithUnderscore]
def activeGridBase (N q : ℕ) : ℕ :=
  if q = 1 ∨ q = N then N else N + 1

theorem activeGridBase_def :
    activeGridBase = fun N q ↦ if q = 1 ∨ q = N then N else N + 1 := by rfl

@[simp]
theorem activeGridBase_apply (N q : ℕ) :
    activeGridBase N q = if q = 1 ∨ q = N then N else N + 1 := by rfl

/-- Active 1D lower index offset (`0` at `q = 1`, `-1` otherwise). -/
@[nolint defsWithUnderscore]
def activeGridOffset (q : ℕ) : ℤ :=
  if q = 1 then 0 else -1

theorem activeGridOffset_def :
    activeGridOffset = fun q ↦ if q = 1 then 0 else -1 := by rfl

@[simp]
theorem activeGridOffset_apply (q : ℕ) :
    activeGridOffset q = if q = 1 then 0 else -1 := by rfl

/-- Row-major tuple on `(activeIndexSet N q)^d` for `k : Fin ((activeGridBase N q) ^ d)`. -/
@[nolint defsWithUnderscore]
def activeRowMajorTuple (d N q : ℕ) (k : Fin ((activeGridBase N q) ^ d)) (p : Fin d) : ℤ :=
  (((k.1 / (activeGridBase N q) ^ p.1) % (activeGridBase N q) : ℕ) : ℤ) + activeGridOffset q

theorem activeRowMajorTuple_def (d N q : ℕ) :
    activeRowMajorTuple d N q = fun k p ↦
      (((k.1 / (activeGridBase N q) ^ p.1) % (activeGridBase N q) : ℕ) : ℤ) +
        activeGridOffset q := by rfl

@[simp]
theorem activeRowMajorTuple_apply (d N q : ℕ) (k : Fin ((activeGridBase N q) ^ d)) (p : Fin d) :
    activeRowMajorTuple d N q k p =
      (((k.1 / (activeGridBase N q) ^ p.1) % (activeGridBase N q) : ℕ) : ℤ) +
        activeGridOffset q := by rfl

/-- Every coordinate of `activeRowMajorTuple d N q k` belongs to `activeIndexSet N q`. -/
theorem activeRowMajorTuple_mem {d N q : ℕ} (hN : 2 ≤ N)
    (k : Fin ((activeGridBase N q) ^ d)) (p : Fin d) :
    activeRowMajorTuple d N q k p ∈ activeIndexSet N q := by
  let idx : ℕ := k.1
  have hbase_pos : 0 < activeGridBase N q := by
    rw [activeGridBase_apply]; split_ifs <;> omega
  have hmod : (idx / (activeGridBase N q) ^ p.1) % (activeGridBase N q) < activeGridBase N q :=
    Nat.mod_lt _ hbase_pos
  change (((idx / (activeGridBase N q) ^ p.1) % (activeGridBase N q) : ℕ) : ℤ) +
    activeGridOffset q ∈ activeIndexSet N q
  rw [activeGridBase_apply] at hmod
  rw [activeIndexSet_apply, activeGridOffset_apply, activeGridBase_apply]
  split_ifs at hmod ⊢ <;> simp only [mem_Icc] <;> omega

/-- Carry decomposition between `activeRowMajorTuple d N q k` and `k + 1`. -/
theorem exists_activeRowMajor_carry {d N q k : ℕ} (hN : 2 ≤ N)
    (hk : k + 1 < (activeGridBase N q) ^ d) :
    ∃ p : Fin d,
      activeRowMajorTuple d N q ⟨k, by omega⟩ p ≤ (N : ℤ) - 2 ∧
        activeRowMajorTuple d N q ⟨k + 1, hk⟩ p =
          activeRowMajorTuple d N q ⟨k, by omega⟩ p + 1 ∧
        ∀ l : Fin d, p < l →
          activeRowMajorTuple d N q ⟨k + 1, hk⟩ l = activeRowMajorTuple d N q ⟨k, by omega⟩ l := by
  have hbase1 : 1 ≤ activeGridBase N q := by
    rw [activeGridBase_apply]; split_ifs <;> omega
  rcases exists_digit_carry (M := activeGridBase N q) hbase1 hk with ⟨p, hp_lt, _, hp_eq, hp_hi⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [activeRowMajorTuple_apply, activeGridOffset_apply]
    dsimp only
    rw [activeGridBase_apply] at hp_lt ⊢
    split_ifs at hp_lt ⊢ <;> omega
  · simp only [activeRowMajorTuple_apply, hp_eq]
    push_cast; ring
  · intro l hl
    simp only [activeRowMajorTuple_apply, hp_hi l hl]

end Papers.arxiv_2508_04392

end
