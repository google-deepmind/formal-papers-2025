module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazim I. Mahmudov, "Explicit solution of
   second-order delayed discrete equations", arXiv:2502.19814, https://arxiv.org/abs/2502.19814.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2502_19814.DeterminingMatrix

/-!
# Delayed Discrete Matrix Sine and Cosine (`arXiv:2502.19814v1`)

This module formalizes the delayed discrete matrix trigonometric functions from Sections 2–3 of
Nazim I. Mahmudov, *Explicit solution of second-order delayed discrete equations*
(`arXiv:2502.19814v1`, `main.tex`):

1. **Single-delay matrix cosine & sine** (Definitions 2–3): `delayedMatrixCos` (`M_c(t, A, m)`)
   and `delayedMatrixSin` (`M_s(t, A, m)`), together with their interval characterizations.
2. **Noncommutative delayed matrix sine & cosine** (Definitions 4–5 & Remark 2): `delayedSin`
   (`\mathrm{Sin}^{A,B}(t)`) and `delayedCos` (`\mathrm{Cos}^{A,B}(t)`), support/truncation
   invariance, boundary evaluations, zero-left reduction to `M_s` and `M_c`, and a counterexample
   (`not_delayedSin_trunc_paper`) showing why Definition 4's `\lfloor (t - 1)/(m + 2) \rfloor`
   truncation omits nonzero terms when `A ≠ 0`.
3. **Norm bounds & exponential growth majorants** (Lemma 6, Eq. (2.3)):
   `norm_determiningMatrix_le`, `delayedSinBound` (`l_s(t)`), `delayedCosBound` (`l_c(t)`),
   `norm_delayedSin_le`, `norm_delayedCos_le`, and explicit geometric bounds.
4. **Difference equations** (Lemma 8, Eqs. (3.2)–(3.5)):
   `fwdDiff_delayedSin`, `fwdDiff_delayedCos`, `fwdDiffSq_delayedSin`, the repaired identity
   `fwdDiffSq_delayedCos`, and a counterexample (`not_fwdDiffSq_delayedCos_paper`) to the
   source's `t - 1` argument shift in Eq. (3.4).

## Main declarations

- `Papers.arxiv_2502_19814.delayedMatrixCos`,
  `Papers.arxiv_2502_19814.delayedMatrixCos_def`,
  `Papers.arxiv_2502_19814.delayedMatrixCos_of_lt`,
  `Papers.arxiv_2502_19814.delayedMatrixCos_of_Icc`,
  `Papers.arxiv_2502_19814.delayedMatrixCos_of_Icc_block`.
- `Papers.arxiv_2502_19814.delayedMatrixSin`,
  `Papers.arxiv_2502_19814.delayedMatrixSin_def`,
  `Papers.arxiv_2502_19814.delayedMatrixSin_of_le`,
  `Papers.arxiv_2502_19814.delayedMatrixSin_of_Icc`,
  `Papers.arxiv_2502_19814.delayedMatrixSin_of_Icc_block`.
- `Papers.arxiv_2502_19814.delayedSin`, `Papers.arxiv_2502_19814.delayedSin_def`,
  `Papers.arxiv_2502_19814.delayedCos`, `Papers.arxiv_2502_19814.delayedCos_def`,
  `Papers.arxiv_2502_19814.delayedSin_eq_sum_range`,
  `Papers.arxiv_2502_19814.delayedCos_eq_sum_range`,
  `Papers.arxiv_2502_19814.delayedSin_of_nonpos`,
  `Papers.arxiv_2502_19814.delayedCos_of_neg`,
  `Papers.arxiv_2502_19814.delayedSin_one`, `Papers.arxiv_2502_19814.delayedCos_zero`,
  `Papers.arxiv_2502_19814.delayedCos_one`,
  `Papers.arxiv_2502_19814.not_delayedSin_trunc_paper`,
  `Papers.arxiv_2502_19814.delayedSin_zero_left`,
  `Papers.arxiv_2502_19814.delayedCos_zero_left`.
- `Papers.arxiv_2502_19814.norm_determiningMatrix_le`,
  `Papers.arxiv_2502_19814.delayedSinBound`, `Papers.arxiv_2502_19814.delayedSinBound_def`,
  `Papers.arxiv_2502_19814.delayedCosBound`, `Papers.arxiv_2502_19814.delayedCosBound_def`,
  `Papers.arxiv_2502_19814.norm_delayedSin_le`, `Papers.arxiv_2502_19814.norm_delayedCos_le`,
  `Papers.arxiv_2502_19814.delayedSinBound_le_pow`,
  `Papers.arxiv_2502_19814.delayedCosBound_le_pow`.
- `Papers.arxiv_2502_19814.fwdDiff_delayedSin`, `Papers.arxiv_2502_19814.fwdDiff_delayedCos`,
  `Papers.arxiv_2502_19814.fwdDiffSq_delayedCos`,
  `Papers.arxiv_2502_19814.fwdDiffSq_delayedSin`,
  `Papers.arxiv_2502_19814.not_fwdDiffSq_delayedCos_paper`.

## Source correspondence

Anchored to compiled `main.tex`:
- Section 2 Definitions 2–3 (lines 327–364): `delayedMatrixCos`, `delayedMatrixSin`.
- Section 2 Definitions 4–5 & Remark 2 (lines 366–414, 576–599): `delayedSin`, `delayedCos`,
  `delayedSin_zero_left`, `delayedCos_zero_left`.
- Section 2 Lemma 6, Eq. (2.3) (lines 601–640): `norm_determiningMatrix_le`,
  `delayedSinBound`, `delayedCosBound`, `norm_delayedSin_le`, `norm_delayedCos_le`.
- Section 3 Lemma 8, Eqs. (3.2)–(3.5) (lines 979–1120):
  `fwdDiff_delayedCos`, `fwdDiff_delayedSin`, `fwdDiffSq_delayedCos`, `fwdDiffSq_delayedSin`.

## Formalization Notes

- Section 2, Definition 4 (lines 366–391): the outer summation limits `\lfloor (t - 1) / (m + 2)
  \rfloor` and `\lfloor t / (m + 2) \rfloor` omit nonzero terms when `A ≠ 0`
  (`not_delayedSin_trunc_paper`); `delayedSin` and `delayedCos` follow Definition 5
  (lines 576–599).
- Section 2, Lemma 6, Eq. (2.3) (lines 601–640): `main.tex` leaves `l_s(t)` and `l_c(t)`
  unexpanded in Eq. (2.3) and writes `\lfloor (t - m - 1) / (m + 2) \rfloor` in the proof (which
  drops nonzero terms even at `t = 1, m = 1`); formalized concretely via `delayedSinBound` and
  `delayedCosBound` (`norm_delayedSin_le`, `norm_delayedCos_le`, `delayedSinBound_le_pow`,
  `delayedCosBound_le_pow`).
- Section 3, Lemma 8, Eq. (3.4) (lines 979–993): the right-hand arguments are printed as `t - 1`
  and `t - 1 - m` instead of `t` and `t - m` (`not_fwdDiffSq_delayedCos_paper`, repaired in
  `fwdDiffSq_delayedCos`).
-/

public section

namespace Papers.arxiv_2502_19814

open scoped BigOperators

open Finset

section SingleDelayTrig

variable {R : Type*} [Ring R]

/-- **Definition 2**: delayed discrete matrix cosine `M_c(t, A, m)` in a ring `R`:
`0` for `t < -m`, and `∑_{k=0}^{(t+m).toNat} (-1)^k • A^k * \binom{t - (k-1)m}{2k}` for `-m ≤ t`. -/
@[expose] def delayedMatrixCos (t : ℤ) (A : R) (m : ℕ) : R :=
  if t < -(m : ℤ) then 0
  else ∑ k ∈ Finset.range ((t + m).toNat + 1),
    ((-1 : ℤ) ^ k) • (A ^ k * (intChoose (t - ((k : ℤ) - 1) * m) (2 * k) : R))

/-- Definitional unfolding of `delayedMatrixCos`. -/
theorem delayedMatrixCos_def (t : ℤ) (A : R) (m : ℕ) :
    delayedMatrixCos t A m =
      if t < -(m : ℤ) then 0
      else ∑ k ∈ Finset.range ((t + m).toNat + 1),
        ((-1 : ℤ) ^ k) • (A ^ k * (intChoose (t - ((k : ℤ) - 1) * m) (2 * k) : R)) :=
  rfl

/-- `delayedMatrixCos t A m = 0` for `t < -m`. -/
@[simp, grind =] theorem delayedMatrixCos_of_lt {t : ℤ} {m : ℕ} (ht : t < -(m : ℤ)) (A : R) :
    delayedMatrixCos t A m = 0 := by
  simp [delayedMatrixCos_def, ht]

/-- `delayedMatrixCos t A m = 1` on the initial interval `-m ≤ t ≤ 1`. -/
theorem delayedMatrixCos_of_Icc {t : ℤ} {m : ℕ} (ht1 : -(m : ℤ) ≤ t) (ht2 : t ≤ 1) (A : R) :
    delayedMatrixCos t A m = 1 := by
  have hnotlt : ¬ t < -(m : ℤ) := not_lt.mpr ht1
  simp only [delayedMatrixCos_def, hnotlt, ↓reduceIte]
  rw [Finset.sum_eq_single 0]
  · have hnn : 0 ≤ t + m := by omega
    simp [intChoose_def, hnn]
  · intro k _ hk0
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hlt : t - ((k : ℤ) - 1) * m < (2 * k : ℕ) := by
      have hmul : (0 : ℤ) ≤ ((k : ℤ) - 1) * m := by nlinarith
      omega
    simp [intChoose_eq_zero_of_lt hlt]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr (Nat.succ_pos _)))

/-- Stepwise finite sum representation of `delayedMatrixCos t A m` on
`[(l - 1)(m + 2) + 2, l(m + 2) + 1]` for `l ≥ 1` and `m ≥ 1` (Definition 2). -/
theorem delayedMatrixCos_of_Icc_block {t : ℤ} {m l : ℕ} (_hm : 1 ≤ m) (hl : 1 ≤ l)
    (ht1 : ((l : ℤ) - 1) * (m + 2) + 2 ≤ t) (ht2 : t ≤ (l : ℤ) * (m + 2) + 1) (A : R) :
    delayedMatrixCos t A m =
      ∑ k ∈ Finset.range (l + 1),
        ((-1 : ℤ) ^ k) • (A ^ k * (intChoose (t - ((k : ℤ) - 1) * m) (2 * k) : R)) := by
  have hnotlt : ¬ t < -(m : ℤ) := by nlinarith
  have htm : (l : ℤ) ≤ t + m := by nlinarith
  have hle_toNat : l + 1 ≤ (t + m).toNat + 1 := Nat.succ_le_succ ((Int.le_toNat (by omega)).mpr htm)
  simp only [delayedMatrixCos_def, hnotlt, ↓reduceIte]
  symm
  refine Finset.sum_subset (Finset.range_mono hle_toNat) fun k _ hknot ↦ ?_
  have hkl : l + 1 ≤ k := Nat.not_lt.mp (by simpa [Finset.mem_range] using hknot)
  have hlt : t - ((k : ℤ) - 1) * m < (2 * k : ℕ) := by
    have hkm : (l : ℤ) * m ≤ ((k : ℤ) - 1) * m := by nlinarith
    have h2k : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; ring
    have hlm : ((l : ℤ) - 1) * (m + 2) + 2 = (l : ℤ) * m + 2 * (l : ℤ) - m := by ring
    linarith
  simp [intChoose_eq_zero_of_lt hlt]

/-- **Definition 3**: delayed discrete matrix sine `M_s(t, A, m)` in a ring `R`:
`0` for `t ≤ -m`, and `∑_{k=0}^{(t+m).toNat} (-1)^k • A^k * \binom{t - (k-1)m}{2k+1}` for `-m < t`.
-/
@[expose] def delayedMatrixSin (t : ℤ) (A : R) (m : ℕ) : R :=
  if t ≤ -(m : ℤ) then 0
  else ∑ k ∈ Finset.range ((t + m).toNat + 1),
    ((-1 : ℤ) ^ k) • (A ^ k * (intChoose (t - ((k : ℤ) - 1) * m) (2 * k + 1) : R))

/-- Definitional unfolding of `delayedMatrixSin`. -/
theorem delayedMatrixSin_def (t : ℤ) (A : R) (m : ℕ) :
    delayedMatrixSin t A m =
      if t ≤ -(m : ℤ) then 0
      else ∑ k ∈ Finset.range ((t + m).toNat + 1),
        ((-1 : ℤ) ^ k) • (A ^ k * (intChoose (t - ((k : ℤ) - 1) * m) (2 * k + 1) : R)) :=
  rfl

/-- `delayedMatrixSin t A m = 0` for `t ≤ -m`. -/
@[simp, grind =] theorem delayedMatrixSin_of_le {t : ℤ} {m : ℕ} (ht : t ≤ -(m : ℤ)) (A : R) :
    delayedMatrixSin t A m = 0 := by
  simp [delayedMatrixSin_def, ht]

/-- `delayedMatrixSin t A m = \binom{t + m}{1}` on `[-m + 1, 2]`. -/
theorem delayedMatrixSin_of_Icc {t : ℤ} {m : ℕ} (ht1 : -(m : ℤ) + 1 ≤ t) (ht2 : t ≤ 2) (A : R) :
    delayedMatrixSin t A m = (intChoose (t + m) 1 : R) := by
  have hnotle : ¬ t ≤ -(m : ℤ) := by omega
  simp only [delayedMatrixSin_def, hnotle, ↓reduceIte]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hlt : t - ((k : ℤ) - 1) * m < (2 * k + 1 : ℕ) := by
      have hmul : (0 : ℤ) ≤ ((k : ℤ) - 1) * m := by nlinarith
      omega
    simp [intChoose_eq_zero_of_lt hlt]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr (Nat.succ_pos _)))

/-- Stepwise finite sum representation of `delayedMatrixSin t A m` on
`[(l - 1)(m + 2) + 3, l(m + 2) + 2]` for `l ≥ 1` and `m ≥ 1` (Definition 3). -/
theorem delayedMatrixSin_of_Icc_block {t : ℤ} {m l : ℕ} (_hm : 1 ≤ m) (hl : 1 ≤ l)
    (ht1 : ((l : ℤ) - 1) * (m + 2) + 3 ≤ t) (ht2 : t ≤ (l : ℤ) * (m + 2) + 2) (A : R) :
    delayedMatrixSin t A m =
      ∑ k ∈ Finset.range (l + 1),
        ((-1 : ℤ) ^ k) • (A ^ k * (intChoose (t - ((k : ℤ) - 1) * m) (2 * k + 1) : R)) := by
  have hnotle : ¬ t ≤ -(m : ℤ) := by nlinarith
  have htm : (l : ℤ) ≤ t + m := by nlinarith
  have hle_toNat : l + 1 ≤ (t + m).toNat + 1 := Nat.succ_le_succ ((Int.le_toNat (by omega)).mpr htm)
  simp only [delayedMatrixSin_def, hnotle, ↓reduceIte]
  symm
  refine Finset.sum_subset (Finset.range_mono hle_toNat) fun k _ hknot ↦ ?_
  have hkl : l + 1 ≤ k := Nat.not_lt.mp (by simpa [Finset.mem_range] using hknot)
  have hlt : t - ((k : ℤ) - 1) * m < (2 * k + 1 : ℕ) := by
    have hkm : (l : ℤ) * m ≤ ((k : ℤ) - 1) * m := by nlinarith
    have h2k : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by push_cast; ring
    have hlm : ((l : ℤ) - 1) * (m + 2) + 3 = (l : ℤ) * m + 2 * (l : ℤ) - m + 1 := by ring
    linarith
  simp [intChoose_eq_zero_of_lt hlt]

end SingleDelayTrig

section NoncommDelayedTrig

variable {R : Type*} [Ring R]

/-- **Definition 5**: delayed discrete matrix sine `\mathrm{Sin}^{A,B}(t)` in a ring `R`:
`\sum_{l=0}^{\infty} \sum_{i=0}^{l} (-1)^l \binom{t - i m}{2l + 1} Q(l + 1; i)` (truncated at
`t.toNat + 1`, beyond which all binomial coefficients vanish). -/
@[expose] def delayedSin (A B : R) (m : ℕ) (t : ℤ) : R :=
  ∑ l ∈ Finset.range (t.toNat + 1), ∑ i ∈ Finset.range (l + 1),
    ((-1 : ℤ) ^ l) • ((intChoose (t - (i : ℤ) * m) (2 * l + 1) : R) *
      determiningMatrix A B (l + 1) i)

/-- Definitional unfolding of `delayedSin`. -/
theorem delayedSin_def (A B : R) (m : ℕ) (t : ℤ) :
    delayedSin A B m t =
      ∑ l ∈ Finset.range (t.toNat + 1), ∑ i ∈ Finset.range (l + 1),
        ((-1 : ℤ) ^ l) • ((intChoose (t - (i : ℤ) * m) (2 * l + 1) : R) *
          determiningMatrix A B (l + 1) i) :=
  rfl

/-- **Definition 5**: delayed discrete matrix cosine `\mathrm{Cos}^{A,B}(t)` in a ring `R`:
`\sum_{l=0}^{\infty} \sum_{i=0}^{l} (-1)^l \binom{t - i m}{2l} Q(l + 1; i)` (truncated at
`t.toNat + 1`, beyond which all binomial coefficients vanish). -/
@[expose] def delayedCos (A B : R) (m : ℕ) (t : ℤ) : R :=
  ∑ l ∈ Finset.range (t.toNat + 1), ∑ i ∈ Finset.range (l + 1),
    ((-1 : ℤ) ^ l) • ((intChoose (t - (i : ℤ) * m) (2 * l) : R) *
      determiningMatrix A B (l + 1) i)

/-- Definitional unfolding of `delayedCos`. -/
theorem delayedCos_def (A B : R) (m : ℕ) (t : ℤ) :
    delayedCos A B m t =
      ∑ l ∈ Finset.range (t.toNat + 1), ∑ i ∈ Finset.range (l + 1),
        ((-1 : ℤ) ^ l) • ((intChoose (t - (i : ℤ) * m) (2 * l) : R) *
          determiningMatrix A B (l + 1) i) :=
  rfl

/-- Any outer truncation bound `N` with `t < 2 * N + 1` computes `delayedSin A B m t`. -/
theorem delayedSin_eq_sum_range (A B : R) (m : ℕ) {t : ℤ} {N : ℕ} (hN : t < (2 * N + 1 : ℕ)) :
    delayedSin A B m t =
      ∑ l ∈ Finset.range N, ∑ i ∈ Finset.range (l + 1),
        ((-1 : ℤ) ^ l) • ((intChoose (t - (i : ℤ) * m) (2 * l + 1) : R) *
          determiningMatrix A B (l + 1) i) := by
  let term : ℕ → R := fun l ↦ ∑ i ∈ Finset.range (l + 1),
    ((-1 : ℤ) ^ l) • ((intChoose (t - (i : ℤ) * m) (2 * l + 1) : R) *
      determiningMatrix A B (l + 1) i)
  have hvanish : ∀ l : ℕ, t < (2 * l + 1 : ℕ) → term l = 0 := fun l hl ↦ by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have him : (0 : ℤ) ≤ (i : ℤ) * m := by positivity
    have hlt : t - (i : ℤ) * m < (2 * l + 1 : ℕ) := by omega
    simp [intChoose_eq_zero_of_lt hlt]
  have hM : delayedSin A B m t = ∑ l ∈ Finset.range (max (t.toNat + 1) N), term l := by
    rw [delayedSin_def]
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun l _ hknot ↦ ?_
    have hl : t.toNat + 1 ≤ l := Nat.not_lt.mp (by simpa [Finset.mem_range] using hknot)
    exact hvanish l (by omega)
  have hN' : (∑ l ∈ Finset.range N, term l) =
      ∑ l ∈ Finset.range (max (t.toNat + 1) N), term l := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun l _ hknot ↦ ?_
    have hl : N ≤ l := Nat.not_lt.mp (by simpa [Finset.mem_range] using hknot)
    exact hvanish l (by omega)
  exact hM.trans hN'.symm

/-- Any outer truncation bound `N` with `t < 2 * N` computes `delayedCos A B m t`. -/
theorem delayedCos_eq_sum_range (A B : R) (m : ℕ) {t : ℤ} {N : ℕ} (hN : t < (2 * N : ℕ)) :
    delayedCos A B m t =
      ∑ l ∈ Finset.range N, ∑ i ∈ Finset.range (l + 1),
        ((-1 : ℤ) ^ l) • ((intChoose (t - (i : ℤ) * m) (2 * l) : R) *
          determiningMatrix A B (l + 1) i) := by
  let term : ℕ → R := fun l ↦ ∑ i ∈ Finset.range (l + 1),
    ((-1 : ℤ) ^ l) • ((intChoose (t - (i : ℤ) * m) (2 * l) : R) *
      determiningMatrix A B (l + 1) i)
  have hvanish : ∀ l : ℕ, t < (2 * l : ℕ) → term l = 0 := fun l hl ↦ by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have him : (0 : ℤ) ≤ (i : ℤ) * m := by positivity
    have hlt : t - (i : ℤ) * m < (2 * l : ℕ) := by omega
    simp [intChoose_eq_zero_of_lt hlt]
  have hM : delayedCos A B m t = ∑ l ∈ Finset.range (max (t.toNat + 1) N), term l := by
    rw [delayedCos_def]
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun l _ hknot ↦ ?_
    have hl : t.toNat + 1 ≤ l := Nat.not_lt.mp (by simpa [Finset.mem_range] using hknot)
    exact hvanish l (by omega)
  have hN' : (∑ l ∈ Finset.range N, term l) =
      ∑ l ∈ Finset.range (max (t.toNat + 1) N), term l := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun l _ hknot ↦ ?_
    have hl : N ≤ l := Nat.not_lt.mp (by simpa [Finset.mem_range] using hknot)
    exact hvanish l (by omega)
  exact hM.trans hN'.symm

/-- `delayedSin A B m t = 0` for all `t ≤ 0`. -/
@[simp, grind =] theorem delayedSin_of_nonpos (A B : R) (m : ℕ) {t : ℤ} (ht : t ≤ 0) :
    delayedSin A B m t = 0 := by
  rw [delayedSin_eq_sum_range A B m (N := 0) (by omega), Finset.sum_range_zero]

/-- `delayedCos A B m t = 0` for all `t < 0`. -/
@[simp, grind =] theorem delayedCos_of_neg (A B : R) (m : ℕ) {t : ℤ} (ht : t < 0) :
    delayedCos A B m t = 0 := by
  rw [delayedCos_eq_sum_range A B m (N := 0) (by omega), Finset.sum_range_zero]

/-- `delayedSin A B m 1 = 1`. -/
@[simp, grind =] theorem delayedSin_one (A B : R) (m : ℕ) :
    delayedSin A B m 1 = 1 := by
  rw [delayedSin_eq_sum_range A B m (N := 1) (by omega)]
  simp [intChoose_def]

/-- `delayedCos A B m 0 = 1`. -/
@[simp, grind =] theorem delayedCos_zero (A B : R) (m : ℕ) :
    delayedCos A B m 0 = 1 := by
  rw [delayedCos_eq_sum_range A B m (N := 1) (by omega)]
  simp

/-- `delayedCos A B m 1 = 1`. -/
@[simp, grind =] theorem delayedCos_one (A B : R) (m : ℕ) :
    delayedCos A B m 1 = 1 := by
  rw [delayedCos_eq_sum_range A B m (N := 1) (by omega)]
  simp

/-- Counterexample to Definition 4 (lines 366–391): for `d = 1, A = 1, B = 0, m = 1, t = 3`,
`delayedSin A B m 3 = 2`, whereas truncating at `l ≤ (3 - 1) / (1 + 2) = 0` yields `3`. -/
theorem not_delayedSin_trunc_paper :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (m t : ℕ),
      delayedSin A B m (t : ℤ) ≠
        ∑ l ∈ Finset.range ((t - 1) / (m + 2) + 1), ∑ i ∈ Finset.range (l + 1),
          ((-1 : ℤ) ^ l) • ((intChoose ((t : ℤ) - (i : ℤ) * m) (2 * l + 1) :
            Matrix (Fin 1) (Fin 1) ℝ) * determiningMatrix A B (l + 1) i) := by
  refine ⟨1, 0, 1, 3, ?_⟩
  rw [delayedSin_eq_sum_range _ _ _ (N := 2) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [intChoose_def]
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.ofNat_apply] at h00

/-- **Remark 2 (sine)**: when `A = 0`, `\mathrm{Sin}^{0, B}(t + m) = M_s(t, B, m)` for all
`t : ℤ` and `m : ℕ`. -/
theorem delayedSin_zero_left (B : R) (m : ℕ) (t : ℤ) :
    delayedSin (0 : R) B m (t + m) = delayedMatrixSin t B m := by
  by_cases ht : t ≤ -(m : ℤ)
  · have hle : t + m ≤ 0 := by omega
    rw [delayedSin_of_nonpos 0 B m hle, delayedMatrixSin_of_le ht]
  · have hN : t + m < (2 * ((t + m).toNat + 1) + 1 : ℕ) := by omega
    rw [delayedSin_eq_sum_range 0 B m hN, delayedMatrixSin_def]
    simp only [ht, ↓reduceIte]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single l]
    · simp only [determiningMatrix_zero_left, ↓reduceIte]
      have harg : (t + m : ℤ) - (l : ℤ) * m = t - ((l : ℤ) - 1) * m := by ring
      rw [harg, (Nat.cast_commute (intChoose (t - ((l : ℤ) - 1) * m) (2 * l + 1)) (B ^ l)).eq]
    · intro i _ hil
      have hne : (i : ℤ) ≠ (l : ℤ) := Int.ofNat_inj.ne.mpr hil
      simp [determiningMatrix_zero_left, hne]
    · intro hmem
      exact False.elim (hmem (Finset.self_mem_range_succ l))

/-- **Remark 2 (cosine)**: when `A = 0`, `\mathrm{Cos}^{0, B}(t + m) = M_c(t, B, m)` for all
`t : ℤ` and `m : ℕ`. -/
theorem delayedCos_zero_left (B : R) (m : ℕ) (t : ℤ) :
    delayedCos (0 : R) B m (t + m) = delayedMatrixCos t B m := by
  by_cases ht : t < -(m : ℤ)
  · have hlt : t + m < 0 := by omega
    rw [delayedCos_of_neg 0 B m hlt, delayedMatrixCos_of_lt ht]
  · have hN : t + m < (2 * ((t + m).toNat + 1) : ℕ) := by omega
    rw [delayedCos_eq_sum_range 0 B m hN, delayedMatrixCos_def]
    simp only [ht, ↓reduceIte]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single l]
    · simp only [determiningMatrix_zero_left, ↓reduceIte]
      have harg : (t + m : ℤ) - (l : ℤ) * m = t - ((l : ℤ) - 1) * m := by ring
      rw [harg, (Nat.cast_commute (intChoose (t - ((l : ℤ) - 1) * m) (2 * l)) (B ^ l)).eq]
    · intro i _ hil
      have hne : (i : ℤ) ≠ (l : ℤ) := Int.ofNat_inj.ne.mpr hil
      simp [determiningMatrix_zero_left, hne]
    · intro hmem
      exact False.elim (hmem (Finset.self_mem_range_succ l))

end NoncommDelayedTrig

section NormBounds

variable {R : Type*} [NormedRing R]

/-- Binomial norm bound `‖Q(l + 1; i)‖ ≤ \binom{l}{i} ‖A‖^{l - i} ‖B‖^i` (Lemma 6). -/
theorem norm_determiningMatrix_le [NormOneClass R] (A B : R) (l i : ℕ) :
    ‖determiningMatrix A B (l + 1) (i : ℤ)‖ ≤
      (l.choose i : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ i := by
  induction l generalizing i with
  | zero =>
    rcases i with _ | i
    · simp
    · have hne : (i : ℤ) + 1 ≠ 0 := by omega
      simp [hne]
  | succ l ih =>
    rcases i with _ | i
    · calc
        ‖determiningMatrix A B (l + 2) 0‖ = ‖A ^ (l + 1)‖ := by
          rw [determiningMatrix_succ_zero]
        _ ≤ ‖A‖ ^ (l + 1) := norm_pow_le' A (Nat.succ_pos l)
        _ = ((l + 1).choose 0 : ℝ) * ‖A‖ ^ (l + 1 - 0) * ‖B‖ ^ 0 := by simp
    · have hsub : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
      rw [determiningMatrix_succ_succ, hsub]
      by_cases hle : i + 1 ≤ l + 1
      · have hchoose_nat : (l + 1).choose (i + 1) = l.choose (i + 1) + l.choose i := by
          rw [Nat.choose_succ_succ, add_comm]
        have hchoose : ((l + 1).choose (i + 1) : ℝ) =
            (l.choose (i + 1) : ℝ) + (l.choose i : ℝ) := by
          exact_mod_cast hchoose_nat
        have hexp1 : l + 1 - (i + 1) = l - i := by omega
        have hB : ‖B‖ * ((l.choose i : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ i) =
            (l.choose i : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ (i + 1) := by
          rw [pow_succ']
          ring
        have hA : ‖A‖ * ((l.choose (i + 1) : ℝ) * ‖A‖ ^ (l - (i + 1)) * ‖B‖ ^ (i + 1)) ≤
            (l.choose (i + 1) : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ (i + 1) := by
          by_cases hle' : i + 1 ≤ l
          · have hexp : l - (i + 1) + 1 = l - i := by omega
            have hpow : ‖A‖ * ‖A‖ ^ (l - (i + 1)) = ‖A‖ ^ (l - i) := by
              rw [← pow_succ', hexp]
            have heq : ‖A‖ * ((l.choose (i + 1) : ℝ) * ‖A‖ ^ (l - (i + 1)) * ‖B‖ ^ (i + 1)) =
                (l.choose (i + 1) : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ (i + 1) := by
              calc
                ‖A‖ * ((l.choose (i + 1) : ℝ) * ‖A‖ ^ (l - (i + 1)) * ‖B‖ ^ (i + 1))
                    = (l.choose (i + 1) : ℝ) * (‖A‖ * ‖A‖ ^ (l - (i + 1))) *
                        ‖B‖ ^ (i + 1) := by ring
                _ = (l.choose (i + 1) : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ (i + 1) := by rw [hpow]
            exact heq.le
          · have hli : l = i := by omega
            subst hli
            simp
        calc
          ‖A * determiningMatrix A B (l + 1) ((i + 1 : ℕ) : ℤ) +
              B * determiningMatrix A B (l + 1) (i : ℤ)‖
              ≤ ‖A * determiningMatrix A B (l + 1) ((i + 1 : ℕ) : ℤ)‖ +
                  ‖B * determiningMatrix A B (l + 1) (i : ℤ)‖ := norm_add_le _ _
          _ ≤ ‖A‖ * ‖determiningMatrix A B (l + 1) ((i + 1 : ℕ) : ℤ)‖ +
                ‖B‖ * ‖determiningMatrix A B (l + 1) (i : ℤ)‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ ‖A‖ * ((l.choose (i + 1) : ℝ) * ‖A‖ ^ (l - (i + 1)) * ‖B‖ ^ (i + 1)) +
                ‖B‖ * ((l.choose i : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ i) := by
              gcongr
              · exact ih (i + 1)
              · exact ih i
          _ ≤ (l.choose (i + 1) : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ (i + 1) +
                (l.choose i : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ (i + 1) := add_le_add hA hB.le
          _ = ((l + 1).choose (i + 1) : ℝ) * ‖A‖ ^ (l + 1 - (i + 1)) * ‖B‖ ^ (i + 1) := by
              rw [hchoose, hexp1]
              ring
      · have hgt1 : l + 1 < i + 1 := not_le.mp hle
        have hgt0 : l < i := by omega
        have hgt2 : l < i + 1 := by omega
        have hle2 : ((l + 1 : ℕ) : ℤ) ≤ ((i + 1 : ℕ) : ℤ) := by omega
        have hle0 : ((l + 1 : ℕ) : ℤ) ≤ (i : ℤ) := by omega
        rw [determiningMatrix_eq_zero_of_le A B (l + 1) hle2,
          determiningMatrix_eq_zero_of_le A B (l + 1) hle0,
          Nat.choose_eq_zero_of_lt hgt1]
        simp

/-- Binomial-norm majorant `l_s(t)` for `‖\mathrm{Sin}^{A,B}(t)‖` (Lemma 6). -/
@[expose] def delayedSinBound (A B : R) (m t : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (l + 1),
    (intChoose ((t : ℤ) - (i : ℤ) * m) (2 * l + 1) : ℝ) *
      ((l.choose i : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ i)

/-- Definitional unfolding of `delayedSinBound`. -/
theorem delayedSinBound_def (A B : R) (m t : ℕ) :
    delayedSinBound A B m t =
      ∑ l ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (l + 1),
        (intChoose ((t : ℤ) - (i : ℤ) * m) (2 * l + 1) : ℝ) *
          ((l.choose i : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ i) :=
  rfl

/-- Binomial-norm majorant `l_c(t)` for `‖\mathrm{Cos}^{A,B}(t)‖` (Lemma 6). -/
@[expose] def delayedCosBound (A B : R) (m t : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (l + 1),
    (intChoose ((t : ℤ) - (i : ℤ) * m) (2 * l) : ℝ) *
      ((l.choose i : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ i)

/-- Definitional unfolding of `delayedCosBound`. -/
theorem delayedCosBound_def (A B : R) (m t : ℕ) :
    delayedCosBound A B m t =
      ∑ l ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (l + 1),
        (intChoose ((t : ℤ) - (i : ℤ) * m) (2 * l) : ℝ) *
          ((l.choose i : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ i) :=
  rfl

private lemma norm_neg_one_zpow_smul_eq (l : ℕ) (x : R) :
    ‖((-1 : ℤ) ^ l) • x‖ = ‖x‖ := by
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [← two_mul, pow_mul]
  · simp [pow_add, pow_mul]

private lemma norm_natCast_le_self [NormOneClass R] (n : ℕ) : ‖(n : R)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (norm_add_le _ _).trans (by simp [ih])

/-- **Lemma 6 (sine)**: `‖\mathrm{Sin}^{A,B}(t)‖ ≤ l_s(t)` for all `t : ℕ`. -/
theorem norm_delayedSin_le [NormOneClass R] (A B : R) (m t : ℕ) :
    ‖delayedSin A B m t‖ ≤ delayedSinBound A B m t := by
  rw [delayedSin_def, Int.toNat_natCast, delayedSinBound]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_neg_one_zpow_smul_eq l]
  refine (norm_mul_le _ _).trans ?_
  exact mul_le_mul (norm_natCast_le_self _) (norm_determiningMatrix_le A B l i)
    (norm_nonneg _) (Nat.cast_nonneg _)

/-- **Lemma 6 (cosine)**: `‖\mathrm{Cos}^{A,B}(t)‖ ≤ l_c(t)` for all `t : ℕ`. -/
theorem norm_delayedCos_le [NormOneClass R] (A B : R) (m t : ℕ) :
    ‖delayedCos A B m t‖ ≤ delayedCosBound A B m t := by
  rw [delayedCos_def, Int.toNat_natCast, delayedCosBound]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_neg_one_zpow_smul_eq l]
  refine (norm_mul_le _ _).trans ?_
  exact mul_le_mul (norm_natCast_le_self _) (norm_determiningMatrix_le A B l i)
    (norm_nonneg _) (Nat.cast_nonneg _)

private lemma inner_binom_norm_sum (A B : R) (l : ℕ) :
    (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ i) =
      (‖A‖ + ‖B‖) ^ l := by
  rw [add_comm ‖A‖ ‖B‖, add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma natCast_add_one_le_two_pow_local (t : ℕ) : ((t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    calc
      ((t + 1 + 1 : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ (2 : ℝ) ^ t + 1 := add_le_add ih le_rfl
      _ ≤ (2 : ℝ) ^ t + (2 : ℝ) ^ t := add_le_add le_rfl hone
      _ = (2 : ℝ) ^ (t + 1) := by ring

/-- Geometric growth bound `delayedSinBound A B m t ≤ (4 * (1 + ‖A‖ + ‖B‖)) ^ t`. -/
theorem delayedSinBound_le_pow (A B : R) (m t : ℕ) :
    delayedSinBound A B m t ≤ (4 * (1 + ‖A‖ + ‖B‖)) ^ t := by
  let M : ℝ := 1 + ‖A‖ + ‖B‖
  have hM1 : 1 ≤ M := by
    have hA : 0 ≤ ‖A‖ := norm_nonneg A
    have hB : 0 ≤ ‖B‖ := norm_nonneg B
    linarith
  have hM_nonneg : 0 ≤ M := by positivity
  calc
    delayedSinBound A B m t
        ≤ ∑ l ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (l + 1),
            (2 : ℝ) ^ t * ((l.choose i : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ i) := by
          refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          have hch : (intChoose ((t : ℤ) - (i : ℤ) * m) (2 * l + 1) : ℝ) ≤ (2 : ℝ) ^ t := by
            have hle1 : intChoose ((t : ℤ) - (i : ℤ) * m) (2 * l + 1) ≤ t.choose (2 * l + 1) := by
              have hle_int : (t : ℤ) - (i : ℤ) * m ≤ (t : ℤ) := by nlinarith
              simpa using intChoose_le_of_le hle_int (2 * l + 1)
            have hle2 : t.choose (2 * l + 1) ≤ 2 ^ t := Nat.choose_le_two_pow t (2 * l + 1)
            exact_mod_cast hle1.trans hle2
          exact mul_le_mul_of_nonneg_right hch (by positivity)
    _ = (2 : ℝ) ^ t * ∑ l ∈ Finset.range (t + 1), (‖A‖ + ‖B‖) ^ l := by
          simp_rw [← Finset.mul_sum, inner_binom_norm_sum]
    _ ≤ (2 : ℝ) ^ t * ∑ _l ∈ Finset.range (t + 1), M ^ t := by
          gcongr with l hl
          have hlt : l ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          calc
            (‖A‖ + ‖B‖) ^ l ≤ M ^ l := pow_le_pow_left₀ (by positivity) (by linarith) l
            _ ≤ M ^ t := pow_le_pow_right₀ hM1 hlt
    _ = (2 : ℝ) ^ t * (((t + 1 : ℕ) : ℝ) * M ^ t) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ t * ((2 : ℝ) ^ t * M ^ t) := by
          gcongr
          exact natCast_add_one_le_two_pow_local t
    _ = (4 * M) ^ t := by
          have h4 : (4 : ℝ) = 2 * 2 := by norm_num
          rw [h4, mul_pow, mul_pow]
          ring

/-- Geometric growth bound `delayedCosBound A B m t ≤ (4 * (1 + ‖A‖ + ‖B‖)) ^ t`. -/
theorem delayedCosBound_le_pow (A B : R) (m t : ℕ) :
    delayedCosBound A B m t ≤ (4 * (1 + ‖A‖ + ‖B‖)) ^ t := by
  let M : ℝ := 1 + ‖A‖ + ‖B‖
  have hM1 : 1 ≤ M := by
    have hA : 0 ≤ ‖A‖ := norm_nonneg A
    have hB : 0 ≤ ‖B‖ := norm_nonneg B
    linarith
  have hM_nonneg : 0 ≤ M := by positivity
  calc
    delayedCosBound A B m t
        ≤ ∑ l ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (l + 1),
            (2 : ℝ) ^ t * ((l.choose i : ℝ) * ‖A‖ ^ (l - i) * ‖B‖ ^ i) := by
          refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          have hch : (intChoose ((t : ℤ) - (i : ℤ) * m) (2 * l) : ℝ) ≤ (2 : ℝ) ^ t := by
            have hle1 : intChoose ((t : ℤ) - (i : ℤ) * m) (2 * l) ≤ t.choose (2 * l) := by
              have hle_int : (t : ℤ) - (i : ℤ) * m ≤ (t : ℤ) := by nlinarith
              simpa using intChoose_le_of_le hle_int (2 * l)
            have hle2 : t.choose (2 * l) ≤ 2 ^ t := Nat.choose_le_two_pow t (2 * l)
            exact_mod_cast hle1.trans hle2
          exact mul_le_mul_of_nonneg_right hch (by positivity)
    _ = (2 : ℝ) ^ t * ∑ l ∈ Finset.range (t + 1), (‖A‖ + ‖B‖) ^ l := by
          simp_rw [← Finset.mul_sum, inner_binom_norm_sum]
    _ ≤ (2 : ℝ) ^ t * ∑ _l ∈ Finset.range (t + 1), M ^ t := by
          gcongr with l hl
          have hlt : l ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          calc
            (‖A‖ + ‖B‖) ^ l ≤ M ^ l := pow_le_pow_left₀ (by positivity) (by linarith) l
            _ ≤ M ^ t := pow_le_pow_right₀ hM1 hlt
    _ = (2 : ℝ) ^ t * (((t + 1 : ℕ) : ℝ) * M ^ t) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ t * ((2 : ℝ) ^ t * M ^ t) := by
          gcongr
          exact natCast_add_one_le_two_pow_local t
    _ = (4 * M) ^ t := by
          have h4 : (4 : ℝ) = 2 * 2 := by norm_num
          rw [h4, mul_pow, mul_pow]
          ring

end NormBounds

section DifferenceEquations

variable {R : Type*} [Ring R]

/-- **Lemma 8**: `\Delta \mathrm{Sin}^{A,B}(t) = \mathrm{Cos}^{A,B}(t)` for all
`t : ℤ` and `m : ℕ`. -/
theorem fwdDiff_delayedSin (A B : R) (m : ℕ) (t : ℤ) :
    fwdDiff (delayedSin A B m) t = delayedCos A B m t := by
  let N : ℕ := max (t.toNat + 1) ((t + 1).toNat + 1) + 1
  have hN1 : t + 1 < (2 * N + 1 : ℕ) := by omega
  have hN0 : t < (2 * N + 1 : ℕ) := by omega
  have hNc : t < (2 * N : ℕ) := by omega
  rw [fwdDiff_def, delayedSin_eq_sum_range A B m hN1, delayedSin_eq_sum_range A B m hN0,
    delayedCos_eq_sum_range A B m hNc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have harg : t + 1 - (i : ℤ) * m = (t - (i : ℤ) * m) + 1 := by ring
  have hpas : (intChoose (t + 1 - (i : ℤ) * m) (2 * l + 1) : R) -
      (intChoose (t - (i : ℤ) * m) (2 * l + 1) : R) =
      (intChoose (t - (i : ℤ) * m) (2 * l) : R) := by
    rw [harg, intChoose_add_one_succ, Nat.cast_add, add_sub_cancel_left]
  rw [← smul_sub, ← sub_mul, hpas]

/-- **Lemma 8**:
`\Delta \mathrm{Cos}^{A,B}(t) = -A \mathrm{Sin}^{A,B}(t) - B \mathrm{Sin}^{A,B}(t - m)` for all
`0 ≤ t`. -/
theorem fwdDiff_delayedCos (A B : R) (m : ℕ) {t : ℤ} (ht : 0 ≤ t) :
    fwdDiff (delayedCos A B m) t =
      -(A * delayedSin A B m t) - B * delayedSin A B m (t - m) := by
  let N : ℕ := max (t.toNat + 1) ((t + 1).toNat + 1) + 2
  have hN1 : t + 1 < (2 * N + 2 : ℕ) := by omega
  have hN0 : t < (2 * N + 2 : ℕ) := by omega
  have hNs0 : t < (2 * N + 1 : ℕ) := by omega
  have hNsm : t - (m : ℤ) < (2 * N + 1 : ℕ) := by omega
  rw [fwdDiff_def, delayedCos_eq_sum_range A B m (N := N + 1) hN1,
    delayedCos_eq_sum_range A B m (N := N + 1) hN0, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ']
  have hl0 : (∑ i ∈ Finset.range (0 + 1),
      ((-1 : ℤ) ^ 0) • ((intChoose (t + 1 - (i : ℤ) * m) (2 * 0) : R) *
        determiningMatrix A B (0 + 1) i)) -
      (∑ i ∈ Finset.range (0 + 1),
        ((-1 : ℤ) ^ 0) • ((intChoose (t - (i : ℤ) * m) (2 * 0) : R) *
          determiningMatrix A B (0 + 1) i)) = 0 := by
    simp [intChoose_def, ht, show 0 ≤ t + 1 by omega]
  rw [hl0, add_zero]
  have hstep : ∀ l ∈ Finset.range N,
      (∑ i ∈ Finset.range (l + 2),
        ((-1 : ℤ) ^ (l + 1)) • ((intChoose (t + 1 - (i : ℤ) * m) (2 * (l + 1)) : R) *
          determiningMatrix A B (l + 2) i)) -
      (∑ i ∈ Finset.range (l + 2),
        ((-1 : ℤ) ^ (l + 1)) • ((intChoose (t - (i : ℤ) * m) (2 * (l + 1)) : R) *
          determiningMatrix A B (l + 2) i)) =
      -(A * ∑ i ∈ Finset.range (l + 1),
          ((-1 : ℤ) ^ l) • ((intChoose (t - (i : ℤ) * m) (2 * l + 1) : R) *
            determiningMatrix A B (l + 1) i)) -
        B * ∑ i ∈ Finset.range (l + 1),
          ((-1 : ℤ) ^ l) • ((intChoose (t - (m : ℤ) - (i : ℤ) * m) (2 * l + 1) : R) *
            determiningMatrix A B (l + 1) i) := by
    intro l _
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ i ∈ Finset.range (l + 2),
        (((-1 : ℤ) ^ (l + 1)) • ((intChoose (t + 1 - (i : ℤ) * m) (2 * (l + 1)) : R) *
            determiningMatrix A B (l + 2) i) -
          ((-1 : ℤ) ^ (l + 1)) • ((intChoose (t - (i : ℤ) * m) (2 * (l + 1)) : R) *
            determiningMatrix A B (l + 2) i)) =
        -(A * (((-1 : ℤ) ^ l) • ((intChoose (t - (i : ℤ) * m) (2 * l + 1) : R) *
            determiningMatrix A B (l + 1) i))) -
          B * (((-1 : ℤ) ^ l) • ((intChoose (t - (i : ℤ) * m) (2 * l + 1) : R) *
            determiningMatrix A B (l + 1) ((i : ℤ) - 1))) := by
      intro i _
      have harg : t + 1 - (i : ℤ) * m = (t - (i : ℤ) * m) + 1 := by ring
      have h2l : 2 * (l + 1) = (2 * l + 1) + 1 := by ring
      have hpas : (intChoose (t + 1 - (i : ℤ) * m) (2 * (l + 1)) : R) -
          (intChoose (t - (i : ℤ) * m) (2 * (l + 1)) : R) =
          (intChoose (t - (i : ℤ) * m) (2 * l + 1) : R) := by
        rw [harg, h2l, intChoose_add_one_succ, Nat.cast_add, add_sub_cancel_left]
      have hneg : ((-1 : ℤ) ^ (l + 1)) = -((-1 : ℤ) ^ l) := by rw [pow_succ, mul_neg_one]
      have hcomm : ∀ x : R,
          ((intChoose (t - (i : ℤ) * m) (2 * l + 1) : R) * x) =
            x * (intChoose (t - (i : ℤ) * m) (2 * l + 1) : R) := fun x ↦
        (Nat.cast_commute (intChoose (t - (i : ℤ) * m) (2 * l + 1)) x).eq
      rw [← smul_sub, ← sub_mul, hpas, hneg, neg_smul, determiningMatrix_succ_succ,
        mul_add, smul_add, neg_add, ← mul_assoc _ A, hcomm A, mul_assoc A, mul_smul_comm,
        ← mul_assoc _ B, hcomm B, mul_assoc B, mul_smul_comm]
      exact (sub_eq_add_neg _ _).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    · congr 1
      rw [Finset.sum_range_succ]
      rw [determiningMatrix_eq_zero_of_le A B (l + 1) (le_refl ((l + 1 : ℕ) : ℤ)),
        mul_zero, smul_zero, add_zero]
    · congr 1
      rw [Finset.sum_range_succ']
      rw [Nat.cast_zero, zero_sub, determiningMatrix_eq_zero_of_neg A B (l + 1) (by omega),
        mul_zero, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
      have harg_m : t - ((i + 1 : ℕ) : ℤ) * m = t - (m : ℤ) - (i : ℤ) * m := by
        push_cast; ring
      rw [hsub, harg_m]
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    ← delayedSin_eq_sum_range A B m hNs0, ← delayedSin_eq_sum_range A B m hNsm]

/-- **Lemma 8 (repaired Eq. (3.4))**:
`\Delta^2 \mathrm{Cos}^{A,B}(t) = -A \mathrm{Cos}^{A,B}(t) - B \mathrm{Cos}^{A,B}(t - m)` for
all `0 ≤ t`. -/
theorem fwdDiffSq_delayedCos (A B : R) (m : ℕ) {t : ℤ} (ht : 0 ≤ t) :
    fwdDiffSq (delayedCos A B m) t =
      -(A * delayedCos A B m t) - B * delayedCos A B m (t - m) := by
  rw [fwdDiffSq_def, fwdDiff_def, fwdDiff_delayedCos A B m (by omega), fwdDiff_delayedCos A B m ht]
  have hsub : t + 1 - (m : ℤ) = t - (m : ℤ) + 1 := by ring
  rw [hsub]
  have hsin1 : delayedSin A B m (t + 1) = delayedSin A B m t + delayedCos A B m t := by
    have h := fwdDiff_delayedSin A B m t
    rw [fwdDiff_def] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hsin2 : delayedSin A B m (t - (m : ℤ) + 1) =
      delayedSin A B m (t - m) + delayedCos A B m (t - m) := by
    have h := fwdDiff_delayedSin A B m (t - m)
    rw [fwdDiff_def] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  rw [hsin1, hsin2, mul_add, mul_add]
  abel

/-- **Lemma 8**:
`\Delta^2 \mathrm{Sin}^{A,B}(t) = -A \mathrm{Sin}^{A,B}(t) - B \mathrm{Sin}^{A,B}(t - m)` for
all `0 ≤ t`. -/
theorem fwdDiffSq_delayedSin (A B : R) (m : ℕ) {t : ℤ} (ht : 0 ≤ t) :
    fwdDiffSq (delayedSin A B m) t =
      -(A * delayedSin A B m t) - B * delayedSin A B m (t - m) := by
  have hfun : fwdDiff (delayedSin A B m) = delayedCos A B m :=
    funext (fwdDiff_delayedSin A B m)
  rw [fwdDiffSq_def, hfun, fwdDiff_delayedCos A B m ht]

/-- Counterexample to Lemma 8, Eq. (3.4) (line 988): for `d = 1, A = 1, B = 0, m = 1`,
at `t = 0`,
`\Delta^2 \mathrm{Cos}^{A,B}(0) = -1 ≠ 0 = -A \mathrm{Cos}^{A,B}(-1) - B \mathrm{Cos}^{A,B}(-2)`. -/
theorem not_fwdDiffSq_delayedCos_paper :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (m : ℕ) (t : ℤ),
      0 ≤ t ∧
        fwdDiffSq (delayedCos A B m) t ≠
          -(A * delayedCos A B m (t - 1)) - B * delayedCos A B m (t - 1 - m) := by
  refine ⟨1, 0, 1, 0, le_rfl, ?_⟩
  rw [fwdDiffSq_delayedCos _ _ _ le_rfl]
  simp

end DifferenceEquations

end Papers.arxiv_2502_19814
