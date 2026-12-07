module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Kroesche, Lance L. Littlejohn,
   Graeme Reinhart, "Carl Størmer and his Numbers", arXiv:2511.03030 (v3),
   https://arxiv.org/abs/2511.03030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import Papers.arxiv_2511_03030.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuants, Euclidean Quotients, and Smith's Palindromic Two-Squares Proof

This module formalizes H. J. S. Smith's 1855 continuant proof of Fermat's Two Squares Theorem
and the accompanying theory of tridiagonal continuants and Euclidean quotients from Section 1 of
`Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex` (`arXiv:2511.03030v3`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_03030.tridiagContinuantMatrix`,
  `Papers.arxiv_2511_03030.det_tridiagContinuantMatrix`: the tridiagonal continuant matrix
  and the proof that its determinant equals `GenContFract.continuant q`.
- `Papers.arxiv_2511_03030.continuant_reverse`,
  `Papers.arxiv_2511_03030.det_tridiagContinuantMatrix_reverse`: Euler reversal symmetry for
  continuants and tridiagonal continuant determinants.
- `Papers.arxiv_2511_03030.euclidQuotients`,
  `Papers.arxiv_2511_03030.continuant_euclidQuotients_gcd`,
  `Papers.arxiv_2511_03030.continuant_tail_euclidQuotients_gcd`,
  `Papers.arxiv_2511_03030.continuant_euclidQuotients`,
  `Papers.arxiv_2511_03030.continuant_tail_euclidQuotients`,
  `Papers.arxiv_2511_03030.continuant_eq_of_canonical`: Euclidean algorithm partial quotients,
  continuant reconstruction of `s / gcd s r` and `r / gcd s r`, and uniqueness of canonical
  simple continuants.
- `Papers.arxiv_2511_03030.isStormerPair_of_palindromic_continuant`,
  `Papers.arxiv_2511_03030.smith_palindromic_continuant`,
  `Papers.arxiv_2511_03030.palindromic_continuant_sum_two_squares`,
  `Papers.arxiv_2511_03030.smith_fermat_two_squares`: Smith's palindromic continuant theorem
  (including derivation of the Størmer-pair congruence `x₀ ^ 2 ≡ -1 [ZMOD p]` from any
  palindromic continuant representation), sum-of-squares splitting identity, and constructive
  existence of two squares (`p ≡ 1 [MOD 4]`).
- `Papers.arxiv_2511_03030.example_smith_13`: explicit verification of Smith's `p = 13`
  calculation (`13 = [2, 1, 1, 2] = 3 ^ 2 + 2 ^ 2`).

## Source correspondence

- `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex`, Section 1 (L110–170):
  - Tridiagonal continuant determinant (L114–127): `tridiagContinuantMatrix`,
    `det_tridiagContinuantMatrix`, `det_tridiagContinuantMatrix_singleton`,
    `det_tridiagContinuantMatrix_cons_cons`.
  - Reversal symmetry (L128–132): `continuant_reverse`, `det_tridiagContinuantMatrix_reverse`.
  - Euclidean algorithm and continuants (L133–142): `euclidQuotients`,
    `continuant_euclidQuotients_gcd`, `continuant_tail_euclidQuotients_gcd`,
    `continuant_euclidQuotients`, `continuant_tail_euclidQuotients`, `continuant_eq_of_canonical`,
    `euclid_continuant_erratum_coprime`.
  - Smith's palindromic continuant and sum-of-squares theorem (L143–157):
    `isStormerPair_of_palindromic_continuant`, `smith_palindromic_continuant`,
    `palindromic_continuant_sum_two_squares`, `smith_fermat_two_squares`.
  - Worked example `p = 13` (L158–169): `example_smith_13`, `example_smith_13_erratum_mod`,
    `example_smith_13_erratum_sq`.
-/

public section

namespace Papers.arxiv_2511_03030

/-! ### Tridiagonal Continuant Matrix and Determinant (Section 1, L114–127) -/

section TridiagMatrix

/-- The tridiagonal continuant matrix associated to a finite list `q` over a ring `R`:
diagonal entries `q[i]`, superdiagonal entries `1`, subdiagonal entries `-1`, and `0`
elsewhere. -/
def tridiagContinuantMatrix {R : Type*} [Ring R] (q : List R) :
    Matrix (Fin q.length) (Fin q.length) R :=
  Matrix.of fun (i j : Fin q.length) ↦
    if (i : ℕ) = j then q[(i : ℕ)]
    else if (j : ℕ) = i + 1 then 1
    else if (i : ℕ) = j + 1 then -1
    else 0

/-- Defining formula for `tridiagContinuantMatrix`. -/
theorem tridiagContinuantMatrix_def {R : Type*} [Ring R] (q : List R) :
    tridiagContinuantMatrix q =
      Matrix.of fun (i j : Fin q.length) ↦
        if (i : ℕ) = j then q[(i : ℕ)]
        else if (j : ℕ) = i + 1 then 1
        else if (i : ℕ) = j + 1 then -1
        else 0 := by
  rfl

/-- Entrywise defining formula for `tridiagContinuantMatrix`. -/
theorem tridiagContinuantMatrix_apply {R : Type*} [Ring R] (q : List R)
    (i j : Fin q.length) :
    tridiagContinuantMatrix q i j =
      if (i : ℕ) = j then q[(i : ℕ)]
      else if (j : ℕ) = i + 1 then 1
      else if (i : ℕ) = j + 1 then -1
      else 0 := by
  rfl

/-- Diagonal entries of `tridiagContinuantMatrix q` equal `q[(i : ℕ)]`. -/
@[simp]
theorem tridiagContinuantMatrix_diag {R : Type*} [Ring R] (q : List R) (i : Fin q.length) :
    tridiagContinuantMatrix q i i = q[(i : ℕ)] := by
  rw [tridiagContinuantMatrix_apply]
  split_ifs <;> first | rfl | contradiction

/-- Superdiagonal entries `(i, j)` with `(j : ℕ) = i + 1` of `tridiagContinuantMatrix q`
equal `1`. -/
@[simp]
theorem tridiagContinuantMatrix_superdiag {R : Type*} [Ring R] (q : List R)
    {i j : Fin q.length} (h : (j : ℕ) = i + 1) :
    tridiagContinuantMatrix q i j = 1 := by
  rw [tridiagContinuantMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Subdiagonal entries `(i, j)` with `(i : ℕ) = j + 1` of `tridiagContinuantMatrix q`
equal `-1`. -/
@[simp]
theorem tridiagContinuantMatrix_subdiag {R : Type*} [Ring R] (q : List R)
    {i j : Fin q.length} (h : (i : ℕ) = j + 1) :
    tridiagContinuantMatrix q i j = -1 := by
  rw [tridiagContinuantMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Off-tridiagonal entries of `tridiagContinuantMatrix q` vanish. -/
@[simp]
theorem tridiagContinuantMatrix_of_ne {R : Type*} [Ring R] (q : List R)
    {i j : Fin q.length} (h0 : i ≠ j) (h1 : (j : ℕ) ≠ i + 1) (h2 : (i : ℕ) ≠ j + 1) :
    tridiagContinuantMatrix q i j = 0 := by
  have hval : (i : ℕ) ≠ j := fun h ↦ h0 (Fin.ext h)
  rw [tridiagContinuantMatrix_apply]
  split_ifs <;> first | rfl | contradiction

private lemma tridiagContinuantMatrix_submatrix_succ {R : Type*} [Ring R] (a : R)
    (rest : List R) :
    (tridiagContinuantMatrix (a :: rest)).submatrix Fin.succ
        (0 : Fin (a :: rest).length).succAbove =
      tridiagContinuantMatrix rest := by
  ext i j
  rw [Matrix.submatrix_apply, Fin.succAbove_zero]
  rw [tridiagContinuantMatrix_apply, tridiagContinuantMatrix_apply]
  simp only [Fin.val_succ, add_left_inj, List.getElem_cons_succ]

private lemma tridiagContinuantMatrix_submatrix_succ_two {R : Type*} [Ring R] (a b : R)
    (rest : List R) :
    ((tridiagContinuantMatrix (a :: b :: rest)).submatrix Fin.succ
          (0 : Fin (b :: rest).length).succ.succAbove).submatrix
        (0 : Fin (b :: rest).length).succAbove Fin.succ =
      tridiagContinuantMatrix rest := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
  have hlt : (0 : Fin (b :: rest).length) < j.succ := Fin.succ_pos j
  rw [Fin.succAbove_succ_of_lt _ _ hlt]
  rw [tridiagContinuantMatrix_apply, tridiagContinuantMatrix_apply]
  simp only [Fin.val_succ, add_left_inj, List.getElem_cons_succ]

private lemma sum_fin_succ_two {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin (n + 2) → M) :
    ∑ j : Fin (n + 2), f j = f 0 + f (0 : Fin (n + 1)).succ + ∑ k : Fin n, f k.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  exact (add_assoc _ _ _).symm

/-- The determinant of the empty tridiagonal continuant matrix is `1`. -/
theorem det_tridiagContinuantMatrix_nil {R : Type*} [CommRing R] :
    (tridiagContinuantMatrix ([] : List R)).det = 1 :=
  Matrix.det_fin_zero

/-- The determinant of a singleton tridiagonal continuant matrix `[b]` is `b`. -/
theorem det_tridiagContinuantMatrix_singleton {R : Type*} [CommRing R] (b : R) :
    (tridiagContinuantMatrix [b]).det = b := by
  rw [Matrix.det_fin_one, tridiagContinuantMatrix_diag]
  rfl

/-- Two-step Laplace-expansion recurrence for the determinant of `tridiagContinuantMatrix`:
`det T(a :: b :: rest) = a * det T(b :: rest) + det T(rest)`. -/
theorem det_tridiagContinuantMatrix_cons_cons {R : Type*} [CommRing R] (a b : R)
    (rest : List R) :
    (tridiagContinuantMatrix (a :: b :: rest)).det =
      a * (tridiagContinuantMatrix (b :: rest)).det + (tridiagContinuantMatrix rest).det := by
  let A : Matrix (Fin (rest.length + 2)) (Fin (rest.length + 2)) R :=
    tridiagContinuantMatrix (a :: b :: rest)
  change A.det = _
  rw [Matrix.det_succ_row_zero A, sum_fin_succ_two]
  have htail :
      (∑ k : Fin rest.length,
        (-1 : R) ^ ((k.succ.succ : Fin (rest.length + 2)) : ℕ) *
          A 0 k.succ.succ *
          (A.submatrix Fin.succ k.succ.succ.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : A 0 k.succ.succ = 0 := by
      refine tridiagContinuantMatrix_of_ne (a :: b :: rest) ?_ ?_ ?_
      · intro h
        have h' := congrArg Fin.val h
        simp only [Fin.val_zero, Fin.val_succ] at h'
        omega
      · simp only [Fin.val_zero, Fin.val_succ]
        omega
      · simp only [Fin.val_zero, Fin.val_succ]
        omega
    simp [hk]
  have h00 : A 0 0 = a := by
    dsimp only [A]
    exact tridiagContinuantMatrix_diag (a :: b :: rest) 0
  have h01 : A 0 (0 : Fin (rest.length + 1)).succ = 1 := by
    refine tridiagContinuantMatrix_superdiag (a :: b :: rest) ?_
    simp
  have hsub0 :
      A.submatrix Fin.succ (0 : Fin (rest.length + 2)).succAbove =
        tridiagContinuantMatrix (b :: rest) :=
    tridiagContinuantMatrix_submatrix_succ a (b :: rest)
  let B : Matrix (Fin (rest.length + 1)) (Fin (rest.length + 1)) R :=
    A.submatrix Fin.succ (0 : Fin (rest.length + 1)).succ.succAbove
  have hBdet : B.det = -(tridiagContinuantMatrix rest).det := by
    rw [Matrix.det_succ_column_zero B, Fin.sum_univ_succ]
    have hBtail :
        (∑ k : Fin rest.length,
          (-1 : R) ^ ((k.succ : Fin (rest.length + 1)) : ℕ) * B k.succ 0 *
            (B.submatrix k.succ.succAbove Fin.succ).det) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hBk : B k.succ 0 = 0 := by
        dsimp only [B]
        rw [Matrix.submatrix_apply, Fin.succAbove_succ_self, Fin.castSucc_zero]
        refine tridiagContinuantMatrix_of_ne (a :: b :: rest) ?_ ?_ ?_
        · intro h
          have h' := congrArg Fin.val h
          simp only [Fin.val_zero, Fin.val_succ] at h'
          omega
        · simp only [Fin.val_zero, Fin.val_succ]
          omega
        · simp only [Fin.val_zero, Fin.val_succ]
          omega
      simp [hBk]
    have hB00 : B 0 0 = -1 := by
      dsimp only [B]
      rw [Matrix.submatrix_apply, Fin.succAbove_succ_self, Fin.castSucc_zero]
      refine tridiagContinuantMatrix_subdiag (a :: b :: rest) ?_
      simp
    have hBsub :
        B.submatrix (0 : Fin (rest.length + 1)).succAbove Fin.succ =
          tridiagContinuantMatrix rest :=
      tridiagContinuantMatrix_submatrix_succ_two a b rest
    rw [hBtail, add_zero, Fin.val_zero, pow_zero, one_mul, hB00, hBsub]
    ring
  change
    (-1 : R) ^ ((0 : Fin (rest.length + 2)) : ℕ) * A 0 0 *
        (A.submatrix Fin.succ (0 : Fin (rest.length + 2)).succAbove).det +
      (-1 : R) ^ (((0 : Fin (rest.length + 1)).succ : Fin (rest.length + 2)) : ℕ) *
        A 0 (0 : Fin (rest.length + 1)).succ * B.det +
      ∑ k : Fin rest.length,
        (-1 : R) ^ ((k.succ.succ : Fin (rest.length + 2)) : ℕ) *
          A 0 k.succ.succ *
          (A.submatrix Fin.succ k.succ.succ.succAbove).det =
      a * (tridiagContinuantMatrix (b :: rest)).det + (tridiagContinuantMatrix rest).det
  rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, h00, hsub0, Fin.val_succ, Fin.val_zero,
    zero_add, pow_one, h01, hBdet]
  ring

/-- The determinant of `tridiagContinuantMatrix q` equals the Euler continuant
`GenContFract.continuant q` over any commutative ring `R`. -/
theorem det_tridiagContinuantMatrix {R : Type*} [CommRing R] :
    ∀ q : List R, (tridiagContinuantMatrix q).det = GenContFract.continuant q
  | [] => by
    rw [det_tridiagContinuantMatrix_nil, GenContFract.continuant_nil]
  | [b] => by
    rw [det_tridiagContinuantMatrix_singleton, GenContFract.continuant_singleton]
  | a :: b :: rest => by
    rw [det_tridiagContinuantMatrix_cons_cons, det_tridiagContinuantMatrix (b :: rest),
      det_tridiagContinuantMatrix rest, GenContFract.continuant_cons_cons]

end TridiagMatrix

/-! ### Reversal Symmetry (Section 1, L128–132) -/

section Reversal

/-- Euler reversal symmetry: `GenContFract.continuant q.reverse = GenContFract.continuant q`
over any commutative ring `R`. -/
theorem continuant_reverse {R : Type*} [CommRing R] (q : List R) :
    GenContFract.continuant q.reverse = GenContFract.continuant q :=
  GenContFract.continuant_reverse q

/-- Determinant reversal symmetry for tridiagonal continuant matrices over any commutative
ring `R`. -/
theorem det_tridiagContinuantMatrix_reverse {R : Type*} [CommRing R] (q : List R) :
    (tridiagContinuantMatrix q.reverse).det = (tridiagContinuantMatrix q).det := by
  rw [det_tridiagContinuantMatrix, det_tridiagContinuantMatrix, continuant_reverse]

end Reversal

/-! ### Euclidean Algorithm and Continuants (Section 1, L133–142) -/

section EuclideanAlgorithm

/-- List of partial quotients generated by applying the Euclidean algorithm to `s / r`:
returns `[]` for `r = 0`, `[s / r]` when `r ∣ s`, and `(s / r) :: euclidQuotients r (s % r)`
otherwise. -/
def euclidQuotients (s r : ℕ) : List ℕ :=
  if r = 0 then []
  else if s % r = 0 then [s / r]
  else (s / r) :: euclidQuotients r (s % r)
termination_by r
decreasing_by
  exact Nat.mod_lt s (by omega)

/-- Unfolding equation for `euclidQuotients`. -/
theorem euclidQuotients_def (s r : ℕ) :
    euclidQuotients s r =
      if r = 0 then []
      else if s % r = 0 then [s / r]
      else (s / r) :: euclidQuotients r (s % r) := by
  rw [euclidQuotients]

/-- For `r = 0`, `euclidQuotients s 0 = []`. -/
@[simp]
theorem euclidQuotients_zero (s : ℕ) : euclidQuotients s 0 = [] := by
  rw [euclidQuotients_def]
  simp

/-- Base step of `euclidQuotients`: when `0 < r` and `s % r = 0`,
`euclidQuotients s r = [s / r]`. -/
theorem euclidQuotients_of_mod_eq_zero {s r : ℕ} (hr : 0 < r) (hmod : s % r = 0) :
    euclidQuotients s r = [s / r] := by
  rw [euclidQuotients_def]
  split_ifs <;> first | rfl | omega

/-- Recursive step of `euclidQuotients`: when `0 < r` and `s % r ≠ 0`,
`euclidQuotients s r = (s / r) :: euclidQuotients r (s % r)`. -/
theorem euclidQuotients_of_mod_ne_zero {s r : ℕ} (hr : 0 < r) (hmod : s % r ≠ 0) :
    euclidQuotients s r = (s / r) :: euclidQuotients r (s % r) := by
  rw [euclidQuotients_def]
  split_ifs <;> first | rfl | omega

/-- Whenever `0 < r`, `euclidQuotients s r` is nonempty. -/
theorem euclidQuotients_nonempty {s r : ℕ} (hr : 0 < r) : euclidQuotients s r ≠ [] := by
  by_cases hmod : s % r = 0
  · rw [euclidQuotients_of_mod_eq_zero hr hmod]
    simp
  · rw [euclidQuotients_of_mod_ne_zero hr hmod]
    simp

/-- Whenever `0 < r`, the head of `euclidQuotients s r` equals `s / r`. -/
theorem euclidQuotients_head {s r : ℕ} (hr : 0 < r) :
    (euclidQuotients s r).head (euclidQuotients_nonempty hr) = s / r := by
  by_cases hmod : s % r = 0
  · simp [euclidQuotients_of_mod_eq_zero hr hmod]
  · simp [euclidQuotients_of_mod_ne_zero hr hmod]

/-- When `0 < r ≤ s`, every partial quotient in `euclidQuotients s r` is at least `1`. -/
theorem euclidQuotients_pos {s r : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    ∀ c ∈ euclidQuotients s r, 1 ≤ c := by
  have hdiv : 1 ≤ s / r := Nat.div_pos hrs hr
  by_cases hmod : s % r = 0
  · rw [euclidQuotients_of_mod_eq_zero hr hmod]
    intro c hc
    rw [List.mem_singleton] at hc
    rwa [hc]
  · rw [euclidQuotients_of_mod_ne_zero hr hmod]
    have hmod_pos : 0 < s % r := Nat.pos_of_ne_zero hmod
    have hmod_le : s % r ≤ r := (Nat.mod_lt s hr).le
    have ih := euclidQuotients_pos hmod_pos hmod_le
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hdiv
    · exact ih c hc'
termination_by r
decreasing_by
  exact Nat.mod_lt s hr

/-- When `0 < r` and `2 * r ≤ s`, the initial quotient of `euclidQuotients s r` is at least `2`.
-/
theorem euclidQuotients_head_ge_two {s r : ℕ} (hr : 0 < r) (h2r : 2 * r ≤ s) :
    2 ≤ (euclidQuotients s r).head (euclidQuotients_nonempty hr) := by
  rw [euclidQuotients_head hr]
  exact (Nat.le_div_iff_mul_le hr).mpr h2r

private lemma euclidQuotients_last_ge_two_aux {s r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime s r) :
    2 ≤ (euclidQuotients s r).getLast (euclidQuotients_nonempty (zero_lt_one.trans hr)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hmod_ne : s % r ≠ 0 := by
    intro hmod
    have hdvd : r ∣ s := Nat.dvd_of_mod_eq_zero hmod
    have hle : r ≤ 1 := Nat.le_of_dvd zero_lt_one (hcop ▸ Nat.dvd_gcd hdvd dvd_rfl)
    omega
  have hrec := euclidQuotients_of_mod_ne_zero hr_pos hmod_ne
  have hne_tail : euclidQuotients r (s % r) ≠ [] :=
    euclidQuotients_nonempty (Nat.pos_of_ne_zero hmod_ne)
  have hlast :
      (euclidQuotients s r).getLast (euclidQuotients_nonempty hr_pos) =
        (euclidQuotients r (s % r)).getLast hne_tail := by
    simp [hrec, List.getLast_cons hne_tail]
  rw [hlast]
  by_cases h1 : s % r = 1
  · have hq : euclidQuotients r (s % r) = [r] := by
      rw [h1, euclidQuotients_of_mod_eq_zero one_pos (Nat.mod_one r), Nat.div_one]
    simp only [hq, List.getLast_singleton]
    exact hr
  · have hm_lt : 1 < s % r := by omega
    have hcop' : Nat.Coprime r (s % r) := by
      rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec r s, Nat.gcd_comm]
      exact hcop
    exact euclidQuotients_last_ge_two_aux hm_lt hcop'
termination_by r
decreasing_by
  exact Nat.mod_lt s hr_pos

/-- When `1 < r` and `Nat.Coprime s r`, the last partial quotient of `euclidQuotients s r` is at
least `2`. -/
theorem euclidQuotients_last_ge_two {s r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime s r) :
    2 ≤ (euclidQuotients s r).getLast (euclidQuotients_nonempty (zero_lt_one.trans hr)) :=
  euclidQuotients_last_ge_two_aux hr hcop

private lemma continuant_euclidQuotients_gcd_pair {s r : ℕ} (hr : 0 < r) :
    GenContFract.continuant (euclidQuotients s r) = s / Nat.gcd s r ∧
      GenContFract.continuant (euclidQuotients s r).tail = r / Nat.gcd s r := by
  by_cases hmod : s % r = 0
  · have hdvd : r ∣ s := Nat.dvd_of_mod_eq_zero hmod
    have hgcd : Nat.gcd s r = r := Nat.gcd_eq_right hdvd
    rw [euclidQuotients_of_mod_eq_zero hr hmod, hgcd, List.tail_cons]
    simp [Nat.div_self hr]
  · have hm_pos : 0 < s % r := Nat.pos_of_ne_zero hmod
    have hgcd_eq : Nat.gcd r (s % r) = Nat.gcd s r := by
      rw [Nat.gcd_comm, ← Nat.gcd_rec r s, Nat.gcd_comm]
    have ih := continuant_euclidQuotients_gcd_pair hm_pos (s := r)
    rw [hgcd_eq] at ih
    have hne : euclidQuotients r (s % r) ≠ [] := euclidQuotients_nonempty hm_pos
    rcases List.exists_cons_of_ne_nil hne with ⟨b, tl, hbtl⟩
    have hrec : euclidQuotients s r = (s / r) :: b :: tl := by
      rw [euclidQuotients_of_mod_ne_zero hr hmod, hbtl]
    have hih1 : GenContFract.continuant (b :: tl) = r / Nat.gcd s r := by
      rw [← hbtl]
      exact ih.1
    have hih2 : GenContFract.continuant tl = (s % r) / Nat.gcd s r := by
      have htl : (euclidQuotients r (s % r)).tail = tl := by rw [hbtl, List.tail_cons]
      rw [← htl]
      exact ih.2
    let d := Nat.gcd s r
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right s hr
    obtain ⟨r', hr'⟩ := Nat.gcd_dvd_right s r
    have hd_s : d ∣ s := Nat.gcd_dvd_left s r
    have hdiv_add : (s / r) * r + s % r = s := by
      rw [mul_comm]
      exact Nat.div_add_mod s r
    have hd_mul : d ∣ (s / r) * r :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right s r) (s / r)
    have hd_m : d ∣ s % r :=
      (Nat.dvd_add_right hd_mul).mp (hdiv_add.symm ▸ hd_s)
    obtain ⟨m', hm'⟩ := hd_m
    have hs_eq : s = d * ((s / r) * r' + m') := by
      have h1 : (s / r) * r = (s / r) * (d * r') := congrArg ((s / r) * ·) hr'
      calc s = (s / r) * r + s % r := hdiv_add.symm
        _ = (s / r) * (d * r') + d * m' := by rw [h1, hm']
        _ = d * ((s / r) * r' + m') := by ring
    have hnum : (s / r) * (r / d) + (s % r) / d = s / d := by
      have h1 : r / d = (d * r') / d := congrArg (· / d) hr'
      have h2 : (s % r) / d = (d * m') / d := congrArg (· / d) hm'
      calc (s / r) * (r / d) + (s % r) / d
          = (s / r) * ((d * r') / d) + (d * m') / d := by rw [h1, h2]
        _ = (s / r) * r' + m' := by rw [Nat.mul_div_right _ hd_pos, Nat.mul_div_right _ hd_pos]
        _ = (d * ((s / r) * r' + m')) / d := (Nat.mul_div_right _ hd_pos).symm
        _ = s / d := by rw [← hs_eq]
    rw [hrec]
    constructor
    · rw [GenContFract.continuant_cons_cons, hih1, hih2]
      exact hnum
    · rw [List.tail_cons, hih1]
termination_by r
decreasing_by
  exact Nat.mod_lt s hr

/-- General Euclidean continuant reconstruction of the numerator: for any `s` and `0 < r`,
`GenContFract.continuant (euclidQuotients s r) = s / Nat.gcd s r`. -/
theorem continuant_euclidQuotients_gcd {s r : ℕ} (hr : 0 < r) :
    GenContFract.continuant (euclidQuotients s r) = s / Nat.gcd s r :=
  (continuant_euclidQuotients_gcd_pair hr).1

/-- General Euclidean continuant reconstruction of the denominator: for any `s` and `0 < r`,
`GenContFract.continuant (euclidQuotients s r).tail = r / Nat.gcd s r`. -/
theorem continuant_tail_euclidQuotients_gcd {s r : ℕ} (hr : 0 < r) :
    GenContFract.continuant (euclidQuotients s r).tail = r / Nat.gcd s r :=
  (continuant_euclidQuotients_gcd_pair hr).2

/-- Reconstruction of the numerator `s` from `euclidQuotients s r` when `0 < r` and
`Nat.Coprime s r`. -/
theorem continuant_euclidQuotients {s r : ℕ} (hr : 0 < r) (hcop : Nat.Coprime s r) :
    GenContFract.continuant (euclidQuotients s r) = s := by
  rw [continuant_euclidQuotients_gcd hr, hcop.gcd_eq_one, Nat.div_one]

/-- Reconstruction of the denominator `r` from `(euclidQuotients s r).tail` when `0 < r` and
`Nat.Coprime s r`. -/
theorem continuant_tail_euclidQuotients {s r : ℕ} (hr : 0 < r) (hcop : Nat.Coprime s r) :
    GenContFract.continuant (euclidQuotients s r).tail = r := by
  rw [continuant_tail_euclidQuotients_gcd hr, hcop.gcd_eq_one, Nat.div_one]

/-- Erratum witness for Section 1 (L133–142): without `Nat.Coprime s r`, the continuant of
`euclidQuotients s r` recovers `s / gcd s r` and `r / gcd s r` rather than `s` and `r`; e.g. for
`s = 4, r = 2`, `euclidQuotients 4 2 = [2]`, whose continuant is `2 ≠ 4`. -/
theorem euclid_continuant_erratum_coprime :
    0 < (2 : ℕ) ∧ (2 : ℕ) < 4 ∧ euclidQuotients 4 2 = [2] ∧
      GenContFract.continuant (euclidQuotients 4 2) ≠ 4 ∧
      GenContFract.continuant (euclidQuotients 4 2).tail ≠ 2 := by
  have hq : euclidQuotients 4 2 = [2] := by
    rw [euclidQuotients_of_mod_eq_zero (by decide) (by decide)]
  refine ⟨by decide, by decide, hq, ?_, ?_⟩
  · rw [hq]
    simp
  · rw [hq]
    simp

private lemma two_le_continuant_of_canonical {q : List ℕ} (hq : q ≠ [])
    (hpos : ∀ c ∈ q, 1 ≤ c) (hlast : 2 ≤ q.getLast hq) :
    2 ≤ GenContFract.continuant q := by
  cases q with
  | nil => exact absurd rfl hq
  | cons a rest =>
    cases rest with
    | nil =>
      simpa using hlast
    | cons b tl =>
      have hrest_pos : ∀ c ∈ b :: tl, 1 ≤ c := fun c hc ↦ hpos c (List.mem_cons_of_mem a hc)
      have ha : 1 ≤ a := hpos a List.mem_cons_self
      have h1 : 1 ≤ GenContFract.continuant (b :: tl) :=
        GenContFract.one_le_continuant hrest_pos
      have hlt : GenContFract.continuant (b :: tl) < GenContFract.continuant (a :: b :: tl) :=
        GenContFract.continuant_lt_cons ha (List.cons_ne_nil b tl) hrest_pos
      omega

private lemma continuant_lt_of_canonical_cons {a b : ℕ} {rest : List ℕ}
    (hpos : ∀ c ∈ a :: b :: rest, 1 ≤ c) (hlast : 2 ≤ (a :: b :: rest).getLast (by simp)) :
    GenContFract.continuant rest < GenContFract.continuant (b :: rest) := by
  cases rest with
  | nil =>
    have hb : 2 ≤ b := by simpa using hlast
    simp only [GenContFract.continuant_nil, GenContFract.continuant_singleton]
    omega
  | cons c tl =>
    have hb : 1 ≤ b := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
    have hrest : ∀ x ∈ c :: tl, 1 ≤ x := fun x hx ↦
      hpos x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
    exact GenContFract.continuant_lt_cons hb (List.cons_ne_nil c tl) hrest

private lemma nat_mul_add_eq_inj {a₁ a₂ D r₁ r₂ : ℕ} (hr₁ : r₁ < D) (hr₂ : r₂ < D)
    (heq : a₁ * D + r₁ = a₂ * D + r₂) : a₁ = a₂ ∧ r₁ = r₂ := by
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · have h1 : a₁ + 1 ≤ a₂ := hlt
    have h2 : a₁ * D + r₁ < (a₁ + 1) * D := by linarith
    have h3 : (a₁ + 1) * D ≤ a₂ * D := Nat.mul_le_mul_right D h1
    omega
  · exact ⟨rfl, by omega⟩
  · have h1 : a₂ + 1 ≤ a₁ := hgt
    have h2 : a₂ * D + r₂ < (a₂ + 1) * D := by linarith
    have h3 : (a₂ + 1) * D ≤ a₁ * D := Nat.mul_le_mul_right D h1
    omega

/-- Uniqueness of canonical simple continuant lists: any two nonempty lists of positive
integers whose last entry is at least `2` are equal whenever both their continuants and the
continuants of their tails agree. -/
theorem continuant_eq_of_canonical {q₁ q₂ : List ℕ} (hq₁ : q₁ ≠ [])
    (hpos₁ : ∀ c ∈ q₁, 1 ≤ c) (hlast₁ : 2 ≤ q₁.getLast hq₁) (hq₂ : q₂ ≠ [])
    (hpos₂ : ∀ c ∈ q₂, 1 ≤ c) (hlast₂ : 2 ≤ q₂.getLast hq₂)
    (hK : GenContFract.continuant q₁ = GenContFract.continuant q₂)
    (hKtail : GenContFract.continuant q₁.tail = GenContFract.continuant q₂.tail) :
    q₁ = q₂ := by
  cases q₁ with
  | nil => exact absurd rfl hq₁
  | cons a₁ rest₁ =>
    cases rest₁ with
    | nil =>
      cases q₂ with
      | nil => exact absurd rfl hq₂
      | cons a₂ rest₂ =>
        cases rest₂ with
        | nil =>
          have ha : a₁ = a₂ := by simpa using hK
          rw [ha]
        | cons b₂ tl₂ =>
          exfalso
          have hpos_t₂ : ∀ c ∈ b₂ :: tl₂, 1 ≤ c := fun c hc ↦
            hpos₂ c (List.mem_cons_of_mem a₂ hc)
          have hlast_t₂ : 2 ≤ (b₂ :: tl₂).getLast (List.cons_ne_nil b₂ tl₂) := by
            simpa using hlast₂
          have h2 : 2 ≤ GenContFract.continuant (b₂ :: tl₂) :=
            two_le_continuant_of_canonical (List.cons_ne_nil b₂ tl₂) hpos_t₂ hlast_t₂
          simp only [List.tail_cons, GenContFract.continuant_nil] at hKtail
          omega
    | cons b₁ tl₁ =>
      cases q₂ with
      | nil => exact absurd rfl hq₂
      | cons a₂ rest₂ =>
        cases rest₂ with
        | nil =>
          exfalso
          have hpos_t₁ : ∀ c ∈ b₁ :: tl₁, 1 ≤ c := fun c hc ↦
            hpos₁ c (List.mem_cons_of_mem a₁ hc)
          have hlast_t₁ : 2 ≤ (b₁ :: tl₁).getLast (List.cons_ne_nil b₁ tl₁) := by
            simpa using hlast₁
          have h2 : 2 ≤ GenContFract.continuant (b₁ :: tl₁) :=
            two_le_continuant_of_canonical (List.cons_ne_nil b₁ tl₁) hpos_t₁ hlast_t₁
          simp only [List.tail_cons, GenContFract.continuant_nil] at hKtail
          omega
        | cons b₂ tl₂ =>
          have hlt₁ : GenContFract.continuant tl₁ < GenContFract.continuant (b₁ :: tl₁) :=
            continuant_lt_of_canonical_cons hpos₁ hlast₁
          have hlt₂ : GenContFract.continuant tl₂ < GenContFract.continuant (b₂ :: tl₂) :=
            continuant_lt_of_canonical_cons hpos₂ hlast₂
          have hD :
              GenContFract.continuant (b₁ :: tl₁) = GenContFract.continuant (b₂ :: tl₂) := by
            simpa using hKtail
          have hK' :
              a₁ * GenContFract.continuant (b₁ :: tl₁) + GenContFract.continuant tl₁ =
                a₂ * GenContFract.continuant (b₁ :: tl₁) + GenContFract.continuant tl₂ := by
            simpa [GenContFract.continuant_cons_cons, hD] using hK
          have hlt₂' : GenContFract.continuant tl₂ < GenContFract.continuant (b₁ :: tl₁) := by
            rwa [hD]
          obtain ⟨ha, hrem⟩ := nat_mul_add_eq_inj hlt₁ hlt₂' hK'
          have hpos_t₁ : ∀ c ∈ b₁ :: tl₁, 1 ≤ c := fun c hc ↦
            hpos₁ c (List.mem_cons_of_mem a₁ hc)
          have hpos_t₂ : ∀ c ∈ b₂ :: tl₂, 1 ≤ c := fun c hc ↦
            hpos₂ c (List.mem_cons_of_mem a₂ hc)
          have hlast_t₁ : 2 ≤ (b₁ :: tl₁).getLast (List.cons_ne_nil b₁ tl₁) := by
            simpa using hlast₁
          have hlast_t₂ : 2 ≤ (b₂ :: tl₂).getLast (List.cons_ne_nil b₂ tl₂) := by
            simpa using hlast₂
          have htail_eq : b₁ :: tl₁ = b₂ :: tl₂ :=
            continuant_eq_of_canonical (List.cons_ne_nil b₁ tl₁) hpos_t₁ hlast_t₁
              (List.cons_ne_nil b₂ tl₂) hpos_t₂ hlast_t₂ hD (by simpa using hrem)
          rw [ha, htail_eq]
termination_by q₁.length

end EuclideanAlgorithm

/-! ### Smith's Palindromic Continuant and Sum-of-Squares Theorem (Section 1, L143–157) -/

section SmithTwoSquares

private lemma two_mul_dropLast_add_one_le {L : List ℕ} (hL : 2 ≤ L.length)
    (hpos : ∀ c ∈ L, 1 ≤ c) (hlast : 2 ≤ L.getLast (List.ne_nil_of_length_pos (by omega))) :
    2 * GenContFract.continuant L.dropLast + 1 ≤ GenContFract.continuant L := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  let l := L.dropLast
  let b := L.getLast hne
  have hL_eq : L = l ++ [b] := (List.dropLast_append_getLast hne).symm
  have hl_ne : l ≠ [] := by
    intro h0
    have hlen : L.length = 1 := by
      calc L.length = (l ++ [b]).length := by rw [hL_eq]
        _ = 1 := by simp [h0]
    omega
  have hl_rev_ne : l.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hl_ne
  rcases List.exists_cons_of_ne_nil hl_rev_ne with ⟨u, v, huv⟩
  have hL_rev : L.reverse = b :: u :: v := by
    rw [hL_eq, List.reverse_append, List.reverse_singleton, List.singleton_append, huv]
  have hK_L :
      GenContFract.continuant L =
        b * GenContFract.continuant l + GenContFract.continuant v := by
    calc GenContFract.continuant L
        = GenContFract.continuant L.reverse := (GenContFract.continuant_reverse L).symm
      _ = b * GenContFract.continuant (u :: v) + GenContFract.continuant v := by
          rw [hL_rev, GenContFract.continuant_cons_cons]
      _ = b * GenContFract.continuant l.reverse + GenContFract.continuant v := by rw [huv]
      _ = b * GenContFract.continuant l + GenContFract.continuant v := by
          rw [GenContFract.continuant_reverse]
  have hv_pos : ∀ c ∈ v, 1 ≤ c := by
    intro c hc
    have hmem_rev : c ∈ L.reverse := by
      rw [hL_rev]
      exact List.mem_cons_of_mem b (List.mem_cons_of_mem u hc)
    exact hpos c (List.mem_reverse.mp hmem_rev)
  have h1_v : 1 ≤ GenContFract.continuant v := GenContFract.one_le_continuant hv_pos
  have hb_mul : 2 * GenContFract.continuant l ≤ b * GenContFract.continuant l :=
    Nat.mul_le_mul_right _ hlast
  dsimp only [l] at hK_L hb_mul
  rw [hK_L]
  omega

/-- Any `x₀` satisfying `1 < x₀ ≤ (p - 1) / 2` and admitting a palindromic continuant
representation `p = K(q ++ q.reverse)` and `x₀ = K((q ++ q.reverse).tail)` for a nonempty list
`q : List ℕ` satisfies `IsStormerPair p x₀` (in particular, `x₀ ^ 2 ≡ -1 [ZMOD p]`). -/
theorem isStormerPair_of_palindromic_continuant {p x₀ : ℕ} (hp : IsPrimeOneModFour p)
    (hx₀_gt : 1 < x₀) (hx₀_le : x₀ ≤ (p - 1) / 2)
    (hq : ∃ q : List ℕ, q ≠ [] ∧
      let pal := q ++ q.reverse
      p = GenContFract.continuant pal ∧ x₀ = GenContFract.continuant pal.tail) :
    IsStormerPair p x₀ := by
  rcases hq with ⟨q, hq_ne, hp_eq, hx₀_eq⟩
  rcases List.exists_cons_of_ne_nil hq_ne with ⟨a, m, rfl⟩
  let mid : List ℕ := m ++ m.reverse
  have hpal_eq : (a :: m) ++ (a :: m).reverse = a :: mid ++ [a] := by
    simp [mid, List.append_assoc]
  have htail_eq : ((a :: m) ++ (a :: m).reverse).tail = mid ++ [a] := by
    rw [hpal_eq]
    rfl
  have hdrop_rev : (a :: mid).reverse = mid ++ [a] := by
    simp [mid, List.append_assoc]
  have hK_drop : GenContFract.continuant (a :: mid) = x₀ := by
    rw [← GenContFract.continuant_reverse, hdrop_rev, ← htail_eq]
    exact hx₀_eq.symm
  let f : ℕ →+* ℤ := Nat.castRingHom ℤ
  have hcas := GenContFract.continuant_mul_sub_mul (f a) (mid.map f) (f a)
  have h1 : GenContFract.continuant (f a :: mid.map f ++ [f a]) = (p : ℤ) := by
    have hmap : (((a :: m) ++ (a :: m).reverse).map f) = f a :: mid.map f ++ [f a] := by
      rw [hpal_eq]
      simp
    rw [← hmap, ← GenContFract.map_continuant f, ← hp_eq]
    rfl
  have h2 : GenContFract.continuant (f a :: mid.map f) = (x₀ : ℤ) := by
    have hmap : ((a :: mid).map f) = f a :: mid.map f := by simp
    rw [← hmap, ← GenContFract.map_continuant f, hK_drop]
    rfl
  have h3 : GenContFract.continuant (mid.map f ++ [f a]) = (x₀ : ℤ) := by
    have hmap : ((((a :: m) ++ (a :: m).reverse).tail).map f) = mid.map f ++ [f a] := by
      rw [htail_eq]
      simp
    rw [← hmap, ← GenContFract.map_continuant f, ← hx₀_eq]
    rfl
  have hlen : (mid.map f).length = 2 * m.length := by
    simp [mid, two_mul]
  have hpow : (-1 : ℤ) ^ (mid.map f).length = 1 := by
    rw [hlen, pow_mul, neg_one_sq, one_pow]
  rw [h1, h2, h3, hpow] at hcas
  have hdvd_int : (p : ℤ) ∣ (x₀ : ℤ) ^ 2 + 1 := by
    refine ⟨GenContFract.continuant (mid.map f), ?_⟩
    linarith
  have hdvd : p ∣ x₀ ^ 2 + 1 := by
    exact_mod_cast hdvd_int
  exact isStormerPair_iff_half_dvd.mpr ⟨hp, hx₀_gt, hx₀_le, hdvd⟩

/-- **Smith's Palindromic Continuant Theorem**: for every prime `p ≡ 1 [MOD 4]`, there exists a
unique `x₀` satisfying `1 < x₀ ≤ (p - 1) / 2` such that `p = K(q ++ q.reverse)` and
`x₀ = K((q ++ q.reverse).tail)` for a nonempty list `q` of positive integers; by
`isStormerPair_of_palindromic_continuant`, this unique `x₀` is the Størmer number of `p`. -/
theorem smith_palindromic_continuant {p : ℕ} (hp : IsPrimeOneModFour p) :
    ∃! x₀ : ℕ, 1 < x₀ ∧ x₀ ≤ (p - 1) / 2 ∧
      ∃ q : List ℕ, q ≠ [] ∧ (∀ c ∈ q, 1 ≤ c) ∧
        let pal := q ++ q.reverse
        p = GenContFract.continuant pal ∧ x₀ = GenContFract.continuant pal.tail := by
  let x₀ := stormerFun p
  have hx₀ : IsStormerPair p x₀ := stormerFun_spec hp
  have hx₀_gt1 : 1 < x₀ := hx₀.one_lt
  have hx₀_le : x₀ ≤ (p - 1) / 2 := stormerFun_le_half hp
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans hx₀_gt1
  have hx₀_lt : x₀ < p := hx₀.lt_prime
  have h2x₀ : 2 * x₀ + 1 ≤ p := hx₀.two_mul_add_one_le
  have hcop : Nat.Coprime p x₀ :=
    hp.prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx₀_pos hx₀_lt)
  let L := euclidQuotients p x₀
  have hL_ne : L ≠ [] := euclidQuotients_nonempty hx₀_pos
  have hL_pos : ∀ c ∈ L, 1 ≤ c := euclidQuotients_pos hx₀_pos hx₀_lt.le
  have hL_head : 2 ≤ L.head hL_ne := euclidQuotients_head_ge_two hx₀_pos (by omega)
  have hL_last : 2 ≤ L.getLast hL_ne := euclidQuotients_last_ge_two hx₀_gt1 hcop
  have hKp : GenContFract.continuant L = p := continuant_euclidQuotients hx₀_pos hcop
  have hKx : GenContFract.continuant L.tail = x₀ := continuant_tail_euclidQuotients hx₀_pos hcop
  have hL_len2 : 2 ≤ L.length := by
    by_contra hlt
    have hlen1 : L.length = 1 := by
      have hpos_len := List.length_pos_of_ne_nil hL_ne
      omega
    rcases List.length_eq_one_iff.mp hlen1 with ⟨a, ha⟩
    have hx1 : x₀ = 1 := by
      rw [← hKx, ha, List.tail_cons, GenContFract.continuant_nil]
    omega
  let y := GenContFract.continuant L.dropLast
  have hy_bound : 2 * y + 1 ≤ p := by
    rw [← hKp]
    exact two_mul_dropLast_add_one_le hL_len2 hL_pos hL_last
  have hy_lt : y < p := by omega
  rcases List.exists_cons_of_ne_nil hL_ne with ⟨a, t, hL_at⟩
  have ht_ne : t ≠ [] := by
    intro ht0
    have hlen : L.length = 1 := by rw [hL_at, ht0, List.length_singleton]
    omega
  let m := t.dropLast
  let b := t.getLast ht_ne
  have ht_eq : t = m ++ [b] := (List.dropLast_append_getLast ht_ne).symm
  have hL_decomp : L = a :: m ++ [b] := by rw [hL_at, ht_eq, List.cons_append]
  have hL_dropLast : L.dropLast = a :: m := by
    rw [hL_decomp, List.dropLast_concat]
  have hL_tail : L.tail = m ++ [b] := by
    rw [hL_at, List.tail_cons, ht_eq]
  have hzmod : (y : ZMod p) = (-1 : ZMod p) ^ m.length * (x₀ : ZMod p) := by
    let f : ℕ →+* ZMod p := Nat.castRingHom (ZMod p)
    have hcas := GenContFract.continuant_mul_sub_mul (f a) (m.map f) (f b)
    have h1 : GenContFract.continuant (f a :: m.map f ++ [f b]) = (p : ZMod p) := by
      have hmap : (L.map f) = f a :: m.map f ++ [f b] := by
        rw [hL_decomp]
        simp
      rw [← hmap, ← GenContFract.map_continuant f L, hKp]
      rfl
    have h2 : GenContFract.continuant (f a :: m.map f) = (y : ZMod p) := by
      have hmap : L.dropLast.map f = f a :: m.map f := by
        rw [hL_dropLast]
        simp
      rw [← hmap, ← GenContFract.map_continuant f L.dropLast]
      rfl
    have h3 : GenContFract.continuant (m.map f ++ [f b]) = (x₀ : ZMod p) := by
      have hmap : L.tail.map f = m.map f ++ [f b] := by
        rw [hL_tail]
        simp
      rw [← hmap, ← GenContFract.map_continuant f L.tail, hKx]
      rfl
    rw [h1, h2, h3, ZMod.natCast_self, zero_mul, zero_sub, List.length_map] at hcas
    have hx_sq : (x₀ : ZMod p) ^ 2 = -1 := (isStormerPair_def p x₀).mp hx₀ |>.2.2.2
    calc (y : ZMod p)
        = -((y : ZMod p) * (x₀ : ZMod p)) * (x₀ : ZMod p) := by
          rw [neg_mul, mul_assoc, ← sq, hx_sq, mul_neg_one, neg_neg]
      _ = (-1 : ZMod p) ^ m.length * (x₀ : ZMod p) := by rw [hcas]
  have hm_even : Even m.length := by
    rcases Nat.even_or_odd m.length with hev | ⟨k, hk⟩
    · exact hev
    · exfalso
      have hneg1 : (-1 : ZMod p) ^ m.length = -1 := by
        rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      rw [hneg1, neg_one_mul] at hzmod
      have hsub : ((p - x₀ : ℕ) : ZMod p) = -(x₀ : ZMod p) := by
        rw [Nat.cast_sub hx₀_lt.le, ZMod.natCast_self, zero_sub]
      rw [← hsub] at hzmod
      have hval := congrArg ZMod.val hzmod
      have hpx_lt : p - x₀ < p := by omega
      have : Fact (1 < p) := ⟨by have := hp.five_le; omega⟩
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy_lt,
        Nat.mod_eq_of_lt hpx_lt] at hval
      omega
  have hy_eq : y = x₀ := by
    rcases hm_even with ⟨k, hk⟩
    have hpos1 : (-1 : ZMod p) ^ m.length = 1 := by
      rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hpos1, one_mul] at hzmod
    have hval := congrArg ZMod.val hzmod
    have : Fact (1 < p) := ⟨by have := hp.five_le; omega⟩
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy_lt,
      Nat.mod_eq_of_lt hx₀_lt] at hval
    exact hval
  have hL_rev : L = L.reverse := by
    have hL_rev_ne : L.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hL_ne
    have hL_rev_pos : ∀ c ∈ L.reverse, 1 ≤ c := fun c hc ↦ hL_pos c (List.mem_reverse.mp hc)
    have hL_rev_last : 2 ≤ L.reverse.getLast hL_rev_ne := by
      rw [List.getLast_reverse]
      exact hL_head
    have hK_rev : GenContFract.continuant L = GenContFract.continuant L.reverse :=
      (GenContFract.continuant_reverse L).symm
    have hKtail_rev :
        GenContFract.continuant L.tail = GenContFract.continuant L.reverse.tail := by
      have hrev_tail : L.reverse.tail = L.dropLast.reverse := by
        rw [List.dropLast_eq_take, List.reverse_take]
        have h1 : L.length - (L.length - 1) = 1 := by omega
        rw [h1]
        cases hLr : L.reverse with
        | nil => exact absurd hLr hL_rev_ne
        | cons z zs => simp
      rw [hrev_tail, GenContFract.continuant_reverse]
      exact hKx.trans hy_eq.symm
    exact continuant_eq_of_canonical hL_ne hL_pos hL_last hL_rev_ne hL_rev_pos hL_rev_last
      hK_rev hKtail_rev
  rcases hm_even with ⟨k, hk⟩
  have hL_len_even : L.length = 2 * (k + 1) := by
    rw [hL_decomp, List.length_append, List.length_cons, List.length_singleton, hk]
    omega
  let q := L.take (k + 1)
  have hq_ne : q ≠ [] := by
    intro h0
    have hlen : q.length = 0 := by rw [h0, List.length_nil]
    have hq_len : q.length = k + 1 := by
      dsimp only [q]
      rw [List.length_take, min_eq_left (by omega)]
    omega
  have hq_pos : ∀ c ∈ q, 1 ≤ c := fun c hc ↦ hL_pos c (List.mem_of_mem_take hc)
  have hpal : q ++ q.reverse = L := by
    have hq_rev : q.reverse = L.drop (k + 1) := by
      dsimp only [q]
      rw [List.reverse_take, ← hL_rev]
      have hsub : L.length - (k + 1) = k + 1 := by omega
      rw [hsub]
    rw [hq_rev, List.take_append_drop]
  refine ⟨x₀, ⟨hx₀_gt1, hx₀_le, q, hq_ne, hq_pos, ?_⟩, ?_⟩
  · dsimp only
    rw [hpal]
    exact ⟨hKp.symm, hKx.symm⟩
  · rintro z ⟨hz_gt, hz_le, q', hq'_ne, _, hp_eq', hz_eq'⟩
    have hz : IsStormerPair p z :=
      isStormerPair_of_palindromic_continuant hp hz_gt hz_le ⟨q', hq'_ne, hp_eq', hz_eq'⟩
    exact (existsUnique_stormerPair hp).unique hz hx₀

/-- **Smith's Palindromic Sum-of-Squares Identity**: for any nonempty list `q : List ℕ`,
`K(q ++ q.reverse) = K(q) ^ 2 + K(q.dropLast) ^ 2`. -/
theorem palindromic_continuant_sum_two_squares {q : List ℕ} (hq : q ≠ []) :
    GenContFract.continuant (q ++ q.reverse) =
      GenContFract.continuant q ^ 2 + GenContFract.continuant q.dropLast ^ 2 := by
  let l := q.dropLast
  let a := q.getLast hq
  have hq_eq : q = l ++ [a] := (List.dropLast_append_getLast hq).symm
  have hrev : q.reverse = a :: l.reverse := by
    rw [hq_eq, List.reverse_append, List.reverse_singleton, List.singleton_append]
  have hsplit :
      GenContFract.continuant (q ++ q.reverse) =
        GenContFract.continuant q * GenContFract.continuant (a :: l.reverse) +
          GenContFract.continuant l * GenContFract.continuant l.reverse := by
    have hconcat : q ++ q.reverse = (l ++ [a]) ++ (a :: l.reverse) := by
      rw [← hq_eq, hrev]
    rw [hconcat, ← hq_eq]
    rw [hq_eq]
    exact GenContFract.continuant_append_singleton_cons l l.reverse a a
  have h1 : GenContFract.continuant (a :: l.reverse) = GenContFract.continuant q := by
    rw [← hrev, GenContFract.continuant_reverse]
  have h2 : GenContFract.continuant l.reverse = GenContFract.continuant l :=
    GenContFract.continuant_reverse l
  rw [hsplit, h1, h2, sq, sq]

/-- **Fermat's Two Squares Theorem via Smith's continuant proof**: every prime `p ≡ 1 [MOD 4]`
is the sum of two positive squares. -/
theorem smith_fermat_two_squares {p : ℕ} (hp : IsPrimeOneModFour p) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = a ^ 2 + b ^ 2 := by
  obtain ⟨_, ⟨_, _, q, hq, hq_pos, hp_eq, _⟩, _⟩ := smith_palindromic_continuant hp
  refine ⟨GenContFract.continuant q, GenContFract.continuant q.dropLast, ?_, ?_, ?_⟩
  · exact GenContFract.continuant_pos hq_pos
  · refine GenContFract.continuant_pos fun c hc ↦ ?_
    have hmem : c ∈ q := List.dropLast_subset q hc
    exact hq_pos c hmem
  · rw [hp_eq, palindromic_continuant_sum_two_squares hq]

end SmithTwoSquares

/-! ### Worked Example: Smith's Calculation for `p = 13` (Section 1, L158–169) -/

section Examples

/-- Verification of Smith's worked example `p = 13`, `x₀ = 5`:
`euclidQuotients 13 5 = [2, 1, 1, 2]`, `K([2, 1, 1, 2]) = 13`, `K([1, 1, 2]) = 5`,
`K([2, 1]) = 3`, `K([2]) = 2`, and `13 = 3 ^ 2 + 2 ^ 2`. -/
theorem example_smith_13 :
    euclidQuotients 13 5 = [2, 1, 1, 2] ∧
      GenContFract.continuant ([2, 1, 1, 2] : List ℕ) = 13 ∧
      GenContFract.continuant ([1, 1, 2] : List ℕ) = 5 ∧
      GenContFract.continuant ([2, 1] : List ℕ) = 3 ∧
      GenContFract.continuant ([2] : List ℕ) = 2 ∧
      (13 : ℕ) = 3 ^ 2 + 2 ^ 2 := by
  have heq : euclidQuotients 13 5 = [2, 1, 1, 2] := by
    rw [euclidQuotients_of_mod_ne_zero (by decide) (by decide)]
    rw [euclidQuotients_of_mod_ne_zero (by decide) (by decide)]
    rw [euclidQuotients_of_mod_ne_zero (by decide) (by decide)]
    rw [euclidQuotients_of_mod_eq_zero (by decide) (by decide)]
  refine ⟨heq, by simp, by simp, by simp, by simp, by norm_num⟩

/-- Erratum witness for Section 1 (L164): `x₀ = 5` satisfies `5 ^ 2 = -1` in `ZMod 13`, whereas
`5 ≠ -1` in `ZMod 13`. -/
theorem example_smith_13_erratum_mod : (5 : ZMod 13) ≠ -1 ∧ (5 : ZMod 13) ^ 2 = -1 := by
  decide

/-- Erratum witness for Section 1 (L167): `[2, 1] + [2] ^ 2 ≠ 13` and `3 ^ 3 + 2 ^ 2 ≠ 13`,
whereas `[2, 1] ^ 2 + [2] ^ 2 = 13` and `3 ^ 2 + 2 ^ 2 = 13`. -/
theorem example_smith_13_erratum_sq :
    GenContFract.continuant ([2, 1] : List ℕ) +
        GenContFract.continuant ([2] : List ℕ) ^ 2 ≠ 13 ∧
      (3 : ℕ) ^ 3 + 2 ^ 2 ≠ 13 ∧
      GenContFract.continuant ([2, 1] : List ℕ) ^ 2 +
        GenContFract.continuant ([2] : List ℕ) ^ 2 = 13 ∧
      (3 : ℕ) ^ 2 + 2 ^ 2 = 13 := by
  simp

end Examples

end Papers.arxiv_2511_03030
