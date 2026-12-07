module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Pascal Matrix and Its Minors

This module formalizes the shifted Pascal matrix $M_n(d)$ and its $(k, l)$ minors
$D_{n-1}^{(k,l)}(d)$ in Lean with standard axioms, proving its unit determinant, Pascal recurrence,
first-row binomial expansion, comatrix inverse characterization, closed-form rational product-sum
formula, and specialized minor evaluations for infinite-lattice partition-function derivatives.

## Main declarations

* `binomMatrixR`, `binomMatrix`, `binomDet`, `det_binomMatrixR`, `det_binomMatrix`,
  `binomDet_eq_one`: the $n \times n$ shifted Pascal matrix and its unit determinant $D_n(d) = 1$.
* `binomMinorFinR`, `binomMinorFin`, `binomMinorExt`, `binomMinorFin_eq_det_piecewise`,
  `binomMinorExt_eq_ite_det_piecewise`: `0`-based and extended `1`-based $(k, l)$ minors.
* `sum_sign_binomMinorExt_mul_choose`, `eq_binomMinorExt_of_sum_mul_choose`: comatrix orthogonality
  and uniqueness of $D_{n-1}^{(k,l)}(d)$ via $(M_n(d)^{\mathsf{T}})^{-1}$.
* `binomMinorExt_recurrence`, `binomMinorExt_eq_sum_first_row`, `binomMinorExt_one`,
  `binomMinorExt_size_one`, `binomMinorExt_characterization`, `binomMinorExt_closed_form`: Pascal
  recurrence, first-row expansion, recursive characterization, and closed-form rational formula.
* `binomMinorExt_col_one`, `binomMinorExt_zero_one_one`, `binomMinorExt_zero_two_one`,
  `binomMinorExt_one_one_one`, `det_updateCol_binomMatrixR`, `det_binomMinor_one_one_one`,
  `det_binomMinor_one_one_zero`, `det_binomMinor_two_one_zero`, `det_binomMinor_one_two_zero`:
  first-column evaluations and `Fin`-indexed minor determinants.

## Source correspondence

* Appendix C.1 (`\label{appendixC}`, `arXiv:2509.11797`): `\label{propdet}` (`det_binomMatrixR`,
  `binomDet_eq_one`), `\label{defDnkletendu}` (`binomMinorExt`,
  `binomMinorExt_eq_ite_det_piecewise`), `\label{relrecDnkl}` (`binomMinorExt_recurrence`),
  `\label{DnklenfonctionDn1l}` (`binomMinorExt_eq_sum_first_row`), comatrix uniqueness
  (`sum_sign_binomMinorExt_mul_choose`, `eq_binomMinorExt_of_sum_mul_choose`), recursive and
  closed-form propositions (`binomMinorExt_characterization`, `binomMinorExt_closed_form`), and
  examples `\label{110}`, `\label{111}` plus Appendix C.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_11797

open scoped Matrix

private lemma sum_fin_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ i : Fin n, f i.1) = ∑ i ∈ Finset.range n, f i :=
  Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-! ### Section 1: Shifted Pascal matrix and unit determinant -/

/-- The $n \times n$ shifted Pascal matrix over a commutative ring $R$, with `0`-based `(i, j)`
entry $\binom{d + i + j}{i}$ matching the `1`-based entry $\binom{d + (i-1) + (j-1)}{i-1}$. -/
def binomMatrixR (R : Type*) [CommRing R] (n d : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ ((d + i.1 + j.1).choose i.1 : R)

theorem binomMatrixR_def (R : Type*) [CommRing R] (n d : ℕ) :
    binomMatrixR R n d = Matrix.of fun i j ↦ ((d + i.1 + j.1).choose i.1 : R) := by rfl

@[simp, grind =]
theorem binomMatrixR_apply (R : Type*) [CommRing R] (n d : ℕ) (i j : Fin n) :
    binomMatrixR R n d i j = ((d + i.1 + j.1).choose i.1 : R) := by rfl

/-- The $n \times n$ integer shifted Pascal matrix $M_n(d)$ with `(i, j)`-entry
$\binom{d + i + j}{i}$. -/
def binomMatrix (n d : ℕ) : Matrix (Fin n) (Fin n) ℤ := binomMatrixR ℤ n d

theorem binomMatrix_def (n d : ℕ) : binomMatrix n d = binomMatrixR ℤ n d := by rfl

@[simp, grind =]
theorem binomMatrix_apply (n d : ℕ) (i j : Fin n) :
    binomMatrix n d i j = ((d + i.1 + j.1).choose i.1 : ℤ) := by rfl

/-- Mapping `binomMatrix n d` along the integer cast into `R` gives `binomMatrixR R n d`. -/
theorem map_binomMatrix (R : Type*) [CommRing R] (n d : ℕ) :
    (Int.castRingHom R).mapMatrix (binomMatrix n d) = binomMatrixR R n d := by ext i j; simp

/-- The determinant $D_n(d) = \det M_n(d)$ of the integer shifted Pascal matrix. -/
def binomDet (n d : ℕ) : ℤ := (binomMatrix n d).det

theorem binomDet_def (n d : ℕ) : binomDet n d = (binomMatrix n d).det := by rfl

/-- Over any commutative ring `R`, `binomMatrixR R n d` has determinant `1` for all `n, d : ℕ`. -/
@[simp]
theorem det_binomMatrixR (R : Type*) [CommRing R] (n d : ℕ) :
    (binomMatrixR R n d).det = 1 := by
  let L : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i k ↦ if k.1 ≤ i.1 then ((d + i.1).choose (i.1 - k.1) : R) else 0
  let U : Matrix (Fin n) (Fin n) R := Matrix.of fun k j ↦ (j.1.choose k.1 : R)
  have hLU : binomMatrixR R n d = L * U := by
    ext i j
    rw [binomMatrixR_apply, Matrix.mul_apply]
    have hentry : ∀ x : Fin n, L i x * U x j =
        (if x.1 ≤ i.1 then ((d + i.1).choose (i.1 - x.1) : R) else 0) * (j.1.choose x.1 : R) :=
      fun _ ↦ rfl
    simp_rw [hentry]
    rw [sum_fin_eq_sum_range n
      (fun k ↦ (if k ≤ i.1 then ((d + i.1).choose (i.1 - k) : R) else 0) * (j.1.choose k : R))]
    trans ∑ k ∈ Finset.range (i.1 + 1), ((d + i.1).choose (i.1 - k) : R) * (j.1.choose k : R)
    · have hv := Nat.add_choose_eq j.1 (d + i.1) i.1
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
      rw [show d + i.1 + j.1 = j.1 + (d + i.1) by omega, hv, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_mul, mul_comm]
    · symm
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.2))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range_succ_iff] at hk; simp [hk]
      · intro k _ hk; rw [Finset.mem_range_succ_iff] at hk; simp [hk]
  have hL : L.IsLowerTriangular := fun i k hik ↦ by change i < k at hik; simp [L, not_le.mpr hik]
  have hU : U.IsUpperTriangular := fun k j hjk ↦ by
    change j < k at hjk; simp [U, Nat.choose_eq_zero_of_lt hjk]
  rw [hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU]
  rw [Finset.prod_eq_one fun i _ ↦ by simp [L], Finset.prod_eq_one fun j _ ↦ by simp [U], mul_one]

/-- Raw matrix form of $\det_{0 \le i, j < n} \binom{d+i+j}{i} = 1$. -/
theorem det_of_choose_add (R : Type*) [CommRing R] (n d : ℕ) :
    (Matrix.of fun i j : Fin n ↦ ((d + i.1 + j.1).choose i.1 : R)).det = 1 :=
  det_binomMatrixR R n d

/-- The integer shifted Pascal matrix `binomMatrix n d` has determinant `1`. -/
@[simp]
theorem det_binomMatrix (n d : ℕ) : (binomMatrix n d).det = 1 := det_binomMatrixR ℤ n d

/-- For all `n, d : ℕ`, the shifted Pascal determinant `binomDet n d` equals `1`. -/
@[simp]
theorem binomDet_eq_one (n d : ℕ) : binomDet n d = 1 := det_binomMatrix n d

/-! ### Section 2: `(k, l)` minors and extended 1-based definition -/

/-- The `0`-based `(k, l)` minor of `binomMatrixR R (n + 1) d`, deleting row `k` and column `l`. -/
def binomMinorFinR (R : Type*) [CommRing R] {n : ℕ} (d : ℕ) (k l : Fin (n + 1)) : R :=
  ((binomMatrixR R (n + 1) d).submatrix k.succAbove l.succAbove).det

theorem binomMinorFinR_def (R : Type*) [CommRing R] {n : ℕ} (d : ℕ) (k l : Fin (n + 1)) :
    binomMinorFinR R d k l =
      ((binomMatrixR R (n + 1) d).submatrix k.succAbove l.succAbove).det := by rfl

/-- The `0`-based integer `(k, l)` minor of `binomMatrix (n + 1) d`. -/
def binomMinorFin {n : ℕ} (d : ℕ) (k l : Fin (n + 1)) : ℤ :=
  ((binomMatrix (n + 1) d).submatrix k.succAbove l.succAbove).det

theorem binomMinorFin_def {n : ℕ} (d : ℕ) (k l : Fin (n + 1)) :
    binomMinorFin d k l = ((binomMatrix (n + 1) d).submatrix k.succAbove l.succAbove).det := by rfl

/-- Casting `binomMinorFin d k l` into any commutative ring `R` yields `binomMinorFinR R d k l`. -/
@[simp]
theorem cast_binomMinorFin (R : Type*) [CommRing R] {n : ℕ} (d : ℕ) (k l : Fin (n + 1)) :
    (binomMinorFin d k l : R) = binomMinorFinR R d k l := by
  rw [binomMinorFin_def, binomMinorFinR_def, ← map_binomMatrix R (n + 1) d]
  change (Int.castRingHom R) ((binomMatrix (n + 1) d).submatrix k.succAbove l.succAbove).det = _
  rw [RingHom.map_det]; rfl

private lemma val_succAbove_eq {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).1 = if i.1 < p.1 then i.1 else i.1 + 1 := by
  by_cases h : i.castSucc < p
  · have h' : i.1 < p.1 := h; rw [Fin.succAbove_of_castSucc_lt p i h]; simp [h']
  · have h' : ¬ i.1 < p.1 := h; rw [Fin.succAbove_of_le_castSucc p i (Fin.not_lt.mp h)]; simp [h']

/-- Four-branch piecewise determinant formula for the `0`-based `(k, l)` minor over `R`. -/
theorem binomMinorFinR_eq_det_piecewise (R : Type*) [CommRing R] {n : ℕ} (d : ℕ)
    (k l : Fin (n + 1)) :
    binomMinorFinR R d k l =
      (Matrix.of fun i j : Fin n ↦
        if i.1 < k.1 ∧ j.1 < l.1 then ((d + i.1 + j.1).choose i.1 : R)
        else if i.1 < k.1 ∧ l.1 ≤ j.1 then ((d + i.1 + (j.1 + 1)).choose i.1 : R)
        else if k.1 ≤ i.1 ∧ j.1 < l.1 then ((d + (i.1 + 1) + j.1).choose (i.1 + 1) : R)
        else ((d + (i.1 + 1) + (j.1 + 1)).choose (i.1 + 1) : R)).det := by
  rw [binomMinorFinR_def]; congr 1; ext i j
  rw [Matrix.submatrix_apply, binomMatrixR_apply, Matrix.of_apply, val_succAbove_eq k i,
    val_succAbove_eq l j]
  by_cases hik : i.1 < k.1 <;> by_cases hjl : j.1 < l.1
  · simp [hik, hjl]
  · simp [hik, hjl, Nat.not_lt.mp hjl]
  · simp [hik, Nat.not_lt.mp hik, hjl]
  · simp [hik, hjl]

/-- Four-branch piecewise determinant formula for the integer `(k, l)` minor `binomMinorFin`. -/
theorem binomMinorFin_eq_det_piecewise {n : ℕ} (d : ℕ) (k l : Fin (n + 1)) :
    binomMinorFin d k l =
      (Matrix.of fun i j : Fin n ↦
        if i.1 < k.1 ∧ j.1 < l.1 then ((d + i.1 + j.1).choose i.1 : ℤ)
        else if i.1 < k.1 ∧ l.1 ≤ j.1 then ((d + i.1 + (j.1 + 1)).choose i.1 : ℤ)
        else if k.1 ≤ i.1 ∧ j.1 < l.1 then ((d + (i.1 + 1) + j.1).choose (i.1 + 1) : ℤ)
        else ((d + (i.1 + 1) + (j.1 + 1)).choose (i.1 + 1) : ℤ)).det :=
  binomMinorFinR_eq_det_piecewise ℤ d k l

/-- Extended `1`-based $(k, l)$ minor $D_{n-1}^{(k,l)}(d)$ of $M_n(d)$: equal to the $(k, l)$ minor
of $M_n(d)$ when $1 \le k \le n$ and $1 \le l \le n$, and `0` otherwise. -/
def binomMinorExt (n d k : ℕ) (l : ℤ) : ℤ :=
  if h : 1 ≤ k ∧ k ≤ n ∧ 1 ≤ l ∧ l ≤ (n : ℤ) then
    binomMinorFin (n := n - 1) d ⟨k - 1, by omega⟩ ⟨l.toNat - 1, by omega⟩
  else 0

theorem binomMinorExt_def (n d k : ℕ) (l : ℤ) :
    binomMinorExt n d k l =
      if h : 1 ≤ k ∧ k ≤ n ∧ 1 ≤ l ∧ l ≤ (n : ℤ) then
        binomMinorFin (n := n - 1) d ⟨k - 1, by omega⟩ ⟨l.toNat - 1, by omega⟩
      else 0 := by rfl

/-- Agreement between `binomMinorExt (m + 1)` and `binomMinorFin` on `Fin (m + 1)`. -/
@[simp]
theorem binomMinorExt_succ_coe (m d : ℕ) (k l : Fin (m + 1)) :
    binomMinorExt (m + 1) d (k.1 + 1) (l.1 + 1 : ℤ) = binomMinorFin d k l := by
  rw [binomMinorExt_def]; split_ifs <;> [congr 1; omega]

/-- Four-branch `1`-based piecewise determinant representation of `binomMinorExt`. -/
theorem binomMinorExt_eq_ite_det_piecewise (n d k : ℕ) (l : ℤ) :
    binomMinorExt n d k l =
      if 1 ≤ k ∧ k ≤ n ∧ 1 ≤ l ∧ l ≤ (n : ℤ) then
        (Matrix.of fun i j : Fin (n - 1) ↦
          if i.1 + 1 < k ∧ (j.1 + 1 : ℤ) < l then ((d + i.1 + j.1).choose i.1 : ℤ)
          else if i.1 + 1 < k ∧ l ≤ (j.1 + 1 : ℤ) then ((d + i.1 + (j.1 + 1)).choose i.1 : ℤ)
          else if k ≤ i.1 + 1 ∧ (j.1 + 1 : ℤ) < l then ((d + (i.1 + 1) + j.1).choose (i.1 + 1) : ℤ)
          else ((d + (i.1 + 1) + (j.1 + 1)).choose (i.1 + 1) : ℤ)).det
      else 0 := by
  rw [binomMinorExt_def]
  split_ifs with h
  · rw [binomMinorFin_eq_det_piecewise]; congr 1; ext i j
    have hik : (i.1 < k - 1) ↔ (i.1 + 1 < k) := by omega
    have hki : (k - 1 ≤ i.1) ↔ (k ≤ i.1 + 1) := by omega
    have hjl : (j.1 < l.toNat - 1) ↔ ((j.1 + 1 : ℤ) < l) := by omega
    have hlj : (l.toNat - 1 ≤ j.1) ↔ (l ≤ (j.1 + 1 : ℤ)) := by omega
    simp only [Matrix.of_apply, hik, hki, hjl, hlj]
  · rfl

/-- At matrix size `n = 1`, the `(1, 1)` minor is the empty $0 \times 0$ determinant, equal to
`1`. -/
@[simp]
theorem binomMinorExt_one_one (d : ℕ) : binomMinorExt 1 d 1 1 = 1 := by
  have h := binomMinorExt_succ_coe 0 d 0 0
  simp only [Fin.val_zero, zero_add, Nat.cast_zero] at h
  rw [h, binomMinorFin_def]; simp

/-- Out-of-bounds vanishing of `binomMinorExt` when $k \notin [1, n]$ or $l \notin [1, n]$. -/
theorem binomMinorExt_eq_zero_of_out_of_bounds {n d k : ℕ} {l : ℤ}
    (h : k < 1 ∨ n < k ∨ l < 1 ∨ (n : ℤ) < l) :
    binomMinorExt n d k l = 0 := by
  rw [binomMinorExt_def]; split_ifs <;> [omega; rfl]

private lemma sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ l ∈ Finset.Icc 1 (m + 1), f l = ∑ l₀ ∈ Finset.range (m + 1), f (l₀ + 1) :=
  Finset.sum_bij (fun l _ ↦ l - 1)
    (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega)
    (fun l₁ hl₁ l₂ hl₂ _ ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
    (fun l₀ hl₀ ↦ ⟨l₀ + 1, Finset.mem_Icc.mpr ⟨by omega, by
      rw [Finset.mem_range] at hl₀; omega⟩, by omega⟩)
    (fun l hl ↦ by rw [Finset.mem_Icc] at hl; congr 1; omega)

private lemma sum_Icc_one_eq_fin {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ l ∈ Finset.Icc 1 (m + 1), f l = ∑ l₀ : Fin (m + 1), f (l₀.1 + 1) := by
  rw [sum_Icc_one_succ, ← sum_fin_eq_sum_range (m + 1) (fun l₀ ↦ f (l₀ + 1))]

private lemma prod_erase_Icc_shift {M : Type*} [CommMonoid M] (m s p : ℕ) (f : ℕ → M) :
    (∏ q ∈ (Finset.Icc 1 m).erase p, f (q + s)) =
      ∏ q' ∈ (Finset.Icc (1 + s) (m + s)).erase (p + s), f q' :=
  Finset.prod_bij (fun q _ ↦ q + s)
    (fun q hq ↦ by simp only [Finset.mem_erase, Finset.mem_Icc] at hq ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun q' hq' ↦ ⟨q' - s, by simp only [Finset.mem_erase, Finset.mem_Icc] at hq' ⊢; omega,
      by simp only [Finset.mem_erase, Finset.mem_Icc] at hq'; omega⟩)
    (fun _ _ ↦ rfl)

/-! ### Section 3: Comatrix inverse characterization and uniqueness -/

/-- Cofactor orthogonality for the `0`-based minors of `binomMatrixR R (m + 1) d`, expressing
$(M_{m+1}(d) \cdot \mathrm{adj}(M_{m+1}(d)))^{\mathsf{T}} = I_{m+1}$. -/
theorem sum_sign_binomMinorFinR_mul_choose (R : Type*) [CommRing R] {m : ℕ} (d : ℕ)
    (k j : Fin (m + 1)) :
    ∑ l : Fin (m + 1),
      (-1 : R) ^ (k.1 + l.1) * binomMinorFinR R d k l * ((d + l.1 + j.1).choose j.1 : R) =
      if k = j then 1 else 0 := by
  let A := binomMatrixR R (m + 1) d
  have hmul := congr_fun (congr_fun (Matrix.mul_adjugate A) j) k
  rw [show A.det = 1 from det_binomMatrixR R (m + 1) d, one_smul, Matrix.one_apply,
    Matrix.mul_apply] at hmul
  have hkj : (if k = j then (1 : R) else 0) = if j = k then 1 else 0 := by
    by_cases h : k = j <;> simp [h, eq_comm]
  rw [hkj, ← hmul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix A l k, ← binomMinorFinR_def]
  have hA : A j l = ((d + l.1 + j.1).choose j.1 : R) := by simp [A, Nat.add_right_comm]
  rw [hA]; ring

/-- `1`-based comatrix inverse relation $\sum_{l=1}^n (-1)^{k+l} D_{n-1}^{(k,l)}(d)
\binom{d+l-1+j-1}{j-1} = \delta_{k,j}$ over any commutative ring `R`. -/
theorem sum_sign_cast_binomMinorExt_mul_choose (R : Type*) [CommRing R] {n : ℕ} (d : ℕ) {k j : ℕ}
    (hk : k ∈ Finset.Icc 1 n) (hj : j ∈ Finset.Icc 1 n) :
    ∑ l ∈ Finset.Icc 1 n,
      (-1 : R) ^ (k + l) * (binomMinorExt n d k (l : ℤ) : R) *
        ((d + (l - 1) + (j - 1)).choose (j - 1) : R) =
      if k = j then 1 else 0 := by
  rw [Finset.mem_Icc] at hk hj
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let k₀ : Fin (m + 1) := ⟨k - 1, by omega⟩
  let j₀ : Fin (m + 1) := ⟨j - 1, by omega⟩
  have hk' : k = k₀.1 + 1 := by simp [k₀]; omega
  rw [sum_Icc_one_eq_fin]
  trans ∑ l₀ : Fin (m + 1),
      (-1 : R) ^ (k₀.1 + l₀.1) * binomMinorFinR R d k₀ l₀ * ((d + l₀.1 + j₀.1).choose j₀.1 : R)
  · refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
    have hsign : (-1 : R) ^ (k + (l₀.1 + 1)) = (-1 : R) ^ (k₀.1 + l₀.1) := by
      rw [hk', show k₀.1 + 1 + (l₀.1 + 1) = (k₀.1 + l₀.1) + 2 by omega, pow_add]; simp
    have hminor : (binomMinorExt (m + 1) d k ((l₀.1 + 1 : ℕ) : ℤ) : R) =
        binomMinorFinR R d k₀ l₀ := by
      rw [hk', Nat.cast_add, Nat.cast_one, binomMinorExt_succ_coe, cast_binomMinorFin]
    rw [hsign, hminor]; rfl
  · rw [sum_sign_binomMinorFinR_mul_choose R d k₀ j₀]
    have hkj : (k₀ = j₀) ↔ (k = j) := by simp only [Fin.ext_iff, k₀, j₀]; omega
    simp [hkj]

/-- Integer comatrix inverse identity $\sum_{l=1}^n (-1)^{k+l} D_{n-1}^{(k,l)}(d)
\binom{d+l-1+j-1}{j-1} = \delta_{k,j}$ for $k, j \in [1, n]$. -/
theorem sum_sign_binomMinorExt_mul_choose {n : ℕ} (d : ℕ) {k j : ℕ}
    (hk : k ∈ Finset.Icc 1 n) (hj : j ∈ Finset.Icc 1 n) :
    ∑ l ∈ Finset.Icc 1 n,
      (-1 : ℤ) ^ (k + l) * binomMinorExt n d k (l : ℤ) *
        ((d + (l - 1) + (j - 1)).choose (j - 1) : ℤ) =
      if k = j then 1 else 0 := by
  simpa using sum_sign_cast_binomMinorExt_mul_choose ℤ d hk hj

/-- Uniqueness of the $(k, l)$ minors over any commutative ring `R`: any array `F` satisfying
$\sum_{l=1}^n (-1)^{k+l} F(k, l) \binom{d+l-1+j-1}{j-1} = \delta_{k,j}$ for all $k, j \in [1, n]$
coincides with `binomMinorExt n d k l` on $[1, n] \times [1, n]$. -/
theorem eq_cast_binomMinorExt_of_sum_mul_choose {R : Type*} [CommRing R] {n : ℕ} (d : ℕ)
    (F : ℕ → ℕ → R)
    (hF : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n,
      ∑ l ∈ Finset.Icc 1 n,
        (-1 : R) ^ (k + l) * F k l * ((d + (l - 1) + (j - 1)).choose (j - 1) : R) =
        if k = j then 1 else 0)
    {k l : ℕ} (hk : k ∈ Finset.Icc 1 n) (hl : l ∈ Finset.Icc 1 n) :
    F k l = (binomMinorExt n d k (l : ℤ) : R) := by
  rw [Finset.mem_Icc] at hk hl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let A := binomMatrixR R (m + 1) d
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i q ↦ (-1 : R) ^ ((i.1 + 1) + (q.1 + 1)) * F (i.1 + 1) (q.1 + 1)
  have hBA : B * Aᵀ = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum := hF (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [sum_Icc_one_eq_fin] at hsum
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans (by simpa [Fin.ext_iff] using hsum)
    simp [B, A, Nat.add_comm, Nat.add_left_comm]
  have hAdj : Aᵀ * (Aᵀ).adjugate = 1 := by
    rw [Matrix.mul_adjugate, Matrix.det_transpose, show A.det = 1 from det_binomMatrixR R (m + 1) d,
      one_smul]
  have hBeq : B = (Aᵀ).adjugate := by
    rw [← Matrix.mul_one B, ← hAdj, ← Matrix.mul_assoc, hBA, Matrix.one_mul]
  let k₀ : Fin (m + 1) := ⟨k - 1, by omega⟩
  let l₀ : Fin (m + 1) := ⟨l - 1, by omega⟩
  have hentry := congr_fun (congr_fun hBeq k₀) l₀
  rw [← Matrix.adjugate_transpose, Matrix.transpose_apply,
    Matrix.adjugate_fin_succ_eq_det_submatrix A l₀ k₀, ← binomMinorFinR_def] at hentry
  have hk' : k₀.1 + 1 = k := by simp [k₀]; omega
  have hl' : l₀.1 + 1 = l := by simp [l₀]; omega
  have hBkl : B k₀ l₀ = (-1 : R) ^ (k₀.1 + l₀.1) * F k l := by
    dsimp [B]
    rw [show (k₀.1 + 1) + (l₀.1 + 1) = (k₀.1 + l₀.1) + 2 by omega, pow_add, hk', hl']; simp
  rw [hBkl] at hentry
  have hsq : (-1 : R) ^ (k₀.1 + l₀.1) * (-1 : R) ^ (k₀.1 + l₀.1) = 1 := by rw [← mul_pow]; simp
  have hFkl : F k l = binomMinorFinR R d k₀ l₀ := by
    have hmul := congr_arg ((-1 : R) ^ (k₀.1 + l₀.1) * ·) hentry
    dsimp at hmul
    rwa [← mul_assoc, ← mul_assoc, hsq, one_mul, one_mul] at hmul
  have hlZ : (l₀.1 + 1 : ℤ) = (l : ℤ) := by exact_mod_cast hl'
  rw [hFkl, ← cast_binomMinorFin R d k₀ l₀, ← binomMinorExt_succ_coe m d k₀ l₀, hk', hlZ]

/-- Integer uniqueness characterization of $D_{n-1}^{(k,l)}(d)$ from
$(M_n(d)^{\mathsf{T}})^{-1}$. -/
theorem eq_binomMinorExt_of_sum_mul_choose {n : ℕ} (d : ℕ) (F : ℕ → ℕ → ℤ)
    (hF : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n,
      ∑ l ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ (k + l) * F k l * ((d + (l - 1) + (j - 1)).choose (j - 1) : ℤ) =
        if k = j then 1 else 0)
    {k l : ℕ} (hk : k ∈ Finset.Icc 1 n) (hl : l ∈ Finset.Icc 1 n) :
    F k l = binomMinorExt n d k (l : ℤ) := by
  simpa using eq_cast_binomMinorExt_of_sum_mul_choose d F hF hk hl

/-! ### Private recursive candidate and finite-difference lemmas -/

private lemma sum_choose_succ_linear (m : ℕ) (ε : ℤ) (f : ℕ → ℤ) :
    (∑ l₀ ∈ Finset.range (m + 2), ε ^ l₀ * ((m + 1).choose l₀ : ℤ) * f l₀) =
      ∑ l₀ ∈ Finset.range (m + 1),
        (m.choose l₀ : ℤ) * (ε ^ l₀ * f l₀ + ε ^ (l₀ + 1) * f (l₀ + 1)) := by
  rw [Finset.sum_range_succ' (fun l₀ ↦ ε ^ l₀ * ((m + 1).choose l₀ : ℤ) * f l₀)]
  have hsplit :
      (∑ k ∈ Finset.range (m + 1), ε ^ (k + 1) * ((m + 1).choose (k + 1) : ℤ) * f (k + 1)) =
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) * (ε ^ (k + 1) * f (k + 1))) +
      (∑ k ∈ Finset.range (m + 1), ε ^ (k + 1) * (m.choose (k + 1) : ℤ) * f (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ m k, Nat.cast_add]; ring
  have hshift :
      (∑ k ∈ Finset.range (m + 1), ε ^ (k + 1) * (m.choose (k + 1) : ℤ) * f (k + 1)) +
      ε ^ 0 * ((m + 1).choose 0 : ℤ) * f 0 =
      ∑ l₀ ∈ Finset.range (m + 1), (m.choose l₀ : ℤ) * (ε ^ l₀ * f l₀) := by
    have htop := Finset.sum_range_succ (fun l₀ ↦ ε ^ l₀ * (m.choose l₀ : ℤ) * f l₀) (m + 1)
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, mul_zero, zero_mul,
      add_zero] at htop
    have hbot := Finset.sum_range_succ' (fun l₀ ↦ ε ^ l₀ * (m.choose l₀ : ℤ) * f l₀) (m + 1)
    simp only [Nat.choose_zero_right] at hbot ⊢
    rw [← hbot, htop]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, add_assoc, hshift, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_alt_choose_succ (m : ℕ) (f : ℕ → ℤ) :
    (∑ l₀ ∈ Finset.range (m + 2), (-1 : ℤ) ^ l₀ * ((m + 1).choose l₀ : ℤ) * f l₀) =
      ∑ l₀ ∈ Finset.range (m + 1), (-1 : ℤ) ^ l₀ * (m.choose l₀ : ℤ) * (f l₀ - f (l₀ + 1)) := by
  rw [sum_choose_succ_linear m (-1) f]
  exact Finset.sum_congr rfl fun l₀ _ ↦ by rw [pow_succ]; ring

private def eraseProd (m d l₀ : ℕ) : ℤ :=
  ∏ q ∈ (Finset.Icc 1 (m + 1)).erase (l₀ + 1), ((d + q : ℕ) : ℤ)

private lemma eraseProd_succ_left {m l₀ : ℕ} (d : ℕ) (hl₀ : l₀ ≤ m) :
    eraseProd (m + 1) d l₀ = ((d + m + 2 : ℕ) : ℤ) * eraseProd m d l₀ := by
  unfold eraseProd
  have hmem : m + 2 ∈ (Finset.Icc 1 (m + 2)).erase (l₀ + 1) := by
    rw [Finset.mem_erase, Finset.mem_Icc]; omega
  have herase : ((Finset.Icc 1 (m + 2)).erase (l₀ + 1)).erase (m + 2) =
      (Finset.Icc 1 (m + 1)).erase (l₀ + 1) := by
    ext q; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [← Finset.mul_prod_erase _ _ hmem, herase]; congr 2

private lemma eraseProd_succ_right (m d l₀ : ℕ) :
    eraseProd (m + 1) d (l₀ + 1) = ((d + 1 : ℕ) : ℤ) * eraseProd m (d + 1) l₀ := by
  unfold eraseProd
  have hmem : 1 ∈ (Finset.Icc 1 (m + 2)).erase (l₀ + 2) := by
    rw [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [← Finset.mul_prod_erase _ _ hmem]; congr 1
  have hsh := prod_erase_Icc_shift (m + 1) 1 (l₀ + 1) (fun q ↦ ((d + q : ℕ) : ℤ))
  have hset : ((Finset.Icc 1 (m + 2)).erase (l₀ + 2)).erase 1 =
      (Finset.Icc (1 + 1) (m + 1 + 1)).erase (l₀ + 1 + 1) := by
    ext q; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [hset, ← hsh]
  exact Finset.prod_congr rfl fun _ _ ↦ by congr 1; omega

private lemma alt_sum_choose_mul_eraseProd (m : ℕ) :
    ∀ d : ℕ, (∑ l₀ ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ l₀ * (m.choose l₀ : ℤ) * eraseProd m d l₀) = (m.factorial : ℤ) := by
  induction m with
  | zero => intro d; simp [eraseProd]
  | succ m ih =>
    intro d; rw [sum_alt_choose_succ m (eraseProd (m + 1) d)]
    trans (∑ l₀ ∈ Finset.range (m + 1),
        ((d + m + 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ l₀ * (m.choose l₀ : ℤ) * eraseProd m d l₀)) -
      ∑ l₀ ∈ Finset.range (m + 1),
        ((d + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ l₀ * (m.choose l₀ : ℤ) * eraseProd m (d + 1) l₀)
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_
      rw [Finset.mem_range_succ_iff] at hl₀
      rw [eraseProd_succ_left d hl₀, eraseProd_succ_right m d l₀]; ring
    · rw [← Finset.mul_sum, ← Finset.mul_sum, ih d, ih (d + 1), Nat.factorial_succ]
      push_cast; ring

private lemma alt_sum_choose_mul_choose_eq_zero :
    ∀ {m r : ℕ}, r < m → ∀ a : ℕ,
      (∑ l₀ ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ l₀ * (m.choose l₀ : ℤ) * ((a + l₀).choose r : ℤ)) = 0
  | 0, _, hrm, _ => absurd hrm (Nat.not_lt_zero _)
  | m + 1, r, hrm, a => by
    rw [sum_alt_choose_succ m (fun l₀ ↦ ((a + l₀).choose r : ℤ))]
    rcases r with _ | r'
    · simp
    · trans -(∑ l₀ ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ l₀ * (m.choose l₀ : ℤ) * ((a + l₀).choose r' : ℤ))
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
        rw [show a + (l₀ + 1) = (a + l₀) + 1 by omega, Nat.choose_succ_succ (a + l₀) r',
          Nat.cast_add]; ring
      · rw [alt_sum_choose_mul_choose_eq_zero (Nat.lt_of_succ_lt_succ hrm) a, neg_zero]

private def candMinor : ℕ → ℕ → ℕ → ℤ → ℚ
  | _, _, 0, _ => 0
  | n, d, 1, l =>
    if 1 ≤ n ∧ 1 ≤ l ∧ l ≤ (n : ℤ) then
      (∏ q ∈ (Finset.Icc 1 n).erase l.toNat, ((d + q : ℕ) : ℚ)) /
        (((l.toNat - 1).factorial * (n - l.toNat).factorial : ℕ) : ℚ)
    else 0
  | n, d, k + 2, l =>
    if 1 < n then
      candMinor (n - 1) (d + 1) (k + 1) (l - 1) + candMinor (n - 1) (d + 1) (k + 1) l
    else 0

private lemma candMinor_eq_zero_of_out {k : ℕ} :
    ∀ {n d : ℕ} {l : ℤ}, (k < 1 ∨ n < k ∨ l < 1 ∨ (n : ℤ) < l) → candMinor n d k l = 0 := by
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
    rcases k with _ | k'
    · intro n d l h; simp only [candMinor]; split_ifs <;> [omega; rfl]
    · intro n d l h; simp only [candMinor]; split_ifs with hn
      · have h1 : k' + 1 < 1 ∨ n - 1 < k' + 1 ∨ l - 1 < 1 ∨ ((n - 1 : ℕ) : ℤ) < l - 1 := by omega
        have h2 : k' + 1 < 1 ∨ n - 1 < k' + 1 ∨ l < 1 ∨ ((n - 1 : ℕ) : ℤ) < l := by omega
        rw [ih h1, ih h2, add_zero]
      · rfl

private lemma sum_sign_candMinor_one_mul_choose {n : ℕ} (d : ℕ) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 n) :
    ∑ l ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ (1 + l) * candMinor n d 1 (l : ℤ) *
        ((d + (l - 1) + (j - 1)).choose (j - 1) : ℚ) =
      if 1 = j then 1 else 0 := by
  rw [Finset.mem_Icc] at hj
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_ne : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [sum_Icc_one_succ]
  trans ∑ l₀ ∈ Finset.range (m + 1),
      (-1 : ℚ) ^ l₀ * ((m.choose l₀ : ℚ) / (m.factorial : ℚ)) *
        (eraseProd m d l₀ : ℚ) * ((d + l₀ + (j - 1)).choose (j - 1) : ℚ)
  · refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_
    rw [Finset.mem_range_succ_iff] at hl₀
    have hsign : (-1 : ℚ) ^ (1 + (l₀ + 1)) = (-1 : ℚ) ^ l₀ := by
      rw [show 1 + (l₀ + 1) = l₀ + 2 by omega, pow_add]; simp
    have hcand : candMinor (m + 1) d 1 ((l₀ + 1 : ℕ) : ℤ) =
        ((m.choose l₀ : ℚ) / (m.factorial : ℚ)) * (eraseProd m d l₀ : ℚ) := by
      simp only [candMinor]; split_ifs with hcond
      · rw [Int.toNat_natCast, show l₀ + 1 - 1 = l₀ by omega,
          show m + 1 - (l₀ + 1) = m - l₀ by omega]
        have hfac := Nat.choose_mul_factorial_mul_factorial hl₀
        have hfac_ne : ((l₀.factorial * (m - l₀).factorial : ℕ) : ℚ) ≠ 0 := by
          exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero l₀)
            (Nat.factorial_ne_zero (m - l₀))
        have hprod : (∏ q ∈ (Finset.Icc 1 (m + 1)).erase (l₀ + 1), ((d + q : ℕ) : ℚ)) =
            (eraseProd m d l₀ : ℚ) := by simp [eraseProd]
        have hfacQ : (m.choose l₀ : ℚ) * ((l₀.factorial * (m - l₀).factorial : ℕ) : ℚ) =
            (m.factorial : ℚ) := by exact_mod_cast (by simpa [mul_assoc] using hfac)
        rw [hprod, div_mul_eq_mul_div, div_eq_div_iff hfac_ne hm_ne]
        linarith [congr_arg (· * (eraseProd m d l₀ : ℚ)) hfacQ]
      · omega
    rw [hsign, hcand, Nat.add_sub_cancel]; ring
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [Nat.sub_self, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, ite_true]
      apply mul_right_cancel₀ hm_ne
      rw [one_mul, Finset.sum_mul]
      trans ((∑ l₀ ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ l₀ * (m.choose l₀ : ℤ) * eraseProd m d l₀ : ℤ) : ℚ)
      · rw [Int.cast_sum]
        exact Finset.sum_congr rfl fun l₀ _ ↦ by push_cast; field_simp [hm_ne]
      · rw [alt_sum_choose_mul_eraseProd m d, Int.cast_natCast]
    · have h1j : ¬ 1 = j := fun h ↦ hj1 h.symm
      simp only [h1j, ite_false]
      obtain ⟨r, hr⟩ : ∃ r, j - 1 = r + 1 := ⟨j - 2, by omega⟩
      have hrm : r < m := by omega
      rw [hr]
      set P : ℚ := ∏ q ∈ Finset.Icc 1 (m + 1), ((d + q : ℕ) : ℚ)
      trans (P / ((m.factorial : ℚ) * ((r + 1 : ℕ) : ℚ))) *
          ∑ l₀ ∈ Finset.range (m + 1),
            (-1 : ℚ) ^ l₀ * (m.choose l₀ : ℚ) * (((d + r + 1) + l₀).choose r : ℚ)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_
        rw [Finset.mem_range] at hl₀
        have hr_ne : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hmem : l₀ + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hP : ((d + (l₀ + 1) : ℕ) : ℚ) * (eraseProd m d l₀ : ℚ) = P := by
          simpa [P, eraseProd] using
            (Finset.mul_prod_erase (Finset.Icc 1 (m + 1)) (fun q ↦ ((d + q : ℕ) : ℚ)) hmem)
        have habs_nat := Nat.choose_succ_right_eq ((d + l₀ + 1) + r) r
        have habs : ((d + l₀ + (r + 1)).choose (r + 1) : ℚ) =
            (((d + r + 1) + l₀).choose r : ℚ) * ((d + (l₀ + 1) : ℕ) : ℚ) /
              ((r + 1 : ℕ) : ℚ) := by
          rw [eq_div_iff hr_ne, show d + l₀ + (r + 1) = (d + l₀ + 1) + r by omega]
          rw [show (d + l₀ + 1) + r - r = d + (l₀ + 1) by omega] at habs_nat
          rw [show (d + l₀ + 1) + r = (d + r + 1) + l₀ by omega] at habs_nat ⊢
          exact_mod_cast habs_nat
        rw [habs, ← hP]; ring
      · have hz : (∑ l₀ ∈ Finset.range (m + 1),
            (-1 : ℚ) ^ l₀ * (m.choose l₀ : ℚ) * (((d + r + 1) + l₀).choose r : ℚ)) = 0 := by
          exact_mod_cast alt_sum_choose_mul_choose_eq_zero hrm (d + r + 1)
        rw [hz, mul_zero]

private lemma sum_Icc_candMinor_diff (m n' d : ℕ) (w : ℕ → ℚ) :
    (∑ l ∈ Finset.Icc 1 (n' + 2),
      (-1 : ℚ) ^ (m + 2 + l) * candMinor (n' + 2) d (m + 2) (l : ℤ) * w l) =
    ∑ l' ∈ Finset.Icc 1 (n' + 1),
      (-1 : ℚ) ^ (m + 1 + l') * candMinor (n' + 1) (d + 1) (m + 1) (l' : ℤ) *
        (w (l' + 1) - w l') := by
  have hn2 : 1 < n' + 2 := by omega
  have hfirst :
      (∑ l ∈ Finset.Icc 1 (n' + 2),
        (-1 : ℚ) ^ (m + 2 + l) * candMinor (n' + 1) (d + 1) (m + 1) ((l : ℤ) - 1) * w l) =
      ∑ l' ∈ Finset.Icc 1 (n' + 1),
        (-1 : ℚ) ^ (m + 1 + l') * candMinor (n' + 1) (d + 1) (m + 1) (l' : ℤ) * w (l' + 1) := by
    rw [sum_Icc_one_succ (n' + 1), Finset.sum_range_succ', sum_Icc_one_succ n']
    rw [candMinor_eq_zero_of_out (by omega), mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
    have hsign : (-1 : ℚ) ^ (m + 2 + (l₀ + 1 + 1)) = (-1 : ℚ) ^ (m + 1 + (l₀ + 1)) := by
      rw [show m + 2 + (l₀ + 1 + 1) = (m + 1 + (l₀ + 1)) + 2 by omega, pow_add]; simp
    rw [hsign, show ((l₀ + 1 + 1 : ℕ) : ℤ) - 1 = ((l₀ + 1 : ℕ) : ℤ) by omega]
  have hsecond :
      (∑ l ∈ Finset.Icc 1 (n' + 2),
        (-1 : ℚ) ^ (m + 2 + l) * candMinor (n' + 1) (d + 1) (m + 1) (l : ℤ) * w l) =
      -(∑ l' ∈ Finset.Icc 1 (n' + 1),
        (-1 : ℚ) ^ (m + 1 + l') * candMinor (n' + 1) (d + 1) (m + 1) (l' : ℤ) * w l') := by
    rw [sum_Icc_one_succ (n' + 1), Finset.sum_range_succ, sum_Icc_one_succ n']
    rw [candMinor_eq_zero_of_out (by omega), mul_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
    rw [show m + 2 + (l₀ + 1) = (m + 1 + (l₀ + 1)) + 1 by omega, pow_succ]; ring
  trans (∑ l ∈ Finset.Icc 1 (n' + 2),
      (-1 : ℚ) ^ (m + 2 + l) * candMinor (n' + 1) (d + 1) (m + 1) ((l : ℤ) - 1) * w l) +
    (∑ l ∈ Finset.Icc 1 (n' + 2),
      (-1 : ℚ) ^ (m + 2 + l) * candMinor (n' + 1) (d + 1) (m + 1) (l : ℤ) * w l)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hc : candMinor (n' + 2) d (m + 2) (l : ℤ) =
        candMinor (n' + 1) (d + 1) (m + 1) ((l : ℤ) - 1) +
          candMinor (n' + 1) (d + 1) (m + 1) (l : ℤ) := by simp [candMinor, hn2]
    rw [hc]; ring
  · rw [hfirst, hsecond, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_sign_candMinor_mul_choose :
    ∀ k : ℕ, 1 ≤ k → ∀ {n : ℕ} (d : ℕ) {j : ℕ}, j ∈ Finset.Icc 1 n →
      ∑ l ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ (k + l) * candMinor n d k (l : ℤ) *
          ((d + (l - 1) + (j - 1)).choose (j - 1) : ℚ) =
        if k = j then 1 else 0 := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero => intro n d j hj; exact sum_sign_candMinor_one_mul_choose d hj
  | succ m ih =>
    intro n d j hj
    rw [Finset.mem_Icc] at hj
    by_cases hn1 : n = 1
    · subst hn1; obtain rfl : j = 1 := by omega
      simp [candMinor]
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      rw [sum_Icc_candMinor_diff m n' d (fun l ↦ ((d + (l - 1) + (j - 1)).choose (j - 1) : ℚ))]
      by_cases hj1 : j = 1
      · subst hj1; simp
      · have hj' : j - 1 ∈ Finset.Icc 1 (n' + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        trans ∑ l' ∈ Finset.Icc 1 (n' + 1),
            (-1 : ℚ) ^ (m + 1 + l') * candMinor (n' + 1) (d + 1) (m + 1) (l' : ℤ) *
              (((d + 1) + (l' - 1) + ((j - 1) - 1)).choose ((j - 1) - 1) : ℚ)
        · refine Finset.sum_congr rfl fun l' hl' ↦ ?_
          rw [Finset.mem_Icc] at hl'
          set a := (d + 1) + (l' - 1) + ((j - 1) - 1)
          set b := (j - 1) - 1
          have h1 : (d + (l' + 1 - 1) + (j - 1)).choose (j - 1) =
              a.choose b + a.choose (b + 1) := by
            rw [show d + (l' + 1 - 1) + (j - 1) = a + 1 by omega, show j - 1 = b + 1 by omega]
            exact Nat.choose_succ_succ a b
          have h2 : (d + (l' - 1) + (j - 1)).choose (j - 1) = a.choose (b + 1) := by
            rw [show d + (l' - 1) + (j - 1) = a by omega, show j - 1 = b + 1 by omega]
          rw [h1, h2, Nat.cast_add]; ring
        · rw [ih (d + 1) hj']
          have heq : (m + 1 = j - 1) ↔ (m + 2 = j) := by omega
          simp [heq]

private lemma cast_binomMinorExt_eq_candMinor (n d k : ℕ) (l : ℤ) :
    (binomMinorExt n d k l : ℚ) = candMinor n d k l := by
  by_cases h : 1 ≤ k ∧ k ≤ n ∧ 1 ≤ l ∧ l ≤ (n : ℤ)
  · obtain ⟨hk1, hkn, hl1, hln⟩ := h
    let ln := l.toNat
    have hl_eq : (ln : ℤ) = l := Int.toNat_of_nonneg (by omega)
    have huniq := eq_cast_binomMinorExt_of_sum_mul_choose (R := ℚ) (n := n) d
      (fun k' l' ↦ candMinor n d k' (l' : ℤ))
      (fun k' hk' _ hj' ↦ sum_sign_candMinor_mul_choose k' (Finset.mem_Icc.mp hk').1 d hj')
      (k := k) (l := ln)
      (Finset.mem_Icc.mpr ⟨hk1, hkn⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [← hl_eq, huniq]
  · have hout : k < 1 ∨ n < k ∨ l < 1 ∨ (n : ℤ) < l := by omega
    rw [binomMinorExt_eq_zero_of_out_of_bounds hout, candMinor_eq_zero_of_out hout, Int.cast_zero]

/-! ### Section 4: Pascal recurrence and first-row binomial expansion -/

/-- Pascal recurrence for the extended minors: for $n > 1$ and $k > 1$,
$D_{n-1}^{(k,l)}(d) = D_{n-2}^{(k-1,l-1)}(d+1) + D_{n-2}^{(k-1,l)}(d+1)$. -/
theorem binomMinorExt_recurrence {n k : ℕ} (d : ℕ) (l : ℤ) (hn : 1 < n) (hk : 1 < k) :
    binomMinorExt n d k l =
      binomMinorExt (n - 1) (d + 1) (k - 1) (l - 1) +
        binomMinorExt (n - 1) (d + 1) (k - 1) l := by
  apply Int.cast_injective (α := ℚ); push_cast
  rw [cast_binomMinorExt_eq_candMinor, cast_binomMinorExt_eq_candMinor,
    cast_binomMinorExt_eq_candMinor]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp [candMinor, hn]

/-- Expansion of $D_{n-1}^{(k,l)}(d)$ as a binomial linear combination of first-row minors
$D_{n-k}^{(1,l-p)}(d+k-1)$ for $1 \le k \le n$. -/
theorem binomMinorExt_eq_sum_first_row {n k : ℕ} (d : ℕ) (l : ℤ)
    (hk₁ : 1 ≤ k) (hkn : k ≤ n) :
    binomMinorExt n d k l =
      ∑ p ∈ Finset.range k,
        ((k - 1).choose p : ℤ) * binomMinorExt (n + 1 - k) (d + k - 1) 1 (l - p) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk₁
  induction m generalizing n d l with
  | zero => simp
  | succ m ih =>
    rw [binomMinorExt_recurrence d l (by omega) (by omega)]
    change binomMinorExt (n - 1) (d + 1) (m + 1) (l - 1) +
        binomMinorExt (n - 1) (d + 1) (m + 1) l = _
    rw [ih (d + 1) (l - 1) (by omega), ih (d + 1) l (by omega),
      show n - 1 + 1 - (m + 1) = n + 1 - (m + 2) by omega,
      show d + 1 + (m + 1) - 1 = d + (m + 2) - 1 by omega]
    set g : ℕ → ℤ := fun p ↦ binomMinorExt (n + 1 - (m + 2)) (d + (m + 2) - 1) 1 (l - p)
    have hlin := sum_choose_succ_linear m 1 g
    simp only [one_pow, one_mul] at hlin
    rw [show m + 1 + 1 - 1 = m + 1 by omega]
    change (∑ p ∈ Finset.range (m + 1),
        ((m + 1 - 1).choose p : ℤ) *
          binomMinorExt (n + 1 - (m + 2)) (d + (m + 2) - 1) 1 (l - 1 - p)) +
      (∑ p ∈ Finset.range (m + 1), ((m + 1 - 1).choose p : ℤ) * g p) =
      ∑ p ∈ Finset.range (m + 2), ((m + 1).choose p : ℤ) * g p
    rw [hlin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hg : binomMinorExt (n + 1 - (m + 2)) (d + (m + 2) - 1) 1 (l - 1 - p) = g (p + 1) := by
      dsimp [g]; congr 1; ring
    rw [Nat.add_sub_cancel, hg]; ring

/-! ### Section 5: Explicit first-row formula and recursive characterization -/

/-- Explicit rational formula for the first-row minors $D_{n-1}^{(1,l)}(d)$ for $n \ge 1$. -/
theorem binomMinorExt_one {n : ℕ} (d : ℕ) (l : ℤ) (hn : 1 ≤ n) :
    (binomMinorExt n d 1 l : ℚ) =
      if 1 ≤ l ∧ l ≤ (n : ℤ) then
        (∏ q ∈ (Finset.Icc 1 n).erase l.toNat, ((d + q : ℕ) : ℚ)) /
          (((l.toNat - 1).factorial * (n - l.toNat).factorial : ℕ) : ℚ)
      else 0 := by
  rw [cast_binomMinorExt_eq_candMinor]; simp [candMinor, hn]

/-- Cleared integer product formula for the first-row minors $D_{n-1}^{(1,l)}(d)$ when
$l \in [1, n]$. -/
theorem binomMinorExt_one_mul_factorial {n : ℕ} (d : ℕ) {l : ℕ} (hl : l ∈ Finset.Icc 1 n) :
    binomMinorExt n d 1 (l : ℤ) * (((l - 1).factorial * (n - l).factorial : ℕ) : ℤ) =
      ∏ q ∈ (Finset.Icc 1 n).erase l, ((d + q : ℕ) : ℤ) := by
  rw [Finset.mem_Icc] at hl
  apply Int.cast_injective (α := ℚ); push_cast
  rw [binomMinorExt_one d (l : ℤ) (by omega)]
  have hcond : 1 ≤ (l : ℤ) ∧ (l : ℤ) ≤ (n : ℤ) := by omega
  simp only [hcond, and_self, ite_true, Int.toNat_natCast]
  have hne : (((l - 1).factorial * (n - l).factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero (l - 1)) (Nat.factorial_ne_zero (n - l))
  push_cast at hne ⊢
  exact div_mul_cancel₀ _ hne

/-- Base-case evaluation $D_0^{(k,l)}(d) = \mathbf{1}_{k=1 \land l=1}$ at matrix size `n = 1`. -/
theorem binomMinorExt_size_one (d k : ℕ) (l : ℤ) :
    binomMinorExt 1 d k l = if k = 1 ∧ l = 1 then 1 else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp
  · exact binomMinorExt_eq_zero_of_out_of_bounds (by omega)

/-- Complete recursive characterization of the extended minors $D_{n-1}^{(k,l)}(d)$ combining the
first-row product formula, the `n = 1` base case, and the Pascal recurrence for `n > 1, k > 1`. -/
theorem binomMinorExt_characterization (d : ℕ) :
    (∀ {n : ℕ}, 1 ≤ n → ∀ l : ℤ,
      (binomMinorExt n d 1 l : ℚ) =
        if 1 ≤ l ∧ l ≤ (n : ℤ) then
          (∏ q ∈ (Finset.Icc 1 n).erase l.toNat, ((d + q : ℕ) : ℚ)) /
            (((l.toNat - 1).factorial * (n - l.toNat).factorial : ℕ) : ℚ)
        else 0) ∧
    (∀ k : ℕ, ∀ l : ℤ, binomMinorExt 1 d k l = if k = 1 ∧ l = 1 then 1 else 0) ∧
    (∀ {n k : ℕ}, 1 < n → 1 < k → ∀ l : ℤ,
      binomMinorExt n d k l =
        binomMinorExt (n - 1) (d + 1) (k - 1) (l - 1) +
          binomMinorExt (n - 1) (d + 1) (k - 1) l) :=
  ⟨fun hn l ↦ binomMinorExt_one d l hn, binomMinorExt_size_one d,
    fun hn hk l ↦ binomMinorExt_recurrence d l hn hk⟩

/-! ### Section 6: Closed-form explicit rational formula -/

/-- Explicit closed-form rational product-sum formula for all extended minors
$D_{n-1}^{(k,l)}(d)$. -/
theorem binomMinorExt_closed_form (n d k : ℕ) (l : ℤ) :
    (binomMinorExt n d k l : ℚ) =
      if 1 ≤ k ∧ k ≤ n ∧ 1 ≤ l ∧ l ≤ (n : ℤ) then
        ((∏ q ∈ Finset.Icc k n, ((d + q : ℕ) : ℚ)) / ((n - k).factorial : ℚ)) *
          ∑ p ∈ Finset.Icc (max l.toNat k) (min (k + l.toNat - 1) n),
            (((k - 1).choose (p - l.toNat) : ℚ) * ((n - k).choose (p - k) : ℚ)) /
              ((d + p : ℕ) : ℚ)
      else 0 := by
  split_ifs with h
  · obtain ⟨hk1, hkn, hl1, hln⟩ := h
    set l₀ := l.toNat
    have hl_eq : (l₀ : ℤ) = l := Int.toNat_of_nonneg (by omega)
    rw [binomMinorExt_eq_sum_first_row d l hk1 hkn, Int.cast_sum]
    simp only [Int.cast_mul, Int.cast_natCast]
    trans ∑ p ∈ Finset.Icc l₀ (k + l₀ - 1),
        ((k - 1).choose (p - l₀) : ℚ) *
          (binomMinorExt (n + 1 - k) (d + k - 1) 1 ((p : ℤ) - (k : ℤ) + 1) : ℚ)
    · refine Finset.sum_bij (fun r _ ↦ k + l₀ - 1 - r)
        (fun r hr ↦ by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega)
        (fun r₁ hr₁ r₂ hr₂ _ ↦ by rw [Finset.mem_range] at hr₁ hr₂; omega)
        (fun p hp ↦ ⟨k + l₀ - 1 - p, by rw [Finset.mem_Icc] at hp; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Icc] at hp; omega⟩)
        (fun r hr ↦ ?_)
      rw [Finset.mem_range] at hr
      have hsymm : (k - 1).choose r = (k - 1).choose (k + l₀ - 1 - r - l₀) := by
        rw [show k + l₀ - 1 - r - l₀ = (k - 1) - r by omega, Nat.choose_symm (by omega)]
      rw [hsymm, show l - (r : ℤ) = ((k + l₀ - 1 - r : ℕ) : ℤ) - (k : ℤ) + 1 by omega]
    trans ∑ p ∈ Finset.Icc (max l₀ k) (min (k + l₀ - 1) n),
        ((k - 1).choose (p - l₀) : ℚ) *
          (binomMinorExt (n + 1 - k) (d + k - 1) 1 ((p : ℤ) - (k : ℤ) + 1) : ℚ)
    · symm
      refine Finset.sum_subset (fun p hp ↦ by rw [Finset.mem_Icc] at hp ⊢; omega)
        (fun p hp hnot ↦ ?_)
      rw [Finset.mem_Icc] at hp hnot
      have hout : 1 < 1 ∨ n + 1 - k < 1 ∨ (p : ℤ) - (k : ℤ) + 1 < 1 ∨
          ((n + 1 - k : ℕ) : ℤ) < (p : ℤ) - (k : ℤ) + 1 := by
        by_cases hpk : k ≤ p
        · have hpn : ¬ p ≤ n := fun hpn ↦ hnot ⟨max_le hp.1 hpk, le_min hp.2 hpn⟩
          omega
        · omega
      rw [binomMinorExt_eq_zero_of_out_of_bounds hout, Int.cast_zero, mul_zero]
    · set P : ℚ := ∏ q ∈ Finset.Icc k n, ((d + q : ℕ) : ℚ)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_Icc] at hp
      have hpk : k ≤ p := le_trans (le_max_right l₀ k) hp.1
      have hpn : p ≤ n := le_trans hp.2 (min_le_right (k + l₀ - 1) n)
      rw [binomMinorExt_one (d + k - 1) ((p : ℤ) - (k : ℤ) + 1) (by omega)]
      have hp_cond :
          1 ≤ (p : ℤ) - (k : ℤ) + 1 ∧ (p : ℤ) - (k : ℤ) + 1 ≤ ((n + 1 - k : ℕ) : ℤ) := by omega
      simp only [hp_cond, and_self, ite_true]
      rw [show ((p : ℤ) - (k : ℤ) + 1).toNat = p - k + 1 by omega,
        show p - k + 1 - 1 = p - k by omega, show n + 1 - k - (p - k + 1) = n - p by omega]
      have hdp_ne : ((d + p : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (show 0 < d + p by omega)
      have hprod :
          (∏ q ∈ (Finset.Icc 1 (n + 1 - k)).erase (p - k + 1), ((d + k - 1 + q : ℕ) : ℚ)) =
            P / ((d + p : ℕ) : ℚ) := by
        rw [eq_div_iff hdp_ne]
        have hsh := prod_erase_Icc_shift (n + 1 - k) (k - 1) (p - k + 1)
          (fun q ↦ ((d + q : ℕ) : ℚ))
        have hcongr :
            (∏ q ∈ (Finset.Icc 1 (n + 1 - k)).erase (p - k + 1), ((d + k - 1 + q : ℕ) : ℚ)) =
            ∏ q ∈ (Finset.Icc 1 (n + 1 - k)).erase (p - k + 1), ((d + (q + (k - 1)) : ℕ) : ℚ) :=
          Finset.prod_congr rfl fun _ _ ↦ by congr 1; omega
        rw [hcongr, hsh, show 1 + (k - 1) = k by omega, show n + 1 - k + (k - 1) = n by omega,
          show p - k + 1 + (k - 1) = p by omega, mul_comm]
        exact Finset.mul_prod_erase (Finset.Icc k n) (fun q' ↦ ((d + q' : ℕ) : ℚ))
          (Finset.mem_Icc.mpr ⟨hpk, hpn⟩)
      have hfac := Nat.choose_mul_factorial_mul_factorial (show p - k ≤ n - k by omega)
      rw [show n - k - (p - k) = n - p by omega] at hfac
      have hden_ne : (((p - k).factorial * (n - p).factorial : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.mul_ne_zero
          (Nat.factorial_ne_zero (p - k)) (Nat.factorial_ne_zero (n - p))
      have hfac_div : ((n - k).choose (p - k) : ℚ) / ((n - k).factorial : ℚ) =
          1 / (((p - k).factorial * (n - p).factorial : ℕ) : ℚ) := by
        have hnk_ne : ((n - k).factorial : ℚ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (n - k)
        rw [div_eq_div_iff hnk_ne hden_ne, one_mul]
        exact_mod_cast (by simpa [mul_assoc] using hfac)
      rw [hprod]
      have hgoal : P / ((n - k).factorial : ℚ) *
          ((((k - 1).choose (p - l₀) : ℚ) * ((n - k).choose (p - k) : ℚ)) / ((d + p : ℕ) : ℚ)) =
          ((k - 1).choose (p - l₀) : ℚ) * (P / ((d + p : ℕ) : ℚ)) *
            (((n - k).choose (p - k) : ℚ) / ((n - k).factorial : ℚ)) := by ring
      rw [hgoal, hfac_div]; ring
  · rw [binomMinorExt_eq_zero_of_out_of_bounds (by omega), Int.cast_zero]

/-! ### Section 7: First-column evaluations and Appendix C.2 minor determinants -/

private lemma eraseProd_zero_eq (m d : ℕ) :
    eraseProd m d 0 = (((d + m + 1).choose (d + 1) * m.factorial : ℕ) : ℤ) := by
  induction m with
  | zero => simp [eraseProd]
  | succ m ih =>
    rw [eraseProd_succ_left d (Nat.zero_le m), ih]
    norm_cast
    apply Nat.mul_left_cancel (Nat.factorial_pos (d + 1))
    have h1 := Nat.choose_mul_factorial_mul_factorial (show d + 1 ≤ d + m + 1 by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show d + 1 ≤ d + (m + 1) + 1 by omega)
    rw [show d + m + 1 - (d + 1) = m by omega] at h1
    rw [show d + (m + 1) + 1 - (d + 1) = m + 1 by omega] at h2
    calc
      (d + 1).factorial * ((d + m + 2) * ((d + m + 1).choose (d + 1) * m.factorial))
        = (d + m + 2) * ((d + m + 1).choose (d + 1) * (d + 1).factorial * m.factorial) := by ring
      _ = ((d + m + 1) + 1) * (d + m + 1).factorial := by rw [h1]
      _ = (d + (m + 1) + 1).factorial := by
            rw [← Nat.factorial_succ, show (d + m + 1) + 1 = d + (m + 1) + 1 by omega]
      _ = (d + (m + 1) + 1).choose (d + 1) * (d + 1).factorial * (m + 1).factorial := h2.symm
      _ = (d + 1).factorial * ((d + (m + 1) + 1).choose (d + 1) * (m + 1).factorial) := by ring

/-- Unconditional binomial form $D_{n-1}^{(k,1)}(d) = \binom{d+n}{d+k}$ for $n \ge 1$ and $k \ge 1$,
using $\binom{d+n}{d+k} = 0$ for $k > n$. -/
theorem binomMinorExt_col_one_eq_choose {n k : ℕ} (d : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    binomMinorExt n d k 1 = ((d + n).choose (d + k) : ℤ) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction k' generalizing n d with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hfac := binomMinorExt_one_mul_factorial d (n := m + 1) (l := 1)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    change binomMinorExt (m + 1) d 1 1 * ((1 * m.factorial : ℕ) : ℤ) = eraseProd m d 0 at hfac
    rw [one_mul, eraseProd_zero_eq, Nat.cast_mul] at hfac
    have hm_ne : (m.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    exact mul_right_cancel₀ hm_ne (by simpa [Nat.add_assoc] using hfac)
  | succ k' ih =>
    by_cases hn1 : n = 1
    · subst hn1
      rw [binomMinorExt_size_one]
      simp [Nat.choose_eq_zero_of_lt (show d + 1 < d + (k' + 2) by omega)]
    · rw [binomMinorExt_recurrence d 1 (by omega) (by omega),
        binomMinorExt_eq_zero_of_out_of_bounds (by omega), zero_add,
        show k' + 1 + 1 - 1 = k' + 1 by omega, ih (d + 1) (by omega),
        show d + 1 + (n - 1) = d + n by omega,
        show d + 1 + (k' + 1) = d + (k' + 1 + 1) by omega]

/-- Evaluation of the first-column minor $D_{n-1}^{(k,1)}(d) = \mathbf{1}_{k \le n}
\binom{d+n}{d+k}$ for $n \ge 1$ and $k \ge 1$. -/
theorem binomMinorExt_col_one {n k : ℕ} (d : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    binomMinorExt n d k 1 = if k ≤ n then ((d + n).choose (d + k) : ℤ) else 0 := by
  rw [binomMinorExt_col_one_eq_choose d hn hk]
  split_ifs with hkn
  · rfl
  · exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)

/-- Evaluation $D_{n-1}^{(1,1)}(0) = n$ for $n \ge 1$. -/
theorem binomMinorExt_zero_one_one {n : ℕ} (hn : 1 ≤ n) :
    binomMinorExt n 0 1 1 = (n : ℤ) := by
  rw [binomMinorExt_col_one_eq_choose 0 hn le_rfl]; simp

/-- Evaluation $D_{n-1}^{(2,1)}(0) = \binom{n}{2}$ for $n \ge 1$. -/
theorem binomMinorExt_zero_two_one {n : ℕ} (hn : 1 ≤ n) :
    binomMinorExt n 0 2 1 = (n.choose 2 : ℤ) := by
  simpa using binomMinorExt_col_one_eq_choose 0 hn (by decide : 1 ≤ 2)

/-- Rational evaluation $D_{n-1}^{(2,1)}(0) = \frac{n(n-1)}{2}$ for $n \ge 1$. -/
theorem binomMinorExt_zero_two_one_rat {n : ℕ} (hn : 1 ≤ n) :
    (binomMinorExt n 0 2 1 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  rw [binomMinorExt_zero_two_one hn, Int.cast_natCast]
  have h := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right] at h
  have hQ : (n.choose 2 : ℚ) * 2 = (n : ℚ) * ((n - 1 : ℕ) : ℚ) := by exact_mod_cast h
  rw [Nat.cast_sub hn, Nat.cast_one] at hQ
  linarith

/-- Evaluation $D_{n-1}^{(1,1)}(1) = \binom{n+1}{2}$ for $n \ge 1$. -/
theorem binomMinorExt_one_one_one {n : ℕ} (hn : 1 ≤ n) :
    binomMinorExt n 1 1 1 = ((n + 1).choose 2 : ℤ) := by
  simpa [Nat.add_comm] using binomMinorExt_col_one_eq_choose 1 hn le_rfl

/-- Rational evaluation $D_{n-1}^{(1,1)}(1) = \frac{n(n+1)}{2}$ for $n \ge 1$. -/
theorem binomMinorExt_one_one_one_rat {n : ℕ} (hn : 1 ≤ n) :
    (binomMinorExt n 1 1 1 : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  have h2 := binomMinorExt_zero_two_one_rat (show 1 ≤ n + 1 by omega)
  rw [binomMinorExt_zero_two_one (show 1 ≤ n + 1 by omega)] at h2
  rw [binomMinorExt_one_one_one hn]
  simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_comm] using h2

/-- Symmetry of $M_{m+1}(0)$ and its `0`-based minors: $D_m^{(k,l)}(0) = D_m^{(l,k)}(0)$. -/
theorem binomMinorFinR_zero_symm (R : Type*) [CommRing R] {m : ℕ} (k l : Fin (m + 1)) :
    binomMinorFinR R 0 k l = binomMinorFinR R 0 l k := by
  rw [binomMinorFinR_def, binomMinorFinR_def, ← Matrix.det_transpose]; congr 1; ext i j
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, binomMatrixR_apply, zero_add]
  rw [Nat.add_comm (l.succAbove i).1 (k.succAbove j).1, Nat.choose_symm_add]

/-- Evaluation $D_{n-1}^{(1,2)}(0) = \binom{n}{2}$ for $n \ge 1$. -/
theorem binomMinorExt_zero_one_two {n : ℕ} (hn : 1 ≤ n) :
    binomMinorExt n 0 1 2 = (n.choose 2 : ℤ) := by
  by_cases hn1 : n = 1
  · subst hn1; exact binomMinorExt_eq_zero_of_out_of_bounds (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    let k₀ : Fin (m + 2) := ⟨0, by omega⟩
    let l₀ : Fin (m + 2) := ⟨1, by omega⟩
    have hc1 : binomMinorExt (m + 2) 0 1 2 = binomMinorFin 0 k₀ l₀ :=
      binomMinorExt_succ_coe (m + 1) 0 k₀ l₀
    have hc2 : binomMinorExt (m + 2) 0 2 1 = binomMinorFin 0 l₀ k₀ :=
      binomMinorExt_succ_coe (m + 1) 0 l₀ k₀
    have hcast1 := cast_binomMinorFin ℤ 0 k₀ l₀
    have hcast2 := cast_binomMinorFin ℤ 0 l₀ k₀
    simp only [Int.cast_id] at hcast1 hcast2
    rw [hc1, hcast1, binomMinorFinR_zero_symm, ← hcast2, ← hc2,
      binomMinorExt_zero_two_one (by omega)]

/-- Cofactor expansion of a column-updated shifted Pascal matrix `binomMatrixR R (m + 1) d` along
column `l` in terms of `binomMinorExt`. -/
theorem det_updateCol_binomMatrixR (R : Type*) [CommRing R] {m : ℕ} (d : ℕ)
    (l : Fin (m + 1)) (b : Fin (m + 1) → R) :
    ((binomMatrixR R (m + 1) d).updateCol l b).det =
      ∑ k : Fin (m + 1),
        (-1 : R) ^ (k.1 + l.1) *
          (binomMinorExt (m + 1) d (k.1 + 1) (l.1 + 1 : ℤ) : R) * b k := by
  let A := binomMatrixR R (m + 1) d
  change (A.updateCol l b).det = _
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix A l k, ← binomMinorFinR_def,
    ← cast_binomMinorFin R d k l, ← binomMinorExt_succ_coe m d k l]

/-- Determinant $\det_{0 \le i, j < m} \binom{i + j + 3}{i + 1} = \binom{m + 2}{2}$ corresponding to
the `1`-based minor $D_m^{(1,1)}(1) = \det_{1 \le i, j \le m} \binom{i + j + 1}{i}$. -/
theorem det_binomMinor_one_one_one (R : Type*) [CommRing R] (m : ℕ) :
    (Matrix.of fun i j : Fin m ↦ ((i.1 + j.1 + 3).choose (i.1 + 1) : R)).det =
      (((m + 2).choose 2 : ℕ) : R) := by
  have hmat : (Matrix.of fun i j : Fin m ↦ ((i.1 + j.1 + 3).choose (i.1 + 1) : R)) =
      (binomMatrixR R (m + 1) 1).submatrix (0 : Fin (m + 1)).succAbove
        (0 : Fin (m + 1)).succAbove := by
    ext i j; simp [show i.1 + j.1 + 3 = 1 + (i.1 + 1) + (j.1 + 1) by omega]
  rw [hmat, ← binomMinorFinR_def, ← cast_binomMinorFin R 1 0 0, ← binomMinorExt_succ_coe m 1 0 0]
  simpa using congr_arg (Int.cast (R := R)) (binomMinorExt_one_one_one (n := m + 1) (by omega))

/-- Determinant $\det_{0 \le i, j < m} \binom{i + j + 2}{i + 1} = m + 1$ corresponding to the
`1`-based minor $D_m^{(1,1)}(0) = \det_{1 \le i, j \le m} \binom{i + j}{i}$. -/
theorem det_binomMinor_one_one_zero (R : Type*) [CommRing R] (m : ℕ) :
    (Matrix.of fun i j : Fin m ↦ ((i.1 + j.1 + 2).choose (i.1 + 1) : R)).det = (m + 1 : R) := by
  have hmat : (Matrix.of fun i j : Fin m ↦ ((i.1 + j.1 + 2).choose (i.1 + 1) : R)) =
      (binomMatrixR R (m + 1) 0).submatrix (0 : Fin (m + 1)).succAbove
        (0 : Fin (m + 1)).succAbove := by
    ext i j; simp [show i.1 + j.1 + 2 = (i.1 + 1) + (j.1 + 1) by omega]
  rw [hmat, ← binomMinorFinR_def, ← cast_binomMinorFin R 0 0 0, ← binomMinorExt_succ_coe m 0 0 0]
  simpa using congr_arg (Int.cast (R := R)) (binomMinorExt_zero_one_one (n := m + 1) (by omega))

/-- Determinant $\det_{0 \le i, j < m} (\text{if } i = 0 \text{ then } 1 \text{ else }
\binom{i + j + 2}{i + 1}) = \binom{m + 1}{2}$ for $m \ge 1$, corresponding to $D_m^{(2,1)}(0)$. -/
theorem det_binomMinor_two_one_zero (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    (Matrix.of fun i j : Fin m ↦
      if i.1 = 0 then (1 : R) else ((i.1 + j.1 + 2).choose (i.1 + 1) : R)).det =
      (((m + 1).choose 2 : ℕ) : R) := by
  let k₀ : Fin (m + 1) := ⟨1, by omega⟩
  let l₀ : Fin (m + 1) := ⟨0, by omega⟩
  have hmat : (Matrix.of fun i j : Fin m ↦
        if i.1 = 0 then (1 : R) else ((i.1 + j.1 + 2).choose (i.1 + 1) : R)) =
      (binomMatrixR R (m + 1) 0).submatrix k₀.succAbove l₀.succAbove := by
    ext i j
    by_cases hi : i.1 = 0
    · simp [val_succAbove_eq, k₀, l₀, hi]
    · have hi1 : ¬ i.1 < 1 := by omega
      simp [val_succAbove_eq, k₀, l₀, hi, hi1, show i.1 + j.1 + 2 = (i.1 + 1) + (j.1 + 1) by omega]
  rw [hmat, ← binomMinorFinR_def, ← cast_binomMinorFin R 0 k₀ l₀,
    ← binomMinorExt_succ_coe m 0 k₀ l₀]
  simpa [k₀, l₀] using
    congr_arg (Int.cast (R := R)) (binomMinorExt_zero_two_one (n := m + 1) (by omega))

/-- Determinant $\det_{0 \le i, j < m} (\text{if } j = 0 \text{ then } 1 \text{ else }
\binom{i + j + 2}{i + 1}) = \binom{m + 1}{2}$ for $m \ge 1$, corresponding to $D_m^{(1,2)}(0)$. -/
theorem det_binomMinor_one_two_zero (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    (Matrix.of fun i j : Fin m ↦
      if j.1 = 0 then (1 : R) else ((i.1 + j.1 + 2).choose (i.1 + 1) : R)).det =
      (((m + 1).choose 2 : ℕ) : R) := by
  rw [← Matrix.det_transpose, ← det_binomMinor_two_one_zero R hm]
  congr 1; ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  split_ifs with hj
  · rfl
  · rw [show j.1 + i.1 + 2 = (j.1 + 1) + (i.1 + 1) by omega,
      show i.1 + j.1 + 2 = (j.1 + 1) + (i.1 + 1) by omega, Nat.choose_symm_add]

end Papers.arxiv_2509_11797
