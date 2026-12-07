module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alice C. Quillen, Nathan Skerrett,
Damian R. Sowinski, and Abobakar Sediq Miakhel, "Notions of Adiabatic Drift in the Quantized
Harper model", arXiv:2507.11696 (v2), https://arxiv.org/abs/2507.11696.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2507_11696.HarperOp

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Periodic Nearly-Tridiagonal Transfer-Matrix Determinants for the Quantized Harper Operator

This module formalizes Molinari's transfer-matrix determinant identity for periodic nearly
tridiagonal matrices over an arbitrary commutative ring and derives its characteristic
polynomial and determinant specializations for the quantized shifted Harper operator
`ĥ(1, b, ε)` and general diagonal perturbations of `cos(p̂ - b)` from Quillen, Skerrett,
Sowinski, and Miakhel (arXiv:2507.11696v2).

## Main declarations

- `periodicNearlyTridiag`, `periodicNearlyTridiag_apply_of_three_le`,
  `periodicNearlyTridiag_const_eq_periodicTridiag`: general periodic nearly-tridiagonal `N × N`
  matrices over a commutative ring and their specialization to `periodicTridiag`.
- `transferStep`, `transferDescProd`, `det_periodicNearlyTridiag`: `2 × 2` transfer matrices,
  descending ordered products, and Molinari's determinant identity for every nonzero `N`.
- `diagTransferPoly`, `monic_diagTransferPoly`, `natDegree_diagTransferPoly`,
  `charpoly_two_smul_cosShiftedMomentumOp_add_diagonal`,
  `det_sub_two_smul_cosShiftedMomentumOp_add_diagonal`: monic degree-`N` transfer-trace
  polynomial and characteristic-polynomial identity for `2 (cos(p̂ - b) + diag(v))`.
- `harperTracePoly`, `monic_harperTracePoly`, `natDegree_harperTracePoly`,
  `charpoly_two_smul_harperOp`, `det_sub_two_smul_harperOp_eq_harperTracePoly`,
  `det_sub_two_smul_harperOp_trace`: Harper trace polynomial and determinant identity in the
  conventional basis.
- `det_two_smul_harperOp_conventional_trace`, `det_two_smul_harperOp_fourier_trace`,
  `det_two_inv_eps_smul_harperOp_fourier_trace`, `det_sub_harperOp_fourier_trace`: conventional-
  and Fourier-basis transfer-matrix determinant formulas for `ĥ(1, 0, ε)`.

## Source correspondence

- Appendix A.6 (`ap:degen`): `eqn:tridiag_p`, `eqn:detm`, `eqn:hatM`, `eqn:det1`.
- Appendix A.7 (`ap:other`): characteristic-polynomial factorization for general diagonal
  potentials `2 (cos(p̂ - b) + diag(v))`.
- Appendix A.8 (`ap:det`): `eqn:mess`, `eqn:mess2`, `eqn:mess3`.
- Appendix A.9 (`ap:min_spacing`): `eqn:detM1`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2507_11696

/-! ### Periodic Nearly-Tridiagonal Matrices and `2 × 2` Transfer Matrices -/

/-- Periodic nearly-tridiagonal `N × N` matrix over a commutative ring `R` with diagonal `d`,
superdiagonal and bottom-left corner `u`, and subdiagonal and top-right corner `l`. -/
def periodicNearlyTridiag {R : Type*} [CommRing R] (N : ℕ) (d u l : Fin N → R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.diagonal d + Matrix.diagonal l * Matrix.twistedShift N 1 +
    Matrix.diagonal u * (Matrix.twistedShift N 1)ᵀ

/-- Definitional equation for `periodicNearlyTridiag`. -/
theorem periodicNearlyTridiag_def {R : Type*} [CommRing R] (N : ℕ) (d u l : Fin N → R) :
    periodicNearlyTridiag N d u l =
      Matrix.diagonal d + Matrix.diagonal l * Matrix.twistedShift N 1 +
        Matrix.diagonal u * (Matrix.twistedShift N 1)ᵀ := by
  rfl

/-- Entrywise evaluation of `periodicNearlyTridiag`. -/
@[simp, grind =]
theorem periodicNearlyTridiag_apply {R : Type*} [CommRing R] (N : ℕ) (d u l : Fin N → R)
    (i j : Fin N) :
    periodicNearlyTridiag N d u l i j =
      (if i = j then d i else 0) +
        l i * (if (i : ℕ) = (j : ℕ) + 1 then 1
          else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = N then 1 else 0) +
        u i * (if (j : ℕ) = (i : ℕ) + 1 then 1
          else if (j : ℕ) = 0 ∧ (i : ℕ) + 1 = N then 1 else 0) := by
  rw [periodicNearlyTridiag_def]
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.diagonal_mul,
    Matrix.transpose_apply, Matrix.twistedShift_apply]

/-- Entrywise formula for `periodicNearlyTridiag N d u l` when `3 ≤ N`: diagonal entries are
`d i`, subdiagonal `(j + 1, j)` and top-right `(0, N - 1)` entries are `l i`, superdiagonal
`(i, i + 1)` and bottom-left `(N - 1, 0)` entries are `u i`, and all other entries vanish. -/
theorem periodicNearlyTridiag_apply_of_three_le {R : Type*} [CommRing R] {N : ℕ} (hN : 3 ≤ N)
    (d u l : Fin N → R) (i j : Fin N) :
    periodicNearlyTridiag N d u l i j =
      if i = j then d i
      else if (i : ℕ) = (j : ℕ) + 1 ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = N) then l i
      else if (j : ℕ) = (i : ℕ) + 1 ∨ ((j : ℕ) = 0 ∧ (i : ℕ) + 1 = N) then u i
      else 0 := by
  rw [periodicNearlyTridiag_apply]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs with h1 h2 h3 <;>
    simp only [mul_zero, mul_one, add_zero, zero_add] <;>
    first
    | (exfalso; have : (i : ℕ) = (j : ℕ) := Fin.ext_iff.mp h1; omega)
    | (exfalso; omega)

/-- Applying a ring homomorphism entrywise to `periodicNearlyTridiag` maps `d`, `u`, `l`. -/
@[simp]
theorem map_periodicNearlyTridiag {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (N : ℕ)
    (d u l : Fin N → R) :
    (periodicNearlyTridiag N d u l).map f =
      periodicNearlyTridiag N (f ∘ d) (f ∘ u) (f ∘ l) := by
  ext i j
  simp only [Matrix.map_apply, periodicNearlyTridiag_apply, Function.comp_apply, map_add,
    map_mul]
  split_ifs <;> simp

/-- Specialization of `periodicNearlyTridiag` to constant complex off-diagonals `star β` and `β`
recovers `periodicTridiag N α β`. -/
theorem periodicNearlyTridiag_const_eq_periodicTridiag (N : ℕ) (α : Fin N → ℂ) (β : ℂ) :
    periodicNearlyTridiag N α (fun _ ↦ star β) (fun _ ↦ β) = periodicTridiag N α β := by
  ext i j
  rw [periodicNearlyTridiag_apply, periodicTridiag_def]
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, shiftOp_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Single `2 × 2` transfer step matrix with top row `(α, β)` and bottom row `(1, 0)`. -/
def transferStep {R : Type*} [CommRing R] (α β : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => α
    | 0, 1 => β
    | 1, 0 => 1
    | 1, 1 => 0

/-- Definitional equation for `transferStep`. -/
theorem transferStep_def {R : Type*} [CommRing R] (α β : R) :
    transferStep α β =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => α
        | 0, 1 => β
        | 1, 0 => 1
        | 1, 1 => 0 := by
  rfl

/-- Entrywise evaluation of `transferStep`. -/
@[simp, grind =]
theorem transferStep_apply {R : Type*} [CommRing R] (α β : R) (i j : Fin 2) :
    transferStep α β i j =
      match i, j with
      | 0, 0 => α
      | 0, 1 => β
      | 1, 0 => 1
      | 1, 1 => 0 := by
  rfl

/-- The determinant of `transferStep α β` is `-β`. -/
@[simp]
theorem det_transferStep {R : Type*} [CommRing R] (α β : R) :
    (transferStep α β).det = -β := by
  rw [Matrix.det_fin_two]; simp

/-- Entrywise ring homomorphism image of `transferStep`. -/
@[simp]
theorem map_transferStep {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (α β : R) :
    (transferStep α β).map f = transferStep (f α) (f β) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Descending ordered product `F (k - 1) * F (k - 2) * ... * F 0` of `2 × 2` matrices. -/
def transferDescProd {R : Type*} [CommRing R] :
    (ℕ → Matrix (Fin 2) (Fin 2) R) → ℕ → Matrix (Fin 2) (Fin 2) R
  | _, 0 => 1
  | F, k + 1 => F k * transferDescProd F k

/-- Base case `transferDescProd F 0 = 1`. -/
@[simp, grind =]
theorem transferDescProd_zero {R : Type*} [CommRing R] (F : ℕ → Matrix (Fin 2) (Fin 2) R) :
    transferDescProd F 0 = 1 := by
  rfl

/-- Recursive step `transferDescProd F (k + 1) = F k * transferDescProd F k`. -/
@[simp, grind =]
theorem transferDescProd_succ {R : Type*} [CommRing R] (F : ℕ → Matrix (Fin 2) (Fin 2) R)
    (k : ℕ) :
    transferDescProd F (k + 1) = F k * transferDescProd F k := by
  rfl

/-- `transferDescProd F n` depends only on `F k` for `k < n`. -/
theorem transferDescProd_congr {R : Type*} [CommRing R] {F G : ℕ → Matrix (Fin 2) (Fin 2) R}
    {n : ℕ} (h : ∀ k < n, F k = G k) :
    transferDescProd F n = transferDescProd G n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [transferDescProd_succ, transferDescProd_succ, h k (Nat.lt_succ_self k),
      ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]

/-- Entrywise ring homomorphism image of `transferDescProd`. -/
@[simp]
theorem map_transferDescProd {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : ℕ → Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    (transferDescProd F n).map f = transferDescProd (fun k ↦ (F k).map f) n := by
  induction n with
  | zero => simp [Matrix.map_one]
  | succ k ih => rw [transferDescProd_succ, transferDescProd_succ, Matrix.map_mul, ih]

/-- Determinant of `transferDescProd` is the product of the factor determinants. -/
theorem det_transferDescProd {R : Type*} [CommRing R] (F : ℕ → Matrix (Fin 2) (Fin 2) R)
    (n : ℕ) :
    (transferDescProd F n).det = ∏ k ∈ Finset.range n, (F k).det := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [transferDescProd_succ, Matrix.det_mul, ih, Finset.prod_range_succ, mul_comm]

/-! ### Molinari Transfer-Matrix Determinant Identity -/

/-- Entries of a descending product of tridiagonal transfer steps express the determinants of
`tridiagonalMatrix a b c` and its shifted submatrix. -/
private lemma transferDescProd_tridiagonal {R : Type*} [CommRing R] (a b c : ℕ → R) (w : R)
    (n : ℕ) :
    let F : ℕ → Matrix (Fin 2) (Fin 2) R := fun k ↦
      match k with
      | 0 => transferStep (b 0) (-w)
      | k + 1 => transferStep (b (k + 1)) (-a k * c k)
    let K : ℕ → R := fun m ↦ (Matrix.tridiagonalMatrix a b c m).det
    let K' : ℕ → R := fun m ↦
      (Matrix.tridiagonalMatrix (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))
        (fun k ↦ c (k + 1)) m).det
    transferDescProd F (n + 2) 0 0 = K (n + 2) ∧
      transferDescProd F (n + 2) 0 1 = -w * K' (n + 1) ∧
      transferDescProd F (n + 2) 1 0 = K (n + 1) ∧
      transferDescProd F (n + 2) 1 1 = -w * K' n := by
  intro F K K'
  induction n with
  | zero =>
    have hK0 : K 0 = 1 := Matrix.det_tridiagonalMatrix_zero a b c
    have hK1 : K 1 = b 0 := Matrix.det_tridiagonalMatrix_one a b c
    have hK2 : K 2 = b 1 * b 0 - a 0 * c 0 := by
      have h := Matrix.det_tridiagonalMatrix_add_two a b c 0
      simp only [zero_add] at h
      simpa only [K, hK1, hK0, mul_one] using h
    have hK'0 : K' 0 = 1 := Matrix.det_tridiagonalMatrix_zero _ _ _
    have hK'1 : K' 1 = b 1 := Matrix.det_tridiagonalMatrix_one _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [transferDescProd_succ, transferDescProd_zero, F, Matrix.mul_apply, Fin.sum_univ_two,
        hK1, hK2, hK'0, hK'1] <;> ring
  | succ n ih =>
    rcases ih with ⟨h00, h01, h10, h11⟩
    have hKrec : K (n + 3) = b (n + 2) * K (n + 2) - a (n + 1) * c (n + 1) * K (n + 1) :=
      Matrix.det_tridiagonalMatrix_add_two a b c (n + 1)
    have hK'rec : K' (n + 2) = b (n + 2) * K' (n + 1) - a (n + 1) * c (n + 1) * K' n :=
      Matrix.det_tridiagonalMatrix_add_two _ _ _ n
    have hstep : transferDescProd F (n + 3) = F (n + 2) * transferDescProd F (n + 2) :=
      transferDescProd_succ F (n + 2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep, Matrix.mul_apply, Fin.sum_univ_two, h00, h10, hKrec]
      simp only [F, transferStep_apply]; ring
    · rw [hstep, Matrix.mul_apply, Fin.sum_univ_two, h01, h11, hK'rec]
      simp only [F, transferStep_apply]; ring
    · rw [hstep, Matrix.mul_apply, Fin.sum_univ_two, h00, h10]
      simp only [F, transferStep_apply]; ring
    · rw [hstep, Matrix.mul_apply, Fin.sum_univ_two, h01, h11]
      simp only [F, transferStep_apply]; ring

private lemma det_eq_of_row_single {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i k : Fin (n + 1)) (r : R)
    (hrow : ∀ j : Fin (n + 1), A i j = if j = k then r else 0) :
    A.det = (-1 : R) ^ ((i : ℕ) + (k : ℕ)) * r * (A.submatrix i.succAbove k.succAbove).det := by
  rw [Matrix.det_succ_row A i, Finset.sum_eq_single k]
  · simp [hrow k]
  · intro j _ hjk; simp [hrow j, hjk]
  · exact fun h ↦ absurd (Finset.mem_univ k) h

private lemma det_periodicNearlyTridiag_three_add {R : Type*} [CommRing R] (m : ℕ)
    (d u l : Fin (m + 3) → R) :
    (periodicNearlyTridiag (m + 3) d u l).det =
      Matrix.trace (transferDescProd
        (fun k ↦ if hk : k < m + 3 then
          transferStep (d ⟨k, hk⟩) (-u (⟨k, hk⟩ - 1) * l ⟨k, hk⟩)
        else 1) (m + 3)) +
      (-1 : R) ^ (m + 4) * ((∏ j : Fin (m + 3), u j) + (∏ j : Fin (m + 3), l j)) := by
  let a : ℕ → R := fun k ↦ if h : k + 1 < m + 3 then l ⟨k + 1, h⟩ else 0
  let b : ℕ → R := fun k ↦ if h : k < m + 3 then d ⟨k, h⟩ else 0
  let c : ℕ → R := fun k ↦ if h : k < m + 3 then u ⟨k, h⟩ else 0
  let T : Matrix (Fin (m + 3)) (Fin (m + 3)) R := Matrix.tridiagonalMatrix a b c (m + 3)
  let i0 : Fin (m + 3) := 0
  let iL : Fin (m + 3) := Fin.last (m + 2)
  have hi0L : i0 ≠ iL := fun h ↦ by have := congrArg Fin.val h; simp [i0, iL] at this
  let r0 : Fin (m + 3) → R := fun j ↦ if j = iL then l i0 else 0
  let rL : Fin (m + 3) → R := fun j ↦ if j = i0 then u iL else 0
  have hM : periodicNearlyTridiag (m + 3) d u l =
      (T.updateRow i0 (T i0 + r0)).updateRow iL (T iL + rL) := by
    ext i j
    have hrhs : ((T.updateRow i0 (T i0 + r0)).updateRow iL (T iL + rL)) i j =
        T i j + (if i = i0 ∧ j = iL then l i0 else 0) +
          (if i = iL ∧ j = i0 then u iL else 0) := by
      by_cases hiL : i = iL
      · subst hiL; simp [Matrix.updateRow_self, rL, hi0L.symm]
      · rw [Matrix.updateRow_ne hiL]
        by_cases hi0 : i = i0
        · subst hi0; simp [Matrix.updateRow_self, r0, hi0L]
        · simp [hi0, hiL]
    have h0L : ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = m + 3) ↔ (i = i0 ∧ j = iL) := by
      simp only [Fin.ext_iff, i0, iL, Fin.val_zero, Fin.val_last]; omega
    have hL0 : ((j : ℕ) = 0 ∧ (i : ℕ) + 1 = m + 3) ↔ (i = iL ∧ j = i0) := by
      simp only [Fin.ext_iff, i0, iL, Fin.val_zero, Fin.val_last]; omega
    rw [hrhs, periodicNearlyTridiag_apply_of_three_le (by omega : 3 ≤ m + 3)]
    simp only [h0L, hL0, T, Matrix.tridiagonalMatrix_apply, a, b, c]
    have hi := i.isLt
    have hj := j.isLt
    by_cases hij : i = j
    · subst hij
      have hne1 : ¬(i = i0 ∧ i = iL) := fun h ↦ hi0L (h.1.symm.trans h.2)
      have hne2 : ¬(i = iL ∧ i = i0) := fun h ↦ hi0L (h.2.symm.trans h.1)
      simp [hi, hne1, hne2]
    · have hij' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      by_cases hsub : (i : ℕ) = (j : ℕ) + 1
      · have hne1 : ¬(i = i0 ∧ j = iL) := by rintro ⟨rfl, _⟩; simp [i0] at hsub
        have hne2 : ¬(i = iL ∧ j = i0) := by rintro ⟨rfl, rfl⟩; simp [i0, iL] at hsub
        simp only [hij, hne1, hne2, ↓reduceIte, add_zero]
        split_ifs <;> first | omega | (congr 1; apply Fin.ext; dsimp; omega)
      · by_cases hc0L : i = i0 ∧ j = iL
        · rcases hc0L with ⟨rfl, rfl⟩; simp [hij, i0, iL]
        · by_cases hsup : (j : ℕ) = (i : ℕ) + 1
          · have hne2 : ¬(i = iL ∧ j = i0) := by rintro ⟨rfl, rfl⟩; simp [i0, iL] at hsup
            have hsup' : (i : ℕ) + 1 = (j : ℕ) := hsup.symm
            simp only [hij, hij', hsub, hc0L, hsup', hne2, hi, or_false, ↓reduceIte,
              ↓reduceDIte, add_zero]
          · by_cases hcL0 : i = iL ∧ j = i0
            · rcases hcL0 with ⟨rfl, rfl⟩; simp [hij, i0, iL]
            · have hsup' : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hsup h.symm
              simp only [hij, hij', hsub, hc0L, hsup, hsup', hcL0, or_false, ↓reduceIte,
                add_zero]
  have hsplit : (periodicNearlyTridiag (m + 3) d u l).det =
      T.det + (T.updateRow iL rL).det + (T.updateRow i0 r0).det +
        ((T.updateRow i0 r0).updateRow iL rL).det := by
    rw [hM, Matrix.det_updateRow_add, Matrix.updateRow_comm T hi0L _ (T iL),
      Matrix.updateRow_eq_self, Matrix.updateRow_comm T hi0L _ rL, Matrix.det_updateRow_add,
      Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
      Matrix.updateRow_comm T hi0L.symm _ (T i0), Matrix.updateRow_eq_self,
      Matrix.updateRow_comm T hi0L.symm]
    ring
  have hsignL : (-1 : R) ^ ((iL : ℕ) + (i0 : ℕ)) = (-1 : R) ^ (m + 4) := by
    rw [show (iL : ℕ) + (i0 : ℕ) = m + 2 by simp [iL, i0],
      show m + 4 = (m + 2) + 2 by omega, pow_add (-1 : R) (m + 2) 2,
      show (-1 : R) ^ 2 = 1 by ring, mul_one]
  have hD01 : (T.updateRow iL rL).det = (-1 : R) ^ (m + 4) * ∏ j : Fin (m + 3), u j := by
    rw [det_eq_of_row_single (T.updateRow iL rL) iL i0 (u iL) (fun j ↦ by simp [rL])]
    have hlow : ((T.updateRow iL rL).submatrix iL.succAbove i0.succAbove).BlockTriangular
        OrderDual.toDual := by
      intro r s hrs
      have hlt : (r : ℕ) < (s : ℕ) := hrs
      rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne iL r)]
      simp only [T, Matrix.tridiagonalMatrix_apply, iL, i0, Fin.succAbove_last,
        Fin.succAbove_zero, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    have hdiag : ∏ r : Fin (m + 2),
        ((T.updateRow iL rL).submatrix iL.succAbove i0.succAbove) r r =
        ∏ r : Fin (m + 2), u r.castSucc := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne iL r)]
      have hr : (r : ℕ) < m + 3 := by have := r.isLt; omega
      simp only [T, Matrix.tridiagonalMatrix_apply, c, iL, i0, Fin.succAbove_last,
        Fin.succAbove_zero, Fin.val_castSucc, Fin.val_succ, hr, ↓reduceDIte]
      split_ifs <;> first | rfl | omega
    rw [hdiag, hsignL, mul_assoc, mul_comm (u iL), ← Fin.prod_univ_castSucc]
  have hD10 : (T.updateRow i0 r0).det = (-1 : R) ^ (m + 4) * ∏ j : Fin (m + 3), l j := by
    rw [det_eq_of_row_single (T.updateRow i0 r0) i0 iL (l i0) (fun j ↦ by simp [r0])]
    have hupp :
        ((T.updateRow i0 r0).submatrix i0.succAbove iL.succAbove).BlockTriangular id := by
      intro r s hrs
      have hlt : (s : ℕ) < (r : ℕ) := hrs
      rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne i0 r)]
      simp only [T, Matrix.tridiagonalMatrix_apply, iL, i0, Fin.succAbove_last,
        Fin.succAbove_zero, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega
    rw [Matrix.det_of_isUpperTriangular hupp]
    have hdiag : ∏ r : Fin (m + 2),
        ((T.updateRow i0 r0).submatrix i0.succAbove iL.succAbove) r r =
        ∏ r : Fin (m + 2), l r.succ := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne i0 r)]
      have hr : (r : ℕ) + 1 < m + 3 := by have := r.isLt; omega
      simp only [T, Matrix.tridiagonalMatrix_apply, a, iL, i0, Fin.succAbove_last,
        Fin.succAbove_zero, Fin.val_castSucc, Fin.val_succ, hr, ↓reduceDIte]
      split_ifs <;> first | rfl | omega
    rw [hdiag, add_comm (i0 : ℕ) (iL : ℕ), hsignL, mul_assoc, ← Fin.prod_univ_succ]
  have hD11 : ((T.updateRow i0 r0).updateRow iL rL).det =
      -(u iL * l i0) *
        (Matrix.tridiagonalMatrix (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))
          (fun k ↦ c (k + 1)) (m + 1)).det := by
    let B := ((T.updateRow i0 r0).updateRow iL rL).submatrix i0.succAbove iL.succAbove
    rw [det_eq_of_row_single ((T.updateRow i0 r0).updateRow iL rL) i0 iL (l i0) (fun j ↦ by
      simp [Matrix.updateRow_ne hi0L, r0])]
    have hB : B.det =
        (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((0 : Fin (m + 2)) : ℕ)) * u iL *
          (B.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det := by
      refine det_eq_of_row_single B (Fin.last (m + 1)) 0 (u iL) (fun j ↦ ?_)
      have hrowL : i0.succAbove (Fin.last (m + 1)) = iL := by ext; simp [i0, iL]
      simp only [B, Matrix.submatrix_apply, hrowL, Matrix.updateRow_self, rL, iL, i0,
        Fin.succAbove_last]
      by_cases hj : j = 0
      · subst hj; simp
      · have hj' : j.castSucc ≠ (0 : Fin (m + 3)) := fun h ↦
          hj (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hj, hj']
    have hsub : B.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove =
        Matrix.tridiagonalMatrix (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))
          (fun k ↦ c (k + 1)) (m + 1) := by
      ext r s
      have hr0 : i0.succAbove ((Fin.last (m + 1)).succAbove r) ≠ i0 := Fin.succAbove_ne i0 _
      have hrL : i0.succAbove ((Fin.last (m + 1)).succAbove r) ≠ iL := fun h ↦ by
        have hval := congrArg Fin.val h; have hr := r.isLt
        simp [i0, iL, Fin.succAbove_last] at hval; omega
      dsimp only [B]
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.updateRow_ne hrL,
        Matrix.updateRow_ne hr0]
      simp only [T, Matrix.tridiagonalMatrix_apply, i0, iL, Fin.succAbove_last,
        Fin.succAbove_zero, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | rfl | omega
    have hsign : (-1 : R) ^ ((i0 : ℕ) + (iL : ℕ)) *
        (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((0 : Fin (m + 2)) : ℕ)) = -1 := by
      simp only [i0, iL, Fin.val_zero, Fin.val_last, zero_add, add_zero, ← pow_add]
      rw [show m + 2 + (m + 1) = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    change (-1 : R) ^ ((i0 : ℕ) + (iL : ℕ)) * l i0 * B.det = _
    rw [hB, hsub]
    linear_combination (u iL * l i0 *
      (Matrix.tridiagonalMatrix (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))
        (fun k ↦ c (k + 1)) (m + 1)).det) * hsign
  have htr : Matrix.trace (transferDescProd
      (fun k ↦ if hk : k < m + 3 then
        transferStep (d ⟨k, hk⟩) (-u (⟨k, hk⟩ - 1) * l ⟨k, hk⟩)
      else 1) (m + 3)) =
      T.det + -(u iL * l i0) *
        (Matrix.tridiagonalMatrix (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))
          (fun k ↦ c (k + 1)) (m + 1)).det := by
    let F : ℕ → Matrix (Fin 2) (Fin 2) R := fun k ↦
      match k with
      | 0 => transferStep (b 0) (-(u iL * l i0))
      | k + 1 => transferStep (b (k + 1)) (-a k * c k)
    have hcongr : transferDescProd
        (fun k ↦ if hk : k < m + 3 then
          transferStep (d ⟨k, hk⟩) (-u (⟨k, hk⟩ - 1) * l ⟨k, hk⟩)
        else 1) (m + 3) = transferDescProd F (m + 3) := by
      refine transferDescProd_congr fun k hk ↦ ?_
      simp only [hk, ↓reduceDIte]
      cases k with
      | zero =>
        have hsub0 : (⟨0, hk⟩ : Fin (m + 3)) - 1 = iL := by
          rw [sub_eq_iff_eq_add]; apply Fin.ext; simp [iL]
        simp only [F, b, hk, ↓reduceDIte, hsub0]
        change transferStep (d i0) (-u iL * l i0) = transferStep (d i0) (-(u iL * l i0))
        congr 1; ring
      | succ k =>
        have hk' : k < m + 3 := by omega
        have hsub : (⟨k + 1, hk⟩ : Fin (m + 3)) - 1 = ⟨k, hk'⟩ := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero (by intro h; have := congrArg Fin.val h; simp at this)]
          simp
        simp only [F, a, b, c, hk, hk', ↓reduceDIte, hsub]
        congr 1; ring
    rw [hcongr, Matrix.trace, Fin.sum_univ_two]
    rcases transferDescProd_tridiagonal a b c (u iL * l i0) (m + 1) with ⟨h00, _, _, h11⟩
    simp only [Matrix.diag_apply]
    rw [h00, h11]
  rw [hsplit, hD01, hD10, hD11, htr]
  ring

/-- Molinari's transfer-matrix determinant identity for periodic nearly-tridiagonal matrices of
any nonzero dimension `N` over an arbitrary commutative ring `R`. -/
theorem det_periodicNearlyTridiag {R : Type*} [CommRing R] (N : ℕ) [NeZero N]
    (d u l : Fin N → R) :
    (periodicNearlyTridiag N d u l).det =
      Matrix.trace (transferDescProd
        (fun k ↦ if hk : k < N then
          transferStep (d ⟨k, hk⟩) (-u (⟨k, hk⟩ - 1) * l ⟨k, hk⟩)
        else 1) N) +
      (-1 : R) ^ (N + 1) * ((∏ j : Fin N, u j) + (∏ j : Fin N, l j)) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    cases n with
    | zero =>
      rw [Matrix.det_fin_one, periodicNearlyTridiag_apply, transferDescProd_succ,
        transferDescProd_zero, Matrix.mul_one, Matrix.trace, Fin.sum_univ_two]
      simp; ring
    | succ n =>
      cases n with
      | zero =>
        rw [Matrix.det_fin_two, transferDescProd_succ, transferDescProd_succ,
          transferDescProd_zero, Matrix.mul_one, Matrix.trace, Fin.sum_univ_two]
        have hpu : (∏ j : Fin 2, u j) = u 0 * u 1 := Fin.prod_univ_two u
        have hpl : (∏ j : Fin 2, l j) = l 0 * l 1 := Fin.prod_univ_two l
        have h01 : ((0 : Fin 2) - 1) = 1 := Fin.ext (by simp)
        have h11 : ((1 : Fin 2) - 1) = 0 := Fin.ext (by simp)
        simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
          periodicNearlyTridiag_apply, Nat.lt_add_one, ↓reduceDIte, show (0 : ℕ) < 2 by omega]
        rw [hpu, hpl]
        simp only [Fin.zero_eta, Fin.mk_one, h01, h11, transferStep_apply]
        norm_num; ring
      | succ m =>
        exact det_periodicNearlyTridiag_three_add m d u l

private lemma det_periodicNearlyTridiag_const {R : Type*} [CommRing R] (N : ℕ) [NeZero N]
    (d : ℕ → R) (u₀ l₀ : R) :
    (periodicNearlyTridiag N (fun j : Fin N ↦ d j) (fun _ ↦ u₀) (fun _ ↦ l₀)).det =
      Matrix.trace (transferDescProd
        (fun j ↦ if j < N then transferStep (d j) (-u₀ * l₀) else 1) N) +
      (-1 : R) ^ (N + 1) * (u₀ ^ N + l₀ ^ N) := by
  rw [det_periodicNearlyTridiag]
  have hcongr : transferDescProd
      (fun k ↦ if hk : k < N then transferStep (d k) (-u₀ * l₀) else 1) N =
      transferDescProd (fun j ↦ if j < N then transferStep (d j) (-u₀ * l₀) else 1) N :=
    transferDescProd_congr fun k hk ↦ by simp only [hk, ↓reduceDIte, ↓reduceIte]
  rw [hcongr]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Diagonal-Potential and Harper Transfer-Trace Polynomials -/

/-- Monic degree-`N` real polynomial equal to the trace of the descending product of
`2 × 2` transfer steps `transferStep (X - C (2 * v k)) (-1)`. -/
noncomputable def diagTransferPoly (N : ℕ) (v : Fin N → ℝ) : ℝ[X] :=
  Matrix.trace (transferDescProd
    (fun k ↦ if hk : k < N then
      transferStep (Polynomial.X - Polynomial.C (2 * v ⟨k, hk⟩)) (-1)
    else 1) N)

/-- Definitional equation for `diagTransferPoly`. -/
theorem diagTransferPoly_def (N : ℕ) (v : Fin N → ℝ) :
    diagTransferPoly N v =
      Matrix.trace (transferDescProd
        (fun k ↦ if hk : k < N then
          transferStep (Polynomial.X - Polynomial.C (2 * v ⟨k, hk⟩)) (-1)
        else 1) N) := by
  rfl

private lemma transferDescProd_poly_degree (c : ℕ → ℝ) (m : ℕ) :
    let P := transferDescProd (fun j ↦ transferStep (Polynomial.X - Polynomial.C (c j)) (-1))
      (m + 1)
    (P 0 0).Monic ∧ (P 0 0).natDegree = m + 1 ∧
      (P 0 1).degree < ((m + 1 : ℕ) : WithBot ℕ) ∧
      (P 1 0).degree < ((m + 1 : ℕ) : WithBot ℕ) ∧
      (P 1 1).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [transferDescProd_succ, transferDescProd_zero] using Polynomial.monic_X_sub_C (c 0)
    · simp [transferDescProd_succ, transferDescProd_zero]
    · simp only [transferDescProd_succ, transferDescProd_zero, Matrix.mul_one,
        transferStep_apply, Polynomial.degree_neg, Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr Nat.zero_lt_one
    · simp only [transferDescProd_succ, transferDescProd_zero, Matrix.mul_one,
        transferStep_apply, Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr Nat.zero_lt_one
    · simp only [transferDescProd_succ, transferDescProd_zero, Matrix.mul_one,
        transferStep_apply, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe 1
  | succ m ih =>
    rcases ih with ⟨hmon, hnat, h01, h10, h11⟩
    set P := transferDescProd (fun j ↦ transferStep (Polynomial.X - Polynomial.C (c j)) (-1))
      (m + 1)
    set q : ℝ[X] := Polynomial.X - Polynomial.C (c (m + 1))
    have hq_mon : q.Monic := Polynomial.monic_X_sub_C (c (m + 1))
    have hq_deg : q.degree = ((1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hq_mon.ne_zero, Polynomial.natDegree_X_sub_C]
    have hP00_deg : (P 0 0).degree = ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hnat]
    have hqP00_mon : (q * P 0 0).Monic := hq_mon.mul hmon
    have hqP00_nat : (q * P 0 0).natDegree = m + 2 := by
      rw [hq_mon.natDegree_mul hmon, Polynomial.natDegree_X_sub_C, hnat]; omega
    have hqP00_deg : (q * P 0 0).degree = ((m + 2 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hqP00_mon.ne_zero, hqP00_nat]
    have hstep :
        transferDescProd (fun j ↦ transferStep (Polynomial.X - Polynomial.C (c j)) (-1))
          (m + 2) = transferStep q (-1) * P :=
      transferDescProd_succ _ (m + 1)
    have hltStep : ((m + 1 : ℕ) : WithBot ℕ) < ((m + 2 : ℕ) : WithBot ℕ) := by
      exact_mod_cast Nat.lt_succ_self (m + 1)
    have h10_lt : (P 1 0).degree < (q * P 0 0).degree := by
      rw [hqP00_deg]; exact lt_trans h10 hltStep
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep, Matrix.mul_apply, Fin.sum_univ_two]
      simpa only [transferStep_apply, neg_mul, one_mul, ← sub_eq_add_neg] using
        hqP00_mon.sub_of_left h10_lt
    · rw [hstep, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [transferStep_apply, neg_mul, one_mul, ← sub_eq_add_neg]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact hqP00_nat
      · rw [hqP00_nat]
        by_cases h0 : P 1 0 = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · rw [Polynomial.degree_eq_natDegree h0] at h10
          exact lt_trans (WithBot.coe_lt_coe.mp h10) (Nat.lt_succ_self (m + 1))
    · rw [hstep, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [transferStep_apply, neg_mul, one_mul, ← sub_eq_add_neg]
      have hqP01 : (q * P 0 1).degree < ((m + 2 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_mul, hq_deg]
        cases h : (P 0 1).degree with
        | bot => exact WithBot.bot_lt_coe (m + 2)
        | coe d =>
          rw [h] at h01
          have hd : d < m + 1 := WithBot.coe_lt_coe.mp h01
          change WithBot.some (1 + d) < WithBot.some (m + 2)
          exact WithBot.coe_lt_coe.mpr (by omega)
      exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hqP01 (lt_trans h11 hltStep))
    · rw [hstep, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [transferStep_apply, one_mul, zero_mul, add_zero, hP00_deg]; exact hltStep
    · rw [hstep, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [transferStep_apply, one_mul, zero_mul, add_zero]; exact lt_trans h01 hltStep

private lemma diagTransferPoly_eq_trace_ext (N : ℕ) (v : Fin N → ℝ) :
    diagTransferPoly N v =
      Matrix.trace (transferDescProd
        (fun k ↦ transferStep
          (Polynomial.X - Polynomial.C (if hk : k < N then 2 * v ⟨k, hk⟩ else 0)) (-1)) N) := by
  rw [diagTransferPoly_def]
  congr 1
  exact transferDescProd_congr fun k hk ↦ by simp only [hk, ↓reduceDIte]

/-- For nonzero dimension `N`, `diagTransferPoly N v` is a monic real polynomial. -/
theorem monic_diagTransferPoly (N : ℕ) [NeZero N] (v : Fin N → ℝ) :
    (diagTransferPoly N v).Monic := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [diagTransferPoly_eq_trace_ext, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply]
  rcases transferDescProd_poly_degree (fun k ↦ if hk : k < m + 1 then 2 * v ⟨k, hk⟩ else 0) m
    with ⟨hmon, hnat, _, _, h11⟩
  refine hmon.add_of_left ?_
  rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hnat]
  exact h11

/-- The polynomial `diagTransferPoly N v` has natural degree `N`. -/
theorem natDegree_diagTransferPoly (N : ℕ) (v : Fin N → ℝ) :
    (diagTransferPoly N v).natDegree = N := by
  cases N with
  | zero =>
    rw [diagTransferPoly_def, transferDescProd_zero, Matrix.trace, Fin.sum_univ_two]; simp
  | succ m =>
    rw [diagTransferPoly_eq_trace_ext, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply]
    rcases transferDescProd_poly_degree (fun k ↦ if hk : k < m + 1 then 2 * v ⟨k, hk⟩ else 0) m
      with ⟨_, hnat, _, _, h11⟩
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hnat
    · rw [hnat]
      by_cases h0 : transferDescProd (fun j ↦ transferStep
          (Polynomial.X - Polynomial.C (if hk : j < m + 1 then 2 * v ⟨j, hk⟩ else 0)) (-1))
          (m + 1) 1 1 = 0
      · rw [h0, Polynomial.natDegree_zero]; exact Nat.succ_pos m
      · rw [Polynomial.degree_eq_natDegree h0] at h11
        exact WithBot.coe_lt_coe.mp h11

private lemma two_smul_cosShiftedMomentumOp_add_diagonal_eq_periodicNearlyTridiag
    (N : ℕ) (b : ℝ) (v : Fin N → ℝ) :
    2 • (cosShiftedMomentumOp N b + Matrix.diagonal fun j : Fin N ↦ (v j : ℂ)) =
      periodicNearlyTridiag N
        (fun j : Fin N ↦ ((2 * v j : ℝ) : ℂ))
        (fun _ ↦ Complex.exp (-Complex.I * b))
        (fun _ ↦ Complex.exp (Complex.I * b)) := by
  rw [cosShiftedMomentumOp_eq_shiftOp]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, shiftOp_apply, periodicNearlyTridiag_apply, nsmul_eq_mul,
    smul_eq_mul]
  push_cast; split_ifs <;> simp <;> ring

private lemma charmatrix_two_smul_cosShiftedMomentumOp_add_diagonal
    (N : ℕ) (b : ℝ) (v : Fin N → ℝ) :
    Matrix.charmatrix
        (2 • (cosShiftedMomentumOp N b + Matrix.diagonal fun j : Fin N ↦ (v j : ℂ))) =
      periodicNearlyTridiag N
        (fun j : Fin N ↦ Polynomial.X - Polynomial.C ((2 * v j : ℝ) : ℂ))
        (fun _ ↦ Polynomial.C (-Complex.exp (-Complex.I * b)))
        (fun _ ↦ Polynomial.C (-Complex.exp (Complex.I * b))) := by
  rw [two_smul_cosShiftedMomentumOp_add_diagonal_eq_periodicNearlyTridiag]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, periodicNearlyTridiag_apply]
  split_ifs <;> simp <;> ring

private lemma neg_one_pow_succ_mul_exp_sum (N : ℕ) (b : ℝ) :
    (-1 : ℂ) ^ (N + 1) *
        ((-Complex.exp (-Complex.I * b)) ^ N + (-Complex.exp (Complex.I * b)) ^ N) =
      -((2 * Real.cos ((N : ℝ) * b) : ℝ) : ℂ) := by
  rw [neg_pow (Complex.exp (-Complex.I * b)), neg_pow (Complex.exp (Complex.I * b)),
    ← mul_add, ← mul_assoc, ← pow_add, show N + 1 + N = 2 * N + 1 by omega, pow_succ, pow_mul]
  have h1 : ((-1 : ℂ) ^ 2) ^ N * (-1 : ℂ) = -1 := by norm_num
  rw [h1, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have ha1 : (N : ℂ) * (-Complex.I * (b : ℂ)) = -(((N : ℝ) * b : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have ha2 : (N : ℂ) * (Complex.I * (b : ℂ)) = (((N : ℝ) * b : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [ha1, ha2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos]
  push_cast; ring

/-- Characteristic polynomial of `2 (cos(p̂ - b) + diag(v))` factors via `diagTransferPoly N v`
minus `2 cos(N b)`. -/
theorem charpoly_two_smul_cosShiftedMomentumOp_add_diagonal (N : ℕ) [NeZero N] (b : ℝ)
    (v : Fin N → ℝ) :
    (2 • (cosShiftedMomentumOp N b + Matrix.diagonal fun j : Fin N ↦ (v j : ℂ))).charpoly =
      Polynomial.map (algebraMap ℝ ℂ)
        (diagTransferPoly N v - Polynomial.C (2 * Real.cos (N * b))) := by
  rw [Matrix.charpoly, charmatrix_two_smul_cosShiftedMomentumOp_add_diagonal,
    det_periodicNearlyTridiag]
  have hstep : ∀ k < N,
      (if hk : k < N then
        transferStep (Polynomial.X - Polynomial.C ((2 * v ⟨k, hk⟩ : ℝ) : ℂ))
          (-Polynomial.C (-Complex.exp (-Complex.I * b)) *
            Polynomial.C (-Complex.exp (Complex.I * b)))
      else 1) =
      (if hk : k < N then
        transferStep (Polynomial.X - Polynomial.C (2 * v ⟨k, hk⟩)) (-1)
      else 1).map (Polynomial.mapRingHom (algebraMap ℝ ℂ)) := by
    intro k hk
    simp only [hk, ↓reduceDIte]
    rw [map_transferStep]
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_neg, Polynomial.map_one, Complex.coe_algebraMap]
    congr 1
    rw [← map_neg, ← map_mul, neg_neg, mul_neg, ← Complex.exp_add]
    have h0 : -Complex.I * (b : ℂ) + Complex.I * (b : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, map_neg, map_one]
  rw [transferDescProd_congr hstep, ← map_transferDescProd,
    ← AddMonoidHom.map_trace (Polynomial.mapRingHom (algebraMap ℝ ℂ))]
  have hprod :
      (-1 : ℂ[X]) ^ (N + 1) *
        ((∏ _j : Fin N, Polynomial.C (-Complex.exp (-Complex.I * b))) +
          (∏ _j : Fin N, Polynomial.C (-Complex.exp (Complex.I * b)))) =
      -Polynomial.C ((2 * Real.cos ((N : ℝ) * b) : ℝ) : ℂ) := by
    rw [show (-1 : ℂ[X]) = Polynomial.C (-1) by simp]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow, ← map_add,
      ← map_mul]
    rw [neg_one_pow_succ_mul_exp_sum, map_neg]
  rw [hprod, Polynomial.map_sub, Polynomial.map_C, diagTransferPoly_def,
    Polynomial.coe_mapRingHom, Complex.coe_algebraMap, sub_eq_add_neg]

/-- Determinant formula for `x I - 2 (cos(p̂ - b) + diag(v))` via `diagTransferPoly N v`. -/
theorem det_sub_two_smul_cosShiftedMomentumOp_add_diagonal (N : ℕ) [NeZero N] (b : ℝ)
    (v : Fin N → ℝ) (x : ℝ) :
    ((x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
        2 • (cosShiftedMomentumOp N b + Matrix.diagonal fun j : Fin N ↦ (v j : ℂ))).det =
      (((diagTransferPoly N v).eval x - 2 * Real.cos (N * b) : ℝ) : ℂ) := by
  have heval := congrArg (Polynomial.eval (x : ℂ))
    (charpoly_two_smul_cosShiftedMomentumOp_add_diagonal N b v)
  have hscal : Matrix.scalar (Fin N) (x : ℂ) = (x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Matrix.eval_charpoly, hscal, Polynomial.eval_map, ← Complex.coe_algebraMap,
    Polynomial.eval₂_at_apply, Complex.coe_algebraMap, Polynomial.eval_sub,
    Polynomial.eval_C] at heval
  exact heval

/-- Transfer-trace polynomial of the quantized Harper operator `2 ĥ(1, b, ε)`. -/
noncomputable def harperTracePoly (N : ℕ) (ε : ℝ) : ℝ[X] :=
  diagTransferPoly N (fun j : Fin N ↦ ε * Real.cos (2 * Real.pi * (j : ℝ) / N))

/-- Definitional equation for `harperTracePoly`. -/
theorem harperTracePoly_def (N : ℕ) (ε : ℝ) :
    harperTracePoly N ε =
      diagTransferPoly N (fun j : Fin N ↦ ε * Real.cos (2 * Real.pi * (j : ℝ) / N)) := by
  rfl

/-- For nonzero dimension `N`, `harperTracePoly N ε` is a monic real polynomial. -/
theorem monic_harperTracePoly (N : ℕ) [NeZero N] (ε : ℝ) :
    (harperTracePoly N ε).Monic :=
  monic_diagTransferPoly N _

/-- The polynomial `harperTracePoly N ε` has natural degree `N`. -/
theorem natDegree_harperTracePoly (N : ℕ) (ε : ℝ) :
    (harperTracePoly N ε).natDegree = N :=
  natDegree_diagTransferPoly N _

private lemma harperOp_one_eq_cosShiftedMomentumOp_add_diagonal (N : ℕ) (b ε : ℝ) :
    harperOp N 1 b ε =
      cosShiftedMomentumOp N b +
        Matrix.diagonal fun j : Fin N ↦
          ((ε * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) := by
  rw [harperOp_def, cosAngleOp_eq_diagonal]
  simp only [Complex.ofReal_one, one_smul]
  congr 1; ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Characteristic polynomial of `2 ĥ(1, b, ε)` equals `harperTracePoly N ε - 2 cos(N b)`. -/
theorem charpoly_two_smul_harperOp (N : ℕ) [NeZero N] (b ε : ℝ) :
    (2 • harperOp N 1 b ε).charpoly =
      Polynomial.map (algebraMap ℝ ℂ)
        (harperTracePoly N ε - Polynomial.C (2 * Real.cos (N * b))) := by
  rw [harperOp_one_eq_cosShiftedMomentumOp_add_diagonal, harperTracePoly_def]
  exact charpoly_two_smul_cosShiftedMomentumOp_add_diagonal N b _

/-- Determinant formula for `x I - 2 ĥ(1, b, ε)` via `harperTracePoly N ε`. -/
theorem det_sub_two_smul_harperOp_eq_harperTracePoly (N : ℕ) [NeZero N] (b ε x : ℝ) :
    ((x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - 2 • harperOp N 1 b ε).det =
      (((harperTracePoly N ε).eval x - 2 * Real.cos (N * b) : ℝ) : ℂ) := by
  rw [harperOp_one_eq_cosShiftedMomentumOp_add_diagonal, harperTracePoly_def]
  exact det_sub_two_smul_cosShiftedMomentumOp_add_diagonal N b _ x

/-- Explicit transfer-matrix trace representation of `det (x I - 2 ĥ(1, b, ε))`. -/
theorem det_sub_two_smul_harperOp_trace (N : ℕ) [NeZero N] (b ε x : ℝ) :
    ((x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - 2 • harperOp N 1 b ε).det =
      Matrix.trace (transferDescProd
        (fun j ↦ if j < N then
          transferStep ((x - 2 * ε * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) (-1)
        else 1) N) - ((2 * Real.cos (N * b) : ℝ) : ℂ) := by
  rw [det_sub_two_smul_harperOp_eq_harperTracePoly, harperTracePoly_def, diagTransferPoly_def,
    Complex.ofReal_sub]
  congr 1
  let φ : ℝ[X] →+* ℂ := Complex.ofRealHom.comp (Polynomial.evalRingHom x)
  change φ (Matrix.trace _) = _
  rw [AddMonoidHom.map_trace φ, map_transferDescProd]
  congr 1
  refine transferDescProd_congr fun k hk ↦ ?_
  simp only [hk, ↓reduceDIte, ↓reduceIte, map_transferStep, φ, RingHom.comp_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    map_neg, map_one]
  congr 1
  change ((x - 2 * (ε * Real.cos (2 * Real.pi * (k : ℝ) / N)) : ℝ) : ℂ) = _
  congr 1; ring

/-! ### Conventional- and Fourier-Basis Determinant Specializations at `b = 0` -/

private lemma neg_one_pow_succ_eq_pred {R : Type*} [CommRing R] (N : ℕ) [NeZero N] :
    (-1 : R) ^ (N + 1) = (-1 : R) ^ (N - 1) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [show N + 1 = (N - 1) + 2 by omega, pow_add]; norm_num

private lemma det_unitary_conj_qft (N : ℕ) [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) :
    ((qftMatrix N)ᴴ * A * qftMatrix N).det = A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    qftMatrix_conjTranspose_mul_self, Matrix.det_one, one_mul]

/-- Conventional-basis transfer-matrix determinant formula for `2 ĥ(1, 0, ε)`. -/
theorem det_two_smul_harperOp_conventional_trace (N : ℕ) [NeZero N] (ε : ℝ) :
    (2 • harperOp N 1 0 ε).det =
      Matrix.trace (transferDescProd
        (fun j ↦ if j < N then
          transferStep ((2 * ε * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) (-1)
        else 1) N) + (-1 : ℂ) ^ (N - 1) * 2 := by
  have hM : 2 • harperOp N 1 0 ε =
      periodicNearlyTridiag N
        (fun j : Fin N ↦ ((2 * ε * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ))
        (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [harperOp_eq_periodicTridiag, ← periodicNearlyTridiag_const_eq_periodicTridiag]
    ext i j
    simp only [Matrix.smul_apply, periodicNearlyTridiag_apply, nsmul_eq_mul,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    have hstar : star ((1 : ℂ) / 2) = (1 : ℂ) / 2 := by norm_num
    rw [hstar]; push_cast; split_ifs <;> ring
  rw [hM, det_periodicNearlyTridiag_const N
    (fun j ↦ ((2 * ε * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ)) 1 1,
    neg_one_pow_succ_eq_pred]
  simp only [mul_one, one_pow]; ring

/-- Fourier-basis transfer-matrix determinant formula for `2 ĥ(1, 0, ε)`. -/
theorem det_two_smul_harperOp_fourier_trace (N : ℕ) [NeZero N] (ε : ℝ) :
    (2 • harperOp N 1 0 ε).det =
      Matrix.trace (transferDescProd
        (fun j ↦ if j < N then
          transferStep ((2 * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ)
            (-((ε : ℂ) ^ 2))
        else 1) N) + (-1 : ℂ) ^ (N - 1) * 2 * (ε : ℂ) ^ N := by
  rw [← det_unitary_conj_qft N (2 • harperOp N 1 0 ε)]
  have hconj : (qftMatrix N)ᴴ * (2 • harperOp N 1 0 ε) * qftMatrix N =
      periodicNearlyTridiag N
        (fun j : Fin N ↦ ((2 * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ))
        (fun _ ↦ (ε : ℂ)) (fun _ ↦ (ε : ℂ)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix,
      ← periodicNearlyTridiag_const_eq_periodicTridiag]
    ext i j
    simp only [Matrix.smul_apply, periodicNearlyTridiag_apply, nsmul_eq_mul, one_mul, sub_zero,
      RCLike.star_def, Complex.conj_ofReal]
    push_cast; split_ifs <;> ring
  rw [hconj, det_periodicNearlyTridiag_const N
    (fun j ↦ ((2 * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ)) (ε : ℂ) (ε : ℂ),
    neg_one_pow_succ_eq_pred, show -(ε : ℂ) * (ε : ℂ) = -((ε : ℂ) ^ 2) by ring]
  ring

/-- Fourier-basis transfer-matrix determinant formula for `2 ε⁻¹ ĥ(1, 0, ε)` (`ε ≠ 0`). -/
theorem det_two_inv_eps_smul_harperOp_fourier_trace (N : ℕ) [NeZero N] {ε : ℝ} (hε : ε ≠ 0) :
    (((2 * ε⁻¹ : ℝ) : ℂ) • harperOp N 1 0 ε).det =
      Matrix.trace (transferDescProd
        (fun j ↦ if j < N then
          transferStep ((2 * ε⁻¹ * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) (-1)
        else 1) N) + (-1 : ℂ) ^ (N - 1) * 2 := by
  rw [← det_unitary_conj_qft N (((2 * ε⁻¹ : ℝ) : ℂ) • harperOp N 1 0 ε)]
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hconj : (qftMatrix N)ᴴ * (((2 * ε⁻¹ : ℝ) : ℂ) • harperOp N 1 0 ε) * qftMatrix N =
      periodicNearlyTridiag N
        (fun j : Fin N ↦ ((2 * ε⁻¹ * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ))
        (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix,
      ← periodicNearlyTridiag_const_eq_periodicTridiag]
    ext i j
    simp only [Matrix.smul_apply, periodicNearlyTridiag_apply, smul_eq_mul, one_mul, sub_zero,
      RCLike.star_def, Complex.conj_ofReal]
    push_cast; split_ifs <;> field_simp [hεC] <;> ring
  rw [hconj, det_periodicNearlyTridiag_const N
    (fun j ↦ ((2 * ε⁻¹ * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ)) 1 1,
    neg_one_pow_succ_eq_pred]
  simp only [mul_one, one_pow]; ring

/-- Fourier-basis transfer-matrix representation of the characteristic polynomial
`det (x I - ĥ(1, 0, ε))`. -/
theorem det_sub_harperOp_fourier_trace (N : ℕ) [NeZero N] (ε x : ℝ) :
    ((x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - harperOp N 1 0 ε).det =
      Matrix.trace (transferDescProd
        (fun j ↦ if j < N then
          transferStep ((x - Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ)
            (-((ε : ℂ) ^ 2 / 4))
        else 1) N) - 2 * ((ε : ℂ) / 2) ^ N := by
  rw [← det_unitary_conj_qft N ((x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - harperOp N 1 0 ε)]
  have hconj :
      (qftMatrix N)ᴴ * ((x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - harperOp N 1 0 ε) *
        qftMatrix N =
      periodicNearlyTridiag N
        (fun j : Fin N ↦ ((x - Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ))
        (fun _ ↦ -((ε : ℂ) / 2)) (fun _ ↦ -((ε : ℂ) / 2)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      qftMatrix_conjTranspose_mul_self, conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix,
      ← periodicNearlyTridiag_const_eq_periodicTridiag]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      periodicNearlyTridiag_apply, smul_eq_mul, one_mul, sub_zero, RCLike.star_def,
      Complex.conj_ofReal]
    push_cast; split_ifs <;> ring
  rw [hconj, det_periodicNearlyTridiag_const N
    (fun j ↦ ((x - Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ))
    (-((ε : ℂ) / 2)) (-((ε : ℂ) / 2))]
  have hsq : -(-((ε : ℂ) / 2)) * -((ε : ℂ) / 2) = -((ε : ℂ) ^ 2 / 4) := by ring
  have hsign : (-1 : ℂ) ^ (N + 1) * ((-((ε : ℂ) / 2)) ^ N + (-((ε : ℂ) / 2)) ^ N) =
      -(2 * ((ε : ℂ) / 2) ^ N) := by
    calc (-1 : ℂ) ^ (N + 1) * ((-((ε : ℂ) / 2)) ^ N + (-((ε : ℂ) / 2)) ^ N)
        = 2 * ((-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ N) * ((ε : ℂ) / 2) ^ N := by
            rw [neg_pow ((ε : ℂ) / 2)]; ring
      _ = 2 * (-1 : ℂ) ^ (2 * N + 1) * ((ε : ℂ) / 2) ^ N := by
            rw [← pow_add, show N + 1 + N = 2 * N + 1 by omega]
      _ = -(2 * ((ε : ℂ) / 2) ^ N) := by
            rw [pow_succ, pow_mul]; norm_num
  rw [hsq, hsign, sub_eq_add_neg]

end Papers.arxiv_2507_11696
