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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2507_11696.Symmetries
public import Papers.arxiv_2507_11696.TransferMatrix

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Determinants and Cosine Products for the Quantized Harper Operator

This module formalizes the determinant identities and trigonometric product formulas for the
quantized Harper operator `ĥ(a, 0, ε)` from Appendix A.8 of Quillen, Skerrett, Sowinski, and
Miakhel (arXiv:2507.11696v2). Using Molinari's `2 × 2` transfer-matrix representation, QFT
duality, and parity anti-conjugation of `sin p̂ + ε sin φ̂`, we establish the closed-form
determinant of `ĥ(1, 0, ε)` and `ĥ(a, 0, ε)` for every nonzero dimension `N` and all real
parameters, together with the vanishing of all intermediate polynomial coefficients `g_k`
(`0 < k < N`). All proofs use only standard Lean axioms.

## Main declarations

- `matA`, `matA_sq`, `isUnit_matA`, `inv_matA`, `trace_matA_pow`: the `2 × 2` unperturbed
  transfer matrix `A` satisfying `A^2 = -I` and its power traces.
- `det_two_smul_harperOp_one_zero_zero_trace`, `det_two_smul_harperOp_one_zero_zero`,
  `det_harperOp_one_zero_zero`, `prod_cos_two_pi_mul_div`, `prod_omega_add_inv_omega`:
  free-rotor determinants at `ε = 0` and discrete cosine/root-of-unity product identities.
- `matS`, `matB`, `matS_zero_eq_matA`, `matS_eq_matA_add_smul_matB`,
  `hasDerivAt_matS_apply`, `hasDerivAt_deriv_matS_apply`, `matA_zpow_even`,
  `matA_zpow_two_mul_sub_one`, `matA_zpow_two_mul_add_one`, `matB_mul_matA_mul_matB`,
  `matB_mul_matA_zpow_odd_mul_matB`, `matB_mul_matA_zpow_even_mul_matB`,
  `trace_single_zero_mul_matA`: perturbed `2 × 2` transfer steps, derivatives in `ε`, and
  integer-power matrix identities.
- `harperDetTwoPoly`, `harperDetCoeff`, `natDegree_harperDetTwoPoly_le`,
  `det_two_smul_harperOp_eq_eval_harperDetTwoPoly`,
  `det_two_smul_harperOp_eq_sum_harperDetCoeff`, `harperDetCoeff_zero`: polynomial expansion
  `det(2 ĥ(1, 0, ε)) = ∑_{j=0}^N g_j ε^j`.
- `det_two_smul_harperOp_one_zero`, `det_harperOp_one_zero`, `det_harperOp_zero`,
  `det_harperOp_zero_eq_zero_of_dvd_four`, `harperDetTwoPoly_eq`,
  `harperDetCoeff_odd_eq_zero`, `harperDetCoeff_self_eq_zero`,
  `harperDetCoeff_eq_zero_of_pos_of_lt`, `sum_odd_diff_four_mul_cos_mul_cos_eq_zero`,
  `harperDetCoeff_two_eq_sum_trace_matB`, `harperDetCoeff_two_eq_sum_cos`: unconditional
  Chambers-type determinant formula and polynomial coefficient consequences.

## Source correspondence

- Appendix A.8 (`ap:det`): `eqn:2hsimple`, `eqn:hatA`, `eqn:deth000`, `eqn:prod_cosines`,
  `eqn:mess`, `eqn:S_j`, `eqn:hatBj`, `eqn:hatA2`, `eqn:gg`, `eqn:mess2`, `eqn:mess3`,
  `eqn:g_j`, `eqn:ABs`, `eqn:g_2`, and `eqn:deth_gen`.

## Source notes

See `Papers/arxiv_2507_11696/README.md` (`## Formalization Notes`) regarding the exponent sign in
`eqn:ABs` (`A^{2k-1} = (-1)^{k-1} A` rather than `(-1)^k A`; for `k = 1`, `A^1 = A` whereas
`(-1)^1 A = -A`), while `A^{2k+1} = (-1)^k A` holds as used in `B_j A^{2k+1} B_{j'} = 0`.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2507_11696

/-! ### Unperturbed `2 × 2` Transfer Matrix, Free-Rotor Determinants, and Cosine Products -/

/-- Unperturbed `2 × 2` transfer step matrix with top row `(0, -1)` and bottom row `(1, 0)`. -/
def matA : Matrix (Fin 2) (Fin 2) ℂ :=
  transferStep 0 (-1)

/-- Definitional equation for `matA` as `transferStep 0 (-1)`. -/
theorem matA_def : matA = transferStep 0 (-1) := by
  rfl

/-- Entrywise evaluation of `matA`. -/
@[simp, grind =]
theorem matA_apply (i j : Fin 2) :
    matA i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 1 => 0 := by
  rw [matA_def, transferStep_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- The square `matA * matA` equals `-1`. -/
theorem matA_mul_self : matA * matA = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix `matA` satisfies `matA ^ 2 = -1`. -/
theorem matA_sq : matA ^ 2 = -1 := by
  rw [sq, matA_mul_self]

/-- The determinant of `matA` is `1`. -/
@[simp]
theorem det_matA : matA.det = 1 := by
  rw [matA_def, det_transferStep, neg_neg]

/-- The `2 × 2` matrix `matA` is invertible. -/
theorem isUnit_matA : IsUnit matA :=
  ⟨⟨matA, -matA,
    by rw [Matrix.mul_neg, matA_mul_self, neg_neg],
    by rw [Matrix.neg_mul, matA_mul_self, neg_neg]⟩, rfl⟩

/-- The inverse of `matA` equals `-matA`. -/
@[simp]
theorem inv_matA : matA⁻¹ = -matA :=
  Matrix.inv_eq_left_inv (by rw [Matrix.neg_mul, matA_mul_self, neg_neg])

/-- The trace of `matA` vanishes. -/
@[simp]
theorem trace_matA : Matrix.trace matA = 0 := by
  rw [Matrix.trace, Fin.sum_univ_two]; simp

private lemma matA_pow_two_mul (k : ℕ) :
    matA ^ (2 * k) = (-1 : ℂ) ^ k • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pow_mul, matA_sq, show (-1 : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • 1 by simp,
    smul_pow, one_pow]

/-- Even natural powers of `matA` are scalar multiples `(-1)^(N / 2) • 1`. -/
theorem matA_pow_even {N : ℕ} (hN : Even N) :
    matA ^ N = (-1 : ℂ) ^ (N / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨k, rfl⟩ := hN
  rw [show (k + k) / 2 = k by omega, show k + k = 2 * k by omega, matA_pow_two_mul]

/-- Odd natural powers of `matA` equal `(-1)^(N / 2) • matA`. -/
theorem matA_pow_odd {N : ℕ} (hN : Odd N) :
    matA ^ N = (-1 : ℂ) ^ (N / 2) • matA := by
  obtain ⟨k, rfl⟩ := hN
  rw [show (2 * k + 1) / 2 = k by omega, pow_succ, matA_pow_two_mul, Matrix.smul_mul,
    Matrix.one_mul]

/-- Trace of `matA ^ N`: equals `2 * (-1)^(N / 2)` for even `N` and `0` for odd `N`. -/
theorem trace_matA_pow (N : ℕ) :
    Matrix.trace (matA ^ N) = if Even N then 2 * (-1 : ℂ) ^ (N / 2) else 0 := by
  split_ifs with hEven
  · rw [matA_pow_even hEven, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp [mul_comm]
  · rw [matA_pow_odd (Nat.not_even_iff_odd.mp hEven), Matrix.trace_smul, trace_matA, smul_zero]

private lemma transferDescProd_const {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (n : ℕ) : transferDescProd (fun _ ↦ M) n = M ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [transferDescProd_succ, ih, pow_succ']

private lemma neg_one_pow_pred_eq_succ {R : Type*} [CommRing R] (N : ℕ) [NeZero N] :
    (-1 : R) ^ (N - 1) = (-1 : R) ^ (N + 1) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [show N + 1 = (N - 1) + 2 by omega, pow_add]; norm_num

private lemma two_nsmul_eq_smul {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    2 • M = (2 : ℂ) • M := by
  ext i j; simp [two_smul]; ring

private lemma eq_zero_of_neg_eq {z : ℂ} (h : -z = z) : z = 0 := by
  have h2 : (2 : ℂ) * z = 0 := by
    calc (2 : ℂ) * z = z + z := two_mul z
      _ = z + -z := by rw [h]
      _ = 0 := add_neg_cancel z
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Transfer-matrix trace identity for the free-rotor determinant `det(2 ĥ(1, 0, 0))`. -/
theorem det_two_smul_harperOp_one_zero_zero_trace (N : ℕ) [NeZero N] :
    (2 • harperOp N 1 0 0).det = Matrix.trace (matA ^ N) + 2 * (-1 : ℂ) ^ (N + 1) := by
  rw [det_two_smul_harperOp_conventional_trace]
  have hprod :
      transferDescProd
        (fun j ↦ if j < N then
          transferStep ((2 * (0 : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) (-1)
        else 1) N = matA ^ N := by
    rw [← transferDescProd_const matA N]
    exact transferDescProd_congr fun j hj ↦ by simp [hj, matA_def]
  rw [hprod, neg_one_pow_pred_eq_succ, mul_comm ((-1 : ℂ) ^ (N + 1)) 2]

/-- Exact determinant of `2 ĥ(1, 0, 0)` modulo `4`: `0` if `4 ∣ N`, `2` if `N` is odd, and
`-4` if `N % 4 = 2`. -/
theorem det_two_smul_harperOp_one_zero_zero (N : ℕ) [NeZero N] :
    (2 • harperOp N 1 0 0).det =
      if N % 4 = 0 then 0 else if N % 2 = 1 then 2 else -4 := by
  rw [det_two_smul_harperOp_one_zero_zero_trace, trace_matA_pow]
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hnot1 : N % 2 ≠ 1 := by have := Nat.even_iff.mp hEven; omega
    have hsignN1 : (-1 : ℂ) ^ (N + 1) = -1 := by
      obtain ⟨k, rfl⟩ := hEven
      rw [show k + k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hEven h, hsignN1]
    by_cases h4 : N % 4 = 0
    · have hpow : (-1 : ℂ) ^ (N / 2) = 1 := by
        rw [show N / 2 = 2 * (N / 4) by omega, pow_mul]; norm_num
      simp [h4, hpow]
    · have hpow : (-1 : ℂ) ^ (N / 2) = -1 := by
        have := Nat.even_iff.mp hEven
        rw [show N / 2 = 2 * (N / 4) + 1 by omega, pow_succ, pow_mul]; norm_num
      simp [h4, hnot1, hpow]; norm_num
  · have hnotEven : ¬Even N := Nat.not_even_iff_odd.mpr hOdd
    have hmod2 : N % 2 = 1 := Nat.odd_iff.mp hOdd
    have hnot4 : N % 4 ≠ 0 := by omega
    have hsignN1 : (-1 : ℂ) ^ (N + 1) = 1 := by
      obtain ⟨k, rfl⟩ := hOdd
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
    simp [hnotEven, hnot4, hmod2, hsignN1]

private lemma two_pow_mul_zpow_sub (a : ℤ) (N : ℕ) :
    (2 : ℂ) ^ N * ((2 : ℝ) ^ (a - (N : ℤ)) : ℂ) = (2 : ℂ) ^ a := by
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [h2, zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast]
  field_simp [pow_ne_zero N (by norm_num : (2 : ℂ) ≠ 0)]

/-- Exact determinant of the free-rotor Harper operator `ĥ(1, 0, 0)` for `N ≠ 0`. -/
theorem det_harperOp_one_zero_zero (N : ℕ) [NeZero N] :
    (harperOp N 1 0 0).det =
      if N % 4 = 0 then 0
      else if N % 2 = 1 then ((2 : ℝ) ^ (1 - (N : ℤ)) : ℂ)
      else -((2 : ℝ) ^ (2 - (N : ℤ)) : ℂ) := by
  have h2ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  have hdet := det_two_smul_harperOp_one_zero_zero N
  rw [two_nsmul_eq_smul, Matrix.det_smul, Fintype.card_fin] at hdet
  apply mul_left_cancel₀ h2ne
  rw [hdet]
  split_ifs
  · simp
  · rw [two_pow_mul_zpow_sub 1 N]; norm_num
  · rw [mul_neg, two_pow_mul_zpow_sub 2 N]; norm_num

private lemma det_conj_qftMatrix (N : ℕ) [NeZero N] (M : Matrix (Fin N) (Fin N) ℂ) :
    ((qftMatrix N)ᴴ * M * qftMatrix N).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    qftMatrix_conjTranspose_mul_self, Matrix.det_one, one_mul]

/-- The determinant of `ĥ(1, 0, 0)` equals the product of its free-rotor cosine eigenvalues. -/
theorem det_harperOp_one_zero_zero_eq_prod_cos (N : ℕ) [NeZero N] :
    (harperOp N 1 0 0).det =
      ((∏ j : Fin N, Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) := by
  rw [← det_conj_qftMatrix N (harperOp N 1 0 0),
    conjTranspose_qftMatrix_mul_harperOp_eps_zero_mul_qftMatrix, Matrix.det_diagonal]
  push_cast
  exact Finset.prod_congr rfl fun j _ ↦ by simp [rotorEigenvalue_def]

/-- Closed-form value of the product `∏_{j=0}^{N-1} cos(2π j / N)` for every `N ≠ 0`. -/
theorem prod_cos_two_pi_mul_div (N : ℕ) [NeZero N] :
    (∏ j : Fin N, Real.cos (2 * Real.pi * (j : ℝ) / N)) =
      if N % 4 = 0 then 0
      else if N % 2 = 1 then (2 : ℝ) ^ (1 - (N : ℤ))
      else -(2 : ℝ) ^ (2 - (N : ℤ)) := by
  apply Complex.ofReal_injective
  rw [← det_harperOp_one_zero_zero_eq_prod_cos, det_harperOp_one_zero_zero]
  split_ifs <;> simp

/-- Root-of-unity product representation `2^{-N} ∏_{j=0}^{N-1} (ω^j + ω^{-j})` of
`det ĥ(1, 0, 0)`. -/
theorem prod_omega_add_inv_omega (N : ℕ) [NeZero N] :
    (1 / (2 : ℂ) ^ N) * (∏ j : Fin N, (omega N ^ (j : ℕ) + (omega N)⁻¹ ^ (j : ℕ))) =
      (harperOp N 1 0 0).det := by
  have hterm : ∀ j : Fin N,
      omega N ^ (j : ℕ) + (omega N)⁻¹ ^ (j : ℕ) =
        2 * (Real.cos (2 * Real.pi * (j : ℝ) / N) : ℂ) := fun j ↦ by
    rw [inv_pow, omega_def, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    have hexp : ((j : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
        ((2 * Real.pi * (j : ℝ) / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, show -(((2 * Real.pi * (j : ℝ) / N : ℝ) : ℂ) * Complex.I) =
      (-((2 * Real.pi * (j : ℝ) / N : ℝ) : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos]
    ring
  have hprod : (∏ j : Fin N, (omega N ^ (j : ℕ) + (omega N)⁻¹ ^ (j : ℕ))) =
      (2 : ℂ) ^ N * ∏ j : Fin N, (Real.cos (2 * Real.pi * (j : ℝ) / N) : ℂ) := by
    simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have h2ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  rw [hprod, det_harperOp_one_zero_zero_eq_prod_cos, Complex.ofReal_prod]
  field_simp [h2ne]

/-! ### Perturbed Transfer Matrices `S_j`, `B_j` and Integer-Power Identities -/

/-- Perturbed `2 × 2` transfer matrix `S_j(ε)` with top-left entry `2 ε cos(2π j / N)`. -/
noncomputable def matS (N : ℕ) (ε : ℝ) (j : Fin N) : Matrix (Fin 2) (Fin 2) ℂ :=
  transferStep ((2 * ε * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) (-1)

/-- Definitional equation for `matS`. -/
theorem matS_def (N : ℕ) (ε : ℝ) (j : Fin N) :
    matS N ε j =
      transferStep ((2 * ε * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) (-1) := by
  rfl

/-- Entrywise evaluation of `matS`. -/
@[simp, grind =]
theorem matS_apply (N : ℕ) (ε : ℝ) (j : Fin N) (r c : Fin 2) :
    matS N ε j r c =
      match r, c with
      | 0, 0 => ((2 * ε * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ)
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 1 => 0 := by
  rw [matS_def, transferStep_apply]
  fin_cases r <;> fin_cases c <;> rfl

/-- Conventional-basis transfer-trace formula for `det(2 ĥ(1, 0, ε))` in terms of `matS`. -/
theorem det_two_smul_harperOp_eq_trace_matS (N : ℕ) [NeZero N] (ε : ℝ) :
    (2 • harperOp N 1 0 ε).det =
      Matrix.trace (transferDescProd
        (fun j ↦ if hj : j < N then matS N ε ⟨j, hj⟩ else 1) N) +
      (-1 : ℂ) ^ (N - 1) * 2 := by
  rw [det_two_smul_harperOp_conventional_trace]
  exact congrArg (fun M ↦ Matrix.trace M + (-1 : ℂ) ^ (N - 1) * 2)
    (transferDescProd_congr fun j hj ↦ by simp [hj, matS_def])

/-- First-order `ε`-derivative matrix `B_j` of `S_j(ε)`, supported at entry `(0, 0)` with
value `2 cos(2π j / N)`. -/
noncomputable def matB (N : ℕ) (j : Fin N) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c : Fin 2 ↦
    if r = 0 ∧ c = 0 then ((2 * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) else 0

/-- Definitional equation for `matB`. -/
theorem matB_def (N : ℕ) (j : Fin N) :
    matB N j =
      Matrix.of fun r c : Fin 2 ↦
        if r = 0 ∧ c = 0 then
          ((2 * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ)
        else 0 := by
  rfl

/-- Entrywise evaluation of `matB`. -/
@[simp, grind =]
theorem matB_apply (N : ℕ) (j : Fin N) (r c : Fin 2) :
    matB N j r c =
      if r = 0 ∧ c = 0 then
        ((2 * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ)
      else 0 := by
  rfl

/-- At `ε = 0`, the transfer matrix `matS N 0 j` reduces to `matA`. -/
@[simp]
theorem matS_zero_eq_matA (N : ℕ) (j : Fin N) : matS N 0 j = matA := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

/-- Affine decomposition `matS N ε j = matA + ε • matB N j`. -/
theorem matS_eq_matA_add_smul_matB (N : ℕ) (ε : ℝ) (j : Fin N) :
    matS N ε j = matA + (ε : ℂ) • matB N j := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp
  ring

/-- Entrywise derivative of `ε ↦ matS N ε j` with respect to `ε` equals `matB N j`. -/
theorem hasDerivAt_matS_apply (N : ℕ) (ε : ℝ) (j : Fin N) (r c : Fin 2) :
    HasDerivAt (fun x : ℝ ↦ matS N x j r c) (matB N j r c) ε := by
  have hlin : (fun x : ℝ ↦ matS N x j r c) =
      fun x : ℝ ↦ matA r c + Complex.ofRealCLM x * matB N j r c := by
    ext x
    rw [matS_eq_matA_add_smul_matB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  rw [hlin]
  have hd := ((Complex.ofRealCLM.hasDerivAt (x := ε)).mul_const (matB N j r c)).const_add
    (matA r c)
  simpa using hd

/-- Entrywise `deriv` of `ε ↦ matS N ε j` equals `matB N j`. -/
theorem deriv_matS_apply (N : ℕ) (ε : ℝ) (j : Fin N) (r c : Fin 2) :
    deriv (fun x : ℝ ↦ matS N x j r c) ε = matB N j r c :=
  (hasDerivAt_matS_apply N ε j r c).deriv

/-- Entrywise second derivative of `ε ↦ matS N ε j` with respect to `ε` vanishes. -/
theorem hasDerivAt_deriv_matS_apply (N : ℕ) (ε : ℝ) (j : Fin N) (r c : Fin 2) :
    HasDerivAt (fun x : ℝ ↦ deriv (fun y : ℝ ↦ matS N y j r c) x) 0 ε := by
  simp only [deriv_matS_apply]
  exact hasDerivAt_const ε (matB N j r c)

/-- Entrywise iterated `deriv` of `ε ↦ matS N ε j` at second order is zero. -/
theorem deriv_deriv_matS_apply (N : ℕ) (ε : ℝ) (j : Fin N) (r c : Fin 2) :
    deriv (fun x : ℝ ↦ deriv (fun y : ℝ ↦ matS N y j r c) x) ε = 0 :=
  (hasDerivAt_deriv_matS_apply N ε j r c).deriv

private def matAUnit : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  ⟨matA, -matA,
    by rw [Matrix.mul_neg, matA_mul_self, neg_neg],
    by rw [Matrix.neg_mul, matA_mul_self, neg_neg]⟩

private lemma matA_zpow_eq_unit (z : ℤ) :
    matA ^ z = (matAUnit ^ z : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) := by
  cases z with
  | ofNat m =>
    change matA ^ m = ↑(matAUnit ^ (m : ℤ))
    rw [zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc]
    refine Matrix.inv_eq_left_inv ?_
    change (((matAUnit ^ (m + 1))⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) *
      (matAUnit : Matrix (Fin 2) (Fin 2) ℂ) ^ (m + 1) = 1
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]

private lemma matA_zpow_add (a b : ℤ) : matA ^ (a + b) = matA ^ a * matA ^ b := by
  rw [matA_zpow_eq_unit (a + b), matA_zpow_eq_unit a, matA_zpow_eq_unit b, zpow_add,
    Units.val_mul]

/-- Even integer powers of `matA` satisfy `matA ^ (2 * k) = (-1)^k • 1`. -/
theorem matA_zpow_even (k : ℤ) :
    matA ^ (2 * k) = (-1 : ℂ) ^ k • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  cases k with
  | ofNat m =>
    change matA ^ ((2 * m : ℕ) : ℤ) = (-1 : ℂ) ^ (m : ℤ) • 1
    rw [zpow_natCast, zpow_natCast, matA_pow_two_mul]
  | negSucc m =>
    have h1 : (2 : ℤ) * Int.negSucc m = -((2 * (m + 1) : ℕ) : ℤ) := by omega
    have h2 : (-1 : ℂ) ^ Int.negSucc m = (-1 : ℂ) ^ (m + 1) := by
      rw [zpow_negSucc, inv_eq_one_div, pow_add]
      rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [show q + q = 2 * q by omega, pow_mul]; norm_num
      · rw [pow_succ, pow_mul]; norm_num
    rw [h1, h2]
    have hmul : matA ^ ((2 * (m + 1) : ℕ) : ℤ) * matA ^ (-((2 * (m + 1) : ℕ) : ℤ)) = 1 := by
      rw [← matA_zpow_add, add_neg_cancel, zpow_zero]
    rw [zpow_natCast, matA_pow_two_mul] at hmul
    have hself : ((-1 : ℂ) ^ (m + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        ((-1 : ℂ) ^ (m + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← pow_add,
        show m + 1 + (m + 1) = 2 * (m + 1) by omega, pow_mul]
      norm_num
    have hunit : IsUnit ((-1 : ℂ) ^ (m + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
      ⟨⟨_, _, hself, hself⟩, rfl⟩
    exact hunit.mul_left_cancel (hmul.trans hself.symm)

/-- Repaired odd integer power identity `matA ^ (2 * k - 1) = (-1)^(k - 1) • matA`. -/
theorem matA_zpow_two_mul_sub_one (k : ℤ) :
    matA ^ (2 * k - 1) = (-1 : ℂ) ^ (k - 1) • matA := by
  rw [show 2 * k - 1 = 2 * (k - 1) + 1 by ring, matA_zpow_add, matA_zpow_even, zpow_one,
    Matrix.smul_mul, Matrix.one_mul]

/-- Odd integer power identity `matA ^ (2 * k + 1) = (-1)^k • matA`. -/
theorem matA_zpow_two_mul_add_one (k : ℤ) :
    matA ^ (2 * k + 1) = (-1 : ℂ) ^ k • matA := by
  rw [matA_zpow_add, matA_zpow_even, zpow_one, Matrix.smul_mul, Matrix.one_mul]

/-- Sandwiching `matA` between any two derivative matrices `matB N j` and `matB N j'`
gives `0`. -/
theorem matB_mul_matA_mul_matB (N : ℕ) (j j' : Fin N) :
    matB N j * matA * matB N j' = 0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply]

/-- Sandwiching any odd integer power `matA ^ (2 * k + 1)` between `matB N j` and `matB N j'`
gives `0`. -/
theorem matB_mul_matA_zpow_odd_mul_matB (N : ℕ) (j j' : Fin N) (k : ℤ) :
    matB N j * matA ^ (2 * k + 1) * matB N j' = 0 := by
  rw [matA_zpow_two_mul_add_one, Matrix.mul_smul, Matrix.smul_mul, matB_mul_matA_mul_matB,
    smul_zero]

/-- Sandwiching any even integer power `matA ^ (2 * k)` between `matB N j` and `matB N j'`
scales `matB N j * matB N j'` by `(-1)^k`. -/
theorem matB_mul_matA_zpow_even_mul_matB (N : ℕ) (j j' : Fin N) (k : ℤ) :
    matB N j * matA ^ (2 * k) * matB N j' = (-1 : ℂ) ^ k • (matB N j * matB N j') := by
  rw [matA_zpow_even, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- The trace of `Matrix.single 0 0 1 * matA` vanishes. -/
theorem trace_single_zero_mul_matA :
    Matrix.trace (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) * matA) = 0 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp [Matrix.mul_apply, Matrix.single]

/-! ### Polynomial Expansion and Exact Unconditional Determinant of `ĥ(a, 0, ε)` -/

/-- Real polynomial in `ε` whose evaluation at `ε` gives `det(2 ĥ(1, 0, ε))` for `N ≠ 0`. -/
noncomputable def harperDetTwoPoly (N : ℕ) : ℝ[X] :=
  Matrix.trace (transferDescProd
    (fun j ↦ if hj : j < N then
      transferStep
        (Polynomial.C (2 * Real.cos (2 * Real.pi * ((⟨j, hj⟩ : Fin N) : ℝ) / N)) *
          Polynomial.X) (-1)
    else 1) N) +
  Polynomial.C ((-1 : ℝ) ^ (N + 1) * 2)

/-- Definitional equation for `harperDetTwoPoly`. -/
theorem harperDetTwoPoly_def (N : ℕ) :
    harperDetTwoPoly N =
      Matrix.trace (transferDescProd
        (fun j ↦ if hj : j < N then
          transferStep
            (Polynomial.C (2 * Real.cos (2 * Real.pi * ((⟨j, hj⟩ : Fin N) : ℝ) / N)) *
              Polynomial.X) (-1)
        else 1) N) +
      Polynomial.C ((-1 : ℝ) ^ (N + 1) * 2) := by
  rfl

/-- Coefficient `g_k` of `ε^k` in `harperDetTwoPoly N`. -/
noncomputable def harperDetCoeff (N k : ℕ) : ℝ :=
  (harperDetTwoPoly N).coeff k

/-- Unapplied definitional equation for `harperDetCoeff`. -/
theorem harperDetCoeff_def :
    harperDetCoeff = fun N k ↦ (harperDetTwoPoly N).coeff k := by
  rfl

/-- Evaluation of `harperDetCoeff N k` as the `k`-th coefficient of `harperDetTwoPoly N`. -/
@[simp, grind =]
theorem harperDetCoeff_apply (N k : ℕ) :
    harperDetCoeff N k = (harperDetTwoPoly N).coeff k := by
  rfl

private lemma natDegree_transferDescProd_linear_le (c : ℕ → ℝ) (n : ℕ) :
    ∀ r s : Fin 2,
      (transferDescProd
        (fun j ↦ transferStep (Polynomial.C (c j) * Polynomial.X) (-1))
        n r s).natDegree ≤ n := by
  induction n with
  | zero => intro r s; fin_cases r <;> fin_cases s <;> simp
  | succ m ih =>
    intro r s
    rw [transferDescProd_succ, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r
    · simp only [Fin.zero_eta, transferStep_apply, neg_mul, one_mul, ← sub_eq_add_neg]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        have h1 : (Polynomial.C (c m) * Polynomial.X).natDegree ≤ 1 := by
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, zero_add]
          exact Polynomial.natDegree_X_le
        have h2 := ih 0 s
        omega
      · exact le_trans (ih 1 s) (Nat.le_succ m)
    · simp only [Fin.mk_one, transferStep_apply, one_mul, zero_mul, add_zero]
      exact le_trans (ih 0 s) (Nat.le_succ m)

/-- The polynomial `harperDetTwoPoly N` has natural degree at most `N`. -/
theorem natDegree_harperDetTwoPoly_le (N : ℕ) :
    (harperDetTwoPoly N).natDegree ≤ N := by
  rw [harperDetTwoPoly_def]
  have hcongr :
      transferDescProd
        (fun j ↦ if hj : j < N then
          transferStep
            (Polynomial.C (2 * Real.cos (2 * Real.pi * ((⟨j, hj⟩ : Fin N) : ℝ) / N)) *
              Polynomial.X) (-1)
        else 1) N =
      transferDescProd
        (fun j ↦ transferStep
          (Polynomial.C
            (if hj : j < N then 2 * Real.cos (2 * Real.pi * ((⟨j, hj⟩ : Fin N) : ℝ) / N)
             else 0) * Polynomial.X) (-1)) N :=
    transferDescProd_congr fun j hj ↦ by simp only [hj, ↓reduceDIte]
  rw [hcongr, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply]
  have hdegs := natDegree_transferDescProd_linear_le
    (fun j ↦ if hj : j < N then 2 * Real.cos (2 * Real.pi * ((⟨j, hj⟩ : Fin N) : ℝ) / N)
      else 0) N
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (hdegs 0 0) (hdegs 1 1))
  · rw [Polynomial.natDegree_C]; exact Nat.zero_le N

/-- Evaluating `harperDetTwoPoly N` at `ε` recovers `det(2 ĥ(1, 0, ε))` for `N ≠ 0`. -/
theorem det_two_smul_harperOp_eq_eval_harperDetTwoPoly (N : ℕ) [NeZero N] (ε : ℝ) :
    (2 • harperOp N 1 0 ε).det = (((harperDetTwoPoly N).eval ε : ℝ) : ℂ) := by
  rw [det_two_smul_harperOp_conventional_trace, harperDetTwoPoly_def, Polynomial.eval_add,
    Polynomial.eval_C, Complex.ofReal_add, neg_one_pow_pred_eq_succ]
  congr 1
  · let φ : ℝ[X] →+* ℂ := Complex.ofRealHom.comp (Polynomial.evalRingHom ε)
    change _ = φ (Matrix.trace _)
    rw [AddMonoidHom.map_trace φ, map_transferDescProd]
    congr 1
    refine transferDescProd_congr fun j hj ↦ ?_
    simp only [hj, ↓reduceIte, ↓reduceDIte, map_transferStep, φ, RingHom.comp_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      map_neg, map_one]
    congr 1
    change ((2 * ε * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) =
      ((2 * Real.cos (2 * Real.pi * (j : ℝ) / N) * ε : ℝ) : ℂ)
    congr 1; ring
  · push_cast; rfl

/-- Polynomial expansion `det(2 ĥ(1, 0, ε)) = ∑_{j=0}^N g_j ε^j` for `N ≠ 0`. -/
theorem det_two_smul_harperOp_eq_sum_harperDetCoeff (N : ℕ) [NeZero N] (ε : ℝ) :
    (2 • harperOp N 1 0 ε).det =
      ∑ j ∈ Finset.range (N + 1), ((harperDetCoeff N j * ε ^ j : ℝ) : ℂ) := by
  rw [det_two_smul_harperOp_eq_eval_harperDetTwoPoly,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_harperDetTwoPoly_le N)),
    Complex.ofReal_sum]
  simp only [harperDetCoeff_apply]

/-- The constant coefficient `g_0` of `harperDetTwoPoly N` equals `det(2 ĥ(1, 0, 0))`. -/
theorem harperDetCoeff_zero (N : ℕ) [NeZero N] :
    (harperDetCoeff N 0 : ℂ) = (2 • harperOp N 1 0 0).det := by
  rw [det_two_smul_harperOp_eq_eval_harperDetTwoPoly, ← Polynomial.coeff_zero_eq_eval_zero,
    harperDetCoeff_apply]

private lemma sinAngleOp_eq_diagonal (N : ℕ) :
    sinAngleOp N =
      Matrix.diagonal fun j : Fin N ↦ ((Real.sin (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) := by
  rw [sinAngleOp_def, conjTranspose_clockOp_eq_diagonal, clockOp_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [inv_pow, omega_def, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    have hexp : ((i : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
        ((2 * Real.pi * (i : ℝ) / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, show -(((2 * Real.pi * (i : ℝ) / N : ℝ) : ℂ) * Complex.I) =
      (-((2 * Real.pi * (i : ℝ) / N : ℝ) : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_sin]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [h2I]; ring
  · simp

private lemma conjTranspose_qftMatrix_mul_cosAngleOp_mul_qftMatrix (N : ℕ) [NeZero N] :
    (qftMatrix N)ᴴ * cosAngleOp N * qftMatrix N = cosMomentumOp N := by
  have h1 := conjTranspose_qftMatrix_mul_clockOp_mul_qftMatrix N
  have h2 : (qftMatrix N)ᴴ * (clockOp N)ᴴ * qftMatrix N = (shiftOp N)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using congrArg Matrix.conjTranspose h1
  rw [cosAngleOp_def, cosMomentumOp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, h1, h2]

private lemma conjTranspose_qftMatrix_mul_sinAngleOp_mul_qftMatrix (N : ℕ) [NeZero N] :
    (qftMatrix N)ᴴ * sinAngleOp N * qftMatrix N = -sinMomentumOp N := by
  have h1 := conjTranspose_qftMatrix_mul_clockOp_mul_qftMatrix N
  have h2 : (qftMatrix N)ᴴ * (clockOp N)ᴴ * qftMatrix N = (shiftOp N)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using congrArg Matrix.conjTranspose h1
  rw [sinAngleOp_def, sinMomentumOp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, h1, h2, ← smul_neg]
  congr 1; abel

private lemma parityOp_mulVec_apply {N : ℕ} (v : Fin N → ℂ) (i : Fin N) :
    (parityOp N *ᵥ v) i = v (-i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (-i)]
  · simp [parityOp_apply]
  · intro k _ hk
    have hne : i ≠ -k := fun h ↦ hk (by rw [h, neg_neg])
    rw [parityOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma parityOp_mulVec_single {N : ℕ} (a : Fin N) :
    parityOp N *ᵥ Pi.single a (1 : ℂ) = Pi.single (-a) (1 : ℂ) := by
  ext i
  rw [parityOp_mulVec_apply, Pi.single_apply, Pi.single_apply]
  have hiff : (-i = a) ↔ (i = -a) := ⟨fun h ↦ by rw [← h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
  by_cases hi : i = -a
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hi) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hi,
      ite_eq_right_iff.mpr fun h ↦ absurd h hi]

private lemma det_sinMomentumOp_add_smul_sinAngleOp (N : ℕ) [NeZero N] (ε : ℝ) :
    (sinMomentumOp N + (ε : ℂ) • sinAngleOp N).det = 0 := by
  set S : Matrix (Fin N) (Fin N) ℂ := sinMomentumOp N + (ε : ℂ) • sinAngleOp N
  have hconj : parityOp N * S * parityOp N = -S := by
    dsimp [S]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      parityOp_mul_sinMomentumOp_mul_parityOp, parityOp_mul_sinAngleOp_mul_parityOp,
      smul_neg, neg_add]
  rcases Nat.even_or_odd N with hEven | hOdd
  · obtain ⟨m, hm⟩ := hEven
    have hN2m : N = 2 * m := by omega
    have hm_pos : 1 ≤ m := by have := Nat.pos_of_ne_zero (NeZero.ne N); omega
    by_contra hdet
    have hPS : parityOp N * S = -(S * parityOp N) := by
      calc parityOp N * S
          = (parityOp N * S * parityOp N) * parityOp N := by
              rw [Matrix.mul_assoc, parityOp_mul_self, Matrix.mul_one]
        _ = -(S * parityOp N) := by rw [hconj, Matrix.neg_mul]
    let idx0 : Fin N := ⟨0, by omega⟩
    let idxM : Fin N := ⟨m, by omega⟩
    have hneg0 : -idx0 = idx0 := by ext; simp [idx0]
    have hnegM : -idxM = idxM := by
      ext
      rw [Fin.val_neg']
      change (N - m) % N = m
      rw [show N - m = m by omega, Nat.mod_eq_of_lt (by omega)]
    let f : Fin (m + 1) → (Fin N → ℂ) := fun k ↦
      if (k : ℕ) = 0 then Pi.single idx0 1
      else if (k : ℕ) = m then Pi.single idxM 1
      else Pi.single ⟨k, by omega⟩ 1 + Pi.single (-⟨k, by omega⟩) 1
    have hf_par : ∀ k : Fin (m + 1), parityOp N *ᵥ f k = f k := fun k ↦ by
      dsimp only [f]
      split_ifs
      · rw [parityOp_mulVec_single, hneg0]
      · rw [parityOp_mulVec_single, hnegM]
      · rw [Matrix.mulVec_add, parityOp_mulVec_single, parityOp_mulVec_single, neg_neg,
          add_comm]
    have hite : ∀ {p q : Prop} [Decidable p] [Decidable q], (p ↔ q) →
        (if p then (1 : ℂ) else 0) = if q then 1 else 0 := by
      intro p q _ _ hpq
      by_cases hq : q
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hpq.mpr hq) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hq h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hpq.mp h) hq,
          ite_eq_right_iff.mpr fun h ↦ absurd h hq]
    have hf_eval : ∀ k j : Fin (m + 1),
        f k ⟨j, by omega⟩ = if j = k then 1 else 0 := fun k j ↦ by
      have hk_le : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
      have hj_le : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.isLt
      dsimp only [f]
      by_cases hk0 : (k : ℕ) = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h, Pi.single_apply]
        exact hite
          ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [idx0] at this; omega),
           fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [idx0]; omega)⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
        by_cases hkm : (k : ℕ) = m
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h, Pi.single_apply]
          exact hite
            ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [idxM] at this; omega),
             fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [idxM]; omega)⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm, Pi.add_apply, Pi.single_apply,
            Pi.single_apply]
          have hne_neg : (⟨(j : ℕ), by omega⟩ : Fin N) ≠ -⟨(k : ℕ), by omega⟩ := by
            intro heq
            have hv : (j : ℕ) = (N - (k : ℕ)) % N := by
              have := congrArg Fin.val heq
              simpa [Fin.val_neg'] using this
            rw [Nat.mod_eq_of_lt (by omega)] at hv
            omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_neg, add_zero]
          exact hite ⟨fun h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h),
            fun h ↦ Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) h)⟩
    let g : Fin (m + 1) → (Fin (m - 1) → ℂ) := fun k r ↦
      (S *ᵥ f k) ⟨(r : ℕ) + 1, by omega⟩
    have hli : LinearIndependent ℂ g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let v : Fin N → ℂ := ∑ k : Fin (m + 1), c k • f k
      let w : Fin N → ℂ := S *ᵥ v
      have hv_par : parityOp N *ᵥ v = v := by
        dsimp only [v]
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hf_par]
      have hw_par : ∀ i : Fin N, w (-i) = -w i := fun i ↦ by
        have h1 : (parityOp N *ᵥ w) i = (-w) i := by
          have hmv : parityOp N *ᵥ w = -w := by
            dsimp only [w]
            rw [Matrix.mulVec_mulVec, hPS, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv_par]
          rw [hmv]
        rwa [parityOp_mulVec_apply, Pi.neg_apply] at h1
      have hw_mid : ∀ r : Fin (m - 1), w ⟨(r : ℕ) + 1, by omega⟩ = 0 := fun r ↦ by
        have hr := congrFun hc r
        simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, g] at hr
        dsimp only [w, v]
        simpa only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply]
          using hr
      have hw_zero : w = 0 := by
        ext i
        rw [Pi.zero_apply]
        have hi := i.isLt
        by_cases hi0 : (i : ℕ) = 0
        · have hi_eq : i = idx0 := Fin.ext hi0
          rw [hi_eq]
          have h0 := hw_par idx0
          rw [hneg0] at h0
          exact eq_zero_of_neg_eq h0.symm
        · by_cases him : (i : ℕ) < m
          · have heq_idx : i = ⟨((i : ℕ) - 1) + 1, by omega⟩ := by ext; dsimp; omega
            rw [heq_idx]
            exact hw_mid ⟨(i : ℕ) - 1, by omega⟩
          · by_cases hi_eq_m : (i : ℕ) = m
            · have hiM : i = idxM := Fin.ext hi_eq_m
              rw [hiM]
              have hm0 := hw_par idxM
              rw [hnegM] at hm0
              exact eq_zero_of_neg_eq hm0.symm
            · have hneg_i : ((-i : Fin N) : ℕ) = N - (i : ℕ) := by
                rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
              have hr_lt : N - (i : ℕ) - 1 < m - 1 := by omega
              have hmid := hw_mid ⟨N - (i : ℕ) - 1, hr_lt⟩
              have heq_idx : (⟨(N - (i : ℕ) - 1) + 1, by omega⟩ : Fin N) = -i := by
                ext; simp only [hneg_i]; omega
              rw [heq_idx, hw_par i] at hmid
              exact neg_eq_zero.mp hmid
      have hv_zero : v = 0 := by
        have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hdet)
        calc v = (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
          _ = (S⁻¹ * S) *ᵥ v := by rw [hinv]
          _ = S⁻¹ *ᵥ w := (Matrix.mulVec_mulVec v S⁻¹ S).symm
          _ = 0 := by rw [hw_zero, Matrix.mulVec_zero]
      intro j
      have hj := congrFun hv_zero ⟨j, by omega⟩
      simp only [Pi.zero_apply, v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hf_eval] at hj
      simpa using hj
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
    omega
  · have hdet_eq : (parityOp N * S * parityOp N).det = (-S).det := congrArg Matrix.det hconj
    have hlhs : (parityOp N * S * parityOp N).det = S.det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, parityOp_mul_self,
        Matrix.det_one, one_mul]
    have hrhs : (-S).det = -S.det := by
      rw [show -S = (-1 : ℂ) • S by simp, Matrix.det_smul, Fintype.card_fin]
      obtain ⟨k, rfl⟩ := hOdd
      rw [pow_succ, pow_mul]; norm_num
    rw [hlhs, hrhs] at hdet_eq
    exact eq_zero_of_neg_eq hdet_eq.symm

private noncomputable def twoShiftHarperOp (N : ℕ) (b φ₀ ε : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  cosShiftedMomentumOp N b +
    (ε : ℂ) • ((Real.cos φ₀ : ℂ) • cosAngleOp N + (Real.sin φ₀ : ℂ) • sinAngleOp N)

private lemma twoShiftHarperOp_eq_cosShiftedMomentumOp_add_diagonal (N : ℕ) (b φ₀ ε : ℝ) :
    twoShiftHarperOp N b φ₀ ε =
      cosShiftedMomentumOp N b +
        Matrix.diagonal fun j : Fin N ↦
          ((ε * Real.cos (2 * Real.pi * (j : ℝ) / N - φ₀) : ℝ) : ℂ) := by
  rw [twoShiftHarperOp, cosAngleOp_eq_diagonal, sinAngleOp_eq_diagonal]
  congr 1; ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij; rw [Real.cos_sub]; push_cast; ring
  · simp

private lemma det_two_smul_twoShiftHarperOp_sub_cos_b (N : ℕ) [NeZero N] (b₁ b₂ φ₀ ε : ℝ) :
    (2 • twoShiftHarperOp N b₁ φ₀ ε).det -
        (-1 : ℂ) ^ (N + 1) * ((2 * Real.cos (N * b₁) : ℝ) : ℂ) =
      (2 • twoShiftHarperOp N b₂ φ₀ ε).det -
        (-1 : ℂ) ^ (N + 1) * ((2 * Real.cos (N * b₂) : ℝ) : ℂ) := by
  let v : Fin N → ℝ := fun j ↦ ε * Real.cos (2 * Real.pi * (j : ℝ) / N - φ₀)
  have hformula : ∀ b : ℝ,
      (2 • twoShiftHarperOp N b φ₀ ε).det -
        (-1 : ℂ) ^ (N + 1) * ((2 * Real.cos (N * b) : ℝ) : ℂ) =
      (-1 : ℂ) ^ N * (((diagTransferPoly N v).eval 0 : ℝ) : ℂ) := fun b ↦ by
    have h0 := det_sub_two_smul_cosShiftedMomentumOp_add_diagonal N b v 0
    rw [← twoShiftHarperOp_eq_cosShiftedMomentumOp_add_diagonal] at h0
    have hneg :
        ((0 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - 2 • twoShiftHarperOp N b φ₀ ε =
          (-1 : ℂ) • (2 • twoShiftHarperOp N b φ₀ ε) := by
      ext i j; simp
    rw [hneg, Matrix.det_smul, Fintype.card_fin, Complex.ofReal_sub] at h0
    have hmul := congrArg (fun z : ℂ ↦ (-1 : ℂ) ^ N * z) h0
    change (-1 : ℂ) ^ N *
        ((-1 : ℂ) ^ N * (2 • twoShiftHarperOp N b φ₀ ε).det) =
      (-1 : ℂ) ^ N *
        ((((diagTransferPoly N v).eval 0 : ℝ) : ℂ) -
          ((2 * Real.cos ((N : ℝ) * b) : ℝ) : ℂ)) at hmul
    have hpow2 : (-1 : ℂ) ^ N * (-1 : ℂ) ^ N = 1 := by
      rw [← pow_add, show N + N = 2 * N by omega, pow_mul]; norm_num
    rw [← mul_assoc, hpow2, one_mul, mul_sub] at hmul
    rw [hmul, pow_succ]
    ring
  rw [hformula b₁, hformula b₂]

private lemma conjTranspose_qftMatrix_mul_twoShiftHarperOp_mul_qftMatrix
    (N : ℕ) [NeZero N] (b φ₀ ε : ℝ) :
    2 • ((qftMatrix N)ᴴ * twoShiftHarperOp N b φ₀ ε * qftMatrix N) =
      periodicNearlyTridiag N
        (fun k : Fin N ↦ ((2 * Real.cos (2 * Real.pi * (k : ℝ) / N - b) : ℝ) : ℂ))
        (fun _ ↦ (ε : ℂ) * Complex.exp (Complex.I * φ₀))
        (fun _ ↦ (ε : ℂ) * Complex.exp (-Complex.I * φ₀)) := by
  have hcos : (qftMatrix N)ᴴ * cosShiftedMomentumOp N b * qftMatrix N =
      Matrix.diagonal fun k : Fin N ↦ ((Real.cos (2 * Real.pi * (k : ℝ) / N - b) : ℝ) : ℂ) := by
    have h := conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix N 1 b 0
    rw [harperOp_def, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero,
      periodicTridiag_def] at h
    simpa [zero_div] using h
  have hang :
      (qftMatrix N)ᴴ *
          ((Real.cos φ₀ : ℂ) • cosAngleOp N + (Real.sin φ₀ : ℂ) • sinAngleOp N) * qftMatrix N =
        cosShiftedMomentumOp N (-φ₀) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, conjTranspose_qftMatrix_mul_cosAngleOp_mul_qftMatrix,
      conjTranspose_qftMatrix_mul_sinAngleOp_mul_qftMatrix, cosShiftedMomentumOp_def,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul, smul_neg]
  rw [twoShiftHarperOp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    hcos, hang, cosShiftedMomentumOp_eq_shiftOp]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, shiftOp_apply, periodicNearlyTridiag_apply, nsmul_eq_mul,
    smul_eq_mul, Complex.ofReal_neg, mul_neg]
  push_cast; split_ifs <;> simp <;> ring

private lemma det_two_smul_twoShiftHarperOp_sub_cos_phi (N : ℕ) [NeZero N] (b φ₁ φ₂ ε : ℝ) :
    (2 • twoShiftHarperOp N b φ₁ ε).det -
        (-1 : ℂ) ^ (N + 1) * ((2 * ε ^ N * Real.cos (N * φ₁) : ℝ) : ℂ) =
      (2 • twoShiftHarperOp N b φ₂ ε).det -
        (-1 : ℂ) ^ (N + 1) * ((2 * ε ^ N * Real.cos (N * φ₂) : ℝ) : ℂ) := by
  have hformula : ∀ φ₀ : ℝ,
      (2 • twoShiftHarperOp N b φ₀ ε).det -
        (-1 : ℂ) ^ (N + 1) * ((2 * ε ^ N * Real.cos (N * φ₀) : ℝ) : ℂ) =
      Matrix.trace (transferDescProd
        (fun k ↦ if hk : k < N then
          transferStep ((2 * Real.cos (2 * Real.pi * ((⟨k, hk⟩ : Fin N) : ℝ) / N - b) : ℝ) : ℂ)
            (-((ε : ℂ) ^ 2))
        else 1) N) := fun φ₀ ↦ by
    have hqft : (2 • twoShiftHarperOp N b φ₀ ε).det =
        (2 • ((qftMatrix N)ᴴ * twoShiftHarperOp N b φ₀ ε * qftMatrix N)).det := by
      rw [← det_conj_qftMatrix N (2 • twoShiftHarperOp N b φ₀ ε), Matrix.mul_smul,
        Matrix.smul_mul]
    rw [hqft, conjTranspose_qftMatrix_mul_twoShiftHarperOp_mul_qftMatrix,
      det_periodicNearlyTridiag]
    have hstep :
        transferDescProd
          (fun k ↦ if hk : k < N then
            transferStep
              ((2 * Real.cos (2 * Real.pi * ((⟨k, hk⟩ : Fin N) : ℝ) / N - b) : ℝ) : ℂ)
              (-((ε : ℂ) * Complex.exp (Complex.I * φ₀)) *
                ((ε : ℂ) * Complex.exp (-Complex.I * φ₀)))
          else 1) N =
        transferDescProd
          (fun k ↦ if hk : k < N then
            transferStep
              ((2 * Real.cos (2 * Real.pi * ((⟨k, hk⟩ : Fin N) : ℝ) / N - b) : ℝ) : ℂ)
              (-((ε : ℂ) ^ 2))
          else 1) N := by
      refine transferDescProd_congr fun k hk ↦ ?_
      simp only [hk, ↓reduceDIte]
      congr 1
      calc -((ε : ℂ) * Complex.exp (Complex.I * φ₀)) *
              ((ε : ℂ) * Complex.exp (-Complex.I * φ₀))
          = -((ε : ℂ) ^ 2) *
              (Complex.exp (Complex.I * φ₀) * Complex.exp (-Complex.I * φ₀)) := by ring
        _ = -((ε : ℂ) ^ 2) * Complex.exp 0 := by
              rw [← Complex.exp_add,
                show Complex.I * (φ₀ : ℂ) + -Complex.I * (φ₀ : ℂ) = 0 by ring]
        _ = -((ε : ℂ) ^ 2) := by rw [Complex.exp_zero, mul_one]
    have hprod :
        ((∏ _j : Fin N, (ε : ℂ) * Complex.exp (Complex.I * φ₀)) +
          (∏ _j : Fin N, (ε : ℂ) * Complex.exp (-Complex.I * φ₀))) =
        ((2 * ε ^ N * Real.cos (N * φ₀) : ℝ) : ℂ) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
        ← Complex.exp_nat_mul]
      have ha1 : (N : ℂ) * (Complex.I * (φ₀ : ℂ)) = (((N : ℝ) * φ₀ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have ha2 : (N : ℂ) * (-Complex.I * (φ₀ : ℂ)) =
          (-((N : ℝ) * φ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [ha1, ha2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos]
      push_cast; ring
    rw [hstep, hprod, add_sub_cancel_right]
  rw [hformula φ₁, hformula φ₂]

/-- Exact closed-form determinant of `2 ĥ(1, 0, ε)` for every `N ≠ 0` and `ε : ℝ`. -/
theorem det_two_smul_harperOp_one_zero (N : ℕ) [NeZero N] (ε : ℝ) :
    (2 • harperOp N 1 0 ε).det =
      if N % 4 = 0 then 0
      else if N % 2 = 1 then ((2 * (1 + ε ^ N) : ℝ) : ℂ)
      else ((-4 * (1 + ε ^ N) : ℝ) : ℂ) := by
  have h00 : twoShiftHarperOp N 0 0 ε = harperOp N 1 0 ε := by
    rw [twoShiftHarperOp, harperOp_def]; simp
  have hpp : twoShiftHarperOp N (Real.pi / 2) (Real.pi / 2) ε =
      sinMomentumOp N + (ε : ℂ) • sinAngleOp N := by
    rw [twoShiftHarperOp, cosShiftedMomentumOp_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hdet_pp : (2 • twoShiftHarperOp N (Real.pi / 2) (Real.pi / 2) ε).det = 0 := by
    rw [hpp, two_nsmul_eq_smul, Matrix.det_smul, det_sinMomentumOp_add_smul_sinAngleOp,
      mul_zero]
  have hb := det_two_smul_twoShiftHarperOp_sub_cos_b N 0 (Real.pi / 2) 0 ε
  have hp := det_two_smul_twoShiftHarperOp_sub_cos_phi N (Real.pi / 2) 0 (Real.pi / 2) ε
  rw [h00, mul_zero, Real.cos_zero, mul_one] at hb
  rw [hdet_pp, mul_zero, Real.cos_zero, mul_one] at hp
  have hp0 :
      (2 • twoShiftHarperOp N (Real.pi / 2) 0 ε).det =
        (-1 : ℂ) ^ (N + 1) * ((2 * ε ^ N * (1 - Real.cos (N * (Real.pi / 2))) : ℝ) : ℂ) := by
    rw [eq_add_of_sub_eq hp]; push_cast; ring
  have hmain :
      (2 • harperOp N 1 0 ε).det =
        (-1 : ℂ) ^ (N + 1) *
          ((2 * (1 - Real.cos (N * (Real.pi / 2))) * (1 + ε ^ N) : ℝ) : ℂ) := by
    rw [eq_add_of_sub_eq hb, hp0]; push_cast; ring
  rw [hmain]
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hnot1 : N % 2 ≠ 1 := by have := Nat.even_iff.mp hEven; omega
    have hsign : (-1 : ℂ) ^ (N + 1) = -1 := by
      obtain ⟨k, rfl⟩ := hEven
      rw [show k + k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hsign]
    by_cases h4 : N % 4 = 0
    · obtain ⟨q, hq⟩ : 4 ∣ N := Nat.dvd_of_mod_eq_zero h4
      have hcos : Real.cos ((N : ℝ) * (Real.pi / 2)) = 1 := by
        rw [hq]; push_cast
        rw [show (4 : ℝ) * (q : ℝ) * (Real.pi / 2) = ((q : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring]
        exact Real.cos_int_mul_two_pi q
      simp [h4, hcos]
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, N = 4 * q + 2 :=
        ⟨N / 4, by have := Nat.even_iff.mp hEven; omega⟩
      have hcos : Real.cos ((N : ℝ) * (Real.pi / 2)) = -1 := by
        rw [hq]; push_cast
        rw [show (4 * (q : ℝ) + 2) * (Real.pi / 2) =
          Real.pi + ((q : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_pi]
      simp only [h4, ↓reduceIte, hnot1, hcos]; push_cast; ring
  · have hmod2 : N % 2 = 1 := Nat.odd_iff.mp hOdd
    have hnot4 : N % 4 ≠ 0 := by omega
    have hsign : (-1 : ℂ) ^ (N + 1) = 1 := by
      obtain ⟨k, rfl⟩ := hOdd
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
    have hcos : Real.cos ((N : ℝ) * (Real.pi / 2)) = 0 := by
      obtain ⟨k, rfl⟩ := hOdd
      push_cast
      rw [show (2 * (k : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + (k : ℝ) * Real.pi by ring]
      rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · push_cast
        rw [show ((q : ℝ) + (q : ℝ)) * Real.pi = ((q : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]
      · push_cast
        rw [show Real.pi / 2 + (2 * (q : ℝ) + 1) * Real.pi =
          (Real.pi / 2 + Real.pi) + ((q : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    simp only [hnot4, ↓reduceIte, hmod2, hsign, hcos]; push_cast; ring

/-- Exact closed-form determinant of `ĥ(1, 0, ε)` for every `N ≠ 0` and `ε : ℝ`:
`0` if `N % 4 = 0`, `2^{1 - N} (1 + ε^N)` if `N` is odd, and `-2^{2 - N} (1 + ε^N)` if
`N % 4 = 2`. -/
theorem det_harperOp_one_zero (N : ℕ) [NeZero N] (ε : ℝ) :
    (harperOp N 1 0 ε).det =
      if N % 4 = 0 then 0
      else if N % 2 = 1 then (((2 : ℝ) ^ (1 - (N : ℤ)) * (1 + ε ^ N) : ℝ) : ℂ)
      else ((-(2 : ℝ) ^ (2 - (N : ℤ)) * (1 + ε ^ N) : ℝ) : ℂ) := by
  have h2ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  have hdet := det_two_smul_harperOp_one_zero N ε
  rw [two_nsmul_eq_smul, Matrix.det_smul, Fintype.card_fin] at hdet
  apply mul_left_cancel₀ h2ne
  rw [hdet]
  split_ifs
  · simp
  · rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_zpow, ← mul_assoc,
      two_pow_mul_zpow_sub 1 N]
    norm_num
  · rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_neg,
      Complex.ofReal_zpow, ← mul_assoc, mul_neg, two_pow_mul_zpow_sub 2 N]
    norm_num

/-- Homogeneous closed-form determinant of `ĥ(a, 0, ε)` for every `N ≠ 0` and `a, ε : ℝ`:
`0` if `N % 4 = 0`, `2^{1 - N} (a^N + ε^N)` if `N` is odd, and `-2^{2 - N} (a^N + ε^N)` if
`N % 4 = 2`. -/
theorem det_harperOp_zero (N : ℕ) [NeZero N] (a ε : ℝ) :
    (harperOp N a 0 ε).det =
      if N % 4 = 0 then 0
      else if N % 2 = 1 then (((2 : ℝ) ^ (1 - (N : ℤ)) * (a ^ N + ε ^ N) : ℝ) : ℂ)
      else ((-(2 : ℝ) ^ (2 - (N : ℤ)) * (a ^ N + ε ^ N) : ℝ) : ℂ) := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_pow (NeZero.ne N), zero_add, harperOp_def, Complex.ofReal_zero, zero_smul,
      zero_add, Matrix.det_smul, Fintype.card_fin, cosAngleOp_eq_diagonal, Matrix.det_diagonal,
      ← Complex.ofReal_prod, prod_cos_two_pi_mul_div]
    split_ifs <;> push_cast <;> ring
  · have hscale : harperOp N a 0 ε = (a : ℂ) • harperOp N 1 0 (ε / a) := by
      rw [harperOp_def, harperOp_def, smul_add, smul_smul, smul_smul, Complex.ofReal_one,
        mul_one]
      congr 2
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
      push_cast; field_simp [haC]
    rw [hscale, Matrix.det_smul, Fintype.card_fin, det_harperOp_one_zero]
    have hpow : a ^ N * (1 + (ε / a) ^ N) = a ^ N + ε ^ N := by
      rw [div_pow]; field_simp [pow_ne_zero N ha]
    split_ifs
    · simp
    · rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1; linear_combination (2 : ℝ) ^ (1 - (N : ℤ)) * hpow
    · rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1; linear_combination -(2 : ℝ) ^ (2 - (N : ℤ)) * hpow

/-- Whenever `4 ∣ N` (`N ≠ 0`), `det ĥ(a, 0, ε) = 0` for all real `a` and `ε`. -/
theorem det_harperOp_zero_eq_zero_of_dvd_four {N : ℕ} [NeZero N] (hN : 4 ∣ N) (a ε : ℝ) :
    (harperOp N a 0 ε).det = 0 := by
  rw [det_harperOp_zero, Nat.mod_eq_zero_of_dvd hN]; simp

/-! ### Polynomial Identity for `harperDetTwoPoly` and Coefficient Consequences -/

/-- For every nonzero dimension `N`, `harperDetTwoPoly N` equals `g_0 * (1 + X^N)`. -/
theorem harperDetTwoPoly_eq (N : ℕ) [NeZero N] :
    harperDetTwoPoly N = Polynomial.C (harperDetCoeff N 0) * (1 + Polynomial.X ^ N) := by
  let c₀ : ℝ := if N % 4 = 0 then 0 else if N % 2 = 1 then 2 else -4
  have hpoly : harperDetTwoPoly N = Polynomial.C c₀ * (1 + Polynomial.X ^ N) := by
    apply Polynomial.funext; intro ε; apply Complex.ofReal_injective
    rw [← det_two_smul_harperOp_eq_eval_harperDetTwoPoly, det_two_smul_harperOp_one_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    dsimp [c₀]; split_ifs <;> simp
  have hc₀ : harperDetCoeff N 0 = c₀ := by
    rw [harperDetCoeff_apply, hpoly, mul_add, mul_one, Polynomial.coeff_add,
      Polynomial.coeff_C_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm (NeZero.ne N), mul_zero, add_zero]
  rw [hc₀, hpoly]

/-- Every intermediate coefficient `g_k` (`0 < k < N`) of `harperDetTwoPoly N` vanishes. -/
theorem harperDetCoeff_eq_zero_of_pos_of_lt {N k : ℕ} (hpos : 0 < k) (hlt : k < N) :
    harperDetCoeff N k = 0 := by
  have : NeZero N := ⟨by omega⟩
  rw [harperDetCoeff_apply, harperDetTwoPoly_eq, mul_add, mul_one, Polynomial.coeff_add,
    Polynomial.coeff_C_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos), Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hlt),
    mul_zero, add_zero]

/-- For odd `j < N`, the polynomial coefficient `g_j` vanishes. -/
theorem harperDetCoeff_odd_eq_zero {N j : ℕ} (hj : Odd j) (hlt : j < N) :
    harperDetCoeff N j = 0 := by
  obtain ⟨m, rfl⟩ := hj
  exact harperDetCoeff_eq_zero_of_pos_of_lt (by omega) hlt

/-- For every nonzero dimension `N`, the top coefficient `g_N` equals the constant
term `g_0`. -/
theorem harperDetCoeff_self_eq_zero (N : ℕ) [NeZero N] :
    harperDetCoeff N N = harperDetCoeff N 0 := by
  rw [harperDetCoeff_apply, harperDetTwoPoly_eq, mul_add, mul_one, Polynomial.coeff_add,
    Polynomial.coeff_C_of_ne_zero (NeZero.ne N), Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_self, mul_one, zero_add]

private lemma odd_sub_iff_even_odd {a b : ℕ} (hba : b < a) :
    Odd (a - b) ↔ (Even a ∧ Odd b) ∨ (Odd a ∧ Even b) := by
  simp only [Nat.odd_iff, Nat.even_iff]
  omega

private lemma sum_odd_diff_symm {N : ℕ} (f : Fin N → ℝ) :
    (∑ j : Fin N,
        ∑ j' ∈ Finset.univ.filter (fun j' : Fin N ↦ j' < j ∧ Odd ((j : ℕ) - (j' : ℕ))),
          4 * f j * f j') =
      4 * (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Even (j : ℕ)), f j) *
        (∑ j' ∈ Finset.univ.filter (fun j' : Fin N ↦ Odd (j' : ℕ)), f j') := by
  let S : Finset (Fin N × Fin N) :=
    Finset.univ.biUnion fun j : Fin N ↦
      (Finset.univ.filter (fun j' : Fin N ↦ j' < j ∧ Odd ((j : ℕ) - (j' : ℕ)))).map
        ⟨fun j' ↦ (j, j'), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let E : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ Even (j : ℕ)
  let O : Finset (Fin N) := Finset.univ.filter fun j' : Fin N ↦ Odd (j' : ℕ)
  have hlhs :
      (∑ j : Fin N,
          ∑ j' ∈ Finset.univ.filter (fun j' : Fin N ↦ j' < j ∧ Odd ((j : ℕ) - (j' : ℕ))),
            4 * f j * f j') =
        ∑ p ∈ S, 4 * f p.1 * f p.2 := by
    rw [Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_map]; rfl
    · intro j₁ _ j₂ _ hne s hs₁ hs₂ p hp
      have hp1 := hs₁ hp; have hp2 := hs₂ hp
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, heq⟩ := hp2
      exact absurd (Prod.mk.inj heq).1.symm hne
  have hrhs :
      4 * (∑ j ∈ E, f j) * (∑ j' ∈ O, f j') =
        ∑ q ∈ E ×ˢ O, 4 * f q.1 * f q.2 := by
    calc 4 * (∑ j ∈ E, f j) * (∑ j' ∈ O, f j')
        = (∑ j ∈ E, 4 * f j) * (∑ j' ∈ O, f j') := by rw [Finset.mul_sum E f 4]
      _ = ∑ j ∈ E, ∑ j' ∈ O, 4 * f j * f j' := by
            rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ = ∑ q ∈ E ×ˢ O, 4 * f q.1 * f q.2 := (Finset.sum_product' _ _ _).symm
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ ↦ if Even (p.1 : ℕ) then (p.1, p.2) else (p.2, p.1))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_filter] at hp
    obtain ⟨j, j', ⟨hlt, hodd⟩, rfl⟩ := hp
    have hpar := (odd_sub_iff_even_odd hlt).mp hodd
    split_ifs with he1
    · rcases hpar with ⟨_, ho2⟩ | ⟨ho1, _⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho2⟩⟩
      · exact absurd he1 (Nat.not_even_iff_odd.mpr ho1)
    · rcases hpar with ⟨he1', _⟩ | ⟨ho1, he2⟩
      · exact absurd he1' he1
      · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho1⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_filter] at hp₁ hp₂
    obtain ⟨j₁, j₁', ⟨hlt₁, _⟩, rfl⟩ := hp₁
    obtain ⟨j₂, j₂', ⟨hlt₂, _⟩, rfl⟩ := hp₂
    split_ifs at heq
    · exact heq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; rfl
  · intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    have he1 : Even (q.1 : ℕ) := (Finset.mem_filter.mp hq1).2
    have ho2 : Odd (q.2 : ℕ) := (Finset.mem_filter.mp hq2).2
    have hne : q.1 ≠ q.2 := fun h ↦ Nat.not_even_iff_odd.mpr ho2 (h ▸ he1)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(q.2, q.1), ?_,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ho2)⟩
      simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_filter]
      exact ⟨q.2, q.1, ⟨hlt, (odd_sub_iff_even_odd hlt).mpr (Or.inr ⟨ho2, he1⟩)⟩, rfl⟩
    · refine ⟨(q.1, q.2), ?_, ite_eq_left_iff.mpr fun h ↦ absurd he1 h⟩
      simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_filter]
      exact ⟨q.1, q.2, ⟨hgt, (odd_sub_iff_even_odd hgt).mpr (Or.inl ⟨he1, ho2⟩)⟩, rfl⟩
  · intro p _; split_ifs <;> ring

private lemma sum_even_cos_two_pi_div_eq_zero {N : ℕ} (hEven : Even N) (hN : 4 ≤ N) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Even (j : ℕ)),
        Real.cos (2 * Real.pi * (j : ℝ) / N)) = 0 := by
  obtain ⟨m, hm⟩ := hEven
  have hN2m : N = 2 * m := by omega
  have hm2 : 2 ≤ m := by omega
  have hbij :
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Even (j : ℕ)),
          Real.cos (2 * Real.pi * (j : ℝ) / N)) =
        ∑ r : Fin m, Real.cos (2 * Real.pi * (r : ℝ) / m) := by
    symm
    refine Finset.sum_bij (fun r _ ↦ (⟨2 * (r : ℕ), by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro r _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, by dsimp; omega⟩⟩
    · intro r₁ _ r₂ _ h
      have hv := Fin.ext_iff.mp h; dsimp at hv
      exact Fin.ext (by omega)
    · intro j hj
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨⟨k, by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro r _
      congr 1
      change 2 * Real.pi * (r : ℝ) / (m : ℝ) = 2 * Real.pi * ((2 * (r : ℕ) : ℕ) : ℝ) / (N : ℝ)
      rw [hN2m]; push_cast
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
  rw [hbij]
  have htr := trace_harperOp hm2 0 0 1
  rw [harperOp_def, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul,
    cosAngleOp_eq_diagonal, Matrix.trace_diagonal, ← Complex.ofReal_sum] at htr
  exact Complex.ofReal_injective (htr.trans Complex.ofReal_zero.symm)

/-- For even `N ≥ 4`, the double cosine sum over pairs `j' < j` with `j - j'` odd vanishes. -/
theorem sum_odd_diff_four_mul_cos_mul_cos_eq_zero {N : ℕ} (hEven : Even N) (hN : 4 ≤ N) :
    (∑ j : Fin N,
        ∑ j' ∈ Finset.univ.filter (fun j' : Fin N ↦ j' < j ∧ Odd ((j : ℕ) - (j' : ℕ))),
          4 * Real.cos (2 * Real.pi * (j : ℝ) / N) *
            Real.cos (2 * Real.pi * (j' : ℝ) / N)) = 0 := by
  rw [sum_odd_diff_symm (fun j : Fin N ↦ Real.cos (2 * Real.pi * (j : ℝ) / N)),
    sum_even_cos_two_pi_div_eq_zero hEven hN, mul_zero, zero_mul]

/-- Double-cosine representation of the quadratic polynomial coefficient `g_2` for even
dimension `N ≥ 2`. -/
theorem harperDetCoeff_two_eq_sum_cos {N : ℕ} (hEven : Even N) (hN : 2 ≤ N) :
    harperDetCoeff N 2 =
      ∑ j : Fin N,
        ∑ j' ∈ Finset.univ.filter (fun j' : Fin N ↦ j' < j ∧ Odd ((j : ℕ) - (j' : ℕ))),
          4 * Real.cos (2 * Real.pi * (j : ℝ) / N) *
            Real.cos (2 * Real.pi * (j' : ℝ) / N) := by
  by_cases hN4 : 4 ≤ N
  · rw [harperDetCoeff_eq_zero_of_pos_of_lt (by omega) (by omega),
      sum_odd_diff_four_mul_cos_mul_cos_eq_zero hEven hN4]
  · have hN2 : N = 2 := by obtain ⟨m, rfl⟩ := hEven; omega
    subst hN2
    have hcoeff : harperDetCoeff 2 2 = -4 := by
      have hself := harperDetCoeff_self_eq_zero 2
      have hzero := harperDetCoeff_zero 2
      rw [det_two_smul_harperOp_one_zero_zero] at hzero
      norm_num at hzero
      have h0 : harperDetCoeff 2 0 = -4 :=
        Complex.ofReal_injective (hzero.trans (by norm_num))
      rw [hself, h0]
    rw [hcoeff, sum_odd_diff_symm (fun j : Fin 2 ↦ Real.cos (2 * Real.pi * (j : ℝ) / (2 : ℕ)))]
    have hE : (Finset.univ.filter fun j : Fin 2 ↦ Even (j : ℕ)) = {0} := by decide
    have hO : (Finset.univ.filter fun j' : Fin 2 ↦ Odd (j' : ℕ)) = {1} := by decide
    rw [hE, hO, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Real.cos_zero,
      Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat]
    rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]; ring

/-- Trace-of-`matB`-product formula for the quadratic coefficient `g_2` for even `N ≥ 2`. -/
theorem harperDetCoeff_two_eq_sum_trace_matB {N : ℕ} (hEven : Even N) (hN : 2 ≤ N) :
    (harperDetCoeff N 2 : ℂ) =
      ∑ j : Fin N,
        ∑ j' ∈ Finset.univ.filter (fun j' : Fin N ↦ j' < j ∧ Odd ((j : ℕ) - (j' : ℕ))),
          Matrix.trace
            (matB N j * matB N j' *
              ((-1 : ℂ) ^ (N / 2 - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  have htr : ∀ j j' : Fin N,
      Matrix.trace
        (matB N j * matB N j' *
          ((-1 : ℂ) ^ (N / 2 - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
        (-1 : ℂ) ^ (N / 2 - 1) *
          ((4 * Real.cos (2 * Real.pi * (j : ℝ) / N) *
            Real.cos (2 * Real.pi * (j' : ℝ) / N) : ℝ) : ℂ) := fun j j' ↦ by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace, Fin.sum_univ_two]
    simp [Matrix.diag_apply, Matrix.mul_apply, matB_apply]
    ring
  simp_rw [htr, ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [harperDetCoeff_two_eq_sum_cos hEven hN]
  by_cases hN4 : 4 ≤ N
  · rw [sum_odd_diff_four_mul_cos_mul_cos_eq_zero hEven hN4, Complex.ofReal_zero, mul_zero]
  · have hN2 : N = 2 := by obtain ⟨m, rfl⟩ := hEven; omega
    subst hN2; norm_num

end Papers.arxiv_2507_11696
